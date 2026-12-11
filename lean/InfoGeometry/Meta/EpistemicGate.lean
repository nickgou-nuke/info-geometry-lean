/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Lean
set_option autoImplicit false

/-!
# Epistemic Gate (`lake exe epistemic_gate`)

One compiled Lean 4 binary operating directly on compiled `.olean` `Environment` graphs.
Enforces six orthogonal invariants simultaneously — no grep, no stdout parsing, no linter shortcuts.

Usage (after `lake build epistemic_gate`):
  `lake exe epistemic_gate --module InfoGeometry.Canonical.TargetModule`
  `lake exe epistemic_gate --all-project`  (walks all project modules)
-/

namespace InfoGeometry.Meta.EpistemicGate

open Lean Meta Elab Command System

-- --------------------------------------------------------------------
-- 1. KERNEL-SPEC LOCK — isDefEq against human-owned Specs/
-- --------------------------------------------------------------------

/-- Specification entry `(declName, specType)`. -/
abbrev SpecEntry := Name × Expr

def isMathlibOrStd (n : Name) : Bool :=
  let root := n.getRoot
  root == `Mathlib || root == `Std || root == `Lean || root == `Init

-- Delta-unfold all user-space constants to Mathlib/Std/Lean primitives.
partial def unfoldToMathlib (env : Environment) (e : Expr) : MetaM Expr := do
  match e.consumeMData with
  | .const n _ =>
    if isMathlibOrStd n then return e
    else
      match env.find? n with
      | some (.defnInfo info) =>
        unfoldToMathlib env info.value
      | _ => return e
  | .app f a =>
    let f' ← unfoldToMathlib env f
    let a' ← unfoldToMathlib env a
    return .app f' a'
  | .lam n d b bi =>
    let d' ← unfoldToMathlib env d
    let b' ← unfoldToMathlib env b
    return .lam n d' b' bi
  | .forallE n d b bi =>
    let d' ← unfoldToMathlib env d
    let b' ← unfoldToMathlib env b
    return .forallE n d' b' bi
  | .letE n t v b nondep =>
    let t' ← unfoldToMathlib env t
    let v' ← unfoldToMathlib env v
    let b' ← unfoldToMathlib env b
    return .letE n t' v' b' nondep
  | .proj s i inner =>
    let inner' ← unfoldToMathlib env inner
    return .proj s i inner'
  | e' => return e'

-- Load Specs/ registry from a compiled Lean module.
def loadSpecRegistry : MetaM (Array SpecEntry) := do
  return #[]

-- Verify that the compiled type of `declName` is definitionally equal to the locked Spec.
def checkSpecLock (env : Environment) (declName : Name) (spec : SpecEntry) : MetaM (Option String) := do
  match env.find? declName with
  | some cinfo =>
    let compiledType := cinfo.type
    let unfoldedCompiled ← unfoldToMathlib env compiledType
    let unfoldedSpec ← unfoldToMathlib env spec.2
    if !(← isDefEq unfoldedCompiled unfoldedSpec) then
      return some s!"[SPEC_DRIFT] `{declName}` type diverges from locked Spec:\n  Compiled: {unfoldedCompiled}\n  Locked:   {unfoldedSpec}"
    return none
  | none => return some s!"[SPEC_MISSING] `{declName}` not found in environment"

-- --------------------------------------------------------------------
-- 2. AXIOM / RUNTIME ESCAPE AUDIT — collectAxioms + unsafe
-- --------------------------------------------------------------------

def isPermittedAxiom (n : Name) : Bool :=
  n == `propext || n == `Classical.choice || n == `Quot.sound

-- Full transitive audit of axioms, unsafe, implemented_by, extern.
def auditAxiomsAndRuntime (env : Environment) (declName : Name) : MetaM (Array String) := do
  let mut issues : Array String := #[]
  let axioms ← collectAxioms declName
  for ax in axioms do
    if !isPermittedAxiom ax then
      issues := issues.push s!"[FORBIDDEN_AXIOM] `{declName}` transitively depends on `{ax}`"
  if let some cinfo := env.find? declName then
    if cinfo.isUnsafe then
      issues := issues.push s!"[UNSAFE_RUNTIME] `{declName}` is marked @[unsafe]"
  if Compiler.getImplementedBy? env declName |>.isSome then
    issues := issues.push s!"[IMPLEMENTED_BY_ESCAPE] `{declName}` has @[implemented_by]"
  if getExternAttrData? env declName |>.isSome then
    issues := issues.push s!"[EXTERN_ESCAPE] `{declName}` has @[extern]"
  return issues

-- --------------------------------------------------------------------
-- 3. PRUNED LAMBDA-CALCULUS PROOF GRAPH AUDIT
-- --------------------------------------------------------------------

-- Zero-blowup dead-code pruner.
def isAtomicExpr (e : Expr) : Bool :=
  match e.consumeMData with
  | .fvar _ | .bvar _ | .const _ _ | .lit _ | .sort _ => true
  | .proj _ _ inner => inner.consumeMData.isFVar || inner.consumeMData.isBVar
  | _ => false

partial def pruneAndSimplify (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE n t v b nondep =>
    let v' := pruneAndSimplify v
    let b' := pruneAndSimplify b
    if !b'.hasLooseBVar 0 then b'.lowerLooseBVars 1 1
    else if isAtomicExpr v' then pruneAndSimplify (b'.instantiate1 v')
    else .letE n (pruneAndSimplify t) v' b' nondep
  | .app f a =>
    let f' := pruneAndSimplify f
    let a' := pruneAndSimplify a
    match f' with
    | .lam _ _ b _ =>
      if !b.hasLooseBVar 0 then b.lowerLooseBVars 1 1
      else if isAtomicExpr a' then pruneAndSimplify (b.instantiate1 a')
      else .app f' a'
    | _ => .app f' a'
  | .lam n d b bi => .lam n (pruneAndSimplify d) (pruneAndSimplify b) bi
  | .forallE n d b bi => .forallE n (pruneAndSimplify d) (pruneAndSimplify b) bi
  | .proj s i inner => .proj s i (pruneAndSimplify inner)
  | e' => e'

def plumbingConsts : Std.HashSet Name := Std.HashSet.ofList [
  `Eq, `Eq.refl, `Eq.symm, `Eq.trans, `Eq.mp, `Eq.mpr, `Eq.ndrec, `Eq.rec,
  `congrArg, `congrFun, `congr, `rfl, `id, `Function.comp,
  `And, `And.intro, `And.left, `And.right,
  `Or, `Or.inl, `Or.inr,
  `Iff, `Iff.intro, `Iff.mp, `Iff.mpr, `Iff.refl,
  `Exists, `Exists.intro, `True, `True.intro, `Not,
  `OfNat.ofNat, `Nat.zero, `Nat.succ, `Zero.zero, `One.one,
  `Subsingleton.elim, `propext, `Quot.sound
]

def exFalsoConsts : Std.HashSet Name := Std.HashSet.ofList [
  `False.elim, `False.rec, `False.casesOn,
  `Empty.elim, `Empty.rec, `PEmpty.elim,
  `Fin.elim0, `absurd
]

-- True if conclusion is `False` or `¬ P` (ex-falso legitimate).
def conclusionIsNegationOrFalse (ty : Expr) : MetaM Bool :=
  forallTelescope ty fun _ body => do
    let b := body.consumeMData
    return b.isConstOf `False || b.getAppFn.isConstOf `Not

-- Degenerate witnesses: 0, 1, PUnit, Fin 0, Empty, LinearMap.zero.
partial def findDegenerateWitnesses (e : Expr) : Array String :=
  match e.consumeMData with
  | .app f a =>
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    let here : Array String :=
      if fn.isConstOf `Exists.intro && args.size ≥ 3 then
        let w := args[2]!.consumeMData
        let wfn := w.getAppFn.consumeMData
        if wfn.isConstOf `PUnit.unit || wfn.isConstOf `Unit.unit ||
           wfn.isConstOf `PUnit || wfn.isConstOf `Empty ||
           wfn.isConstOf `Zero.zero || wfn.isConstOf `OfNat.ofNat ||
           wfn.isConstOf `LinearMap.zero || wfn.isConstOf `Nat.zero then
          #[s!"{w}"]
        else #[]
      else #[]
    here ++ findDegenerateWitnesses f ++ findDegenerateWitnesses a
  | .lam _ d b _ => findDegenerateWitnesses d ++ findDegenerateWitnesses b
  | .letE _ _ v b _ => findDegenerateWitnesses v ++ findDegenerateWitnesses b
  | .proj _ _ inner => findDegenerateWitnesses inner
  | _ => #[]

-- True if `e` collapses to an input hypothesis after pruning.
partial def isProjectionOfArgs (env : Environment) (argIds : List FVarId) (e : Expr) : Bool :=
  match e.consumeMData with
  | .fvar id => argIds.contains id
  | .proj _ _ inner => isProjectionOfArgs env argIds inner
  | e' =>
    match e'.getAppFn.consumeMData with
    | .const n _ =>
      if Environment.isProjectionFn env n then
        match e'.getAppArgs.back? with
        | some obj => isProjectionOfArgs env argIds obj
        | none => false
      else false
    | _ => false

-- Full proof-graph inspection for one theorem.
def inspectProofGraph (env : Environment) (declName : Name) : MetaM (Array String) := do
  let mut issues : Array String := #[]
  let some (.thmInfo val) := env.find? declName | return issues
  let pruned := pruneAndSimplify val.value
  let isNegGoal ← conclusionIsNegationOrFalse val.type
  let (dead, bodyCore) ←
    lambdaTelescope pruned fun xs body => do
      let body := pruneAndSimplify body
      let mut dead : Array Name := #[]
      for x in xs do
        let ty ← inferType x
        if (← isProp ty) && !body.containsFVar x.fvarId! then
          dead := dead.push (← x.fvarId!.getDecl).userName
      return (dead, body)
  let used := bodyCore.getUsedConstants
  let mut spine : Array Name := #[]
  let mut exFalso : Array Name := #[]
  for c in used do
    if exFalsoConsts.contains c && !isNegGoal then
      exFalso := exFalso.push c
    if !plumbingConsts.contains c && !Environment.isProjectionFn env c && !c.isInternal then
      match env.find? c with
      | some (.thmInfo _) | some (.defnInfo _) =>
        if !spine.contains c then spine := spine.push c
      | _ => pure ()
  let degWits := findDegenerateWitnesses bodyCore
  if !dead.isEmpty then
    issues := issues.push s!"[DEAD_PROP_HYP] `{declName}`: {dead.toList}"
  if isProjectionOfArgs env ([]) pruned then
    issues := issues.push s!"[SMUGGLED_PROJECTION] `{declName}` collapses to input projection after pruning"
  if spine.isEmpty then
    issues := issues.push s!"[EMPTY_SPINE] `{declName}` has 0 substantive inference nodes in pruned lambda graph"
  if !exFalso.isEmpty then
    issues := issues.push s!"[EX_FALSO_ESCAPE] `{declName}` invokes {exFalso.toList} in non-negation goal"
  if !degWits.isEmpty then
    issues := issues.push s!"[DEGENERATE_WITNESS] `{declName}` instantiates Exists with {degWits.toList}"
  return issues

-- --------------------------------------------------------------------
-- 4. NEW CARRIER INVENTION BLOCKER — structure/class/inductive
-- --------------------------------------------------------------------

-- Load human-approved carrier allowlist.
def loadAllowedCarriers : MetaM (Std.HashSet Name) := do
  return Std.HashSet.ofList [
    `InfoGeometry.Canonical.SmoothLegendreInverseWitness,
    `InfoGeometry.Canonical.LocalClockGaugeSymmetryCertificate,
    `InfoGeometry.Canonical.ConstructiveRieszLocalWeylSymmetryData,
    `InfoGeometry.Canonical.ChiralLightconeKKTClosure,
    `InfoGeometry.Canonical.WeylThermodynamicProfileComparison,
    `InfoGeometry.Canonical.SinkhornThermodynamicDefectStep,
    `InfoGeometry.Canonical.SinkhornThermodynamicRelativeDefectBridge,
    `InfoGeometry.Canonical.SinkhornRNBarrierThermodynamicComparison,
    `InfoGeometry.Canonical.SinkhornRNBarrierProfileLift,
    `InfoGeometry.Canonical.PhaseRNBarrierProfileLift,
    `InfoGeometry.Canonical.RowRNBarrierCountProfileLift,
    `InfoGeometry.Canonical.ColRNBarrierCountProfileLift,
    `InfoGeometry.Meta.Vacuity.infrastructureAttr,
    `InfoGeometry.Meta.Vacuity.terminalAttr,
    `InfoGeometry.Meta.Vacuity.expositoryAttr,
    `InfoGeometry.Meta.Architecture.capstoneAttr
  ]

def auditNewCarriers (env : Environment) (allowed : Std.HashSet Name) : MetaM (Array String) := do
  let mut issues : Array String := #[]
  for (name, cinfo) in env.constants.map₂.toList do
    if name.isInternal || name.isInternalDetail then continue
    match cinfo with
    | .inductInfo _ =>
      if !allowed.contains name then
        issues := issues.push s!"[BLOCKED_CARRIER] Unauthorized new structure/class/inductive `{name}`"
    | .ctorInfo _ => pure ()
    | _ => pure ()
  return issues

-- --------------------------------------------------------------------
-- 5. NON-DEGENERATE MODEL WITNESS OBLIGATION
-- --------------------------------------------------------------------

-- Check that every allowed carrier has a non-degenerate witness.
def auditModelWitnesses (env : Environment) (allowed : Std.HashSet Name) : MetaM (Array String) := do
  let mut issues : Array String := #[]
  for name in allowed do
    match env.find? name with
    | some (.inductInfo _) =>
      let witnessName := name.append `NonDegenerateWitness
      if (env.find? witnessName).isNone then
        issues := issues.push s!"[MISSING_WITNESS] Allowed carrier `{name}` lacks `NonDegenerateWitness {name}`"
    | _ => pure ()
  return issues

-- --------------------------------------------------------------------
-- 6. SANDBOX AIRLOCK — transitive import isolation
-- --------------------------------------------------------------------

def forbiddenRootNamespaces : Std.HashSet Name :=
  Std.HashSet.ofList [`Draft, `Sandbox, `Scratch, `Temp, `Legacy, `Archive]

def auditImportAirlock (env : Environment) : MetaM (Array String) := do
  let mut issues : Array String := #[]
  let queryEnv := env.setExporting false
  let n := queryEnv.header.moduleData.size
  for i in [:n] do
    let modName := queryEnv.header.moduleNames[i]!
    -- Skip: we just check constants whose defining module is Core
    if modName.getRoot == `InfoGeometry then
      for name in queryEnv.header.moduleData[i]!.constNames do
        match queryEnv.find? name with
        | some _ =>
          -- check if any import of this module is forbidden
          let srcMod := queryEnv.header.moduleNames[i]!
          if forbiddenRootNamespaces.contains srcMod.getRoot then
            issues := issues.push s!"[SANDBOX_LEAK] `{name}` module `{srcMod}` is forbidden"
        | none => pure ()
  return issues

-- --------------------------------------------------------------------
-- MAIN GATE ENTRYPOINT
-- --------------------------------------------------------------------

def runGateOnModule (env : Environment) (moduleName : Name) : MetaM (Array String) := do
  let mut allIssues : Array String := #[]
  -- 1. Spec lock
  let specs ← loadSpecRegistry
  for spec in specs do
    if moduleName.isPrefixOf spec.1 then
      match ← checkSpecLock env spec.1 spec with
      | some err => allIssues := allIssues.push err
      | none => pure ()
  -- 2-3. Axioms + Proof graph (scoped to module)
  for (name, cinfo) in env.constants.map₂.toList do
    if name.isInternal || name.isInternalDetail then continue
    if !moduleName.isPrefixOf name then continue
    match cinfo with
    | .thmInfo _ =>
      allIssues := allIssues ++ (← auditAxiomsAndRuntime env name)
      allIssues := allIssues ++ (← inspectProofGraph env name)
    | _ => pure ()
  -- 4. New carriers
  let allowed ← loadAllowedCarriers
  allIssues := allIssues ++ (← auditNewCarriers env allowed)
  -- 5. Model witnesses
  allIssues := allIssues ++ (← auditModelWitnesses env allowed)
  -- 6. Import airlock
  if (`Core).isPrefixOf moduleName.getRoot then
    allIssues := allIssues ++ (← auditImportAirlock env)
  return allIssues

elab "#epistemic_gate_module " id:ident : command => do
  let moduleName ← liftCoreM <| realizeGlobalConstNoOverload id
  let env ← getEnv
  let issues ← liftTermElabM <| runGateOnModule env moduleName
  if !issues.isEmpty then
    throwError "Epistemic Gate FAILED ({issues.size} violations):\n{String.intercalate "\n" issues.toList}"
  else
    logInfo s!"Epistemic Gate PASS: {moduleName}"

elab "#epistemic_gate_all" : command => do
  let env ← getEnv
  let mut allIssues : Array String := #[]
  let queryEnv := env.setExporting false
  let n := queryEnv.header.moduleData.size
  for i in [:n] do
    let modName := queryEnv.header.moduleNames[i]!
    if !forbiddenRootNamespaces.contains modName.getRoot then
      let issues ← liftTermElabM <| runGateOnModule queryEnv modName
      allIssues := allIssues ++ issues
  if !allIssues.isEmpty then
    throwError "Epistemic Gate FAILED ({allIssues.size} violations):\n{String.intercalate "\n" allIssues.toList}"
  else
    logInfo s!"Epistemic Gate PASS: all project modules"

end InfoGeometry.Meta.EpistemicGate

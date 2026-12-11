/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Lean
set_option autoImplicit false

/-!
# Transparent Reduced Lambda-Calculus Proof Graph Auditor

Measures proof validity by the **pruned lambda-calculus graph** rather than compilation
exit code, line count, or AST hash:
1. `pruneAndSimplify` eliminates dead `have`/`let` decoys (`!b.hasLooseBVar 0`) and inlines
   atomic wrapper bindings (`fvar`, `const`, `lit`, `proj`) without exponential blowup.
2. Computes the **essential mathematical inference spine** (constants actually executed in
   the pruned proof graph, minus logical/equality plumbing).
3. Flags:
   - `[EMPTY_SPINE]` (trivial projection / `rfl` / `And.intro` shell / pure alias);
   - `[DEAD_PROP_HYP]` (hypothesis unused *after* decoy pruning);
   - `[EX_FALSO_ESCAPE]` (`False.elim` / `Empty.elim` / `Fin.elim0` in a non-negation theorem);
   - `[DEGENERATE_WITNESS]` (`Exists.intro` using `0`, `1`, `PUnit`, `Fin 0`, `Empty`, `LinearMap.zero`).
4. `#inspect_proof_graph <thm>` prints the transparent graph report.
5. `#require_nontrivial_module` hard-fails on unused proposition binders,
   projection-only proofs, and non-foundational axiom dependencies. Ex-falso
   terms, witness syntax, and an empty heuristic spine are reported for review.
-/

namespace InfoGeometry.Meta.ProofGraphAudit

open Lean Meta Elab Command

/-- True if `e` is an atomic term safe to inline without code-size blowup. -/
def isAtomicExpr (e : Expr) : Bool :=
  match e.consumeMData with
  | .fvar _ | .bvar _ | .const _ _ | .lit _ | .sort _ => true
  | .proj _ _ inner => inner.consumeMData.isFVar || inner.consumeMData.isBVar
  | _ => false

/-- Zero-blowup dead-code pruner and wrapper eliminator on compiled kernel `Expr`s.
Defeats decoy `have _ := h; exact ...` and `let x := h.1; exact x` obfuscation while
preserving sharing on genuine large proofs. -/
partial def pruneAndSimplify (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE n t v b nondep =>
    let v' := pruneAndSimplify v
    let b' := pruneAndSimplify b
    if !b'.hasLooseBVar 0 then
      b'.lowerLooseBVars 1 1
    else if isAtomicExpr v' then
      pruneAndSimplify (b'.instantiate1 v')
    else
      .letE n (pruneAndSimplify t) v' b' nondep
  | .app f a =>
    let f' := pruneAndSimplify f
    let a' := pruneAndSimplify a
    match f' with
    | .lam _ _ b _ =>
      if !b.hasLooseBVar 0 then
        b.lowerLooseBVars 1 1
      else if isAtomicExpr a' then
        pruneAndSimplify (b.instantiate1 a')
      else
        .app f' a'
    | _ => .app f' a'
  | .lam n d b bi => .lam n (pruneAndSimplify d) (pruneAndSimplify b) bi
  | .forallE n d b bi => .forallE n (pruneAndSimplify d) (pruneAndSimplify b) bi
  | .proj s i inner => .proj s i (pruneAndSimplify inner)
  | e' => e'

/-- Pure syntactic / logical plumbing constants excluded from the essential mathematical spine. -/
def plumbingConsts : Std.HashSet Name :=
  Std.HashSet.ofList [
    `Eq, `Eq.refl, `Eq.symm, `Eq.trans, `Eq.mp, `Eq.mpr, `Eq.ndrec, `Eq.rec,
    `congrArg, `congrFun, `congr, `rfl, `id, `Function.comp,
    `And, `And.intro, `And.left, `And.right,
    `Or, `Or.inl, `Or.inr,
    `Iff, `Iff.intro, `Iff.mp, `Iff.mpr, `Iff.refl,
    `Exists, `Exists.intro,
    `True, `True.intro, `Not,
    `OfNat.ofNat, `Nat.zero, `Nat.succ, `Zero.zero, `One.one,
    `Subsingleton.elim, `propext, `Quot.sound
  ]

/-- Constants indicating an `exfalso` / empty-domain proof escape. -/
def exFalsoConsts : Std.HashSet Name :=
  Std.HashSet.ofList [
    `False.elim, `False.rec, `False.casesOn,
    `Empty.elim, `Empty.rec, `PEmpty.elim,
    `Fin.elim0, `absurd
  ]

/-- Collect degenerate `Exists.intro` witnesses from a pruned proof core. -/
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

/-- True if the theorem's conclusion itself is `False` or `¬ P` (where `False.elim` is legitimate). -/
def conclusionIsNegationOrFalse (ty : Expr) : MetaM Bool :=
  forallTelescope ty fun _ body => do
    let b := body.consumeMData
    return b.isConstOf `False || b.getAppFn.isConstOf `Not

/-- True if `e` collapses (after `mdata` stripping) to an input hypothesis `fvar`, a
`.proj` chain on one, or a structure projection function applied to one. -/
partial def isProjectionOfArgs (env : Environment) (argIds : Array FVarId) (e : Expr) : Bool :=
  match e.consumeMData with
  | .fvar id => argIds.contains id
  | .proj _ _ inner => isProjectionOfArgs env argIds inner
  | e' =>
    match e'.getAppFn.consumeMData with
    | .const n _ =>
      if env.isProjectionFn n then
        match e'.getAppArgs.back? with
        | some obj => isProjectionOfArgs env argIds obj
        | none => false
      else false
    | _ => false

/-- Structured transparent report `(declName, deadPropHyps, essentialSpine, exFalsoUsed, degenerateWitnesses, forbiddenAxioms, isDirectProjection)`. -/
local notation "ProofGraphReport" =>
  Name × Array Name × Array Name × Array Name × Array String × Array Name × Bool

/-- Inspect the pruned lambda-calculus proof graph of a single theorem. -/
def inspectProofGraph (declName : Name) : MetaM (Option ProofGraphReport) := do
  let env ← getEnv
  let some (.thmInfo val) := env.find? declName | return none
  let pruned := pruneAndSimplify val.value
  let isNegGoal ← conclusionIsNegationOrFalse val.type
  let (deadProps, bodyCore, isProj) ← lambdaTelescope pruned fun xs body => do
    let body := pruneAndSimplify body
    -- Extract FVarIds from binder expressions (which should be .fvar)
    let argIds := xs.map (·.fvarId!)
    let mut dead : Array Name := #[]
    for x in xs do
      let ty ← inferType x
      if (← isProp ty) && !body.containsFVar x.fvarId! then
        let decl ← x.fvarId!.getDecl
        dead := dead.push decl.userName
    let isProjNow := isProjectionOfArgs env argIds body
    return (dead, body, isProjNow)
  let used := bodyCore.getUsedConstants
  let mut spine : Array Name := #[]
  let mut exFalso : Array Name := #[]
  for c in used do
    if exFalsoConsts.contains c && !isNegGoal then
      exFalso := exFalso.push c
    if !plumbingConsts.contains c && !c.isInternal then
      match env.find? c with
      | some (.thmInfo _) | some (.defnInfo _) =>
        if !spine.contains c then spine := spine.push c
      | _ => pure ()
  let degWits := findDegenerateWitnesses bodyCore
  -- Collect axioms transitively from Lean's compiled environment.
  let axioms ← Lean.collectAxioms declName
  let permittedAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbiddenAxioms := axioms.filter fun ax => !permittedAxioms.contains ax
  return some (declName, deadProps, spine, exFalso, degWits, forbiddenAxioms, isProj)

/-- Print the transparent lambda-calculus proof graph report for a named theorem. -/
elab "#inspect_proof_graph " id:ident : command => do
  let declName ← liftCoreM <| realizeGlobalConstNoOverload id
  let some rep ← liftTermElabM (inspectProofGraph declName)
    | throwError "`{declName}` is not a theorem"
  logInfo m!"=== Proof Graph: {rep.1} ===\n\
    • Essential inference spine ({rep.2.2.1.size} nodes): {rep.2.2.1.toList}\n\
    • Dead Prop hypotheses (post-pruning): {rep.2.1.toList}\n\
    • Direct projection of input arg: {rep.2.2.2.2.2.2}\n\
    • Ex-falso escapes in non-negation goal: {rep.2.2.2.1.toList}\n\
    • Existential witness review signals: {rep.2.2.2.2.1.toList}\n\
    • Non-foundational axioms: {rep.2.2.2.2.2.1.toList}"

/-- Enforce objective checks on one explicitly named theorem. Heuristic proof
shape and witness observations are reported for human review, not automatic
failures. -/
elab "#require_nontrivial_decl " id:ident : command => do
  let declName ← liftCoreM <| realizeGlobalConstNoOverload id
  let some rep ← liftTermElabM (inspectProofGraph declName)
    | throwError "`{declName}` is not a theorem"
  let mut failures : Array String := #[]
  if !rep.2.1.isEmpty then
    failures := failures.push s!"[DEAD_PROP_HYP] {rep.2.1.toList}"
  if rep.2.2.2.2.2.2 then
    failures := failures.push "[SMUGGLED_PROJECTION] proof reduces to an input projection"
  if !rep.2.2.2.2.2.1.isEmpty then
    failures := failures.push s!"[FORBIDDEN_AXIOM] {rep.2.2.2.2.2.1.toList}"
  if !rep.2.2.2.1.isEmpty then
    logWarning m!"[REVIEW_REQUIRED] `{declName}` uses ex-falso elimination: {rep.2.2.2.1.toList}"
  if !rep.2.2.2.2.1.isEmpty then
    logWarning m!"[REVIEW_REQUIRED] `{declName}` has witness shapes requiring carrier-aware review: {rep.2.2.2.2.1.toList}"
  if rep.2.2.1.isEmpty then
    logInfo m!"[PROOF_SHAPE] `{declName}` has an empty heuristic inference spine; inspect the statement and carrier"
  if !failures.isEmpty then
    throwError "Proof-graph gate failed for `{declName}`: {String.intercalate "; " failures.toList}"
  logInfo m!"Proof-graph objective checks passed for `{declName}`"

/-- Module-scoped objective gate. It rejects unused proposition binders,
projection-only proofs, and forbidden axiom dependencies. Proof-shape heuristics
such as ex-falso use, witness syntax, and an empty inference spine are reported
for review because those patterns can occur in valid theorems. -/
elab "#require_nontrivial_module" : command => do
  let env ← getEnv
  let mut failures : Array String := #[]
  for (name, cinfo) in env.constants.map₂.toList do
    if name.isInternal || name.isInternalDetail then continue
    let ownedHere := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]?.getD env.mainModule == env.mainModule
      | none => true
    if !ownedHere then continue
    if let .thmInfo _ := cinfo then
      if let some rep ← liftTermElabM (inspectProofGraph name) then
        if !rep.2.1.isEmpty then
          failures := failures.push s!"[DEAD_PROP_HYP] `{name}`: {rep.2.1.toList}"
        if rep.2.2.2.2.2.2 then
          failures := failures.push s!"[SMUGGLED_PROJECTION] `{name}` collapses to an input projection after pruning"
        if !rep.2.2.2.2.2.1.isEmpty then
          failures := failures.push s!"[FORBIDDEN_AXIOM] `{name}` depends on {rep.2.2.2.2.2.1.toList}"
        if rep.2.2.1.isEmpty then
          logInfo m!"[PROOF_SHAPE] `{name}` has an empty heuristic inference spine; inspect statement and carrier"
        if !rep.2.2.2.1.isEmpty then
          logWarning m!"[REVIEW_REQUIRED] `{name}` uses ex-falso elimination: {rep.2.2.2.1.toList}"
        if !rep.2.2.2.2.1.isEmpty then
          logWarning m!"[REVIEW_REQUIRED] `{name}` has witness shapes requiring carrier-aware review: {rep.2.2.2.2.1.toList}"
  if !failures.isEmpty then
    throwError ("Lambda-calculus proof-graph gate FAILED (" ++ toString failures.size ++ " violations):\n" ++ ("\n".intercalate failures.toList))

end InfoGeometry.Meta.ProofGraphAudit

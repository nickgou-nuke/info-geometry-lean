/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Lean
set_option autoImplicit false

/-
# Kernel-Level Non-Vacuity Gate (`InfoGeometry.Meta.NonVacuityGate`)
-/

namespace InfoGeometry.Meta.NonVacuityGate

open Lean Meta Elab Command

/-- True iff `modName` belongs to an upstream library that cannot depend on InfoGeometry. -/
def isExternalUpstreamModule (modName : Name) : Bool :=
  let root := modName.getRoot
  root == `Init || root == `Std || root == `Lean || root == `Batteries ||
    root == `Mathlib || root == `Aesop || root == `Qq || root == `ProofWidgets ||
    root == `ImportGraph || root == `Plausible || root == `Cli

/-- Collect the `Prop`-typed binders of a theorem's proof term that are never referenced in the proof body. -/
def unusedPropHypotheses (val : Expr) : MetaM (Array Name) := do
  lambdaTelescope val fun xs body => do
    let mut acc : Array Name := #[]
    for x in xs do
      let ty ← inferType x
      if (← isProp ty) && !body.containsFVar x.fvarId! then
        let ldecl ← x.fvarId!.getDecl
        acc := acc.push ldecl.userName
    return acc

/-- Audit a single declaration. Returns `some names` when it is a theorem with unused `Prop` hypotheses, `none` otherwise. -/
def auditDecl (declName : Name) : MetaM (Option (Array String)) := do
  let env ← getEnv
  match env.find? declName with
  | some (.thmInfo val) =>
      let unused ← unusedPropHypotheses val.value
      if unused.isEmpty then return none else return some (unused.map toString)
  | _ => return none

/-- Run the kernel non-vacuity audit over all project declarations in the current environment. -/
def runAuditAll : MetaM Unit := do
  let env ← getEnv
  let queryEnv := env.setExporting false
  let mut issues : Array String := #[]
  let n := queryEnv.header.moduleData.size
  let mut checked := 0
  for i in [:n] do
    let modName := queryEnv.header.moduleNames[i]!
    if !isExternalUpstreamModule modName then
      for name in queryEnv.header.moduleData[i]!.constNames do
        if let some _info := queryEnv.find? name then
          if name.isInternal || name.isInternalDetail then continue
          checked := checked + 1
          match ← auditDecl name with
          | some unused =>
              let joined := String.intercalate ", " unused.toList
              issues := issues.push s!"[VACUOUS_HYP] {name}: unused Prop hypotheses [{joined}]"
          | none => pure ()
  if issues.isEmpty then
    logInfo s!"Non-vacuity gate PASS: {checked} project declarations checked, no unused Prop hypotheses."
  else
    let body := String.intercalate "\n" issues.toList
    logError s!"Non-vacuity gate FAILED with {issues.size} violation(s) out of {checked} project declarations:\n{body}"

elab "#audit_nonvacuous_module" : command => do
  liftTermElabM runAuditAll

end InfoGeometry.Meta.NonVacuityGate
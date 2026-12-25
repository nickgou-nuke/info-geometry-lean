/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.FeshbachTripotentUnifiedTheory
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Axiom & Purity Audit for `InfoGeometry.Nuclear.FeshbachTripotentUnifiedTheory`

Verifies that every declaration owned by `InfoGeometry.Nuclear.FeshbachTripotentUnifiedTheory`
is safe, total (neither `unsafe` nor `partial`), and depends exclusively on the standard Lean 4
kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let target : Name := `InfoGeometry.Nuclear.FeshbachTripotentUnifiedTheory
  unless env.header.moduleNames.contains target do
    throwError "Selected module not imported: {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut allAxioms : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if owner != target then continue
    if info.isUnsafe || info.isPartial then
      throwError "Unsafe or partial declaration in reviewed module: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    count := count + 1
  if count == 0 then
    throwError "No declarations audited in reviewed module: {target}"
  logInfo m!"AUDIT_MODULE: {target}"
  logInfo m!"AUDIT_COUNT: {count}"
  logInfo m!"AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

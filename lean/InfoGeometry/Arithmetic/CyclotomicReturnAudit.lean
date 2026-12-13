/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.TwistedReturn
import InfoGeometry.Arithmetic.QReturnOperator
import InfoGeometry.Arithmetic.QFiberWronskian
import InfoGeometry.Arithmetic.PolynomialTangency
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Audit the mathematical modules, including private and generated declarations. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  let owners : Array Name := #[
    `InfoGeometry.Arithmetic.TwistedReturn,
    `InfoGeometry.Arithmetic.QPowerLift,
    `InfoGeometry.Arithmetic.QReturnOperator,
    `InfoGeometry.Arithmetic.QFiberWronskian,
    `InfoGeometry.Arithmetic.CyclotomicTangency,
    `InfoGeometry.Arithmetic.PolynomialTangency]
  let required : Array Name := #[
    `InfoGeometry.Arithmetic.TwistedReturn.frame_forced,
    `InfoGeometry.Arithmetic.TwistedReturn.twisted_return_iff,
    `InfoGeometry.Arithmetic.QPowerLift.frobenius_reduction,
    `InfoGeometry.Arithmetic.QPowerLift.first_order_separates,
    `InfoGeometry.Arithmetic.QPowerLift.q_transport_comp,
    `InfoGeometry.Arithmetic.QPowerLift.iteration_defect,
    `InfoGeometry.Arithmetic.QPowerLift.ideal_transport_iff,
    `InfoGeometry.Arithmetic.QPowerLift.order_iff,
    `InfoGeometry.Arithmetic.QPowerLift.shifted_order_witness,
    `InfoGeometry.Arithmetic.QPowerLift.twisted_at_one,
    `InfoGeometry.Arithmetic.QPowerLift.response_identity,
    `InfoGeometry.Arithmetic.QPowerLift.height_barrier,
    `InfoGeometry.Arithmetic.QPowerLift.no_uniform_response,
    `InfoGeometry.Arithmetic.CyclotomicTangency.intersection_zero,
    `InfoGeometry.Arithmetic.CyclotomicTangency.tangent_zero,
    `InfoGeometry.Arithmetic.CyclotomicTangency.finite_tests_pass,
    `InfoGeometry.Arithmetic.CyclotomicTangency.polynomial_tangent_zero]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut found : NameSet := {}
  let mut counts : NameMap Nat := {}
  let mut used : Array Name := #[]
  let mut total : Nat := 0
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let some owner := modules[idx.toNat]? | continue
    unless owners.contains owner do continue
    if let .axiomInfo _ := info then throwError "Unexpected axiom {name}"
    if info.isUnsafe || info.isPartial then throwError "Untrusted declaration {name}"
    for ax in (← Lean.collectAxioms name) do
      unless allowed.contains ax do throwError "{name} depends on {ax}"
      unless used.contains ax do used := used.push ax
    if let .thmInfo _ := info then found := found.insert name
    counts := counts.insert owner ((counts.find? owner).getD 0 + 1)
    total := total + 1
  for name in required do
    unless found.contains name do throwError "Missing theorem {name}"
  for owner in owners do
    let count := (counts.find? owner).getD 0
    if count == 0 then throwError "No declarations from {owner}"
    logInfo m!"{owner} has {count} declarations"
  logInfo m!"Checked {total} declarations across {owners.size} modules using {used.qsort Name.lt}"

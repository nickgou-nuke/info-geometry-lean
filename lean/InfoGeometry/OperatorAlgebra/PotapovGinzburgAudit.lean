/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.PotapovGinzburg
import InfoGeometry.OperatorAlgebra.PotapovGinzburgCorner
import InfoGeometry.OperatorAlgebra.PotapovGinzburgCStar
import InfoGeometry.Analysis.PotapovGinzburgAnalytic
import InfoGeometry.Algebra.PotapovGinzburgCounterexamples
import InfoGeometry.Canonical.TomitaResolventImpedance
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Independent PG, Livšic-chart and modular-impedance acceptance probe

Audit all declarations owned by the exact selected modules. Namespace prefixes
are deliberately not used: the original GNS declarations have a distinct
namespace from their owner module. This command-only file adds no theorem
content. Execution awaits the final source freeze and compiler-lane handoff.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let projectModules := moduleNames.filter fun name =>
    name.toString.startsWith "InfoGeometry."
  logInfo m!"AUDIT_PROJECT_MODULES: {projectModules.qsort Name.lt}"
  logInfo m!"AUDIT_PROJECT_MODULE_COUNT: {projectModules.size}"
  let targets : Array Name := #[
    `InfoGeometry.Algebra.PotapovGinzburg,
    `InfoGeometry.OperatorAlgebra.PotapovGinzburgCorner,
    `InfoGeometry.OperatorAlgebra.PotapovGinzburgCStar,
    `InfoGeometry.Analysis.PotapovGinzburgAnalytic,
    `InfoGeometry.Algebra.PotapovGinzburgCounterexamples,
    `InfoGeometry.Canonical.TomitaResolventImpedance
  ]
  for target in targets do
    unless moduleNames.contains target do
      throwError "Selected module not imported: {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut ownerCounts : NameMap Nat := {}
  let mut allAxioms : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := moduleNames[idx.toNat]!
    if !targets.contains owner then continue
    if info.isUnsafe || info.isPartial then
      throwError "Unsafe or partial declaration in reviewed module: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    count := count + 1
    ownerCounts := ownerCounts.insert owner ((ownerCounts.find? owner).getD 0 + 1)
    logInfo m!"AUDIT_DECL: {owner}: {name}"
  for target in targets do
    let moduleCount := (ownerCounts.find? target).getD 0
    logInfo m!"AUDIT_MODULE_COUNT: {target}: {moduleCount}"
    if moduleCount == 0 then
      throwError "No declarations audited in reviewed module: {target}"
    logInfo m!"AUDIT_MODULE: {target}"
  if count == 0 then throwError "No declarations audited"
  logInfo m!"AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"
  logInfo m!"AUDIT_COUNT: {count}"

#check InfoGeometry.Algebra.PotapovGinzburg.chartEquiv
#check InfoGeometry.Algebra.PotapovGinzburg.transform_inv_eq_complement
#check InfoGeometry.Algebra.PotapovGinzburg.transform_complement_eq_inverse
#check InfoGeometry.Algebra.PotapovGinzburgCounterexamples.P_mul_W_ne_W_mul_P
#check InfoGeometry.Algebra.PotapovGinzburgCounterexamples.bi_expansive_units_do_not_force_denominator_unit
#check InfoGeometry.OperatorAlgebra.PotapovGinzburgCStar.isUnit_denominator_of_biContractive
#check InfoGeometry.OperatorAlgebra.PotapovGinzburgCStar.norm_transform_le_one
#check InfoGeometry.OperatorAlgebra.PotapovGinzburgCStar.biContractive_denominator_inverse_eq
#check InfoGeometry.OperatorAlgebra.PotapovGinzburgCStar.transform_left_defect_of_biContractive
#check InfoGeometry.Analysis.PotapovGinzburgAnalytic.analytic_contraction_of_biExpansive
#check CStarStateColimit.Native.TomitaResolventImpedance.modularOperator_tomitaFormResolvent
#check CStarStateColimit.Native.TomitaResolventImpedance.tomitaFormResolvent_range_eq_modularOperator_domain
#check CStarStateColimit.Native.TomitaResolventImpedance.tomitaImpedance_energy
#check CStarStateColimit.Native.TomitaResolventImpedance.tomitaImpedance_opNorm_le

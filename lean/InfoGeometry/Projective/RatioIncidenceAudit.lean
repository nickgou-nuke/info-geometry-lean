/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Projective.AitchisonRootGrading
import InfoGeometry.Geometry.IncidenceTripleRatio
import InfoGeometry.Geometry.IncidenceCycleCoordinates
import InfoGeometry.Geometry.IncidenceProjectiveCoordinate
import InfoGeometry.Geometry.IncidenceCycleAitchison
import InfoGeometry.Geometry.PluckerIncidenceOdds
import InfoGeometry.Geometry.LegIncidence
import InfoGeometry.Analysis.ApolloniusAitchison
import InfoGeometry.Projective.MobiusFiniteMultiplier
import InfoGeometry.Projective.OrientedProjectiveRay
import InfoGeometry.Canonical.ArnoldCrossRatioDescent
import InfoGeometry.Projective.MobiusLoxodromicSpectralParameter
import InfoGeometry.Canonical.AmariBinarySimplexBridge
import InfoGeometry.Krein.FiniteCovarianceMajoranaBlock
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Kernel dependency audit of the changed owners

Every declaration belonging to an explicitly enumerated owner is traversed,
including generated definitions and proofs. Required bridge declarations are
checked for presence so an accidentally incomplete import cannot pass.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let owners : Array Name := #[
    `InfoGeometry.Projective.AitchisonRootGrading,
    `InfoGeometry.Geometry.IncidenceTripleRatio,
    `InfoGeometry.Geometry.IncidenceCycleCoordinates,
    `InfoGeometry.Geometry.IncidenceProjectiveCoordinate,
    `InfoGeometry.Geometry.IncidenceCycleAitchison,
    `InfoGeometry.Geometry.PluckerIncidenceOdds,
    `InfoGeometry.Geometry.LegIncidence,
    `InfoGeometry.Analysis.ApolloniusAitchison,
    `InfoGeometry.Projective.MobiusFiniteMultiplier,
    `InfoGeometry.Projective.OrientedProjectiveRay,
    `InfoGeometry.Canonical.ArnoldCrossRatioDescent,
    `InfoGeometry.Projective.MobiusLoxodromicSpectralParameter,
    `InfoGeometry.Canonical.AmariBinarySimplexBridge,
    `InfoGeometry.Krein.FiniteCovarianceMajoranaBlock]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let required : Array Name := #[
    `InfoGeometry.Projective.AitchisonRootGrading.distinguishedFiveGradeEquiv,
    `InfoGeometry.Projective.AitchisonRootGrading.cartan_ad_single,
    `InfoGeometry.Projective.AitchisonRootGrading.axisComposition_monomial_coordinates,
    `InfoGeometry.Projective.AitchisonRootGrading.axisComposition_veronese,
    `InfoGeometry.Projective.AitchisonRootGrading.all_five_weights_occur,
    `InfoGeometry.Projective.AitchisonRootGrading.distinguished_lie_mem_eigenspace_add,
    `InfoGeometry.Projective.AitchisonRootGrading.positive_root_commutator,
    `InfoGeometry.Geometry.IncidenceTripleRatio.trace_commutator,
    `InfoGeometry.Geometry.IncidenceTripleRatio.square_zero_iff_incident,
    `InfoGeometry.Geometry.IncidenceCycleCoordinates.normalize,
    `InfoGeometry.Geometry.IncidenceCycleCoordinates.normalized_eq_iff,
    `InfoGeometry.Geometry.IncidenceCycleCoordinates.logCycle_eq_zero_iff,
    `InfoGeometry.Geometry.IncidenceCycleCoordinates.normalForm_idempotent,
    `InfoGeometry.Geometry.IncidenceProjectiveCoordinate.coordinate_eq_neg_one_iff,
    `InfoGeometry.Geometry.IncidenceProjectiveCoordinate.coordinate_eq_infinity_iff,
    `InfoGeometry.Geometry.IncidenceProjectiveCoordinate.coordinate_rescale,
    `InfoGeometry.Geometry.IncidenceProjectiveCoordinate.sumChart_coordinate_eq_affine,
    `InfoGeometry.Geometry.IncidenceProjectiveCoordinate.sumChart_neg_one,
    `InfoGeometry.Geometry.IncidenceProjectiveCoordinate.sumChart_infinity,
    `InfoGeometry.Geometry.IncidenceCycleAitchison.composition_clr_distance_sq,
    `InfoGeometry.Geometry.IncidenceCycleAitchison.polarization,
    `InfoGeometry.Geometry.IncidenceCycleAitchison.negativeEntropy_transpose,
    `InfoGeometry.Geometry.IncidenceCycleAitchison.normalized_commutator,
    `InfoGeometry.Geometry.IncidenceCycleAitchison.incidence_axis_coordinates,
    `InfoGeometry.Geometry.IncidenceCycleAitchison.incidence_axis_ad,
    `InfoGeometry.Geometry.PluckerIncidenceOdds.projective_crossRatio,
    `InfoGeometry.Geometry.PluckerIncidenceOdds.hasDerivAt_cycleWeight,
    `InfoGeometry.Geometry.PluckerIncidenceOdds.table_det_iff,
    `InfoGeometry.Geometry.PluckerIncidenceOdds.outside_simplex,
    `InfoGeometry.Geometry.LegIncidence.X_smul_mem,
    `InfoGeometry.Geometry.LegIncidence.constantLift_mem_iff_square_zero,
    `InfoGeometry.Geometry.LegIncidence.quotientEquiv,
    `InfoGeometry.Geometry.LegIncidence.quotientEquiv_smul_mk,
    `InfoGeometry.Geometry.LegIncidence.frobenius_mem_iff,
    `InfoGeometry.Analysis.ApolloniusAitchison.criticalLine_fibre,
    `InfoGeometry.Analysis.ApolloniusAitchison.composition_eq_iff_apollonius,
    `InfoGeometry.Projective.MobiusFiniteMultiplier.classify_deck,
    `InfoGeometry.Projective.MobiusFiniteMultiplier.pi_phase_is_identity,
    `InfoGeometry.Projective.OrientedProjectiveRay.forgetOrientation_eq_iff,
    `InfoGeometry.Projective.OrientedProjectiveRay.forgetOrientation_surjective,
    `InfoGeometry.Canonical.ArnoldCrossRatioDescent.hasDerivAt_crossRatio_four_curves,
    `InfoGeometry.Canonical.ArnoldCrossRatioDescent.crossRatioDlog_mobius,
    `InfoGeometry.Projective.MobiusLoxodromicSpectralParameter.asMobius_action,
    `InfoGeometry.Canonical.AmariBinarySimplexBridge.deriv_massieu,
    `InfoGeometry.Krein.FiniteCovarianceMajoranaBlock.complexAxis_fundamentalSymmetry_zero_noncommutes]
  for name in required do
    unless env.contains name do
      throwError "AUDIT_FAILURE: missing required declaration {name}"
  logInfo m!"AUDIT_REQUIRED_DECLARATIONS: {required.size}"
  for owner in owners do
    unless moduleNames.contains owner do
      throwError "AUDIT_FAILURE: missing imported owner {owner}"
  let mut count : Nat := 0
  let mut theorems : Nat := 0
  let mut counts : NameMap Nat := {}
  let mut used : Array Name := #[]
  for (name, info) in env.constants do
    let some moduleIdx := env.getModuleIdxFor? name | continue
    let some owner := moduleNames[moduleIdx.toNat]? | continue
    if !owners.contains owner then continue
    if let .axiomInfo _ := info then
      throwError "AUDIT_FAILURE: introduced axiom {name}"
    if (info.isUnsafe || info.isPartial) && !name.toString.endsWith ".ctorIdx._impl" then
      throwError "AUDIT_FAILURE: unsafe or partial declaration {name}"
    for ax in (← Lean.collectAxioms name) do
      unless allowed.contains ax do
        throwError "AUDIT_FAILURE: {name} depends on {ax}"
      if !used.contains ax then used := used.push ax
    count := count + 1
    counts := counts.insert owner ((counts.find? owner).getD 0 + 1)
    if let .thmInfo _ := info then theorems := theorems + 1
  for owner in owners do
    let n := (counts.find? owner).getD 0
    if n == 0 then throwError "AUDIT_FAILURE: empty audited owner {owner}"
    logInfo m!"AUDIT_OWNER: {owner}: {n}"
  logInfo m!"AUDIT_AXIOMS: {used.qsort Name.lt}"
  logInfo m!"AUDIT_DECLARATIONS: {count}"
  logInfo m!"AUDIT_THEOREMS_INCLUDING_GENERATED: {theorems}"
  logInfo m!"AUDIT_SUCCESS: {owners.size} owners"

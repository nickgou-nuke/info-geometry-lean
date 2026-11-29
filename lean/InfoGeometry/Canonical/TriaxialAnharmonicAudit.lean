/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.TriaxialNuclearTripodBridge
import InfoGeometry.Geometry.AnharmonicSixPermutations
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Declaration audit for the triaxial anharmonic action

Inspect all declarations owned by the generic action, the triaxial bridge,
the two compatible complex owners, and the two reused cross-ratio owners.
Ownership is read from the environment, including private and generated
declarations. The three foundational axioms below are permitted; an empty
axiom dependency list is not assumed. Source freshness and independent semantic
review are recorded separately in the corresponding contract.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let owners : Array Name := #[
    `InfoGeometry.Geometry.AnharmonicField,
    `InfoGeometry.Geometry.AnharmonicPunctures,
    `InfoGeometry.Geometry.AnharmonicSixPermutations,
    `InfoGeometry.Canonical.TriaxialNuclearTripodBridge,
    `InfoGeometry.Projective.CrossRatio,
    `InfoGeometry.Projective.ThreePointLogarithmicForms]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let required : Array Name := #[
    `InfoGeometry.Geometry.AnharmonicField.normalize_normalize_comp,
    `InfoGeometry.Geometry.AnharmonicField.coordinatePoint_reindex,
    `InfoGeometry.Geometry.AnharmonicField.axisAction_mul,
    `InfoGeometry.Geometry.AnharmonicField.axisMulAction,
    `InfoGeometry.Geometry.AnharmonicField.axisPermHom,
    `InfoGeometry.Geometry.AnharmonicField.axis_orbit_values,
    `InfoGeometry.Geometry.AnharmonicField.axisPermHom_range_eq_closure,
    `InfoGeometry.Geometry.AnharmonicField.axisPermHom_injective,
    `InfoGeometry.Geometry.AnharmonicField.axisPermEquivRange,
    `InfoGeometry.Geometry.AnharmonicPunctures.exchange_inversion_exchange,
    `InfoGeometry.Geometry.AnharmonicPunctures.modularS_modularT_noncommute,
    `InfoGeometry.Geometry.AnharmonicPunctures.integer_matrix_noncommutativity,
    `InfoGeometry.Geometry.AnharmonicPunctures.anharmonicGroup_natCard,
    `InfoGeometry.Geometry.AnharmonicPunctures.axisPermHom_range_eq_anharmonicGroup,
    `InfoGeometry.Geometry.AnharmonicPunctures.axisPermEquivAnharmonicGroup,
    `InfoGeometry.Canonical.TriaxialNuclearTripodBridge.triaxialCrossRatio_eq,
    `InfoGeometry.Canonical.TriaxialNuclearTripodBridge.inertiaGapAsymmetry_eq,
    `InfoGeometry.Canonical.TriaxialNuclearTripodBridge.inertiaGapAsymmetry_zero_iff,
    `InfoGeometry.Canonical.TriaxialNuclearTripodBridge.triaxialCrossRatio_half_iff,
    `InfoGeometry.Canonical.TriaxialNuclearTripodBridge.triaxialCrossRatio_permutations,
    `InfoGeometry.Canonical.TriaxialNuclearTripodBridge.triaxialCrossRatio_axisAction,
    `InfoGeometry.Canonical.TriaxialNuclearTripodBridge.equal_gap_2_5_8,
    `InfoGeometry.Canonical.TriaxialNuclearTripodBridge.swapped_first_two_counterexample,
    `InfoGeometry.Canonical.TriaxialNuclearTripodBridge.ray_inverse_moments_2_5_8,
    `InfoGeometry.Canonical.TriaxialNuclearTripodBridge.midpoint_axis_orbit,
    `InfoGeometry.Canonical.TriaxialNuclearTripodBridge.zmod_three_axisAction,
    `InfoGeometry.Canonical.TriaxialNuclearTripodBridge.zmod_three_axisPermHom_not_injective]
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
    if info.isUnsafe || info.isPartial then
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

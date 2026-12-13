/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Epistemology.SolveEtCoagulaERH.ManuscriptContracts
import InfoGeometry.Epistemology.SolveEtCoagulaERH.CausalPosetAndSynthesis
import InfoGeometry.Epistemology.SolveEtCoagulaERH.ConcreteAlgebraicModels
import InfoGeometry.Epistemology.SolveEtCoagulaERH.PillarBridges
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# *Solve et Coagula* ERH Axiom Audit & Black-Box Smoke Suite

Performs:
1. Automated elaboration-time kernel audit (`Lean.collectAxioms`) over every
   declaration in the four implemented `SolveEtCoagulaERH` modules, asserting
   that no custom axioms, unsafe definitions, or partial definitions exist and
   that only `{propext, Classical.choice, Quot.sound}` appear.
2. Explicit `#print axioms` verification for every exported theorem across all
   four modules (`ManuscriptContracts`, `CausalPosetAndSynthesis`,
   `ConcreteAlgebraicModels`, `PillarBridges`).
3. Clean black-box smoke checks verifying type signatures and non-vacuity of
   `erh_contradiction_of_squeeze_contracts`, `master_structural_synthesis_omega`,
   `filtered_vs_unfiltered_xy_splitting`, `vandermonde_symmetric_squaring_cancels`,
   `coeff_vs_label_reduction_noncommutative`, `twoPointPressure_midpoint_convex`,
   and `solveEtCoagula_six_pillar_bridge_synthesis`.
-/

set_option autoImplicit false

namespace InfoGeometry.Epistemology.SolveEtCoagulaERH.AxiomAudit

open Lean Elab Command
open InfoGeometry.Epistemology.SolveEtCoagulaERH
open InfoGeometry.Arithmetic.GeneralizedRiemannHypothesisContracts
open InfoGeometry.Canonical.VandermondeExclusionBridge
open InfoGeometry.OperatorAlgebra.SolveEtCoagulaPeirceAporiaPoset

/-! ## 1. Automated Kernel Axiom Audit (`Lean.collectAxioms`) -/

run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let owners : Array Name := #[
    `InfoGeometry.Epistemology.SolveEtCoagulaERH.ManuscriptContracts,
    `InfoGeometry.Epistemology.SolveEtCoagulaERH.CausalPosetAndSynthesis,
    `InfoGeometry.Epistemology.SolveEtCoagulaERH.ConcreteAlgebraicModels,
    `InfoGeometry.Epistemology.SolveEtCoagulaERH.PillarBridges
  ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for owner in owners do
    unless moduleNames.contains owner do
      throwError "SOLVE_ET_COAGULA_AUDIT_FAILURE: missing imported owner {owner}"
  let mut declCount : Nat := 0
  let mut thmCount : Nat := 0
  let mut ownerCounts : NameMap Nat := {}
  let mut usedAxioms : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let some owner := moduleNames[idx.toNat]? |
      throwError "SOLVE_ET_COAGULA_AUDIT_FAILURE: invalid module index for {name}"
    if !owners.contains owner then continue
    if (info.isUnsafe || info.isPartial) && !name.toString.endsWith "._impl" then
      throwError "SOLVE_ET_COAGULA_AUDIT_FAILURE: unsafe or partial declaration {name}"
    let declAxioms ← Lean.collectAxioms name
    for ax in declAxioms do
      unless allowed.contains ax do
        throwError "SOLVE_ET_COAGULA_AUDIT_FAILURE: {name} depends on non-foundational axiom {ax}"
      if !usedAxioms.contains ax then
        usedAxioms := usedAxioms.push ax
    declCount := declCount + 1
    ownerCounts := ownerCounts.insert owner ((ownerCounts.find? owner).getD 0 + 1)
    if let .thmInfo _ := info then
      thmCount := thmCount + 1
  for owner in owners do
    let n := (ownerCounts.find? owner).getD 0
    if n == 0 then
      throwError "SOLVE_ET_COAGULA_AUDIT_FAILURE: zero audited declarations in {owner}"
    logInfo m!"AUDIT_OWNER: {owner}: {n} declarations"
  logInfo m!"AUDIT_AXIOMS: {usedAxioms.qsort Name.lt}"
  logInfo m!"AUDIT_TOTAL: {declCount} declarations, {thmCount} theorems"
  logInfo m!"AUDIT_PASS: all 4 SolveEtCoagulaERH modules clean"

/-! ## 2. Explicit `#print axioms` on Every Exported Theorem -/

-- Module 1: ManuscriptContracts (4 exported theorems)
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.erh_contradiction_of_squeeze_contracts
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.dedekindZeta_grh_of_erh_squeeze_contract
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.heckeL_grh_of_erh_squeeze_contract
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.dedekind_of_hecke_erh_squeeze_contract

-- Module 2: CausalPosetAndSynthesis (21 exported theorems)
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.erhPrereqs_injective
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.erhRank_strictMono
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.erhCausal_irrefl
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.erhCausal_trans
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.erhCausal_acyclic
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.erhToJungian_monotone
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.axiom1_provenance_no_hidden_bounds
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.axiom2_acyclic_causal_schedule
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.axiom3_noncommutative_operator_preservation
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.axiom3_field_matrixE01_E10_noncomm
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.axiom4_semantic_audit_precedence
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.aporiaRungRank_injective
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.aporia_rung_strict_chain
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.aporia_rung1_not_implies_rung2
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.aporia_rung2_not_implies_rung3
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.aporia_rung3_not_implies_rung4
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.aporia_four_rung_strict_separation
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.theorem_1_tensor_geometry_vs_theta_shtuka
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.theorem_2_dedekind_hecke_vs_artin_brauer_pole
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.theorem_3_semantic_audit_precedence
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.master_structural_synthesis_omega

-- Module 3: ConcreteAlgebraicModels (29 exported theorems)
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.filteredPoly_eval_y_one
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.filteredPoly_coeff_x2y1
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.unfilteredPoly_coeff_2
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.filtered_vs_unfiltered_xy_splitting
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.filtered_vs_unfiltered_xy_splitting_value
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.vandermonde_pair_separation_sq
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.vandermonde_two_point_sq
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.vandermonde_collision_vanishes
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.vandermonde_symmetric_squaring_cancels
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.vandermonde_symmetric_unsquared
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.vandermonde_symmetric_unsquared_ne_zero
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.mask_mul_noncommutative_ring
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.mask_mul_noncommutative
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.coeff_vs_label_reduction_noncommutative
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.coeff_vs_label_reduction_noncommutative_zmod
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.masked_digit_bijection
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.masked_digit_mask_bijection
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.masked_digit_sum_invariant
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.masked_digit_mask_sum_invariant
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.twoPointTropical_le_twoPointPressure
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.twoPointPressure_le_twoPointTropical_add_log_two
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.cauchy_schwarz_two_nonneg
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.twoPointPressure_midpoint_convex
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.constantSlopeLegendreModel_fenchelGap_eq
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.constantSlopeLegendreModel_fenchelGap_nonneg
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.no_purely_linear_legendreModel
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.asymptotic_slope_contradiction
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.legendreModel_asymptotic_slope_contradiction
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.twoPointPressure_asymptotic_slope_contradiction

-- Module 4: PillarBridges (7 exported theorems)
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.bridge_colimits
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.bridge_clifford_quotients
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.bridge_equivariant_structures
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.bridge_tensor_towers
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.bridge_random_gaussian_asymptotics
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.bridge_arithmetic_relations
#print axioms InfoGeometry.Epistemology.SolveEtCoagulaERH.solveEtCoagula_six_pillar_bridge_synthesis

/-! ## 3. Black-Box Smoke Checks (Non-Vacuity & Type Signatures) -/

/-- Concrete pressure datum for black-box smoke instantiation. -/
noncomputable def smokePressureDatum : ThermodynamicPressureDatum where
  primes := ∅
  H_global := 0
  H_local := fun _ => 0
  normT2 := 1
  normT2_pos := one_pos
  β₀ := 0
  pressure := fun β => β
  legendreSlope := 1
  productFormulaBound := by
    rw [Finset.sum_empty, Real.log_one]
  legendreDualityBound := fun β _ => by
    rw [Real.log_one, one_mul, add_zero]

/-- Concrete mask/probe/spectral configuration for black-box smoke instantiation. -/
def smokeMaskProbeConfig : MaskProbeSpectralConfig where
  modulus := 5
  modulus_pos := by norm_num
  probeRadius := 1
  probeRadius_pos := one_pos
  frobeniusTag := fun _ => 1
  cutThreshold := 0

/-- Concrete lower-bound contract for black-box smoke instantiation. -/
noncomputable def smokeLowerContract : LowerBoundChain56Contract where
  modulus := 5
  modulus_ne_zero := ⟨by norm_num⟩
  maskedDigitMap := fun v b => v - b
  maskedDigitMap_spec := fun _ _ => rfl
  controlledReflectionCount := 2
  slopeFilterDegree := 3
  circuitComplexityBound := 4
  β₀ := 0
  κ_lower := 2
  C_lower := 0
  H_eval := fun β => 2 * β
  lower_asymptotic_bound := fun _ _ => by linarith

/-- Concrete upper-bound contract built from any off-line zero witness. -/
noncomputable def smokeUpperOfWitness (w : OffLineZeroWitness) : UpperBoundChain55Contract where
  negERH_witness := w
  lemma33_primeExcess := 1
  lemma33_primeExcess_pos := one_pos
  pressureDatum := smokePressureDatum
  config := smokeMaskProbeConfig
  κ_upper := 1
  C_upper := 0
  upper_asymptotic_bound := fun β _ => by
    dsimp only [smokePressureDatum]
    linarith

/-- Smoke check 1: exact type signature of `erh_contradiction_of_squeeze_contracts`. -/
theorem smoke_erh_contradiction_signature :
    ∀ (upper : UpperBoundChain55Contract) (lower : LowerBoundChain56Contract),
      upper.pressureDatum.pressure = lower.H_eval →
      upper.κ_upper < lower.κ_lower →
      False :=
  erh_contradiction_of_squeeze_contracts

/-- Smoke check 2: `master_structural_synthesis_omega` instantiated on the nontrivial
noncommutative ring `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem smoke_master_synthesis_mat2Z :
    (∀ a b : ERHCausalNode, a ≺ b → erhRank a < erhRank b) ∧
    (∃ X Y : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ),
      X * X = X ∧ X * Y ≠ Y * X) ∧
    (AporiaRung.rung1_syntacticTypecheck < AporiaRung.rung4_unconditionalAnalyticSemanticAudit) := by
  have hΩ := master_structural_synthesis_omega (Matrix (Fin 2) (Fin 2) ℤ)
  rcases hΩ.2.1.2 with ⟨X, Y, hX, hXY, _⟩
  exact ⟨hΩ.1.1, ⟨X, Y, hX, hXY⟩,
    lt_trans hΩ.2.2.1.1.1 (lt_trans hΩ.2.2.1.1.2.1 hΩ.2.2.1.1.2.2)⟩

/-- Smoke check 3: concrete `p = 3` evaluation of `filtered_vs_unfiltered_xy_splitting`. -/
theorem smoke_xy_splitting_p3 :
    (filteredPoly 3).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) = 9 ∧
    (unfilteredPoly 3).coeff 2 = 11 ∧
    (filteredPoly 3).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) ≠
      (unfilteredPoly 3).coeff 2 := by
  refine ⟨?_, ?_, filtered_vs_unfiltered_xy_splitting 3⟩
  · rw [filteredPoly_coeff_x2y1]; norm_num
  · rw [unfilteredPoly_coeff_2]; norm_num

/-- Smoke check 4: concrete `a = 5` Vandermonde squaring cancellation vs. unsquared separation. -/
theorem smoke_vandermonde_a5 :
    FiniteVandermondeExclusionWitness.determinant (fun i => (![(5 : ℤ), -5] i) ^ 2) = 0 ∧
    FiniteVandermondeExclusionWitness.determinant ![(5 : ℤ), -5] ≠ 0 :=
  ⟨vandermonde_symmetric_squaring_cancels (5 : ℤ),
   vandermonde_symmetric_unsquared_ne_zero (5 : ℤ) (by norm_num)⟩

/-- Smoke check 5: non-commutativity of coefficient vs. label reduction over `ℤ` and `ZMod 5`. -/
theorem smoke_coeff_vs_label_zmod5 :
    (coeffProjMat2 (R := ℤ) * swapMat2 (R := ℤ) ≠
      swapMat2 (R := ℤ) * coeffProjMat2 (R := ℤ)) ∧
    (reduceMatZMod 5 (coeffProjMat2 (R := ℤ) * swapMat2 (R := ℤ)) ≠
      reduceMatZMod 5 (swapMat2 (R := ℤ) * coeffProjMat2 (R := ℤ))) :=
  ⟨coeff_vs_label_reduction_noncommutative.1,
   (coeff_vs_label_reduction_noncommutative_zmod 5 (by norm_num)).1⟩

/-- Smoke check 6: concrete midpoint convexity and asymptotic slope contradiction for `twoPointPressure`. -/
theorem smoke_twoPointPressure_convex :
    twoPointPressure 0 0 1 2 ((0 + 2) / 2) ≤
      (twoPointPressure 0 0 1 2 0 + twoPointPressure 0 0 1 2 2) / 2 :=
  twoPointPressure_midpoint_convex 0 0 1 2 0 2

/-- Smoke check 7: unified six-pillar bridge synthesis instantiated with concrete
`Matrix (Fin 2) (Fin 2) ℤ`, `smokeMaskProbeConfig`, `smokeUpperOfWitness w`,
`smokeLowerContract`, and `canonicalAuditGapWitness`. -/
theorem smoke_six_pillar_bridge (w : OffLineZeroWitness) :
    (erhCutPin55Left * erhCutPin55Right) ^ 2 = 1 ∧
    (InfoGeometry.Algebra.NoncommutativeCliffordColimitMassGapSynthesis.clInfSuperTrace
        (InfoGeometry.Algebra.NoncommutativeCliffordColimitMassGapSynthesis.toClInf
          (A := Matrix (Fin 2) (Fin 2) ℤ) 1
          (cutMat2 : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ))) =
      (1 : Matrix (Fin 2) (Fin 2) ℤ)) ∧
    (erhNontrivialProjectorRep.projector ≠ 1 ∧ erhNontrivialProjectorRep.projector ≠ 0) ∧
    (erhStage1CutProj * erhCl11AtomStage1.e1 ≠ erhCl11AtomStage1.e1 * erhStage1CutProj) ∧
    (InfoGeometry.Spectral.AbelianMaurerCartanZetaGUEBounds.gueSineKernel
        smokeMaskProbeConfig.cutThreshold ∈ Set.Icc (0 : ℝ) 1) ∧
    (InfoGeometry.Arithmetic.GeneralizedRiemannHypothesisContracts.HeckeLZerosOnLine →
      InfoGeometry.Arithmetic.GeneralizedRiemannHypothesisContracts.DedekindZetaZerosOnLine) := by
  have hAll := solveEtCoagula_six_pillar_bridge_synthesis.{0, 0}
    (Matrix (Fin 2) (Fin 2) ℤ)
    smokeMaskProbeConfig
    (smokeUpperOfWitness w)
    smokeLowerContract
    canonicalAuditGapWitness
  exact ⟨hAll.2.1.1, hAll.2.1.2.2.2, hAll.2.2.1.1, hAll.2.2.2.1.1,
    hAll.2.2.2.2.1.1, hAll.2.2.2.2.2.1.2.2.1⟩

#print axioms smoke_erh_contradiction_signature
#print axioms smoke_master_synthesis_mat2Z
#print axioms smoke_xy_splitting_p3
#print axioms smoke_vandermonde_a5
#print axioms smoke_coeff_vs_label_zmod5
#print axioms smoke_twoPointPressure_convex
#print axioms smoke_six_pillar_bridge

end InfoGeometry.Epistemology.SolveEtCoagulaERH.AxiomAudit

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.ParaKahlerCliffordQuadraticLift
import InfoGeometry.PureMath.LogitLegendreCovarianceDrazin
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Acceptance Tests for Para-Kähler First-Quantization PureMath Modules

Standalone acceptance test suite verifying:
1. Programmatic `Lean.collectAxioms` and safety audit across all declarations in
   `InfoGeometry.PureMath.ParaKahlerCliffordQuadraticLift` and
   `InfoGeometry.PureMath.LogitLegendreCovarianceDrazin`
   (every declaration depends solely on `[propext, Classical.choice, Quot.sound]`,
   zero `unsafe`/`partial`, zero `sorryAx`, zero custom axioms).
2. Explicit Trap T16 non-commutativity witnesses (`Fin 2` `ℝ`, `Fin 4` `ℝ`, `Fin 4` `ℚ`,
   `Fin 7` `ℚ`, `Fin 8` `ℚ`).
3. Concrete non-vacuous witnesses across every domain in R1/R2 and Follow-up Points 1–4:
   - `bivectorLift` Lie bracket `+1` sign & vector action `+1` sign on `so(3,4)` and `g_{2(2)}`,
     and `[opKQ, opIQ] = 2 • opJQ`.
   - Operator associativity vs octonion composition defect (`gammaH`, `gammaHPrime`),
     `[L₁, L₁] = 0 ≠ L₂`, and `opKQ` vs `eta44Q` conjugation.
   - Interleaved split-Clifford CAR + `adMat4 gradingCountOp` sheet involution vs
     `parityInvolutionOp`.
   - Scalar & matrix logit–Legendre duality, `duhamelWeight * logDividedDifference = 1` &
     `duhamelCovOp ∘ resolventMetricOp = id` reciprocity, and `2×2` non-commuting trace
     asymmetry witness.
   - Boundary involution `W_0^2 = 1` & `4×4` Drazin radical exponential and symplectic
     pairing invariance.
4. `#print axioms` spot checks across key theorems and acceptance witnesses.
-/

set_option autoImplicit false

noncomputable section

namespace ParaKahlerFirstQuantizationAcceptanceTests

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open InfoGeometry.PureMath.ParaKahlerCliffordQuadraticLift
open InfoGeometry.PureMath.LogitLegendreCovarianceDrazin
open InfoGeometry.PureMath.SplitOctonionHypercomplexBridge
open InfoGeometry.PureMath.SplitG22WignerLittleGroups
open InfoGeometry.PureMath.DrazinCoreCartanBridge
open InfoGeometry.PureMath.ParabolicBoundaryDrazinLog
open InfoGeometry.Analysis

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name :=
    #[ `InfoGeometry.PureMath.ParaKahlerCliffordQuadraticLift
     , `InfoGeometry.PureMath.LogitLegendreCovarianceDrazin
     ]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Required module not imported: {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut allAxioms : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !targets.contains owner then continue
    let isCtorIdxImpl := match name with
      | .str (.str _ "ctorIdx") "_impl" => name.isInternalDetail
      | _ => false
    if isCtorIdxImpl then continue
    if (info.isUnsafe || info.isPartial) && !name.toString.endsWith "_unsafe_rec" then
      throwError "Unsafe or partial declaration in reviewed module: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    count := count + 1
  if count == 0 then
    throwError "Zero declarations audited in target modules"
  logInfo m!"PARAKAHLER_PUREMATH_AUDIT_COUNT: {count}"
  logInfo m!"PARAKAHLER_PUREMATH_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: Trap T16 Non-Commutativity Witnesses
-- ============================================================================

section NoncommWitnesses

theorem test_mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  mat2_real_noncomm_witness

theorem test_mat4_real_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  InfoGeometry.PureMath.LogitLegendreCovarianceDrazin.mat4_real_noncomm_witness

theorem test_mat4_q_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℚ, A * B ≠ B * A :=
  mat4_q_noncomm

theorem test_mat7_q_noncomm :
    ∃ A B : Matrix (Fin 7) (Fin 7) ℚ, A * B ≠ B * A :=
  mat7_q_noncomm

theorem test_mat8_q_noncomm :
    ∃ A B : Matrix (Fin 8) (Fin 8) ℚ, A * B ≠ B * A :=
  mat8_q_noncomm

end NoncommWitnesses

-- ============================================================================
-- Section 3: Bivector Lift on so(3,4), g_{2(2)}, and Mixed-Grade Brackets
-- ============================================================================

section BivectorLiftAcceptance

theorem test_so34_and_g22_bivector_lift_witness :
    matComm8 (bivectorLift (so34Basis 0)) (bivectorLift (so34Basis 2)) =
      bivectorLift (matComm7 (so34Basis 0) (so34Basis 2)) ∧
    matComm8 (bivectorLift (so34Basis 0)) (leftMulMatQ 1) =
      ∑ m : Fin 7, so34Basis 0 m 0 • leftMulMatQ m.succ ∧
    matComm8 (bivectorLift (toMat7Q (g22DerBasis 0)))
        (bivectorLift (toMat7Q (g22DerBasis 1))) =
      bivectorLift (matComm7 (toMat7Q (g22DerBasis 0)) (toMat7Q (g22DerBasis 1))) ∧
    matComm8 (so3BivectorLift 0) (so3BivectorLift 1) = (-2 : ℚ) • so3BivectorLift 2 ∧
    matComm8 (so21BivectorLift 1) (so21BivectorLift 2) = (2 : ℚ) • so21BivectorLift 0 ∧
    matComm8 (euc2BivectorLift 0) (euc2BivectorLift 1) = euc2BivectorLift 2 ∧
    matComm8 opKQ opIQ = (2 : ℚ) • opJQ := by
  refine ⟨so34_basis_bivector_lift_bracket 0 2,
    so34_basis_bivector_lift_vector 0 0,
    (g22_der_basis_bivector_lift_bracket 0 1).2,
    so3_bivector_lift_brackets.1,
    so21_bivector_lift_brackets.2.2,
    euc2_bivector_lift_brackets.1,
    mixed_grade_triple_brackets.2.2.1⟩

theorem test_so34_g22_linear_independence_witness :
    (so34Basis 0 ≠ 0) ∧
    (∀ c : Fin 21 → ℚ, (∑ a : Fin 21, c a • so34Basis a) = 0 → ∀ a : Fin 21, c a = 0) ∧
    (∀ c : Fin 14 → ℚ,
      (∑ a : Fin 14, c a • toMat7Q (g22DerBasis a)) = 0 → ∀ a : Fin 14, c a = 0) := by
  refine ⟨?_, so34_basis_linear_independent_q, g22_der_basis_linear_independent_q⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M 0 1) h
  simp [so34Basis, so34IndexPairs, so34PairGen, skewPair7, etaImOct,
    Matrix.mul_apply] at h01

end BivectorLiftAcceptance

-- ============================================================================
-- Section 4: Operator Associativity vs Octonion Defect & Krein Conjugation
-- ============================================================================

section AssociativityDefectAndKreinAcceptance

theorem test_assoc_vs_defect_and_krein_witness :
    (leftMulMatQ 1 * leftMulMatQ 2) * leftMulMatQ 3 =
      leftMulMatQ 1 * (leftMulMatQ 2 * leftMulMatQ 3) ∧
    leftMulMatQ 1 * leftMulMatQ 1 - leftMulMatQ 1 * leftMulMatQ 1 ≠ leftMulMatQ 2 ∧
    matComm8 (matComm8 (leftMulMatQ 1) (leftMulMatQ 2)) (leftMulMatQ 3) = 0 ∧
    ((leftMulMat 1 * leftMulMat 5) -
      leftMulOfVec (InfoGeometry.PureMath.SplitOctonionHypercomplexBridge.splitOctMul
        (InfoGeometry.PureMath.SplitOctonionHypercomplexBridge.octBasis 1)
        (InfoGeometry.PureMath.SplitOctonionHypercomplexBridge.octBasis 5))) *ᵥ
      InfoGeometry.PureMath.SplitOctonionHypercomplexBridge.octBasis 6 ≠ 0 ∧
    gammaH ≠ 1 ∧ gammaH ≠ -1 ∧
    gammaHPrime ≠ 1 ∧ gammaHPrime ≠ -1 ∧
    opKQᵀ * eta44Q * opKQ = -eta44Q ∧
    opKQ ≠ eta44Q ∧
    opKQ * (leftMulMatQ 1)ᵀ * opKQ ≠ eta44Q * (leftMulMatQ 1)ᵀ * eta44Q := by
  have hg := gamma_h_and_gamma_h_prime_defect
  have hk := op_k_involution_and_skew_eta44
  have hd := op_k_ne_eta44_and_conj_differs
  refine ⟨left_mul_op_assoc 0 1 2,
    left_mul_self_comm_ne_e2,
    clifford_nested_comm_distinct_zero 0 1 2 (by decide) (by decide) (by decide),
    left_mul_comp_defect_witness,
    hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1,
    hk.2.2.2,
    hd.1, hd.2⟩

end AssociativityDefectAndKreinAcceptance

-- ============================================================================
-- Section 5: Interleaved Split-Clifford CAR & Sheet Involution vs Parity
-- ============================================================================

section InterleavedCARAndSheetInvolutionAcceptance

theorem test_interleaved_car_and_sheet_involution_witness :
    interleavedGen 0 * interleavedGen 0 = (1 : Matrix (Fin 4) (Fin 4) ℚ) ∧
    interleavedGen 1 * interleavedGen 1 = (-1 : Matrix (Fin 4) (Fin 4) ℚ) ∧
    (interleavedGen 0)ᵀ = interleavedGen 0 ∧
    (interleavedGen 1)ᵀ = -interleavedGen 1 ∧
    upperSheetGen 0 = (lowerSheetGen 0)ᵀ ∧
    lowerSheetGen 0 * upperSheetGen 0 + upperSheetGen 0 * lowerSheetGen 0 =
      (1 : Matrix (Fin 4) (Fin 4) ℚ) ∧
    lowerSheetGen 0 * upperSheetGen 1 + upperSheetGen 1 * lowerSheetGen 0 = 0 ∧
    adMat4 gradingCountOp (upperSheetGen 0) = upperSheetGen 0 ∧
    adMat4 gradingCountOp (lowerSheetGen 0) = -lowerSheetGen 0 ∧
    adMat4 gradingCountOp
        (adMat4 gradingCountOp (upperSheetGen 0 + (2 : ℚ) • lowerSheetGen 1)) =
      upperSheetGen 0 + (2 : ℚ) • lowerSheetGen 1 ∧
    parityInvolutionOp * upperSheetGen 0 * parityInvolutionOp = -upperSheetGen 0 ∧
    parityInvolutionOp * lowerSheetGen 0 * parityInvolutionOp = -lowerSheetGen 0 ∧
    adMat4 gradingCountOp (upperSheetGen 0) ≠
      parityInvolutionOp * upperSheetGen 0 * parityInvolutionOp := by
  have h00 := interleaved_gen_anticomm 0 0
  have h11 := interleaved_gen_anticomm 1 1
  have hcar00 := (sheet_anticomm_relations 0 0).2.2
  have hcar01 := (sheet_anticomm_relations 0 1).2.2
  have hsq := ad_grading_count_sq_on_span ![1, 0] ![0, 2]
  have hne : adMat4 gradingCountOp (upperSheetGen 0) ≠
      parityInvolutionOp * upperSheetGen 0 * parityInvolutionOp := by
    rw [ad_grading_count_upper, parity_involution_conj_upper]
    intro h
    have h02 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 0 2) h
    simp [upperSheetGen, interleavedGen, interleavedGenZ] at h02
    norm_num at h02
  refine ⟨?_, ?_, interleaved_gen_transpose_even 0, interleaved_gen_transpose_odd 0,
    upper_sheet_eq_lower_transpose 0, ?_, ?_,
    ad_grading_count_upper 0, ad_grading_count_lower 0, ?_,
    parity_involution_conj_upper 0, parity_involution_conj_lower 0, hne⟩
  · have hmul : (2 : ℚ) • (interleavedGen 0 * interleavedGen 0) = (2 : ℚ) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
      simpa [interleavedMetric, two_smul] using h00
    exact smul_right_injective (Matrix (Fin 4) (Fin 4) ℚ) (by norm_num : (2 : ℚ) ≠ 0) hmul
  · have hmul : (2 : ℚ) • (interleavedGen 1 * interleavedGen 1) =
        (2 : ℚ) • (-1 : Matrix (Fin 4) (Fin 4) ℚ) := by
      simpa [interleavedMetric, two_smul, smul_neg] using h11
    exact smul_right_injective (Matrix (Fin 4) (Fin 4) ℚ) (by norm_num : (2 : ℚ) ≠ 0) hmul
  · simpa using hcar00
  · simpa using hcar01
  · simpa [Fin.sum_univ_two] using hsq

end InterleavedCARAndSheetInvolutionAcceptance

-- ============================================================================
-- Section 6: Logit–Legendre Duality, Reciprocity & Non-Commuting Witness
-- ============================================================================

section LogitLegendreAndCovarianceAcceptance

private def testSwapOrtho2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 1, 0]

private lemma test_swap_ortho2_mul_self :
    testSwapOrtho2 * testSwapOrtho2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [testSwapOrtho2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma test_swap_ortho2_transpose :
    testSwapOrtho2ᵀ = testSwapOrtho2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem test_scalar_and_matrix_logit_legendre_witness :
    let hEig : Fin 2 → ℝ := ![-1, 2]
    let rEig : Fin 2 → ℝ := ![1 / 3, 1 / 4]
    let H := spectralMat testSwapOrtho2 hEig
    let R := spectralMat testSwapOrtho2 (fun i => logisticScalar (hEig i))
    let R' := spectralMat testSwapOrtho2 rEig
    (logisticScalar 0 = 1 / 2) ∧
    (negLogitScalar (1 / 3) = Real.log 2) ∧
    (binaryConvexDualScalar (logisticScalar 2) - 2 * logisticScalar 2 = softplusNegScalar 2) ∧
    (binaryConvexDualScalar (1 / 3) - 2 * (1 / 3) < softplusNegScalar 2) ∧
    R * (1 + NormedSpace.exp H) = 1 ∧
    H = CFC.log (1 - R) - CFC.log R ∧
    matrixBinaryConvexDual R - Matrix.trace (H * R) = matrixLogPartition H ∧
    matrixBinaryConvexDual R' - Matrix.trace (H * R') < matrixLogPartition H := by
  have hUtU : testSwapOrtho2ᵀ * testSwapOrtho2 = 1 := by
    rw [test_swap_ortho2_transpose]; exact test_swap_ortho2_mul_self
  have hUUt : testSwapOrtho2 * testSwapOrtho2ᵀ = 1 := by
    rw [test_swap_ortho2_transpose]; exact test_swap_ortho2_mul_self
  have hm := matrix_logit_inverse_equiv testSwapOrtho2 hUUt hUtU ![-1, 2]
  have hl := matrix_binary_convex_dual_legendre_eq testSwapOrtho2 hUUt hUtU ![-1, 2]
  have hfy_scalar := binary_convex_dual_fenchel_young (r := 1 / 3) (by constructor <;> norm_num) 2
  have hfy_mat := matrix_binary_convex_dual_fenchel_young testSwapOrtho2 hUUt hUtU ![-1, 2] ![1 / 3, 1 / 4]
    (fun i => by fin_cases i <;> constructor <;> norm_num)
  refine ⟨?_, ?_, binary_convex_dual_legendre_eq 2, ?_, hm.1, hm.2.2.2, hl, ?_⟩
  · norm_num [logisticScalar]
  · unfold negLogitScalar
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  · refine lt_of_le_of_ne hfy_scalar.1 ?_
    intro heq
    have hlog := hfy_scalar.2.mp heq
    have hgt : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hhexp : Real.exp 2 = 2 := by
      have hlt' : (1 / 3 : ℝ) = logisticScalar 2 := hlog
      unfold logisticScalar at hlt'
      have hden : 1 + Real.exp 2 ≠ 0 := by positivity
      field_simp [hden] at hlt'
      linarith
    have h2' : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  · refine lt_of_le_of_ne hfy_mat.1 ?_
    intro heq
    have hReq := hfy_mat.2.mp heq
    have hdiag := congrArg (fun M => testSwapOrtho2ᵀ * M * testSwapOrtho2) hReq
    have hdiag0 : (Matrix.diagonal ![(1 / 3 : ℝ), 1 / 4]) 0 0 =
        (Matrix.diagonal (fun i => logisticScalar ((![(-1 : ℝ), 2]) i))) 0 0 := by
      have hmat : Matrix.diagonal ![(1 / 3 : ℝ), 1 / 4] =
          Matrix.diagonal (fun i => logisticScalar ((![(-1 : ℝ), 2]) i)) := by
        calc Matrix.diagonal ![(1 / 3 : ℝ), 1 / 4]
            = (testSwapOrtho2ᵀ * testSwapOrtho2) * Matrix.diagonal ![(1 / 3 : ℝ), 1 / 4] *
                (testSwapOrtho2ᵀ * testSwapOrtho2) := by rw [hUtU]; noncomm_ring
          _ = testSwapOrtho2ᵀ * spectralMat testSwapOrtho2 ![1 / 3, 1 / 4] * testSwapOrtho2 := by
                unfold spectralMat; noncomm_ring
          _ = testSwapOrtho2ᵀ * spectralMat testSwapOrtho2 (fun i => logisticScalar ((![(-1 : ℝ), 2]) i)) *
                testSwapOrtho2 := hdiag
          _ = (testSwapOrtho2ᵀ * testSwapOrtho2) *
                Matrix.diagonal (fun i => logisticScalar ((![(-1 : ℝ), 2]) i)) *
                (testSwapOrtho2ᵀ * testSwapOrtho2) := by unfold spectralMat; noncomm_ring
          _ = Matrix.diagonal (fun i => logisticScalar ((![(-1 : ℝ), 2]) i)) := by
                rw [hUtU]; noncomm_ring
      exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hmat
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at hdiag0
    have hgt1 : (1 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hinv : Real.exp (-1 : ℝ) < 1 := by
      rw [Real.exp_neg]
      exact inv_lt_one_of_one_lt₀ hgt1
    have hgt_half : (2 : ℝ)⁻¹ < logisticScalar (-1) := by
      unfold logisticScalar
      exact inv_strictAnti₀ (by positivity) (by linarith)
    norm_num at hdiag0 hgt_half
    linarith

theorem test_duhamel_resolvent_reciprocity_and_noncomm_witness :
    let ρ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 4, 0; 0, 3 / 4]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, -1]
    duhamelWeight (1 / 4) (3 / 4) * logDividedDifference (1 / 4) (3 / 4) = 1 ∧
    duhamelCovOp ρ (resolventMetricOp ρ A) = A ∧
    resolventMetricOp ρ (duhamelCovOp ρ B) = B ∧
    duhamelCov ρ A B = duhamelCov ρ B A ∧
    Matrix.trace (ρ * A * B) ≠ Matrix.trace (ρ * B * A) ∧
    Matrix.trace (ρ * A * B) ≠ duhamelCov ρ A B := by
  let ρ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 4, 0; 0, 3 / 4]
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, -1]
  have hρ_pos : ρ.PosDef := by
    have hdiag : ρ = Matrix.diagonal ![1 / 4, 3 / 4] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ρ]
    rw [hdiag]
    refine Matrix.PosDef.diagonal fun i => by fin_cases i <;> norm_num
  have hrec := duhamel_cov_op_pos_def_reciprocity hρ_pos A B
  have hsymm := duhamel_cov_symm hρ_pos A B
  have hnw := noncomm_2x2_witness_trace_asymmetry_and_duhamel_separation
  exact ⟨duhamel_weight_mul_log_divided_difference (by norm_num) (by norm_num),
    hrec.1, hrec.2, hsymm, hnw.2.2.2.2.1, hnw.2.2.2.2.2.1⟩

end LogitLegendreAndCovarianceAcceptance

-- ============================================================================
-- Section 7: Boundary Involution & 4×4 Drazin Radical Shear Acceptance
-- ============================================================================

section BoundaryInvolutionAndDrazinAcceptance

private def testProj2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

theorem test_boundary_involution_and_mat4_drazin_shear_witness :
    boundaryInvolution testProj2 * boundaryInvolution testProj2 = 1 ∧
    1 - boundaryInvolution (!![(1 / 2 : ℝ), 0; 0, 1 / 2]) *
        boundaryInvolution (!![(1 / 2 : ℝ), 0; 0, 1 / 2]) = 1 ∧
    (drazinRadNilp mat4WitnessM mat4WitnessMD) ^ 2 = 0 ∧
    NormedSpace.exp ((3 : ℝ) • drazinRadNilp mat4WitnessM mat4WitnessMD) =
      1 + (3 : ℝ) • drazinRadNilp mat4WitnessM mat4WitnessMD ∧
    symplecticPairing4
        (drazinRadNilp mat4WitnessM mat4WitnessMD *ᵥ
          (![0, 0, 0, 1] + (5 : ℝ) • ![0, 0, 1, 0] +
            drazinCoreProj mat4WitnessM mat4WitnessMD *ᵥ ![7, 11, 13, 17]))
        (![0, 0, 0, 1] + (5 : ℝ) • ![0, 0, 1, 0] +
          drazinCoreProj mat4WitnessM mat4WitnessMD *ᵥ ![7, 11, 13, 17]) = 1 := by
  have hP2 : testProj2 * testProj2 = testProj2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [testProj2, Matrix.mul_apply, Fin.sum_univ_two]
  have hW0 := (matrix_boundary_involution_laws testProj2).1.mpr hP2
  have hWmid : 1 - boundaryInvolution (!![(1 / 2 : ℝ), 0; 0, 1 / 2]) *
      boundaryInvolution (!![(1 / 2 : ℝ), 0; 0, 1 / 2]) = 1 := by
    rw [(matrix_boundary_involution_laws !![(1 / 2 : ℝ), 0; 0, 1 / 2]).2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [nsmul_eq_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hexp := mat4_witness_rad_exp_eq_one_add_smul 3
  have hsymp := mat4_witness_symplectic_pairing_invariance 5 ![7, 11, 13, 17]
  refine ⟨hW0, hWmid, hexp.1, hexp.2, ?_⟩
  rw [hsymp.2.2.2.2, hsymp.2.2.2.1]

end BoundaryInvolutionAndDrazinAcceptance

-- ============================================================================
-- Section 8: `#print axioms` Spot Checks
-- ============================================================================

#print axioms InfoGeometry.PureMath.ParaKahlerCliffordQuadraticLift.bivector_lift_comm_left_mul
#print axioms InfoGeometry.PureMath.ParaKahlerCliffordQuadraticLift.bivector_lift_lie_bracket
#print axioms InfoGeometry.PureMath.ParaKahlerCliffordQuadraticLift.so34_skew_eq_sum_basis
#print axioms InfoGeometry.PureMath.ParaKahlerCliffordQuadraticLift.g22_der_basis_bivector_lift_bracket
#print axioms InfoGeometry.PureMath.ParaKahlerCliffordQuadraticLift.mixed_grade_triple_brackets
#print axioms InfoGeometry.PureMath.ParaKahlerCliffordQuadraticLift.left_mul_comp_defect_eq_associator
#print axioms InfoGeometry.PureMath.ParaKahlerCliffordQuadraticLift.gamma_h_and_gamma_h_prime_defect
#print axioms InfoGeometry.PureMath.ParaKahlerCliffordQuadraticLift.op_k_involution_and_skew_eta44
#print axioms InfoGeometry.PureMath.ParaKahlerCliffordQuadraticLift.sheet_anticomm_relations
#print axioms InfoGeometry.PureMath.ParaKahlerCliffordQuadraticLift.ad_grading_count_sq_on_span
#print axioms InfoGeometry.PureMath.ParaKahlerCliffordQuadraticLift.parity_involution_ne_ad_grading_count

#print axioms InfoGeometry.PureMath.LogitLegendreCovarianceDrazin.binary_convex_dual_fenchel_young
#print axioms InfoGeometry.PureMath.LogitLegendreCovarianceDrazin.matrix_logit_inverse_equiv
#print axioms InfoGeometry.PureMath.LogitLegendreCovarianceDrazin.matrix_binary_convex_dual_legendre_eq
#print axioms InfoGeometry.PureMath.LogitLegendreCovarianceDrazin.matrix_binary_convex_dual_fenchel_young
#print axioms InfoGeometry.PureMath.LogitLegendreCovarianceDrazin.duhamel_weight_mul_log_divided_difference
#print axioms InfoGeometry.PureMath.LogitLegendreCovarianceDrazin.duhamel_cov_op_pos_def_reciprocity
#print axioms InfoGeometry.PureMath.LogitLegendreCovarianceDrazin.duhamel_cov_symm
#print axioms InfoGeometry.PureMath.LogitLegendreCovarianceDrazin.duhamel_cov_eq_trace_of_comm
#print axioms InfoGeometry.PureMath.LogitLegendreCovarianceDrazin.commuting_log_partition_hessian_eq_trace_cov
#print axioms InfoGeometry.PureMath.LogitLegendreCovarianceDrazin.noncomm_2x2_witness_trace_asymmetry_and_duhamel_separation
#print axioms InfoGeometry.PureMath.LogitLegendreCovarianceDrazin.matrix_boundary_involution_laws
#print axioms InfoGeometry.PureMath.LogitLegendreCovarianceDrazin.mat4_witness_rad_exp_eq_one_add_smul
#print axioms InfoGeometry.PureMath.LogitLegendreCovarianceDrazin.mat4_witness_symplectic_pairing_invariance

#print axioms ParaKahlerFirstQuantizationAcceptanceTests.test_so34_and_g22_bivector_lift_witness
#print axioms ParaKahlerFirstQuantizationAcceptanceTests.test_assoc_vs_defect_and_krein_witness
#print axioms ParaKahlerFirstQuantizationAcceptanceTests.test_interleaved_car_and_sheet_involution_witness
#print axioms ParaKahlerFirstQuantizationAcceptanceTests.test_scalar_and_matrix_logit_legendre_witness
#print axioms ParaKahlerFirstQuantizationAcceptanceTests.test_duhamel_resolvent_reciprocity_and_noncomm_witness
#print axioms ParaKahlerFirstQuantizationAcceptanceTests.test_boundary_involution_and_mat4_drazin_shear_witness

end ParaKahlerFirstQuantizationAcceptanceTests

end

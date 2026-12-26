/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.PureMath.ErlangenLogPotentialOrder01
import InfoGeometry.PureMath.ErlangenMetricAndKahlersOrder2
import InfoGeometry.PureMath.HessianCurvatureJordan
import InfoGeometry.PureMath.ParabolicBoundaryDrazinLog
import MathArchetypes
import Lean.Util.CollectAxioms

/-!
# Challenger Boundary & Anti-Vacuity Probes: Erlangen Program Orders 0–3 & Singular Boundary

Orthogonal Gate 2 empirical probe and regression suite verifying non-trivial boundary,
non-commuting, outside-unit-ball, non-diagonal SPD, negative-determinant congruence,
Krein `(1,1)` boost, index-2 Drazin non-unit core logarithm, and anti-vacuity inhabitants
across L1–L4 and `MathArchetypes.HessianCurvatureJordan`.
-/

set_option autoImplicit false

noncomputable section

namespace ErlangenChallengerProbes

open Filter Matrix
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator Topology InfoGeometryJordan

open InfoGeometry.Jordan
open InfoGeometry.Core
open InfoGeometry.PureMath
open InfoGeometry.Architecture.MatrixSymmetricCone
open InfoGeometry.PureMath.SymmetricConeCayleyLegendre
open InfoGeometry.PureMath.ErlangenLogPotentialOrder01
open InfoGeometry.PureMath.ErlangenMetricAndKahlersOrder2
open InfoGeometry.PureMath.HessianCurvatureJordan
open InfoGeometry.PureMath.ParabolicBoundaryDrazinLog
open InfoGeometry.PureMath.TripotentCliffordKrein
open InfoGeometry.Erlangen.ThompsonSymmetricConeMetric
open InfoGeometry.Statistical
open InfoGeometry.Modular.AmariChentsovDualConnections
open InfoGeometry.Analysis
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Tripotent5FrameDynamics

-- ============================================================================
-- Section 0: Trap T16 Non-Commutativity Witnesses
-- ============================================================================

section TrapT16Witnesses

theorem probe_t16_mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ErlangenLogPotentialOrder01.mat2_real_noncomm_witness

theorem probe_t16_mat2_complex_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  ErlangenMetricAndKahlersOrder2.mat2_complex_noncomm_witness

theorem probe_t16_mat3_real_noncomm :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  ParabolicBoundaryDrazinLog.mat3_real_noncomm_witness

theorem probe_t16_mat4_real_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  ParabolicBoundaryDrazinLog.mat4_real_noncomm_witness

theorem probe_t16_mat_block22_real_noncomm :
    ∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ, A * B ≠ B * A :=
  ParabolicBoundaryDrazinLog.mat_block22_real_noncomm_witness

end TrapT16Witnesses

-- ============================================================================
-- Shared Concrete Non-Diagonal Fixtures
-- ============================================================================

section Fixtures

private def spd2Mat : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

private lemma spd2_mat_symm : spd2Mat.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spd2Mat]

private lemma spd2_mat_pos_def : spd2Mat.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos spd2_mat_symm fun x hx => ?_
  have hquad : star x ⬝ᵥ spd2Mat *ᵥ x = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
    simp only [star_trivial, spd2Mat, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hquad]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> [exact h.1; exact h.2]
  rcases hne with h0 | h1
  · have hp : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
    linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
  · have hp : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
    linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

private def spd2Probe : SPD 2 where
  mat := spd2Mat
  symm := spd2_mat_symm
  pos := spd2_mat_pos_def

private def symmU2Mat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
private def symmV2Mat : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private lemma symmU2_isSymm : symmU2Mat.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symmU2Mat]

private lemma symmV2_isSymm : symmV2Mat.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symmV2Mat]

private def symmU2 : SymmMat 2 := ⟨symmU2Mat, symmU2_isSymm⟩
private def symmV2 : SymmMat 2 := ⟨symmV2Mat, symmV2_isSymm⟩

end Fixtures

-- ============================================================================
-- Probe 1: Order 0 (det g < 0 Congruence, Krein (1,1) Boost, Explicit Factor)
-- ============================================================================

section Probe1Order0

private def glNegDetShear : GL (Fin 2) ℝ :=
  ⟨!![1, 2; 1, -1], !![(1 / 3 : ℝ), 2 / 3; 1 / 3, -(1 / 3)],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

private def glTransFactor2 : GL (Fin 2) ℝ :=
  ⟨!![1, 1; 1, 2], !![2, -1; -1, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

private def spd235Mat : Matrix (Fin 2) (Fin 2) ℝ := !![2, 3; 3, 5]

private lemma spd235_pos_def : spd235Mat.PosDef := by
  have hsymm : spd235Mat.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [spd235Mat]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx => ?_
  have hquad : star x ⬝ᵥ spd235Mat *ᵥ x = (x 0 + 2 * x 1) ^ 2 + (x 0 + x 1) ^ 2 := by
    simp only [star_trivial, spd235Mat, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hquad]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> [exact h.1; exact h.2]
  by_cases h01 : x 0 + x 1 = 0
  · have hx1 : x 1 ≠ 0 := by
      rcases hne with h0 | h1
      · intro hx1; apply h0; linarith
      · exact h1
    have hsq : 0 < (x 0 + 2 * x 1) ^ 2 := by
      rw [show x 0 + 2 * x 1 = (x 0 + x 1) + x 1 by ring, h01, zero_add]
      exact sq_pos_of_ne_zero hx1
    linarith [sq_nonneg (x 0 + x 1)]
  · have hsq : 0 < (x 0 + x 1) ^ 2 := sq_pos_of_ne_zero h01
    linarith [sq_nonneg (x 0 + 2 * x 1)]

private def spd235 : SPD 2 where
  mat := spd235Mat
  symm := spd235_pos_def.isHermitian
  pos := spd235_pos_def

theorem probe1_order0_neg_det_congruence :
    glNegDetShear.val.det = -3 ∧
    glNegDetShear.val.det < 0 ∧
    (glNegDetShear • spd2Probe).mat = !![(14 : ℝ), -1; -1, 2] ∧
    (glNegDetShear • spd2Probe).mat.det = 27 ∧
    negLogDetReal (glNegDetShear • spd2Probe) =
      negLogDetReal spd2Probe - 2 * Real.log 3 ∧
    Matrix.trace (hatPhi (glNegDetShear • spd2Probe)) =
      negLogDetReal (glNegDetShear • spd2Probe) := by
  have hdet_g : glNegDetShear.val.det = -3 := by
    simp only [glNegDetShear, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hmat : (glNegDetShear • spd2Probe).mat = !![(14 : ℝ), -1; -1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [smul_spd_mat, glNegDetShear, spd2Probe, spd2Mat, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  have hdet_gx : (glNegDetShear • spd2Probe).mat.det = 27 := by
    rw [hmat]
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hcongr := neg_log_det_real_congr glNegDetShear spd2Probe
  rw [hdet_g, show |(-3 : ℝ)| = 3 by norm_num] at hcongr
  exact ⟨hdet_g, by linarith, hmat, hdet_gx, hcongr,
    trace_hat_phi_eq_neg_log_det (glNegDetShear • spd2Probe)⟩

theorem probe1_order0_krein11_boost_and_reflection :
    let γ₁₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let Rboost : GL (Fin 2) ℝ :=
      ⟨!![(13 / 5 : ℝ), 12 / 5; 12 / 5, 13 / 5],
       !![(13 / 5 : ℝ), -(12 / 5); -(12 / 5), 13 / 5],
       by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two],
       by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩
    let Rrefl : GL (Fin 2) ℝ :=
      ⟨!![(5 / 4 : ℝ), -(3 / 4); 3 / 4, -(5 / 4)],
       !![(5 / 4 : ℝ), -(3 / 4); 3 / 4, -(5 / 4)],
       by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two],
       by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩
    Rboost ∈ kreinStabilizerSubgroup γ₁₁ ∧
    Rboost ∉ orthogonalSubgroup 2 ∧
    Rrefl ∈ kreinStabilizerSubgroup γ₁₁ ∧
    Rrefl ∉ orthogonalSubgroup 2 ∧
    Rrefl.val.det = -1 ∧
    kreinAdjoint γ₁₁ Rboost.inv * Rboost.inv = 1 := by
  intro γ₁₁ Rboost Rrefl
  have hγ_sq : γ₁₁ * γ₁₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [γ₁₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hγ_symm : γ₁₁ᵀ = γ₁₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [γ₁₁]
  have hB : Rboost ∈ kreinStabilizerSubgroup γ₁₁ := by
    change Rboost.val * γ₁₁ * Rboost.valᵀ = γ₁₁
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Rboost, γ₁₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hB_notO : Rboost ∉ orthogonalSubgroup 2 := by
    intro h
    change Rboost.val * Rboost.valᵀ = 1 at h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    norm_num [Rboost, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hR : Rrefl ∈ kreinStabilizerSubgroup γ₁₁ := by
    change Rrefl.val * γ₁₁ * Rrefl.valᵀ = γ₁₁
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Rrefl, γ₁₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hR_notO : Rrefl ∉ orthogonalSubgroup 2 := by
    intro h
    change Rrefl.val * Rrefl.valᵀ = 1 at h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    norm_num [Rrefl, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hdetR : Rrefl.val.det = -1 := by
    norm_num [Rrefl, Matrix.det_fin_two]
  have hunit := ((stabilizer_krein_eq_indefinite_unitary γ₁₁ hγ_sq hγ_symm Rboost).2.1).mp hB
  exact ⟨hB, hB_notO, hR, hR_notO, hdetR, hunit⟩

theorem probe1_order0_explicit_transitivity_nondiag :
    spd235.mat 0 1 ≠ 0 ∧
    glTransFactor2 • SPD.identity 2 = spd235 ∧
    spdEquivQuotientOrthogonal 2 (QuotientGroup.mk glTransFactor2) = spd235 := by
  have hne : spd235.mat 0 1 ≠ 0 := by norm_num [spd235, spd235Mat]
  have hsmul : glTransFactor2 • SPD.identity 2 = spd235 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [smul_spd_identity, glTransFactor2, spd235, spd235Mat,
        Matrix.mul_apply, Fin.sum_univ_two]
  have heq : spdEquivQuotientOrthogonal 2 (QuotientGroup.mk glTransFactor2) = spd235 := by
    change glTransFactor2 • SPD.identity 2 = spd235
    exact hsmul
  exact ⟨hne, hsmul, heq⟩

end Probe1Order0

-- ============================================================================
-- Probe 2: Order 1 (Outside Unit Ball ‖X - 1‖ ≥ 1 & Non-Symmetric g⁻¹ dg)
-- ============================================================================

section Probe2Order1

private def spdOutMat : Matrix (Fin 2) (Fin 2) ℝ := !![4, 1; 1, 4]

private lemma spdOut_pos_def : spdOutMat.PosDef := by
  have hsymm : spdOutMat.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [spdOutMat]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx => ?_
  have hquad : star x ⬝ᵥ spdOutMat *ᵥ x = (x 0 + x 1) ^ 2 + 3 * x 0 ^ 2 + 3 * x 1 ^ 2 := by
    simp only [star_trivial, spdOutMat, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hquad]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> [exact h.1; exact h.2]
  rcases hne with h0 | h1
  · have hp : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
    linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
  · have hp : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
    linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

private def spdOut : SPD 2 where
  mat := spdOutMat
  symm := spdOut_pos_def.isHermitian
  pos := spdOut_pos_def

theorem probe2_order1_outside_unit_ball :
    (1 : ℝ) ≤ ‖spdOutMat - 1‖ ∧
    ¬ ‖spdOutMat - 1‖ < 1 ∧
    HasFDerivWithinAt (fun Y : Matrix (Fin 2) (Fin 2) ℝ => -CFC.log Y)
      (-resolventInvLCLM spdOutMat spdOut_pos_def)
      {Y : Matrix (Fin 2) (Fin 2) ℝ | Y.IsSymm} spdOutMat ∧
    HasFDerivAt
      (fun Y : SymmMatrix 2 => -(⟨CFC.log Y.1, IsSelfAdjoint.log⟩ : SymmMatrix 2))
      (-symmResolventInvLCLM spdOut.pos) ⟨spdOut.mat, spdOut.symm⟩ ∧
    kuboMoriL spdOutMat (resolventInvL spdOutMat symmV2Mat) = symmV2Mat ∧
    resolventInvL spdOutMat (kuboMoriL spdOutMat symmU2Mat) = symmU2Mat ∧
    Matrix.trace (resolventInvL spdOutMat symmU2Mat) = Matrix.trace (spdOutMat⁻¹ * symmU2Mat) := by
  have hnorm_ge3 : (3 : ℝ) ≤ ‖spdOutMat - 1‖ := by
    let T := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (spdOutMat - 1)
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    have hcomp : ‖(T e0) 0‖ ≤ ‖T e0‖ := PiLp.norm_apply_le (T e0) 0
    have hle : ‖T e0‖ ≤ ‖T‖ * ‖e0‖ := T.le_opNorm e0
    have hTe0 : (T e0) 0 = 3 := by
      change ((spdOutMat - 1) *ᵥ Pi.single 0 (1 : ℝ)) 0 = 3
      rw [Matrix.mulVec_single]
      norm_num [spdOutMat]
    rw [hTe0, Real.norm_eq_abs, abs_of_pos (by norm_num)] at hcomp
    rw [he0_norm, mul_one, Matrix.l2_opNorm_toEuclideanCLM] at hle
    exact le_trans hcomp hle
  exact ⟨by linarith, not_lt_of_ge (by linarith : (1 : ℝ) ≤ ‖spdOutMat - 1‖),
    has_fderiv_within_at_neg_cfc_log_all_pos_def spdOut_pos_def,
    has_fderiv_at_neg_cfc_log_symm_matrix spdOut,
    kubo_mori_l_comp_resolvent_inv_l spdOut_pos_def symmV2Mat,
    resolvent_inv_l_comp_kubo_mori_l spdOut_pos_def symmU2Mat,
    trace_resolvent_inv_l_eq spdOut_pos_def symmU2Mat⟩

private def gl2Upper : GL (Fin 2) ℝ :=
  ⟨!![2, 1; 0, 1], !![(1 / 2 : ℝ), -(1 / 2); 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

private def dgNonSymm : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 2, 0]

theorem probe2_order1_non_symm_maurer_cartan_pullback :
    (gl2Upper.inv * dgNonSymm)ᵀ ≠ gl2Upper.inv * dgNonSymm ∧
    gl2Upper.inv * dgNonSymm ≠ dgNonSymm * gl2Upper.inv ∧
    mcSolderForm (gl2Upper.val * gl2Upper.valᵀ)
        (dgNonSymm * gl2Upper.valᵀ + gl2Upper.val * dgNonSymmᵀ) =
      gl2Upper.invᵀ * (gl2Upper.inv * dgNonSymm + (gl2Upper.inv * dgNonSymm)ᵀ) * gl2Upper.valᵀ ∧
    Matrix.trace (mcSolderForm (gl2Upper.val * gl2Upper.valᵀ)
        (dgNonSymm * gl2Upper.valᵀ + gl2Upper.val * dgNonSymmᵀ)) = -2 := by
  have hnonsymm : (gl2Upper.inv * dgNonSymm)ᵀ ≠ gl2Upper.inv * dgNonSymm := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    norm_num [gl2Upper, dgNonSymm, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hnoncomm : gl2Upper.inv * dgNonSymm ≠ dgNonSymm * gl2Upper.inv := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    norm_num [gl2Upper, dgNonSymm, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have htr : 2 * Matrix.trace (gl2Upper.inv * dgNonSymm) = -2 := by
    norm_num [Matrix.trace, Matrix.diag, gl2Upper, dgNonSymm, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hnonsymm, hnoncomm, mc_solder_gram_pullback gl2Upper dgNonSymm,
    (mc_solder_gram_pullback_trace gl2Upper dgNonSymm).trans htr⟩

end Probe2Order1

-- ============================================================================
-- Probe 3: Order 2 (BKM vs Dikin Separation, Collapse, & Triad Non-Degeneracy)
-- ============================================================================

section Probe3Order2

private def diag13Mat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 3]

private lemma diag13_pos_def : diag13Mat.PosDef := by
  have hsymm : diag13Mat.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diag13Mat]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx => ?_
  have hquad : star x ⬝ᵥ diag13Mat *ᵥ x = x 0 ^ 2 + 3 * x 1 ^ 2 := by
    simp only [star_trivial, diag13Mat, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hquad]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> [exact h.1; exact h.2]
  rcases hne with h0 | h1
  · have hp : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
    linarith [sq_nonneg (x 1)]
  · have hp : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
    linarith [sq_nonneg (x 0)]

private def diag13SPD : SPD 2 where
  mat := diag13Mat
  symm := diag13_pos_def.isHermitian
  pos := diag13_pos_def

private lemma diag13_resolvent_explicit {s : ℝ} (hs : 0 ≤ s) :
    (diag13Mat + s • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      !![(1 + s)⁻¹, 0; 0, (3 + s)⁻¹] := by
  have h1 : 1 + s ≠ 0 := by linarith [hs]
  have h3 : 3 + s ≠ 0 := by linarith [hs]
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diag13Mat, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ h1, mul_inv_cancel₀ h3]

private lemma bkm_diag13_symmV2_eq_log3 :
    bkmMetricResolvent diag13Mat symmV2Mat symmV2Mat = Real.log 3 := by
  let L_V : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    (realMatrixTraceCLM 2).comp (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ) symmV2Matᵀ)
  have hint := InfoGeometry.PureMath.ErlangenLogPotentialOrder01.integrable_on_resolvent_inv_integrand
    diag13_pos_def symmV2Mat
  have h1 : bkmMetricResolvent diag13Mat symmV2Mat symmV2Mat =
      ∫ s in Set.Ioi (0 : ℝ),
        Matrix.trace (symmV2Matᵀ * ((diag13Mat + s • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *
          symmV2Mat * (diag13Mat + s • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹)) := by
    unfold bkmMetricResolvent resolventInvL
    exact (L_V.integral_comp_comm hint).symm
  rw [h1]
  have hpt : Set.EqOn
      (fun s : ℝ => Matrix.trace (symmV2Matᵀ * ((diag13Mat + s • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *
        symmV2Mat * (diag13Mat + s • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹)))
      (fun s : ℝ => (2 : ℝ) * (1 / ((1 + s) * (3 + s))))
      (Set.Ioi 0) := by
    intro s hs
    dsimp only
    rw [diag13_resolvent_explicit (le_of_lt hs)]
    have htr : Matrix.trace (symmV2Matᵀ * (!![(1 + s)⁻¹, 0; 0, (3 + s)⁻¹] * symmV2Mat *
        !![(1 + s)⁻¹, 0; 0, (3 + s)⁻¹])) =
        2 * (1 / ((1 + s) * (3 + s))) := by
      simp only [Matrix.trace, Matrix.diag, symmV2Mat, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hs0 : (0 : ℝ) < s := hs
      have h1 : 1 + s ≠ 0 := by linarith [hs0]
      have h3 : 3 + s ≠ 0 := by linarith [hs0]
      field_simp [h1, h3]
      ring
    exact htr
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt,
    MeasureTheory.integral_const_mul,
    integral_Ioi_logResolventKernel
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3)]
  rw [logDividedDifference]
  have hne : (1 : ℝ) ≠ 3 := by norm_num
  rw [ite_eq_right hne]
  simp only [Real.log_one, zero_sub, neg_div]
  ring

private lemma real_log_3_gt_one_and_lt_four_thirds :
    (1 : ℝ) < Real.log 3 ∧ Real.log 3 < (4 / 3 : ℝ) := by
  have hexp_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hgt1 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hexp_gt : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h27 : (27 : ℝ) < Real.exp 4 := by
    have hpow : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by
      gcongr
    have hexp4 : (Real.exp 1) ^ 4 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp4] at hpow
    linarith [show (27 : ℝ) < (2.7 : ℝ) ^ 4 by norm_num]
  have hlog27 : Real.log 27 < 4 := by
    rw [← Real.log_exp 4]
    exact Real.log_lt_log (by norm_num) h27
  have h3log3 : Real.log 27 = 3 * Real.log 3 := by
    rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [h3log3] at hlog27
  exact ⟨hgt1, by linarith⟩

theorem probe3_order2_bkm_dikin_separation_and_collapse :
    diag13Mat * symmV2Mat ≠ symmV2Mat * diag13Mat ∧
    Commute diag13Mat symmU2Mat ∧
    bkmMetricResolvent diag13Mat symmV2Mat symmV2Mat = Real.log 3 ∧
    dikinMetric diag13SPD (diag13Mat * symmV2Mat) symmV2Mat = 4 / 3 ∧
    dikinMetric diag13SPD symmV2Mat symmV2Mat = 2 / 3 ∧
    bkmMetricResolvent diag13Mat symmV2Mat symmV2Mat ≠
      dikinMetric diag13SPD (diag13Mat * symmV2Mat) symmV2Mat ∧
    bkmMetricResolvent diag13Mat symmV2Mat symmV2Mat ≠
      dikinMetric diag13SPD symmV2Mat symmV2Mat ∧
    bkmMetricResolvent diag13Mat symmU2Mat symmU2Mat =
      dikinMetric diag13SPD (diag13Mat * symmU2Mat) symmU2Mat ∧
    bkmMetricResolvent diag13Mat symmU2Mat symmU2Mat =
      dikinMetric (spdSqrt diag13SPD) symmU2Mat symmU2Mat ∧
    bkmMetricResolvent diag13Mat symmU2Mat symmU2Mat = 4 / 3 := by
  have hnoncomm : diag13Mat * symmV2Mat ≠ symmV2Mat * diag13Mat := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    norm_num [diag13Mat, symmV2Mat, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hcommU : Commute diag13Mat symmU2Mat := by
    change diag13Mat * symmU2Mat = symmU2Mat * diag13Mat
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [diag13Mat, symmU2Mat, Matrix.mul_apply, Fin.sum_univ_two]
  have hdiag13_inv : diag13Mat⁻¹ = !![(1 : ℝ), 0; 0, 1 / 3] := by
    simpa [diag13_resolvent_explicit (le_refl 0)] using diag13_resolvent_explicit (le_refl 0)
  have hdikin_rescaled : dikinMetric diag13SPD (diag13Mat * symmV2Mat) symmV2Mat = 4 / 3 := by
    unfold dikinMetric
    change Matrix.trace (diag13Mat⁻¹ * (diag13Mat * symmV2Mat) * diag13Mat⁻¹ * symmV2Mat) = 4 / 3
    rw [hdiag13_inv]
    norm_num [Matrix.trace, Matrix.diag, diag13Mat, symmV2Mat, Matrix.mul_apply, Fin.sum_univ_two]
  have hdikin_plain : dikinMetric diag13SPD symmV2Mat symmV2Mat = 2 / 3 := by
    unfold dikinMetric
    change Matrix.trace (diag13Mat⁻¹ * symmV2Mat * diag13Mat⁻¹ * symmV2Mat) = 2 / 3
    rw [hdiag13_inv]
    norm_num [Matrix.trace, Matrix.diag, symmV2Mat, Matrix.mul_apply, Fin.sum_univ_two]
  have hbkm := bkm_diag13_symmV2_eq_log3
  have hbounds := real_log_3_gt_one_and_lt_four_thirds
  have hsep1 : bkmMetricResolvent diag13Mat symmV2Mat symmV2Mat ≠
      dikinMetric diag13SPD (diag13Mat * symmV2Mat) symmV2Mat := by
    rw [hbkm, hdikin_rescaled]; linarith [hbounds.2]
  have hsep2 : bkmMetricResolvent diag13Mat symmV2Mat symmV2Mat ≠
      dikinMetric diag13SPD symmV2Mat symmV2Mat := by
    rw [hbkm, hdikin_plain]; linarith [hbounds.1]
  have hsqrt_comm : Commute (spdSqrt diag13SPD).mat symmU2Mat := by
    have hdiag_sqrt : (spdSqrt diag13SPD).mat = !![1, 0; 0, Real.sqrt 3] := by
      have hsq : !![(1 : ℝ), 0; 0, Real.sqrt 3] * !![(1 : ℝ), 0; 0, Real.sqrt 3] = diag13Mat := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [diag13Mat, Matrix.mul_apply, Fin.sum_univ_two]
      have hpsd : (!![(1 : ℝ), 0; 0, Real.sqrt 3]).PosSemidef := by
        have hsymm : (!![(1 : ℝ), 0; 0, Real.sqrt 3]).IsSymm := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x => ?_
        have hq : x ⬝ᵥ !![(1 : ℝ), 0; 0, Real.sqrt 3] *ᵥ x =
            x 0 ^ 2 + Real.sqrt 3 * x 1 ^ 2 := by
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
        change 0 ≤ x† ⬝ᵥ !![(1 : ℝ), 0; 0, Real.sqrt 3] *ᵥ x
        rw [star_trivial, hq]
        positivity
      exact (CFC.sqrt_eq_iff diag13Mat !![(1 : ℝ), 0; 0, Real.sqrt 3]
        diag13_pos_def.posSemidef.nonneg hpsd.nonneg).mpr hsq
    change (spdSqrt diag13SPD).mat * symmU2Mat = symmU2Mat * (spdSqrt diag13SPD).mat
    rw [hdiag_sqrt]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [symmU2Mat, Matrix.mul_apply, Fin.sum_univ_two]
  have hcol := bkm_metric_collapse_dikin_of_commute diag13SPD symmU2Mat symmU2Mat
    symmU2_isSymm (Or.inl hcommU)
  have hdikinU : dikinMetric diag13SPD (diag13Mat * symmU2Mat) symmU2Mat = 4 / 3 := by
    unfold dikinMetric
    change Matrix.trace (diag13Mat⁻¹ * (diag13Mat * symmU2Mat) * diag13Mat⁻¹ * symmU2Mat) = 4 / 3
    rw [hdiag13_inv]
    norm_num [Matrix.trace, Matrix.diag, diag13Mat, symmU2Mat, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hnoncomm, hcommU, hbkm, hdikin_rescaled, hdikin_plain, hsep1, hsep2,
    hcol.1, hcol.2.2 hsqrt_comm, hcol.1.trans hdikinU⟩

theorem probe3_order2_triad_nondegeneracy :
    let ξ : SymmMat 2 × SymmMat 2 := (symmU2, 0)
    let η : SymmMat 2 × SymmMat 2 := (0, symmU2)
    ξ ≠ 0 ∧
    coneDarbouxSymp ξ η ≠ 0 ∧
    dikinSymp spd2Probe ξ η ≠ 0 ∧
    bkmSymp diag13Mat ξ η ≠ 0 ∧
    kksCoadjointForm (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) symmU2Mat symmV2Mat ≠ 0 ∧
    ((∀ η' : SymmMat 2 × SymmMat 2, coneDarbouxSymp ξ η' = 0) ↔ ξ = 0) ∧
    ((∀ η' : SymmMat 2 × SymmMat 2, dikinSymp spd2Probe ξ η' = 0) ↔ ξ = 0) ∧
    ((∀ η' : SymmMat 2 × SymmMat 2, bkmSymp diag13Mat ξ η' = 0) ↔ ξ = 0) := by
  intro ξ η
  have hξ_ne : ξ ≠ 0 := by
    intro h
    have h1 := congrArg (fun p : SymmMat 2 × SymmMat 2 => p.1.1 0 0) h
    change (1 : ℝ) = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 at h1
    norm_num at h1
  have hdarb : coneDarbouxSymp ξ η ≠ 0 := by
    have hval : coneDarbouxSymp ξ η = 2 := by
      unfold coneDarbouxSymp
      change Matrix.trace (symmU2Mat * symmU2Mat - (0 : Matrix (Fin 2) (Fin 2) ℝ) * 0) = 2
      norm_num [Matrix.trace, Matrix.diag, symmU2Mat, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hval]; norm_num
  have hdikin : dikinSymp spd2Probe ξ η ≠ 0 := by
    have hval : dikinSymp spd2Probe ξ η = 2 / 3 := by
      unfold dikinSymp dikinMetric
      have hinv : spd2Mat⁻¹ = !![(2 / 3 : ℝ), -(1 / 3); -(1 / 3), 2 / 3] := by
        refine Matrix.inv_eq_right_inv ?_
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [spd2Mat, Matrix.mul_apply, Fin.sum_univ_two]
      change Matrix.trace (spd2Mat⁻¹ * symmU2Mat * spd2Mat⁻¹ * symmU2Mat) -
          Matrix.trace (spd2Mat⁻¹ * 0 * spd2Mat⁻¹ * 0) = 2 / 3
      rw [hinv]
      norm_num [Matrix.trace, Matrix.diag, symmU2Mat, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hval]; norm_num
  have hbkm : bkmSymp diag13Mat ξ η ≠ 0 := by
    have hval : bkmSymp diag13Mat ξ η = 4 / 3 := by
      unfold bkmSymp
      have h0 : bkmMetricResolvent diag13Mat 0 0 = 0 := by simp [bkmMetricResolvent]
      have hcol := (bkm_metric_collapse_dikin_of_commute diag13SPD symmU2Mat symmU2Mat
        symmU2_isSymm (Or.inl (by
          change diag13Mat * symmU2Mat = symmU2Mat * diag13Mat
          ext i j; fin_cases i <;> fin_cases j <;>
            norm_num [diag13Mat, symmU2Mat, Matrix.mul_apply, Fin.sum_univ_two]))).1
      have hdiag13_inv : diag13Mat⁻¹ = !![(1 : ℝ), 0; 0, 1 / 3] := by
        simpa [diag13_resolvent_explicit (le_refl 0)] using diag13_resolvent_explicit (le_refl 0)
      have hdikinU : dikinMetric diag13SPD (diag13SPD.mat * symmU2Mat) symmU2Mat = 4 / 3 := by
        unfold dikinMetric
        change Matrix.trace (diag13Mat⁻¹ * (diag13Mat * symmU2Mat) * diag13Mat⁻¹ * symmU2Mat) = 4 / 3
        rw [hdiag13_inv]
        norm_num [Matrix.trace, Matrix.diag, diag13Mat, symmU2Mat, Matrix.mul_apply, Fin.sum_univ_two]
      change bkmMetricResolvent diag13SPD.mat symmU2Mat symmU2Mat -
          bkmMetricResolvent diag13Mat 0 0 = 4 / 3
      rw [h0, sub_zero, hcol, hdikinU]
    rw [hval]; norm_num
  have hkks : kksCoadjointForm (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) symmU2Mat symmV2Mat ≠ 0 := by
    have hval : kksCoadjointForm (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)
        symmU2Mat symmV2Mat = -2 := by
      unfold kksCoadjointForm
      norm_num [Matrix.trace, Matrix.diag, symmU2Mat, symmV2Mat, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hval]; norm_num
  exact ⟨hξ_ne, hdarb, hdikin, hbkm, hkks,
    cone_darboux_symp_nondegenerate ξ,
    dikin_symp_nondegenerate spd2Probe ξ,
    bkm_symp_nondegenerate diag13_pos_def ξ⟩

end Probe3Order2

-- ============================================================================
-- Probe 4: Order 3 (Strict < 0 at Non-Diagonal X, Shima-Koszul, Non-Orthog Equiv)
-- ============================================================================

section Probe4Order3

private def glNonOrth5 : GL (Fin 2) ℝ :=
  ⟨!![2, 1; -1, 2], !![(2 / 5 : ℝ), -(1 / 5); 1 / 5, 2 / 5],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem probe4_order3_nondiag_strict_neg_and_equivariance :
    spd2Probe ≠ SPD.identity 2 ∧
    glNonOrth5.val.det = 5 ∧
    glNonOrth5.val.det ≠ 1 ∧
    glNonOrth5.val.det ≠ -1 ∧
    coneHessianMetric 1 spd2Probe
        (riemannCurvature spd2Probe symmU2 symmV2 symmV2).1 symmU2.1 = -(8 / 27 : ℝ) ∧
    coneHessianMetric 1 spd2Probe
        (riemannCurvature spd2Probe symmU2 symmV2 symmV2).1 symmU2.1 < 0 ∧
    riemannCurvature spd2Probe symmU2 symmV2 symmV2 =
      (-1 / 4 : ℝ) •
        endComm (tTensorEnd (spdInvSymm spd2Probe) symmU2)
          (tTensorEnd (spdInvSymm spd2Probe) symmV2) symmV2 ∧
    riemannCurvature spd2Probe symmU2 symmV2 symmV2 =
      (-1 / 4 : ℝ) • cartanTriple (spdInvSymm spd2Probe) symmU2 symmV2 symmV2 ∧
    riemannCurvature (glCongrSPD glNonOrth5 spd2Probe)
        (glCongrSymm glNonOrth5 symmU2) (glCongrSymm glNonOrth5 symmV2)
        (glCongrSymm glNonOrth5 symmV2) =
      glCongrSymm glNonOrth5 (riemannCurvature spd2Probe symmU2 symmV2 symmV2) ∧
    coneHessianMetric 1 (glCongrSPD glNonOrth5 spd2Probe)
        (riemannCurvature (glCongrSPD glNonOrth5 spd2Probe)
          (glCongrSymm glNonOrth5 symmU2) (glCongrSymm glNonOrth5 symmV2)
          (glCongrSymm glNonOrth5 symmV2)).1
        (glCongrSymm glNonOrth5 symmU2).1 = -(8 / 27 : ℝ) := by
  have hneI : spd2Probe ≠ SPD.identity 2 := by
    intro h
    have h01 := congrArg (fun S : SPD 2 => S.mat 0 1) h
    norm_num [spd2Probe, spd2Mat, SPD.identity_mat] at h01
  have hdet5 : glNonOrth5.val.det = 5 := by
    norm_num [glNonOrth5, Matrix.det_fin_two]
  have hinv_spd2 : spd2Mat⁻¹ = !![(2 / 3 : ℝ), -(1 / 3); -(1 / 3), 2 / 3] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [spd2Mat, Matrix.mul_apply, Fin.sum_univ_two]
  have hcurv_val :
      coneHessianMetric 1 spd2Probe
          (riemannCurvature spd2Probe symmU2 symmV2 symmV2).1 symmU2.1 = -(8 / 27 : ℝ) := by
    rw [riemann_curvature_eq_cartan_triple]
    unfold coneHessianMetric
    change 1 * Matrix.trace (spd2Mat⁻¹ * ((-1 / 4 : ℝ) •
      (cartanTriple (spdInvSymm spd2Probe) symmU2 symmV2 symmV2).1) * spd2Mat⁻¹ * symmU2Mat) =
      -(8 / 27 : ℝ)
    simp only [cartan_triple_val, spd_inv_symm_val]
    change 1 * Matrix.trace (spd2Mat⁻¹ * ((-1 / 4 : ℝ) •
      ((symmU2Mat * spd2Mat⁻¹ * symmV2Mat - symmV2Mat * spd2Mat⁻¹ * symmU2Mat) * spd2Mat⁻¹ *
        symmV2Mat -
      symmV2Mat * spd2Mat⁻¹ *
        (symmU2Mat * spd2Mat⁻¹ * symmV2Mat - symmV2Mat * spd2Mat⁻¹ * symmU2Mat))) *
      spd2Mat⁻¹ * symmU2Mat) = -(8 / 27 : ℝ)
    rw [hinv_spd2]
    norm_num [Matrix.trace, Matrix.diag, symmU2Mat, symmV2Mat, Matrix.mul_apply, Fin.sum_univ_two]
  have hshima : riemannCurvature spd2Probe symmU2 symmV2 symmV2 =
      (-1 / 4 : ℝ) •
        endComm (tTensorEnd (spdInvSymm spd2Probe) symmU2)
          (tTensorEnd (spdInvSymm spd2Probe) symmV2) symmV2 := by
    unfold riemannCurvature
    rw [levi_civita_curvature_eq_shima_koszul, LinearMap.smul_apply]
  have hequiv := riemann_curvature_gl_congr_equivariant glNonOrth5 spd2Probe symmU2 symmV2 symmV2
  have hmetric_inv := dikin_metric_gl_congr_invariant glNonOrth5 spd2Probe
    (riemannCurvature spd2Probe symmU2 symmV2 symmV2) symmU2
  have hcurv_congr :
      coneHessianMetric 1 (glCongrSPD glNonOrth5 spd2Probe)
          (riemannCurvature (glCongrSPD glNonOrth5 spd2Probe)
            (glCongrSymm glNonOrth5 symmU2) (glCongrSymm glNonOrth5 symmV2)
            (glCongrSymm glNonOrth5 symmV2)).1
          (glCongrSymm glNonOrth5 symmU2).1 = -(8 / 27 : ℝ) := by
    rw [hequiv, hmetric_inv, hcurv_val]
  exact ⟨hneI, hdet5, by linarith, by linarith, hcurv_val, by linarith, hshima,
    riemann_curvature_eq_cartan_triple spd2Probe symmU2 symmV2 symmV2,
    hequiv, hcurv_congr⟩

end Probe4Order3

-- ============================================================================
-- Probe 5: Singular Boundary (Non-Unit Core 4x4 Index-2 Drazin, s=1/2, logCore ≠ 0)
-- ============================================================================

section Probe5SingularBoundary

private def mat4NonUnitM : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2, 1, 0, 0;
     1, 2, 0, 0;
     0, 0, 0, 3;
     0, 0, 0, 0]

private def mat4NonUnitMD : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(2 / 3 : ℝ), -(1 / 3), 0, 0;
     -(1 / 3), 2 / 3, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

private lemma mat4_non_unit_is_drazin : IsDrazinInverse mat4NonUnitM mat4NonUnitMD 2 := by
  refine IsDrazinInverse.mk ?_ ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [mat4NonUnitM, mat4NonUnitMD, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [mat4NonUnitM, mat4NonUnitMD, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [mat4NonUnitM, mat4NonUnitMD, pow_succ, Matrix.mul_apply, Fin.sum_univ_four]

private lemma mat4_non_unit_not_index_one : ¬ IsDrazinInverse mat4NonUnitM mat4NonUnitMD 1 := by
  intro h1
  have hpow : mat4NonUnitM ^ 2 * mat4NonUnitMD = mat4NonUnitM := by simpa [pow_one] using h1.power
  have h23 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 2 3) hpow
  norm_num [mat4NonUnitM, mat4NonUnitMD, pow_two, Matrix.mul_apply, Fin.sum_univ_four] at h23

private lemma mat4_non_unit_core_rad_pos :
    IsStrictlyPositive (drazinCorePart mat4NonUnitM mat4NonUnitMD +
      drazinRadProj mat4NonUnitM mat4NonUnitMD) := by
  have heq : drazinCorePart mat4NonUnitM mat4NonUnitMD +
      drazinRadProj mat4NonUnitM mat4NonUnitMD =
      !![(2 : ℝ), 1, 0, 0; 1, 2, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [drazinCorePart, drazinRadProj, IsDrazinInverse.fittingRegularPart,
        IsDrazinInverse.complementaryProjection, IsDrazinInverse.projection,
        mat4NonUnitM, mat4NonUnitMD, Matrix.mul_apply, Fin.sum_univ_four]
  rw [heq]
  refine Matrix.isStrictlyPositive_iff_posDef.mpr ?_
  have hsymm : (!![(2 : ℝ), 1, 0, 0; 1, 2, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx => ?_
  have hq : star x ⬝ᵥ !![(2 : ℝ), 1, 0, 0; 1, 2, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] *ᵥ x =
      (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hq]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0 := by
    by_contra h; push Not at h; apply hx; ext i
    fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2.1; exact h.2.2.2]
  rcases hne with h0 | h1 | h2 | h3
  · have hp : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
    linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  · have hp : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
    linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 2), sq_nonneg (x 3)]
  · have hp : 0 < x 2 ^ 2 := sq_pos_of_ne_zero h2
    linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3)]
  · have hp : 0 < x 3 ^ 2 := sq_pos_of_ne_zero h3
    linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

theorem probe5_singular_boundary_nonunit_core_mat4 :
    let Q_rad := drazinRadProj mat4NonUnitM mat4NonUnitMD
    let N_rad := drazinRadNilp mat4NonUnitM mat4NonUnitMD
    let R_core_half : Matrix (Fin 4) (Fin 4) ℝ :=
      !![(10 / 21 : ℝ), -(4 / 21), 0, 0;
         -(4 / 21), 10 / 21, 0, 0;
         0, 0, 0, 0;
         0, 0, 0, 0]
    ¬ IsDrazinInverse mat4NonUnitM mat4NonUnitMD 1 ∧
    N_rad ≠ 0 ∧
    N_rad * N_rad = 0 ∧
    logCore mat4NonUnitM mat4NonUnitMD ≠ 0 ∧
    Q_rad * logCore mat4NonUnitM mat4NonUnitMD = 0 ∧
    logCore mat4NonUnitM mat4NonUnitMD * Q_rad = 0 ∧
    Ring.inverse (mat4NonUnitM + (1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) =
      R_core_half + (1 / 2 : ℝ)⁻¹ • Q_rad - ((1 / 2 : ℝ) ^ 2)⁻¹ • N_rad ∧
    NormedSpace.exp (logReg mat4NonUnitM mat4NonUnitMD (1 / 2 : ℝ)) =
      mat4NonUnitM + (1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
    Tendsto (fun ε : ℝ => Matrix.det (mat4NonUnitM + ε • (1 : Matrix (Fin 4) (Fin 4) ℝ)))
      (𝓝[>] 0) (nhds 0) ∧
    Tendsto (fun ε : ℝ => -Real.log (Matrix.det (mat4NonUnitM + ε • (1 : Matrix (Fin 4) (Fin 4) ℝ))))
      (𝓝[>] 0) atTop := by
  intro Q_rad N_rad R_core_half
  let P_core := drazinCoreProj mat4NonUnitM mat4NonUnitMD
  let X_core := drazinCorePart mat4NonUnitM mat4NonUnitMD
  have hD := mat4_non_unit_is_drazin
  have hS := index2_drazin_splitting_laws hD
  have hP_eq : P_core = !![(1 : ℝ), 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [P_core, drazinCoreProj, IsDrazinInverse.projection,
        mat4NonUnitM, mat4NonUnitMD, Matrix.mul_apply, Fin.sum_univ_four]
  have hXc_eq : X_core = !![(2 : ℝ), 1, 0, 0; 1, 2, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [X_core, drazinCorePart, IsDrazinInverse.fittingRegularPart,
        IsDrazinInverse.projection, mat4NonUnitM, mat4NonUnitMD, Matrix.mul_apply, Fin.sum_univ_four]
  have hP_sa : IsSelfAdjoint P_core := by
    rw [hP_eq]
    change star !![(1 : ℝ), 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] = _
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  have hpos := mat4_non_unit_core_rad_pos
  have hcore := log_core_zero_leakage_and_exp_recovery hD hP_sa hpos
  have hN_ne : N_rad ≠ 0 := by
    intro h0
    have h23 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 2 3) h0
    simp only [N_rad, drazinRadNilp, IsDrazinInverse.fittingNilpotentPart,
      IsDrazinInverse.complementaryProjection, IsDrazinInverse.projection,
      mat4NonUnitM, mat4NonUnitMD, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h23
    norm_num at h23
  have hlog_ne : logCore mat4NonUnitM mat4NonUnitMD ≠ 0 := by
    intro h0
    have hexp := hcore.2.2.2.2.2.2.2.2.2.1
    change NormedSpace.exp (logCore mat4NonUnitM mat4NonUnitMD) * P_core = X_core at hexp
    rw [h0, NormedSpace.exp_zero, one_mul, hP_eq, hXc_eq] at hexp
    have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) hexp
    norm_num at h00
  have hPL : P_core * R_core_half = R_core_half := by
    rw [hP_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [R_core_half, Matrix.mul_apply, Fin.sum_univ_four]
  have hPR : R_core_half * P_core = R_core_half := by
    rw [hP_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [R_core_half, Matrix.mul_apply, Fin.sum_univ_four]
  have hinvR : (X_core + (1 / 2 : ℝ) • P_core) * R_core_half = P_core := by
    rw [hP_eq, hXc_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [R_core_half, Matrix.mul_apply, Fin.sum_univ_four]
  have hinvL : R_core_half * (X_core + (1 / 2 : ℝ) • P_core) = P_core := by
    rw [hP_eq, hXc_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [R_core_half, Matrix.mul_apply, Fin.sum_univ_four]
  have hlaurent := (drazin_index2_resolvent_pole_isolation hD (s := 1 / 2) (by norm_num)
    hPL hPR hinvR hinvL).1
  have hreg := (log_reg_exp_eq_add_smul hD hP_sa hpos (ε := 1 / 2) (by norm_num)).2.2.2.2
  let N2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 3; 0, 0]
  have hN2_sq : N2 * N2 = 0 := by
    ext i j
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;> norm_num [N2, Matrix.mul_apply, Fin.sum_univ_two]
  have hblk := block_determinant_boundary_pole (k := 2) (m := 2) (by decide) spd2Mat N2 hN2_sq
  have hreidx_M : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm mat4NonUnitM =
      Matrix.fromBlocks spd2Mat 0 0 N2 := by
    ext a b
    rcases a with i | i <;> rcases b with j | j <;>
      fin_cases i <;> fin_cases j <;> rfl
  have hreidx_one : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
        (1 : Matrix (Fin 4) (Fin 4) ℝ) =
      (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) := by
    ext a b
    rcases a with i | i <;> rcases b with j | j <;>
      fin_cases i <;> fin_cases j <;> rfl
  have hdet_eq : ∀ ε : ℝ, Matrix.det (mat4NonUnitM + ε • (1 : Matrix (Fin 4) (Fin 4) ℝ)) =
      Matrix.det (Matrix.fromBlocks spd2Mat 0 0 N2 +
        ε • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) := by
    intro ε
    have hreidx : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
        (mat4NonUnitM + ε • (1 : Matrix (Fin 4) (Fin 4) ℝ)) =
        Matrix.fromBlocks spd2Mat 0 0 N2 +
          ε • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) := by
      change (mat4NonUnitM + ε • (1 : Matrix (Fin 4) (Fin 4) ℝ)).submatrix
          (finSumFinEquiv : Fin 2 ⊕ Fin 2 → Fin 4)
          (finSumFinEquiv : Fin 2 ⊕ Fin 2 → Fin 4) =
        Matrix.fromBlocks spd2Mat 0 0 N2 +
          ε • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
      rw [Matrix.submatrix_add, Matrix.submatrix_smul]
      exact congrArg₂ (· + ε • ·) hreidx_M hreidx_one
    rw [← hreidx, Matrix.det_reindex_self]
  have hdet_lim : Tendsto (fun ε : ℝ =>
      Matrix.det (mat4NonUnitM + ε • (1 : Matrix (Fin 4) (Fin 4) ℝ))) (𝓝[>] 0) (nhds 0) := by
    simpa [hdet_eq] using hblk.2.1
  have hlog_lim : Tendsto (fun ε : ℝ =>
      -Real.log (Matrix.det (mat4NonUnitM + ε • (1 : Matrix (Fin 4) (Fin 4) ℝ)))) (𝓝[>] 0) atTop := by
    simpa [hdet_eq] using (hblk.2.2 spd2_mat_pos_def).2
  exact ⟨mat4_non_unit_not_index_one, hN_ne, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hlog_ne, hcore.2.2.2.2.1, hcore.2.2.2.2.2.1, hlaurent, hreg, hdet_lim, hlog_lim⟩

end Probe5SingularBoundary

-- ============================================================================
-- Probe 6: Anti-Vacuity Checks Across All 5 Algebraic Structures
-- ============================================================================

section Probe6AntiVacuity

private def tripFrame3Probe :
    InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame
      (Matrix (Fin 3) (Fin 3) ℝ) where
  Pp := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  Pm := !![0, 0, 0; 0, 0, 0; 0, 0, 1]
  hpp := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  hmm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  hpm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  hmp := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

theorem probe6_anti_vacuity_inhabitants :
    -- 1. HomogeneousCone nontriviality
    (HomogeneousCone (GL (Fin 2) ℝ) (SPD 2) ∧
      ∃ X Y : SPD 2, X ≠ Y ∧ ∃ g : GL (Fin 2) ℝ, g • X = Y) ∧
    -- 2. SymmetricCone nontriviality (including Jordan non-associativity in SymmMat 2)
    (∃ sc : SymmetricCone (GL (Fin 2) ℝ) (SymmMat 2) (SPD 2),
      sc.embed spd2Probe ≠ sc.embed (SPD.identity 2) ∧
      sc.traceInner symmU2 symmU2 ≠ 0 ∧
      ∃ A B C : SymmMat 2, (A ⊙ B) ⊙ C ≠ A ⊙ (B ⊙ C)) ∧
    -- 3. DualConnectionManifold nontriviality
    (let dcm := spdDualConnectionManifold spd2Probe
     dcm.nabla_m symmU2 symmV2 ≠ 0 ∧
     amariCubicForm dcm 1 1 1 ≠ 0 ∧
     0 < dcm.g symmU2 symmU2) ∧
    -- 4. LieTripleSystem nontriviality
    ((symmMatLieTripleSystem (spdInvSymm spd2Probe)).triple symmU2 symmV2 symmV2 ≠ 0) ∧
    -- 5. TripotentFrame 5-grade non-zero inhabitants
    (tripFrame3Probe.Pp ≠ 0 ∧ tripFrame3Probe.Pm ≠ 0 ∧ tripFrame3Probe.P0 ≠ 0 ∧
     tripFrame3Probe.J ≠ 0 ∧ tripFrame3Probe.J ≠ 1 ∧ tripFrame3Probe.J ≠ -1 ∧
     (∃ x2 ∈ gradeSubmodule tripFrame3Probe 2, x2 ≠ 0) ∧
     (∃ x1 ∈ gradeSubmodule tripFrame3Probe 1, x1 ≠ 0) ∧
     (∃ x0 ∈ gradeSubmodule tripFrame3Probe 0, x0 ≠ 0) ∧
     (∃ xm1 ∈ gradeSubmodule tripFrame3Probe (-1), xm1 ≠ 0) ∧
     (∃ xm2 ∈ gradeSubmodule tripFrame3Probe (-2), xm2 ≠ 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨spd_homogeneous_cone 2, SPD.identity 2, spd2Probe, ?_, ?_⟩
    · intro h
      have h01 := congrArg (fun S : SPD 2 => S.mat 0 1) h
      norm_num [SPD.identity_mat, spd2Probe, spd2Mat] at h01
    · exact (spd_homogeneous_cone 2).homogeneous (SPD.identity 2) spd2Probe
  · refine ⟨spdSymmetricConeTwo, ?_, ?_, ?_⟩
    · intro h
      have h01 := congrArg (fun S : SymmMat 2 => S.1 0 1) h
      norm_num [spdSymmetricConeTwo, spdSymmetricCone, spdToSymmMat,
        spd2Probe, spd2Mat, SPD.identity_mat] at h01
    · change Matrix.trace (symmU2Mat * symmU2Mat) ≠ 0
      norm_num [Matrix.trace, Matrix.diag, symmU2Mat, Matrix.mul_apply, Fin.sum_univ_two]
    · let A : SymmMat 2 := ⟨!![1, 0; 0, 0], by
        ext i j; fin_cases i <;> fin_cases j <;> simp⟩
      let C : SymmMat 2 := ⟨!![1, 1; 1, 0], by
        ext i j; fin_cases i <;> fin_cases j <;> simp⟩
      refine ⟨A, symmV2, C, ?_⟩
      intro h
      have h00 := congrArg (fun S : SymmMat 2 => S.1 0 0) h
      change ((1 / 2 : ℝ) • (((1 / 2 : ℝ) • (A.1 * symmV2.1 + symmV2.1 * A.1)) * C.1 +
          C.1 * ((1 / 2 : ℝ) • (A.1 * symmV2.1 + symmV2.1 * A.1)))) 0 0 =
        ((1 / 2 : ℝ) • (A.1 * ((1 / 2 : ℝ) • (symmV2.1 * C.1 + C.1 * symmV2.1)) +
          ((1 / 2 : ℝ) • (symmV2.1 * C.1 + C.1 * symmV2.1)) * A.1)) 0 0 at h00
      simp only [A, symmV2, symmV2Mat, C, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.mul_smul, Matrix.smul_mul, Fin.sum_univ_two, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00
      norm_num at h00
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      have h00 := congrArg (fun S : SymmMat 2 => S.1 0 0) h
      change -(symmU2Mat * spd2Mat⁻¹ * symmV2Mat + symmV2Mat * spd2Mat⁻¹ * symmU2Mat) 0 0 =
        (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 at h00
      have hinv : spd2Mat⁻¹ = !![(2 / 3 : ℝ), -(1 / 3); -(1 / 3), 2 / 3] := by
        refine Matrix.inv_eq_right_inv ?_
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [spd2Mat, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hinv] at h00
      norm_num [symmU2Mat, symmV2Mat, Matrix.mul_apply, Fin.sum_univ_two] at h00
    · rw [spd_dual_conn_amari_cubic_form]
      have hinv : spd2Mat⁻¹ = !![(2 / 3 : ℝ), -(1 / 3); -(1 / 3), 2 / 3] := by
        refine Matrix.inv_eq_right_inv ?_
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [spd2Mat, Matrix.mul_apply, Fin.sum_univ_two]
      have hval : skewnessTensor spd2Probe (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = -(56 / 27 : ℝ) := by
        unfold skewnessTensor skewnessTensorRaw
        change -Matrix.trace (spd2Mat⁻¹ * 1 * spd2Mat⁻¹ * 1 * spd2Mat⁻¹ * 1 +
          spd2Mat⁻¹ * 1 * spd2Mat⁻¹ * 1 * spd2Mat⁻¹ * 1) = -(56 / 27 : ℝ)
        rw [hinv]
        norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
      change skewnessTensor spd2Probe (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0
      rw [hval]; norm_num
    · refine (spdDualConnectionManifold spd2Probe).g_pos_def symmU2 ?_
      intro h
      have h00 := congrArg (fun S : SymmMat 2 => S.1 0 0) h
      change (1 : ℝ) = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 at h00
      norm_num at h00
  · intro h
    have h00 := congrArg (fun S : SymmMat 2 => S.1 0 0) h
    have hinv : spd2Mat⁻¹ = !![(2 / 3 : ℝ), -(1 / 3); -(1 / 3), 2 / 3] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [spd2Mat, Matrix.mul_apply, Fin.sum_univ_two]
    change ((symmU2Mat * spd2Mat⁻¹ * symmV2Mat - symmV2Mat * spd2Mat⁻¹ * symmU2Mat) * spd2Mat⁻¹ *
      symmV2Mat - symmV2Mat * spd2Mat⁻¹ *
      (symmU2Mat * spd2Mat⁻¹ * symmV2Mat - symmV2Mat * spd2Mat⁻¹ * symmU2Mat)) 0 0 = 0 at h00
    rw [hinv] at h00
    norm_num [symmU2Mat, symmV2Mat, Matrix.mul_apply, Fin.sum_univ_two] at h00
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
      norm_num [tripFrame3Probe] at h00
    · intro h; have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 2) h
      norm_num [tripFrame3Probe] at h22
    · intro h; have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) h
      norm_num [tripFrame3Probe, TripotentFrame.P0] at h11
    · intro h; have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
      norm_num [tripFrame3Probe, TripotentFrame.J] at h00
    · intro h; have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 2) h
      norm_num [tripFrame3Probe, TripotentFrame.J] at h22
    · intro h; have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
      norm_num [tripFrame3Probe, TripotentFrame.J] at h00
    · refine ⟨!![0, 0, 1; 0, 0, 0; 0, 0, 0], ?_, ?_⟩
      · rw [(mem_grade_submodule_iff_ad_proj tripFrame3Probe _).1,
          (ad_proj_frame_eq_grades tripFrame3Probe _).1]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [TripotentFrame.gradeP2, tripFrame3Probe, Matrix.mul_apply, Fin.sum_univ_three]
      · intro h; have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) h; norm_num at h02
    · refine ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], ?_, ?_⟩
      · rw [(mem_grade_submodule_iff_ad_proj tripFrame3Probe _).2.1,
          (ad_proj_frame_eq_grades tripFrame3Probe _).2.1]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [TripotentFrame.gradeP1, TripotentFrame.P0, tripFrame3Probe,
            Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
            Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val] <;>
          norm_num
      · intro h; have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h; norm_num at h01
    · refine ⟨!![0, 0, 0; 0, 1, 0; 0, 0, 0], ?_, ?_⟩
      · rw [(mem_grade_submodule_iff_ad_proj tripFrame3Probe _).2.2.1,
          (ad_proj_frame_eq_grades tripFrame3Probe _).2.2.1]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [TripotentFrame.grade0, TripotentFrame.P0, tripFrame3Probe,
            Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
            Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val] <;>
          norm_num
      · intro h; have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) h; norm_num at h11
    · refine ⟨!![0, 0, 0; 1, 0, 0; 0, 0, 0], ?_, ?_⟩
      · rw [(mem_grade_submodule_iff_ad_proj tripFrame3Probe _).2.2.2.1,
          (ad_proj_frame_eq_grades tripFrame3Probe _).2.2.2.1]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [TripotentFrame.gradeM1, TripotentFrame.P0, tripFrame3Probe,
            Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
            Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val] <;>
          norm_num
      · intro h; have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 0) h; norm_num at h10
    · refine ⟨!![0, 0, 0; 0, 0, 0; 1, 0, 0], ?_, ?_⟩
      · rw [(mem_grade_submodule_iff_ad_proj tripFrame3Probe _).2.2.2.2,
          (ad_proj_frame_eq_grades tripFrame3Probe _).2.2.2.2]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [TripotentFrame.gradeM2, tripFrame3Probe, Matrix.mul_apply, Fin.sum_univ_three]
      · intro h; have h20 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 0) h; norm_num at h20

end Probe6AntiVacuity

-- ============================================================================
-- Section 7: Axiom Audit on All Challenger Probes
-- ============================================================================

#print axioms probe1_order0_neg_det_congruence
#print axioms probe1_order0_krein11_boost_and_reflection
#print axioms probe1_order0_explicit_transitivity_nondiag
#print axioms probe2_order1_outside_unit_ball
#print axioms probe2_order1_non_symm_maurer_cartan_pullback
#print axioms probe3_order2_bkm_dikin_separation_and_collapse
#print axioms probe3_order2_triad_nondegeneracy
#print axioms probe4_order3_nondiag_strict_neg_and_equivariance
#print axioms probe5_singular_boundary_nonunit_core_mat4
#print axioms probe6_anti_vacuity_inhabitants

end ErlangenChallengerProbes

end noncomputable section

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.SuperGrassmannian.SuperMetriplecticMirrorInvolutionBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Super-Metriplectic Mirror M1 Asymmetry & High-Spin MED Bridge

Lifts legacy hardcoded-rational $B(M1)$ mirror-ratio (`BM1MirrorNuclei`) and
high-spin Mirror Energy Difference (`KanekoA67HighSpinMED`) formulations onto the
coordinate-free 5-graded Nambu super-metriplectic manifold
(`InfoGeometry.SuperGrassmannian.SuperMetriplecticMirrorInvolutionBridge`):

1. **`MirrorM1IsoscalarIsovectorInvolution`**:
   - Exact sign-flip pairing `frobInner M_IV (T * A * T) = -frobInner M_IV A` for
     mirror-odd isovector operators (`T * M_IV * T = -M_IV`),
   - Exact sum/difference decomposition for mixed `M_op = M_IV + M_IS` in terms of
     the Grassmannian displacement `δR = mirrorDisplacement T R₊ R₋`,
   - Pure-isovector Kato Cauchy–Schwarz bound
     `(⟨M_IV, R₊⟩_F + ⟨M_IV, R₋⟩_F)² ≤ ⟨M_IV, M_IV⟩_F · Tr(mirrorKatoOverlap T R₊ R₋)`.

2. **`SuperGrassmannianHighSpinMED`**:
   - Coordinate-free `stateMED` and `excitationMED` functionals on `NambuMat n`,
   - Exact 4-channel additive decomposition (`H_CM + H_Cr + H_ll + H_ls`),
   - Displacement-difference identity showing `excitationMED` vanishes whenever the
     Grassmannian mirror displacement is constant along a rotational band,
   - `TripotentFrame.grade0` compatibility via `grade0_projects_out_superPoincare_radical`.
-/

namespace InfoGeometry.SuperGrassmannian.SuperMetriplecticMirrorM1AndMEDBridge

open Matrix
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.SuperGrassmannian
open InfoGeometry.SuperGrassmannian.FiveGradedSuperGrassmannianMirrorISB
open InfoGeometry.SuperGrassmannian.SuperMetriplecticMirrorInvolutionBridge

section MirrorM1IsoscalarIsovectorInvolution

/-- An operator `O` on `NambuMat n` is mirror-even under involution `T` when `T O T = O`. -/
def isMirrorEven {n : ℕ} (T O : NambuMat n) : Prop :=
  T * O * T = O

/-- An operator `O` on `NambuMat n` is mirror-odd (isovector) under `T` when `T O T = -O`. -/
def isMirrorOdd {n : ℕ} (T O : NambuMat n) : Prop :=
  T * O * T = -O

/-- Frobenius pairing against a mirror-odd operator flips sign under mirror conjugation
of the state matrix. -/
theorem frobInner_mirror_odd_conj {n : ℕ} (T M_IV A : NambuMat n)
    (hT_symm : Tᵀ = T) (hT_sq : T * T = 1) (hM : isMirrorOdd T M_IV) :
    frobInner M_IV (T * A * T) = -frobInner M_IV A := by
  have hneg : frobInner (-M_IV) (T * A * T) = -frobInner M_IV (T * A * T) := by
    unfold frobInner
    rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.trace_neg]
  have hconj : frobInner (T * M_IV * T) (T * A * T) = frobInner M_IV A :=
    frobInner_conj_invariant T M_IV A hT_symm hT_sq
  rw [hM] at hconj
  linarith [hneg, hconj]

/-- Exact mirror-pair sum and difference for a mixed `M_op = M_IV + M_IS` transition operator
expressed via the Grassmannian displacement `δR = mirrorDisplacement T R₊ R₋`. -/
theorem mirrorM1_sum_diff_from_displacement {n : ℕ}
    (T M_IV M_IS R_plus R_minus : NambuMat n)
    (hT_symm : Tᵀ = T) (hT_sq : T * T = 1)
    (hIV : isMirrorOdd T M_IV) (hIS : isMirrorEven T M_IS) :
    let δR := mirrorDisplacement T R_plus R_minus
    frobInner (M_IV + M_IS) R_plus + frobInner (M_IV + M_IS) R_minus =
        2 * frobInner M_IS R_plus + frobInner M_IV δR - frobInner M_IS δR ∧
      frobInner (M_IV + M_IS) R_plus - frobInner (M_IV + M_IS) R_minus =
        2 * frobInner M_IV R_plus - frobInner M_IV δR + frobInner M_IS δR := by
  intro δR
  have h_even : frobInner M_IS R_minus = frobInner M_IS R_plus - frobInner M_IS δR := by
    have hd := mirrorReadoutDiff_eq_frobInner_displacement hT_symm hT_sq hIS
      (R_plus := R_plus) (R_minus := R_minus)
    linarith [hd]
  have h_odd : frobInner M_IV R_minus = frobInner M_IV δR - frobInner M_IV R_plus := by
    have h1 : frobInner M_IV R_plus + frobInner M_IV R_minus = frobInner M_IV δR := by
      have hconj := frobInner_mirror_odd_conj T M_IV R_minus hT_symm hT_sq hIV
      have hsub : frobInner M_IV R_plus - (-frobInner M_IV R_minus) = frobInner M_IV δR := by
        rw [← hconj]
        unfold frobInner δR mirrorDisplacement
        rw [Matrix.mul_sub, Matrix.trace_sub]
      linarith [hsub]
    linarith [h1]
  have hplus :
      frobInner (M_IV + M_IS) R_plus = frobInner M_IV R_plus + frobInner M_IS R_plus :=
    frobInner_add_left M_IV M_IS R_plus
  have hminus :
      frobInner (M_IV + M_IS) R_minus = frobInner M_IV R_minus + frobInner M_IS R_minus :=
    frobInner_add_left M_IV M_IS R_minus
  constructor <;> linarith [hplus, hminus, h_even, h_odd]

/-- Under exact mirror symmetry `T R₋ T = R₊`, the isovector part cancels identically in the
mirror-pair sum and the isoscalar part cancels identically in the mirror-pair difference. -/
theorem mirrorM1_exact_symmetry_sum_diff {n : ℕ}
    (T M_IV M_IS R_plus R_minus : NambuMat n)
    (hT_symm : Tᵀ = T) (hT_sq : T * T = 1)
    (hIV : isMirrorOdd T M_IV) (hIS : isMirrorEven T M_IS)
    (hsym : T * R_minus * T = R_plus) :
    frobInner (M_IV + M_IS) R_plus + frobInner (M_IV + M_IS) R_minus =
        2 * frobInner M_IS R_plus ∧
      frobInner (M_IV + M_IS) R_plus - frobInner (M_IV + M_IS) R_minus =
        2 * frobInner M_IV R_plus := by
  have h := mirrorM1_sum_diff_from_displacement T M_IV M_IS R_plus R_minus hT_symm hT_sq hIV hIS
  have hz : mirrorDisplacement T R_plus R_minus = 0 :=
    mirrorDisplacement_zero_of_exact_symmetry hsym
  have hf_iv : frobInner M_IV (mirrorDisplacement T R_plus R_minus) = 0 := by
    rw [hz]
    unfold frobInner
    simp only [Matrix.mul_zero, Matrix.trace_zero]
  have hf_is : frobInner M_IS (mirrorDisplacement T R_plus R_minus) = 0 := by
    rw [hz]
    unfold frobInner
    simp only [Matrix.mul_zero, Matrix.trace_zero]
  rcases h with ⟨hsum, hdiff⟩
  constructor <;> linarith [hsum, hdiff, hf_iv, hf_is]

/-- Quantitative Kato Cauchy–Schwarz bound on pure-isovector (`M_IS = 0`) mirror M1 sum
leakage: `(⟨M_IV, R₊⟩_F + ⟨M_IV, R₋⟩_F)² ≤ ⟨M_IV, M_IV⟩_F · Tr(mirrorKatoOverlap T R₊ R₋)`. -/
theorem mirrorM1_pureIsovector_sum_sq_le_kato {n : ℕ}
    {T M_IV R_plus R_minus : NambuMat n}
    (hT_symm : Tᵀ = T) (hT_sq : T * T = 1) (hRp : R_plusᵀ = R_plus) (hRm : R_minusᵀ = R_minus)
    (hIV : isMirrorOdd T M_IV) :
    (frobInner M_IV R_plus + frobInner M_IV R_minus) ^ 2 ≤
      frobInner M_IV M_IV * (mirrorKatoOverlap T R_plus R_minus).trace := by
  have hsum :
      frobInner M_IV R_plus + frobInner M_IV R_minus =
        frobInner M_IV (mirrorDisplacement T R_plus R_minus) := by
    have hconj := frobInner_mirror_odd_conj T M_IV R_minus hT_symm hT_sq hIV
    have hsub :
        frobInner M_IV R_plus - (-frobInner M_IV R_minus) =
          frobInner M_IV (mirrorDisplacement T R_plus R_minus) := by
      rw [← hconj]
      unfold frobInner mirrorDisplacement
      rw [Matrix.mul_sub, Matrix.trace_sub]
    linarith [hsub]
  rw [hsum, ← frobInner_mirrorDisplacement_eq_trace_kato hT_symm hRp hRm]
  have hpsd := morrisonMetric_psd (frobeniusMetric n) M_IV (mirrorDisplacement T R_plus R_minus)
  unfold morrisonMetric frobeniusMetric at hpsd
  dsimp at hpsd
  rw [frobInner_comm (mirrorDisplacement T R_plus R_minus) M_IV] at hpsd
  have hsq :
      frobInner M_IV (mirrorDisplacement T R_plus R_minus) ^ 2 =
        frobInner M_IV (mirrorDisplacement T R_plus R_minus) *
          frobInner M_IV (mirrorDisplacement T R_plus R_minus) :=
    sq (frobInner M_IV (mirrorDisplacement T R_plus R_minus))
  linarith [hpsd, hsq]

end MirrorM1IsoscalarIsovectorInvolution

section SuperGrassmannianHighSpinMED

/-- Mirror energy difference of a single analog pair `(R₊, R₋)` for an ISB operator `H_ISB`. -/
def stateMED {n : ℕ} (H_ISB R_plus R_minus : NambuMat n) : ℝ :=
  frobInner H_ISB R_plus - frobInner H_ISB R_minus

/-- Excitation-energy Mirror Energy Difference (`MED_J`) relative to the ground-state pair
`(R₀₊, R₀₋)`. -/
def excitationMED {n : ℕ} (H_ISB R_J_plus R_J_minus R_0_plus R_0_minus : NambuMat n) : ℝ :=
  stateMED H_ISB R_J_plus R_J_minus - stateMED H_ISB R_0_plus R_0_minus

/-- Additivity of `stateMED` across linear ISB Hamiltonian decompositions. -/
theorem stateMED_add {n : ℕ} (H₁ H₂ R_plus R_minus : NambuMat n) :
    stateMED (H₁ + H₂) R_plus R_minus =
      stateMED H₁ R_plus R_minus + stateMED H₂ R_plus R_minus := by
  unfold stateMED
  rw [frobInner_add_left, frobInner_add_left]
  ring

/-- Four-channel additive decomposition of `excitationMED` into Coulomb multipole (`H_CM`),
radial core (`H_Cr`), orbital `l·l` (`H_ll`), and spin-orbit `l·s` (`H_ls`) terms. -/
theorem excitationMED_four_term_decomposition {n : ℕ}
    (H_CM H_Cr H_ll H_ls R_J_plus R_J_minus R_0_plus R_0_minus : NambuMat n) :
    excitationMED (H_CM + H_Cr + H_ll + H_ls) R_J_plus R_J_minus R_0_plus R_0_minus =
      excitationMED H_CM R_J_plus R_J_minus R_0_plus R_0_minus +
        excitationMED H_Cr R_J_plus R_J_minus R_0_plus R_0_minus +
        excitationMED H_ll R_J_plus R_J_minus R_0_plus R_0_minus +
        excitationMED H_ls R_J_plus R_J_minus R_0_plus R_0_minus := by
  unfold excitationMED
  rw [stateMED_add, stateMED_add, stateMED_add, stateMED_add, stateMED_add, stateMED_add]
  ring

/-- Exact Grassmannian displacement-difference formula for mirror-even ISB Hamiltonians. -/
theorem excitationMED_eq_frobInner_diff_displacement {n : ℕ}
    {T H_ISB R_J_plus R_J_minus R_0_plus R_0_minus : NambuMat n}
    (hT_symm : Tᵀ = T) (hT_sq : T * T = 1) (hH : isMirrorEven T H_ISB) :
    excitationMED H_ISB R_J_plus R_J_minus R_0_plus R_0_minus =
      frobInner H_ISB
        (mirrorDisplacement T R_J_plus R_J_minus - mirrorDisplacement T R_0_plus R_0_minus) := by
  unfold excitationMED stateMED
  rw [mirrorReadoutDiff_eq_frobInner_displacement hT_symm hT_sq hH,
    mirrorReadoutDiff_eq_frobInner_displacement hT_symm hT_sq hH]
  unfold frobInner
  rw [Matrix.mul_sub, Matrix.trace_sub]

/-- Band-constant Grassmannian mirror displacement annihilates `excitationMED` identically. -/
theorem excitationMED_zero_of_constant_displacement {n : ℕ}
    {T H_ISB R_J_plus R_J_minus R_0_plus R_0_minus : NambuMat n}
    (hT_symm : Tᵀ = T) (hT_sq : T * T = 1) (hH : isMirrorEven T H_ISB)
    (hconst : mirrorDisplacement T R_J_plus R_J_minus = mirrorDisplacement T R_0_plus R_0_minus) :
    excitationMED H_ISB R_J_plus R_J_minus R_0_plus R_0_minus = 0 := by
  rw [excitationMED_eq_frobInner_diff_displacement hT_symm hT_sq hH, hconst, sub_self]
  unfold frobInner
  simp only [Matrix.mul_zero, Matrix.trace_zero]

/-- Kato Cauchy–Schwarz bound on `stateMED` for any mirror-even ISB operator `H_ISB`. -/
theorem stateMED_sq_le_frob_mul_trace_kato {n : ℕ}
    {T H_ISB R_plus R_minus : NambuMat n}
    (hT_symm : Tᵀ = T) (hT_sq : T * T = 1) (hRp : R_plusᵀ = R_plus) (hRm : R_minusᵀ = R_minus)
    (hH : isMirrorEven T H_ISB) :
    (stateMED H_ISB R_plus R_minus) ^ 2 ≤
      frobInner H_ISB H_ISB * (mirrorKatoOverlap T R_plus R_minus).trace :=
  mirrorReadoutDiff_sq_le_frob_mul_trace_kato hT_symm hT_sq hRp hRm hH

/-- Embedding `stateMED` into the 5-graded `grade0` collective sector automatically projects
out any super-Poincaré radical perturbation `F.gradeP1 X + F.gradeP2 Y`. -/
theorem stateMED_grade0_projects_out_superPoincare_radical {n : ℕ}
    (F : TripotentFrame (NambuMat n)) (H_ISB X Y R_plus R_minus : NambuMat n)
    (hgrade0 : F.grade0 H_ISB = H_ISB) :
    stateMED (F.grade0 (H_ISB + (F.gradeP1 X + F.gradeP2 Y))) R_plus R_minus =
      stateMED H_ISB R_plus R_minus := by
  have hproj := grade0_projects_out_superPoincare_radical F X Y H_ISB
  conv_lhs => rw [← hgrade0, hproj.1, hgrade0]

end SuperGrassmannianHighSpinMED

end InfoGeometry.SuperGrassmannian.SuperMetriplecticMirrorM1AndMEDBridge

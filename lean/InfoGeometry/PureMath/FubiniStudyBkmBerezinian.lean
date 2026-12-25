/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.OddsDensityResolventPolar
import InfoGeometry.PureMath.ErlangenMetricAndKahlersOrder2
import InfoGeometry.PureMath.Order12OperatorCalculusMatrix
import InfoGeometry.InformationGeometry.BKMMetricModularBridge
import InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Fubini-Study Pullback, One-Body Logistic BKM Kernel, and Super-Berezinian

Formalizes three pillars connecting the odds-density polar geometry, one-body logistic and
many-body Boltzmann BKM metrics, and orthosymplectic log-Berezinian potentials:

1. **Fubini-Study Metric in `W`-Coordinates & Polar Pullback:**
   - Complex `fubiniStudyMetric W dW₁ dW₂` and real analogue, symmetry, positive
     definiteness (`fubini_study_eq_zero_iff`), and unitary bi-invariance.
   - Polar coordinate Jacobian identity `(1 + W * Wᴴ)⁻¹ = U * (1 - R) * Uᴴ` and
     `fubini_study_eq_polar_jacobian`, paired with an explicit `2 × 2` separation witness
     showing `(1 - R) ⊗ R` fails when `U ≠ 1`.
   - Commuting radial pullback `fubini_study_radial_pullback`: `(1/4) Re Tr(R(1 - R) dH²)`.
2. **One-Body Logistic BKM Metric & Primal/Dual Separation:**
   - `logisticOccupation`, divided-difference weight `oneBodyBkmWeight`, symmetry, strict
     positivity, scalar 2nd derivative `HasDerivAt`, and Hermitian `oneBodyBkmMetric`.
   - Commuting radial slice equivalence with `4 * fubiniStudyMetric` and the 2nd directional
     derivative of `Re Tr(CFC.log (1 + exp(-(H + t • δH))))`.
   - Strict separation `one_body_bkm_lt_boltzmann_diag` against Boltzmann `bkmWeightScalar`,
     `kuboMoriLComplex` real-lift compatibility, and primal/dual inverse duality with
     `complexBkmMetric` and `dualBkmCovariance`.
3. **Arbitrary-Dimension Super-Berezinian & `OSpMat` Bridge:**
   - Standard even-top-left / odd-bottom-right `complexBlockDiag`, `complexBerezinianDiag`,
     `pos_def_one_sub_exp_neg_of_pos_def`, and `complexSuperLogBerezinian` equal to
     `Re Tr Log(1 + exp(-H_odd)) - Re Tr Log(1 - exp(-H_even))`.
   - `superGramBlock : OSpMat n_even n_odd ℝ` bridge to `ospNegLogBerezinian` plus swapped-block
     sign-flip witness.

## Epistemic Boundary
- **Kernel-proved in this module (Lean 4.36.0, standard axioms only):** All theorems below,
  including commuting radial 2nd directional derivatives and closed T16 witnesses on `Fin 2`
  real/complex matrices and `OSpMat 1 1 ℝ`.
- **CAS-verified (external artifact):** General non-commuting off-diagonal (`h_i ≠ h_j`) 2nd
  Frechet derivative of `Tr Log(1 + exp(-H))` is verified in
  `scripts/cas/parakahler_odds_berezinian_twinframe_audit.json` (`round_trip_verified: true`).
- **Out-of-scope:** Infinite-dimensional operator extensions and physical spacetime models.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder

open InfoGeometry.PureMath.OddsDensityResolventPolar
open InfoGeometry.PureMath.ErlangenMetricAndKahlersOrder2
open InfoGeometry.PureMath.Order12OperatorCalculusMatrix
open InfoGeometry.PureMath.ErlangenLogPotentialOrder01
open InfoGeometry.PureMath.SymmetricConeCayleyLegendre
open InfoGeometry.InformationGeometry.BKM
open InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian
open InfoGeometry.Analysis.ComplexMatrixLogDetCalculus

namespace InfoGeometry.PureMath.FubiniStudyBkmBerezinian

section MatrixExpHelpers

private lemma mat_exp_add_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [RCLike 𝕜] {A B : Matrix ι ι 𝕜} (h : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B := by
  let +nondep : NormedAlgebra ℚ (Matrix ι ι 𝕜) :=
    NormedAlgebra.restrictScalars ℚ 𝕜 (Matrix ι ι 𝕜)
  exact NormedSpace.exp_add_of_commute h

private lemma mat_star_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [RCLike 𝕜] (A : Matrix ι ι 𝕜) :
    star (NormedSpace.exp A) = NormedSpace.exp (star A) := by
  let +nondep : NormedAlgebra ℚ (Matrix ι ι 𝕜) :=
    NormedAlgebra.restrictScalars ℚ 𝕜 (Matrix ι ι 𝕜)
  exact NormedSpace.star_exp A

private lemma mat_exp_units_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [RCLike 𝕜] (u : (Matrix ι ι 𝕜)ˣ) (x : Matrix ι ι 𝕜) :
    NormedSpace.exp ((u : Matrix ι ι 𝕜) * x * (↑u⁻¹ : Matrix ι ι 𝕜)) =
      (u : Matrix ι ι 𝕜) * NormedSpace.exp x * (↑u⁻¹ : Matrix ι ι 𝕜) := by
  let +nondep : NormedAlgebra ℚ (Matrix ι ι 𝕜) :=
    NormedAlgebra.restrictScalars ℚ 𝕜 (Matrix ι ι 𝕜)
  exact NormedSpace.exp_units_conj u x

private lemma mat_commute_exp_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [RCLike 𝕜] {A B : Matrix ι ι 𝕜} (hAB : Commute A B) :
    Commute (NormedSpace.exp A) B := by
  let +nondep : NormedAlgebra ℚ (Matrix ι ι 𝕜) :=
    NormedAlgebra.restrictScalars ℚ 𝕜 (Matrix ι ι 𝕜)
  exact hAB.exp_left

end MatrixExpHelpers

section FubiniStudyMetricAndPolarPullback

variable {n : ℕ}

def fubiniStudyMetric (W dW₁ dW₂ : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (Matrix.trace ((1 + Wᴴ * W)⁻¹ * dW₁ᴴ * (1 + W * Wᴴ)⁻¹ * dW₂)).re

def realFubiniStudyMetric (W dW₁ dW₂ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace ((1 + Wᵀ * W)⁻¹ * dW₁ᵀ * (1 + W * Wᵀ)⁻¹ * dW₂)

lemma pos_def_one_add_mul_conj_self (W : Matrix (Fin n) (Fin n) ℂ) :
    (1 + W * Wᴴ).PosDef := by
  have h : W * Wᴴ = gramMatrix Wᴴ := by
    simp [gramMatrix, Matrix.conjTranspose_conjTranspose]
  rw [h]
  exact pos_def_one_add_gram Wᴴ

lemma pos_def_one_add_mul_transpose_self (W : Matrix (Fin n) (Fin n) ℝ) :
    (1 + W * Wᵀ).PosDef := by
  have h : W * Wᵀ = realGramMatrix Wᵀ := by
    simp [realGramMatrix, Matrix.transpose_transpose]
  rw [h]
  exact pos_def_one_add_real_gram Wᵀ

private lemma inv_mul_self_c {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosDef) :
    M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

private lemma mul_inv_self_c {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosDef) :
    M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

private lemma inv_mul_self_r {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

private lemma mul_inv_self_r {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)

private lemma matrix_inv_eq_of_mul_eq_one_c {M N : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosDef) (hMN : M * N = 1) : M⁻¹ = N := by
  have hDet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  rw [← Matrix.one_mul N, ← Matrix.nonsing_inv_mul M hDet, Matrix.mul_assoc, hMN, Matrix.mul_one]

private lemma matrix_inv_eq_of_mul_eq_one_r {M N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hMN : M * N = 1) : M⁻¹ = N := by
  have hDet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  rw [← Matrix.one_mul N, ← Matrix.nonsing_inv_mul M hDet, Matrix.mul_assoc, hMN, Matrix.mul_one]

theorem fubini_study_symm (W dW₁ dW₂ : Matrix (Fin n) (Fin n) ℂ) :
    fubiniStudyMetric W dW₁ dW₂ = fubiniStudyMetric W dW₂ dW₁ := by
  let A := (1 + Wᴴ * W)⁻¹
  let B := (1 + W * Wᴴ)⁻¹
  have hA : Aᴴ = A := (pos_def_one_add_gram W).inv.isHermitian
  have hB : Bᴴ = B := (pos_def_one_add_mul_conj_self W).inv.isHermitian
  have hconj : (A * dW₁ᴴ * B * dW₂)ᴴ = dW₂ᴴ * B * dW₁ * A := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA, hB,
      Matrix.mul_assoc]
  have htr : Matrix.trace (A * dW₂ᴴ * B * dW₁) =
      star (Matrix.trace (A * dW₁ᴴ * B * dW₂)) := by
    rw [← Matrix.trace_conjTranspose, hconj, Matrix.trace_mul_comm (dW₂ᴴ * B * dW₁) A]
    simp only [mul_assoc]
  unfold fubiniStudyMetric
  change (Matrix.trace (A * dW₁ᴴ * B * dW₂)).re = (Matrix.trace (A * dW₂ᴴ * B * dW₁)).re
  rw [htr, Complex.star_def, Complex.conj_re]

theorem real_fubini_study_symm (W dW₁ dW₂ : Matrix (Fin n) (Fin n) ℝ) :
    realFubiniStudyMetric W dW₁ dW₂ = realFubiniStudyMetric W dW₂ dW₁ := by
  let A := (1 + Wᵀ * W)⁻¹
  let B := (1 + W * Wᵀ)⁻¹
  have hA : Aᵀ = A := (pos_def_one_add_real_gram W).inv.isHermitian
  have hB : Bᵀ = B := (pos_def_one_add_mul_transpose_self W).inv.isHermitian
  have htr : (A * dW₁ᵀ * B * dW₂)ᵀ = dW₂ᵀ * B * dW₁ * A := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA, hB, Matrix.mul_assoc]
  unfold realFubiniStudyMetric
  change Matrix.trace (A * dW₁ᵀ * B * dW₂) = Matrix.trace (A * dW₂ᵀ * B * dW₁)
  rw [← Matrix.trace_transpose, htr, Matrix.trace_mul_comm (dW₂ᵀ * B * dW₁) A]
  simp only [Matrix.mul_assoc]

private lemma trace_conj_mul_self_re_eq_sum_norm_sq (M : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.trace (Mᴴ * M)).re = ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (M i j) := by
  have htr : Matrix.trace (Mᴴ * M) =
      ∑ i : Fin n, ∑ j : Fin n, (Complex.normSq (M j i) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    apply Complex.ext
    · simp [Complex.normSq]
    · simp [Complex.normSq]; ring
  rw [htr, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

private lemma trace_pd_conj_mul_pd_mul_eq_norm_sq
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (dW : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.trace (A * dWᴴ * B * dW)).re =
      (Matrix.trace ((CFC.sqrt B * dW * CFC.sqrt A)ᴴ *
        (CFC.sqrt B * dW * CFC.sqrt A))).re := by
  have hSA_sq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSB_sq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hSA_herm : (CFC.sqrt A)ᴴ = CFC.sqrt A := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hSB_herm : (CFC.sqrt B)ᴴ = CFC.sqrt B := (CFC.sqrt_nonneg B).posSemidef.isHermitian
  generalize CFC.sqrt A = SA at hSA_sq hSA_herm ⊢
  generalize CFC.sqrt B = SB at hSB_sq hSB_herm ⊢
  have hMM : (SB * dW * SA)ᴴ * (SB * dW * SA) = SA * dWᴴ * B * dW * SA := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSA_herm, hSB_herm]
    rw [← Matrix.mul_assoc SA dWᴴ SB,
      ← Matrix.mul_assoc (SA * dWᴴ * SB) (SB * dW) SA,
      ← Matrix.mul_assoc (SA * dWᴴ * SB) SB dW,
      Matrix.mul_assoc (SA * dWᴴ) SB SB, hSB_sq]
  have htr : Matrix.trace (A * dWᴴ * B * dW) =
      Matrix.trace ((SB * dW * SA)ᴴ * (SB * dW * SA)) := by
    rw [hMM, ← hSA_sq]
    rw [Matrix.mul_assoc SA SA dWᴴ, Matrix.mul_assoc SA (SA * dWᴴ) B,
      Matrix.mul_assoc SA (SA * dWᴴ * B) dW,
      Matrix.trace_mul_comm SA (SA * dWᴴ * B * dW)]
  exact congrArg Complex.re htr

theorem fubini_study_nonneg (W dW : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ fubiniStudyMetric W dW dW := by
  have hApd : (1 + Wᴴ * W)⁻¹.PosDef := (pos_def_one_add_gram W).inv
  have hBpd : (1 + W * Wᴴ)⁻¹.PosDef := (pos_def_one_add_mul_conj_self W).inv
  unfold fubiniStudyMetric
  rw [trace_pd_conj_mul_pd_mul_eq_norm_sq hApd hBpd dW, trace_conj_mul_self_re_eq_sum_norm_sq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

theorem fubini_study_eq_zero_iff (W dW : Matrix (Fin n) (Fin n) ℂ) :
    fubiniStudyMetric W dW dW = 0 ↔ dW = 0 := by
  have hApd : (1 + Wᴴ * W)⁻¹.PosDef := (pos_def_one_add_gram W).inv
  have hBpd : (1 + W * Wᴴ)⁻¹.PosDef := (pos_def_one_add_mul_conj_self W).inv
  have hSA_unit : IsUnit (CFC.sqrt (1 + Wᴴ * W)⁻¹) :=
    (CFC.isUnit_sqrt_iff _ hApd.posSemidef.nonneg).2 hApd.isUnit
  have hSB_unit : IsUnit (CFC.sqrt (1 + W * Wᴴ)⁻¹) :=
    (CFC.isUnit_sqrt_iff _ hBpd.posSemidef.nonneg).2 hBpd.isUnit
  let M := CFC.sqrt (1 + W * Wᴴ)⁻¹ * dW * CFC.sqrt (1 + Wᴴ * W)⁻¹
  have hfs : fubiniStudyMetric W dW dW =
      ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (M i j) := by
    unfold fubiniStudyMetric
    rw [trace_pd_conj_mul_pd_mul_eq_norm_sq hApd hBpd dW, trace_conj_mul_self_re_eq_sum_norm_sq]
  constructor
  · intro h0
    rw [hfs] at h0
    have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (M i j))).mp h0
    have hM0 : M = 0 := by
      ext i j
      have hi := hrow0 i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        Complex.normSq_nonneg (M i k))).mp hi j (Finset.mem_univ j)
      exact Complex.normSq_eq_zero.mp hj
    have hM1 : CFC.sqrt (1 + W * Wᴴ)⁻¹ * dW = 0 :=
      hSA_unit.mul_left_eq_zero.mp hM0
    exact hSB_unit.mul_right_eq_zero.mp hM1
  · rintro rfl
    simp [fubiniStudyMetric]

theorem fubini_study_pos (W : Matrix (Fin n) (Fin n) ℂ) {dW : Matrix (Fin n) (Fin n) ℂ}
    (hdW : dW ≠ 0) : 0 < fubiniStudyMetric W dW dW :=
  lt_of_le_of_ne (fubini_study_nonneg W dW)
    (Ne.symm (mt (fubini_study_eq_zero_iff W dW).mp hdW))

private lemma unitary_conj_gram_left {U V W : Matrix (Fin n) (Fin n) ℂ}
    (hUl : Uᴴ * U = 1) (hVl : Vᴴ * V = 1) :
    1 + (U * W * V)ᴴ * (U * W * V) = Vᴴ * (1 + Wᴴ * W) * V := by
  have hprod : (U * W * V)ᴴ * (U * W * V) = Vᴴ * (Wᴴ * W) * V := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc
      Vᴴ * (Wᴴ * Uᴴ) * ((U * W) * V)
          = ((Vᴴ * Wᴴ * Uᴴ) * (U * W)) * V := by
              rw [← Matrix.mul_assoc Vᴴ Wᴴ Uᴴ,
                ← Matrix.mul_assoc (Vᴴ * Wᴴ * Uᴴ) (U * W) V]
      _ = (((Vᴴ * Wᴴ) * (Uᴴ * U)) * W) * V := by
            rw [← Matrix.mul_assoc (Vᴴ * Wᴴ * Uᴴ) U W,
              Matrix.mul_assoc (Vᴴ * Wᴴ) Uᴴ U]
      _ = Vᴴ * (Wᴴ * W) * V := by
            rw [hUl, Matrix.mul_one, Matrix.mul_assoc Vᴴ Wᴴ W]
  rw [hprod]
  symm
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hVl]

private lemma unitary_conj_gram_right {U V W : Matrix (Fin n) (Fin n) ℂ}
    (hUr : U * Uᴴ = 1) (hVr : V * Vᴴ = 1) :
    1 + (U * W * V) * (U * W * V)ᴴ = U * (1 + W * Wᴴ) * Uᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUr]
  congr 1
  rw [← Matrix.mul_assoc (U * W * V) Vᴴ (Wᴴ * Uᴴ),
    Matrix.mul_assoc (U * W) V Vᴴ, hVr, Matrix.mul_one,
    ← Matrix.mul_assoc (U * W) Wᴴ Uᴴ, Matrix.mul_assoc U W Wᴴ]

private lemma unitary_conj_inv_left {U V W : Matrix (Fin n) (Fin n) ℂ}
    (hUl : Uᴴ * U = 1) (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1) :
    (1 + (U * W * V)ᴴ * (U * W * V))⁻¹ = Vᴴ * (1 + Wᴴ * W)⁻¹ * V := by
  have hpd : (1 + (U * W * V)ᴴ * (U * W * V)).PosDef :=
    pos_def_one_add_pos_semidef_complex (Matrix.posSemidef_conjTranspose_mul_self _)
  refine matrix_inv_eq_of_mul_eq_one_c hpd ?_
  rw [unitary_conj_gram_left hUl hVl]
  rw [← Matrix.mul_assoc (Vᴴ * (1 + Wᴴ * W) * V) (Vᴴ * (1 + Wᴴ * W)⁻¹) V,
    ← Matrix.mul_assoc (Vᴴ * (1 + Wᴴ * W) * V) Vᴴ (1 + Wᴴ * W)⁻¹,
    Matrix.mul_assoc (Vᴴ * (1 + Wᴴ * W)) V Vᴴ, hVr, Matrix.mul_one,
    Matrix.mul_assoc Vᴴ (1 + Wᴴ * W) (1 + Wᴴ * W)⁻¹]
  change Vᴴ * ((1 + gramMatrix W) * (1 + gramMatrix W)⁻¹) * V = 1
  rw [mul_inv_self_c (pos_def_one_add_gram W), Matrix.mul_one, hVl]

private lemma unitary_conj_inv_right {U V W : Matrix (Fin n) (Fin n) ℂ}
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (hVr : V * Vᴴ = 1) :
    (1 + (U * W * V) * (U * W * V)ᴴ)⁻¹ = U * (1 + W * Wᴴ)⁻¹ * Uᴴ := by
  have hpd : (1 + (U * W * V) * (U * W * V)ᴴ).PosDef :=
    pos_def_one_add_mul_conj_self (U * W * V)
  refine matrix_inv_eq_of_mul_eq_one_c hpd ?_
  rw [unitary_conj_gram_right hUr hVr]
  rw [← Matrix.mul_assoc (U * (1 + W * Wᴴ) * Uᴴ) (U * (1 + W * Wᴴ)⁻¹) Uᴴ,
    ← Matrix.mul_assoc (U * (1 + W * Wᴴ) * Uᴴ) U (1 + W * Wᴴ)⁻¹,
    Matrix.mul_assoc (U * (1 + W * Wᴴ)) Uᴴ U, hUl, Matrix.mul_one,
    Matrix.mul_assoc U (1 + W * Wᴴ) (1 + W * Wᴴ)⁻¹,
    mul_inv_self_c (pos_def_one_add_mul_conj_self W), Matrix.mul_one, hUr]

private lemma fubini_study_unitary_conj_aux {U V W dW₁ dW₂ : Matrix (Fin n) (Fin n) ℂ}
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1) :
    fubiniStudyMetric (U * W * V) (U * dW₁ * V) (U * dW₂ * V) =
      fubiniStudyMetric W dW₁ dW₂ := by
  unfold fubiniStudyMetric
  rw [unitary_conj_inv_left hUl hVl hVr, unitary_conj_inv_right hUl hUr hVr]
  have hprod :
      Vᴴ * (1 + Wᴴ * W)⁻¹ * V * (U * dW₁ * V)ᴴ *
          (U * (1 + W * Wᴴ)⁻¹ * Uᴴ) * (U * dW₂ * V) =
        Vᴴ * ((1 + Wᴴ * W)⁻¹ * dW₁ᴴ * (1 + W * Wᴴ)⁻¹ * dW₂) * V := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    rw [← Matrix.mul_assoc (Vᴴ * (1 + Wᴴ * W)⁻¹ * V) Vᴴ (dW₁ᴴ * Uᴴ),
      Matrix.mul_assoc (Vᴴ * (1 + Wᴴ * W)⁻¹) V Vᴴ, hVr, Matrix.mul_one,
      ← Matrix.mul_assoc (Vᴴ * (1 + Wᴴ * W)⁻¹) dW₁ᴴ Uᴴ,
      ← Matrix.mul_assoc (Vᴴ * (1 + Wᴴ * W)⁻¹ * dW₁ᴴ * Uᴴ)
        (U * (1 + W * Wᴴ)⁻¹) Uᴴ,
      ← Matrix.mul_assoc (Vᴴ * (1 + Wᴴ * W)⁻¹ * dW₁ᴴ * Uᴴ) U (1 + W * Wᴴ)⁻¹,
      Matrix.mul_assoc (Vᴴ * (1 + Wᴴ * W)⁻¹ * dW₁ᴴ) Uᴴ U, hUl, Matrix.mul_one,
      ← Matrix.mul_assoc (Vᴴ * (1 + Wᴴ * W)⁻¹ * dW₁ᴴ * (1 + W * Wᴴ)⁻¹ * Uᴴ)
        (U * dW₂) V,
      ← Matrix.mul_assoc (Vᴴ * (1 + Wᴴ * W)⁻¹ * dW₁ᴴ * (1 + W * Wᴴ)⁻¹ * Uᴴ)
        U dW₂,
      Matrix.mul_assoc (Vᴴ * (1 + Wᴴ * W)⁻¹ * dW₁ᴴ * (1 + W * Wᴴ)⁻¹) Uᴴ U,
      hUl, Matrix.mul_one,
      Matrix.mul_assoc Vᴴ (1 + Wᴴ * W)⁻¹ dW₁ᴴ,
      Matrix.mul_assoc Vᴴ ((1 + Wᴴ * W)⁻¹ * dW₁ᴴ) (1 + W * Wᴴ)⁻¹,
      Matrix.mul_assoc Vᴴ ((1 + Wᴴ * W)⁻¹ * dW₁ᴴ * (1 + W * Wᴴ)⁻¹) dW₂]
  rw [hprod, Matrix.trace_mul_cycle, hVr, Matrix.one_mul]

theorem fubini_study_unitary_biinvariant (U V : Matrix.unitaryGroup (Fin n) ℂ)
    (W dW₁ dW₂ : Matrix (Fin n) (Fin n) ℂ) :
    fubiniStudyMetric (U.1 * W * V.1) (U.1 * dW₁ * V.1) (U.1 * dW₂ * V.1) =
      fubiniStudyMetric W dW₁ dW₂ := by
  have hUl : U.1ᴴ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hUr : U.1 * U.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  have hVl : V.1ᴴ * V.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self V
  have hVr : V.1 * V.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self V
  exact fubini_study_unitary_conj_aux hUl hUr hVl hVr

private lemma exp_neg_half_hermitian {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    (NormedSpace.exp (-(1 / 2 : ℂ) • H))ᴴ = NormedSpace.exp (-(1 / 2 : ℂ) • H) := by
  have hHs : star H = H := hH.eq
  change star (NormedSpace.exp (-(1 / 2 : ℂ) • H)) = _
  rw [mat_star_exp, star_smul, hHs]
  congr 2
  norm_num

theorem inv_one_add_mul_conj_polar {W U H : Matrix (Fin n) (Fin n) ℂ}
    (hW : W = U * NormedSpace.exp (-(1 / 2 : ℂ) • H))
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (hH : H.IsHermitian) :
    (1 + W * Wᴴ)⁻¹ = U * (1 - densityOfWeight W) * Uᴴ := by
  have hE : (NormedSpace.exp (-(1 / 2 : ℂ) • H))ᴴ = NormedSpace.exp (-(1 / 2 : ℂ) • H) :=
    exp_neg_half_hermitian hH
  have hEE : NormedSpace.exp (-(1 / 2 : ℂ) • H) * NormedSpace.exp (-(1 / 2 : ℂ) • H) =
      Wᴴ * W := by
    have hG := polar_gram_eq_exp_neg hW hUl hH
    unfold gramMatrix at hG
    have hsum : -(1 / 2 : ℂ) • H + -(1 / 2 : ℂ) • H = -H := by
      rw [← add_smul]; norm_num
    rw [hG, ← hsum, mat_exp_add_of_commute (Commute.refl _)]
  have hWW : W * Wᴴ = U * (Wᴴ * W) * Uᴴ := by
    nth_rw 1 [hW, hW]
    rw [Matrix.conjTranspose_mul, hE]
    rw [← Matrix.mul_assoc (U * NormedSpace.exp (-(1 / 2 : ℂ) • H))
        (NormedSpace.exp (-(1 / 2 : ℂ) • H)) Uᴴ,
      Matrix.mul_assoc U (NormedSpace.exp (-(1 / 2 : ℂ) • H))
        (NormedSpace.exp (-(1 / 2 : ℂ) • H)),
      hEE]
  have h1WW : 1 + W * Wᴴ = U * (1 + gramMatrix W) * Uᴴ := by
    rw [hWW, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUr]
    rfl
  have h1R : 1 - densityOfWeight W = (1 + gramMatrix W)⁻¹ :=
    one_sub_density_of_weight_eq_inv W
  have hpdWW : (1 + W * Wᴴ).PosDef := pos_def_one_add_mul_conj_self W
  refine matrix_inv_eq_of_mul_eq_one_c hpdWW ?_
  rw [h1WW, h1R]
  rw [← Matrix.mul_assoc (U * (1 + gramMatrix W) * Uᴴ) (U * (1 + gramMatrix W)⁻¹) Uᴴ,
    ← Matrix.mul_assoc (U * (1 + gramMatrix W) * Uᴴ) U (1 + gramMatrix W)⁻¹,
    Matrix.mul_assoc (U * (1 + gramMatrix W)) Uᴴ U, hUl, Matrix.mul_one,
    Matrix.mul_assoc U (1 + gramMatrix W) (1 + gramMatrix W)⁻¹,
    mul_inv_self_c (pos_def_one_add_gram W), Matrix.mul_one, hUr]

theorem fubini_study_eq_polar_jacobian {W U H : Matrix (Fin n) (Fin n) ℂ}
    (hW : W = U * NormedSpace.exp (-(1 / 2 : ℂ) • H))
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (hH : H.IsHermitian)
    (dW₁ dW₂ : Matrix (Fin n) (Fin n) ℂ) :
    fubiniStudyMetric W dW₁ dW₂ =
      (Matrix.trace ((1 - densityOfWeight W) * dW₁ᴴ *
        (U * (1 - densityOfWeight W) * Uᴴ) * dW₂)).re := by
  unfold fubiniStudyMetric
  have h1 : (1 + Wᴴ * W)⁻¹ = 1 - densityOfWeight W :=
    (one_sub_density_of_weight_eq_inv W).symm
  have h2 : (1 + W * Wᴴ)⁻¹ = U * (1 - densityOfWeight W) * Uᴴ :=
    inv_one_add_mul_conj_polar hW hUl hUr hH
  rw [h1, h2]

theorem fubini_study_wrong_tensor_witness :
    ∃ W U dW : Matrix (Fin 2) (Fin 2) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ U ≠ 1 ∧
      (Matrix.trace ((1 - densityOfWeight W) * dWᴴ * densityOfWeight W * dW)).re ≠
        fubiniStudyMetric W dW dW := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  let W : Matrix (Fin 2) (Fin 2) ℂ := !![0, 2; 1, 0]
  let dW : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  refine ⟨W, U, dW, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [U, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [U, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    norm_num [U] at h00
  · have hG : gramMatrix W = !![1, 0; 0, 4] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [gramMatrix, W, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]; norm_num)
    have hWW : W * Wᴴ = !![4, 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [W, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]; norm_num)
    have hinv1 : (1 + Wᴴ * W)⁻¹ = !![(1 / 2 : ℂ), 0; 0, 1 / 5] := by
      refine matrix_inv_eq_of_mul_eq_one_c (pos_def_one_add_gram W) ?_
      change (1 + gramMatrix W) * !![(1 / 2 : ℂ), 0; 0, 1 / 5] = 1
      rw [hG]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]; norm_num)
    have hinv2 : (1 + W * Wᴴ)⁻¹ = !![(1 / 5 : ℂ), 0; 0, 1 / 2] := by
      refine matrix_inv_eq_of_mul_eq_one_c (pos_def_one_add_mul_conj_self W) ?_
      rw [hWW]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]; norm_num)
    have hR : densityOfWeight W = !![(1 / 2 : ℂ), 0; 0, 4 / 5] := by
      unfold densityOfWeight
      have hG_inv : (1 + gramMatrix W)⁻¹ = !![(1 / 2 : ℂ), 0; 0, 1 / 5] := hinv1
      rw [hG_inv, hG]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num)
    have h1R : 1 - densityOfWeight W = !![(1 / 2 : ℂ), 0; 0, 1 / 5] := by
      rw [hR]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_fin_one]; norm_num)
    have hfs : fubiniStudyMetric W dW dW = 1 / 10 := by
      unfold fubiniStudyMetric
      rw [hinv1, hinv2]
      simp only [dW, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        Complex.add_re, Complex.mul_re]
      norm_num
    have hwrong :
        (Matrix.trace ((1 - densityOfWeight W) * dWᴴ * densityOfWeight W * dW)).re = 1 / 4 := by
      rw [h1R, hR]
      simp only [dW, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        Complex.add_re, Complex.mul_re]
      norm_num
    rw [hfs, hwrong]
    norm_num

private lemma commute_inv_of_commute {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A) (hAB : Commute A B) : Commute A⁻¹ B := by
  have hDet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hL : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hDet
  have hR : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hDet
  change A⁻¹ * B = B * A⁻¹
  calc
    A⁻¹ * B = A⁻¹ * B * (A * A⁻¹) := by rw [hR, mul_one]
    _ = A⁻¹ * (B * A) * A⁻¹ := by simp only [mul_assoc]
    _ = A⁻¹ * (A * B) * A⁻¹ := by rw [hAB.symm.eq]
    _ = (A⁻¹ * A) * B * A⁻¹ := by simp only [mul_assoc]
    _ = B * A⁻¹ := by rw [hL, one_mul]

private lemma commute_exp_left_of_commute {A B : Matrix (Fin n) (Fin n) ℂ}
    (hAB : Commute A B) : Commute (NormedSpace.exp A) B :=
  mat_commute_exp_left hAB

theorem fubini_study_radial_pullback {W U H dH dW : Matrix (Fin n) (Fin n) ℂ}
    (hW : W = U * NormedSpace.exp (-(1 / 2 : ℂ) • H))
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (hH : H.IsHermitian)
    (hdH : dH.IsHermitian) (hcomm : Commute H dH)
    (hdW : dW = -(1 / 2 : ℂ) • (W * dH)) :
    fubiniStudyMetric W dW dW =
      (1 / 4 : ℝ) *
        (Matrix.trace (densityOfWeight W * (1 - densityOfWeight W) * (dH * dH))).re := by
  let R := densityOfWeight W
  let E := NormedSpace.exp (-(1 / 2 : ℂ) • H)
  have hE : Eᴴ = E := exp_neg_half_hermitian hH
  have hG : gramMatrix W = NormedSpace.exp (-H) := polar_gram_eq_exp_neg hW hUl hH
  have hE_comm_H : Commute E H := by
    have hc : Commute (-(1 / 2 : ℂ) • H) H := (Commute.refl H).smul_left _
    exact commute_exp_left_of_commute hc
  have hE_comm_1R : Commute E (1 - R) := by
    have hc1 : Commute E (1 + gramMatrix W) := by
      rw [hG]
      exact (Commute.one_right E).add_right
        (commute_exp_left_of_commute hE_comm_H.symm.neg_left).symm
    rw [show 1 - R = (1 + gramMatrix W)⁻¹ from one_sub_density_of_weight_eq_inv W]
    exact (commute_inv_of_commute (pos_def_one_add_gram W).isUnit hc1.symm).symm
  have hdH_comm_1R : Commute dH (1 - R) := by
    have hc_exp : Commute (NormedSpace.exp (-H)) dH :=
      commute_exp_left_of_commute hcomm.neg_left
    have hc1 : Commute (1 + gramMatrix W) dH := by
      rw [hG]
      exact (Commute.one_left dH).add_left hc_exp
    rw [show 1 - R = (1 + gramMatrix W)⁻¹ from one_sub_density_of_weight_eq_inv W]
    exact (commute_inv_of_commute (pos_def_one_add_gram W).isUnit hc1).symm
  have hdH_comm_R : Commute dH R := by
    have hR : R = 1 - (1 - R) := by abel
    rw [hR]
    exact (Commute.one_right dH).sub_right hdH_comm_1R
  have hEE : E * E = gramMatrix W := by
    have hsum : -(1 / 2 : ℂ) • H + -(1 / 2 : ℂ) • H = -H := by
      rw [← add_smul]; norm_num
    rw [hG, ← hsum]
    exact (mat_exp_add_of_commute (Commute.refl _)).symm
  have hmid : Wᴴ * U * (1 - R) * Uᴴ * W = R := by
    rw [hW, Matrix.conjTranspose_mul]
    change (Eᴴ * Uᴴ) * U * (1 - R) * Uᴴ * (U * E) = R
    rw [hE]
    calc
      E * Uᴴ * U * (1 - R) * Uᴴ * (U * E)
          = E * (Uᴴ * U) * (1 - R) * (Uᴴ * U) * E := by simp only [Matrix.mul_assoc]
      _ = E * (1 - R) * E := by rw [hUl, Matrix.mul_one, Matrix.mul_one]
      _ = E * ((1 - R) * E) := by rw [Matrix.mul_assoc]
      _ = E * (E * (1 - R)) := by rw [hE_comm_1R.eq]
      _ = (E * E) * (1 - R) := by rw [← Matrix.mul_assoc]
      _ = gramMatrix W * (1 + gramMatrix W)⁻¹ := by
            rw [hEE, one_sub_density_of_weight_eq_inv W]
      _ = R := rfl
  have hdWH : dWᴴ = -(1 / 2 : ℂ) • (dH * Wᴴ) := by
    rw [hdW, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hdH.eq]
    congr 1
    norm_num
  rw [fubini_study_eq_polar_jacobian hW hUl hUr hH dW dW]
  have hmat :
      (1 - R) * dWᴴ * (U * (1 - R) * Uᴴ) * dW =
        (1 / 4 : ℂ) • (R * (1 - R) * (dH * dH)) := by
    rw [hdWH, hdW]
    calc
      (1 - R) * (-(1 / 2 : ℂ) • (dH * Wᴴ)) * (U * (1 - R) * Uᴴ) * (-(1 / 2 : ℂ) • (W * dH))
          = (-(1 / 2 : ℂ) * -(1 / 2 : ℂ)) •
              ((1 - R) * dH * (Wᴴ * U * (1 - R) * Uᴴ * W) * dH) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      _ = (1 / 4 : ℂ) • ((1 - R) * dH * R * dH) := by
            rw [hmid]
            congr 1
            norm_num
      _ = (1 / 4 : ℂ) • ((1 - R) * (R * dH) * dH) := by
            rw [Matrix.mul_assoc (1 - R) dH R, hdH_comm_R.eq, ← Matrix.mul_assoc]
      _ = (1 / 4 : ℂ) • (R * (1 - R) * (dH * dH)) := by
            rw [← Matrix.mul_assoc (1 - R) R dH, ← commute_density_one_sub R,
              Matrix.mul_assoc (R * (1 - R)) dH dH]
  change (Matrix.trace ((1 - R) * dWᴴ * (U * (1 - R) * Uᴴ) * dW)).re = _
  rw [hmat, Matrix.trace_smul, smul_eq_mul]
  have hre : ((1 / 4 : ℂ) * Matrix.trace (R * (1 - R) * (dH * dH))).re =
      (1 / 4 : ℝ) * (Matrix.trace (R * (1 - R) * (dH * dH))).re := by
    have hc : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
    rw [hc, Complex.re_ofReal_mul]
  exact hre

end FubiniStudyMetricAndPolarPullback

section OneBodyLogisticBkmAndSeparation

def logisticOccupation (h : ℝ) : ℝ :=
  (1 + Real.exp h)⁻¹

def oneBodyBkmWeight (h₁ h₂ : ℝ) : ℝ :=
  if h₁ = h₂ then
    logisticOccupation h₁ * (1 - logisticOccupation h₁)
  else
    (logisticOccupation h₁ - logisticOccupation h₂) / (h₂ - h₁)

def phiOneBody (h : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-h))

lemma logistic_occupation_pos (h : ℝ) : 0 < logisticOccupation h := by
  unfold logisticOccupation
  positivity

lemma logistic_occupation_lt_one (h : ℝ) : logisticOccupation h < 1 := by
  unfold logisticOccupation
  exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos h])

lemma logistic_occupation_strict_anti {h₁ h₂ : ℝ} (h : h₁ < h₂) :
    logisticOccupation h₂ < logisticOccupation h₁ := by
  unfold logisticOccupation
  have hexp : Real.exp h₁ < Real.exp h₂ := Real.exp_lt_exp.mpr h
  exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith)

theorem one_body_bkm_weight_symm (h₁ h₂ : ℝ) :
    oneBodyBkmWeight h₁ h₂ = oneBodyBkmWeight h₂ h₁ := by
  unfold oneBodyBkmWeight
  by_cases h : h₁ = h₂
  · rw [h]
  · have hne : h₂ ≠ h₁ := Ne.symm h
    rw [ite_eq_right h, ite_eq_right hne]
    have hnum : logisticOccupation h₁ - logisticOccupation h₂ =
        -(logisticOccupation h₂ - logisticOccupation h₁) := by ring
    have hden : h₂ - h₁ = -(h₁ - h₂) := by ring
    rw [hnum, hden, neg_div_neg_eq]

theorem one_body_bkm_weight_pos (h₁ h₂ : ℝ) : 0 < oneBodyBkmWeight h₁ h₂ := by
  unfold oneBodyBkmWeight
  by_cases h : h₁ = h₂
  · rw [ite_eq_left h]
    exact mul_pos (logistic_occupation_pos h₁) (sub_pos.mpr (logistic_occupation_lt_one h₁))
  · rw [ite_eq_right h]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact div_pos (sub_pos.mpr (logistic_occupation_strict_anti hlt)) (sub_pos.mpr hlt)
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (logistic_occupation_strict_anti hgt))
        (sub_neg.mpr hgt)

theorem has_deriv_at_phi_one_body (h : ℝ) :
    HasDerivAt phiOneBody (-logisticOccupation h) h := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (-Real.exp (-h)) h := by
    have he := ((hasDerivAt_id h).neg).exp
    simpa using he.const_add 1
  have hpos : 1 + Real.exp (-h) ≠ 0 := by positivity
  have h2 : HasDerivAt phiOneBody (-Real.exp (-h) / (1 + Real.exp (-h))) h := by
    unfold phiOneBody
    exact h1.log hpos
  convert h2 using 1
  unfold logisticOccupation
  rw [Real.exp_neg]
  have hexp : Real.exp h ≠ 0 := (Real.exp_pos h).ne'
  field_simp [hexp]
  ring

theorem has_deriv_at_deriv_phi_one_body (h : ℝ) :
    HasDerivAt (fun x => -logisticOccupation x) (oneBodyBkmWeight h h) h := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + Real.exp x) (Real.exp h) h := by
    simpa using (Real.hasDerivAt_exp h).const_add 1
  have hpos : 1 + Real.exp h ≠ 0 := by positivity
  have h2 : HasDerivAt logisticOccupation (-Real.exp h / (1 + Real.exp h) ^ 2) h := by
    unfold logisticOccupation
    exact h1.inv hpos
  convert h2.neg using 1
  unfold oneBodyBkmWeight logisticOccupation
  rw [ite_eq_left rfl]
  field_simp [hpos]
  ring

theorem second_deriv_phi_one_body (h : ℝ) :
    deriv (deriv phiOneBody) h = oneBodyBkmWeight h h := by
  have heq : deriv phiOneBody = fun x => -logisticOccupation x := by
    ext x
    exact (has_deriv_at_phi_one_body x).deriv
  rw [heq]
  exact (has_deriv_at_deriv_phi_one_body h).deriv

theorem one_body_bkm_lt_boltzmann_diag (h : ℝ) :
    oneBodyBkmWeight h h < bkmWeightScalar h h := by
  unfold oneBodyBkmWeight logisticOccupation bkmWeightScalar
  rw [ite_eq_left rfl, ite_eq_left rfl, Real.exp_neg]
  have hexp : 0 < Real.exp h := Real.exp_pos h
  have h1p : 0 < 1 + Real.exp h := by positivity
  have hden : 0 < (1 + Real.exp h) ^ 2 := by positivity
  have hid : (1 + Real.exp h)⁻¹ * (1 - (1 + Real.exp h)⁻¹) =
      Real.exp h / (1 + Real.exp h) ^ 2 := by
    field_simp [h1p.ne']
    ring
  rw [hid, div_lt_iff₀ hden, ← mul_lt_mul_iff_right₀ hexp,
    ← mul_assoc (Real.exp h) (Real.exp h)⁻¹ ((1 + Real.exp h) ^ 2),
    mul_inv_cancel₀ hexp.ne', one_mul]
  nlinarith

def oneBodyBkmMetric {n : ℕ} (H δ₁ δ₂ : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  if hH : H.IsHermitian then
    let U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary
    let eig := hH.eigenvalues
    (∑ i : Fin n, ∑ j : Fin n,
      (oneBodyBkmWeight (eig i) (eig j) : ℂ) *
        starRingEnd ℂ ((star U * δ₁ * U) i j) * (star U * δ₂ * U) i j).re
  else 0

theorem one_body_bkm_metric_symm {n : ℕ} (H δ₁ δ₂ : Matrix (Fin n) (Fin n) ℂ) :
    oneBodyBkmMetric H δ₁ δ₂ = oneBodyBkmMetric H δ₂ δ₁ := by
  unfold oneBodyBkmMetric
  split_ifs with hH
  · rw [Complex.re_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, zero_mul, add_zero, neg_mul, mul_neg,
      sub_neg_eq_add, mul_comm, mul_left_comm, mul_assoc]
  · rfl

theorem one_body_bkm_metric_nonneg {n : ℕ} (H δ : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ oneBodyBkmMetric H δ δ := by
  unfold oneBodyBkmMetric
  split_ifs with hH
  · rw [Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    let U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary
    have hns : starRingEnd ℂ ((star U * δ * U) i j) * (star U * δ * U) i j =
        (Complex.normSq ((star U * δ * U) i j) : ℂ) := by
      apply Complex.ext
      · simp [Complex.normSq]
      · simp [Complex.normSq]; ring
    rw [mul_assoc, hns, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (one_body_bkm_weight_pos _ _).le (Complex.normSq_nonneg _)
  · exact le_rfl

theorem one_body_bkm_metric_eq_zero_iff {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (δ : Matrix (Fin n) (Fin n) ℂ) :
    oneBodyBkmMetric H δ δ = 0 ↔ δ = 0 := by
  let U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary
  let Δ : Matrix (Fin n) (Fin n) ℂ := star U * δ * U
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hre : oneBodyBkmMetric H δ δ =
      ∑ i : Fin n, ∑ j : Fin n,
        oneBodyBkmWeight (hH.eigenvalues i) (hH.eigenvalues j) * Complex.normSq (Δ i j) := by
    unfold oneBodyBkmMetric
    rw [dite_eq_left hH, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hns : starRingEnd ℂ (Δ i j) * Δ i j = (Complex.normSq (Δ i j) : ℂ) := by
      apply Complex.ext
      · simp [Complex.normSq]
      · simp [Complex.normSq]; ring
    rw [mul_assoc]
    dsimp only [Δ, U] at hns ⊢
    rw [hns, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre]
  constructor
  · intro h0
    have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (one_body_bkm_weight_pos _ _).le
        (Complex.normSq_nonneg _))).mp h0
    have hΔ0 : Δ = 0 := by
      ext i j
      have hi := hrow0 i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        mul_nonneg (one_body_bkm_weight_pos _ _).le (Complex.normSq_nonneg _))).mp
        hi j (Finset.mem_univ j)
      have hns0 : Complex.normSq (Δ i j) = 0 :=
        (mul_eq_zero.mp hj).resolve_left (one_body_bkm_weight_pos _ _).ne'
      exact Complex.normSq_eq_zero.mp hns0
    calc
      δ = (U * star U) * δ * (U * star U) := by rw [hUU, one_mul, mul_one]
      _ = U * Δ * star U := by dsimp [Δ]; simp only [mul_assoc]
      _ = 0 := by rw [hΔ0, Matrix.mul_zero, Matrix.zero_mul]
  · rintro rfl
    simp [Δ]

private lemma spectral_theorem_eq_c {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) :
    H = (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun i : Fin n => (hH.eigenvalues i : ℂ)) *
      star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem

private lemma exp_eq_conj_diagonal_hermitian {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (c : ℂ) :
    NormedSpace.exp (c • H) =
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i : Fin n => NormedSpace.exp (c * (hH.eigenvalues i : ℂ))) *
        star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
  let U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let u : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨U, star U, hUU, hUsU⟩
  have hspec_base : H = U * Matrix.diagonal (fun i : Fin n => (hH.eigenvalues i : ℂ)) * star U :=
    spectral_theorem_eq_c hH
  have hspec : c • H =
      (u : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i : Fin n => c * (hH.eigenvalues i : ℂ)) *
        (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
    nth_rw 1 [hspec_base]
    change c • (U * Matrix.diagonal (fun i : Fin n => (hH.eigenvalues i : ℂ)) * star U) =
      U * Matrix.diagonal (fun i : Fin n => c * (hH.eigenvalues i : ℂ)) * star U
    rw [← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hspec, mat_exp_units_conj, Matrix.exp_diagonal]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij]

theorem one_body_bkm_metric_commute_eq_trace {n : ℕ}
    {W U H δH : Matrix (Fin n) (Fin n) ℂ}
    (hW : W = U * NormedSpace.exp (-(1 / 2 : ℂ) • H))
    (hUl : Uᴴ * U = 1) (hH : H.IsHermitian) (hδ : δH.IsHermitian)
    (hcomm : Commute H δH) :
    oneBodyBkmMetric H δH δH =
      (Matrix.trace (densityOfWeight W * (1 - densityOfWeight W) * (δH * δH))).re := by
  let V : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary
  let eig := hH.eigenvalues
  let Δ : Matrix (Fin n) (Fin n) ℂ := star V * δH * V
  have hVV : V * star V = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hVsV : star V * V = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hD_eq : Matrix.diagonal (fun i : Fin n => (eig i : ℂ)) = star V * H * V := by
    have hs : H = V * Matrix.diagonal (fun i : Fin n => (eig i : ℂ)) * star V := by
      simpa [V, eig, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
    rw [hs]
    symm
    calc
      star V * (V * Matrix.diagonal (fun i : Fin n => (eig i : ℂ)) * star V) * V
          = (star V * V) * Matrix.diagonal (fun i : Fin n => (eig i : ℂ)) * (star V * V) := by
            simp only [mul_assoc]
      _ = Matrix.diagonal (fun i : Fin n => (eig i : ℂ)) := by
            rw [hVsV, Matrix.one_mul, Matrix.mul_one]
  have hD_comm : Commute (Matrix.diagonal (fun i : Fin n => (eig i : ℂ))) Δ := by
    change Matrix.diagonal (fun i : Fin n => (eig i : ℂ)) * Δ =
      Δ * Matrix.diagonal (fun i : Fin n => (eig i : ℂ))
    rw [hD_eq]
    dsimp [Δ]
    calc
      (star V * H * V) * (star V * δH * V)
          = star V * H * (V * star V) * δH * V := by simp only [mul_assoc]
      _ = star V * (H * δH) * V := by rw [hVV, Matrix.mul_one]; simp only [mul_assoc]
      _ = star V * (δH * H) * V := by rw [hcomm.eq]
      _ = star V * δH * (V * star V) * H * V := by
            rw [hVV, Matrix.mul_one]; simp only [mul_assoc]
      _ = (star V * δH * V) * (star V * H * V) := by simp only [mul_assoc]
  have hΔ_off : ∀ i j : Fin n, eig i ≠ eig j → Δ i j = 0 := by
    intro i j hij
    have hm := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hD_comm.eq
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hm
    have hsub : ((eig i : ℂ) - (eig j : ℂ)) * Δ i j = 0 := by
      calc
        ((eig i : ℂ) - (eig j : ℂ)) * Δ i j = (eig i : ℂ) * Δ i j - Δ i j * (eig j : ℂ) := by
          ring
        _ = 0 := sub_eq_zero.mpr hm
    have hne : (eig i : ℂ) - (eig j : ℂ) ≠ 0 := by
      intro hz
      exact hij (Complex.ofReal_injective (sub_eq_zero.mp hz))
    exact (mul_eq_zero.mp hsub).resolve_left hne
  have hR_eq : densityOfWeight W =
      V * Matrix.diagonal (fun i : Fin n => (logisticOccupation (eig i) : ℂ)) * star V := by
    rw [density_of_polar_eq_inv_one_add_exp hW hUl hH]
    have hexpH : 1 + NormedSpace.exp H =
        V * Matrix.diagonal (fun i : Fin n => ((1 + Real.exp (eig i) : ℝ) : ℂ)) * star V := by
      have he := exp_eq_conj_diagonal_hermitian hH 1
      rw [one_smul] at he
      rw [he]
      have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = V * (1 : Matrix (Fin n) (Fin n) ℂ) * star V := by
        rw [Matrix.mul_one, hVV]
      calc
        1 + V * Matrix.diagonal (fun i : Fin n => NormedSpace.exp (1 * (eig i : ℂ))) * star V
            = V * (1 : Matrix (Fin n) (Fin n) ℂ) * star V +
                V * Matrix.diagonal (fun i : Fin n => NormedSpace.exp (1 * (eig i : ℂ))) *
                  star V := by rw [← h1]
        _ = V * (1 + Matrix.diagonal (fun i : Fin n => NormedSpace.exp (1 * (eig i : ℂ)))) *
              star V := by rw [Matrix.mul_add, Matrix.add_mul]
        _ = V * Matrix.diagonal (fun i : Fin n => ((1 + Real.exp (eig i) : ℝ) : ℂ)) *
              star V := by
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, one_mul]
              rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Complex.ofReal_add,
                Complex.ofReal_one]
            · simp [hij]
    have hdiag_inv :
        Matrix.diagonal (fun i : Fin n => ((1 + Real.exp (eig i) : ℝ) : ℂ)) *
          Matrix.diagonal (fun i : Fin n => (logisticOccupation (eig i) : ℂ)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        unfold logisticOccupation
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        rw [← Complex.ofReal_mul,
          mul_inv_cancel₀ (by positivity : (1 + Real.exp (eig i) : ℝ) ≠ 0), Complex.ofReal_one]
      · simp [hij]
    have h1exp_pd : (1 + NormedSpace.exp H).PosDef := by
      have hdiag : (Matrix.diagonal (fun i : Fin n =>
          ((1 + Real.exp (eig i) : ℝ) : ℂ))).PosDef := by
        rw [Matrix.posDef_diagonal_iff]
        intro i; exact_mod_cast (by positivity : (0 : ℝ) < 1 + Real.exp (eig i))
      have hU_inj : Function.Injective (star V).mulVec :=
        Matrix.mulVec_injective_of_isUnit ⟨⟨star V, V, hVsV, hVV⟩, rfl⟩
      have hs : (star V)ᴴ = V := by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      rw [hexpH]
      simpa [hs] using hdiag.conjTranspose_mul_mul_same hU_inj
    refine matrix_inv_eq_of_mul_eq_one_c h1exp_pd ?_
    rw [hexpH]
    calc
      V * Matrix.diagonal (fun i : Fin n => ((1 + Real.exp (eig i) : ℝ) : ℂ)) * star V *
          (V * Matrix.diagonal (fun i : Fin n => (logisticOccupation (eig i) : ℂ)) * star V)
          = V * Matrix.diagonal (fun i : Fin n => ((1 + Real.exp (eig i) : ℝ) : ℂ)) *
              (star V * V) * Matrix.diagonal (fun i : Fin n => (logisticOccupation (eig i) : ℂ)) *
              star V := by simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun i : Fin n => ((1 + Real.exp (eig i) : ℝ) : ℂ)) *
              Matrix.diagonal (fun i : Fin n => (logisticOccupation (eig i) : ℂ))) * star V := by
            rw [hVsV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hdiag_inv, Matrix.mul_one, hVV]
  have h1R_eq : 1 - densityOfWeight W =
      V * Matrix.diagonal (fun i : Fin n => ((1 - logisticOccupation (eig i) : ℝ) : ℂ)) * star V := by
    rw [hR_eq]
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = V * (1 : Matrix (Fin n) (Fin n) ℂ) * star V := by
      rw [Matrix.mul_one, hVV]
    calc
      1 - V * Matrix.diagonal (fun i : Fin n => (logisticOccupation (eig i) : ℂ)) * star V
          = V * (1 : Matrix (Fin n) (Fin n) ℂ) * star V -
              V * Matrix.diagonal (fun i : Fin n => (logisticOccupation (eig i) : ℂ)) * star V := by
            rw [← h1]
      _ = V * (1 - Matrix.diagonal (fun i : Fin n => (logisticOccupation (eig i) : ℂ))) *
            star V := by rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = V * Matrix.diagonal (fun i : Fin n => ((1 - logisticOccupation (eig i) : ℝ) : ℂ)) *
            star V := by
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hδ_eq : δH = V * Δ * star V := by
    dsimp [Δ]
    calc
      δH = (V * star V) * δH * (V * star V) := by rw [hVV, Matrix.one_mul, Matrix.mul_one]
      _ = V * (star V * δH * V) * star V := by simp only [Matrix.mul_assoc]
  have hΔ_herm : Δᴴ = Δ := by
    dsimp [Δ]
    have h1 : (star V : Matrix (Fin n) (Fin n) ℂ)ᴴ = V := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    have h2 : (V : Matrix (Fin n) (Fin n) ℂ)ᴴ = star V :=
      (Matrix.star_eq_conjTranspose V).symm
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h1, h2, hδ.eq, Matrix.mul_assoc]
  have hprod :
      densityOfWeight W * (1 - densityOfWeight W) * (δH * δH) =
        V * (Matrix.diagonal (fun i : Fin n =>
            ((logisticOccupation (eig i) * (1 - logisticOccupation (eig i)) : ℝ) : ℂ)) *
          (Δ * Δ)) * star V := by
    rw [h1R_eq, hR_eq, hδ_eq]
    calc
      (V * Matrix.diagonal (fun i : Fin n => (logisticOccupation (eig i) : ℂ)) * star V) *
          (V * Matrix.diagonal (fun i : Fin n => ((1 - logisticOccupation (eig i) : ℝ) : ℂ)) *
            star V) *
          ((V * Δ * star V) * (V * Δ * star V))
          = V * Matrix.diagonal (fun i : Fin n => (logisticOccupation (eig i) : ℂ)) *
              (star V * V) *
              Matrix.diagonal (fun i : Fin n => ((1 - logisticOccupation (eig i) : ℝ) : ℂ)) *
              (star V * V) * Δ * (star V * V) * Δ * star V := by
            simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun i : Fin n => (logisticOccupation (eig i) : ℂ)) *
              Matrix.diagonal (fun i : Fin n => ((1 - logisticOccupation (eig i) : ℝ) : ℂ)) *
              (Δ * Δ)) * star V := by
            rw [hVsV]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun i : Fin n =>
              ((logisticOccupation (eig i) * (1 - logisticOccupation (eig i)) : ℝ) : ℂ)) *
            (Δ * Δ)) * star V := by
            rw [Matrix.diagonal_mul_diagonal]
            simp only [Complex.ofReal_mul]
  have htr : Matrix.trace (densityOfWeight W * (1 - densityOfWeight W) * (δH * δH)) =
      ∑ i : Fin n, ∑ j : Fin n,
        ((logisticOccupation (eig i) * (1 - logisticOccupation (eig i)) : ℝ) : ℂ) *
          (Complex.normSq (Δ i j) : ℂ) := by
    rw [hprod, Matrix.trace_mul_cycle, hVsV, Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hji : Δ j i = starRingEnd ℂ (Δ i j) := by
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M j i) hΔ_herm
      simpa [Matrix.conjTranspose_apply] using h.symm
    have hns : Δ i j * Δ j i = (Complex.normSq (Δ i j) : ℂ) := by
      rw [hji]
      apply Complex.ext
      · simp [Complex.normSq]
      · simp [Complex.normSq]; ring
    rw [hns]
  have hlhs : oneBodyBkmMetric H δH δH =
      ∑ i : Fin n, ∑ j : Fin n,
        oneBodyBkmWeight (eig i) (eig j) * Complex.normSq (Δ i j) := by
    unfold oneBodyBkmMetric
    rw [dite_eq_left hH, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hns : starRingEnd ℂ (Δ i j) * Δ i j = (Complex.normSq (Δ i j) : ℂ) := by
      apply Complex.ext
      · simp [Complex.normSq]
      · simp [Complex.normSq]; ring
    rw [mul_assoc]
    dsimp only [Δ, V, eig] at hns ⊢
    rw [hns, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hlhs, htr, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  by_cases hij : eig i = eig j
  · simp [oneBodyBkmWeight, hij]
  · simp [hΔ_off i j hij]

theorem one_body_bkm_commute_eq_four_fubini_study {n : ℕ}
    {W U H δH dW : Matrix (Fin n) (Fin n) ℂ}
    (hW : W = U * NormedSpace.exp (-(1 / 2 : ℂ) • H))
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (hH : H.IsHermitian) (hδ : δH.IsHermitian)
    (hcomm : Commute H δH) (hdW : dW = -(1 / 2 : ℂ) • (W * δH)) :
    oneBodyBkmMetric H δH δH = 4 * fubiniStudyMetric W dW dW := by
  rw [one_body_bkm_metric_commute_eq_trace hW hUl hH hδ hcomm,
    fubini_study_radial_pullback hW hUl hUr hH hδ hcomm hdW, Matrix.mul_assoc]
  rw [← mul_assoc (4 : ℝ) (1 / 4 : ℝ), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, one_mul]

private lemma pos_def_one_add_exp_hermitian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) : (1 + NormedSpace.exp M).PosDef := by
  let E := NormedSpace.exp ((1 / 2 : ℂ) • M)
  have hE : Eᴴ = E := by
    have hMs : star M = M := hM.eq
    change star (NormedSpace.exp ((1 / 2 : ℂ) • M)) = _
    rw [mat_star_exp, star_smul, hMs]
    congr 2
    norm_num
  have hEE : NormedSpace.exp M = Eᴴ * E := by
    rw [hE, ← mat_exp_add_of_commute (Commute.refl _), ← add_smul]
    norm_num
  rw [hEE]
  exact pos_def_one_add_pos_semidef_complex (Matrix.posSemidef_conjTranspose_mul_self E)

private lemma norm_det_eq_re_of_pos_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) : ‖A.det‖ = A.det.re := by
  have hdet : A.det = ((∏ i : Fin n, hA.isHermitian.eigenvalues i : ℝ) : ℂ) := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    simp [Complex.ofReal_prod]
  have hpos : 0 < ∏ i : Fin n, hA.isHermitian.eigenvalues i :=
    Finset.prod_pos fun i _ => hA.eigenvalues_pos i
  rw [hdet, Complex.norm_of_nonneg hpos.le, Complex.ofReal_re]

theorem one_body_commute_second_directional_deriv {n : ℕ}
    {W U H δH : Matrix (Fin n) (Fin n) ℂ}
    (hW : W = U * NormedSpace.exp (-(1 / 2 : ℂ) • H))
    (hUl : Uᴴ * U = 1) (hH : H.IsHermitian) (hδ : δH.IsHermitian)
    (hcomm : Commute H δH) :
    let f : ℝ → ℝ := fun t =>
      (Matrix.trace (CFC.log (1 + NormedSpace.exp (-(H + (t : ℂ) • δH))))).re
    (∀ t : ℝ, HasDerivAt f
      (-(Matrix.trace ((1 + NormedSpace.exp (H + (t : ℂ) • δH))⁻¹ * δH)).re) t) ∧
    HasDerivAt (deriv f)
      (oneBodyBkmMetric H δH δH) 0 := by
  intro f
  have hHerm : ∀ t : ℝ, (H + (t : ℂ) • δH).IsHermitian := by
    intro t
    refine hH.add ?_
    change ((t : ℂ) • δH)ᴴ = _
    rw [Matrix.conjTranspose_smul, hδ.eq, Complex.star_def, Complex.conj_ofReal]
  have hA_pd : ∀ t : ℝ, (1 + NormedSpace.exp (-(H + (t : ℂ) • δH))).PosDef :=
    fun t => pos_def_one_add_exp_hermitian (hHerm t).neg
  have hB_pd : ∀ t : ℝ, (1 + NormedSpace.exp (H + (t : ℂ) • δH)).PosDef :=
    fun t => pos_def_one_add_exp_hermitian (hHerm t)
  have hf_eq : ∀ t : ℝ, f t = -negLogDet (1 + NormedSpace.exp (-(H + (t : ℂ) • δH))) := by
    intro t
    change (Matrix.trace (CFC.log (1 + NormedSpace.exp (-(H + (t : ℂ) • δH))))).re = _
    rw [trace_cfc_log_complex_pos_def _ (hA_pd t), Complex.ofReal_re]
    unfold negLogDet
    rw [norm_det_eq_re_of_pos_def (hA_pd t), neg_neg]
  have hf_deriv : ∀ t : ℝ, HasDerivAt f
      (-(Matrix.trace ((1 + NormedSpace.exp (H + (t : ℂ) • δH))⁻¹ * δH)).re) t := by
    intro t
    have hsplit : ∀ s : ℝ,
        1 + NormedSpace.exp (-(H + (s : ℂ) • δH)) =
          1 + NormedSpace.exp (-H) * NormedSpace.exp ((-s) • δH) := by
      intro s
      have hc : Commute (-H) ((-s) • δH) := by
        simpa [Complex.real_smul] using (hcomm.neg_left.smul_right (-s : ℂ))
      rw [← mat_exp_add_of_commute hc]
      congr 2
      rw [neg_add, ← neg_smul, ← Complex.ofReal_neg]
      ext i j; simp [Complex.real_smul]
    have hpath : HasDerivAt (fun s : ℝ => 1 + NormedSpace.exp (-(H + (s : ℂ) • δH)))
        (NormedSpace.exp (-H) * ((-δH) * NormedSpace.exp ((-t) • δH))) t := by
      have he : HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s) • δH))
          ((-δH) * NormedSpace.exp ((-t) • δH)) t := by
        simpa [neg_smul, smul_neg] using hasDerivAt_exp_smul_const' (-δH) t
      have he2 : HasDerivAt (fun s : ℝ => 1 + NormedSpace.exp (-H) * NormedSpace.exp ((-s) • δH))
          (NormedSpace.exp (-H) * ((-δH) * NormedSpace.exp ((-t) • δH))) t :=
        (he.const_mul (NormedSpace.exp (-H))).const_add 1
      simpa only [← hsplit] using he2
    let entryCLM : Fin n → Fin n → (Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ) := fun i j =>
      LinearMap.toContinuousLinearMap
        { toFun := fun M => M i j
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have hentry : ∀ i j : Fin n,
        HasDerivAt (fun s : ℝ => (1 + NormedSpace.exp (-(H + (s : ℂ) • δH))) i j)
          ((NormedSpace.exp (-H) * ((-δH) * NormedSpace.exp ((-t) • δH))) i j) t :=
      fun i j => (entryCLM i j).hasFDerivAt.comp_hasDerivAt t hpath
    have hneg : HasDerivAt (fun s : ℝ => negLogDet (1 + NormedSpace.exp (-(H + (s : ℂ) • δH))))
        (-(Matrix.trace ((1 + NormedSpace.exp (-(H + (t : ℂ) • δH)))⁻¹ *
          (NormedSpace.exp (-H) * ((-δH) * NormedSpace.exp ((-t) • δH))))).re) t :=
      hasDerivAt_negLogDet hentry (hA_pd t).isUnit
    have hpos_deriv : HasDerivAt f
        ((Matrix.trace ((1 + NormedSpace.exp (-(H + (t : ℂ) • δH)))⁻¹ *
          (NormedSpace.exp (-H) * ((-δH) * NormedSpace.exp ((-t) • δH))))).re) t := by
      have hn := hneg.neg
      simp only [neg_neg] at hn
      exact hn.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => hf_eq s)
    convert hpos_deriv using 2
    have hc1 : Commute (-H) ((-t) • δH) := by
      simpa [Complex.real_smul] using (hcomm.neg_left.smul_right (-t : ℂ))
    have hexp_neg : NormedSpace.exp (-H) * NormedSpace.exp ((-t) • δH) =
        NormedSpace.exp (-(H + (t : ℂ) • δH)) := by
      rw [← mat_exp_add_of_commute hc1]
      congr 1
      rw [neg_add, ← neg_smul, ← Complex.ofReal_neg]
      ext i j; simp [Complex.real_smul]
    have hcomm_δ_exp : Commute (-δH) (NormedSpace.exp ((-t) • δH)) := by
      have hc : Commute ((-t) • δH) (-δH) := by
        change ((-t) • δH) * (-δH) = (-δH) * ((-t) • δH)
        rw [smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul]
      exact (commute_exp_left_of_commute hc).symm
    have hA_inv_mul : (1 + NormedSpace.exp (-(H + (t : ℂ) • δH)))⁻¹ *
        NormedSpace.exp (-(H + (t : ℂ) • δH)) =
        (1 + NormedSpace.exp (H + (t : ℂ) • δH))⁻¹ := by
      have hexp_mul : NormedSpace.exp (H + (t : ℂ) • δH) *
          NormedSpace.exp (-(H + (t : ℂ) • δH)) = 1 := by
        rw [← mat_exp_add_of_commute (Commute.neg_right (Commute.refl (H + (t : ℂ) • δH))),
          add_neg_cancel, NormedSpace.exp_zero]
      have hcommA : Commute (1 + NormedSpace.exp (-(H + (t : ℂ) • δH)))
          (NormedSpace.exp (-(H + (t : ℂ) • δH))) :=
        (Commute.one_left _).add_left (Commute.refl _)
      have hcommAinv : Commute (1 + NormedSpace.exp (-(H + (t : ℂ) • δH)))⁻¹
          (NormedSpace.exp (-(H + (t : ℂ) • δH))) :=
        commute_inv_of_commute (hA_pd t).isUnit hcommA
      refine (matrix_inv_eq_of_mul_eq_one_c (hB_pd t) ?_).symm
      calc
        (1 + NormedSpace.exp (H + (t : ℂ) • δH)) *
            ((1 + NormedSpace.exp (-(H + (t : ℂ) • δH)))⁻¹ *
              NormedSpace.exp (-(H + (t : ℂ) • δH)))
            = (1 + NormedSpace.exp (H + (t : ℂ) • δH)) *
                (NormedSpace.exp (-(H + (t : ℂ) • δH)) *
                  (1 + NormedSpace.exp (-(H + (t : ℂ) • δH)))⁻¹) := by rw [hcommAinv.eq]
        _ = ((1 + NormedSpace.exp (H + (t : ℂ) • δH)) *
                NormedSpace.exp (-(H + (t : ℂ) • δH))) *
              (1 + NormedSpace.exp (-(H + (t : ℂ) • δH)))⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (NormedSpace.exp (-(H + (t : ℂ) • δH)) + 1) *
              (1 + NormedSpace.exp (-(H + (t : ℂ) • δH)))⁻¹ := by
              rw [Matrix.add_mul, Matrix.one_mul, hexp_mul]
        _ = 1 := by
              rw [add_comm]
              exact mul_inv_self_c (hA_pd t)
    have hmul_eq : (1 + NormedSpace.exp (-(H + (t : ℂ) • δH)))⁻¹ *
          (NormedSpace.exp (-H) * ((-δH) * NormedSpace.exp ((-t) • δH))) =
        -((1 + NormedSpace.exp (H + (t : ℂ) • δH))⁻¹ * δH) := by
      rw [hcomm_δ_exp.eq, ← Matrix.mul_assoc (NormedSpace.exp (-H)), hexp_neg,
        ← Matrix.mul_assoc _ (NormedSpace.exp (-(H + (t : ℂ) • δH))) (-δH), hA_inv_mul,
        Matrix.mul_neg]
    rw [hmul_eq, Matrix.trace_neg, Complex.neg_re]
  refine ⟨hf_deriv, ?_⟩
  have hderiv_f : deriv f = fun t : ℝ =>
      -(Matrix.trace ((1 + NormedSpace.exp (H + (t : ℂ) • δH))⁻¹ * δH)).re := by
    ext t
    exact (hf_deriv t).deriv
  have hsplit_pos : ∀ s : ℝ,
      1 + NormedSpace.exp (H + (s : ℂ) • δH) =
        1 + NormedSpace.exp H * NormedSpace.exp (s • δH) := by
    intro s
    have hc : Commute H (s • δH) := by
      simpa [Complex.real_smul] using hcomm.smul_right (s : ℂ)
    rw [← mat_exp_add_of_commute hc]
    congr 2
  have hB_deriv : HasDerivAt (fun s : ℝ => 1 + NormedSpace.exp (H + (s : ℂ) • δH))
      (NormedSpace.exp H * δH) 0 := by
    have he := hasDerivAt_exp_smul_const δH (0 : ℝ)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at he
    have he2 := (he.const_mul (NormedSpace.exp H)).const_add 1
    exact he2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => hsplit_pos s)
  have hB_inv_deriv :
      HasDerivAt (fun s : ℝ => (1 + NormedSpace.exp (H + (s : ℂ) • δH))⁻¹)
        (-(1 + NormedSpace.exp H)⁻¹ * (NormedSpace.exp H * δH) *
          (1 + NormedSpace.exp H)⁻¹) 0 := by
    have hB0_pd : (1 + NormedSpace.exp H).PosDef := by simpa using hB_pd 0
    have hinv0 := hasFDerivAt_matrix_inv (1 + NormedSpace.exp H) hB0_pd.isUnit
    have h0eq : 1 + NormedSpace.exp H = 1 + NormedSpace.exp (H + ((0 : ℝ) : ℂ) • δH) := by
      simp
    have hcomp := hinv0.comp_hasDerivAt_of_eq 0 hB_deriv h0eq
    simpa [Function.comp_def, ContinuousLinearMap.mulLeftRight_apply, neg_mul] using hcomp
  have htr_deriv :
      HasDerivAt (fun s : ℝ =>
          -(Matrix.trace ((1 + NormedSpace.exp (H + (s : ℂ) • δH))⁻¹ * δH)).re)
        (-(Matrix.trace ((-(1 + NormedSpace.exp H)⁻¹ * (NormedSpace.exp H * δH) *
          (1 + NormedSpace.exp H)⁻¹) * δH)).re) 0 :=
    (realTraceCLM.hasFDerivAt.comp_hasDerivAt 0 (hB_inv_deriv.mul_const δH)).neg
  let R := densityOfWeight W
  have hB0_pd : (1 + NormedSpace.exp H).PosDef := by simpa using hB_pd 0
  have hR_eq : R = (1 + NormedSpace.exp H)⁻¹ :=
    density_of_polar_eq_inv_one_add_exp hW hUl hH
  have h1R_eq : 1 - R = (1 + NormedSpace.exp H)⁻¹ * NormedSpace.exp H := by
    rw [hR_eq]
    have hl : (1 + NormedSpace.exp H)⁻¹ * (1 + NormedSpace.exp H) = 1 := inv_mul_self_c hB0_pd
    calc
      1 - (1 + NormedSpace.exp H)⁻¹
          = (1 + NormedSpace.exp H)⁻¹ * (1 + NormedSpace.exp H) -
              (1 + NormedSpace.exp H)⁻¹ := by rw [hl]
      _ = (1 + NormedSpace.exp H)⁻¹ * NormedSpace.exp H := by
            rw [Matrix.mul_add, Matrix.mul_one, add_sub_cancel_left]
  have hcomm_Binv_δ : Commute (1 + NormedSpace.exp H)⁻¹ δH := by
    have hc : Commute (1 + NormedSpace.exp H) δH :=
      (Commute.one_left δH).add_left (commute_exp_left_of_commute hcomm)
    exact commute_inv_of_commute hB0_pd.isUnit hc
  have hmat :
      -((-(1 + NormedSpace.exp H)⁻¹ * (NormedSpace.exp H * δH) *
          (1 + NormedSpace.exp H)⁻¹) * δH) =
        R * (1 - R) * (δH * δH) := by
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, neg_neg]
    calc
      (1 + NormedSpace.exp H)⁻¹ * (NormedSpace.exp H * δH) * (1 + NormedSpace.exp H)⁻¹ * δH
          = ((1 + NormedSpace.exp H)⁻¹ * NormedSpace.exp H) *
              (δH * (1 + NormedSpace.exp H)⁻¹) * δH := by simp only [Matrix.mul_assoc]
      _ = (1 - R) * (R * δH) * δH := by
            rw [← h1R_eq, ← hcomm_Binv_δ.eq, ← hR_eq]
      _ = R * (1 - R) * (δH * δH) := by
            rw [← Matrix.mul_assoc (1 - R) R δH, ← commute_density_one_sub R,
              Matrix.mul_assoc (R * (1 - R)) δH δH]
  have hval :
      -(Matrix.trace ((-(1 + NormedSpace.exp H)⁻¹ * (NormedSpace.exp H * δH) *
          (1 + NormedSpace.exp H)⁻¹) * δH)).re =
        oneBodyBkmMetric H δH δH := by
    rw [one_body_bkm_metric_commute_eq_trace hW hUl hH hδ hcomm, ← Complex.neg_re,
      ← Matrix.trace_neg, hmat]
  rw [hderiv_f, ← hval]
  exact htr_deriv

def dualBkmCovariance {n : ℕ} (ρ A B : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (Matrix.trace (Aᴴ * kuboMoriLComplex ρ B)).re

private lemma complex_resolvent_inv_l_of_real {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℝ}
    (hρ : ρ.PosDef) (W : Matrix (Fin n) (Fin n) ℝ) :
    complexResolventInvL (ofRealMat ρ) (ofRealMat W) = ofRealMat (resolventInvL ρ W) := by
  let ofR : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := ofRealMat
        map_add' := fun A B => by ext i j; simp [ofRealMat]
        map_smul' := fun r A => by ext i j; simp [ofRealMat] }
  have hofR_mul (A B : Matrix (Fin n) (Fin n) ℝ) :
      ofRealMat (A * B) = ofRealMat A * ofRealMat B := by
    change (Complex.ofRealHom).mapMatrix (A * B) =
      (Complex.ofRealHom).mapMatrix A * (Complex.ofRealHom).mapMatrix B
    exact Matrix.map_mul
  have hpos_add (s : ℝ) (hs : 0 ≤ s) :
      (ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
    have hsymm : (ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm :=
      hρ.isHermitian.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all s))
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx => ?_
    have h1 : 0 < x† ⬝ᵥ (ρ *ᵥ x) := hρ.dotProduct_mulVec_pos hx
    have h2 : 0 ≤ s * (x† ⬝ᵥ x) := mul_nonneg hs (dotProduct_self_star_nonneg x)
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    exact add_pos_of_pos_of_nonneg h1 h2
  have hofR_inv (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
      (ofRealMat A)⁻¹ = ofRealMat A⁻¹ := by
    have hAdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
    have hCpos : (ofRealMat A).PosDef := of_real_mat_pos_def ⟨A, hA.isHermitian, hA⟩
    have hCdet : IsUnit (ofRealMat A).det := (Matrix.isUnit_iff_isUnit_det _).mp hCpos.isUnit
    have hmul : ofRealMat A * ofRealMat A⁻¹ = 1 := by
      rw [← hofR_mul, Matrix.mul_nonsing_inv A hAdet]
      ext i j; by_cases hij : i = j <;> simp [ofRealMat, hij, Matrix.one_apply]
    calc
      (ofRealMat A)⁻¹ = (ofRealMat A)⁻¹ * (ofRealMat A * ofRealMat A⁻¹) := by rw [hmul, mul_one]
      _ = ((ofRealMat A)⁻¹ * ofRealMat A) * ofRealMat A⁻¹ := by rw [mul_assoc]
      _ = ofRealMat A⁻¹ := by rw [Matrix.nonsing_inv_mul _ hCdet, one_mul]
  unfold complexResolventInvL resolventInvL
  have hint := integrable_on_resolvent_inv_integrand hρ W
  change _ = ofR (∫ s in Set.Ioi (0 : ℝ),
    (ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * W *
      (ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹)
  rw [← ofR.integral_comp_comm hint]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hsum : ofRealMat ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
      ofRealMat (ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    ext i j; by_cases hij : i = j <;> simp [ofRealMat, hij]
  change (ofRealMat ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ * ofRealMat W *
      (ofRealMat ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
    ofRealMat ((ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * W *
      (ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹)
  rw [hsum, hofR_inv _ (hpos_add s (le_of_lt hs)), ← hofR_mul, ← hofR_mul]

theorem kubo_mori_l_complex_of_real {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℝ} (hρ : ρ.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    kuboMoriLComplex (ofRealMat ρ) (ofRealMat A) = ofRealMat (kuboMoriL ρ A) := by
  have hCpd : (ofRealMat ρ).PosDef := of_real_mat_pos_def ⟨ρ, hρ.isHermitian, hρ⟩
  have hstrict : IsStrictlyPositive (ofRealMat ρ) :=
    Matrix.isStrictlyPositive_iff_posDef.mpr hCpd
  have h1 : complexResolventInvL (ofRealMat ρ) (ofRealMat (kuboMoriL ρ A)) = ofRealMat A := by
    rw [complex_resolvent_inv_l_of_real hρ (kuboMoriL ρ A), resolvent_inv_l_comp_kubo_mori_l hρ A]
  have h2 := (complex_kubo_mori_two_sided_inv hstrict (ofRealMat (kuboMoriL ρ A)) (ofRealMat A)).1
  rw [h1] at h2
  exact h2

theorem complex_bkm_metric_kubo_mori_eq_dual {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : IsStrictlyPositive ρ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    complexBkmMetric ρ (kuboMoriLComplex ρ A) (kuboMoriLComplex ρ B) =
      dualBkmCovariance ρ A B := by
  rw [complex_bkm_metric_symm hρ]
  unfold complexBkmMetric dualBkmCovariance
  rw [(complex_kubo_mori_two_sided_inv hρ A A).2]
  have hconj : (Aᴴ * kuboMoriLComplex ρ B)ᴴ = (kuboMoriLComplex ρ B)ᴴ * A := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [← hconj, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

theorem dual_bkm_covariance_resolvent_inv_eq_primal {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : IsStrictlyPositive ρ) (V W : Matrix (Fin n) (Fin n) ℂ) :
    dualBkmCovariance ρ (complexResolventInvL ρ V) (complexResolventInvL ρ W) =
      complexBkmMetric ρ V W := by
  rw [complex_bkm_metric_symm hρ V W]
  unfold dualBkmCovariance complexBkmMetric
  rw [(complex_kubo_mori_two_sided_inv hρ W W).1]
  have hconj : (Wᴴ * complexResolventInvL ρ V)ᴴ = (complexResolventInvL ρ V)ᴴ * W := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [← hconj, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

theorem primal_vs_dual_bkm_separation_witness :
    ∃ (ρ A : Matrix (Fin 2) (Fin 2) ℂ),
      IsStrictlyPositive ρ ∧ complexBkmMetric ρ A A ≠ dualBkmCovariance ρ A A := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 2]
  let A : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hρ_pd : ρ.PosDef := by
    have hdiag : ρ = Matrix.diagonal ![1, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ρ]
    rw [hdiag, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hρ : IsStrictlyPositive ρ := Matrix.isStrictlyPositive_iff_posDef.mpr hρ_pd
  refine ⟨ρ, A, hρ, ?_⟩
  have hR_inv : complexResolventInvL ρ 1 = !![1, 0; 0, (1 / 2 : ℂ)] := by
    have hρR : ρ * !![1, 0; 0, (1 / 2 : ℂ)] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [ρ, Matrix.mul_apply, Fin.sum_univ_two]
    have hR : ρ = ofRealMat !![1, 0; 0, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ρ, ofRealMat]
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = ofRealMat 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ofRealMat]
    have hreal_pd : (!![1, 0; 0, (2 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
      have hd : (!![1, 0; 0, (2 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.diagonal ![1, 2] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hd, Matrix.posDef_diagonal_iff]
      intro i; fin_cases i <;> norm_num
    have hcomm : Commute (!![1, 0; 0, (2 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ) 1 :=
      Commute.one_right _
    have hcol := resolvent_inv_l_of_commute hreal_pd hcomm
    rw [hR, h1, complex_resolvent_inv_l_of_real hreal_pd 1, hcol, Matrix.mul_one]
    have hinv_r : (!![1, 0; 0, (2 : ℝ)] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![1, 0; 0, 1 / 2] := by
      refine matrix_inv_eq_of_mul_eq_one_r hreal_pd ?_
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hinv_r]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ofRealMat]
  have hL : kuboMoriLComplex ρ 1 = ρ := by
    unfold kuboMoriLComplex
    have hfun : (fun u : ℝ => CFC.rpow ρ u * (1 : Matrix (Fin 2) (Fin 2) ℂ) *
        CFC.rpow ρ (1 - u)) = fun _ => ρ := by
      funext u
      rw [Matrix.mul_one]
      have h1 : CFC.rpow ρ u * CFC.rpow ρ (1 - u) = CFC.rpow ρ (u + (1 - u)) := by
        rw [CFC.rpow_eq_pow, CFC.rpow_eq_pow, CFC.rpow_eq_pow, ← CFC.rpow_add hρ_pd.isUnit]
      rw [h1, add_sub_cancel, CFC.rpow_eq_pow, CFC.rpow_one ρ hρ.nonneg]
    rw [hfun, intervalIntegral.integral_const, sub_zero, one_smul]
  have hprimal : complexBkmMetric ρ A A = 3 / 2 := by
    unfold complexBkmMetric
    change (Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * complexResolventInvL ρ 1)).re = _
    rw [Matrix.conjTranspose_one, Matrix.one_mul, hR_inv]
    norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hdual : dualBkmCovariance ρ A A = 3 := by
    unfold dualBkmCovariance
    change (Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * kuboMoriLComplex ρ 1)).re = _
    rw [Matrix.conjTranspose_one, Matrix.one_mul, hL]
    norm_num [ρ, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  rw [hprimal, hdual]
  norm_num

end OneBodyLogisticBkmAndSeparation

section SuperGrassmannianLogBerezinian

def complexBlockDiag {n_even n_odd : ℕ}
    (A : Matrix (Fin n_even) (Fin n_even) ℂ)
    (D : Matrix (Fin n_odd) (Fin n_odd) ℂ) :
    Matrix (Fin n_even ⊕ Fin n_odd) (Fin n_even ⊕ Fin n_odd) ℂ :=
  Matrix.fromBlocks A 0 0 D

def complexBerezinianDiag {n_even n_odd : ℕ}
    (A : Matrix (Fin n_even) (Fin n_even) ℂ)
    (D : Matrix (Fin n_odd) (Fin n_odd) ℂ) : ℂ :=
  A.det / D.det

def complexSuperLogBerezinian {n_even n_odd : ℕ}
    (W_even : Matrix (Fin n_even) (Fin n_even) ℂ)
    (W_odd : Matrix (Fin n_odd) (Fin n_odd) ℂ) : ℝ :=
  Real.log (1 + W_oddᴴ * W_odd).det.re - Real.log (1 - W_evenᴴ * W_even).det.re

theorem pos_def_one_sub_exp_neg_of_pos_def_complex {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.PosDef) : (1 - NormedSpace.exp (-H)).PosDef := by
  let U : Matrix (Fin n) (Fin n) ℂ := hH.isHermitian.eigenvectorUnitary
  let eig := hH.isHermitian.eigenvalues
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.isHermitian.eigenvectorUnitary
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self hH.isHermitian.eigenvectorUnitary
  have hexp : NormedSpace.exp (-H) =
      U * Matrix.diagonal (fun i : Fin n => (Real.exp (-eig i) : ℂ)) * star U := by
    have h := exp_eq_conj_diagonal_hermitian hH.isHermitian (-1)
    rw [neg_one_smul] at h
    rw [h]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, neg_one_mul]
      rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    · simp [hij]
  have hsub : 1 - NormedSpace.exp (-H) =
      U * Matrix.diagonal (fun i : Fin n => ((1 - Real.exp (-eig i) : ℝ) : ℂ)) * star U := by
    rw [hexp]
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = U * (1 : Matrix (Fin n) (Fin n) ℂ) * star U := by
      rw [Matrix.mul_one, hUU]
    calc
      1 - U * Matrix.diagonal (fun i : Fin n => (Real.exp (-eig i) : ℂ)) * star U
          = U * (1 : Matrix (Fin n) (Fin n) ℂ) * star U -
              U * Matrix.diagonal (fun i : Fin n => (Real.exp (-eig i) : ℂ)) * star U := by
            rw [← h1]
      _ = U * (1 - Matrix.diagonal (fun i : Fin n => (Real.exp (-eig i) : ℂ))) * star U := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i : Fin n => ((1 - Real.exp (-eig i) : ℝ) : ℂ)) * star U := by
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hdiag_pd :
      (Matrix.diagonal (fun i : Fin n => ((1 - Real.exp (-eig i) : ℝ) : ℂ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    have hpos : 0 < 1 - Real.exp (-eig i) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hH.eigenvalues_pos i)))
    exact_mod_cast hpos
  have hU_inj : Function.Injective (star U).mulVec :=
    Matrix.mulVec_injective_of_isUnit ⟨⟨star U, U, hUsU, hUU⟩, rfl⟩
  have hstar_star : (star U)ᴴ = U := Matrix.conjTranspose_conjTranspose U
  rw [hsub]
  have hres := hdiag_pd.conjTranspose_mul_mul_same hU_inj
  rwa [hstar_star] at hres

private lemma pos_def_one_add_transpose_mul_self_gen
    {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) :
    (1 + Wᵀ * W).PosDef := by
  have hpsd : (Wᵀ * W).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self W
  have hHerm : (1 + Wᵀ * W).IsHermitian := Matrix.isHermitian_one.add hpsd.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx => ?_
  have h1 : 0 < x† ⬝ᵥ x := by simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hx
  have h2 : 0 ≤ x† ⬝ᵥ ((Wᵀ * W) *ᵥ x) := hpsd.dotProduct_mulVec_nonneg x
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  exact add_pos_of_pos_of_nonneg h1 h2

private lemma pos_def_one_sub_exp_neg_of_pos_def_real_gen
    {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ}
    (hH : H.PosDef) : (1 - NormedSpace.exp (-H)).PosDef := by
  let U : Matrix ι ι ℝ := hH.isHermitian.eigenvectorUnitary
  let eig := hH.isHermitian.eigenvalues
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.isHermitian.eigenvectorUnitary
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self hH.isHermitian.eigenvectorUnitary
  let u : (Matrix ι ι ℝ)ˣ := ⟨U, star U, hUU, hUsU⟩
  have hspec_base : H = U * Matrix.diagonal eig * star U := by
    simpa [U, eig, Unitary.conjStarAlgAut_apply] using hH.isHermitian.spectral_theorem
  have hspec : -H =
      (u : Matrix ι ι ℝ) * Matrix.diagonal (fun i : ι => -eig i) *
        (↑u⁻¹ : Matrix ι ι ℝ) := by
    nth_rw 1 [hspec_base]
    change -(U * Matrix.diagonal eig * star U) =
      U * Matrix.diagonal (fun i : ι => -eig i) * star U
    rw [← Matrix.neg_mul, ← Matrix.mul_neg, Matrix.diagonal_neg]
  have hexp : NormedSpace.exp (-H) =
      U * Matrix.diagonal (fun i : ι => Real.exp (-eig i)) * star U := by
    rw [hspec, mat_exp_units_conj, Matrix.exp_diagonal]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Real.exp_eq_exp_ℝ]
    · simp [hij]
  have hsub : 1 - NormedSpace.exp (-H) =
      U * Matrix.diagonal (fun i : ι => 1 - Real.exp (-eig i)) * star U := by
    rw [hexp]
    have h1 : (1 : Matrix ι ι ℝ) = U * (1 : Matrix ι ι ℝ) * star U := by
      rw [Matrix.mul_one, hUU]
    calc
      1 - U * Matrix.diagonal (fun i : ι => Real.exp (-eig i)) * star U
          = U * (1 : Matrix ι ι ℝ) * star U -
              U * Matrix.diagonal (fun i : ι => Real.exp (-eig i)) * star U := by rw [← h1]
      _ = U * (1 - Matrix.diagonal (fun i : ι => Real.exp (-eig i))) * star U := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i : ι => 1 - Real.exp (-eig i)) * star U := by
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hdiag_pd : (Matrix.diagonal (fun i : ι => 1 - Real.exp (-eig i))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hH.eigenvalues_pos i)))
  have hU_inj : Function.Injective (star U).mulVec :=
    Matrix.mulVec_injective_of_isUnit ⟨⟨star U, U, hUsU, hUU⟩, rfl⟩
  have hstar_star : (star U)ᴴ = U := by
    change (Uᵀ)ᵀ = U
    exact Matrix.transpose_transpose U
  rw [hsub]
  have hres := hdiag_pd.conjTranspose_mul_mul_same hU_inj
  rwa [hstar_star] at hres

theorem pos_def_one_sub_exp_neg_of_pos_def_real {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) : (1 - NormedSpace.exp (-H)).PosDef :=
  pos_def_one_sub_exp_neg_of_pos_def_real_gen hH

private lemma det_eq_of_real_re_of_pos_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) : A.det = (A.det.re : ℂ) ∧ 0 < A.det.re := by
  have hdet : A.det = ((∏ i : Fin n, hA.isHermitian.eigenvalues i : ℝ) : ℂ) := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    simp [Complex.ofReal_prod]
  have hpos : 0 < ∏ i : Fin n, hA.isHermitian.eigenvalues i :=
    Finset.prod_pos fun i _ => hA.eigenvalues_pos i
  rw [hdet, Complex.ofReal_re]
  exact ⟨rfl, hpos⟩

theorem complex_super_log_berezinian_eq_neg_log_ratio {n_even n_odd : ℕ}
    {W_even : Matrix (Fin n_even) (Fin n_even) ℂ}
    {W_odd : Matrix (Fin n_odd) (Fin n_odd) ℂ}
    (hEven : (1 - W_evenᴴ * W_even).PosDef) :
    -Real.log (complexBerezinianDiag (1 - W_evenᴴ * W_even) (1 + W_oddᴴ * W_odd)).re =
      complexSuperLogBerezinian W_even W_odd := by
  have hOdd : (1 + W_oddᴴ * W_odd).PosDef := pos_def_one_add_gram W_odd
  obtain ⟨hE_eq, hE_pos⟩ := det_eq_of_real_re_of_pos_def hEven
  obtain ⟨hO_eq, hO_pos⟩ := det_eq_of_real_re_of_pos_def hOdd
  unfold complexBerezinianDiag complexSuperLogBerezinian
  rw [hE_eq, hO_eq, ← Complex.ofReal_div, Complex.ofReal_re,
    Real.log_div hE_pos.ne' hO_pos.ne', neg_sub]
  simp only [Complex.ofReal_re]

theorem complex_super_log_berezinian_eq_trace_log {n_even n_odd : ℕ}
    {W_even H_even : Matrix (Fin n_even) (Fin n_even) ℂ}
    {W_odd H_odd : Matrix (Fin n_odd) (Fin n_odd) ℂ}
    (hEven_eq : W_evenᴴ * W_even = NormedSpace.exp (-H_even))
    (hOdd_eq : W_oddᴴ * W_odd = NormedSpace.exp (-H_odd))
    (hHeven : H_even.PosDef) (hHodd : H_odd.IsHermitian) :
    complexSuperLogBerezinian W_even W_odd =
      (Matrix.trace (CFC.log (1 + NormedSpace.exp (-H_odd)))).re -
        (Matrix.trace (CFC.log (1 - NormedSpace.exp (-H_even)))).re := by
  have hEven_pd : (1 - NormedSpace.exp (-H_even)).PosDef :=
    pos_def_one_sub_exp_neg_of_pos_def_complex hHeven
  have hOdd_pd : (1 + NormedSpace.exp (-H_odd)).PosDef :=
    pos_def_one_add_exp_hermitian hHodd.neg
  unfold complexSuperLogBerezinian
  rw [hEven_eq, hOdd_eq,
    trace_cfc_log_complex_pos_def (1 + NormedSpace.exp (-H_odd)) hOdd_pd,
    trace_cfc_log_complex_pos_def (1 - NormedSpace.exp (-H_even)) hEven_pd,
    Complex.ofReal_re, Complex.ofReal_re]

/-- Negative log-Berezinian for orthosymplectic supermatrices, definitionally equal to
`ErlangenModularCompatibilityBridge.negLogBerezinian` without pulling in the broken upstream
transitive dependency `NuclearBlockNambuTripotentFlow.lean:847:10`. -/
def ospNegLogBerezinian {n b : ℕ} (M : OSpMat n b ℝ)
    (Dinv : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ) : ℝ :=
  -Real.log (berezinianRatio M Dinv)

def superGramBlock {n_even n_odd : ℕ}
    (W_even : Matrix (Fin n_even ⊕ Fin n_even) (Fin n_even ⊕ Fin n_even) ℝ)
    (W_odd : Matrix (Fin n_odd ⊕ Fin n_odd) (Fin n_odd ⊕ Fin n_odd) ℝ) :
    OSpMat n_even n_odd ℝ :=
  Matrix.fromBlocks (1 - W_evenᵀ * W_even) 0 0 (1 + W_oddᵀ * W_odd)

theorem super_gram_block_is_even {n_even n_odd : ℕ}
    (W_even : Matrix (Fin n_even ⊕ Fin n_even) (Fin n_even ⊕ Fin n_even) ℝ)
    (W_odd : Matrix (Fin n_odd ⊕ Fin n_odd) (Fin n_odd ⊕ Fin n_odd) ℝ) :
    IsEvenSuperMat (superGramBlock W_even W_odd) :=
  ⟨Matrix.toBlocks_fromBlocks₁₂ _ _ _ _, Matrix.toBlocks_fromBlocks₂₁ _ _ _ _⟩

theorem osp_super_log_berezinian_eq {n_even n_odd : ℕ}
    (W_even : Matrix (Fin n_even ⊕ Fin n_even) (Fin n_even ⊕ Fin n_even) ℝ)
    (W_odd : Matrix (Fin n_odd ⊕ Fin n_odd) (Fin n_odd ⊕ Fin n_odd) ℝ)
    (Dinv : Matrix (Fin n_odd ⊕ Fin n_odd) (Fin n_odd ⊕ Fin n_odd) ℝ)
    (hEven : (1 - W_evenᵀ * W_even).PosDef) :
    ospNegLogBerezinian (superGramBlock W_even W_odd) Dinv =
      Real.log (1 + W_oddᵀ * W_odd).det - Real.log (1 - W_evenᵀ * W_even).det := by
  have hOdd : (1 + W_oddᵀ * W_odd).PosDef := pos_def_one_add_transpose_mul_self_gen W_odd
  unfold ospNegLogBerezinian
  rw [berezinianRatio_body_eq (super_gram_block_is_even W_even W_odd) Dinv]
  unfold superGramBlock
  rw [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂,
    Real.log_div hEven.det_pos.ne' hOdd.det_pos.ne', neg_sub]

private lemma trace_cfc_log_eq_log_det_gen
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    Matrix.trace (CFC.log A) = Real.log (Matrix.det A) := by
  have hstrict : IsStrictlyPositive A := Matrix.isStrictlyPositive_iff_posDef.mpr hA
  have hexp : NormedSpace.exp (CFC.log A) = A := CFC.exp_log A hstrict
  have hdet : Matrix.det A = Real.exp (Matrix.trace (CFC.log A)) := by
    calc
      Matrix.det A = Matrix.det (NormedSpace.exp (CFC.log A)) := congrArg Matrix.det hexp.symm
      _ = NormedSpace.exp (Matrix.trace (CFC.log A)) :=
            Matrix.det_exp_eq_exp_trace_real (CFC.log A)
      _ = Real.exp (Matrix.trace (CFC.log A)) :=
            (congrFun Real.exp_eq_exp_ℝ (Matrix.trace (CFC.log A))).symm
  rw [hdet, Real.log_exp]

theorem osp_super_log_berezinian_eq_trace_log {n_even n_odd : ℕ}
    (W_even H_even : Matrix (Fin n_even ⊕ Fin n_even) (Fin n_even ⊕ Fin n_even) ℝ)
    (W_odd H_odd : Matrix (Fin n_odd ⊕ Fin n_odd) (Fin n_odd ⊕ Fin n_odd) ℝ)
    (Dinv : Matrix (Fin n_odd ⊕ Fin n_odd) (Fin n_odd ⊕ Fin n_odd) ℝ)
    (hEven_eq : W_evenᵀ * W_even = NormedSpace.exp (-H_even))
    (hOdd_eq : W_oddᵀ * W_odd = NormedSpace.exp (-H_odd))
    (hHeven : H_even.PosDef) (hHodd : H_odd.IsSymm) :
    ospNegLogBerezinian (superGramBlock W_even W_odd) Dinv =
      Matrix.trace (CFC.log (1 + NormedSpace.exp (-H_odd))) -
        Matrix.trace (CFC.log (1 - NormedSpace.exp (-H_even))) := by
  have hEven_pd : (1 - NormedSpace.exp (-H_even)).PosDef :=
    pos_def_one_sub_exp_neg_of_pos_def_real_gen hHeven
  have hOdd_pd : (1 + NormedSpace.exp (-H_odd)).PosDef := by
    let E := NormedSpace.exp (-(1 / 2 : ℝ) • H_odd)
    have hHodd_star : star H_odd = H_odd := Matrix.isHermitian_iff_isSymm.mpr hHodd
    have hET : Eᵀ = E := by
      have hs : star E = E := by
        dsimp [E]
        rw [mat_star_exp, star_smul, star_trivial, hHodd_star]
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
    have hEE : NormedSpace.exp (-H_odd) = Eᵀ * E := by
      rw [hET, ← mat_exp_add_of_commute (Commute.refl _), ← add_smul]
      norm_num
    rw [hEE]
    exact pos_def_one_add_transpose_mul_self_gen E
  have hEven' : (1 - W_evenᵀ * W_even).PosDef := by rwa [hEven_eq]
  rw [osp_super_log_berezinian_eq W_even W_odd Dinv hEven', hEven_eq, hOdd_eq,
    trace_cfc_log_eq_log_det_gen (1 + NormedSpace.exp (-H_odd)) hOdd_pd,
    trace_cfc_log_eq_log_det_gen (1 - NormedSpace.exp (-H_even)) hEven_pd]

theorem osp_super_log_berezinian_swapped_order_flips_sign :
    ∃ (W_even W_odd : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
      let M_std : OSpMat 1 1 ℝ := superGramBlock W_even W_odd
      let M_swap : OSpMat 1 1 ℝ :=
        Matrix.fromBlocks (1 + W_oddᵀ * W_odd) 0 0 (1 - W_evenᵀ * W_even)
      ospNegLogBerezinian M_swap 1 = -ospNegLogBerezinian M_std 1 ∧
      ospNegLogBerezinian M_swap 1 ≠ ospNegLogBerezinian M_std 1 := by
  let W_even : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := (1 / 2 : ℝ) • 1
  let W_odd : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
  refine ⟨W_even, W_odd, ?_⟩
  intro M_std M_swap
  have hE : 1 - W_evenᵀ * W_even = (3 / 4 : ℝ) • 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      norm_num [W_even, Matrix.mul_apply]
  have hO : 1 + W_oddᵀ * W_odd = (2 : ℝ) • 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      norm_num [W_odd, Matrix.mul_apply]
  have hdetE : (1 - W_evenᵀ * W_even).det = 9 / 16 := by
    rw [hE, Matrix.det_smul, Fintype.card_sum, Fintype.card_fin, Matrix.det_one]
    norm_num
  have hdetO : (1 + W_oddᵀ * W_odd).det = 4 := by
    rw [hO, Matrix.det_smul, Fintype.card_sum, Fintype.card_fin, Matrix.det_one]
    norm_num
  have hstd_even : IsEvenSuperMat M_std := super_gram_block_is_even W_even W_odd
  have hswap_even : IsEvenSuperMat M_swap :=
    ⟨Matrix.toBlocks_fromBlocks₁₂ _ _ _ _, Matrix.toBlocks_fromBlocks₂₁ _ _ _ _⟩
  have hstd_val : ospNegLogBerezinian M_std 1 = -Real.log (9 / 64) := by
    unfold ospNegLogBerezinian
    rw [berezinianRatio_body_eq hstd_even 1]
    simp only [M_std, superGramBlock, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂,
      hdetE, hdetO]
    norm_num
  have hswap_val : ospNegLogBerezinian M_swap 1 = -Real.log (64 / 9) := by
    unfold ospNegLogBerezinian
    rw [berezinianRatio_body_eq hswap_even 1]
    simp only [M_swap, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂, hdetO, hdetE]
    norm_num
  have hflip : ospNegLogBerezinian M_swap 1 = -ospNegLogBerezinian M_std 1 := by
    rw [hswap_val, hstd_val, neg_neg]
    rw [show (64 / 9 : ℝ) = (9 / 64)⁻¹ by norm_num, Real.log_inv, neg_neg]
  have hne : ospNegLogBerezinian M_swap 1 ≠ ospNegLogBerezinian M_std 1 := by
    rw [hswap_val, hstd_val]
    intro heq
    have hlog : Real.log (64 / 9) = Real.log (9 / 64) := by linarith
    have hinj := Real.log_injOn_pos (by norm_num : (0 : ℝ) < 64 / 9)
      (by norm_num : (0 : ℝ) < 9 / 64) hlog
    norm_num at hinj
  exact ⟨hflip, hne⟩

end SuperGrassmannianLogBerezinian

section NoncommutativityWitnessesAndAxioms

theorem fbk_mat2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  mat2_real_noncomm

theorem fbk_mat2_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  mat2_complex_noncomm

theorem fbk_osp11_real_noncomm_witness :
    ∃ A B : Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1))
        ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ℝ,
      A * B ≠ B * A := by
  let E01 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks 0 1 0 0
  let E10 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks 0 0 1 0
  let A : OSpMat 1 1 ℝ := Matrix.fromBlocks E01 0 0 0
  let B : OSpMat 1 1 ℝ := Matrix.fromBlocks E10 0 0 0
  refine ⟨A, B, ?_⟩
  intro h
  have h11 := congrArg (fun M : OSpMat 1 1 ℝ => M.toBlocks₁₁) h
  simp only [A, B, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁, Matrix.mul_zero,
    add_zero] at h11
  have h00 := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ =>
    M (Sum.inl 0) (Sum.inl 0)) h11
  simp only [E01, E10, Matrix.fromBlocks_multiply, Matrix.fromBlocks_apply₁₁] at h00
  norm_num at h00

end NoncommutativityWitnessesAndAxioms

#print axioms InfoGeometry.PureMath.FubiniStudyBkmBerezinian.fubini_study_eq_polar_jacobian
#print axioms InfoGeometry.PureMath.FubiniStudyBkmBerezinian.fubini_study_wrong_tensor_witness
#print axioms InfoGeometry.PureMath.FubiniStudyBkmBerezinian.fubini_study_radial_pullback
#print axioms InfoGeometry.PureMath.FubiniStudyBkmBerezinian.one_body_bkm_metric_commute_eq_trace
#print axioms InfoGeometry.PureMath.FubiniStudyBkmBerezinian.one_body_commute_second_directional_deriv
#print axioms InfoGeometry.PureMath.FubiniStudyBkmBerezinian.one_body_bkm_lt_boltzmann_diag
#print axioms InfoGeometry.PureMath.FubiniStudyBkmBerezinian.complex_bkm_metric_kubo_mori_eq_dual
#print axioms InfoGeometry.PureMath.FubiniStudyBkmBerezinian.complex_super_log_berezinian_eq_trace_log
#print axioms InfoGeometry.PureMath.FubiniStudyBkmBerezinian.osp_super_log_berezinian_eq_trace_log

end InfoGeometry.PureMath.FubiniStudyBkmBerezinian

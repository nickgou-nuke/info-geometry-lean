/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.PeirceSchurRelativeDeterminant
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped BigOperators Matrix ComplexConjugate

namespace InfoGeometry.Canonical.BirmanKreinWignerSmithDelay

open GradedSpectralResolvent

noncomputable section

/-! ## 0. Scalar Helpers & Non-Commutativity Witness -/

private lemma scalar_norm_conj_div_self {z : ℂ} (hz : z ≠ 0) :
    ‖star z / z‖ = 1 := by
  rw [norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hz)]

private lemma scalar_cayley_unitary_check (η : ℝ) :
    star (-(2 * Complex.I * (η : ℂ))) + (-(2 * Complex.I * (η : ℂ))) = 0 := by
  simp

private lemma scalar_neg_I_mul_two_I (η : ℝ) :
    (-Complex.I) * (2 * Complex.I * (η : ℂ)) = ((2 * η : ℝ) : ℂ) := by
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination -(2 * (η : ℂ)) * Complex.I_sq

private lemma scalar_inv_smul_neg_mul_eq {x : ℝ} (hx : x ≠ 0) (z : ℂ) :
    x⁻¹ • (-((x : ℂ) * z)) = -z := by
  rw [Complex.real_smul, Complex.ofReal_inv]
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  field_simp [hxc]

private lemma scalar_star_mul_self_eq_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simpa [Complex.star_def] using (Complex.conj_mul' z)

private lemma scalar_sub_two_I_mul (η : ℝ) :
    (Complex.I * (η : ℂ)) - (2 * Complex.I * (η : ℂ)) = Complex.I * ((-η : ℝ) : ℂ) := by
  push_cast
  ring

private lemma scalar_star_mul_re (z : ℂ) :
    (star z * z).re = z.re ^ 2 + z.im ^ 2 := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma scalar_star_mul_im (z : ℂ) :
    (star z * z).im = 0 := by
  simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma scalar_quad_reassoc (a b c d : ℂ) :
    a * (b * c * d) = (a * b) * (c * d) := by
  ring

private lemma scalar_im_eq_zero_of_star_eq {z : ℂ} (h : star z = z) : z.im = 0 := by
  have him := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma scalar_eq_zero_of_sq_add_sq_eq_zero {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 = 0) :
    z = 0 := by
  have hre : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have him : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  exact Complex.ext hre him

private lemma scalar_sq_add_sq_pos_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    0 < z.re ^ 2 + z.im ^ 2 := by
  by_contra hle
  push Not at hle
  have h0 : z.re ^ 2 + z.im ^ 2 = 0 := le_antisymm hle (add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact hz (scalar_eq_zero_of_sq_add_sq_eq_zero h0)

private lemma complex_re_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Complex.add_re, ih, Finset.sum_insert ha]

private lemma complex_im_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Complex.add_im, ih, Finset.sum_insert ha]

private lemma scalar_two_mul_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 2 * x := by
  linarith

private lemma scalar_nonpos_of_neg_mul_eq {η wr zim ur : ℝ}
    (hη : 0 ≤ η) (hwr : 0 ≤ wr) (hur : 0 < ur) (hrel : -η * wr = zim * ur) : zim ≤ 0 := by
  have hprod : zim * ur ≤ 0 := by
    rw [← hrel]
    nlinarith
  nlinarith

private lemma scalar_eq_zero_of_neg_mul_eq_zero {η wr : ℝ}
    (hη : 0 < η) (hrel : -η * wr = 0) : wr = 0 := by
  nlinarith

private lemma scalar_eq_zero_of_mul_eq_zero {zim ur : ℝ}
    (hur : 0 < ur) (hrel : 0 = zim * ur) : zim = 0 := by
  nlinarith

/-- Concrete 2×2 complex matrix witness confirming non-commutativity of the carrier. -/
def birmanKreinWitnessA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- Second concrete 2×2 complex matrix witness. -/
def birmanKreinWitnessB : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0

theorem birmanKrein_mat2_noncomm_witness :
    birmanKreinWitnessA * birmanKreinWitnessB ≠ birmanKreinWitnessB * birmanKreinWitnessA := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [birmanKreinWitnessA, birmanKreinWitnessB, Matrix.mul_apply] at h00

/-! ## 1. Hermitian Schwarz Reflection & Birman–Krein Relative Scattering Determinant -/

section HermitianScattering

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- For Hermitian `H`, `(zI - H)ᴴ = z̄I - H`. -/
theorem pencil_conjTranspose_of_isHermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (z : ℂ) :
    (pencil H z)ᴴ = pencil H (star z) := by
  unfold pencil
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH.eq]

/-- Schwarz reflection for the spectral determinant of a Hermitian matrix:
    `det(z̄I - H) = conj(det(zI - H))`. -/
theorem spectralDet_conj_of_isHermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (z : ℂ) :
    spectralDet H (star z) = star (spectralDet H z) := by
  unfold spectralDet
  rw [← pencil_conjTranspose_of_isHermitian hH z, Matrix.det_conjTranspose]

/-- Schwarz reflection for the relative determinant `D_rel(z) = det(zI - H) / det(zI - H₀)`. -/
theorem relativeDet_conj_of_isHermitian {H H0 : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hH0 : H0.IsHermitian) (z : ℂ) :
    spectralBerezinian H H0 (star z) = star (spectralBerezinian H H0 z) := by
  unfold spectralBerezinian
  rw [spectralDet_conj_of_isHermitian hH z, spectralDet_conj_of_isHermitian hH0 z, star_div₀]

/-- Birman–Krein relative scattering determinant `s_rel(E, η) = D_rel(E - iη) / D_rel(E + iη)`. -/
def birmanKreinDet (H H0 : Matrix ι ι ℂ) (E η : ℝ) : ℂ :=
  spectralBerezinian H H0 ((E : ℂ) - Complex.I * (η : ℂ)) /
    spectralBerezinian H H0 ((E : ℂ) + Complex.I * (η : ℂ))

/-- Unconditional unit-circle unitarity `‖birmanKreinDet H H0 E η‖ = 1` for Hermitian `(H, H₀)`. -/
theorem birmanKreinDet_norm_eq_one {H H0 : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hH0 : H0.IsHermitian) (E η : ℝ)
    (hpos : spectralBerezinian H H0 ((E : ℂ) + Complex.I * (η : ℂ)) ≠ 0) :
    ‖birmanKreinDet H H0 E η‖ = 1 := by
  unfold birmanKreinDet
  have hconj :
      star ((E : ℂ) + Complex.I * (η : ℂ)) = (E : ℂ) - Complex.I * (η : ℂ) := by
    simp [sub_eq_add_neg]
  rw [← hconj, relativeDet_conj_of_isHermitian hH hH0]
  exact scalar_norm_conj_div_self hpos

end HermitianScattering

/-! ## 2. Open-Channel Livšic Scattering Matrix Unitarity -/

section Livsic

variable {ιP ιQ : Type*} [Fintype ιP] [Fintype ιQ] [DecidableEq ιP] [DecidableEq ιQ]

/-- Effective non-Hermitian cavity operator `L(E, η) = E I_Q - D + iη Wᴴ W`. -/
def livsicPencil (D : Matrix ιQ ιQ ℂ) (W : Matrix ιP ιQ ℂ) (E η : ℝ) : Matrix ιQ ιQ ℂ :=
  pencil D (E : ℂ) + (Complex.I * (η : ℂ)) • (Wᴴ * W)

/-- Open-channel Livšic scattering matrix `S(E, η) = I_P - 2iη W L(E, η)⁻¹ Wᴴ`. -/
def livsicSMatrix (W : Matrix ιP ιQ ℂ) {D : Matrix ιQ ιQ ℂ} {E η : ℝ}
    (CL : InverseCertificate (livsicPencil D W E η)) : Matrix ιP ιP ℂ :=
  1 - (2 * Complex.I * (η : ℂ)) • (W * CL.inverse * Wᴴ)

/-- Exact unitarity `S(E, η)ᴴ * S(E, η) = I_P` of the open-channel Livšic scattering matrix
    for any Hermitian cavity Hamiltonian `D` and coupling `W`. -/
theorem livsicSMatrix_unitary {D : Matrix ιQ ιQ ℂ} (hD : D.IsHermitian)
    (W : Matrix ιP ιQ ℂ) (E η : ℝ)
    (CL : InverseCertificate (livsicPencil D W E η)) :
    (livsicSMatrix W CL)ᴴ * livsicSMatrix W CL = 1 := by
  let L := livsicPencil D W E η
  let c : ℂ := 2 * Complex.I * (η : ℂ)
  have hstar_c : star c = -c := by simp [c]
  have hL_diff : L - Lᴴ = c • (Wᴴ * W) := by
    have hLconj : Lᴴ = pencil D (E : ℂ) - (Complex.I * (η : ℂ)) • (Wᴴ * W) := by
      dsimp only [L, livsicPencil]
      rw [Matrix.conjTranspose_add, pencil_conjTranspose_of_isHermitian hD (E : ℂ)]
      have hE : star (E : ℂ) = (E : ℂ) := by simp
      rw [hE, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
      have hIη : star (Complex.I * (η : ℂ)) = -(Complex.I * (η : ℂ)) := by simp
      rw [hIη, neg_smul, sub_eq_add_neg]
    rw [hLconj]
    dsimp only [L, livsicPencil, c]
    have hsub : (pencil D (E : ℂ) + (Complex.I * (η : ℂ)) • (Wᴴ * W)) -
        (pencil D (E : ℂ) - (Complex.I * (η : ℂ)) • (Wᴴ * W)) =
        ((Complex.I * (η : ℂ)) + (Complex.I * (η : ℂ))) • (Wᴴ * W) := by
      rw [add_smul]
      abel
    rw [hsub]
    congr 1
    ring
  have hSconj : (livsicSMatrix W CL)ᴴ = 1 + c • (W * CL.inverseᴴ * Wᴴ) := by
    unfold livsicSMatrix
    change (1 - c • (W * CL.inverse * Wᴴ))ᴴ = _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hstar_c,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        neg_smul, sub_neg_eq_add, Matrix.mul_assoc]
  have hcross :
      CL.inverseᴴ * (c • (Wᴴ * W)) * CL.inverse = CL.inverseᴴ - CL.inverse := by
    rw [← hL_diff, Matrix.mul_sub, Matrix.sub_mul]
    have h1 : CL.inverseᴴ * L * CL.inverse = CL.inverseᴴ := by
      rw [Matrix.mul_assoc, CL.right, Matrix.mul_one]
    have h2 : CL.inverseᴴ * Lᴴ * CL.inverse = CL.inverse := by
      have hLH : CL.inverseᴴ * Lᴴ = 1 := by
        have := congrArg Matrix.conjTranspose CL.right
        simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using this
      rw [hLH, Matrix.one_mul]
    rw [h1, h2]
  rw [hSconj]
  unfold livsicSMatrix
  change (1 + c • (W * CL.inverseᴴ * Wᴴ)) * (1 - c • (W * CL.inverse * Wᴴ)) = 1
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
  have hquad :
      (c • (W * CL.inverseᴴ * Wᴴ)) * (c • (W * CL.inverse * Wᴴ)) =
        c • (W * (CL.inverseᴴ * (c • (Wᴴ * W)) * CL.inverse) * Wᴴ) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [hquad, hcross, Matrix.mul_sub, Matrix.sub_mul, smul_sub]
  abel

end Livsic

/-! ## 3. Wigner–Smith Time-Delay Derivative Identity & Dwell-Time Positivity -/

section WignerSmithTimeDelay

variable {ιP ιQ : Type*} [Fintype ιP] [Fintype ιQ] [DecidableEq ιP] [DecidableEq ιQ]

/-- Function-valued open-channel Livšic scattering matrix `S(E, η) = I_P - 2iη W L(E, η)⁻¹ Wᴴ`. -/
def livsicSMatrixFn (D : Matrix ιQ ιQ ℂ) (W : Matrix ιP ιQ ℂ) (η E : ℝ) : Matrix ιP ιP ℂ :=
  1 - (2 * Complex.I * (η : ℂ)) • (W * (livsicPencil D W E η)⁻¹ * Wᴴ)

/-- Analytic energy derivative `S'(E₀, η) = 2iη W (L(E₀, η)⁻¹)² Wᴴ` of the Livšic S-matrix. -/
def livsicSMatrixDeriv (W : Matrix ιP ιQ ℂ) {D : Matrix ιQ ιQ ℂ} {E η : ℝ}
    (CL : InverseCertificate (livsicPencil D W E η)) : Matrix ιP ιP ℂ :=
  (2 * Complex.I * (η : ℂ)) • (W * (CL.inverse * CL.inverse) * Wᴴ)

/-- Compatibility between `livsicSMatrixFn` and the certified `livsicSMatrix`. -/
theorem livsicSMatrixFn_eq_livsicSMatrix (W : Matrix ιP ιQ ℂ) {D : Matrix ιQ ιQ ℂ} {E η : ℝ}
    (CL : InverseCertificate (livsicPencil D W E η)) :
    livsicSMatrixFn D W η E = livsicSMatrix W CL := by
  unfold livsicSMatrixFn livsicSMatrix
  rw [CL.inverse_eq]

omit [Fintype ιQ] [DecidableEq ιP] in
private lemma livsicPencil_eq_pencil (D : Matrix ιQ ιQ ℂ) (W : Matrix ιP ιQ ℂ) (E η : ℝ) :
    livsicPencil D W E η = pencil (D - (Complex.I * (η : ℂ)) • (Wᴴ * W)) (E : ℂ) := by
  unfold livsicPencil pencil
  abel

omit [Fintype ιQ] [DecidableEq ιP] in
private lemma continuous_livsicPencil_entry (D : Matrix ιQ ιQ ℂ) (W : Matrix ιP ιQ ℂ) (η : ℝ)
    (i j : ιQ) : Continuous (fun E : ℝ => livsicPencil D W E η i j) := by
  unfold livsicPencil pencil
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((Complex.continuous_ofReal.mul continuous_const).sub continuous_const).add continuous_const

private lemma continuous_finset_sum_aux {α : Type*} (s : Finset α) (f : α → ℝ → ℂ)
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun E => ∑ a ∈ s, f a E) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℂ))
  | insert a s ha ih =>
    have hsum : (fun E => ∑ x ∈ insert a s, f x E) = fun E => f a E + ∑ x ∈ s, f x E := by
      funext E; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_finset_prod_aux {α : Type*} (s : Finset α) (f : α → ℝ → ℂ)
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun E => ∏ a ∈ s, f a E) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (1 : ℂ))
  | insert a s ha ih =>
    have hprod : (fun E => ∏ x ∈ insert a s, f x E) = fun E => f a E * ∏ x ∈ s, f x E := by
      funext E; exact Finset.prod_insert ha
    rw [hprod]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_finset_sum_aux {α : Type*} (s : Finset α) (f : α → ℝ → ℂ) (l : α → ℂ)
    (E₀ : ℝ) (hf : ∀ a ∈ s, Filter.Tendsto (f a) (nhds E₀) (nhds (l a))) :
    Filter.Tendsto (fun E => ∑ a ∈ s, f a E) (nhds E₀) (nhds (∑ a ∈ s, l a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun E => ∑ x ∈ insert a s, f x E) = fun E => f a E + ∑ x ∈ s, f x E := by
      funext E; exact Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_det_of_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℂ} (hM : ∀ i j, Continuous (fun E => M E i j)) :
    Continuous (fun E => (M E).det) := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine continuous_finset_sum_aux _ _ fun σ _ => ?_
  refine Continuous.mul continuous_const ?_
  exact continuous_finset_prod_aux _ _ fun i _ => hM (σ i) i

private lemma continuous_adjugate_entry_of_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℂ} (hM : ∀ i j, Continuous (fun E => M E i j)) (i j : ι) :
    Continuous (fun E => (M E).adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  refine continuous_det_of_entry fun a b => ?_
  by_cases ha : a = j
  · subst ha
    simp only [Matrix.updateRow_self]
    exact continuous_const
  · simp only [Matrix.updateRow_ne ha]
    exact hM a b

omit [DecidableEq ιP] in
private lemma continuousAt_livsicInv_entry (D : Matrix ιQ ιQ ℂ) (W : Matrix ιP ιQ ℂ)
    (η E₀ : ℝ) (CL : InverseCertificate (livsicPencil D W E₀ η)) (i j : ιQ) :
    ContinuousAt (fun E : ℝ => (livsicPencil D W E η)⁻¹ i j) E₀ := by
  have hM := continuous_livsicPencil_entry D W η
  have hdet_cont : Continuous (fun E : ℝ => (livsicPencil D W E η).det) :=
    continuous_det_of_entry hM
  have hadj_cont : Continuous (fun E : ℝ => (livsicPencil D W E η).adjugate i j) :=
    continuous_adjugate_entry_of_entry hM i j
  have hdet0 : (livsicPencil D W E₀ η).det ≠ 0 := CL.det_ne_zero
  have hcont : ContinuousAt
      (fun E : ℝ => (livsicPencil D W E η).det⁻¹ * (livsicPencil D W E η).adjugate i j) E₀ :=
    (hdet_cont.continuousAt.inv₀ hdet0).mul hadj_cont.continuousAt
  refine hcont.congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun E => by
    dsimp only
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']

omit [DecidableEq ιP] in
/-- Entrywise energy derivative of the Livšic resolvent `E ↦ L(E, η)⁻¹`. -/
theorem hasDerivAt_livsicInv_entry (D : Matrix ιQ ιQ ℂ) (W : Matrix ιP ιQ ℂ)
    (η E₀ : ℝ) (CL : InverseCertificate (livsicPencil D W E₀ η)) (i j : ιQ) :
    HasDerivAt (fun E : ℝ => (livsicPencil D W E η)⁻¹ i j)
      (-(CL.inverse * CL.inverse) i j) E₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hdet_cont : Continuous (fun E : ℝ => (livsicPencil D W E η).det) :=
    continuous_det_of_entry (continuous_livsicPencil_entry D W η)
  have hdet_ev : ∀ᶠ E in nhdsWithin E₀ {E₀}ᶜ, (livsicPencil D W E η).det ≠ 0 :=
    nhdsWithin_le_nhds (hdet_cont.continuousAt.eventually_ne CL.det_ne_zero)
  have hne_ev : ∀ᶠ E in nhdsWithin E₀ {E₀}ᶜ, E ≠ E₀ := self_mem_nhdsWithin
  have hlim : Filter.Tendsto
      (fun E : ℝ => -(CL.inverse * (livsicPencil D W E η)⁻¹) i j)
      (nhdsWithin E₀ {E₀}ᶜ) (nhds (-(CL.inverse * CL.inverse) i j)) := by
    have hsum : Filter.Tendsto
        (fun E : ℝ => -∑ k : ιQ, CL.inverse i k * (livsicPencil D W E η)⁻¹ k j)
        (nhds E₀) (nhds (-∑ k : ιQ, CL.inverse i k * CL.inverse k j)) := by
      refine Filter.Tendsto.neg ?_
      refine tendsto_finset_sum_aux _ _ _ _ fun k _ => ?_
      refine Filter.Tendsto.mul tendsto_const_nhds ?_
      have hc := (continuousAt_livsicInv_entry D W η E₀ CL k j).tendsto
      rwa [← CL.inverse_eq] at hc
    simpa [Matrix.mul_apply] using hsum.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [hdet_ev, hne_ev] with E hdetE hneE
  let Deff := D - (Complex.I * (η : ℂ)) • (Wᴴ * W)
  let CL' : InverseCertificate (pencil Deff (E₀ : ℂ)) :=
    { inverse := CL.inverse
      left := by rw [← livsicPencil_eq_pencil]; exact CL.left
      right := by rw [← livsicPencil_eq_pencil]; exact CL.right }
  let CE : InverseCertificate (livsicPencil D W E η) := certificateOfDet hdetE
  let CE' : InverseCertificate (pencil Deff (E : ℂ)) :=
    { inverse := CE.inverse
      left := by rw [← livsicPencil_eq_pencil]; exact CE.left
      right := by rw [← livsicPencil_eq_pencil]; exact CE.right }
  have hres := resolvent_identity Deff (E₀ : ℂ) (E : ℂ) CL' CE'
  have hdiff :
      (livsicPencil D W E η)⁻¹ - (livsicPencil D W E₀ η)⁻¹ =
        -(((E - E₀ : ℝ) : ℂ) • (CL.inverse * (livsicPencil D W E η)⁻¹)) := by
    rw [← CL.inverse_eq, ← CE.inverse_eq]
    have hsub : CE.inverse - CL.inverse = -(CL.inverse - CE.inverse) := by abel
    rw [hsub]
    change -(CL'.inverse - CE'.inverse) = _
    rw [hres, Complex.ofReal_sub]
  rw [slope_def_module]
  have hentry :
      (livsicPencil D W E η)⁻¹ i j - (livsicPencil D W E₀ η)⁻¹ i j =
        -(((E - E₀ : ℝ) : ℂ) * (CL.inverse * (livsicPencil D W E η)⁻¹) i j) := by
    have := congr_fun (congr_fun hdiff i) j
    simpa [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] using this
  rw [hentry]
  exact (scalar_inv_smul_neg_mul_eq (sub_ne_zero.mpr hneE) _).symm

/-- Entrywise energy derivative of the open-channel Livšic scattering matrix `S(E, η)`. -/
theorem hasDerivAt_livsicSMatrixFn_entry (D : Matrix ιQ ιQ ℂ) (W : Matrix ιP ιQ ℂ)
    (η E₀ : ℝ) (CL : InverseCertificate (livsicPencil D W E₀ η)) (a b : ιP) :
    HasDerivAt (fun E : ℝ => livsicSMatrixFn D W η E a b)
      (livsicSMatrixDeriv W CL a b) E₀ := by
  have hmul :
      HasDerivAt
        (fun E : ℝ => ∑ k : ιQ, ∑ l : ιQ, W a k * (livsicPencil D W E η)⁻¹ k l * Wᴴ l b)
        (∑ k : ιQ, ∑ l : ιQ, W a k * (-(CL.inverse * CL.inverse) k l) * Wᴴ l b) E₀ := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    refine HasDerivAt.fun_sum fun l _ => ?_
    exact ((hasDerivAt_livsicInv_entry D W η E₀ CL k l).const_mul (W a k)).mul_const (Wᴴ l b)
  have hscaled := (hmul.const_mul (2 * Complex.I * (η : ℂ))).const_sub ((1 : Matrix ιP ιP ℂ) a b)
  convert hscaled using 1
  · funext E
    simp only [livsicSMatrixFn, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  · simp only [livsicSMatrixDeriv, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Finset.sum_mul, mul_neg, Finset.sum_neg_distrib, neg_mul, neg_neg]
    rw [Finset.sum_comm]

/-- Wigner–Smith time-delay matrix `Q(E, η) = -i S(E, η)ᴴ S'(E, η)`. -/
def wignerSmithMatrix (W : Matrix ιP ιQ ℂ) {D : Matrix ιQ ιQ ℂ} {E η : ℝ}
    (CL : InverseCertificate (livsicPencil D W E η)) : Matrix ιP ιP ℂ :=
  (-Complex.I) • ((livsicSMatrix W CL)ᴴ * livsicSMatrixDeriv W CL)

/-- Exact Wigner–Smith dwell-time identity:
    `-i Sᴴ S' = 2η W (L⁻¹)ᴴ L⁻¹ Wᴴ`. -/
theorem wignerSmithMatrix_eq_dwell {D : Matrix ιQ ιQ ℂ} (hD : D.IsHermitian)
    (W : Matrix ιP ιQ ℂ) (E η : ℝ)
    (CL : InverseCertificate (livsicPencil D W E η)) :
    wignerSmithMatrix W CL = ((2 * η : ℝ) : ℂ) • (W * CL.inverseᴴ * CL.inverse * Wᴴ) := by
  let L := livsicPencil D W E η
  let c : ℂ := 2 * Complex.I * (η : ℂ)
  have hstar_c : star c = -c := by simp [c]
  have hL_diff : L - Lᴴ = c • (Wᴴ * W) := by
    have hLconj : Lᴴ = pencil D (E : ℂ) - (Complex.I * (η : ℂ)) • (Wᴴ * W) := by
      dsimp only [L, livsicPencil]
      rw [Matrix.conjTranspose_add, pencil_conjTranspose_of_isHermitian hD (E : ℂ)]
      have hE : star (E : ℂ) = (E : ℂ) := by simp
      rw [hE, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
      have hIη : star (Complex.I * (η : ℂ)) = -(Complex.I * (η : ℂ)) := by simp
      rw [hIη, neg_smul, sub_eq_add_neg]
    rw [hLconj]
    dsimp only [L, livsicPencil, c]
    have hsub : (pencil D (E : ℂ) + (Complex.I * (η : ℂ)) • (Wᴴ * W)) -
        (pencil D (E : ℂ) - (Complex.I * (η : ℂ)) • (Wᴴ * W)) =
        ((Complex.I * (η : ℂ)) + (Complex.I * (η : ℂ))) • (Wᴴ * W) := by
      rw [add_smul]
      abel
    rw [hsub]
    congr 1
    ring
  have hSconj : (livsicSMatrix W CL)ᴴ = 1 + c • (W * CL.inverseᴴ * Wᴴ) := by
    unfold livsicSMatrix
    change (1 - c • (W * CL.inverse * Wᴴ))ᴴ = _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hstar_c,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        neg_smul, sub_neg_eq_add, Matrix.mul_assoc]
  have hcross :
      CL.inverseᴴ * (c • (Wᴴ * W)) * CL.inverse = CL.inverseᴴ - CL.inverse := by
    rw [← hL_diff, Matrix.mul_sub, Matrix.sub_mul]
    have h1 : CL.inverseᴴ * L * CL.inverse = CL.inverseᴴ := by
      rw [Matrix.mul_assoc, CL.right, Matrix.mul_one]
    have h2 : CL.inverseᴴ * Lᴴ * CL.inverse = CL.inverse := by
      have hLH : CL.inverseᴴ * Lᴴ = 1 := by
        have := congrArg Matrix.conjTranspose CL.right
        simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using this
      rw [hLH, Matrix.one_mul]
    rw [h1, h2]
  have hprod : (livsicSMatrix W CL)ᴴ * livsicSMatrixDeriv W CL =
      c • (W * CL.inverseᴴ * CL.inverse * Wᴴ) := by
    rw [hSconj]
    unfold livsicSMatrixDeriv
    change (1 + c • (W * CL.inverseᴴ * Wᴴ)) * (c • (W * (CL.inverse * CL.inverse) * Wᴴ)) = _
    rw [Matrix.add_mul, Matrix.one_mul]
    have hquad :
        (c • (W * CL.inverseᴴ * Wᴴ)) * (c • (W * (CL.inverse * CL.inverse) * Wᴴ)) =
          c • (W * ((CL.inverseᴴ * (c • (Wᴴ * W)) * CL.inverse) * CL.inverse) * Wᴴ) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [hquad, hcross, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, ← smul_add]
    congr 1
    simp only [Matrix.mul_assoc]
    abel
  unfold wignerSmithMatrix
  rw [hprod, smul_smul, scalar_neg_I_mul_two_I]

/-- The Wigner–Smith time-delay matrix is Hermitian for any Hermitian cavity Hamiltonian `D`. -/
theorem wignerSmithMatrix_isHermitian {D : Matrix ιQ ιQ ℂ} (hD : D.IsHermitian)
    (W : Matrix ιP ιQ ℂ) (E η : ℝ)
    (CL : InverseCertificate (livsicPencil D W E η)) :
    (wignerSmithMatrix W CL).IsHermitian := by
  rw [wignerSmithMatrix_eq_dwell hD W E η CL]
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  congr 1
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Trace of the Wigner–Smith time-delay matrix as the open-channel dwell-time trace. -/
theorem wignerSmith_trace_eq_dwell {D : Matrix ιQ ιQ ℂ} (hD : D.IsHermitian)
    (W : Matrix ιP ιQ ℂ) (E η : ℝ)
    (CL : InverseCertificate (livsicPencil D W E η)) :
    (wignerSmithMatrix W CL).trace =
      ((2 * η : ℝ) : ℂ) * (W * CL.inverseᴴ * CL.inverse * Wᴴ).trace := by
  rw [wignerSmithMatrix_eq_dwell hD W E η CL, Matrix.trace_smul, smul_eq_mul]

/-- Exact Hilbert–Schmidt formula for the Wigner–Smith time-delay trace:
    `Tr(-i Sᴴ S') = 2η ∑ q, ∑ p, ‖(L⁻¹ Wᴴ)_{q, p}‖²`. -/
theorem wignerSmith_trace_eq_hilbertSchmidt {D : Matrix ιQ ιQ ℂ} (hD : D.IsHermitian)
    (W : Matrix ιP ιQ ℂ) (E η : ℝ)
    (CL : InverseCertificate (livsicPencil D W E η)) :
    (wignerSmithMatrix W CL).trace =
      ((2 * η : ℝ) : ℂ) *
        ∑ q : ιQ, ∑ p : ιP, ((‖(CL.inverse * Wᴴ) q p‖ ^ 2 : ℝ) : ℂ) := by
  rw [wignerSmith_trace_eq_dwell hD W E η CL]
  congr 1
  have hfact : W * CL.inverseᴴ * CL.inverse * Wᴴ = (CL.inverse * Wᴴ)ᴴ * (CL.inverse * Wᴴ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hfact]
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  exact scalar_star_mul_self_eq_norm_sq ((CL.inverse * Wᴴ) q p)

/-- Nonnegativity of the Wigner–Smith delay trace (real part) for `η ≥ 0`. -/
theorem wignerSmith_trace_re_nonneg {D : Matrix ιQ ιQ ℂ} (hD : D.IsHermitian)
    (W : Matrix ιP ιQ ℂ) (E η : ℝ) (hη : 0 ≤ η)
    (CL : InverseCertificate (livsicPencil D W E η)) :
    0 ≤ ((wignerSmithMatrix W CL).trace).re := by
  rw [wignerSmith_trace_eq_hilbertSchmidt hD W E η CL]
  have hsum :
      (∑ q : ιQ, ∑ p : ιP, ((‖(CL.inverse * Wᴴ) q p‖ ^ 2 : ℝ) : ℂ)) =
        ((∑ q : ιQ, ∑ p : ιP, ‖(CL.inverse * Wᴴ) q p‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hsum, ← Complex.ofReal_mul, Complex.ofReal_re]
  refine mul_nonneg (by linarith) ?_
  exact Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun p _ => sq_nonneg _

end WignerSmithTimeDelay

/-! ## 4. Livšic–Birman–Krein Determinant, Matrix Passivity & Causal Pole Confinement -/

section LivsicDeterminantPassivityAndPoleConfinement

variable {ιP ιQ : Type*} [Fintype ιP] [Fintype ιQ] [DecidableEq ιP] [DecidableEq ιQ]

private lemma gram_quadratic_eq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix β α ℂ) (v : α → ℂ) :
    (∑ a : α, star (v a) * ((Mᴴ * M).mulVec v) a) =
      ∑ q : β, star ((M.mulVec v) q) * (M.mulVec v) q := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum, Finset.sum_mul, star_sum, star_mul]
  calc
    ∑ a : α, ∑ b : α, ∑ q : β, star (v a) * (star (M q a) * M q b * v b)
        = ∑ a : α, ∑ q : β, ∑ b : α, star (v a) * (star (M q a) * M q b * v b) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ q : β, ∑ a : α, ∑ b : α, star (v a) * (star (M q a) * M q b * v b) :=
            Finset.sum_comm
    _ = ∑ q : β, ∑ a : α, ∑ b : α, star (v a) * star (M q a) * (M q b * v b) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => scalar_quad_reassoc _ _ _ _
    _ = ∑ q : β, ∑ b : α, ∑ a : α, star (v a) * star (M q a) * (M q b * v b) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Livšic–Birman–Krein Determinant Theorem:
    `det_P(S(E, η)) = det_Q(L(E, -η)) / det_Q(L(E, η))`. -/
theorem det_livsicSMatrix_eq_birmanKrein_ratio
    (D : Matrix ιQ ιQ ℂ) (W : Matrix ιP ιQ ℂ) (E η : ℝ)
    (CL : InverseCertificate (livsicPencil D W E η)) :
    Matrix.det (livsicSMatrix W CL) =
      Matrix.det (livsicPencil D W E (-η)) / Matrix.det (livsicPencil D W E η) := by
  let X : Matrix ιP ιQ ℂ := W
  let Y : Matrix ιQ ιP ℂ := (2 * Complex.I * (η : ℂ)) • (CL.inverse * Wᴴ)
  have hS : livsicSMatrix W CL = 1 - X * Y := by
    unfold livsicSMatrix
    dsimp only [X, Y]
    rw [Matrix.mul_smul, Matrix.mul_assoc]
  have hfac : livsicPencil D W E η * (1 - Y * X) = livsicPencil D W E (-η) := by
    dsimp only [X, Y]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc CL.inverse Wᴴ W,
        ← Matrix.mul_assoc (livsicPencil D W E η) CL.inverse (Wᴴ * W), CL.right, Matrix.one_mul]
    unfold livsicPencil
    rw [add_sub_assoc, ← sub_smul, scalar_sub_two_I_mul]
  rw [hS, Matrix.det_one_sub_mul_comm X Y]
  apply eq_div_of_mul_eq CL.det_ne_zero
  rw [mul_comm, ← Matrix.det_mul, hfac]

/-- Unconditional Matrix Wigner–Smith Passivity: for any Hermitian cavity `D`, coupling `η ≥ 0`,
    and external channel vector `v`, `⟨v, Q_WS(E, η) v⟩` is real and nonnegative. -/
theorem wignerSmithMatrix_quadratic_nonneg
    {D : Matrix ιQ ιQ ℂ} (hD : D.IsHermitian)
    (W : Matrix ιP ιQ ℂ) (E : ℝ) {η : ℝ} (hη : 0 ≤ η)
    (CL : InverseCertificate (livsicPencil D W E η))
    (v : ιP → ℂ) :
    let qv := ∑ a : ιP, star (v a) * ((wignerSmithMatrix W CL).mulVec v) a
    0 ≤ qv.re ∧ qv.im = 0 := by
  dsimp only
  rw [wignerSmithMatrix_eq_dwell hD W E η CL]
  have hfact : W * CL.inverseᴴ * CL.inverse * Wᴴ = (CL.inverse * Wᴴ)ᴴ * (CL.inverse * Wᴴ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hfact]
  let u : ιQ → ℂ := (CL.inverse * Wᴴ).mulVec v
  have hgram :
      (∑ a : ιP,
          star (v a) *
            ((((2 * η : ℝ) : ℂ) • ((CL.inverse * Wᴴ)ᴴ * (CL.inverse * Wᴴ))).mulVec v) a) =
        ((2 * η : ℝ) : ℂ) * ∑ q : ιQ, star (u q) * u q := by
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_left_comm,
      ← Finset.mul_sum]
    exact congrArg (((2 * η : ℝ) : ℂ) * ·) (gram_quadratic_eq (CL.inverse * Wᴴ) v)
  rw [hgram]
  have hsum_re : (∑ q : ιQ, star (u q) * u q).re = ∑ q : ιQ, ((u q).re ^ 2 + (u q).im ^ 2) := by
    rw [complex_re_finset_sum]
    exact Finset.sum_congr rfl fun q _ => scalar_star_mul_re (u q)
  have hsum_im : (∑ q : ιQ, star (u q) * u q).im = 0 := by
    rw [complex_im_finset_sum]
    exact Finset.sum_eq_zero fun q _ => scalar_star_mul_im (u q)
  refine ⟨?_, ?_⟩
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hsum_re]
    exact mul_nonneg (scalar_two_mul_nonneg hη)
      (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hsum_im, mul_zero, zero_mul,
      add_zero]

/-- Lax–Phillips dissipative half-plane confinement & dark-mode decoupling:
    every eigenvalue `z` of `D - iη Wᴴ W` (`η ≥ 0`) satisfies `Im(z) ≤ 0`,
    and when `η > 0`, `Im(z) = 0 ↔ W u = 0`. -/
theorem dissipative_cavity_eigenvalue_im_nonpos
    {D : Matrix ιQ ιQ ℂ} (hD : D.IsHermitian)
    (W : Matrix ιP ιQ ℂ) {η : ℝ} (hη : 0 ≤ η)
    {z : ℂ} {u : ιQ → ℂ} (hu : u ≠ 0)
    (heig : (D - (Complex.I * (η : ℂ)) • (Wᴴ * W)).mulVec u = z • u) :
    z.im ≤ 0 ∧ (0 < η → (z.im = 0 ↔ W.mulVec u = 0)) := by
  let w : ιP → ℂ := W.mulVec u
  have hquad_eq :
      (∑ i : ιQ, star (u i) * (D.mulVec u) i) -
          (Complex.I * (η : ℂ)) * (∑ p : ιP, star (w p) * w p) =
        z * (∑ i : ιQ, star (u i) * u i) := by
    have hlhs :
        (∑ i : ιQ,
            star (u i) * ((D - (Complex.I * (η : ℂ)) • (Wᴴ * W)).mulVec u) i) =
          z * (∑ i : ιQ, star (u i) * u i) := by
      rw [heig]
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]
    rw [← hlhs]
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    congr 1
    calc
      (Complex.I * (η : ℂ)) * ∑ p : ιP, star (w p) * w p
          = (Complex.I * (η : ℂ)) * ∑ i : ιQ, star (u i) * ((Wᴴ * W).mulVec u) i :=
              congrArg ((Complex.I * (η : ℂ)) * ·) (gram_quadratic_eq W u).symm
      _ = ∑ i : ιQ, star (u i) * ((Complex.I * (η : ℂ)) * ((Wᴴ * W).mulVec u) i) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hD_im : (∑ i : ιQ, star (u i) * (D.mulVec u) i).im = 0 := by
    apply scalar_im_eq_zero_of_star_eq
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hij : star (D i j) = D j i := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hD.eq j) i
    rw [hij, mul_assoc]
  have hw_re : (∑ p : ιP, star (w p) * w p).re = ∑ p : ιP, ((w p).re ^ 2 + (w p).im ^ 2) := by
    rw [complex_re_finset_sum]
    exact Finset.sum_congr rfl fun p _ => scalar_star_mul_re (w p)
  have hw_im : (∑ p : ιP, star (w p) * w p).im = 0 := by
    rw [complex_im_finset_sum]
    exact Finset.sum_eq_zero fun p _ => scalar_star_mul_im (w p)
  have hu_re : (∑ i : ιQ, star (u i) * u i).re = ∑ i : ιQ, ((u i).re ^ 2 + (u i).im ^ 2) := by
    rw [complex_re_finset_sum]
    exact Finset.sum_congr rfl fun i _ => scalar_star_mul_re (u i)
  have hu_im : (∑ i : ιQ, star (u i) * u i).im = 0 := by
    rw [complex_im_finset_sum]
    exact Finset.sum_eq_zero fun i _ => scalar_star_mul_im (u i)
  have hu_pos : 0 < ∑ i : ιQ, ((u i).re ^ 2 + (u i).im ^ 2) := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
    exact lt_of_lt_of_le (scalar_sq_add_sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (f := fun i : ιQ => (u i).re ^ 2 + (u i).im ^ 2)
        (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i₀))
  have him_rel :
      -η * (∑ p : ιP, ((w p).re ^ 2 + (w p).im ^ 2)) =
        z.im * (∑ i : ιQ, ((u i).re ^ 2 + (u i).im ^ 2)) := by
    have him := congrArg Complex.im hquad_eq
    simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, hD_im, hw_re, hw_im, hu_re, hu_im, one_mul, zero_mul, mul_zero,
      zero_add, zero_sub, ← neg_mul] at him
    exact him
  have hw_nn : 0 ≤ ∑ p : ιP, ((w p).re ^ 2 + (w p).im ^ 2) :=
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨?_, fun hη_pos => ⟨fun hz0 => ?_, fun hw0 => ?_⟩⟩
  · exact scalar_nonpos_of_neg_mul_eq hη hw_nn hu_pos him_rel
  · rw [hz0, zero_mul] at him_rel
    have hw_sum0 : ∑ p : ιP, ((w p).re ^ 2 + (w p).im ^ 2) = 0 :=
      scalar_eq_zero_of_neg_mul_eq_zero hη_pos him_rel
    have hall0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun p _ =>
        add_nonneg (sq_nonneg (w p).re) (sq_nonneg (w p).im)).mp hw_sum0
    funext p
    exact scalar_eq_zero_of_sq_add_sq_eq_zero (hall0 p (Finset.mem_univ p))
  · have hsum0 : ∑ p : ιP, ((w p).re ^ 2 + (w p).im ^ 2) = 0 := by
      simp only [show w = 0 from hw0, Pi.zero_apply, Complex.zero_re, Complex.zero_im,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Finset.sum_const_zero]
    rw [hsum0, mul_zero] at him_rel
    exact scalar_eq_zero_of_mul_eq_zero hu_pos him_rel

end LivsicDeterminantPassivityAndPoleConfinement

end

end InfoGeometry.Canonical.BirmanKreinWignerSmithDelay

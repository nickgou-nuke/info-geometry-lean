/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.FiniteMatrixJacobiDerivative
import InfoGeometry.Modular.ZetaRegularizedDeterminantBridge
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Basic

/-!
# Finite spectral-band metric and connection transitions

This is the finite positive-spectrum part of the cutoff compatibility
calculation in Bismut–Freed, *The Analysis of Elliptic Families I*, §§f–j.
A determinant of a band map is related to the positive spectral data by
an explicit hypothesis. No elliptic family or infinite-dimensional
zeta regularization is constructed here.
-/

noncomputable section

namespace InfoGeometry.Canonical.BismutFreedBandGluing

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- Logarithm of the finite positive-spectrum tail correction. -/
def logTail (eigen : ι → ℝ) (s : Finset ι) : ℝ :=
  (∑ i ∈ sᶜ, Real.log (eigen i)) / 2

/-- Logarithm of the correction from the band added to a cutoff. -/
def logBand (eigen : ι → ℝ) (s t : Finset ι) : ℝ :=
  (∑ i ∈ t \ s, Real.log (eigen i)) / 2

theorem logTail_split (eigen : ι → ℝ) {s t : Finset ι} (hst : s ⊆ t) :
    logTail eigen s = logBand eigen s t + logTail eigen t := by
  have h₁ := Finset.sum_sdiff (f := fun i => Real.log (eigen i)) hst
  have h₂ := Finset.sum_sdiff (f := fun i => Real.log (eigen i)) (Finset.subset_univ s)
  have h₃ := Finset.sum_sdiff (f := fun i => Real.log (eigen i)) (Finset.subset_univ t)
  simp only [logTail, logBand, Finset.compl_eq_univ_sdiff]
  linarith

def tailWeight (eigen : ι → ℝ) (s : Finset ι) : ℝ := Real.exp (logTail eigen s)

def bandWeight (eigen : ι → ℝ) (s t : Finset ι) : ℝ := Real.exp (logBand eigen s t)

theorem tailWeight_split (eigen : ι → ℝ) {s t : Finset ι} (hst : s ⊆ t) :
    tailWeight eigen s = bandWeight eigen s t * tailWeight eigen t := by
  simp only [tailWeight, bandWeight, logTail_split eigen hst, Real.exp_add]

/-- The finite spectral zeta splits into the added band and remaining tail. -/
theorem spectralZeta_cutoff_split (eigen : ι → ℝ)
    {s t : Finset ι} (hst : s ⊆ t) (r : ℝ) :
    InfoGeometry.Modular.Zeta.spectralZeta (fun i : ↥(sᶜ) => eigen i) r =
      InfoGeometry.Modular.Zeta.spectralZeta (fun i : ↥(t \ s) => eigen i) r +
        InfoGeometry.Modular.Zeta.spectralZeta (fun i : ↥(tᶜ) => eigen i) r := by
  let f : ι → ℝ := fun i => InfoGeometry.Modular.Zeta.zetaTerm (eigen i) r
  change (∑ i : ↥(sᶜ), f i) =
    (∑ i : ↥(t \ s), f i) + ∑ i : ↥(tᶜ), f i
  rw [Finset.sum_coe_sort, Finset.sum_coe_sort, Finset.sum_coe_sort]
  have h₁ := Finset.sum_sdiff (f := f) hst
  have h₂ := Finset.sum_sdiff (f := f) (Finset.subset_univ s)
  have h₃ := Finset.sum_sdiff (f := f) (Finset.subset_univ t)
  simp only [Finset.compl_eq_univ_sdiff]
  linarith

theorem bandWeight_cocycle (eigen : ι → ℝ) {s t u : Finset ι}
    (hst : s ⊆ t) (htu : t ⊆ u) :
    bandWeight eigen s u = bandWeight eigen s t * bandWeight eigen t u := by
  apply mul_right_cancel₀ (show tailWeight eigen u ≠ 0 from (Real.exp_pos _).ne')
  calc
    bandWeight eigen s u * tailWeight eigen u = tailWeight eigen s :=
      (tailWeight_split eigen (hst.trans htu)).symm
    _ = bandWeight eigen s t * bandWeight eigen t u * tailWeight eigen u := by
      rw [tailWeight_split eigen hst, tailWeight_split eigen htu, mul_assoc]

/-- The finite analogue of the cutoff zeta value at zero is the
number of modes in the tail. -/
theorem tailZeta_zero (eigen : ι → ℝ) (s : Finset ι) :
    InfoGeometry.Modular.Zeta.spectralZeta (fun i : ↥(sᶜ) => eigen i) 0 =
      ((sᶜ).card : ℝ) := by
  simp [InfoGeometry.Modular.Zeta.spectralZeta_zero, Finset.card_compl]

/-- Scaling the positive spectrum shifts the logarithmic correction by
half the number of retained modes times the logarithm of the scale. -/
theorem logTail_scale (eigen : ι → ℝ) (s : Finset ι) {c : ℝ}
    (hc : 0 < c) (heigen : ∀ i, 0 < eigen i) :
    logTail (fun i => c * eigen i) s =
      logTail eigen s + ((sᶜ).card : ℝ) * Real.log c / 2 := by
  have hl (i : ι) : Real.log (c * eigen i) = Real.log c + Real.log (eigen i) :=
    Real.log_mul hc.ne' (heigen i).ne'
  simp only [logTail, hl, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul]
  ring

/-- Rescaling a first-order operator by a positive factor rescales
its squared spectrum by the square of that factor. -/
theorem logTail_operator_scale (eigen : ι → ℝ) (s : Finset ι) {b : ℝ}
    (hb : 0 < b) (heigen : ∀ i, 0 < eigen i) :
    logTail (fun i => b ^ 2 * eigen i) s =
      logTail eigen s + ((sᶜ).card : ℝ) * Real.log b := by
  rw [logTail_scale eigen s (sq_pos_of_pos hb) heigen, Real.log_pow]
  norm_num
  ring

/-- The correction is the negative half derivative at zero of the
existing finite spectral zeta function on the complementary modes. -/
theorem hasDerivAt_tailZeta_zero (eigen : ι → ℝ) (s : Finset ι) :
    HasDerivAt (InfoGeometry.Modular.Zeta.spectralZeta
      (fun i : ↥(sᶜ) => eigen i)) (-2 * logTail eigen s) 0 := by
  have h := InfoGeometry.Modular.Zeta.deriv_spectralZeta_zero
    (fun i : ↥(sᶜ) => eigen i)
  have he : -(∑ i : ↥(sᶜ), Real.log (eigen i)) = -2 * logTail eigen s := by
    rw [Finset.sum_coe_sort (sᶜ) (fun i => Real.log (eigen i))]
    unfold logTail
    ring
  rw [he] at h
  exact h

/-- The squared modulus of a band determinant is its Gram determinant. -/
theorem gram_det_eq_norm_sq (A : Matrix n n ℂ) :
    (A.conjTranspose * A).det = ((‖A.det‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_mul, Matrix.det_conjTranspose]
  change (starRingEnd ℂ) A.det * A.det = _
  rw [Complex.conj_mul', Complex.ofReal_pow]

/-- Every finite nonnegative spectrum has a concrete diagonal band map
whose squared determinant modulus is the spectral product. -/
theorem exists_band_map_of_spectrum (eigen : n → ℝ)
    (heigen : ∀ i, 0 ≤ eigen i) :
    ∃ A : Matrix n n ℂ, ‖A.det‖ ^ 2 = ∏ i, eigen i := by
  let A : Matrix n n ℂ := Matrix.diagonal (fun i => (Real.sqrt (eigen i) : ℂ))
  have hA : A.conjTranspose * A = Matrix.diagonal (fun i => (eigen i : ℂ)) := by
    dsimp [A]
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt (heigen i)]
  refine ⟨A, ?_⟩
  have hd := gram_det_eq_norm_sq A
  rw [hA, Matrix.det_diagonal] at hd
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_prod] using hd.symm

omit [Fintype ι] in
/-- A positive band spectrum whose product is the squared determinant modulus
gives the determinant modulus as the correction. -/
theorem bandWeight_eq_norm_det (eigen : ι → ℝ) {s t : Finset ι}
    (heigen : ∀ i ∈ t \ s, 0 < eigen i) (A : Matrix n n ℂ)
    (hA : A.det ≠ 0) (hband : ‖A.det‖ ^ 2 = ∏ i ∈ t \ s, eigen i) :
    bandWeight eigen s t = ‖A.det‖ := by
  have hp : Real.log (‖A.det‖ ^ 2) = ∑ i ∈ t \ s, Real.log (eigen i) := by
    rw [hband, Real.log_prod]
    intro i hi
    exact (heigen i hi).ne'
  have hl : Real.log (‖A.det‖ ^ 2) = 2 * Real.log ‖A.det‖ := by
    rw [Real.log_pow]
    norm_num
  have he : logBand eigen s t = Real.log ‖A.det‖ := by
    unfold logBand
    linarith
  rw [bandWeight, he, Real.exp_log (norm_pos_iff.mpr hA)]

/-- The corrected norm is independent of the chosen finite cutoff when the
uncorrected norm changes by the determinant modulus of the band. -/
theorem corrected_norm_glues (eigen : ι → ℝ) {s t : Finset ι} (hst : s ⊆ t)
    (heigen : ∀ i ∈ t \ s, 0 < eigen i) (A : Matrix n n ℂ)
    (hA : A.det ≠ 0) (hband : ‖A.det‖ ^ 2 = ∏ i ∈ t \ s, eigen i)
    (ma mb : ℝ) (hm : mb = ma * ‖A.det‖) :
    ma * tailWeight eigen s = mb * tailWeight eigen t := by
  rw [tailWeight_split eigen hst, bandWeight_eq_norm_det eigen heigen A hA hband, hm]
  exact (mul_assoc ma ‖A.det‖ (tailWeight eigen t)).symm

/-- The unitary phase of a complex determinant on a band. -/
def determinantPhase (A : Matrix n n ℂ) : ℂ := A.det / (‖A.det‖ : ℂ)

theorem determinantPhase_norm (A : Matrix n n ℂ) (hA : A.det ≠ 0) :
    ‖determinantPhase A‖ = 1 := by
  simp [determinantPhase, hA]

/-- The phase transitions retain the full determinant cocycle. -/
theorem determinantPhase_mul (A B : Matrix n n ℂ) :
    determinantPhase (A * B) = determinantPhase A * determinantPhase B := by
  simp [determinantPhase, Matrix.det_mul, div_mul_div_comm]

/-- The derivative of the logarithmic modulus of a band determinant is
the real Jacobi trace. The matrix need only be invertible at the point. -/
theorem hasDerivAt_log_abs_band_det
    {J : ℝ → Matrix n n ℝ} {Jdot : Matrix n n ℝ} {u : ℝ}
    (hJ : ∀ i j, HasDerivAt (fun v => J v i j) (Jdot i j) u)
    (hinv : IsUnit (J u)) :
    HasDerivAt (fun v => Real.log |(J v).det|)
      (Matrix.trace ((J u)⁻¹ * Jdot)) u := by
  have hd := Analysis.FiniteMatrixJacobiDerivative.hasDerivAt_det_of_hasDerivAt_matrix hJ hinv
  have hn := ((Matrix.isUnit_iff_isUnit_det (J u)).mp hinv).ne_zero
  have hl := hd.log hn
  simpa only [Real.log_abs, mul_div_cancel_left₀ _ hn] using hl

/-- The scalar connection coefficient changes by the logarithmic derivative
of the determinant of the change of frame. This is the real modulus part. -/
theorem band_connection_change
    {J : ℝ → Matrix n n ℝ} {Jdot : Matrix n n ℝ} {u : ℝ}
    (hJ : ∀ i j, HasDerivAt (fun v => J v i j) (Jdot i j) u)
    (hinv : IsUnit (J u)) {f : ℝ → ℝ} {fdot : ℝ}
    (hf : HasDerivAt f fdot u) (hf0 : f u ≠ 0) :
    HasDerivAt (fun v => Real.log (f v) + Real.log |(J v).det|)
      (fdot / f u + Matrix.trace ((J u)⁻¹ * Jdot)) u := by
  exact (hf.log hf0).add (hasDerivAt_log_abs_band_det hJ hinv)

end InfoGeometry.Canonical.BismutFreedBandGluing

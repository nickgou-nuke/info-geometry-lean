/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 4D Dirac Fierz Timelike-Current Identity & Bitwistor Plücker Spacetime Reconstruction

Formalizes in native Mathlib `v4.36.0`:
1. **4D Dirac Fierz Timelike-Current Theorem (`J_μ J^μ = ρₛ² + ρₚ²`):**
   - For any chiral Weyl components `ψ_L, ψ_R : Fin 2 → ℂ`, defines the left- and
     right-handed Weyl 4-currents `J_L^μ = ψ_L† σ̄^μ ψ_L` and `J_R^μ = ψ_R† σ^μ ψ_R`,
     proving both are strictly null (`weylCurrentL_null`, `weylCurrentR_null`).
   - Proves the cross-chirality inner product identity
     `2 (J_L · J_R) = ρₛ² + ρₚ²` (`weylCurrent_cross_dot`), hence the exact 4D Dirac Fierz
     identity `J_μ J^μ = ρₛ² + ρₚ²` (`diracCurrent_fierz_identity`) for `J = J_L + J_R`.
   - Proves causality `J⁰ ≥ 0 ∧ J_μ J^μ ≥ 0` (`diracCurrent_causal`) and the exact
     timelike chiral-mixing criterion `0 < J_μ J^μ ↔ ψ_L† ψ_R ≠ 0` (`diracCurrent_timelike_iff`).
2. **Bitwistor Plücker 2-Plane Reconstruction & `GL(2, ℂ)` Grassmannian Invariance:**
   - Connects Penrose incidence `ω_i = i X π_i` (`i = 1, 2`) to the Plücker 2-plane matrix
     reconstruction `X = -i [ω₁ | ω₂] [π₁ | π₂]⁻¹` (`bitwistor_plucker_recovers_spacetime`)
     whenever the infinity-twistor pairing `⟨π₁, π₂⟩ = π₁⁰ π₂¹ - π₁¹ π₂⁰ ≠ 0`.
   - Proves strict `GL(2, ℂ)` basis-change invariance on `Gr(2, 4)`
     (`pluckerSpacetime_gl2_invariant`), preservation of the massive non-collinear sector
     (`bitwistor_infinityPairing_gl2_nonzero`), and reality/Hermiticity of reconstructed
     Minkowski spacetime (`bitwistor_real_spacetime_hermitian`).
-/

namespace InfoGeometry.Physics.DiracFierzBitwistorPluckerBridge

/-- Mostly-minus Minkowski metric inner product `u⁰v⁰ - u¹v¹ - u²v² - u³v³`. -/
noncomputable def minkDot (u v : Fin 4 → ℝ) : ℝ :=
  u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3

/-- Chiral spinor overlap `ψ_L† ψ_R`. -/
noncomputable def chiralPairing (ψL ψR : Fin 2 → ℂ) : ℂ :=
  star (ψL 0) * ψR 0 + star (ψL 1) * ψR 1

/-- Standard Hermitian Pauli vector bilinear `φ† σ^μ φ`. -/
noncomputable def pauliBilinear (φ : Fin 2 → ℂ) : Fin 4 → ℝ
  | ⟨0, _⟩ => (φ 0).re ^ 2 + (φ 0).im ^ 2 + (φ 1).re ^ 2 + (φ 1).im ^ 2
  | ⟨1, _⟩ => 2 * (star (φ 0) * φ 1).re
  | ⟨2, _⟩ => 2 * (star (φ 0) * φ 1).im
  | ⟨3, _⟩ => (φ 0).re ^ 2 + (φ 0).im ^ 2 - (φ 1).re ^ 2 - (φ 1).im ^ 2

/-- Left-handed Weyl 4-current `J_L^μ = ψ_L† σ̄^μ ψ_L`. -/
noncomputable def weylCurrentL (ψL : Fin 2 → ℂ) : Fin 4 → ℝ
  | ⟨0, _⟩ => pauliBilinear ψL 0
  | ⟨1, _⟩ => -pauliBilinear ψL 1
  | ⟨2, _⟩ => -pauliBilinear ψL 2
  | ⟨3, _⟩ => -pauliBilinear ψL 3

/-- Right-handed Weyl 4-current `J_R^μ = ψ_R† σ^μ ψ_R`. -/
noncomputable def weylCurrentR (ψR : Fin 2 → ℂ) : Fin 4 → ℝ :=
  pauliBilinear ψR

/-- Total Dirac nucleon 4-current `J^μ = J_L^μ + J_R^μ`. -/
noncomputable def diracCurrent (ψL ψR : Fin 2 → ℂ) : Fin 4 → ℝ :=
  fun μ => weylCurrentL ψL μ + weylCurrentR ψR μ

/-- Dirac scalar density `ρ_s = ψ̄ ψ = 2 Re(ψ_L† ψ_R)`. -/
noncomputable def scalarDensity (ψL ψR : Fin 2 → ℂ) : ℝ :=
  2 * (chiralPairing ψL ψR).re

/-- Dirac pseudoscalar density `ρ_p = i ψ̄ γ₅ ψ = -2 Im(ψ_L† ψ_R)`. -/
noncomputable def pseudoscalarDensity (ψL ψR : Fin 2 → ℂ) : ℝ :=
  -2 * (chiralPairing ψL ψR).im

private lemma pauliBilinear_null (φ : Fin 2 → ℂ) :
    minkDot (pauliBilinear φ) (pauliBilinear φ) = 0 := by
  unfold minkDot pauliBilinear
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Left-handed Weyl 4-current is identically lightlike (`J_L · J_L = 0`). -/
theorem weylCurrentL_null (ψL : Fin 2 → ℂ) :
    minkDot (weylCurrentL ψL) (weylCurrentL ψL) = 0 := by
  have h0 := pauliBilinear_null ψL
  unfold minkDot weylCurrentL at *
  dsimp only at h0 ⊢
  linarith [h0]

/-- Right-handed Weyl 4-current is identically lightlike (`J_R · J_R = 0`). -/
theorem weylCurrentR_null (ψR : Fin 2 → ℂ) :
    minkDot (weylCurrentR ψR) (weylCurrentR ψR) = 0 :=
  pauliBilinear_null ψR

/-- Cross-chirality Fierz contraction: `2 (J_L · J_R) = ρₛ² + ρₚ²`. -/
theorem weylCurrent_cross_dot (ψL ψR : Fin 2 → ℂ) :
    2 * minkDot (weylCurrentL ψL) (weylCurrentR ψR) =
      scalarDensity ψL ψR ^ 2 + pseudoscalarDensity ψL ψR ^ 2 := by
  unfold minkDot weylCurrentL weylCurrentR pauliBilinear
    scalarDensity pseudoscalarDensity chiralPairing
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- **4D Dirac Fierz Timelike-Current Identity:**
`J_μ J^μ = ρₛ² + ρₚ²` for any Dirac spinor `ψ = (ψ_L, ψ_R)`. -/
theorem diracCurrent_fierz_identity (ψL ψR : Fin 2 → ℂ) :
    minkDot (diracCurrent ψL ψR) (diracCurrent ψL ψR) =
      scalarDensity ψL ψR ^ 2 + pseudoscalarDensity ψL ψR ^ 2 := by
  have hdot :
      minkDot (diracCurrent ψL ψR) (diracCurrent ψL ψR) =
        minkDot (weylCurrentL ψL) (weylCurrentL ψL) +
          2 * minkDot (weylCurrentL ψL) (weylCurrentR ψR) +
          minkDot (weylCurrentR ψR) (weylCurrentR ψR) := by
    unfold minkDot diracCurrent
    ring
  rw [hdot, weylCurrentL_null, weylCurrentR_null, weylCurrent_cross_dot]
  ring

/-- Future-directed causality of any Dirac nucleon 4-current: `J⁰ ≥ 0` and `J_μ J^μ ≥ 0`. -/
theorem diracCurrent_causal (ψL ψR : Fin 2 → ℂ) :
    0 ≤ diracCurrent ψL ψR 0 ∧ 0 ≤ minkDot (diracCurrent ψL ψR) (diracCurrent ψL ψR) := by
  constructor
  · unfold diracCurrent weylCurrentL weylCurrentR pauliBilinear
    positivity
  · rw [diracCurrent_fierz_identity]
    positivity

/-- Massive timelike criterion: `J_μ J^μ > 0 ↔ ψ_L† ψ_R ≠ 0` (chiral mass mixing). -/
theorem diracCurrent_timelike_iff (ψL ψR : Fin 2 → ℂ) :
    0 < minkDot (diracCurrent ψL ψR) (diracCurrent ψL ψR) ↔
      chiralPairing ψL ψR ≠ 0 := by
  rw [diracCurrent_fierz_identity]
  unfold scalarDensity pseudoscalarDensity
  constructor
  · intro h hzero
    rw [hzero] at h
    norm_num at h
  · intro hne
    have hre_or_im : (chiralPairing ψL ψR).re ≠ 0 ∨ (chiralPairing ψL ψR).im ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hne (Complex.ext hboth.1 hboth.2)
    rcases hre_or_im with hre | him
    · have hs : 0 < (2 * (chiralPairing ψL ψR).re) ^ 2 := sq_pos_of_ne_zero (by positivity)
      linarith [hs, sq_nonneg (-2 * (chiralPairing ψL ψR).im)]
    · have hp : 0 < (-2 * (chiralPairing ψL ψR).im) ^ 2 := by
        have h2 : -2 * (chiralPairing ψL ψR).im ≠ 0 := mul_ne_zero (by norm_num) him
        exact sq_pos_of_ne_zero h2
      linarith [hp, sq_nonneg (2 * (chiralPairing ψL ψR).re)]

/-- Assemble two 2-spinor columns into a `2 × 2` complex matrix `[u | v]`. -/
def colPair (u v : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if j = 0 then u i else v i

/-- Infinity-twistor / spinor symplectic pairing `⟨π₁, π₂⟩ = π₁⁰ π₂¹ - π₁¹ π₂⁰`. -/
def infinityPairing (π₁ π₂ : Fin 2 → ℂ) : ℂ :=
  π₁ 0 * π₂ 1 - π₁ 1 * π₂ 0

theorem colPair_det_eq_infinityPairing (π₁ π₂ : Fin 2 → ℂ) :
    (colPair π₁ π₂).det = infinityPairing π₁ π₂ := by
  rw [Matrix.det_fin_two]
  simp [colPair, infinityPairing]
  ring

theorem colPair_mulVec_eq (X : Matrix (Fin 2) (Fin 2) ℂ) (π₁ π₂ : Fin 2 → ℂ) :
    colPair (Matrix.mulVec X π₁) (Matrix.mulVec X π₂) = X * colPair π₁ π₂ := by
  ext i j
  fin_cases j <;> simp [colPair, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Plücker 2-plane reconstruction of spacetime matrix `X` from a massive bitwistor
`(Z₁, Z₂) = ((ω₁, π₁), (ω₂, π₂))`: `X = -i [ω₁ | ω₂] [π₁ | π₂]⁻¹`. -/
noncomputable def pluckerSpacetime (ω₁ ω₂ π₁ π₂ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-Complex.I) • (colPair ω₁ ω₂ * (colPair π₁ π₂)⁻¹)

private lemma colPair_smul (c : ℂ) (u v : Fin 2 → ℂ) :
    colPair (c • u) (c • v) = c • colPair u v := by
  ext i j
  fin_cases j <;> simp [colPair]

/-- **Bitwistor Plücker Reconstruction Theorem:**
Whenever `Z₁, Z₂` satisfy Penrose incidence `ω_k = i X π_k` at spacetime point `X` and
have non-vanishing infinity-twistor pairing `⟨π₁, π₂⟩ ≠ 0`, `pluckerSpacetime` recovers
`X` uniquely. -/
theorem bitwistor_plucker_recovers_spacetime (X : Matrix (Fin 2) (Fin 2) ℂ)
    {ω₁ ω₂ π₁ π₂ : Fin 2 → ℂ}
    (h1 : ω₁ = Complex.I • Matrix.mulVec X π₁)
    (h2 : ω₂ = Complex.I • Matrix.mulVec X π₂)
    (hdet : infinityPairing π₁ π₂ ≠ 0) :
    pluckerSpacetime ω₁ ω₂ π₁ π₂ = X := by
  unfold pluckerSpacetime
  rw [h1, h2, colPair_smul, colPair_mulVec_eq]
  have hunit : IsUnit (colPair π₁ π₂).det := by
    rw [colPair_det_eq_infinityPairing]
    exact isUnit_iff_ne_zero.mpr hdet
  rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one,
    smul_smul]
  have hi : (-Complex.I) * Complex.I = 1 := by
    calc
      (-Complex.I) * Complex.I = -(Complex.I * Complex.I) := by ring
      _ = -(-1) := by rw [Complex.I_mul_I]
      _ = 1 := by ring
  rw [hi, one_smul]

/-- **Grassmannian `GL(2, ℂ)` Basis-Change Invariance:**
Transforming `(Ω, Π) ↦ (Ω M, Π M)` for any `M ∈ GL(2, ℂ)` (`M.det ≠ 0`) leaves the
Plücker spacetime coordinate matrix `-i Ω Π⁻¹` strictly invariant. -/
theorem pluckerSpacetime_gl2_invariant (Ω P M : Matrix (Fin 2) (Fin 2) ℂ)
    (hP : P.det ≠ 0) (hM : M.det ≠ 0) :
    (-Complex.I) • ((Ω * M) * (P * M)⁻¹) = (-Complex.I) • (Ω * P⁻¹) ∧
      (P * M).det ≠ 0 := by
  have huM : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_inv_rev, Matrix.mul_assoc Ω M (M⁻¹ * P⁻¹),
      ← Matrix.mul_assoc M M⁻¹ P⁻¹, Matrix.mul_nonsing_inv _ huM, Matrix.one_mul]
  · rw [Matrix.det_mul]
    exact mul_ne_zero hP hM

/-- Non-collinearity of the massive bitwistor sector (`det P ≠ 0`) is strictly preserved under
arbitrary `GL(2, ℂ)` basis changes on the 2-plane `span{Z₁, Z₂} ∈ Gr(2, 4)`. -/
theorem bitwistor_infinityPairing_gl2_nonzero (P M : Matrix (Fin 2) (Fin 2) ℂ)
    (hP : P.det ≠ 0) (hM : M.det ≠ 0) :
    (P * M).det ≠ 0 := by
  rw [Matrix.det_mul]
  exact mul_ne_zero hP hM

/-- Real-slice Hermiticity: if an incident massive bitwistor lies on a real spacetime point
`X† = X`, then the reconstructed Plücker coordinate matrix is Hermitian and has real
Minkowski norm `det(X) ∈ ℝ`. -/
theorem bitwistor_real_spacetime_hermitian (X : Matrix (Fin 2) (Fin 2) ℂ)
    {ω₁ ω₂ π₁ π₂ : Fin 2 → ℂ}
    (h1 : ω₁ = Complex.I • Matrix.mulVec X π₁)
    (h2 : ω₂ = Complex.I • Matrix.mulVec X π₂)
    (hdet : infinityPairing π₁ π₂ ≠ 0)
    (hreal : X.conjTranspose = X) :
    (pluckerSpacetime ω₁ ω₂ π₁ π₂).conjTranspose = pluckerSpacetime ω₁ ω₂ π₁ π₂ ∧
      X.det.im = 0 := by
  have hrec := bitwistor_plucker_recovers_spacetime X h1 h2 hdet
  refine ⟨?_, ?_⟩
  · rw [hrec, hreal]
  · have h00 : star (X 0 0) = X 0 0 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) hreal
    have h11 : star (X 1 1) = X 1 1 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 1) hreal
    have h01 : star (X 1 0) = X 0 1 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) hreal
    rw [Matrix.det_fin_two]
    have him00 : (X 0 0).im = 0 := by
      have := congrArg Complex.im h00
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith [this]
    have him11 : (X 1 1).im = 0 := by
      have := congrArg Complex.im h11
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith [this]
    have hre01 : (X 1 0).re = (X 0 1).re := by
      have := congrArg Complex.re h01
      simpa only [Complex.star_def, Complex.conj_re] using this
    have him01 : -(X 1 0).im = (X 0 1).im := by
      have := congrArg Complex.im h01
      simpa only [Complex.star_def, Complex.conj_im] using this
    simp only [Complex.sub_im, Complex.mul_im]
    rw [him00, him11, ← hre01, ← him01]
    ring

private def matSigPlus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
private def matProjUp : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- Non-commutativity witness for the `2 × 2` chiral spacetime / Plücker matrix algebra. -/
theorem spacetime_matrix_noncomm_witness :
    matSigPlus * matProjUp ≠ matProjUp * matSigPlus := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  norm_num [matSigPlus, matProjUp, Matrix.mul_apply, Fin.sum_univ_two] at h01

end InfoGeometry.Physics.DiracFierzBitwistorPluckerBridge

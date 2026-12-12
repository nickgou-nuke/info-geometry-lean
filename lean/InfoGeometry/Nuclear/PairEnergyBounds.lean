/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.EquitableReduction
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Variational Rayleigh Bounds and Spectral Bracketing for Pair Hamiltonians

Uses Mathlib's real spectral theorem (`Matrix.IsHermitian.spectral_theorem`) on
any symmetric matrix `H : Matrix I I ℝ` (`Hᵀ = H`):

1. `dotProduct_mulVec_spectral_expansion`:
   writing `y = Uᵀ *ᵥ x` in the orthonormal eigenvector basis `U = hH.eigenvectorUnitary`,
   proves `dotProduct x x = ∑ k, (y k)^2` and
   `dotProduct x (H *ᵥ x) = ∑ k, hH.eigenvalues k * (y k)^2`.
2. `rayleigh_ge_of_forall_le` & `rayleigh_le_of_forall_le`:
   if `μ₀ ≤ hH.eigenvalues k ≤ μ₁` for all `k`, then every vector `x` satisfies
   `μ₀ * dotProduct x x ≤ dotProduct x (H *ᵥ x) ≤ μ₁ * dotProduct x x`.
3. `equitable_eigenvalue_in_bounds`:
   combining with `EquitableReduction.eigenvector_lift`, every quotient eigenvalue
   `μ` of an equitable partition (`H * U = U * B`, `B *ᵥ v = μ • v` with `U *ᵥ v ≠ 0`)
   satisfies `μ₀ ≤ μ ≤ μ₁` automatically (and hence any trial state `U *ᵥ v` gives
   an upper bound on the true ground-state eigenvalue `λ_min(H) ≤ μ`).
-/

namespace InfoGeometry.Nuclear.PairEnergyBounds

open scoped BigOperators Matrix
open InfoGeometry.Nuclear.EquitableReduction

section SpectralRayleigh

theorem dotProduct_self_pos {I : Type*} [Fintype I] {x : I → ℝ} (hx : x ≠ 0) :
    0 < dotProduct x x := by
  have hnn : 0 ≤ dotProduct x x :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  refine lt_of_le_of_ne hnn (Ne.symm ?_)
  intro h0
  apply hx
  ext i
  have hterm : x i * x i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (x j)).mp h0
      i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hterm

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Variational Rayleigh quotient `⟨x, H x⟩ / ⟨x, x⟩`. -/
noncomputable def rayleigh (H : Matrix I I ℝ) (x : I → ℝ) : ℝ :=
  dotProduct x (H *ᵥ x) / dotProduct x x

theorem eig_basis_norm_and_quadratic (H : Matrix I I ℝ) (hH : H.IsHermitian) (x : I → ℝ) :
    let U : Matrix I I ℝ := (hH.eigenvectorUnitary : Matrix I I ℝ)
    let y : I → ℝ := Uᵀ *ᵥ x
    dotProduct x x = ∑ k : I, y k ^ 2 ∧
      dotProduct x (H *ᵥ x) = ∑ k : I, hH.eigenvalues k * y k ^ 2 := by
  intro U y
  have hU_mul : U * Uᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop
    change U * star U = 1 at h
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hspec : H = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hs
    exact hs
  have hnorm : dotProduct x x = ∑ k : I, y k ^ 2 := by
    calc
      dotProduct x x = dotProduct x ((U * Uᵀ) *ᵥ x) := by rw [hU_mul, Matrix.one_mulVec]
      _ = dotProduct x (U *ᵥ y) := by rw [← Matrix.mulVec_mulVec]
      _ = dotProduct (x ᵥ* U) y := Matrix.dotProduct_mulVec x U y
      _ = dotProduct y y := by rw [← Matrix.mulVec_transpose]
      _ = ∑ k : I, y k ^ 2 := by
            simp only [dotProduct, sq]
  have hquad : dotProduct x (H *ᵥ x) = ∑ k : I, hH.eigenvalues k * y k ^ 2 := by
    let w : I → ℝ := Matrix.diagonal hH.eigenvalues *ᵥ y
    have hw : w = fun k : I => hH.eigenvalues k * y k := by
      ext k
      simp [w, Matrix.mulVec_diagonal]
    calc
      dotProduct x (H *ᵥ x)
          = dotProduct x ((U * Matrix.diagonal hH.eigenvalues * Uᵀ) *ᵥ x) := by
              conv_lhs => rw [hspec]
      _ = dotProduct x (U *ᵥ w) := by
            simp only [w, y, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = dotProduct (x ᵥ* U) w := Matrix.dotProduct_mulVec x U w
      _ = dotProduct y w := by rw [← Matrix.mulVec_transpose]
      _ = ∑ k : I, hH.eigenvalues k * y k ^ 2 := by
            rw [hw]
            simp only [dotProduct]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
  exact ⟨hnorm, hquad⟩

/-- Lower quadratic-form bound: if `∀ k, μ₀ ≤ λ_k`, then `μ₀ * ⟨x, x⟩ ≤ ⟨x, H x⟩`. -/
theorem quadratic_ge_of_forall_le {H : Matrix I I ℝ} (hH : H.IsHermitian) {μ₀ : ℝ}
    (hlo : ∀ k : I, μ₀ ≤ hH.eigenvalues k) (x : I → ℝ) :
    μ₀ * dotProduct x x ≤ dotProduct x (H *ᵥ x) := by
  rcases eig_basis_norm_and_quadratic H hH x with ⟨hnorm, hquad⟩
  rw [hnorm, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  exact mul_le_mul_of_nonneg_right (hlo k) (sq_nonneg _)

/-- Upper quadratic-form bound: if `∀ k, λ_k ≤ μ₁`, then `⟨x, H x⟩ ≤ μ₁ * ⟨x, x⟩`. -/
theorem quadratic_le_of_forall_le {H : Matrix I I ℝ} (hH : H.IsHermitian) {μ₁ : ℝ}
    (hhi : ∀ k : I, hH.eigenvalues k ≤ μ₁) (x : I → ℝ) :
    dotProduct x (H *ᵥ x) ≤ μ₁ * dotProduct x x := by
  rcases eig_basis_norm_and_quadratic H hH x with ⟨hnorm, hquad⟩
  rw [hnorm, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  exact mul_le_mul_of_nonneg_right (hhi k) (sq_nonneg _)

/-- **Rayleigh Spectral Bracketing:** Whenever `μ₀ ≤ spec(H) ≤ μ₁` and `x ≠ 0`,
`μ₀ ≤ rayleigh H x ≤ μ₁`. -/
theorem rayleigh_between {H : Matrix I I ℝ} (hH : H.IsHermitian) {μ₀ μ₁ : ℝ}
    (hlo : ∀ k : I, μ₀ ≤ hH.eigenvalues k) (hhi : ∀ k : I, hH.eigenvalues k ≤ μ₁)
    {x : I → ℝ} (hx : x ≠ 0) :
    μ₀ ≤ rayleigh H x ∧ rayleigh H x ≤ μ₁ := by
  have hpos := dotProduct_self_pos hx
  unfold rayleigh
  exact ⟨(le_div_iff₀ hpos).mpr (quadratic_ge_of_forall_le hH hlo x),
    (div_le_iff₀ hpos).mpr (quadratic_le_of_forall_le hH hhi x)⟩

/-- **Ritz-Equitable Eigenvalue Bracketing:** Any eigenvalue `μ` of an equitable quotient
`B` (`H * U = U * B`, `B *ᵥ v = μ • v` with `U *ᵥ v ≠ 0`) lies inside the exact spectral
interval `[μ₀, μ₁]` of `H`. -/
theorem equitable_eigenvalue_between {C : Type*} [Fintype C] [DecidableEq C]
    {H : Matrix I I ℝ} (hH : H.IsHermitian) {part : I → C} {B : Matrix C C ℝ}
    (hInt : H * cellInd part = cellInd part * B)
    {v : C → ℝ} {μ : ℝ} (heig : B *ᵥ v = μ • v) (hne : cellInd part *ᵥ v ≠ 0)
    {μ₀ μ₁ : ℝ} (hlo : ∀ k : I, μ₀ ≤ hH.eigenvalues k) (hhi : ∀ k : I, hH.eigenvalues k ≤ μ₁) :
    μ₀ ≤ μ ∧ μ ≤ μ₁ := by
  have hlift := eigenvector_lift hInt heig
  have hray : rayleigh H (cellInd part *ᵥ v) = μ := by
    unfold rayleigh
    rw [hlift, dotProduct_smul, smul_eq_mul]
    have hpos := dotProduct_self_pos hne
    exact mul_div_cancel_right₀ μ hpos.ne'
  rw [← hray]
  exact rayleigh_between hH hlo hhi hne

end SpectralRayleigh

section NoncommWitness

theorem exists_noncomm_pairBoundsMatrix :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  exists_noncomm_equitableMatrix

end NoncommWitness

end InfoGeometry.Nuclear.PairEnergyBounds

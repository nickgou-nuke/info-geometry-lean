/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

set_option autoImplicit false

/-!
# HFB Orthogonal Grassmannian `SO(2N)/U(N)`: Projectors, Tangent Gradients, Cayley Retraction & Thouless Chart

This module formalizes the exact finite-dimensional noncommutative block-matrix geometry of the
Hartree–Fock–Bogoliubov (HFB) generalized density manifold `SO(2N)/U(N)` over any commutative ring
`R`, matching the numerical HFB geodesic solver (`ge64_hfb_grassmann.jl`) and the superalgebraic
Bogoliubov / Schur-complement owners in InfoGeometry:

1. **Particle–Hole Swap Involution (`sigmaX`)**:
   - `sigmaX n = fromBlocks 0 1 1 0` on `Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R`,
     with `sigmaX_sq : sigmaX * sigmaX = 1` and `sigmaX_transpose : (sigmaX)ᵀ = sigmaX`.

2. **HFB Generalized Density Projectors (`IsHfbProjector`)**:
   - `R_mat * R_mat = R_mat`, `R_matᵀ = R_mat`, and `sigmaX * R_mat * sigmaX = 1 - R_mat`.
   - `hfbProjector_fromBlocks`: constructs a genuine `IsHfbProjector` from blocks `(ρ, κ)` satisfying
     `ρᵀ = ρ`, `κᵀ = -κ`, `ρ * ρ - κ * κ = ρ`, and commutativity `ρ * κ = κ * ρ`.

3. **Generalized HFB Hamiltonians & Riemannian Gradient (`hfbGradient`)**:
   - `IsHfbHamiltonian H_mat`: `H_matᵀ = H_mat` and `sigmaX * H_mat * sigmaX = -H_mat`.
   - `hfbGradient H R = H * R - R * H` is skew-symmetric (`hfbGradient_skew`), commutes with
     `sigmaX` (`hfbGradient_comm_sigmaX`), and vanishes on both Peirce diagonal corners
     `R * G * R = 0` and `(1 - R) * G * (1 - R) = 0` (`hfbGradient_peirce_diag_zero`).

4. **Geodesic / Cayley Retraction & Thouless Chart**:
   - `isHfbProjector_conj_orthogonal`: `IsHfbProjector (U * R * Uᵀ)` for orthogonal `U`
     commuting with `sigmaX`.
   - `isHfbProjector_cayley_retraction`: Cayley transform `U = J * (1 - A)` preserves
     `IsHfbProjector` for any skew-symmetric `A` commuting with `sigmaX` and two-sided inverse `J`
     of `1 + A`.
   - `thoulessProjector`: constructs an explicit `IsHfbProjector` directly from a skew-symmetric
     Thouless matrix `Z` (`Zᵀ = -Z`) and symmetric positive square-root inverse `U`
     (`Uᵀ = U`, `U * U * (1 + Zᵀ * Z) = 1`, `(1 + Zᵀ * Z) * U * U = 1`, `Z * U = U * Z`).
-/

namespace InfoGeometry.Physics.HfbOrthogonalGrassmannian

open Matrix

section Matrices

variable {R : Type*} [CommRing R]

/-- Particle–hole swap matrix `Σₓ = [[0, 1], [1, 0]]` on Nambu space `Fin n ⊕ Fin n`. -/
def sigmaX (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  fromBlocks 0 1 1 0

@[simp]
theorem sigmaX_sq (n : ℕ) :
    (sigmaX n : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) * sigmaX n = 1 := by
  simp [sigmaX, fromBlocks_multiply, fromBlocks_one]

@[simp]
theorem sigmaX_transpose (n : ℕ) :
    (sigmaX n : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)ᵀ = sigmaX n := by
  simp [sigmaX, fromBlocks_transpose]

/-- Predicate for a generalized HFB density matrix on the orthogonal Grassmannian `SO(2n)/U(n)`:
symmetric idempotent with particle–hole complementarity `Σₓ R Σₓ = 1 - R`. -/
structure IsHfbProjector {n : ℕ} (R_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) : Prop where
  idem : R_mat * R_mat = R_mat
  symm : R_matᵀ = R_mat
  ph_compl : sigmaX n * R_mat * sigmaX n = 1 - R_mat

/-- Nambu block assembly `[[ρ, κ], [-κ, 1 - ρ]]` yields an `IsHfbProjector` whenever `(ρ, κ)`
satisfy HFB density symmetry, pairing skew-symmetry, idempotency `ρ² - κ² = ρ`, and `ρ κ = κ ρ`. -/
theorem hfbProjector_fromBlocks {n : ℕ} (ρ κ : Matrix (Fin n) (Fin n) R)
    (hρ_symm : ρᵀ = ρ) (hκ_skew : κᵀ = -κ)
    (h_idem_diag : ρ * ρ - κ * κ = ρ) (h_comm : ρ * κ = κ * ρ) :
    IsHfbProjector (fromBlocks ρ κ (-κ) (1 - ρ)) where
  idem := by
    have h12 : ρ * κ + κ * (1 - ρ) = κ := by
      calc
        ρ * κ + κ * (1 - ρ) = ρ * κ + (κ - κ * ρ) := by rw [Matrix.mul_sub, Matrix.mul_one]
        _ = κ + (ρ * κ - κ * ρ) := by abel
        _ = κ := by rw [h_comm, sub_self, add_zero]
    have h21 : (-κ) * ρ + (1 - ρ) * (-κ) = -κ := by
      calc
        (-κ) * ρ + (1 - ρ) * (-κ) = -(κ * ρ) + (-(κ - ρ * κ)) := by
          simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul, Matrix.one_mul]
        _ = -κ + (ρ * κ - κ * ρ) := by abel
        _ = -κ := by rw [h_comm, sub_self, add_zero]
    have h22 : (-κ) * κ + (1 - ρ) * (1 - ρ) = 1 - ρ := by
      have hsq : (1 - ρ) * (1 - ρ) - κ * κ = 1 - ρ := by
        calc
          (1 - ρ) * (1 - ρ) - κ * κ = (1 - ρ - ρ + ρ * ρ) - κ * κ := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
            abel
          _ = 1 - ρ - ρ + (ρ * ρ - κ * κ) := by abel
          _ = 1 - ρ - ρ + ρ := by rw [h_idem_diag]
          _ = 1 - ρ := by abel
      simpa [Matrix.neg_mul, sub_eq_add_neg, add_comm] using hsq
    have h11 : ρ * ρ + κ * (-κ) = ρ := by
      simpa [Matrix.mul_neg, sub_eq_add_neg] using h_idem_diag
    simp only [fromBlocks_multiply, h11, h12, h21, h22]
  symm := by
    simp [fromBlocks_transpose, hρ_symm, hκ_skew]
  ph_compl := by
    simp only [sigmaX, fromBlocks_multiply]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]

/-- Predicate for a generalized HFB Hamiltonian: symmetric and odd under particle–hole conjugation. -/
structure IsHfbHamiltonian {n : ℕ} (H_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) : Prop where
  symm : H_matᵀ = H_mat
  ph_odd : sigmaX n * H_mat * sigmaX n = -H_mat

/-- Nambu Hamiltonian `[[h, Δ], [-Δ, -h]]` with `hᵀ = h` and `Δᵀ = -Δ` satisfies `IsHfbHamiltonian`. -/
theorem hfbHamiltonian_fromBlocks {n : ℕ} (h Δ : Matrix (Fin n) (Fin n) R)
    (hh_symm : hᵀ = h) (hΔ_skew : Δᵀ = -Δ) :
    IsHfbHamiltonian (fromBlocks h Δ (-Δ) (-h)) where
  symm := by
    simp [fromBlocks_transpose, hh_symm, hΔ_skew]
  ph_odd := by
    simp only [sigmaX, fromBlocks_multiply]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp

/-- Riemannian tangent gradient `G = [H, R] = H * R - R * H` on `SO(2n)/U(n)`. -/
def hfbGradient {n : ℕ}
    (H_mat R_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  H_mat * R_mat - R_mat * H_mat

/-- The Riemannian gradient `[H, R]` is skew-symmetric (`Gᵀ = -G`), hence lies in `so(2n)`. -/
theorem hfbGradient_skew {n : ℕ}
    {H_mat R_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R}
    (hH : IsHfbHamiltonian H_mat) (hR : IsHfbProjector R_mat) :
    (hfbGradient H_mat R_mat)ᵀ = -(hfbGradient H_mat R_mat) := by
  simp only [hfbGradient, transpose_sub, transpose_mul, hH.symm, hR.symm]
  abel

/-- Particle–hole parity of the gradient: `Σₓ [H, R] Σₓ = [H, R]`. -/
theorem hfbGradient_comm_sigmaX {n : ℕ}
    {H_mat R_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R}
    (hH : IsHfbHamiltonian H_mat) (hR : IsHfbProjector R_mat) :
    sigmaX n * hfbGradient H_mat R_mat * sigmaX n = hfbGradient H_mat R_mat := by
  have h1 : sigmaX n * (H_mat * R_mat) * sigmaX n =
      (sigmaX n * H_mat * sigmaX n) * (sigmaX n * R_mat * sigmaX n) := by
    calc
      sigmaX n * (H_mat * R_mat) * sigmaX n
          = sigmaX n * H_mat * (sigmaX n * sigmaX n) * R_mat * sigmaX n := by
            rw [sigmaX_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (sigmaX n * H_mat * sigmaX n) * (sigmaX n * R_mat * sigmaX n) := by
            simp only [Matrix.mul_assoc]
  have h2 : sigmaX n * (R_mat * H_mat) * sigmaX n =
      (sigmaX n * R_mat * sigmaX n) * (sigmaX n * H_mat * sigmaX n) := by
    calc
      sigmaX n * (R_mat * H_mat) * sigmaX n
          = sigmaX n * R_mat * (sigmaX n * sigmaX n) * H_mat * sigmaX n := by
            rw [sigmaX_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (sigmaX n * R_mat * sigmaX n) * (sigmaX n * H_mat * sigmaX n) := by
            simp only [Matrix.mul_assoc]
  calc
    sigmaX n * hfbGradient H_mat R_mat * sigmaX n
        = sigmaX n * (H_mat * R_mat) * sigmaX n - sigmaX n * (R_mat * H_mat) * sigmaX n := by
          simp only [hfbGradient, Matrix.mul_sub, Matrix.sub_mul]
    _ = (-H_mat) * (1 - R_mat) - (1 - R_mat) * (-H_mat) := by
          rw [h1, h2, hH.ph_odd, hR.ph_compl]
    _ = H_mat * R_mat - R_mat * H_mat := by
          simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_one, Matrix.one_mul]
          abel
    _ = hfbGradient H_mat R_mat := rfl

/-- The gradient `G = [H, R]` is purely Peirce off-diagonal: `R * G * R = 0` and `(1 - R) * G * (1 - R) = 0`. -/
theorem hfbGradient_peirce_diag_zero {n : ℕ}
    (H_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
    {R_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R}
    (hR : IsHfbProjector R_mat) :
    R_mat * hfbGradient H_mat R_mat * R_mat = 0 ∧
      (1 - R_mat) * hfbGradient H_mat R_mat * (1 - R_mat) = 0 := by
  have hid := hR.idem
  constructor
  · calc
      R_mat * (H_mat * R_mat - R_mat * H_mat) * R_mat
          = R_mat * H_mat * (R_mat * R_mat) - (R_mat * R_mat) * H_mat * R_mat := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = R_mat * H_mat * R_mat - R_mat * H_mat * R_mat := by rw [hid]
      _ = 0 := sub_self _
  · have hq : (1 - R_mat) * R_mat = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hid, sub_self]
    have hrq : R_mat * (1 - R_mat) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hid, sub_self]
    have hA : (1 - R_mat) * (H_mat * R_mat) * (1 - R_mat) = 0 := by
      calc
        (1 - R_mat) * (H_mat * R_mat) * (1 - R_mat)
            = (1 - R_mat) * H_mat * (R_mat * (1 - R_mat)) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hrq, Matrix.mul_zero]
    have hB : (1 - R_mat) * (R_mat * H_mat) * (1 - R_mat) = 0 := by
      calc
        (1 - R_mat) * (R_mat * H_mat) * (1 - R_mat)
            = ((1 - R_mat) * R_mat) * (H_mat * (1 - R_mat)) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hq, Matrix.zero_mul]
    calc
      (1 - R_mat) * hfbGradient H_mat R_mat * (1 - R_mat)
          = (1 - R_mat) * (H_mat * R_mat) * (1 - R_mat) -
              (1 - R_mat) * (R_mat * H_mat) * (1 - R_mat) := by
            dsimp only [hfbGradient]
            rw [Matrix.mul_sub (1 - R_mat) (H_mat * R_mat) (R_mat * H_mat), Matrix.sub_mul]
      _ = 0 := by rw [hA, hB, sub_self]

/-- Conjugation by an orthogonal matrix `U` commuting with `Σₓ` preserves `IsHfbProjector`. -/
theorem isHfbProjector_conj_orthogonal {n : ℕ}
    {U R_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R}
    (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1)
    (hUσ : sigmaX n * U = U * sigmaX n) (hR : IsHfbProjector R_mat) :
    IsHfbProjector (U * R_mat * Uᵀ) where
  idem := by
    calc
      (U * R_mat * Uᵀ) * (U * R_mat * Uᵀ)
          = U * R_mat * (Uᵀ * U) * R_mat * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (R_mat * R_mat) * Uᵀ := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * R_mat * Uᵀ := by rw [hR.idem]
  symm := by
    simp [transpose_mul, hR.symm, Matrix.mul_assoc]
  ph_compl := by
    have hσUt : Uᵀ * sigmaX n = sigmaX n * Uᵀ := by
      have ht := congr_arg Matrix.transpose hUσ
      simpa [transpose_mul, sigmaX_transpose] using ht
    calc
      sigmaX n * (U * R_mat * Uᵀ) * sigmaX n
          = (sigmaX n * U) * R_mat * (Uᵀ * sigmaX n) := by simp only [Matrix.mul_assoc]
      _ = U * (sigmaX n * R_mat * sigmaX n) * Uᵀ := by rw [hUσ, hσUt]; simp only [Matrix.mul_assoc]
      _ = U * (1 - R_mat) * Uᵀ := by rw [hR.ph_compl]
      _ = U * Uᵀ - U * R_mat * Uᵀ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = 1 - U * R_mat * Uᵀ := by rw [hU1]

/-- Cayley retraction `U = J * (1 - A)` from a skew-symmetric generator `Aᵀ = -A` with
`Σₓ A = A Σₓ` and certified inverse `J` of `1 + A` preserves `IsHfbProjector`. -/
theorem isHfbProjector_cayley_retraction {n : ℕ}
    {A J R_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R}
    (hA_skew : Aᵀ = -A) (hAσ : sigmaX n * A = A * sigmaX n)
    (hJL : J * (1 + A) = 1) (hJR : (1 + A) * J = 1)
    (hR : IsHfbProjector R_mat) :
    IsHfbProjector ((J * (1 - A)) * R_mat * (J * (1 - A))ᵀ) := by
  have h1A_comm : J * (1 - A) = (1 - A) * J := by
    have hcomm : (1 - A) * (1 + A) = (1 + A) * (1 - A) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_one, Matrix.one_mul]
      abel
    calc
      J * (1 - A) = J * (1 - A) * ((1 + A) * J) := by rw [hJR, Matrix.mul_one]
      _ = J * ((1 - A) * (1 + A)) * J := by simp only [Matrix.mul_assoc]
      _ = (J * (1 + A)) * (1 - A) * J := by rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = (1 - A) * J := by rw [hJL, Matrix.one_mul]
  have hJtL : Jᵀ * (1 - A) = 1 := by
    have ht := congr_arg Matrix.transpose hJR
    simpa [transpose_mul, transpose_add, transpose_one, hA_skew, sub_eq_add_neg] using ht
  have hJtR : (1 - A) * Jᵀ = 1 := by
    have ht := congr_arg Matrix.transpose hJL
    simpa [transpose_mul, transpose_add, transpose_one, hA_skew, sub_eq_add_neg] using ht
  have hU1 : (J * (1 - A)) * (J * (1 - A))ᵀ = 1 := by
    calc
      (J * (1 - A)) * (J * (1 - A))ᵀ
          = J * (1 - A) * ((1 + A) * Jᵀ) := by
            simp [transpose_mul, transpose_one, hA_skew, sub_eq_add_neg, Matrix.mul_assoc]
      _ = J * ((1 - A) * (1 + A)) * Jᵀ := by simp only [Matrix.mul_assoc]
      _ = J * ((1 + A) * (1 - A)) * Jᵀ := by
            have hc : (1 - A) * (1 + A) = (1 + A) * (1 - A) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
                Matrix.mul_one, Matrix.one_mul]
              abel
            rw [hc]
      _ = (J * (1 + A)) * ((1 - A) * Jᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hJL, hJtR, Matrix.mul_one]
  have hU2 : (J * (1 - A))ᵀ * (J * (1 - A)) = 1 := by
    calc
      (J * (1 - A))ᵀ * (J * (1 - A))
          = ((1 + A) * Jᵀ) * (J * (1 - A)) := by
            simp [transpose_mul, transpose_one, hA_skew, sub_eq_add_neg]
      _ = ((1 + A) * Jᵀ) * ((1 - A) * J) := by rw [h1A_comm]
      _ = (1 + A) * (Jᵀ * (1 - A)) * J := by simp only [Matrix.mul_assoc]
      _ = (1 + A) * J := by rw [hJtL, Matrix.mul_one]
      _ = 1 := hJR
  have hσJ : sigmaX n * J = J * sigmaX n := by
    have hσ1A : sigmaX n * (1 + A) = (1 + A) * sigmaX n := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hAσ]
    calc
      sigmaX n * J = J * (1 + A) * sigmaX n * J := by rw [hJL, Matrix.one_mul]
      _ = J * (sigmaX n * (1 + A)) * J := by
            rw [Matrix.mul_assoc J (1 + A), ← hσ1A]
      _ = J * sigmaX n * ((1 + A) * J) := by simp only [Matrix.mul_assoc]
      _ = J * sigmaX n := by rw [hJR, Matrix.mul_one]
  have hUσ : sigmaX n * (J * (1 - A)) = (J * (1 - A)) * sigmaX n := by
    have hσsub : sigmaX n * (1 - A) = (1 - A) * sigmaX n := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hAσ]
    calc
      sigmaX n * (J * (1 - A)) = (sigmaX n * J) * (1 - A) := by simp only [Matrix.mul_assoc]
      _ = J * (sigmaX n * (1 - A)) := by rw [hσJ]; simp only [Matrix.mul_assoc]
      _ = (J * (1 - A)) * sigmaX n := by rw [hσsub]; simp only [Matrix.mul_assoc]
  exact isHfbProjector_conj_orthogonal hU1 hU2 hUσ hR

/-- Explicit Thouless-parameterized HFB projector `[[V Vᵀ, Z U²], [-(Z U²), U²]]`
with `V = Z U` (`ρ = Z U² Zᵀ = 1 - U²`, `κ = Z U²`) built directly from a skew-symmetric
Thouless matrix `Zᵀ = -Z` and `U = (1 + Zᵀ Z)^{-1/2}`. -/
def thoulessProjector {n : ℕ} (Z U : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  fromBlocks (1 - U * U) (Z * (U * U)) (-(Z * (U * U))) (U * U)

/-- **Thouless Chart Theorem**: Any skew-symmetric Thouless matrix `Z` (`Zᵀ = -Z`) paired with
`U` satisfying `Uᵀ = U`, `U * U * (1 + Zᵀ * Z) = 1`, and `Z * (U * U) = (U * U) * Z` yields a
valid point on `SO(2n)/U(n)`. -/
theorem isHfbProjector_thouless {n : ℕ} (Z U : Matrix (Fin n) (Fin n) R)
    (hZ_skew : Zᵀ = -Z) (hU_symm : Uᵀ = U)
    (hU_inv : U * U * (1 + Zᵀ * Z) = 1)
    (hZU_comm : Z * (U * U) = (U * U) * Z) :
    IsHfbProjector (thoulessProjector Z U) := by
  let U2 := U * U
  have hU2_symm : U2ᵀ = U2 := by simp [U2, transpose_mul, hU_symm]
  have hZZU2 : -(Z * Z) * U2 = 1 - U2 := by
    have h1 : (1 - Z * Z) * U2 = 1 := by
      have hsq : U2 * (1 - Z * Z) = 1 := by
        simpa [U2, hZ_skew, Matrix.neg_mul, sub_eq_add_neg] using hU_inv
      -- Use commutativity of U2 with Z: (1 - Z*Z)*U2 = U2 - Z*(Z*U2) = U2 - U2*(Z*Z) = U2*(1 - Z*Z)
      calc
        (1 - Z * Z) * U2 = U2 - Z * (Z * U2) := by
          simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = U2 - Z * (U2 * Z) := by rw [hZU_comm]
        _ = U2 - (Z * U2) * Z := by simp only [Matrix.mul_assoc]
        _ = U2 - (U2 * Z) * Z := by rw [hZU_comm]
        _ = U2 * (1 - Z * Z) := by
          simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
        _ = 1 := hsq
    calc
      -(Z * Z) * U2 = (1 - Z * Z) * U2 - U2 := by
        simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.neg_mul]
        abel
      _ = 1 - U2 := by rw [h1]
  have hκ_skew : (Z * U2)ᵀ = -(Z * U2) := by
    simp only [transpose_mul, hU2_symm, hZ_skew, Matrix.mul_neg]
    rw [← hZU_comm]
  have h_idem_diag : (1 - U2) * (1 - U2) - (Z * U2) * (Z * U2) = 1 - U2 := by
    have hZ_U2_Z : (Z * U2) * (Z * U2) = (Z * Z * U2) * U2 := by
      calc
        (Z * U2) * (Z * U2) = Z * (U2 * Z) * U2 := by simp only [Matrix.mul_assoc]
        _ = Z * (Z * U2) * U2 := by rw [← hZU_comm]
        _ = (Z * Z * U2) * U2 := by simp only [Matrix.mul_assoc]
    calc
      (1 - U2) * (1 - U2) - (Z * U2) * (Z * U2)
          = (1 - U2) * (1 - U2) - (-(1 - U2)) * U2 := by
            rw [hZ_U2_Z]
            have hzz : Z * Z * U2 = -(1 - U2) := by
              have hneg := congr_arg Neg.neg hZZU2
              simpa [Matrix.neg_mul] using hneg
            rw [hzz]
      _ = (1 - U2) * ((1 - U2) + U2) := by
            simp only [Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_add,
              Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      _ = 1 - U2 := by
            have hsum : (1 - U2) + U2 = 1 := sub_add_cancel _ _
            rw [hsum, Matrix.mul_one]
  have h_comm : (1 - U2) * (Z * U2) = (Z * U2) * (1 - U2) := by
    calc
      (1 - U2) * (Z * U2) = Z * U2 - U2 * (Z * U2) := by
        rw [Matrix.sub_mul, Matrix.one_mul]
      _ = Z * U2 - (U2 * Z) * U2 := by simp only [Matrix.mul_assoc]
      _ = Z * U2 - (Z * U2) * U2 := by rw [← hZU_comm]
      _ = (Z * U2) * (1 - U2) := by rw [Matrix.mul_sub, Matrix.mul_one]
  have hP := hfbProjector_fromBlocks (1 - U2) (Z * U2) (by simp [hU2_symm]) hκ_skew h_idem_diag h_comm
  simpa [thoulessProjector, U2] using hP

/-! ## 5. Cranked Routhian (`H - ω Jₓ`) and Coriolis Pair Alignment -/

/-- Doubled Nambu angular-momentum cranking operator `[[Jₓ, 0], [0, -Jₓ]]` for real symmetric `Jₓ`. -/
def crankingOp {n : ℕ} (Jx : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  fromBlocks Jx 0 0 (-Jx)

/-- Any real symmetric angular-momentum operator `Jₓᵀ = Jₓ` embeds as a generalized HFB
generator (`IsHfbHamiltonian`). -/
theorem isHfbHamiltonian_crankingOp {n : ℕ} (Jx : Matrix (Fin n) (Fin n) R)
    (hJx : Jxᵀ = Jx) : IsHfbHamiltonian (crankingOp Jx) := by
  simpa [crankingOp] using hfbHamiltonian_fromBlocks Jx (0 : Matrix (Fin n) (Fin n) R) hJx (by simp)

/-- Generalized Cranked Routhian `H^ω := H - ω • crankingOp Jₓ`. -/
def routhian {n : ℕ}
    (H_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
    (Jx : Matrix (Fin n) (Fin n) R) (ω : R) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  H_mat - ω • crankingOp Jx

/-- Adding the cranking field `-ω Jₓ` preserves `IsHfbHamiltonian` (`(H^ω)ᵀ = H^ω` and
`Σₓ H^ω Σₓ = -H^ω`). -/
theorem isHfbHamiltonian_routhian {n : ℕ}
    {H_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R}
    (hH : IsHfbHamiltonian H_mat)
    (Jx : Matrix (Fin n) (Fin n) R) (hJx : Jxᵀ = Jx) (ω : R) :
    IsHfbHamiltonian (routhian H_mat Jx ω) where
  symm := by
    have hc := (isHfbHamiltonian_crankingOp Jx hJx).symm
    simp only [routhian, transpose_sub, transpose_smul, hH.symm, hc]
  ph_odd := by
    have hc := (isHfbHamiltonian_crankingOp Jx hJx).ph_odd
    calc
      sigmaX n * (H_mat - ω • crankingOp Jx) * sigmaX n
          = sigmaX n * H_mat * sigmaX n - ω • (sigmaX n * crankingOp Jx * sigmaX n) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = -H_mat - ω • (-crankingOp Jx) := by rw [hH.ph_odd, hc]
      _ = -(H_mat - ω • crankingOp Jx) := by
            simp only [smul_neg, sub_neg_eq_add, neg_sub]
            abel

/-- Linearity of the Routhian tangent gradient: `[H - ω Jₓ, R] = [H, R] - ω [Jₓ, R]`. -/
theorem routhian_gradient_decomp {n : ℕ}
    (H_mat R_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
    (Jx : Matrix (Fin n) (Fin n) R) (ω : R) :
    hfbGradient (routhian H_mat Jx ω) R_mat =
      hfbGradient H_mat R_mat - ω • hfbGradient (crankingOp Jx) R_mat := by
  simp only [routhian, hfbGradient, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  abel

/-- The Cranked Routhian Riemannian gradient `[H^ω, R]` stays skew-symmetric and commutes with
`Σₓ`, so geodesic Cayley steps remain inside `SO(2n)/U(n)` at every cranking frequency `ω`. -/
theorem routhian_gradient_skew_and_comm {n : ℕ}
    {H_mat R_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R}
    (hH : IsHfbHamiltonian H_mat) (hR : IsHfbProjector R_mat)
    (Jx : Matrix (Fin n) (Fin n) R) (hJx : Jxᵀ = Jx) (ω : R) :
    (hfbGradient (routhian H_mat Jx ω) R_mat)ᵀ = -(hfbGradient (routhian H_mat Jx ω) R_mat) ∧
      sigmaX n * hfbGradient (routhian H_mat Jx ω) R_mat * sigmaX n =
        hfbGradient (routhian H_mat Jx ω) R_mat :=
  ⟨hfbGradient_skew (isHfbHamiltonian_routhian hH Jx hJx ω) hR,
    hfbGradient_comm_sigmaX (isHfbHamiltonian_routhian hH Jx hJx ω) hR⟩

/-- Trace-pairing identity between any generator `H_mat` and a Grassmannian tangent vector
`X * R_mat - R_mat * X`. -/
theorem trace_mul_commutator {n : ℕ}
    (H_mat R_mat X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix.trace (H_mat * (X * R_mat - R_mat * X)) =
      Matrix.trace (-(hfbGradient H_mat R_mat) * X) := by
  have h1 : Matrix.trace (H_mat * (X * R_mat)) = Matrix.trace ((R_mat * H_mat) * X) := by
    calc
      Matrix.trace (H_mat * (X * R_mat))
          = Matrix.trace ((H_mat * X) * R_mat) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (R_mat * (H_mat * X)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((R_mat * H_mat) * X) := by simp only [Matrix.mul_assoc]
  calc
    Matrix.trace (H_mat * (X * R_mat - R_mat * X))
        = Matrix.trace (H_mat * (X * R_mat) - (H_mat * R_mat) * X) := by
          simp only [Matrix.mul_sub, Matrix.mul_assoc]
    _ = Matrix.trace (H_mat * (X * R_mat)) - Matrix.trace ((H_mat * R_mat) * X) := by
          rw [Matrix.trace_sub]
    _ = Matrix.trace ((R_mat * H_mat) * X) - Matrix.trace ((H_mat * R_mat) * X) := by
          rw [h1]
    _ = Matrix.trace ((R_mat * H_mat) * X - (H_mat * R_mat) * X) := by
          rw [← Matrix.trace_sub]
    _ = Matrix.trace (-(hfbGradient H_mat R_mat) * X) := by
          congr 1
          simp only [hfbGradient, Matrix.neg_mul, Matrix.sub_mul]
          abel

/-- At any stationary point `[H_mat, R_mat] = 0`, the first variation `Tr(H_mat * [X, R_mat])`
vanishes for all tangent directions `X`. -/
theorem trace_mul_commutator_eq_zero_of_comm {n : ℕ}
    {H_mat R_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R}
    (hstat : hfbGradient H_mat R_mat = 0)
    (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix.trace (H_mat * (X * R_mat - R_mat * X)) = 0 := by
  rw [trace_mul_commutator, hstat, neg_zero, Matrix.zero_mul, Matrix.trace_zero]

end Matrices

/-- Constructive vacuum projector `[[0, 0], [0, 1]]` inhabiting `IsHfbProjector`. -/
theorem isHfbProjector_vacuum {R : Type*} [CommRing R] (n : ℕ) :
    IsHfbProjector (fromBlocks (0 : Matrix (Fin n) (Fin n) R) 0 0 1) := by
  simpa using hfbProjector_fromBlocks (0 : Matrix (Fin n) (Fin n) R) 0
    (by simp) (by simp) (by simp) (by simp)

/-- Constructive Nambu dipole Hamiltonian `[[1, 0], [0, -1]]` inhabiting `IsHfbHamiltonian`. -/
theorem isHfbHamiltonian_diag {R : Type*} [CommRing R] (n : ℕ) :
    IsHfbHamiltonian (fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0 0 (-1)) := by
  simpa using hfbHamiltonian_fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0
    (by simp) (by simp)

section CrankedHellmannFeynman

/-- Fixed-state Routhian expectation `ω ↦ Tr(routhian H Jx ω * R)` has exact slope
`-Tr(crankingOp Jx * R)` (`dE'/dω = -⟨Jₓ⟩`). -/
theorem hasDerivAt_routhian_fixed_state {n : ℕ}
    (H_mat R_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (Jx : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) :
    HasDerivAt (fun t : ℝ => Matrix.trace (routhian H_mat Jx t * R_mat))
      (-Matrix.trace (crankingOp Jx * R_mat)) ω := by
  have hfun : (fun t : ℝ => Matrix.trace (routhian H_mat Jx t * R_mat)) =
      (fun t : ℝ => Matrix.trace (H_mat * R_mat) - t * Matrix.trace (crankingOp Jx * R_mat)) := by
    ext t
    simp only [routhian, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul]
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ => Matrix.trace (H_mat * R_mat) - t * Matrix.trace (crankingOp Jx * R_mat))
      (0 - 1 * Matrix.trace (crankingOp Jx * R_mat)) ω :=
    (hasDerivAt_const ω _).sub ((hasDerivAt_id ω).mul_const _)
  simpa using hd

/-- **Cranked Routhian Hellmann–Feynman Stationarity Theorem**: Along any differentiable curve
`R_curve : ℝ → SO(2n)/U(n)` whose derivative at `ω` is a Grassmannian tangent vector
`X * R_curve ω - R_curve ω * X` at a stationary point `hfbGradient (routhian H Jx ω) (R_curve ω) = 0`,
the total frequency derivative is `d/dω Tr(H^ω R(ω)) = -Tr(crankingOp Jx * R(ω))`. -/
theorem hasDerivAt_routhian_stationary_curve {n : ℕ}
    (H_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (Jx : Matrix (Fin n) (Fin n) ℝ)
    (R_curve : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (ω : ℝ)
    (hR' : ∀ i j, HasDerivAt (fun t => R_curve t i j) ((X * R_curve ω - R_curve ω * X) i j) ω)
    (hstat : hfbGradient (routhian H_mat Jx ω) (R_curve ω) = 0) :
    HasDerivAt (fun t : ℝ => Matrix.trace (routhian H_mat Jx t * R_curve t))
      (-Matrix.trace (crankingOp Jx * R_curve ω)) ω := by
  have htrace_eq (t : ℝ) :
      Matrix.trace (routhian H_mat Jx t * R_curve t) =
        ∑ i : Fin n ⊕ Fin n, ∑ j : Fin n ⊕ Fin n, routhian H_mat Jx t i j * R_curve t j i := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hterm (i j : Fin n ⊕ Fin n) :
      HasDerivAt (fun t : ℝ => routhian H_mat Jx t i j * R_curve t j i)
        ((-crankingOp Jx i j) * R_curve ω j i +
          routhian H_mat Jx ω i j * (X * R_curve ω - R_curve ω * X) j i) ω := by
    have hH : HasDerivAt (fun t : ℝ => routhian H_mat Jx t i j) (-crankingOp Jx i j) ω := by
      have h0 : (fun t : ℝ => routhian H_mat Jx t i j) =
          (fun t : ℝ => H_mat i j - t * crankingOp Jx i j) := by
        ext t
        simp [routhian, smul_eq_mul]
      rw [h0]
      simpa using (hasDerivAt_const ω (H_mat i j)).fun_sub ((hasDerivAt_id ω).mul_const (crankingOp Jx i j))
    exact hH.mul (hR' j i)
  have hsum :
      HasDerivAt
        (fun t : ℝ => ∑ i : Fin n ⊕ Fin n, ∑ j : Fin n ⊕ Fin n,
          routhian H_mat Jx t i j * R_curve t j i)
        (∑ i : Fin n ⊕ Fin n, ∑ j : Fin n ⊕ Fin n,
          ((-crankingOp Jx i j) * R_curve ω j i +
            routhian H_mat Jx ω i j * (X * R_curve ω - R_curve ω * X) j i)) ω := by
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hterm i j
  have hfun_eq :
      (fun t : ℝ => Matrix.trace (routhian H_mat Jx t * R_curve t)) =
        (fun t : ℝ => ∑ i : Fin n ⊕ Fin n, ∑ j : Fin n ⊕ Fin n,
          routhian H_mat Jx t i j * R_curve t j i) :=
    funext htrace_eq
  rw [hfun_eq]
  have hzero :
      (∑ i : Fin n ⊕ Fin n, ∑ j : Fin n ⊕ Fin n,
        routhian H_mat Jx ω i j * (X * R_curve ω - R_curve ω * X) j i) = 0 := by
    have htr :
        (∑ i : Fin n ⊕ Fin n, ∑ j : Fin n ⊕ Fin n,
          routhian H_mat Jx ω i j * (X * R_curve ω - R_curve ω * X) j i) =
          Matrix.trace (routhian H_mat Jx ω * (X * R_curve ω - R_curve ω * X)) := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [htr, trace_mul_commutator_eq_zero_of_comm hstat X]
  have hderiv_val :
      (∑ i : Fin n ⊕ Fin n, ∑ j : Fin n ⊕ Fin n,
        ((-crankingOp Jx i j) * R_curve ω j i +
          routhian H_mat Jx ω i j * (X * R_curve ω - R_curve ω * X) j i)) =
        -Matrix.trace (crankingOp Jx * R_curve ω) := by
    simp only [Finset.sum_add_distrib, hzero, add_zero, neg_mul, Finset.sum_neg_distrib]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [hderiv_val] at hsum
  exact hsum

end CrankedHellmannFeynman

end InfoGeometry.Physics.HfbOrthogonalGrassmannian

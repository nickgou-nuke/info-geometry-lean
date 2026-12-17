/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Kinetic Energy Functionals, Clifford Linearization, and Spin-Orbit Structure in Nuclear KS-DFT

This module formalizes core algebraic identities of Kohn–Sham kinetic energy densities and
Pauli/Dirac spin-orbit linearization without vacuous global-commutativity assumptions:

1. **Madelung–von Weizsäcker & Gauge-Invariant Kinetic Defect (`MadelungWeizsacker`):**
   - `weizsacker_madelung_orbital_identity`: `(τ * ρ - j²) = (dr)² * r²`.
   - `skyrme_kinetic_current_gauge_invariance`: Dobaczewski–Dudek local gauge invariance of
     `τ * ρ - j²`.

2. **Cauchy–Schwarz / Pauli Kinetic Energy Defect (`PauliDefect`):**
   - `kohn_sham_cauchy_schwarz_pauli_defect` and `three_orbital_pauli_defect` over `[CommRing R]`.
   - Non-negativity over `ℝ`: `kohn_sham_pauli_defect_nonneg` and `three_orbital_pauli_defect_nonneg`.

3. **Dirac–Clifford Linearization of the 3D Laplacian (`DiracLaplacian`):**
   - `dirac_clifford_laplacian_square` using strictly pairwise commutation between momenta `pᵢ`
     and Clifford generators `αⱼ` (never global commutativity of `A`).

4. **Noncommutative Pauli Spin-Orbit Unification & Characteristic-0 Witness (`PauliSpinOrbit`):**
   - `PauliBasis A`: 3D Pauli/Clifford generators `(σ₁, σ₂, σ₃)` in an associative ring.
   - `pauli_dot_product_noncomm`: `(σ · p)(σ · q) = p · q + ∑_{i<j} σᵢ σⱼ (pᵢ qⱼ - pⱼ qᵢ)`,
     retaining the antisymmetric spin-orbit curl term without assuming `pᵢ` commutes with `qⱼ`.
   - `pauli_dot_product_orthogonal`: orthogonal 2D specialization for commuting `p₁, p₂`.
   - `pauliBasisComplexMat : PauliBasis (Matrix (Fin 2) (Fin 2) ℂ)`: concrete witness over `ℂ`
     establishing non-vacuity of `PauliBasis`.

5. **1-RDM Idempotency & Tracial Kinetic Factorization (`TracialKineticFactorization`):**
   - `kinetic_energy_manifest_square`: `D * R * D = (D * R) * star (D * R)` for pure self-adjoint
     projectors `R² = R, R* = R` and `D* = D`.
   - `kinetic_commutator_stationary`: `[R, D * R * D] = 0` when `[R, D] = 0`.
-/

namespace InfoGeometry.Nuclear.NuclearDFTKineticFunctional

-- ============================================================================
-- Section 1: Madelung–von Weizsäcker & Gauge-Invariant Kinetic Defect
-- ============================================================================

section MadelungWeizsacker

variable {R : Type*} [CommRing R]

/-- Madelung single-orbital identity: for `ψ = r * exp(i S)`, `ρ = r^2`, `j = r^2 * dS`,
and `τ = dr^2 + r^2 * dS^2`, we have `τ * ρ - j^2 = dr^2 * r^2`. -/
theorem weizsacker_madelung_orbital_identity (r dr dS : R) :
    ((dr) ^ 2 + r ^ 2 * (dS) ^ 2) * (r ^ 2) - (r ^ 2 * dS) ^ 2 = (dr) ^ 2 * (r ^ 2) := by
  ring

/-- Von Weizsäcker Fisher-information density identity `4 * ((∇ √ρ)² * ρ) = (∇ ρ)²`
for `ρ = r²` and `∇ ρ = 2 * r * dr`. -/
theorem weizsacker_density_gradient_sq (r dr : R) :
    4 * ((dr) ^ 2 * (r ^ 2)) = (2 * r * dr) ^ 2 := by
  ring

/-- Dobaczewski–Dudek local gauge invariance of the Skyrme kinetic-current defect `τ * ρ - j^2`. -/
theorem skyrme_kinetic_current_gauge_invariance (tau j rho theta_grad : R) :
    (tau + 2 * j * theta_grad + rho * theta_grad ^ 2) * rho - (j + rho * theta_grad) ^ 2 =
      tau * rho - j ^ 2 := by
  ring

end MadelungWeizsacker

-- ============================================================================
-- Section 2: Cauchy–Schwarz Bounds and the Pauli Kinetic Defect
-- ============================================================================

section PauliDefect

variable {R : Type*} [CommRing R]

/-- Two-orbital algebraic Cauchy–Schwarz identity for the Pauli kinetic defect. -/
theorem kohn_sham_cauchy_schwarz_pauli_defect
    (r₁ dr₁ r₂ dr₂ : R) :
    (r₁ ^ 2 + r₂ ^ 2) * (dr₁ ^ 2 + dr₂ ^ 2) - (r₁ * dr₁ + r₂ * dr₂) ^ 2 =
      (r₁ * dr₂ - r₂ * dr₁) ^ 2 := by
  ring

/-- Three-orbital algebraic Cauchy–Schwarz identity for the Pauli kinetic defect. -/
theorem three_orbital_pauli_defect
    (r₁ dr₁ r₂ dr₂ r₃ dr₃ : R) :
    (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2) * (dr₁ ^ 2 + dr₂ ^ 2 + dr₃ ^ 2) -
        (r₁ * dr₁ + r₂ * dr₂ + r₃ * dr₃) ^ 2 =
      (r₁ * dr₂ - r₂ * dr₁) ^ 2 + (r₁ * dr₃ - r₃ * dr₁) ^ 2 + (r₂ * dr₃ - r₃ * dr₂) ^ 2 := by
  ring

/-- Non-negativity of the two-orbital Pauli kinetic defect over `ℝ`. -/
theorem kohn_sham_pauli_defect_nonneg (r₁ dr₁ r₂ dr₂ : ℝ) :
    0 ≤ (r₁ ^ 2 + r₂ ^ 2) * (dr₁ ^ 2 + dr₂ ^ 2) - (r₁ * dr₁ + r₂ * dr₂) ^ 2 := by
  rw [kohn_sham_cauchy_schwarz_pauli_defect]
  exact sq_nonneg _

/-- Non-negativity of the three-orbital Pauli kinetic defect over `ℝ`. -/
theorem three_orbital_pauli_defect_nonneg (r₁ dr₁ r₂ dr₂ r₃ dr₃ : ℝ) :
    0 ≤ (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2) * (dr₁ ^ 2 + dr₂ ^ 2 + dr₃ ^ 2) -
      (r₁ * dr₁ + r₂ * dr₂ + r₃ * dr₃) ^ 2 := by
  rw [three_orbital_pauli_defect]
  positivity

end PauliDefect

-- ============================================================================
-- Section 3: Clifford Linearization of the 3D Laplacian
-- ============================================================================

section DiracLaplacian

variable {A : Type*} [Ring A]

/-- Dirac–Clifford linearization `(α₁ p₁ + α₂ p₂ + α₃ p₃)² = p₁² + p₂² + p₃²`
under pairwise commutation of momenta `(p₁, p₂, p₃)` with Clifford generators `(α₁, α₂, α₃)`
and among themselves, leaving `(α₁, α₂, α₃)` noncommuting. -/
theorem dirac_clifford_laplacian_square
    (α₁ α₂ α₃ p₁ p₂ p₃ : A)
    (hα₁_sq : α₁ * α₁ = 1)
    (hα₂_sq : α₂ * α₂ = 1)
    (hα₃_sq : α₃ * α₃ = 1)
    (h12 : α₁ * α₂ + α₂ * α₁ = 0)
    (h13 : α₁ * α₃ + α₃ * α₁ = 0)
    (h23 : α₂ * α₃ + α₃ * α₂ = 0)
    (hp₁α₁ : p₁ * α₁ = α₁ * p₁) (hp₁α₂ : p₁ * α₂ = α₂ * p₁) (hp₁α₃ : p₁ * α₃ = α₃ * p₁)
    (hp₂α₁ : p₂ * α₁ = α₁ * p₂) (hp₂α₂ : p₂ * α₂ = α₂ * p₂) (hp₂α₃ : p₂ * α₃ = α₃ * p₂)
    (hp₃α₁ : p₃ * α₁ = α₁ * p₃) (hp₃α₂ : p₃ * α₂ = α₂ * p₃) (hp₃α₃ : p₃ * α₃ = α₃ * p₃)
    (hp₁₂ : p₂ * p₁ = p₁ * p₂) (hp₁₃ : p₃ * p₁ = p₁ * p₃) (hp₂₃ : p₃ * p₂ = p₂ * p₃) :
    (α₁ * p₁ + α₂ * p₂ + α₃ * p₃) * (α₁ * p₁ + α₂ * p₂ + α₃ * p₃) =
      p₁ * p₁ + p₂ * p₂ + p₃ * p₃ := by
  have hA1 : α₁ * p₁ * (α₁ * p₁) = p₁ * p₁ := by
    calc α₁ * p₁ * (α₁ * p₁)
        = α₁ * (p₁ * α₁) * p₁ := by noncomm_ring
      _ = α₁ * (α₁ * p₁) * p₁ := by rw [hp₁α₁]
      _ = (α₁ * α₁) * (p₁ * p₁) := by noncomm_ring
      _ = p₁ * p₁ := by rw [hα₁_sq, one_mul]
  have hA2 : α₂ * p₂ * (α₂ * p₂) = p₂ * p₂ := by
    calc α₂ * p₂ * (α₂ * p₂)
        = α₂ * (p₂ * α₂) * p₂ := by noncomm_ring
      _ = α₂ * (α₂ * p₂) * p₂ := by rw [hp₂α₂]
      _ = (α₂ * α₂) * (p₂ * p₂) := by noncomm_ring
      _ = p₂ * p₂ := by rw [hα₂_sq, one_mul]
  have hA3 : α₃ * p₃ * (α₃ * p₃) = p₃ * p₃ := by
    calc α₃ * p₃ * (α₃ * p₃)
        = α₃ * (p₃ * α₃) * p₃ := by noncomm_ring
      _ = α₃ * (α₃ * p₃) * p₃ := by rw [hp₃α₃]
      _ = (α₃ * α₃) * (p₃ * p₃) := by noncomm_ring
      _ = p₃ * p₃ := by rw [hα₃_sq, one_mul]
  have hX12 : α₁ * p₁ * (α₂ * p₂) + α₂ * p₂ * (α₁ * p₁) = 0 := by
    calc α₁ * p₁ * (α₂ * p₂) + α₂ * p₂ * (α₁ * p₁)
        = α₁ * (p₁ * α₂) * p₂ + α₂ * (p₂ * α₁) * p₁ := by noncomm_ring
      _ = α₁ * (α₂ * p₁) * p₂ + α₂ * (α₁ * p₂) * p₁ := by rw [hp₁α₂, hp₂α₁]
      _ = (α₁ * α₂) * (p₁ * p₂) + (α₂ * α₁) * (p₂ * p₁) := by noncomm_ring
      _ = (α₁ * α₂ + α₂ * α₁) * (p₁ * p₂) := by rw [hp₁₂]; noncomm_ring
      _ = 0 := by rw [h12, zero_mul]
  have hX13 : α₁ * p₁ * (α₃ * p₃) + α₃ * p₃ * (α₁ * p₁) = 0 := by
    calc α₁ * p₁ * (α₃ * p₃) + α₃ * p₃ * (α₁ * p₁)
        = α₁ * (p₁ * α₃) * p₃ + α₃ * (p₃ * α₁) * p₁ := by noncomm_ring
      _ = α₁ * (α₃ * p₁) * p₃ + α₃ * (α₁ * p₃) * p₁ := by rw [hp₁α₃, hp₃α₁]
      _ = (α₁ * α₃) * (p₁ * p₃) + (α₃ * α₁) * (p₃ * p₁) := by noncomm_ring
      _ = (α₁ * α₃ + α₃ * α₁) * (p₁ * p₃) := by rw [hp₁₃]; noncomm_ring
      _ = 0 := by rw [h13, zero_mul]
  have hX23 : α₂ * p₂ * (α₃ * p₃) + α₃ * p₃ * (α₂ * p₂) = 0 := by
    calc α₂ * p₂ * (α₃ * p₃) + α₃ * p₃ * (α₂ * p₂)
        = α₂ * (p₂ * α₃) * p₃ + α₃ * (p₃ * α₂) * p₂ := by noncomm_ring
      _ = α₂ * (α₃ * p₂) * p₃ + α₃ * (α₂ * p₃) * p₂ := by rw [hp₂α₃, hp₃α₂]
      _ = (α₂ * α₃) * (p₂ * p₃) + (α₃ * α₂) * (p₃ * p₂) := by noncomm_ring
      _ = (α₂ * α₃ + α₃ * α₂) * (p₂ * p₃) := by rw [hp₂₃]; noncomm_ring
      _ = 0 := by rw [h23, zero_mul]
  calc (α₁ * p₁ + α₂ * p₂ + α₃ * p₃) * (α₁ * p₁ + α₂ * p₂ + α₃ * p₃)
      = α₁ * p₁ * (α₁ * p₁) + α₂ * p₂ * (α₂ * p₂) + α₃ * p₃ * (α₃ * p₃) +
          (α₁ * p₁ * (α₂ * p₂) + α₂ * p₂ * (α₁ * p₁)) +
          (α₁ * p₁ * (α₃ * p₃) + α₃ * p₃ * (α₁ * p₁)) +
          (α₂ * p₂ * (α₃ * p₃) + α₃ * p₃ * (α₂ * p₂)) := by noncomm_ring
    _ = p₁ * p₁ + p₂ * p₂ + p₃ * p₃ + 0 + 0 + 0 := by
        rw [hA1, hA2, hA3, hX12, hX13, hX23]
    _ = p₁ * p₁ + p₂ * p₂ + p₃ * p₃ := by abel

end DiracLaplacian

-- ============================================================================
-- Section 4: Noncommutative Pauli Spin-Orbit Unification & Concrete Witness
-- ============================================================================

section PauliSpinOrbit

/-- Pauli/Clifford 3D generators `(σ₁, σ₂, σ₃)` in an associative ring `A`. -/
structure PauliBasis (A : Type*) [Ring A] where
  σ₁ : A
  σ₂ : A
  σ₃ : A
  sq₁ : σ₁ * σ₁ = 1
  sq₂ : σ₂ * σ₂ = 1
  sq₃ : σ₃ * σ₃ = 1
  anticomm12 : σ₁ * σ₂ + σ₂ * σ₁ = 0
  anticomm13 : σ₁ * σ₃ + σ₃ * σ₁ = 0
  anticomm23 : σ₂ * σ₃ + σ₃ * σ₂ = 0

/-- Full noncommutative Pauli spin-orbit identity `(σ · p)(σ · q)`:
without assuming that `pᵢ` commutes with `qⱼ`, the product decomposes cleanly into the
scalar dot product `p · q` plus the antisymmetric spin-orbit curl terms
`σᵢ σⱼ (pᵢ qⱼ - pⱼ qᵢ)`. -/
theorem pauli_dot_product_noncomm {A : Type*} [Ring A]
    (P : PauliBasis A) (p₁ p₂ p₃ q₁ q₂ q₃ : A)
    (hp₁σ₁ : p₁ * P.σ₁ = P.σ₁ * p₁) (hp₁σ₂ : p₁ * P.σ₂ = P.σ₂ * p₁) (hp₁σ₃ : p₁ * P.σ₃ = P.σ₃ * p₁)
    (hp₂σ₁ : p₂ * P.σ₁ = P.σ₁ * p₂) (hp₂σ₂ : p₂ * P.σ₂ = P.σ₂ * p₂) (hp₂σ₃ : p₂ * P.σ₃ = P.σ₃ * p₂)
    (hp₃σ₁ : p₃ * P.σ₁ = P.σ₁ * p₃) (hp₃σ₂ : p₃ * P.σ₂ = P.σ₂ * p₃) (hp₃σ₃ : p₃ * P.σ₃ = P.σ₃ * p₃) :
    (P.σ₁ * p₁ + P.σ₂ * p₂ + P.σ₃ * p₃) * (P.σ₁ * q₁ + P.σ₂ * q₂ + P.σ₃ * q₃) =
      (p₁ * q₁ + p₂ * q₂ + p₃ * q₃) +
        P.σ₁ * P.σ₂ * (p₁ * q₂ - p₂ * q₁) +
        P.σ₁ * P.σ₃ * (p₁ * q₃ - p₃ * q₁) +
        P.σ₂ * P.σ₃ * (p₂ * q₃ - p₃ * q₂) := by
  have h21 : P.σ₂ * P.σ₁ = -(P.σ₁ * P.σ₂) := eq_neg_of_add_eq_zero_right P.anticomm12
  have h31 : P.σ₃ * P.σ₁ = -(P.σ₁ * P.σ₃) := eq_neg_of_add_eq_zero_right P.anticomm13
  have h32 : P.σ₃ * P.σ₂ = -(P.σ₂ * P.σ₃) := eq_neg_of_add_eq_zero_right P.anticomm23
  have hd1 : P.σ₁ * p₁ * (P.σ₁ * q₁) = p₁ * q₁ := by
    calc P.σ₁ * p₁ * (P.σ₁ * q₁)
        = P.σ₁ * (p₁ * P.σ₁) * q₁ := by noncomm_ring
      _ = P.σ₁ * (P.σ₁ * p₁) * q₁ := by rw [hp₁σ₁]
      _ = (P.σ₁ * P.σ₁) * (p₁ * q₁) := by noncomm_ring
      _ = p₁ * q₁ := by rw [P.sq₁, one_mul]
  have hd2 : P.σ₂ * p₂ * (P.σ₂ * q₂) = p₂ * q₂ := by
    calc P.σ₂ * p₂ * (P.σ₂ * q₂)
        = P.σ₂ * (p₂ * P.σ₂) * q₂ := by noncomm_ring
      _ = P.σ₂ * (P.σ₂ * p₂) * q₂ := by rw [hp₂σ₂]
      _ = (P.σ₂ * P.σ₂) * (p₂ * q₂) := by noncomm_ring
      _ = p₂ * q₂ := by rw [P.sq₂, one_mul]
  have hd3 : P.σ₃ * p₃ * (P.σ₃ * q₃) = p₃ * q₃ := by
    calc P.σ₃ * p₃ * (P.σ₃ * q₃)
        = P.σ₃ * (p₃ * P.σ₃) * q₃ := by noncomm_ring
      _ = P.σ₃ * (P.σ₃ * p₃) * q₃ := by rw [hp₃σ₃]
      _ = (P.σ₃ * P.σ₃) * (p₃ * q₃) := by noncomm_ring
      _ = p₃ * q₃ := by rw [P.sq₃, one_mul]
  have hc12 : P.σ₁ * p₁ * (P.σ₂ * q₂) + P.σ₂ * p₂ * (P.σ₁ * q₁) =
      P.σ₁ * P.σ₂ * (p₁ * q₂ - p₂ * q₁) := by
    calc P.σ₁ * p₁ * (P.σ₂ * q₂) + P.σ₂ * p₂ * (P.σ₁ * q₁)
        = P.σ₁ * (p₁ * P.σ₂) * q₂ + P.σ₂ * (p₂ * P.σ₁) * q₁ := by noncomm_ring
      _ = P.σ₁ * (P.σ₂ * p₁) * q₂ + P.σ₂ * (P.σ₁ * p₂) * q₁ := by rw [hp₁σ₂, hp₂σ₁]
      _ = (P.σ₁ * P.σ₂) * (p₁ * q₂) + (P.σ₂ * P.σ₁) * (p₂ * q₁) := by noncomm_ring
      _ = (P.σ₁ * P.σ₂) * (p₁ * q₂) + (-(P.σ₁ * P.σ₂)) * (p₂ * q₁) := by rw [h21]
      _ = P.σ₁ * P.σ₂ * (p₁ * q₂ - p₂ * q₁) := by noncomm_ring
  have hc13 : P.σ₁ * p₁ * (P.σ₃ * q₃) + P.σ₃ * p₃ * (P.σ₁ * q₁) =
      P.σ₁ * P.σ₃ * (p₁ * q₃ - p₃ * q₁) := by
    calc P.σ₁ * p₁ * (P.σ₃ * q₃) + P.σ₃ * p₃ * (P.σ₁ * q₁)
        = P.σ₁ * (p₁ * P.σ₃) * q₃ + P.σ₃ * (p₃ * P.σ₁) * q₁ := by noncomm_ring
      _ = P.σ₁ * (P.σ₃ * p₁) * q₃ + P.σ₃ * (P.σ₁ * p₃) * q₁ := by rw [hp₁σ₃, hp₃σ₁]
      _ = (P.σ₁ * P.σ₃) * (p₁ * q₃) + (P.σ₃ * P.σ₁) * (p₃ * q₁) := by noncomm_ring
      _ = (P.σ₁ * P.σ₃) * (p₁ * q₃) + (-(P.σ₁ * P.σ₃)) * (p₃ * q₁) := by rw [h31]
      _ = P.σ₁ * P.σ₃ * (p₁ * q₃ - p₃ * q₁) := by noncomm_ring
  have hc23 : P.σ₂ * p₂ * (P.σ₃ * q₃) + P.σ₃ * p₃ * (P.σ₂ * q₂) =
      P.σ₂ * P.σ₃ * (p₂ * q₃ - p₃ * q₂) := by
    calc P.σ₂ * p₂ * (P.σ₃ * q₃) + P.σ₃ * p₃ * (P.σ₂ * q₂)
        = P.σ₂ * (p₂ * P.σ₃) * q₃ + P.σ₃ * (p₃ * P.σ₂) * q₂ := by noncomm_ring
      _ = P.σ₂ * (P.σ₃ * p₂) * q₃ + P.σ₃ * (P.σ₂ * p₃) * q₂ := by rw [hp₂σ₃, hp₃σ₂]
      _ = (P.σ₂ * P.σ₃) * (p₂ * q₃) + (P.σ₃ * P.σ₂) * (p₃ * q₂) := by noncomm_ring
      _ = (P.σ₂ * P.σ₃) * (p₂ * q₃) + (-(P.σ₂ * P.σ₃)) * (p₃ * q₂) := by rw [h32]
      _ = P.σ₂ * P.σ₃ * (p₂ * q₃ - p₃ * q₂) := by noncomm_ring
  calc (P.σ₁ * p₁ + P.σ₂ * p₂ + P.σ₃ * p₃) * (P.σ₁ * q₁ + P.σ₂ * q₂ + P.σ₃ * q₃)
      = (P.σ₁ * p₁ * (P.σ₁ * q₁) + P.σ₂ * p₂ * (P.σ₂ * q₂) + P.σ₃ * p₃ * (P.σ₃ * q₃)) +
          (P.σ₁ * p₁ * (P.σ₂ * q₂) + P.σ₂ * p₂ * (P.σ₁ * q₁)) +
          (P.σ₁ * p₁ * (P.σ₃ * q₃) + P.σ₃ * p₃ * (P.σ₁ * q₁)) +
          (P.σ₂ * p₂ * (P.σ₃ * q₃) + P.σ₃ * p₃ * (P.σ₂ * q₂)) := by noncomm_ring
    _ = (p₁ * q₁ + p₂ * q₂ + p₃ * q₃) +
          P.σ₁ * P.σ₂ * (p₁ * q₂ - p₂ * q₁) +
          P.σ₁ * P.σ₃ * (p₁ * q₃ - p₃ * q₁) +
          P.σ₂ * P.σ₃ * (p₂ * q₃ - p₃ * q₂) := by
        rw [hd1, hd2, hd3, hc12, hc13, hc23]

/-- Non-vacuous 2D specialization of `pauli_dot_product_noncomm` when `p₁` and `p₂` commute. -/
theorem pauli_dot_product_orthogonal {A : Type*} [Ring A]
    (P : PauliBasis A) (p₁ p₂ : A)
    (hp₁σ₁ : p₁ * P.σ₁ = P.σ₁ * p₁) (hp₁σ₂ : p₁ * P.σ₂ = P.σ₂ * p₁)
    (hp₂σ₁ : p₂ * P.σ₁ = P.σ₁ * p₂) (hp₂σ₂ : p₂ * P.σ₂ = P.σ₂ * p₂)
    (hp₁₂ : p₁ * p₂ = p₂ * p₁) :
    (P.σ₁ * p₁ + P.σ₂ * p₂) * (P.σ₁ * p₁ + P.σ₂ * p₂) = p₁ * p₁ + p₂ * p₂ := by
  have h1 : P.σ₁ * p₁ * (P.σ₁ * p₁) = p₁ * p₁ := by
    calc P.σ₁ * p₁ * (P.σ₁ * p₁) = P.σ₁ * (p₁ * P.σ₁) * p₁ := by noncomm_ring
      _ = P.σ₁ * (P.σ₁ * p₁) * p₁ := by rw [hp₁σ₁]
      _ = (P.σ₁ * P.σ₁) * (p₁ * p₁) := by noncomm_ring
      _ = p₁ * p₁ := by rw [P.sq₁, one_mul]
  have h2 : P.σ₂ * p₂ * (P.σ₂ * p₂) = p₂ * p₂ := by
    calc P.σ₂ * p₂ * (P.σ₂ * p₂) = P.σ₂ * (p₂ * P.σ₂) * p₂ := by noncomm_ring
      _ = P.σ₂ * (P.σ₂ * p₂) * p₂ := by rw [hp₂σ₂]
      _ = (P.σ₂ * P.σ₂) * (p₂ * p₂) := by noncomm_ring
      _ = p₂ * p₂ := by rw [P.sq₂, one_mul]
  have h12 : P.σ₁ * p₁ * (P.σ₂ * p₂) + P.σ₂ * p₂ * (P.σ₁ * p₁) = 0 := by
    calc P.σ₁ * p₁ * (P.σ₂ * p₂) + P.σ₂ * p₂ * (P.σ₁ * p₁)
        = P.σ₁ * (p₁ * P.σ₂) * p₂ + P.σ₂ * (p₂ * P.σ₁) * p₁ := by noncomm_ring
      _ = P.σ₁ * (P.σ₂ * p₁) * p₂ + P.σ₂ * (P.σ₁ * p₂) * p₁ := by rw [hp₁σ₂, hp₂σ₁]
      _ = (P.σ₁ * P.σ₂) * (p₁ * p₂) + (P.σ₂ * P.σ₁) * (p₂ * p₁) := by noncomm_ring
      _ = (P.σ₁ * P.σ₂ + P.σ₂ * P.σ₁) * (p₁ * p₂) := by rw [← hp₁₂]; noncomm_ring
      _ = 0 := by rw [P.anticomm12, zero_mul]
  calc (P.σ₁ * p₁ + P.σ₂ * p₂) * (P.σ₁ * p₁ + P.σ₂ * p₂)
      = P.σ₁ * p₁ * (P.σ₁ * p₁) + P.σ₂ * p₂ * (P.σ₂ * p₂) +
          (P.σ₁ * p₁ * (P.σ₂ * p₂) + P.σ₂ * p₂ * (P.σ₁ * p₁)) := by noncomm_ring
    _ = p₁ * p₁ + p₂ * p₂ + 0 := by rw [h1, h2, h12]
    _ = p₁ * p₁ + p₂ * p₂ := add_zero _

/-- Concrete characteristic-0 witness `PauliBasis (Matrix (Fin 2) (Fin 2) ℂ)` given by the
standard Pauli matrices, proving non-vacuity of `PauliBasis` and the anticommuting theorems. -/
noncomputable def pauliBasisComplexMat : PauliBasis (Matrix (Fin 2) (Fin 2) ℂ) where
  σ₁ := !![(0 : ℂ), 1; 1, 0]
  σ₂ := !![0, -Complex.I; Complex.I, 0]
  σ₃ := !![(1 : ℂ), 0; 0, -1]
  sq₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  sq₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  sq₃ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  anticomm12 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  anticomm13 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  anticomm23 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- 3D Pauli effective-mass and spin-orbit operator split `(σ · p) * D * (σ · p)`
for a scalar effective-mass weight `D` (e.g. `1 / (2 M*)`) commuting with Pauli matrices `σᵢ`
but without assuming `D` commutes with spatial derivatives `pᵢ`. -/
theorem pauli_effective_mass_spin_orbit_split_3d {A : Type*} [Ring A]
    (P : PauliBasis A) (D p₁ p₂ p₃ : A)
    (hDσ₁ : D * P.σ₁ = P.σ₁ * D) (hDσ₂ : D * P.σ₂ = P.σ₂ * D) (hDσ₃ : D * P.σ₃ = P.σ₃ * D)
    (hp₁σ₁ : p₁ * P.σ₁ = P.σ₁ * p₁) (hp₁σ₂ : p₁ * P.σ₂ = P.σ₂ * p₁) (hp₁σ₃ : p₁ * P.σ₃ = P.σ₃ * p₁)
    (hp₂σ₁ : p₂ * P.σ₁ = P.σ₁ * p₂) (hp₂σ₂ : p₂ * P.σ₂ = P.σ₂ * p₂) (hp₂σ₃ : p₂ * P.σ₃ = P.σ₃ * p₂)
    (hp₃σ₁ : p₃ * P.σ₁ = P.σ₁ * p₃) (hp₃σ₂ : p₃ * P.σ₂ = P.σ₂ * p₃) (hp₃σ₃ : p₃ * P.σ₃ = P.σ₃ * p₃) :
    (P.σ₁ * p₁ + P.σ₂ * p₂ + P.σ₃ * p₃) * D * (P.σ₁ * p₁ + P.σ₂ * p₂ + P.σ₃ * p₃) =
      (p₁ * D * p₁ + p₂ * D * p₂ + p₃ * D * p₃) +
        P.σ₁ * P.σ₂ * (p₁ * D * p₂ - p₂ * D * p₁) +
        P.σ₁ * P.σ₃ * (p₁ * D * p₃ - p₃ * D * p₁) +
        P.σ₂ * P.σ₃ * (p₂ * D * p₃ - p₃ * D * p₂) := by
  have hR : D * (P.σ₁ * p₁ + P.σ₂ * p₂ + P.σ₃ * p₃) =
      P.σ₁ * (D * p₁) + P.σ₂ * (D * p₂) + P.σ₃ * (D * p₃) := by
    calc D * (P.σ₁ * p₁ + P.σ₂ * p₂ + P.σ₃ * p₃)
        = (D * P.σ₁) * p₁ + (D * P.σ₂) * p₂ + (D * P.σ₃) * p₃ := by noncomm_ring
      _ = (P.σ₁ * D) * p₁ + (P.σ₂ * D) * p₂ + (P.σ₃ * D) * p₃ := by rw [hDσ₁, hDσ₂, hDσ₃]
      _ = P.σ₁ * (D * p₁) + P.σ₂ * (D * p₂) + P.σ₃ * (D * p₃) := by noncomm_ring
  calc (P.σ₁ * p₁ + P.σ₂ * p₂ + P.σ₃ * p₃) * D * (P.σ₁ * p₁ + P.σ₂ * p₂ + P.σ₃ * p₃)
      = (P.σ₁ * p₁ + P.σ₂ * p₂ + P.σ₃ * p₃) * (D * (P.σ₁ * p₁ + P.σ₂ * p₂ + P.σ₃ * p₃)) := by
        rw [mul_assoc]
    _ = (P.σ₁ * p₁ + P.σ₂ * p₂ + P.σ₃ * p₃) *
          (P.σ₁ * (D * p₁) + P.σ₂ * (D * p₂) + P.σ₃ * (D * p₃)) := by rw [hR]
    _ = (p₁ * (D * p₁) + p₂ * (D * p₂) + p₃ * (D * p₃)) +
          P.σ₁ * P.σ₂ * (p₁ * (D * p₂) - p₂ * (D * p₁)) +
          P.σ₁ * P.σ₃ * (p₁ * (D * p₃) - p₃ * (D * p₁)) +
          P.σ₂ * P.σ₃ * (p₂ * (D * p₃) - p₃ * (D * p₂)) :=
        pauli_dot_product_noncomm P p₁ p₂ p₃ (D * p₁) (D * p₂) (D * p₃)
          hp₁σ₁ hp₁σ₂ hp₁σ₃ hp₂σ₁ hp₂σ₂ hp₂σ₃ hp₃σ₁ hp₃σ₂ hp₃σ₃
    _ = (p₁ * D * p₁ + p₂ * D * p₂ + p₃ * D * p₃) +
          P.σ₁ * P.σ₂ * (p₁ * D * p₂ - p₂ * D * p₁) +
          P.σ₁ * P.σ₃ * (p₁ * D * p₃ - p₃ * D * p₁) +
          P.σ₂ * P.σ₃ * (p₂ * D * p₃ - p₃ * D * p₂) := by
        simp only [← mul_assoc]

/-- Relativistic resolvent gradient difference sign identity:
`-(D⁻¹ (∇S - ∇V) D⁻¹) = D⁻¹ (∇V - ∇S) D⁻¹`. -/
theorem resolvent_gradient_difference_relation {A : Type*} [Ring A]
    (grad_V grad_S D_inv : A) :
    -(D_inv * (grad_S - grad_V) * D_inv) = D_inv * (grad_V - grad_S) * D_inv := by
  have h : -(grad_S - grad_V) = grad_V - grad_S := by abel
  calc -(D_inv * (grad_S - grad_V) * D_inv)
      = D_inv * (-(grad_S - grad_V)) * D_inv := by noncomm_ring
    _ = D_inv * (grad_V - grad_S) * D_inv := by rw [h]

/-- 1D noncommutative kinetic/spin-orbit commutator split `p * D * p = D * p² + [p, D] * p`. -/
theorem pauli_operator_kinetic_spin_orbit_split {A : Type*} [Ring A] (p_σ D : A) :
    p_σ * D * p_σ = D * (p_σ * p_σ) + (p_σ * D - D * p_σ) * p_σ := by
  noncomm_ring

end PauliSpinOrbit

-- ============================================================================
-- Section 5: Timelike Relativistic 4-Current Positivity
-- ============================================================================

section RelativisticCurrent

variable {R : Type*} [CommRing R]

/-- Single-spinor relativistic 4-current Minkowski norm vanishes on a chiral/null spinor `(u, v)`. -/
theorem relativistic_spinor_null_norm (u v : R) :
    (u ^ 2 + v ^ 2) ^ 2 - ((2 * u * v) ^ 2 + (u ^ 2 - v ^ 2) ^ 2) = 0 := by
  ring

/-- Two-spinor Lagrange identity proving timelike non-negativity of the collective
relativistic 4-current norm `ρ² - |j|² = 4 (u₁ v₂ - u₂ v₁)²`. -/
theorem relativistic_two_spinor_current_positivity (u₁ v₁ u₂ v₂ : R) :
    ((u₁ ^ 2 + v₁ ^ 2) + (u₂ ^ 2 + v₂ ^ 2)) ^ 2 -
        (((2 * u₁ * v₁) + (2 * u₂ * v₂)) ^ 2 + ((u₁ ^ 2 - v₁ ^ 2) + (u₂ ^ 2 - v₂ ^ 2)) ^ 2) =
      4 * (u₁ * v₂ - u₂ * v₁) ^ 2 := by
  ring

/-- Non-negativity of the two-spinor collective Minkowski 4-current norm over `ℝ`. -/
theorem relativistic_two_spinor_current_nonneg (u₁ v₁ u₂ v₂ : ℝ) :
    0 ≤ ((u₁ ^ 2 + v₁ ^ 2) + (u₂ ^ 2 + v₂ ^ 2)) ^ 2 -
      (((2 * u₁ * v₁) + (2 * u₂ * v₂)) ^ 2 + ((u₁ ^ 2 - v₁ ^ 2) + (u₂ ^ 2 - v₂ ^ 2)) ^ 2) := by
  rw [relativistic_two_spinor_current_positivity]
  positivity

end RelativisticCurrent

-- ============================================================================
-- Section 6: 1-RDM Idempotency & Tracial Kinetic Factorization
-- ============================================================================

section TracialKineticFactorization

variable {A : Type*} [Ring A]

/-- On the pure-state locus `R² = R, R* = R` with self-adjoint Dirac operator `D* = D`,
the Kohn–Sham kinetic operator satisfies `D * R * D = (D * R) * star (D * R)`. -/
theorem kinetic_energy_manifest_square [StarRing A]
    (D R : A)
    (hR_idem : R * R = R)
    (hR_self : star R = R)
    (hD_self : star D = D) :
    D * R * D = (D * R) * star (D * R) := by
  symm
  calc (D * R) * star (D * R)
      = (D * R) * (star R * star D) := by rw [star_mul]
    _ = (D * R) * (R * D) := by rw [hR_self, hD_self]
    _ = D * (R * R) * D := by noncomm_ring
    _ = D * R * D := by rw [hR_idem]

/-- Commutator dissipation of the kinetic operator vanishes identically when `[R, D] = 0`. -/
theorem kinetic_commutator_stationary
    (D R : A) (hcomm : R * D = D * R) :
    R * (D * R * D) - (D * R * D) * R = 0 := by
  calc R * (D * R * D) - (D * R * D) * R
      = (R * D) * R * D - D * R * (D * R) := by noncomm_ring
    _ = (D * R) * R * D - D * R * (R * D) := by rw [hcomm]
    _ = D * R * R * D - D * R * R * D := by noncomm_ring
    _ = 0 := sub_self _

end TracialKineticFactorization

end InfoGeometry.Nuclear.NuclearDFTKineticFunctional

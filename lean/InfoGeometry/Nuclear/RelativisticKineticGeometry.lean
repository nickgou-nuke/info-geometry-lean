/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import InfoGeometry.Nuclear.NuclearDFTKineticFunctional

set_option autoImplicit false

/-!
# Relativistic Dirac–Walecka Schur Elimination, Resolvent Variation & Pauli Spin–Orbit Witness

This module builds directly on `InfoGeometry.Nuclear.NuclearDFTKineticFunctional` (`pauliMat1`,
`pauliMat2`, `pauli_effective_mass_spin_orbit_split_3d`, and `relativistic_two_spinor_current_positivity`)
with strictly non-vacuous algebraic identities:

1. **Dirac–Walecka Schur Elimination & Resolvent Leibniz Identity**:
   - `dirac_walecka_lower_component_elim`: from $p_\sigma \psi + (-M^* + V - E)\chi = 0$ and
     $D_{\mathrm{inv}}(M^* + E - V) = 1$, proves $\chi = D_{\mathrm{inv}}(p_\sigma \psi)$.
   - `dirac_walecka_schur_upper_eq`: eliminates $\chi$ from $(M^* + V - E)\psi + p_\sigma \chi = 0$
     to give $(M^* + V - E + p_\sigma D_{\mathrm{inv}} p_\sigma)\psi = 0$.
   - `resolvent_deriv_identity`: proves $d(D^{-1}) = -(D^{-1}\,dD\,D^{-1})$ from
     $dD\,D^{-1} + D\,d(D^{-1}) = 0$.

2. **3D Pauli Effective-Mass & Commutator Spin–Orbit Decomposition + Noncommutativity Witness**:
   - `pauli_3d_commutator_spin_orbit`: specializes `pauli_effective_mass_spin_orbit_split_3d`
     for commuting momenta $[p_a, p_b] = 0$ and noncommuting effective mass $[p_a, D] \neq 0$,
     isolating $\sigma_a \sigma_b ([p_a, D] p_b - [p_b, D] p_a)$.
   - `pauliMat12_noncomm`: proves `pauliMat1 * pauliMat2 ≠ pauliMat2 * pauliMat1`
     directly on the concrete $2\times 2$ complex Pauli matrices from `NuclearDFTKineticFunctional`.
-/

namespace InfoGeometry.Nuclear.RelativisticKineticGeometry

open InfoGeometry.Nuclear.NuclearDFTKineticFunctional

-- ============================================================================
-- Section 1: Dirac–Walecka Schur Elimination & Algebraic Resolvent Variation
-- ============================================================================

section DiracWaleckaSchur

variable {A : Type*} [Ring A]

/-- Eliminating the lower Dirac spinor component `χ` from `p_σ * ψ + (-M_star + V - E) * χ = 0`
using the left resolvent inverse `D_inv * (M_star + E - V) = 1`. -/
theorem dirac_walecka_lower_component_elim
    {p_σ M_star V E D_inv ψ χ : A}
    (h_lower : p_σ * ψ + (-M_star + V - E) * χ = 0)
    (hD_left : D_inv * (M_star + E - V) = 1) :
    χ = D_inv * (p_σ * ψ) := by
  have h_eq : (M_star + E - V) * χ = p_σ * ψ := by
    calc
      (M_star + E - V) * χ = p_σ * ψ - (p_σ * ψ + (-M_star + V - E) * χ) := by noncomm_ring
      _ = p_σ * ψ - 0 := by rw [h_lower]
      _ = p_σ * ψ := sub_zero _
  calc
    χ = 1 * χ := (one_mul χ).symm
    _ = (D_inv * (M_star + E - V)) * χ := by rw [hD_left]
    _ = D_inv * ((M_star + E - V) * χ) := mul_assoc _ _ _
    _ = D_inv * (p_σ * ψ) := by rw [h_eq]

/-- **Dirac–Walecka Schur Upper-Component Equation**:
Eliminating `χ` reduces `(M* + V - E) ψ + p_σ χ = 0` to `(M* + V - E + p_σ D⁻¹ p_σ) ψ = 0`. -/
theorem dirac_walecka_schur_upper_eq
    {p_σ M_star V E D_inv ψ χ : A}
    (h_upper : (M_star + V - E) * ψ + p_σ * χ = 0)
    (h_lower : p_σ * ψ + (-M_star + V - E) * χ = 0)
    (hD_left : D_inv * (M_star + E - V) = 1) :
    ((M_star + V - E) + p_σ * D_inv * p_σ) * ψ = 0 := by
  have hχ : χ = D_inv * (p_σ * ψ) :=
    dirac_walecka_lower_component_elim h_lower hD_left
  calc
    ((M_star + V - E) + p_σ * D_inv * p_σ) * ψ
      = (M_star + V - E) * ψ + p_σ * (D_inv * (p_σ * ψ)) := by noncomm_ring
    _ = (M_star + V - E) * ψ + p_σ * χ := by rw [← hχ]
    _ = 0 := h_upper

/-- Algebraic resolvent variation `d(D⁻¹) = -(D⁻¹ * dD * D⁻¹)` from `dD * D⁻¹ + D * dD⁻¹ = 0`. -/
theorem resolvent_deriv_identity {D D_inv dD dD_inv : A}
    (hD_left : D_inv * D = 1)
    (h_leibniz : dD * D_inv + D * dD_inv = 0) :
    dD_inv = -(D_inv * dD * D_inv) := by
  have hmul : D_inv * (dD * D_inv + D * dD_inv) = 0 := by rw [h_leibniz, mul_zero]
  calc
    dD_inv = 1 * dD_inv := (one_mul _).symm
    _ = (D_inv * D) * dD_inv := by rw [hD_left]
    _ = D_inv * (dD * D_inv + D * dD_inv) - D_inv * dD * D_inv := by noncomm_ring
    _ = 0 - D_inv * dD * D_inv := by rw [hmul]
    _ = -(D_inv * dD * D_inv) := zero_sub _

end DiracWaleckaSchur

-- ============================================================================
-- Section 3: 3D Pauli Commutator Spin–Orbit Form & Noncommutativity Witness
-- ============================================================================

section PauliCommutatorAndWitness

/-- **3D Pauli Effective-Mass & Commutator Spin–Orbit Decomposition**:
When spatial derivatives commute pairwise `[p_a, p_b] = 0` while the scalar inverse
effective mass `D` varies in space (`[p_a, D] ≠ 0`), `(σ · p) D (σ · p)` isolates the
effective-mass kinetic operator plus commutator spin–orbit terms `[p_a, D] p_b - [p_b, D] p_a`. -/
theorem pauli_3d_commutator_spin_orbit {A : Type*} [Ring A]
    (σ₁ σ₂ σ₃ D p₁ p₂ p₃ : A)
    (hsq₁ : σ₁ * σ₁ = 1) (hsq₂ : σ₂ * σ₂ = 1) (hsq₃ : σ₃ * σ₃ = 1)
    (hac12 : σ₁ * σ₂ + σ₂ * σ₁ = 0)
    (hac13 : σ₁ * σ₃ + σ₃ * σ₁ = 0)
    (hac23 : σ₂ * σ₃ + σ₃ * σ₂ = 0)
    (hDσ₁ : D * σ₁ = σ₁ * D) (hDσ₂ : D * σ₂ = σ₂ * D) (hDσ₃ : D * σ₃ = σ₃ * D)
    (hp₁σ₁ : p₁ * σ₁ = σ₁ * p₁) (hp₁σ₂ : p₁ * σ₂ = σ₂ * p₁) (hp₁σ₃ : p₁ * σ₃ = σ₃ * p₁)
    (hp₂σ₁ : p₂ * σ₁ = σ₁ * p₂) (hp₂σ₂ : p₂ * σ₂ = σ₂ * p₂) (hp₂σ₃ : p₂ * σ₃ = σ₃ * p₂)
    (hp₃σ₁ : p₃ * σ₁ = σ₁ * p₃) (hp₃σ₂ : p₃ * σ₂ = σ₂ * p₃) (hp₃σ₃ : p₃ * σ₃ = σ₃ * p₃)
    (hp₁₂ : p₁ * p₂ = p₂ * p₁) (hp₁₃ : p₁ * p₃ = p₃ * p₁) (hp₂₃ : p₂ * p₃ = p₃ * p₂) :
    (σ₁ * p₁ + σ₂ * p₂ + σ₃ * p₃) * D * (σ₁ * p₁ + σ₂ * p₂ + σ₃ * p₃) =
      (p₁ * D * p₁ + p₂ * D * p₂ + p₃ * D * p₃) +
        σ₁ * σ₂ * ((p₁ * D - D * p₁) * p₂ - (p₂ * D - D * p₂) * p₁) +
        σ₁ * σ₃ * ((p₁ * D - D * p₁) * p₃ - (p₃ * D - D * p₃) * p₁) +
        σ₂ * σ₃ * ((p₂ * D - D * p₂) * p₃ - (p₃ * D - D * p₃) * p₂) := by
  rw [pauli_effective_mass_spin_orbit_split_3d σ₁ σ₂ σ₃ D p₁ p₂ p₃
    hsq₁ hsq₂ hsq₃ hac12 hac13 hac23
    hDσ₁ hDσ₂ hDσ₃ hp₁σ₁ hp₁σ₂ hp₁σ₃ hp₂σ₁ hp₂σ₂ hp₂σ₃ hp₃σ₁ hp₃σ₂ hp₃σ₃]
  have c12 : p₁ * D * p₂ - p₂ * D * p₁ =
      (p₁ * D - D * p₁) * p₂ - (p₂ * D - D * p₂) * p₁ := by
    calc
      p₁ * D * p₂ - p₂ * D * p₁
        = (p₁ * D - D * p₁) * p₂ - (p₂ * D - D * p₂) * p₁ + D * (p₁ * p₂ - p₂ * p₁) := by
          noncomm_ring
      _ = (p₁ * D - D * p₁) * p₂ - (p₂ * D - D * p₂) * p₁ := by
          rw [hp₁₂, sub_self, mul_zero, add_zero]
  have c13 : p₁ * D * p₃ - p₃ * D * p₁ =
      (p₁ * D - D * p₁) * p₃ - (p₃ * D - D * p₃) * p₁ := by
    calc
      p₁ * D * p₃ - p₃ * D * p₁
        = (p₁ * D - D * p₁) * p₃ - (p₃ * D - D * p₃) * p₁ + D * (p₁ * p₃ - p₃ * p₁) := by
          noncomm_ring
      _ = (p₁ * D - D * p₁) * p₃ - (p₃ * D - D * p₃) * p₁ := by
          rw [hp₁₃, sub_self, mul_zero, add_zero]
  have c23 : p₂ * D * p₃ - p₃ * D * p₂ =
      (p₂ * D - D * p₂) * p₃ - (p₃ * D - D * p₃) * p₂ := by
    calc
      p₂ * D * p₃ - p₃ * D * p₂
        = (p₂ * D - D * p₂) * p₃ - (p₃ * D - D * p₃) * p₂ + D * (p₂ * p₃ - p₃ * p₂) := by
          noncomm_ring
      _ = (p₂ * D - D * p₂) * p₃ - (p₃ * D - D * p₃) * p₂ := by
          rw [hp₂₃, sub_self, mul_zero, add_zero]
  rw [c12, c13, c23]

/-- Explicit noncommutativity proof confirming `pauliMat1` and `pauliMat2` do not collapse
into a commutative ring. -/
theorem pauliMat12_noncomm :
    pauliMat1 * pauliMat2 ≠ pauliMat2 * pauliMat1 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [pauliMat1, pauliMat2, Matrix.mul_apply] at h00
  have h2i : (2 : ℂ) * Complex.I = 0 := by linear_combination h00
  exact (mul_ne_zero (by norm_num) Complex.I_ne_zero) h2i

end PauliCommutatorAndWitness

end InfoGeometry.Nuclear.RelativisticKineticGeometry

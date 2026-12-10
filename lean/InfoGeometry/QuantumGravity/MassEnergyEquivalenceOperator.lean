/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Geometry.RindlerLapseCalculus

/-!
# Quantum Mass–Energy Equivalence Operator `M̂ = m I + H_int / c²`

Formalizes the quantum formulation of Einstein's mass–energy equivalence in a
gravitational field (Zych–Costa–Pikovski–Brukner):

1. **Diagonal mass–energy operator on `Mat2C`:**
   `massEnergyOperator m c E₀ E₁ = m • 1 + (c⁻²) • internalHamiltonian E₀ E₁`
   with diagonal entries `(m + E₀ / c², m + E₁ / c²)`.
2. **Eigenbasis compatibility & gravitational frequency shift:**
   `[M̂, H_int] = 0`, and the potential-dependent energy splitting of `Φ • M̂`
   produces the exact gravitational clock redshift gap `((E₁ - E₀) * Φ) / (ℏ * c²)`.
3. **Incompatibility with coherent off-diagonal driving:**
   when `E₀ ≠ E₁`, `c ≠ 0`, `Ω ≠ 0`, `[M̂, Ω σ_x] ≠ 0`, preventing simultaneous
   sharp diagonalization of mass-energy and coherent spin transitions.
4. **Rindler mass-superposition coherence drop:**
   coupling via `RindlerLapseCalculus.lapse` yields exact branch-phase separation
   `(E₁ - E₀) * t * a * (x₁ - x₀) / (ℏ * c²)` across height difference `x₁ - x₀`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.QuantumGravity.MassEnergyEquivalenceOperator

open Matrix
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Geometry.RindlerLapseCalculus

/-! ## 1. Pure scalar helpers (strictly isolated from `Mat2C`) -/

private lemma scalar_mass_gap_eq (m c E₀ E₁ Φ : ℝ) (hc : c ≠ 0) :
    Φ * (m + E₁ / c ^ 2) - Φ * (m + E₀ / c ^ 2) = (E₁ - E₀) * Φ / c ^ 2 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp [hc2]
  ring

private lemma scalar_redshift_freq_gap (m c E₀ E₁ Φ hbar : ℝ) (hc : c ≠ 0) (hh : hbar ≠ 0) :
    (Φ * (m + E₁ / c ^ 2) - Φ * (m + E₀ / c ^ 2)) / hbar =
      (E₁ - E₀) * Φ / (hbar * c ^ 2) := by
  rw [scalar_mass_gap_eq m c E₀ E₁ Φ hc]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp [hc2, hh]

private lemma scalar_rindler_mass_phase (c E₀ E₁ a x₀ x₁ t hbar : ℝ) :
    ((E₁ - E₀) * (t * (lapse a x₁ - lapse a x₀))) / (hbar * c ^ 2) =
      (E₁ - E₀) * t * a * (x₁ - x₀) / (hbar * c ^ 2) := by
  have hl : lapse a x₁ - lapse a x₀ = a * (x₁ - x₀) := by
    simp only [lapse]
    ring
  rw [hl]
  ring

private lemma scalar_rabi_diag_comm_absurd {m c E₀ E₁ Ω : ℝ}
    (hE : E₀ ≠ E₁) (hc : c ≠ 0) (hΩ : Ω ≠ 0)
    (heq : (m + E₀ / c ^ 2) * Ω = Ω * (m + E₁ / c ^ 2)) : False := by
  have h1 : (E₀ / c ^ 2 - E₁ / c ^ 2) * Ω = 0 := by linarith [heq]
  rcases mul_eq_zero.mp h1 with h2 | h3
  · rw [← sub_div] at h2
    have hnum := (div_eq_zero_iff.mp h2).resolve_right (pow_ne_zero 2 hc)
    exact hE (sub_eq_zero.mp hnum)
  · exact hΩ h3

/-! ## 2. Mass–energy operator `M̂ = m I + H_int / c²` on `Mat2C` -/

/-- Two-level internal Hamiltonian `diag(E₀, E₁)`. -/
def internalHamiltonian (E₀ E₁ : ℝ) : Mat2C :=
  Matrix.diagonal fun k : Fin 2 => if k = 0 then (E₀ : ℂ) else (E₁ : ℂ)

/-- Quantum mass–energy equivalence operator `M̂ = m I + (c⁻²) • H_int`. -/
def massEnergyOperator (m c E₀ E₁ : ℝ) : Mat2C :=
  (m : ℂ) • (1 : Mat2C) + (((c ^ 2)⁻¹ : ℝ) : ℂ) • internalHamiltonian E₀ E₁

/-- Gravitational potential coupling `H_grav = Φ • M̂`. -/
def gravitationalPotentialHamiltonian (m c E₀ E₁ Φ : ℝ) : Mat2C :=
  (Φ : ℂ) • massEnergyOperator m c E₀ E₁

/-- Coherent off-diagonal two-level transition drive `Ω σ_x`. -/
def rabiDriveX (Ω : ℝ) : Mat2C :=
  (Ω : ℂ) • !![(0 : ℂ), 1; 1, 0]

theorem massEnergyOperator_eq_diagonal (m c E₀ E₁ : ℝ) :
    massEnergyOperator m c E₀ E₁ =
      Matrix.diagonal fun k : Fin 2 =>
        ((m + (if k = 0 then E₀ else E₁) / c ^ 2 : ℝ) : ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [massEnergyOperator, internalHamiltonian, div_eq_mul_inv, mul_comm]

/-- Closed non-commutativity witness for `Mat2C`: mass–energy splitting fails to
commute with off-diagonal Rabi driving. -/
theorem mat2C_massEnergy_rabi_noncomm_witness :
    massEnergyOperator 1 1 0 1 * rabiDriveX 1 ≠
      rabiDriveX 1 * massEnergyOperator 1 1 0 1 := by
  intro hEq
  have h01 := congrArg (fun M : Mat2C => M 0 1) hEq
  simp [massEnergyOperator_eq_diagonal, rabiDriveX, Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem massEnergyOperator_comm_internalHamiltonian (m c E₀ E₁ : ℝ) :
    massEnergyOperator m c E₀ E₁ * internalHamiltonian E₀ E₁ =
      internalHamiltonian E₀ E₁ * massEnergyOperator m c E₀ E₁ := by
  rw [massEnergyOperator_eq_diagonal]
  dsimp [internalHamiltonian]
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  exact mul_comm _ _

/-- **Gravitational Redshift Gap Theorem:** the difference between the two diagonal
eigenvalues of `Φ • M̂ / ℏ` equals the exact Einstein mass–energy frequency shift
`((E₁ - E₀) * Φ) / (ℏ * c²)`. -/
theorem gravRedshift_freq_gap (m c E₀ E₁ Φ hbar : ℝ) (hc : c ≠ 0) (hh : hbar ≠ 0) :
    ((gravitationalPotentialHamiltonian m c E₀ E₁ Φ 1 1).re -
        (gravitationalPotentialHamiltonian m c E₀ E₁ Φ 0 0).re) / hbar =
      (E₁ - E₀) * Φ / (hbar * c ^ 2) := by
  have h11 : (gravitationalPotentialHamiltonian m c E₀ E₁ Φ 1 1).re =
      Φ * (m + E₁ / c ^ 2) := by
    simp [gravitationalPotentialHamiltonian, massEnergyOperator_eq_diagonal,
      -Complex.ofReal_pow, -Complex.ofReal_div]
  have h00 : (gravitationalPotentialHamiltonian m c E₀ E₁ Φ 0 0).re =
      Φ * (m + E₀ / c ^ 2) := by
    simp [gravitationalPotentialHamiltonian, massEnergyOperator_eq_diagonal,
      -Complex.ofReal_pow, -Complex.ofReal_div]
  rw [h11, h00]
  exact scalar_redshift_freq_gap m c E₀ E₁ Φ hbar hc hh

/-- **General Non-Commutativity with Coherent Level Drive:** for any distinct internal
energies `E₀ ≠ E₁`, `c ≠ 0`, and `Ω ≠ 0`, `[M̂, Ω σ_x] ≠ 0`. -/
theorem massEnergyOperator_rabiDriveX_noncomm
    (m c E₀ E₁ Ω : ℝ) (hE : E₀ ≠ E₁) (hc : c ≠ 0) (hΩ : Ω ≠ 0) :
    massEnergyOperator m c E₀ E₁ * rabiDriveX Ω ≠
      rabiDriveX Ω * massEnergyOperator m c E₀ E₁ := by
  intro hComm
  have h01 := congrArg (fun M : Mat2C => (M 0 1).re) hComm
  simp [massEnergyOperator_eq_diagonal, rabiDriveX, Matrix.mul_apply, Fin.sum_univ_two,
    -Complex.ofReal_pow, -Complex.ofReal_div, -Complex.ofReal_add] at h01
  exact scalar_rabi_diag_comm_absurd hE hc hΩ h01

/-- **Rindler Lapse Mass-Eigenstate Phase Separation:**
across two stationary positions `x₀ ≠ x₁` in Rindler acceleration `a ≠ 0` over time
`t ≠ 0`, distinct internal energies `E₀ ≠ E₁` accumulate a strictly nonzero differential
gravitational phase shift. -/
theorem rindler_massEnergy_phase_diff_ne_zero
    (c E₀ E₁ a x₀ x₁ t hbar : ℝ)
    (hE : E₁ ≠ E₀) (ha : a ≠ 0) (hx : x₁ ≠ x₀) (ht : t ≠ 0) (hc : c ≠ 0) (hh : hbar ≠ 0) :
    ((E₁ - E₀) * (t * (lapse a x₁ - lapse a x₀))) / (hbar * c ^ 2) ≠ 0 := by
  rw [scalar_rindler_mass_phase]
  have hnum : (E₁ - E₀) * t * a * (x₁ - x₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hE) ht) ha) (sub_ne_zero.mpr hx)
  have hden : hbar * c ^ 2 ≠ 0 := mul_ne_zero hh (pow_ne_zero 2 hc)
  exact div_ne_zero hnum hden

end InfoGeometry.QuantumGravity.MassEnergyEquivalenceOperator

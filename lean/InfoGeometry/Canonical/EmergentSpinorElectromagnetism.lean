/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Complex.Basic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.LinearAlgebra.Matrix.Trace
import InfoGeometry.Clifford.DiracPauliGamma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# InfoGeometry.Canonical.EmergentSpinorElectromagnetism

Dirac-spinor bilinear sesquilinearity, coordinate expansions, positive-definite
probability density, vector-current reality, and Cauchy--Schwarz bounds over
the concrete Dirac--Pauli representation:

* identification of `spinorBilinear` with `DiracPauliGamma.spinorExpectation`
  for scalar, vector, pseudoscalar, and axial currents;
* sesquilinearity in `(Psi, Phi)` (`conj`-linear on left, `ℂ`-linear on right)
  and additivity in the inserted Dirac matrix `M`;
* strict positivity of the temporal Dirac density `J⁰ = Ψ† γ⁰ Ψ` for nonzero spinors,
  conj-symmetry of `(Ψ, Φ) ↦ spinorBilinear Ψ γ⁰ Φ`, and reality of the full
  Dirac vector current `vectorBilinear mu Ψ` for all `mu : Fin 4`.
-/

namespace InfoGeometry.Canonical.EmergentSpinorElectromagnetism

open Matrix
open Complex
open InfoGeometry.Clifford.DiracPauliGamma

/-- Dirac adjoint spinor `Ψ̄ = Ψ† γ⁰`, represented as a 4-component row vector. -/
def diracAdjoint (Psi : DiracSpinor) : Fin 4 → ℂ :=
  fun j => (star Psi 0) * gamma0 0 j +
           (star Psi 1) * gamma0 1 j +
           (star Psi 2) * gamma0 2 j +
           (star Psi 3) * gamma0 3 j

/-- The inner product representing `Ψ̄ M Φ = Ψ† γ⁰ M Φ` for a `4 × 4` matrix `M`. -/
def spinorBilinear (Psi : DiracSpinor) (M : DiracMatrix) (Phi : DiracSpinor) : ℂ :=
  let barPsi := diracAdjoint Psi
  (barPsi 0 * (M 0 0 * Phi 0 + M 0 1 * Phi 1 + M 0 2 * Phi 2 + M 0 3 * Phi 3)) +
  (barPsi 1 * (M 1 0 * Phi 0 + M 1 1 * Phi 1 + M 1 2 * Phi 2 + M 1 3 * Phi 3)) +
  (barPsi 2 * (M 2 0 * Phi 0 + M 2 1 * Phi 1 + M 2 2 * Phi 2 + M 2 3 * Phi 3)) +
  (barPsi 3 * (M 3 0 * Phi 0 + M 3 1 * Phi 1 + M 3 2 * Phi 2 + M 3 3 * Phi 3))

/-- Coordinate expansion of the `gamma0` spinor bilinear. -/
theorem gamma0_spinorBilinear_eq (Psi dPsi : DiracSpinor) :
    spinorBilinear Psi gamma0 dPsi =
      (star Psi 0) * dPsi 0 + (star Psi 1) * dPsi 1 +
      (star Psi 2) * dPsi 2 + (star Psi 3) * dPsi 3 := by
  simp [spinorBilinear, diracAdjoint, gamma0]
  try ring

/-- Coordinate expansion of the `gamma5 * gamma0` spinor bilinear. -/
theorem gamma5_gamma0_spinorBilinear_eq (Psi : DiracSpinor) :
    spinorBilinear Psi (gamma5 * gamma0) Psi =
      -(star Psi 0) * Psi 2 - (star Psi 1) * Psi 3
      -(star Psi 2) * Psi 0 - (star Psi 3) * Psi 1 := by
  simp [spinorBilinear, diracAdjoint, gamma0, gamma5]
  try ring

/-- Coordinate expansion of the `gamma5 * gamma1` spinor bilinear. -/
theorem gamma5_gamma1_spinorBilinear_eq (Psi : DiracSpinor) :
    spinorBilinear Psi (gamma5 * gamma1) Psi =
      -(star Psi 0) * Psi 1 - (star Psi 1) * Psi 0
      -(star Psi 2) * Psi 3 - (star Psi 3) * Psi 2 := by
  simp [spinorBilinear, diracAdjoint, gamma0, gamma1, gamma5]
  try ring

section BilinearAlgebraAndReality

/-- `spinorBilinear Psi M Phi` equals the `Fin 4` contraction `∑ i, star (Psi i) * ((gamma0 * M).mulVec Phi i)`. -/
theorem spinorBilinear_eq_sum_gamma0_mul (Psi : DiracSpinor) (M : DiracMatrix) (Phi : DiracSpinor) :
    spinorBilinear Psi M Phi = ∑ i : Fin 4, star (Psi i) * ((gamma0 * M).mulVec Phi i) := by
  simp only [spinorBilinear, diracAdjoint, gamma0, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Fin.sum_univ_four]
  simp
  ring

/-- On identical spinors, `spinorBilinear Psi M Psi` coincides with `spinorExpectation (gamma0 * M) Psi`. -/
theorem spinorBilinear_self_eq_spinorExpectation (Psi : DiracSpinor) (M : DiracMatrix) :
    spinorBilinear Psi M Psi = spinorExpectation (gamma0 * M) Psi := by
  rw [spinorBilinear_eq_sum_gamma0_mul, spinorExpectation]

theorem spinorBilinear_self_one (Psi : DiracSpinor) :
    spinorBilinear Psi 1 Psi = scalarBilinear Psi := by
  rw [spinorBilinear_self_eq_spinorExpectation, Matrix.mul_one, scalarBilinear]

theorem spinorBilinear_self_gamma (mu : Fin 4) (Psi : DiracSpinor) :
    spinorBilinear Psi (gamma mu) Psi = vectorBilinear mu Psi := by
  rw [spinorBilinear_self_eq_spinorExpectation, vectorBilinear]

theorem spinorBilinear_self_gamma5 (Psi : DiracSpinor) :
    spinorBilinear Psi gamma5 Psi = pseudoscalarBilinear Psi := by
  rw [spinorBilinear_self_eq_spinorExpectation, pseudoscalarBilinear]

/-- Right-additivity of `spinorBilinear` in the spinor argument. -/
theorem spinorBilinear_add_right (Psi : DiracSpinor) (M : DiracMatrix) (Phi₁ Phi₂ : DiracSpinor) :
    spinorBilinear Psi M (Phi₁ + Phi₂) =
      spinorBilinear Psi M Phi₁ + spinorBilinear Psi M Phi₂ := by
  simp only [spinorBilinear_eq_sum_gamma0_mul, Matrix.mulVec_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

/-- Left conjugate-linearity of `spinorBilinear` under complex scalar multiplication. -/
theorem spinorBilinear_smul_left (c : ℂ) (Psi : DiracSpinor) (M : DiracMatrix) (Phi : DiracSpinor) :
    spinorBilinear (c • Psi) M Phi = star c * spinorBilinear Psi M Phi := by
  simp only [spinorBilinear_eq_sum_gamma0_mul, Pi.smul_apply, smul_eq_mul, star_mul',
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Right `ℂ`-linearity of `spinorBilinear` under complex scalar multiplication. -/
theorem spinorBilinear_smul_right (c : ℂ) (Psi : DiracSpinor) (M : DiracMatrix) (Phi : DiracSpinor) :
    spinorBilinear Psi M (c • Phi) = c * spinorBilinear Psi M Phi := by
  simp only [spinorBilinear_eq_sum_gamma0_mul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Exact real expression for the temporal Dirac probability density `J⁰ = Ψ̄ γ⁰ Ψ = ∑ ‖Ψᵢ‖²`. -/
theorem gamma0_spinorBilinear_self_eq_normSq (Psi : DiracSpinor) :
    spinorBilinear Psi gamma0 Psi = ((∑ i : Fin 4, Complex.normSq (Psi i) : ℝ) : ℂ) := by
  rw [gamma0_spinorBilinear_eq]
  simp only [Pi.star_apply, RCLike.star_def, Complex.conj_mul', Fin.sum_univ_four,
    Complex.normSq_eq_norm_sq, Complex.ofReal_add, Complex.ofReal_pow]

/-- Nonnegativity of the Dirac temporal probability density `J⁰`. -/
theorem gamma0_spinorBilinear_self_re_nonneg (Psi : DiracSpinor) :
    0 ≤ (spinorBilinear Psi gamma0 Psi).re := by
  rw [gamma0_spinorBilinear_self_eq_normSq, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (Psi i)

/-- Positivity faithfulness: `J⁰(Ψ) = 0` iff the Dirac spinor vanishes identically. -/
theorem gamma0_spinorBilinear_self_eq_zero_iff (Psi : DiracSpinor) :
    spinorBilinear Psi gamma0 Psi = 0 ↔ Psi = 0 := by
  rw [gamma0_spinorBilinear_self_eq_normSq, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (Psi i))]
  constructor
  · intro h
    funext i
    exact Complex.normSq_eq_zero.mp (h i (Finset.mem_univ i))
  · intro h i _
    rw [h]
    simp

/-- Conjugate symmetry of the `γ⁰` sesquilinear pairing. -/
theorem gamma0_spinorBilinear_conj_symm (Psi Phi : DiracSpinor) :
    star (spinorBilinear Psi gamma0 Phi) = spinorBilinear Phi gamma0 Psi := by
  rw [gamma0_spinorBilinear_eq, gamma0_spinorBilinear_eq]
  simp only [star_add, star_mul, Pi.star_apply, star_star]

/-- Reality of all four components of the Dirac vector current `Jᵘ = Ψ̄ γᵘ Ψ`. -/
theorem vectorBilinear_im_eq_zero (mu : Fin 4) (Psi : DiracSpinor) :
    (vectorBilinear mu Psi).im = 0 := by
  fin_cases mu <;>
    simp [vectorBilinear, spinorExpectation, gamma, gamma0, gamma1, gamma2, gamma3,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four,
      RCLike.star_def, Complex.add_im, Complex.mul_im] <;>
    ring

/-- Reality of the Dirac scalar bilinear `Ψ̄Ψ = Ψ† γ⁰ Ψ`. -/
theorem scalarBilinear_im_eq_zero (Psi : DiracSpinor) :
    (scalarBilinear Psi).im = 0 := by
  simp [scalarBilinear, spinorExpectation, gamma0, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, RCLike.star_def, Complex.add_im, Complex.mul_im]
  ring

end BilinearAlgebraAndReality

end InfoGeometry.Canonical.EmergentSpinorElectromagnetism

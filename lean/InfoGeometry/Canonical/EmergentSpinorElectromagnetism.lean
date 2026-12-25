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

/-- Coordinate expansion of the `gamma5 * gamma0` spinor bilinear. -/
theorem gamma5_gamma0_spinorBilinear_eq (Psi : DiracSpinor) :
    spinorBilinear Psi (gamma5 * gamma0) Psi =
      -(star Psi 0) * Psi 2 - (star Psi 1) * Psi 3
      -(star Psi 2) * Psi 0 - (star Psi 3) * Psi 1 := by
  simp [spinorBilinear, diracAdjoint, gamma0, gamma5]
  ring

/-- Coordinate expansion of the `gamma5 * gamma1` spinor bilinear. -/
theorem gamma5_gamma1_spinorBilinear_eq (Psi : DiracSpinor) :
    spinorBilinear Psi (gamma5 * gamma1) Psi =
      -(star Psi 0) * Psi 1 - (star Psi 1) * Psi 0
      -(star Psi 2) * Psi 3 - (star Psi 3) * Psi 2 := by
  simp [spinorBilinear, diracAdjoint, gamma0, gamma1, gamma5]
  ring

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

/-- The inserted-matrix argument is additive. -/
theorem spinorBilinear_add_matrix (Psi : DiracSpinor) (M N : DiracMatrix)
    (Phi : DiracSpinor) :
    spinorBilinear Psi (M + N) Phi =
      spinorBilinear Psi M Phi + spinorBilinear Psi N Phi := by
  rw [spinorBilinear_eq_sum_gamma0_mul Psi (M + N) Phi,
    spinorBilinear_eq_sum_gamma0_mul Psi M Phi,
    spinorBilinear_eq_sum_gamma0_mul Psi N Phi]
  simp only [mul_add, Matrix.add_mulVec, Pi.add_apply, Finset.sum_add_distrib]

/-- The bilinear with insertion `γᵘγ⁵` is the existing Dirac axial current. -/
theorem spinorBilinear_self_axial (mu : Fin 4) (Psi : DiracSpinor) :
    spinorBilinear Psi (gamma mu * gamma5) Psi = axialBilinear mu Psi := by
  rw [spinorBilinear_self_eq_spinorExpectation]
  simp [axialBilinear, mul_assoc]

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

/-- Additivity of the Dirac bilinear in its conjugate-linear spinor slot. -/
theorem spinorBilinear_add_left
    (Psi₁ Psi₂ : DiracSpinor) (M : DiracMatrix) (Phi : DiracSpinor) :
    spinorBilinear (Psi₁ + Psi₂) M Phi =
      spinorBilinear Psi₁ M Phi + spinorBilinear Psi₂ M Phi := by
  rw [spinorBilinear_eq_sum_gamma0_mul (Psi₁ + Psi₂) M Phi,
    spinorBilinear_eq_sum_gamma0_mul Psi₁ M Phi,
    spinorBilinear_eq_sum_gamma0_mul Psi₂ M Phi]
  simp only [Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

/-- A pointwise unitary phase on a Dirac spinor leaves every sesquilinear
Dirac bilinear unchanged. The hypothesis is exactly `c† c = 1` in `ℂ`. -/
theorem spinorBilinear_unit_phase_invariant
    (c : ℂ) (hc : star c * c = 1) (Psi : DiracSpinor) (M : DiracMatrix) :
    spinorBilinear (c • Psi) M (c • Psi) = spinorBilinear Psi M Psi := by
  calc
    spinorBilinear (c • Psi) M (c • Psi) =
        star c * spinorBilinear Psi M (c • Psi) :=
      spinorBilinear_smul_left c Psi M (c • Psi)
    _ = star c * (c * spinorBilinear Psi M Psi) := by
      rw [spinorBilinear_smul_right]
    _ = spinorBilinear Psi M Psi := by
      rw [← mul_assoc, hc]
      simp

/-- A unitary phase acting on both spinor slots leaves the full sesquilinear
Dirac bilinear invariant, including when the two spinors differ. -/
theorem spinorBilinear_phase_invariant
    (c : ℂ) (hc : star c * c = 1) (Psi Phi : DiracSpinor) (M : DiracMatrix) :
    spinorBilinear (c • Psi) M (c • Phi) = spinorBilinear Psi M Phi := by
  calc
    spinorBilinear (c • Psi) M (c • Phi) =
        star c * spinorBilinear Psi M (c • Phi) :=
      spinorBilinear_smul_left c Psi M (c • Phi)
    _ = star c * (c * spinorBilinear Psi M Phi) := by
      rw [spinorBilinear_smul_right]
    _ = spinorBilinear Psi M Phi := by
      rw [← mul_assoc, hc]
      simp

/-- The scalar Dirac density is invariant under a pointwise unitary phase. -/
theorem scalarBilinear_unit_phase_invariant
    (c : ℂ) (hc : star c * c = 1) (Psi : DiracSpinor) :
    scalarBilinear (c • Psi) = scalarBilinear Psi := by
  rw [← spinorBilinear_self_one (c • Psi), ← spinorBilinear_self_one Psi]
  exact spinorBilinear_unit_phase_invariant c hc Psi 1

/-- Each component of the Dirac vector current is invariant under a
pointwise unitary phase. -/
theorem vectorBilinear_unit_phase_invariant
    (c : ℂ) (hc : star c * c = 1) (mu : Fin 4) (Psi : DiracSpinor) :
    vectorBilinear mu (c • Psi) = vectorBilinear mu Psi := by
  rw [← spinorBilinear_self_gamma mu (c • Psi),
    ← spinorBilinear_self_gamma mu Psi]
  exact spinorBilinear_unit_phase_invariant c hc Psi (gamma mu)

/-- A real coefficient `a` specifies one component of a `u(1)` connection
after the charge has been absorbed: its Dirac-spinor action is `i a`. -/
def u1ConnectionCoefficient (a : ℝ) : ℂ := Complex.I * (a : ℂ)

/-- One-component covariant derivative of a Dirac spinor for the convention
`D Ψ = d Ψ + i a Ψ`. -/
def u1CovariantSpinorDerivative
    (a : ℝ) (dPsi Psi : DiracSpinor) : DiracSpinor :=
  dPsi + u1ConnectionCoefficient a • Psi

/-- The `u(1)` connection coefficient is skew-adjoint. -/
@[simp] theorem u1ConnectionCoefficient_star (a : ℝ) :
    star (u1ConnectionCoefficient a) = -u1ConnectionCoefficient a := by
  simp [u1ConnectionCoefficient]

/-- The connection terms cancel when the same `u(1)` covariant derivative
acts on both slots of a neutral Dirac bilinear. -/
theorem spinorBilinear_u1Connection_terms_cancel
    (a : ℝ) (Psi : DiracSpinor) (M : DiracMatrix) :
    spinorBilinear (u1ConnectionCoefficient a • Psi) M Psi +
      spinorBilinear Psi M (u1ConnectionCoefficient a • Psi) = 0 := by
  rw [spinorBilinear_smul_left, spinorBilinear_smul_right,
    u1ConnectionCoefficient_star]
  ring

/-- Leibniz rule for the neutral bilinear with the `u(1)` covariant
derivative on both spinor slots. The connection contribution cancels exactly. -/
theorem spinorBilinear_u1CovariantDerivative_product_rule
    (a : ℝ) (dPsi Psi : DiracSpinor) (M : DiracMatrix) :
    spinorBilinear (u1CovariantSpinorDerivative a dPsi Psi) M Psi +
      spinorBilinear Psi M (u1CovariantSpinorDerivative a dPsi Psi) =
        spinorBilinear dPsi M Psi + spinorBilinear Psi M dPsi := by
  calc
    spinorBilinear (u1CovariantSpinorDerivative a dPsi Psi) M Psi +
        spinorBilinear Psi M (u1CovariantSpinorDerivative a dPsi Psi) =
      spinorBilinear dPsi M Psi + spinorBilinear Psi M dPsi +
        (spinorBilinear (u1ConnectionCoefficient a • Psi) M Psi +
          spinorBilinear Psi M (u1ConnectionCoefficient a • Psi)) := by
            simp only [u1CovariantSpinorDerivative,
              spinorBilinear_add_left, spinorBilinear_add_right]
            abel
    _ = spinorBilinear dPsi M Psi + spinorBilinear Psi M dPsi := by
      rw [spinorBilinear_u1Connection_terms_cancel]
      simp

/-- One-component local `U(1)` covariance of the spinor derivative. If
`dc = i (∂χ) c` and the connection changes by `a ↦ a - ∂χ`, then
`D_{a-∂χ}(c Ψ) = c D_a Ψ`. The derivative-of-phase equation is an explicit
hypothesis, so this is an algebraic fiberwise theorem, not a spacetime PDE. -/
theorem u1CovariantSpinorDerivative_gauge_covariant
    (a dChi : ℝ) (c dc : ℂ) (dPsi Psi : DiracSpinor)
    (hdc : dc = Complex.I * (dChi : ℂ) * c) :
    u1CovariantSpinorDerivative (a - dChi) (c • dPsi + dc • Psi) (c • Psi) =
      c • u1CovariantSpinorDerivative a dPsi Psi := by
  ext i
  simp [u1CovariantSpinorDerivative, u1ConnectionCoefficient,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdc, Complex.ofReal_sub]
  ring

/-- The covariant Dirac bilinear with one differentiated spinor is invariant
under the same local unitary phase and connection transformation. -/
theorem spinorBilinear_u1Gauge_covariant
    (a dChi : ℝ) (c dc : ℂ) (dPsi Psi : DiracSpinor) (M : DiracMatrix)
    (hc : star c * c = 1)
    (hdc : dc = Complex.I * (dChi : ℂ) * c) :
    spinorBilinear
      (u1CovariantSpinorDerivative (a - dChi)
        (c • dPsi + dc • Psi) (c • Psi)) M (c • Psi) =
      spinorBilinear (u1CovariantSpinorDerivative a dPsi Psi) M Psi := by
  rw [u1CovariantSpinorDerivative_gauge_covariant a dChi c dc dPsi Psi hdc]
  exact spinorBilinear_phase_invariant c hc
    (u1CovariantSpinorDerivative a dPsi Psi) Psi M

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

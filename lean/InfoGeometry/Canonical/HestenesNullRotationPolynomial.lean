/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.HestenesPolynomialCurrentTransport
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup

/-!
# A nonconstant native Spin rotor and its current transport

The bivector `(γ₀ + γ₃) γ₁` is nilpotent in the full native Clifford algebra.
It supplies a polynomial unit `1 + X B` with inverse `1 - X B`. Every real
specialization belongs to Mathlib's native `spinGroup Q14`, by an explicit
product of two vectors of quadratic value `-1`. The right connection is
the constant polynomial `C B` and acts nontrivially on the existing current
of the unit spinor. All derivatives here are formal polynomial derivatives.
-/

noncomputable section
namespace InfoGeometry.Canonical.HestenesNullRotationPolynomial

open HestenesCl14 HestenesPolynomialCurrentTransport

/-- A concrete even nilpotent in the native spacetime Clifford algebra. -/
def nullBivector : Cl14 := (gamma 0 + gamma 3) * gamma 1

private theorem gammaOne_mul_nullDirection :
    gamma 1 * (gamma 0 + gamma 3) = -((gamma 0 + gamma 3) * gamma 1) := by
  have h10 := eq_neg_of_add_eq_zero_left (gamma_anticomm (i := 1) (j := 0) (by decide))
  have h13 := eq_neg_of_add_eq_zero_left (gamma_anticomm (i := 1) (j := 3) (by decide))
  noncomm_ring [h10, h13]

theorem nullBivector_sq : nullBivector * nullBivector = 0 := by
  have hn : (gamma 0 + gamma 3) * (gamma 0 + gamma 3) = 0 := by
    have h30 := eq_neg_of_add_eq_zero_left (gamma_anticomm (i := 3) (j := 0) (by decide))
    noncomm_ring [gamma_zero_sq, gamma_three_sq, h30]
  calc
    nullBivector * nullBivector =
        (gamma 0 + gamma 3) * (gamma 1 * (gamma 0 + gamma 3)) * gamma 1 := by
      simp only [nullBivector, mul_assoc]
    _ = -((gamma 0 + gamma 3) * (gamma 0 + gamma 3)) * (gamma 1 * gamma 1) := by
      rw [gammaOne_mul_nullDirection]
      noncomm_ring
    _ = 0 := by rw [hn]; simp

theorem reverse_nullBivector : CliffordAlgebra.reverse nullBivector = -nullBivector := by
  simpa only [nullBivector, CliffordAlgebra.reverse.map_mul, map_add,
    gamma, CliffordAlgebra.reverse_ι] using gammaOne_mul_nullDirection

/-- The native commutator is a nonzero spacelike vector, with this sign convention. -/
theorem nullBivector_comm_gammaZero :
    nullBivector * gamma 0 - gamma 0 * nullBivector = -(2 : ℝ) • gamma 1 := by
  have h10 := eq_neg_of_add_eq_zero_left (gamma_anticomm (i := 1) (j := 0) (by decide))
  have h30 := eq_neg_of_add_eq_zero_left (gamma_anticomm (i := 3) (j := 0) (by decide))
  have h001 : gamma 0 * (gamma 0 * gamma 1) = gamma 1 := by
    rw [← mul_assoc, gamma_zero_sq, one_mul]
  have h301 : gamma 3 * (gamma 0 * gamma 1) = -(gamma 0 * (gamma 3 * gamma 1)) := by
    rw [← mul_assoc, h30]
    simp only [neg_mul, mul_assoc]
  calc
    _ = -gamma 1 - gamma 1 := by
      dsimp only [nullBivector]
      noncomm_ring [h10, h001, h301]
    _ = _ := by module

theorem nullBivector_comm_gammaZero_ne_zero :
    nullBivector * gamma 0 - gamma 0 * nullBivector ≠ 0 := by
  rw [nullBivector_comm_gammaZero]
  have hγ : gamma 1 ≠ 0 := by
    intro h
    have hs := congrArg (InfoGeometry.Riemannian.hTrace_cl Q14) gamma_one_sq
    simp [h] at hs
  exact smul_ne_zero (by norm_num) hγ

theorem nullBivector_ne_zero : nullBivector ≠ 0 := by
  intro h
  exact nullBivector_comm_gammaZero_ne_zero (by simp [h])

private theorem negativeVector_mem_pin (v : V14) (hv : Q14 v = -1) :
    ι14 v ∈ pinGroup Q14 := by
  let u : Cl14ˣ :=
    { val := ι14 v
      inv := -ι14 v
      val_inv := by rw [mul_neg, CliffordAlgebra.ι_sq_scalar, hv]; simp
      inv_val := by rw [neg_mul, CliffordAlgebra.ι_sq_scalar, hv]; simp }
  apply pinGroup.mem_iff.mpr
  constructor
  · refine Submonoid.mem_map.mpr ⟨u, ?_, rfl⟩
    exact Subgroup.subset_closure ⟨v, rfl⟩
  · rw [Unitary.mem_iff]
    constructor <;> simp only [CliffordAlgebra.star_ι, neg_mul, mul_neg,
      CliffordAlgebra.ι_sq_scalar, hv, map_neg, map_one, neg_neg]

/-- Every real specialization is an actual native Spin element, not merely a unit. -/
theorem nullRotation_mem_spinGroup (t : ℝ) :
    (1 + t • nullBivector : Cl14) ∈ spinGroup Q14 := by
  let v : V14 := -basisVec 1 + t • (basisVec 0 + basisVec 3)
  have hv : Q14 v = -1 := by
    simp [v, Q14_apply, qCoeff, basisVec, Fin.sum_univ_succ] <;> ring
  have hi : ι14 v = -gamma 1 + t • (gamma 0 + gamma 3) := by
    simp [v, gamma]
  have hf : 1 + t • nullBivector = ι14 v * gamma 1 := by
    change 1 + t • ((gamma 0 + gamma 3) * gamma 1) = _
    rw [hi]
    simp only [add_mul, neg_mul, gamma_one_sq, neg_neg, smul_mul_assoc]
  rw [hf, spinGroup.mem_iff]
  exact ⟨(pinGroup Q14).mul_mem (negativeVector_mem_pin v hv)
    (negativeVector_mem_pin (basisVec 1) Q14_basis_one),
    ((CliffordAlgebra.even.ι Q14).bilin v (basisVec 1)).property⟩

/-- The formal variable is central; the bivector coefficients keep their native product. -/
def nullRotationUnit : CurrentPolynomialˣ :=
  let p : CurrentPolynomial := Polynomial.C nullBivector * Polynomial.X
  have hp : p * p = 0 := by
    simp only [p, Polynomial.C_mul_X_eq_monomial, Polynomial.monomial_mul_monomial,
      nullBivector_sq, map_zero]
  { val := 1 + p
    inv := 1 - p
    val_inv := by noncomm_ring [hp]
    inv_val := by noncomm_ring [hp] }

theorem nullRotationUnit_eval (t : ℝ) :
    (nullRotationUnit : CurrentPolynomial).eval (algebraMap ℝ Cl14 t) =
      1 + t • nullBivector := by
  change (1 + Polynomial.C nullBivector * Polynomial.X).eval _ = _
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C_mul,
    Polynomial.eval_X]
  rw [← Algebra.commutes, ← Algebra.smul_def]

theorem nullRotationUnit_eval_mem_spinGroup (t : ℝ) :
    (nullRotationUnit : CurrentPolynomial).eval (algebraMap ℝ Cl14 t) ∈ spinGroup Q14 := by
  rw [nullRotationUnit_eval]
  exact nullRotation_mem_spinGroup t

@[simp] theorem derivative_nullRotationUnit :
    Polynomial.derivative (nullRotationUnit : CurrentPolynomial) = Polynomial.C nullBivector := by
  change Polynomial.derivative (1 + Polynomial.C nullBivector * Polynomial.X) = _
  simp only [Polynomial.derivative_add, Polynomial.derivative_one,
    Polynomial.derivative_C_mul_X, zero_add]

/-- This rotor polynomial is nonconstant. -/
theorem derivative_nullRotationUnit_ne_zero :
    Polynomial.derivative (nullRotationUnit : CurrentPolynomial) ≠ 0 := by
  rw [derivative_nullRotationUnit, Polynomial.C_ne_zero]
  exact nullBivector_ne_zero

@[simp] theorem rightConnection_nullRotationUnit :
    rightConnection nullRotationUnit = Polynomial.C nullBivector := by
  unfold rightConnection
  rw [derivative_nullRotationUnit]
  change Polynomial.C nullBivector * (1 - Polynomial.C nullBivector * Polynomial.X) = _
  rw [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, nullBivector_sq,
    map_zero, zero_mul, sub_zero]

/-- The connection contribution already has a nonzero constant coefficient. -/
theorem derivative_nullRotationCurrent_coeff_zero :
    (Polynomial.derivative (frameCurrent nullRotationUnit (1 : ClPlus14))).coeff 0 =
      -(2 : ℝ) • gamma 1 := by
  rw [derivative_frameCurrent, rightConnection_nullRotationUnit]
  simpa [frameCurrent, nullRotationUnit] using nullBivector_comm_gammaZero

theorem derivative_nullRotationCurrent_ne_zero :
    Polynomial.derivative (frameCurrent nullRotationUnit (1 : ClPlus14)) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : CurrentPolynomial => p.coeff 0) h
  rw [derivative_nullRotationCurrent_coeff_zero, Polynomial.coeff_zero] at hc
  exact nullBivector_comm_gammaZero_ne_zero (nullBivector_comm_gammaZero.trans hc)

end InfoGeometry.Canonical.HestenesNullRotationPolynomial
end

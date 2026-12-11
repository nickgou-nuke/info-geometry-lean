/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.HestenesCurrentAlgebra
import InfoGeometry.Canonical.HestenesCurrentReadout
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Formal polynomial transport of the native Hestenes current

The coefficient algebra is the full existing `HestenesCl14.Cl14`, with its
native noncommutative Clifford product. A real polynomial is embedded
coefficientwise in `Polynomial Cl14`; the formal derivative therefore sees
its variable dependence. No density polynomial is required to be a unit.

For a polynomial unit `U`, the connection is `U' U⁻¹`. The current obtained
by conjugating the existing native spinor current satisfies the exact
commutator transport law. Multiplication by a real polynomial density adds
the genuine term `ρ' F`. A constant normalized native rotor is shown to
recover the existing current of the left-multiplied spinor.

An arbitrary polynomial unit is not asserted to be an even spin rotor.
The density is an arbitrary real polynomial, without positivity assumptions.
These are formal algebraic identities, not an analytic continuity equation
or a factorization theorem for all nonzero spinors.
-/

noncomputable section

namespace InfoGeometry.Canonical.HestenesPolynomialCurrentTransport

open HestenesCl14 HestenesKreinMatrixBridge HestenesCurrentAlgebra

/-- Polynomials retain every coefficient in the native Clifford algebra. -/
abbrev CurrentPolynomial := Polynomial Cl14

/-- A variable real density, embedded coefficientwise in the native algebra. -/
def realDensity (ρ : Polynomial ℝ) : CurrentPolynomial :=
  ρ.map (algebraMap ℝ Cl14)

/-- The source is the actual native spinor sandwich current. -/
def sourceCurrent (ψ : ClPlus14) : CurrentPolynomial :=
  Polynomial.C (diracCurrent ψ)

/-- Conjugation of the native source current by a polynomial unit. -/
def frameCurrent (U : CurrentPolynomialˣ) (ψ : ClPlus14) : CurrentPolynomial :=
  (U : CurrentPolynomial) * sourceCurrent ψ * (↑U⁻¹ : CurrentPolynomial)

/-- The density multiplies the full Clifford-valued current. -/
def weightedCurrent (ρ : Polynomial ℝ) (U : CurrentPolynomialˣ)
    (ψ : ClPlus14) : CurrentPolynomial :=
  realDensity ρ * frameCurrent U ψ

/-- Right logarithmic derivative of the frame unit, without dividing by the density. -/
def rightConnection (U : CurrentPolynomialˣ) : CurrentPolynomial :=
  Polynomial.derivative (U : CurrentPolynomial) * (↑U⁻¹ : CurrentPolynomial)

@[simp] theorem derivative_realDensity (ρ : Polynomial ℝ) :
    Polynomial.derivative (realDensity ρ) = realDensity (Polynomial.derivative ρ) :=
  Polynomial.derivative_map ρ (algebraMap ℝ Cl14)

/-- Only the real density is central; no commutativity of Clifford coefficients is used. -/
theorem realDensity_commute (ρ : Polynomial ℝ) (p : CurrentPolynomial) :
    Commute (realDensity ρ) p := by
  induction ρ using Polynomial.induction_on' with
  | add ρ σ hρ hσ =>
      simpa only [realDensity, Polynomial.map_add] using hρ.add_left hσ
  | monomial n r =>
      change Commute ((Polynomial.monomial n r).map (algebraMap ℝ Cl14)) p
      rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
      have hr : Commute (Polynomial.C (algebraMap ℝ Cl14 r)) p :=
        Algebra.commutes r p
      exact hr.mul_left (Polynomial.commute_X_pow p n)

@[simp] theorem derivative_sourceCurrent (ψ : ClPlus14) :
    Polynomial.derivative (sourceCurrent ψ) = 0 :=
  Polynomial.derivative_C

/-- Differentiating the actual unit inverse follows from the polynomial product rule. -/
theorem derivative_unit_inv (U : CurrentPolynomialˣ) :
    Polynomial.derivative (↑U⁻¹ : CurrentPolynomial) =
      -((↑U⁻¹ : CurrentPolynomial) * Polynomial.derivative (U : CurrentPolynomial) *
        (↑U⁻¹ : CurrentPolynomial)) := by
  have hp :
      Polynomial.derivative (U : CurrentPolynomial) * (↑U⁻¹ : CurrentPolynomial) +
        (U : CurrentPolynomial) * Polynomial.derivative (↑U⁻¹ : CurrentPolynomial) = 0 := by
    simpa only [Polynomial.derivative_mul, Polynomial.derivative_one] using
      congrArg (fun p : CurrentPolynomial => Polynomial.derivative p) U.mul_inv
  have hm := congrArg (fun p : CurrentPolynomial => (↑U⁻¹ : CurrentPolynomial) * p) hp
  have hz :
      (↑U⁻¹ : CurrentPolynomial) * Polynomial.derivative (U : CurrentPolynomial) *
          (↑U⁻¹ : CurrentPolynomial) +
        Polynomial.derivative (↑U⁻¹ : CurrentPolynomial) = 0 := by
    simpa only [mul_add, ← mul_assoc, Units.inv_mul, one_mul, mul_zero] using hm
  exact eq_neg_of_add_eq_zero_right hz

/-- Exact formal connection law for the full native current. -/
theorem derivative_frameCurrent (U : CurrentPolynomialˣ) (ψ : ClPlus14) :
    Polynomial.derivative (frameCurrent U ψ) =
      rightConnection U * frameCurrent U ψ - frameCurrent U ψ * rightConnection U := by
  simp only [frameCurrent, rightConnection, Polynomial.derivative_mul,
    derivative_sourceCurrent, derivative_unit_inv, zero_mul, zero_add,
    mul_neg, sub_eq_add_neg, mul_assoc, Units.inv_mul_cancel_left]

/-- The density contribution is a genuine derivative, with no division hypothesis. -/
theorem derivative_weightedCurrent (ρ : Polynomial ℝ) (U : CurrentPolynomialˣ)
    (ψ : ClPlus14) :
    Polynomial.derivative (weightedCurrent ρ U ψ) =
      realDensity (Polynomial.derivative ρ) * frameCurrent U ψ +
        (rightConnection U * weightedCurrent ρ U ψ -
          weightedCurrent ρ U ψ * rightConnection U) := by
  have hc := (realDensity_commute ρ (rightConnection U)).eq
  dsimp only [weightedCurrent]
  rw [Polynomial.derivative_mul, derivative_realDensity, derivative_frameCurrent,
    mul_sub, ← mul_assoc (realDensity ρ) (rightConnection U) (frameCurrent U ψ), hc]
  simp only [mul_assoc]

/-- A normalized native even rotor gives a constant polynomial unit.
The second inverse law is derived from the existing native reversion theorem. -/
def constantRotorUnit (R : ClPlus14) (hR : R * reverseEven R = 1) :
    CurrentPolynomialˣ where
  val := Polynomial.C (R : Cl14)
  inv := Polynomial.C (reverseEven R : Cl14)
  val_inv := by
    have h : (R : Cl14) * (reverseEven R : Cl14) = 1 := congrArg Subtype.val hR
    simpa only [map_mul, map_one] using
      congrArg (Polynomial.C : Cl14 →+* CurrentPolynomial) h
  inv_val := by
    have h : (reverseEven R : Cl14) * (R : Cl14) = 1 :=
      congrArg Subtype.val ((reverseEven_mul_eq_mul_reverseEven R).trans hR)
    simpa only [map_mul, map_one] using
      congrArg (Polynomial.C : Cl14 →+* CurrentPolynomial) h

/-- Compatibility with the existing native spinor current, not a surrogate current. -/
theorem frameCurrent_constantRotorUnit (R ψ : ClPlus14)
    (hR : R * reverseEven R = 1) :
    frameCurrent (constantRotorUnit R hR) ψ = Polynomial.C (diracCurrent (R * ψ)) := by
  change Polynomial.C (R : Cl14) * Polynomial.C (diracCurrent ψ) *
      Polynomial.C (CliffordAlgebra.reverse (R : Cl14)) = _
  rw [diracCurrent_mul_left]
  simp only [map_mul]

@[simp] theorem frameCurrent_one (ψ : ClPlus14) :
    frameCurrent (1 : CurrentPolynomialˣ) ψ = sourceCurrent ψ := by
  simp [frameCurrent]

@[simp] theorem rightConnection_one :
    rightConnection (1 : CurrentPolynomialˣ) = 0 := by
  simp [rightConnection]

@[simp] theorem sourceCurrent_one :
    sourceCurrent (1 : ClPlus14) = Polynomial.C (gamma 0) := by
  simp [sourceCurrent, diracCurrent, sandwich]

/-- The formal variable has nonzero density derivative on the actual unit-spinor current. -/
theorem derivative_weightedCurrent_X_one :
    Polynomial.derivative
        (weightedCurrent Polynomial.X (1 : CurrentPolynomialˣ) (1 : ClPlus14)) =
      Polynomial.C (gamma 0) := by
  rw [derivative_weightedCurrent]
  simp [realDensity]

/-- Nonvanishing is certified by the existing calibrated time readout. -/
theorem derivative_weightedCurrent_X_one_ne_zero :
    Polynomial.derivative
        (weightedCurrent Polynomial.X (1 : CurrentPolynomialˣ) (1 : ClPlus14)) ≠ 0 := by
  rw [derivative_weightedCurrent_X_one, Polynomial.C_ne_zero]
  intro h
  have ht := congrArg HestenesCurrentReadout.timeCoefficient h
  have h10 : (1 : ℝ) = 0 := by simpa using ht
  exact one_ne_zero h10

end InfoGeometry.Canonical.HestenesPolynomialCurrentTransport

end

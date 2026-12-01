/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Geometry.SpinBoostWeightedConnection
import Mathlib.Algebra.DualNumber
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Nonzero dual-number consumers of integer-weight connection covariance

On the native dual numbers, `D(a + bε) = bε` is a nonzero real-linear
Leibniz derivation. The unit `u(a) = 1 + aε` has inverse `1 - aε`, and
`D(u(1)) = ε ≠ 0`. Weights `(2, -1)` and units `u(1), u(3)` produce a
nonzero inhomogeneous connection term. The transformed covariant derivative
of the section `u(1)` evaluates to `ε`, so both the derivation and the
covariance consumer have nonzero content.

This is a finite commutative coefficient-algebra example of the weighted
owner. It does not construct a global spinor bundle or an eth operator.
-/

noncomputable section

namespace InfoGeometry.Geometry.SpinBoostWeightedConnectionConsumer

open InfoGeometry.Geometry.AssociativeGaugeConnection
open InfoGeometry.Geometry.SpinBoostWeightedConnection

abbrev Coeff := DualNumber ℝ

/-- The grading derivation on the square-zero summand, using native linear maps. -/
def dilationDerivative : Module.End ℝ Coeff :=
  (TrivSqZeroExt.inrHom ℝ ℝ).comp (TrivSqZeroExt.sndHom ℝ ℝ)

@[simp] theorem dilationDerivative_apply (x : Coeff) :
    dilationDerivative x = TrivSqZeroExt.inr x.snd := rfl

/-- The derivative on the square-zero part obeys the actual product rule. -/
theorem dilationDerivative_isLeibniz : IsLeibniz dilationDerivative := by
  intro x y
  apply TrivSqZeroExt.ext <;> simp [DualNumber.snd_mul, add_comm]

/-- An explicitly constructed invertible element with a variable nilpotent part. -/
def infinitesimalUnit (a : ℝ) : Coeffˣ where
  val := (1, a)
  inv := (1, -a)
  val_inv := by
    apply TrivSqZeroExt.ext <;> simp [DualNumber.snd_mul]
  inv_val := by
    apply TrivSqZeroExt.ext <;> simp [DualNumber.snd_mul]

@[simp] theorem dilationDerivative_unit (a : ℝ) :
    dilationDerivative (infinitesimalUnit a : Coeff) = TrivSqZeroExt.inr a := rfl

theorem epsilon_ne_zero : (DualNumber.eps : Coeff) ≠ 0 := by
  intro h
  have h' := congrArg (fun z : Coeff => z.snd) h
  exact one_ne_zero (by simpa using h')

/-- The concrete gauge unit has a nonzero derivative. -/
theorem dilationDerivative_unit_one_ne_zero :
    dilationDerivative (infinitesimalUnit 1 : Coeff) ≠ 0 := by
  change (DualNumber.eps : Coeff) ≠ 0
  exact epsilon_ne_zero

/-- In particular, the underlying linear derivation is not the zero map. -/
theorem dilationDerivative_ne_zero : dilationDerivative ≠ 0 := by
  intro h
  apply dilationDerivative_unit_one_ne_zero
  rw [h, LinearMap.zero_apply]

/-- Its logarithmic derivative is computed from the actual inverse. -/
theorem logarithmicDerivative_unit (a : ℝ) :
    dilationDerivative (infinitesimalUnit a : Coeff) *
        (↑(infinitesimalUnit a)⁻¹ : Coeff) = TrivSqZeroExt.inr a := by
  apply TrivSqZeroExt.ext <;> simp [infinitesimalUnit, DualNumber.snd_mul]

/-- Zero initial potential acquires a nonzero derivative correction. -/
theorem gaugePotential_zero_unit (a : ℝ) :
    gaugePotential dilationDerivative 0 (infinitesimalUnit a) =
      -(TrivSqZeroExt.inr a : Coeff) := by
  simp only [gaugePotential, conjugate, mul_zero, zero_mul, zero_sub,
    logarithmicDerivative_unit]

/-- Both integer weights participate, including a negative weight. -/
theorem weighted_gauge_correction :
    (2 : ℤ) • gaugePotential dilationDerivative 0 (infinitesimalUnit 1) +
        (-1 : ℤ) • gaugePotential dilationDerivative 0 (infinitesimalUnit 3) =
      (DualNumber.eps : Coeff) := by
  rw [gaugePotential_zero_unit, gaugePotential_zero_unit]
  apply TrivSqZeroExt.ext <;> norm_num [DualNumber.eps]

theorem weighted_gauge_correction_ne_zero :
    (2 : ℤ) • gaugePotential dilationDerivative 0 (infinitesimalUnit 1) +
        (-1 : ℤ) • gaugePotential dilationDerivative 0 (infinitesimalUnit 3) ≠ 0 := by
  rw [weighted_gauge_correction]
  exact epsilon_ne_zero

/-- The same two-weight character evaluates to the inverse of `u(1)`. -/
theorem weighted_character_value :
    (weightCharacter 2 (-1) (infinitesimalUnit 1, infinitesimalUnit 3) : Coeff) =
      (infinitesimalUnit (-1) : Coeff) := by
  simp only [weightCharacter_apply, zpow_two, zpow_neg_one, Units.val_mul]
  apply TrivSqZeroExt.ext <;> norm_num [infinitesimalUnit, DualNumber.snd_mul]

/-- A nonzero consumer of the proved weighted connection covariance theorem. -/
theorem weighted_covariantDerivative_value :
    covariantDerivative dilationDerivative
        ((2 : ℤ) • gaugePotential dilationDerivative 0 (infinitesimalUnit 1) +
          (-1 : ℤ) • gaugePotential dilationDerivative 0 (infinitesimalUnit 3))
        ((weightCharacter 2 (-1) (infinitesimalUnit 1, infinitesimalUnit 3) : Coeff) *
          (infinitesimalUnit 1 : Coeff)) =
      (DualNumber.eps : Coeff) := by
  calc
    _ = (weightCharacter 2 (-1) (infinitesimalUnit 1, infinitesimalUnit 3) : Coeff) *
          covariantDerivative dilationDerivative
            ((2 : ℤ) • (0 : Coeff) + (-1 : ℤ) • (0 : Coeff))
            (infinitesimalUnit 1 : Coeff) :=
      weighted_covariantDerivative_intertwine dilationDerivative
        dilationDerivative_isLeibniz 2 (-1) 0 0
        (infinitesimalUnit 1) (infinitesimalUnit 3) (infinitesimalUnit 1 : Coeff)
    _ = _ := by
      rw [weighted_character_value]
      apply TrivSqZeroExt.ext <;>
        norm_num [covariantDerivative_apply, infinitesimalUnit, DualNumber.eps,
          DualNumber.snd_mul]

theorem weighted_covariantDerivative_ne_zero :
    covariantDerivative dilationDerivative
        ((2 : ℤ) • gaugePotential dilationDerivative 0 (infinitesimalUnit 1) +
          (-1 : ℤ) • gaugePotential dilationDerivative 0 (infinitesimalUnit 3))
        ((weightCharacter 2 (-1) (infinitesimalUnit 1, infinitesimalUnit 3) : Coeff) *
          (infinitesimalUnit 1 : Coeff)) ≠ 0 := by
  rw [weighted_covariantDerivative_value]
  exact epsilon_ne_zero

end InfoGeometry.Geometry.SpinBoostWeightedConnectionConsumer

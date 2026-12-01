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

/-- Real scalars commute with dual-number multiplication. On this pin the
`Algebra ℝ Coeff` scalar action is not reducibly the native `TrivSqZeroExt`
action used by `Module ℝ Coeff`, so the instance is proved componentwise. -/
instance coeffSMulCommClass : SMulCommClass ℝ Coeff Coeff where
  smul_comm r x y := by
    change ((r * (x.fst * y.fst), r * (x.fst * y.snd + x.snd * y.fst)) : Coeff) =
      ((x.fst * (r * y.fst), x.fst * (r * y.snd) + x.snd * (r * y.fst)) : Coeff)
    congr 1 <;> ring

private theorem fst_two : TrivSqZeroExt.fst (2 : Coeff) = 2 := rfl

/-- The grading derivation on the square-zero summand, using native linear maps. -/
def dilationDerivative : Module.End ℝ Coeff :=
  (TrivSqZeroExt.inrHom ℝ ℝ).comp (TrivSqZeroExt.sndHom ℝ ℝ)

@[simp] theorem dilationDerivative_apply (x : Coeff) :
    dilationDerivative x = TrivSqZeroExt.inr x.snd := rfl

/-- The derivative on the square-zero part obeys the actual product rule. -/
theorem dilationDerivative_isLeibniz : IsLeibniz dilationDerivative := by
  intro x y
  apply TrivSqZeroExt.ext <;> simp [add_comm]

/-- An explicitly constructed invertible element with a variable nilpotent part. -/
def infinitesimalUnit (a : ℝ) : Coeffˣ where
  val := (1, a)
  inv := (1, -a)
  val_inv := by
    change ((1 * 1, 1 * -a + a * 1) : Coeff) = ((1, 0) : Coeff)
    congr 1 <;> ring
  inv_val := by
    change ((1 * 1, 1 * a + -a * 1) : Coeff) = ((1, 0) : Coeff)
    congr 1 <;> ring

@[simp] theorem dilationDerivative_unit (a : ℝ) :
    dilationDerivative (infinitesimalUnit a : Coeff) = TrivSqZeroExt.inr a := rfl

private theorem infinitesimalUnit_val (a : ℝ) :
    (infinitesimalUnit a : Coeff) = ((1, a) : Coeff) := rfl

private theorem infinitesimalUnit_inv_val (a : ℝ) :
    (↑(infinitesimalUnit a)⁻¹ : Coeff) = ((1, -a) : Coeff) := rfl

theorem epsilon_ne_zero : (DualNumber.eps : Coeff) ≠ 0 := by
  intro h
  have h' := congrArg TrivSqZeroExt.snd h
  simp [DualNumber.snd_eps] at h'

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
  rw [dilationDerivative_unit, infinitesimalUnit_inv_val]
  change ((0 * 1, 0 * -a + a * 1) : Coeff) = ((0, a) : Coeff)
  congr 1 <;> ring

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
  apply TrivSqZeroExt.ext
  · simp
  · simp [fst_two]
    norm_num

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
  simp only [infinitesimalUnit_val, infinitesimalUnit_inv_val]
  change ((1 * 1 * 1, (1 * 1) * -3 + (1 * 1 + 1 * 1) * 1) : Coeff) = ((1, -1) : Coeff)
  congr 1 <;> norm_num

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
      simp only [covariantDerivative_apply, dilationDerivative_unit, smul_zero, add_zero,
        zero_mul]
      simp only [infinitesimalUnit_val]
      change ((1 * 0, 1 * 1 + -1 * 0) : Coeff) = ((0, 1) : Coeff)
      congr 1 <;> ring

theorem weighted_covariantDerivative_ne_zero :
    covariantDerivative dilationDerivative
        ((2 : ℤ) • gaugePotential dilationDerivative 0 (infinitesimalUnit 1) +
          (-1 : ℤ) • gaugePotential dilationDerivative 0 (infinitesimalUnit 3))
        ((weightCharacter 2 (-1) (infinitesimalUnit 1, infinitesimalUnit 3) : Coeff) *
          (infinitesimalUnit 1 : Coeff)) ≠ 0 := by
  rw [weighted_covariantDerivative_value]
  exact epsilon_ne_zero

end InfoGeometry.Geometry.SpinBoostWeightedConnectionConsumer

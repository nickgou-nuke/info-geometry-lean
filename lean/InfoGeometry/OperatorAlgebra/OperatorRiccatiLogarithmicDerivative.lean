/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NoncommRing

/-!
# Noncommutative Riccati equations from actual logarithmic derivatives

The negative right logarithmic derivative is `P = -(Y' * Y⁻¹)`.
It is defined using Mathlib's ordinary derivative and ring inverse, with
multiplication order retained in a potentially noncommutative normed algebra.
At a unit value of `Y`, the native inverse derivative gives
`P' = P² - Y'' * Y⁻¹`. Consequently `P' = P² + Q` is equivalent to
`Y'' = -(Q * Y)` under the stated differentiability hypotheses.

The product-frame formula derives the inhomogeneous gauge term from the
ordinary product rule. No commutation of `Y`, its derivatives, or `Q` is
assumed. This is a local change of variables on the invertible chart; it
asserts neither existence of solutions nor focusing, peeling, Einstein,
or Newman--Penrose field equations.
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.OperatorRiccatiLogarithmicDerivative

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The order is derivative followed by inverse, with the optical minus sign.
The defining expression is total, while the derivative theorems below require
that the frame value be a unit. -/
def negativeRightLogarithmicDerivative (Y : ℝ → A) (t : ℝ) : A :=
  -(deriv Y t * Ring.inverse (Y t))

/-- Differentiating a product of frames gives the ordered inhomogeneous
connection transformation, including the derivative of the moving frame. -/
theorem negativeRightLogarithmicDerivative_mul
    {G Y : ℝ → A} {t : ℝ}
    (hG : DifferentiableAt ℝ G t) (hY : DifferentiableAt ℝ Y t)
    (hGu : IsUnit (G t)) (hYu : IsUnit (Y t)) :
    negativeRightLogarithmicDerivative (fun s => G s * Y s) t =
      G t * negativeRightLogarithmicDerivative Y t * Ring.inverse (G t) -
        deriv G t * Ring.inverse (G t) := by
  have hproduct := hG.hasDerivAt.mul hY.hasDerivAt
  change HasDerivAt (fun s : ℝ => G s * Y s)
    (deriv G t * Y t + G t * deriv Y t) t at hproduct
  have hcancel :
      deriv G t * Y t * (Ring.inverse (Y t) * Ring.inverse (G t)) =
        deriv G t * Ring.inverse (G t) := by
    calc
      _ = deriv G t * (Y t * Ring.inverse (Y t)) * Ring.inverse (G t) := by
        noncomm_ring
      _ = _ := by rw [Ring.mul_inverse_cancel _ hYu, mul_one]
  simp only [negativeRightLogarithmicDerivative]
  rw [hproduct.deriv, Ring.inverse_mul (Or.inl hGu), add_mul, hcancel]
  noncomm_ring

variable [CompleteSpace A]

/-- The native Fréchet inverse rule composed with an actual differentiable
curve. Both copies of the inverse retain their noncommutative order. -/
theorem hasDerivAt_ringInverse_curve
    {Y : ℝ → A} {v : A} {t : ℝ}
    (hY : HasDerivAt Y v t) (hYu : IsUnit (Y t)) :
    HasDerivAt (fun s : ℝ => Ring.inverse (Y s))
      (-(Ring.inverse (Y t) * v * Ring.inverse (Y t))) t := by
  obtain ⟨u, hu⟩ := hYu
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t hY hu
  change HasDerivAt (fun s : ℝ => Ring.inverse (Y s))
    (-((↑u⁻¹ : A) * v * (↑u⁻¹ : A))) t at h
  have hinv : Ring.inverse (Y t) = (↑u⁻¹ : A) := by
    rw [← hu, Ring.inverse_unit]
  exact h.congr_deriv (by rw [hinv])

/-- Differentiate the actual negative right logarithmic derivative.
The acceleration stays on the left of the inverse. -/
theorem hasDerivAt_negativeRightLogarithmicDerivative
    {Y : ℝ → A} {w : A} {t : ℝ}
    (hY : DifferentiableAt ℝ Y t)
    (hY' : HasDerivAt (deriv Y) w t) (hYu : IsUnit (Y t)) :
    HasDerivAt (negativeRightLogarithmicDerivative Y)
      (negativeRightLogarithmicDerivative Y t ^ 2 - w * Ring.inverse (Y t)) t := by
  have hinv := hasDerivAt_ringInverse_curve hY.hasDerivAt hYu
  have h := (hY'.mul hinv).neg
  change HasDerivAt (fun s : ℝ => -(deriv Y s * Ring.inverse (Y s)))
    (-(w * Ring.inverse (Y t) +
      deriv Y t * -(Ring.inverse (Y t) * deriv Y t * Ring.inverse (Y t)))) t at h
  exact h.congr_deriv (by
    simp only [negativeRightLogarithmicDerivative, pow_two]
    noncomm_ring)

/-- A second-order equation on an invertible frame gives the Riccati equation
by a proved change of variables, not by a supplied Riccati field. -/
theorem hasDerivAt_riccati_of_secondOrder
    {Y : ℝ → A} {Q : A} {t : ℝ}
    (hY : DifferentiableAt ℝ Y t)
    (hY' : HasDerivAt (deriv Y) (-(Q * Y t)) t) (hYu : IsUnit (Y t)) :
    HasDerivAt (negativeRightLogarithmicDerivative Y)
      (negativeRightLogarithmicDerivative Y t ^ 2 + Q) t := by
  apply (hasDerivAt_negativeRightLogarithmicDerivative hY hY' hYu).congr_deriv
  rw [neg_mul, mul_assoc, Ring.mul_inverse_cancel _ hYu, mul_one,
    sub_neg_eq_add]

/-- The local second-order and Riccati equations are equivalent on the unit
chart. The derivative of `Y` is itself assumed differentiable at this point;
no existence or extension across a singular frame is asserted. -/
theorem riccati_iff_secondOrder
    {Y : ℝ → A} {Q : A} {t : ℝ}
    (hY : DifferentiableAt ℝ Y t)
    (hY' : DifferentiableAt ℝ (deriv Y) t) (hYu : IsUnit (Y t)) :
    HasDerivAt (negativeRightLogarithmicDerivative Y)
        (negativeRightLogarithmicDerivative Y t ^ 2 + Q) t ↔
      HasDerivAt (deriv Y) (-(Q * Y t)) t := by
  constructor
  · intro hP
    have hformula := hasDerivAt_negativeRightLogarithmicDerivative
      hY hY'.hasDerivAt hYu
    have heq := hformula.unique hP
    have heq' :
        negativeRightLogarithmicDerivative Y t ^ 2 +
            -(deriv (deriv Y) t * Ring.inverse (Y t)) =
          negativeRightLogarithmicDerivative Y t ^ 2 + Q := by
      simpa only [sub_eq_add_neg] using heq
    have hneg := add_left_cancel heq'
    have hmul := congrArg (fun z : A => z * Y t) hneg
    rw [neg_mul, mul_assoc, Ring.inverse_mul_cancel _ hYu, mul_one] at hmul
    have hw : deriv (deriv Y) t = -(Q * Y t) := by
      simpa only [neg_neg] using congrArg Neg.neg hmul
    exact hY'.hasDerivAt.congr_deriv hw
  · exact fun h => hasDerivAt_riccati_of_secondOrder hY h hYu

end InfoGeometry.OperatorAlgebra.OperatorRiccatiLogarithmicDerivative

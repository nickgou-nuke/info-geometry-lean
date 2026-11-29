/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.ConjugateReflectionLogDeriv
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Circle periods of a reflected pair of positive logarithmic poles

These are native contour integrals, not supplied residue bookkeeping. The
integrand is the explicit pair of inverse terms, and is also identified with
the actual `logDeriv` of its quadratic polynomial on the integration circle.
Each term contributes `2 * π * I`. If the two roots coincide, the same formula
describes a double root; no simplicity assertion is made in that case.

The exponential of the period is `1`. This calculation concerns an explicit
single-valued polynomial on the complex plane; it does not compute global
holonomy on a nonorientable surface or locate actual xi zeros.
-/

noncomputable section

open Complex Metric

namespace InfoGeometry.Analysis.PairedPoleCircleIntegral

open InfoGeometry.Arithmetic.ZetaCoordinateSymmetry
open InfoGeometry.Analysis.ConjugateReflectionLogDeriv

private theorem inverse_circleIntegrable_of_mem_ball {a c : ℂ} {R : ℝ}
    (ha : a ∈ ball c R) : CircleIntegrable (fun z => (z - a)⁻¹) c R := by
  have hR : 0 < R := dist_nonneg.trans_lt (mem_ball.mp ha)
  apply circleIntegrable_sub_inv_iff.mpr
  right
  intro hs
  have hdist := mem_sphere.mp hs
  rw [abs_of_pos hR] at hdist
  exact (ne_of_lt (mem_ball.mp ha)) hdist

/-- A circle enclosing both inverse contributions has period `4 * π * I`. -/
theorem pairedZeroLogDeriv_circleIntegral {ρ c : ℂ} {R : ℝ}
    (hρ : ρ ∈ ball c R) (hτρ : antiunitaryCriticalReflection ρ ∈ ball c R) :
    (∮ z in C(c, R), pairedZeroLogDeriv ρ z) = (4 * Real.pi * I : ℂ) := by
  unfold pairedZeroLogDeriv
  rw [circleIntegral.integral_add
    (inverse_circleIntegrable_of_mem_ball hρ)
    (inverse_circleIntegrable_of_mem_ball hτρ),
    circleIntegral.integral_sub_inv_of_mem_ball hρ,
    circleIntegral.integral_sub_inv_of_mem_ball hτρ]
  ring

/-- The same period for the native logarithmic derivative of the paired polynomial. -/
theorem logDeriv_pairedPolynomial_circleIntegral {ρ c : ℂ} {R : ℝ}
    (hρ : ρ ∈ ball c R) (hτρ : antiunitaryCriticalReflection ρ ∈ ball c R) :
    (∮ z in C(c, R), logDeriv (pairedPolynomial ρ) z) = (4 * Real.pi * I : ℂ) := by
  have hR : 0 < R := dist_nonneg.trans_lt (mem_ball.mp hρ)
  calc
    (∮ z in C(c, R), logDeriv (pairedPolynomial ρ) z) =
        ∮ z in C(c, R), pairedZeroLogDeriv ρ z := by
      apply circleIntegral.integral_congr hR.le
      intro z hz
      apply logDeriv_pairedPolynomial
      · intro heq
        subst z
        exact (ne_of_lt (mem_ball.mp hρ)) (mem_sphere.mp hz)
      · intro heq
        subst z
        exact (ne_of_lt (mem_ball.mp hτρ)) (mem_sphere.mp hz)
    _ = (4 * Real.pi * I : ℂ) := pairedZeroLogDeriv_circleIntegral hρ hτρ

/-- Integer multiples of this explicit logarithmic period exponentiate to `1`. -/
theorem exp_int_mul_logDeriv_pairedPolynomial_circleIntegral (m : ℤ)
    {ρ c : ℂ} {R : ℝ}
    (hρ : ρ ∈ ball c R) (hτρ : antiunitaryCriticalReflection ρ ∈ ball c R) :
    Complex.exp ((m : ℂ) * (∮ z in C(c, R), logDeriv (pairedPolynomial ρ) z)) = 1 := by
  rw [logDeriv_pairedPolynomial_circleIntegral hρ hτρ]
  have hperiod : (m : ℂ) * (4 * Real.pi * I : ℂ) =
      ((2 * m : ℤ) : ℂ) * (2 * Real.pi * I : ℂ) := by
    push_cast
    ring
  rw [hperiod]
  exact Complex.exp_int_mul_two_pi_mul_I (2 * m)

/-- The exponential period is trivial for every root location enclosed by the circle. -/
theorem exp_logDeriv_pairedPolynomial_circleIntegral {ρ c : ℂ} {R : ℝ}
    (hρ : ρ ∈ ball c R) (hτρ : antiunitaryCriticalReflection ρ ∈ ball c R) :
    Complex.exp (∮ z in C(c, R), logDeriv (pairedPolynomial ρ) z) = 1 := by
  simpa using exp_int_mul_logDeriv_pairedPolynomial_circleIntegral 1 hρ hτρ

end InfoGeometry.Analysis.PairedPoleCircleIntegral

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.NumberTheory.LSeries.Dirichlet
import InfoGeometry.Algebra.FiniteSpinAlgebra

/-!
# Actual von Mangoldt logarithmic derivative of `riemannZeta`

This owner exposes Mathlib's convergent-half-plane theorem at the repository
boundary.  It does not assert analytic continuation, an explicit formula, or
any zero-counting statement.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.ActualRiemannZetaVonMangoldtBridge

open scoped LSeries.notation
open ArithmeticFunction

def actualRiemannZetaLogDerivative (s : ℂ) : ℂ :=
  -deriv riemannZeta s / riemannZeta s

/-- The repository's von-Mangoldt sign convention is the negative of
Mathlib's native logarithmic derivative. -/
theorem actualRiemannZetaLogDerivative_eq_neg_logDeriv (s : ℂ) :
    actualRiemannZetaLogDerivative s = -logDeriv riemannZeta s := by
  simp [actualRiemannZetaLogDerivative, logDeriv, neg_div]

theorem vonMangoldt_LSeries_eq_actualRiemannZetaLogDerivative
    {s : ℂ} (hs : 1 < s.re) :
    L ↗Λ s = actualRiemannZetaLogDerivative s := by
  simpa [actualRiemannZetaLogDerivative] using
    (LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs)

theorem actualRiemannZetaLogDerivative_eq_vonMangoldt_LSeries
    {s : ℂ} (hs : 1 < s.re) :
    actualRiemannZetaLogDerivative s = L ↗Λ s := by
  exact (vonMangoldt_LSeries_eq_actualRiemannZetaLogDerivative hs).symm

/-- The von Mangoldt arithmetic function has no Dirichlet-convolution right
inverse: evaluating a proposed identity at `1` gives `0 = 1`. -/
theorem vonMangoldt_has_no_dirichlet_convolution_right_inverse :
    ¬ ∃ g : ArithmeticFunction ℝ,
      ArithmeticFunction.vonMangoldt * g = 1 := by
  rintro ⟨g, hg⟩
  have h₁ := congrArg (fun f : ArithmeticFunction ℝ => f 1) hg
  rw [ArithmeticFunction.mul_apply_one,
    ArithmeticFunction.vonMangoldt_apply_one] at h₁
  rw [zero_mul] at h₁
  exact zero_ne_one h₁

end InfoGeometry.Arithmetic.ActualRiemannZetaVonMangoldtBridge

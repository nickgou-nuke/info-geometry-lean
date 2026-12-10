/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.NoncommutativePowerDerivative
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.RelativeSurprisalRadonNikodymBridge
import InfoGeometry.Canonical.RelativeSurprisalJacobianCocycleBridge
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Native analytic logarithmic derivatives

This owner uses Mathlib's `logDeriv` for scalar analytic statements. The
noncommutative unit-valued derivative remains in
`OperatorAlgebra.DerivationRightLogarithmicForm`, while finite-matrix Jacobi
projection remains in `Analysis.FiniteMatrixJacobiDerivative` and
`Analysis.NoncommutativeJacobiLiouvilleFlow`.
-/

noncomputable section

namespace InfoGeometry.Analysis.LogarithmicDerivativeBridge

/-- On the real line, the derivative of `log |f|` is Mathlib's native
logarithmic derivative wherever the value is nonzero. -/
theorem hasDerivAt_real_log_eq_logDeriv {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivAt f f' t) (hne : f t ≠ 0) :
    HasDerivAt (fun s => Real.log (f s)) (logDeriv f t) t := by
  rw [logDeriv_apply, hf.deriv]
  exact hf.log hne

/-- Pullback of Mathlib's logarithmic derivative under the affine throat map
`z ↦ 1 - z`; no branch of a complex logarithm is involved. -/
theorem logDeriv_one_sub_pullback
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f : 𝕜 → 𝕜} {z : 𝕜}
    (hf : DifferentiableAt 𝕜 f (1 - z)) :
    logDeriv (fun w : 𝕜 => f (1 - w)) z = -logDeriv f (1 - z) := by
  have hg : DifferentiableAt 𝕜 (fun w : 𝕜 => (1 : 𝕜) - w) z := by
    fun_prop
  have h := logDeriv_comp hf hg
  have hderiv : deriv (fun w : 𝕜 => (1 : 𝕜) - w) z = -1 := by
    simp
  change logDeriv (f ∘ fun w : 𝕜 => (1 : 𝕜) - w) z = _ at h
  rw [hderiv] at h
  simpa only [Function.comp_def, mul_neg_one] using h

/-- A reflection-symmetric function has an antisymmetric logarithmic
derivative. -/
theorem logDeriv_reflection_antisymmetric
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f : 𝕜 → 𝕜} (hsym : ∀ z, f (1 - z) = f z)
    {z : 𝕜} (hf : DifferentiableAt 𝕜 f (1 - z)) :
    logDeriv f (1 - z) = -logDeriv f z := by
  have h := logDeriv_one_sub_pullback (f := f) (z := z) hf
  have hfun : (fun w : 𝕜 => f (1 - w)) = f := funext hsym
  rw [hfun] at h
  have h' := congrArg Neg.neg h.symm
  simpa using h'

/-- At the fixed point of the reflection, the logarithmic derivative vanishes.
The theorem uses the totalized derivative quotient, so it needs no nonzero-value
assumption; nonvanishing is required only when interpreting it as `d(log f)`. -/
theorem logDeriv_at_reflection_fixedPoint_eq_zero
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {f : 𝕜 → 𝕜} (hsym : ∀ z, f (1 - z) = f z)
    (hf : DifferentiableAt 𝕜 f (1 - (1 / 2 : 𝕜))) :
    logDeriv f (1 / 2 : 𝕜) = 0 := by
  have h := logDeriv_reflection_antisymmetric hsym hf
  have hfixed : (1 : 𝕜) - (1 / 2 : 𝕜) = (1 / 2 : 𝕜) := by ring
  rw [hfixed] at h
  have hzero : (2 : 𝕜) * logDeriv f (1 / 2 : 𝕜) = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)

end InfoGeometry.Analysis.LogarithmicDerivativeBridge

end noncomputable section

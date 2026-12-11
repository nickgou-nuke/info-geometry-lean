/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
set_option autoImplicit false

/-!
# Scalar Burg vs BKM second derivatives and `Im(-1/τ)`

Universal, definition-backed scalar micro-lemmas separating the
Siegel–Bergman/Burg Hessian of `-log y` (`1/y²`) from the BKM Hessian of
`y * log y` (`1/y`) for all `y > 0`, `y ≠ 1`, together with the exact
imaginary-part inversion formula `Im(-1/τ) = Im τ / ((Re τ)² + (Im τ)²)`.

Zero new types/structures/defs: pure theorems over `ℝ` and `ℂ`.
-/

open Real Complex Filter
open scoped Topology

namespace InfoGeometry.Analysis.BurgBKMLogSecondDeriv

/-- Second derivative of `-log y` is `1/y²` (Burg / Siegel–Bergman Hessian of `-ln`). -/
theorem secondDeriv_neg_log {y : ℝ} (hy : y ≠ 0) :
    deriv (deriv (fun x => -Real.log x)) y = (y ^ 2)⁻¹ := by
  have hfun : deriv (fun t => -Real.log t) =ᶠ[𝓝 y] (fun t => -t⁻¹) := by
    filter_upwards [eventually_ne_nhds hy] with x hx
    exact ((hasDerivAt_log hx).neg).deriv
  rw [hfun.deriv_eq]
  simpa using ((hasDerivAt_inv hy).neg).deriv

/-- Second derivative of `y * log y` is `1/y` (BKM Hessian of `y ln y`). -/
theorem secondDeriv_mul_log {y : ℝ} (hy : y ≠ 0) :
    deriv (deriv (fun x => x * Real.log x)) y = y⁻¹ := by
  have hfun : deriv (fun t => t * Real.log t) =ᶠ[𝓝 y] (fun t => Real.log t + 1) := by
    filter_upwards [eventually_ne_nhds hy] with x hx
    have hd : deriv (fun t => t * Real.log t) x = 1 * Real.log x + x * x⁻¹ :=
      ((hasDerivAt_id' x).mul (hasDerivAt_log hx)).deriv
    rw [hd, mul_inv_cancel₀ hx]
    ring
  rw [hfun.deriv_eq]
  exact ((hasDerivAt_log hy).add_const 1).deriv

/-- Burg vs BKM second derivatives differ for every `y > 0`, `y ≠ 1`. -/
theorem burg_bkm_secondDeriv_ne {y : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) :
    deriv (deriv (fun x => -Real.log x)) y ≠
      deriv (deriv (fun x => x * Real.log x)) y := by
  rw [secondDeriv_neg_log hy.ne', secondDeriv_mul_log hy.ne']
  intro h
  apply hy1
  have h2 : y ^ 2 = y := by
    have h3 := congrArg (·⁻¹) h
    simp only [inv_inv] at h3
    exact h3
  nlinarith [h2, hy]

/-- `Im(-1/τ) = Im τ / ((Re τ)² + (Im τ)²)` for any `τ : ℂ` (at `0`, both sides are `0`). -/
theorem neg_one_div_im {τ : ℂ} :
    (-1 / τ).im = τ.im / (τ.re ^ 2 + τ.im ^ 2) := by
  have h : (-1 : ℂ) / τ = -(τ⁻¹) := by rw [div_eq_mul_inv, neg_mul, one_mul]
  rw [h, Complex.neg_im, Complex.inv_im, Complex.normSq_apply]
  simp [neg_div, sq]

end InfoGeometry.Analysis.BurgBKMLogSecondDeriv

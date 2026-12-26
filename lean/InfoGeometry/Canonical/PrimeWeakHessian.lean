/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.PrimeDiracMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.PrimeWeakHessian
open MeasureTheory intervalIntegral ArithmeticFunction PrimeDiracMeasure
open scoped ArithmeticFunction

/-- Weak second derivative of the positive-part primitive, tested over
an interval containing the atom and the support of the test. -/
theorem hinge_weak_hessian (a t b : ℝ) (hat : a ≤ t) (htb : t ≤ b)
    (f f' f'' : ℝ → ℝ)
    (h₁ : ∀ x, HasDerivAt f (f' x) x)
    (h₂ : ∀ x, HasDerivAt f' (f'' x) x)
    (hc : Continuous f'') (hb : f b = 0) (hb' : f' b = 0) :
    (∫ x in a..b, max (x-t) 0 * f'' x) = f t := by
  have hcont : Continuous (fun x => max (x-t) 0 * f'' x) :=
    ((continuous_id.sub continuous_const).max continuous_const).mul hc
  rw [← integral_add_adjacent_intervals (hcont.intervalIntegrable a t) (hcont.intervalIntegrable t b)]
  have hleft : (∫ x in a..t, max (x-t) 0 * f'' x) = 0 := by
    calc
      _ = ∫ x in a..t, (0:ℝ) := by
        apply integral_congr
        intro x hx
        rw [Set.uIcc_of_le hat] at hx
        change max (x-t) 0 * f'' x = 0
        rw [max_eq_right (sub_nonpos.mpr hx.2), zero_mul]
      _ = 0 := by simp
  rw [hleft, zero_add]
  have hright : (∫ x in t..b, max (x-t) 0 * f'' x) =
      ∫ x in t..b, (x-t)*f'' x := by
    apply integral_congr
    intro x hx
    rw [Set.uIcc_of_le htb] at hx
    change max (x-t) 0 * f'' x = (x-t)*f'' x
    rw [max_eq_left (sub_nonneg.mpr hx.1)]
  rw [hright]
  have hf' : Continuous f' := continuous_iff_continuousAt.mpr fun x => (h₂ x).continuousAt
  have hi := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun x : ℝ => x-t) (v := f') (u' := fun _ => 1) (v' := f'')
    (continuous_id.sub continuous_const).continuousOn hf'.continuousOn
    (fun x _ => by simpa using (hasDerivAt_id x).sub_const t)
    (fun x _ => h₂ x) (continuous_const.intervalIntegrable t b) (hc.intervalIntegrable t b)
  rw [hi]
  simp only [hb', mul_zero, sub_self, zero_mul, sub_zero, one_mul, zero_sub]
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => h₁ x) (hf'.intervalIntegrable t b), hb]
  ring

def logPrimitive (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, Λ n * max (x-logLength n) 0

/-- The finite log-prime comb really is the weak Hessian of its convex primitive. -/
theorem logPrimitive_weak_hessian (N : ℕ) (a b : ℝ)
    (hs : ∀ n < N, a ≤ logLength n ∧ logLength n ≤ b)
    (f f' f'' : ℝ → ℝ) (h₁ : ∀ x, HasDerivAt f (f' x) x)
    (h₂ : ∀ x, HasDerivAt f' (f'' x) x)
    (hc : Continuous f'') (hb : f b = 0) (hb' : f' b = 0) :
    (∫ x in a..b, logPrimitive N x * f'' x) =
    ∑ n ∈ Finset.range N, Λ n * f (logLength n) := by
  simp only [logPrimitive, Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [intervalIntegral.integral_const_mul, hinge_weak_hessian a (logLength n) b
      (hs n (Finset.mem_range.mp hn)).1 (hs n (Finset.mem_range.mp hn)).2 f f' f'' h₁ h₂ hc hb hb']
  · intro n hn
    exact (continuous_const.mul (((continuous_id.sub continuous_const).max continuous_const).mul hc)).intervalIntegrable a b

theorem logPrimitive_convex (N : ℕ) : ConvexOn ℝ Set.univ (logPrimitive N) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul, logPrimitive, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n hn
  have h : max (a*x+b*y-logLength n) 0 ≤
      a*max (x-logLength n) 0+b*max (y-logLength n) 0 := by
    apply max_le
    · have h1 := mul_le_mul_of_nonneg_left (le_max_left (x-logLength n) 0) ha
      have h2 := mul_le_mul_of_nonneg_left (le_max_left (y-logLength n) 0) hb
      calc
        a*x+b*y-logLength n = a*(x-logLength n)+b*(y-logLength n) := by
          linear_combination logLength n * hab
        _ ≤ _ := add_le_add h1 h2
    · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
  calc
    Λ n * max (a*x+b*y-logLength n) 0 ≤
        Λ n * (a*max (x-logLength n) 0+b*max (y-logLength n) 0) :=
      mul_le_mul_of_nonneg_left h vonMangoldt_nonneg
    _ = _ := by ring

end InfoGeometry.Canonical.PrimeWeakHessian

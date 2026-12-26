/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ModularLogarithmicMean
open MeasureTheory intervalIntegral Set
open scoped Topology

/-- Entire exponential divided difference on the real axis, regular at zero. -/
def exprel (x : ℝ) : ℝ := dslope Real.exp 0 x

@[simp] theorem exprel_zero : exprel 0 = 1 := by
  simp [exprel]

theorem exprel_ne_zero_formula {x : ℝ} (hx : x ≠ 0) :
    exprel x = (Real.exp x-1)/x := by
  rw [exprel, dslope_of_ne _ hx, slope_def_field, sub_zero, Real.exp_zero]

theorem exprel_continuous : Continuous exprel := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    exact continuousAt_dslope_same.mpr Real.differentiableAt_exp
  · exact (continuousAt_dslope_of_ne hx).mpr Real.continuous_exp.continuousAt

theorem exprel_mul (x : ℝ) : x * exprel x = Real.exp x-1 := by
  by_cases hx : x=0
  · simp [hx]
  · rw [exprel_ne_zero_formula hx]
    field_simp

theorem exprel_integral (x : ℝ) : exprel x = ∫ t : ℝ in (0:ℝ)..1, Real.exp (t*x) := by
  by_cases hx : x=0
  · simp [hx]
  · rw [exprel_ne_zero_formula hx]
    have hd (t : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (s*x)/x) (Real.exp (t*x)) t := by
      have hh := ((((hasDerivAt_id t).mul_const x).exp).div_const x)
      convert hh using 1
      · rfl
      · simp [id]
        field_simp
    have hc : Continuous (fun t : ℝ => Real.exp (t*x)) :=
      Real.continuous_exp.comp (continuous_id.mul continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
    simp
    ring

theorem exprel_pos (x : ℝ) : 0 < exprel x := by
  rw [exprel_integral]
  apply intervalIntegral.integral_pos zero_lt_one
  · exact (Real.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn
  · exact fun _ _ => (Real.exp_pos _).le
  · exact ⟨0,left_mem_Icc.mpr zero_le_one,Real.exp_pos _⟩

/-- The logarithmic mean in faithful positive coordinates. -/
def logMean (a b : ℝ) : ℝ := b * exprel (Real.log a-Real.log b)

theorem logMean_same (a : ℝ) : logMean a a = a := by
  simp [logMean]

theorem logMean_pos {a b : ℝ} (hb : 0 < b) : 0 < logMean a b :=
  mul_pos hb (exprel_pos _)

theorem logMean_formula {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    logMean a b = (a-b)/(Real.log a-Real.log b) := by
  have hn : Real.log a-Real.log b ≠ 0 := by
    intro h
    have hh := congrArg Real.exp (sub_eq_zero.mp h)
    rw [Real.exp_log ha, Real.exp_log hb] at hh
    exact hab hh
  unfold logMean
  rw [exprel_ne_zero_formula hn, Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
  field_simp [hb.ne']

theorem logMean_symm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : logMean a b = logMean b a := by
  by_cases h : a=b
  · rw [h]
  · rw [logMean_formula ha hb h, logMean_formula hb ha (Ne.symm h)]
    have hn : Real.log a ≠ Real.log b := by
      intro he
      have hh := congrArg Real.exp he
      rw [Real.exp_log ha, Real.exp_log hb] at hh
      exact h hh
    field_simp [sub_ne_zero.mpr hn, sub_ne_zero.mpr (Ne.symm hn)]
    ring

theorem logMean_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logMean a b = ∫ t : ℝ in (0:ℝ)..1, a^t * b^(1-t) := by
  unfold logMean
  rw [exprel_integral, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  change b * Real.exp (t*(Real.log a-Real.log b)) = a^t * b^(1-t)
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, ← Real.exp_add]
  calc b * Real.exp (t*(Real.log a-Real.log b)) =
      Real.exp (Real.log b+t*(Real.log a-Real.log b)) := by rw [Real.exp_add, Real.exp_log hb]
    _ = _ := by congr 1; ring

theorem logMean_mul_logdiff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.log a-Real.log b)*logMean a b = a-b := by
  unfold logMean
  rw [← mul_left_comm, exprel_mul, Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
  field_simp [hb.ne']

end InfoGeometry.Canonical.ModularLogarithmicMean

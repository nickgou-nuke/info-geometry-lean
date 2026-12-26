/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-!
# Absolute cosine over one period

Split at π/2, use the sign of cosine on each half, and transport the
result to every translated interval of length π.
-/
noncomputable section
namespace InfoGeometry.Analysis.AbsoluteCosineIntegral

open Real intervalIntegral

theorem abs_cos_periodic : Function.Periodic (fun x : ℝ => |cos x|) π := by
  intro x
  simp [cos_add_pi]

theorem abs_cos_integral_zero_pi : (∫ x in (0 : ℝ)..π, |cos x|) = 2 := by
  have hc : Continuous (fun x : ℝ => |cos x|) := continuous_cos.abs
  have h₁ : (∫ x in (0 : ℝ)..π/2, |cos x|) = ∫ x in (0 : ℝ)..π/2, cos x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ π/2)] at hx
    exact abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], hx.2⟩)
  have h₂ : (∫ x in π/2..π, |cos x|) = ∫ x in π/2..π, -cos x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith [pi_pos] : π/2 ≤ π)] at hx
    exact abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith [hx.2, pi_pos]))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (π/2)) (hc.intervalIntegrable (π/2) π)]
  rw [h₁, h₂, intervalIntegral.integral_neg, integral_cos, integral_cos]
  simp
  norm_num

theorem abs_cos_integral_shift (a : ℝ) : (∫ x in a..a+π, |cos x|) = 2 := by
  have h := abs_cos_periodic.intervalIntegral_add_eq a 0
  simpa only [zero_add, abs_cos_integral_zero_pi] using h

end InfoGeometry.Analysis.AbsoluteCosineIntegral

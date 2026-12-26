/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic

/-!
# Single-link spin area bounds

The area spectrum formula is taken as input. The theorem concerns its
numerical values for nonnegative half-integer spin labels.
-/
noncomputable section
namespace InfoGeometry.Physics.SpinAreaBounds

def spinLabel (n : ℕ) : ℝ := (n : ℝ) / 2

def linkArea (scale : ℝ) (n : ℕ) : ℝ :=
  scale * Real.sqrt (spinLabel n * (spinLabel n + 1))

theorem zero_spin_area (scale : ℝ) : linkArea scale 0 = 0 := by
  simp [linkArea, spinLabel]

theorem half_spin_area (scale : ℝ) :
    linkArea scale 1 = scale * (Real.sqrt 3 / 2) := by
  have h : Real.sqrt ((1 / 2 : ℝ) * (1 / 2 + 1)) = Real.sqrt 3 / 2 := by
    have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have h' := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (1/2)*(1/2+1))
    have hp := Real.sqrt_nonneg (3 : ℝ)
    have hp' := Real.sqrt_nonneg ((1/2 : ℝ)*(1/2+1))
    nlinarith
  simpa [linkArea, spinLabel] using congrArg (fun x : ℝ => scale*x) h

theorem area_monotone {scale : ℝ} (hs : 0 ≤ scale) : Monotone (linkArea scale) := by
  intro m n hmn
  unfold linkArea
  apply mul_le_mul_of_nonneg_left _ hs
  apply Real.sqrt_le_sqrt
  have h : spinLabel m ≤ spinLabel n := by
    unfold spinLabel
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmn) (by norm_num)
  have hm : 0 ≤ spinLabel m := by unfold spinLabel; positivity
  have hn : 0 ≤ spinLabel n := by unfold spinLabel; positivity
  exact mul_le_mul h (by linarith) (by linarith) hn

theorem nonzero_spin_lower_bound {scale : ℝ} (hs : 0 ≤ scale)
    {n : ℕ} (hn : 0 < n) :
    scale * (Real.sqrt 3 / 2) ≤ linkArea scale n := by
  rw [← half_spin_area]
  exact area_monotone hs hn

end InfoGeometry.Physics.SpinAreaBounds

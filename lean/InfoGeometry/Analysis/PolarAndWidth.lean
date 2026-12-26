/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-!
# Polar square roots and three-point width

The polar choice is a square root at every complex number, including zero.
The three-point identity is pointwise on the real line.
-/
noncomputable section
namespace InfoGeometry.Analysis.PolarAndWidth

def polarRoot (z : ℂ) : ℂ :=
  (Real.sqrt ‖z‖ : ℂ) * Complex.exp (((z.arg / 2 : ℝ) : ℂ) * Complex.I)

theorem polarRoot_sq (z : ℂ) : polarRoot z ^ 2 = z := by
  unfold polarRoot
  rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg z)]
  rw [← Complex.exp_nat_mul]
  have h : (2 : ℂ) * (↑(z.arg / 2) * Complex.I) = ↑z.arg * Complex.I := by
    push_cast
    ring
  norm_num only [Nat.cast_ofNat] at *
  rw [h]
  exact Complex.norm_mul_exp_arg_mul_I z

def width3 (a b c : ℝ) : ℝ := max a (max b c) - min a (min b c)

theorem width3_perimeter (a b c : ℝ) :
    2 * width3 a b c = |a-b| + |b-c| + |c-a| := by
  unfold width3
  simp only [max_def, min_def, abs]
  split_ifs <;> linarith

end InfoGeometry.Analysis.PolarAndWidth

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import InfoGeometry.Canonical.ReflexiveNilpotentFlows

/-!
# A characteristic-two matrix counterexample to exact Weyl order four

Ground-truth contract:
* Carrier: `Matrix (Fin 2) (Fin 2) (ZMod 2)` with ordinary matrix addition
  and multiplication.
* Pair hypotheses: square-zero matrices `d`, `b` satisfying `d*b*d=d` and
  `b*d*b=b`.
* Owner results: `weyl_square` and `weyl_fourth` in
  `ReflexiveNilpotentFlows` prove the square formula and fourth power identity.
* Gap/correction: fourth power one does not imply exact multiplicative order
  four. This explicit noncommutative matrix pair has a nonidentity Weyl
  matrix whose square is already one.
* Scope excluded: no classification of all finite-order units is claimed.
-/
namespace InfoGeometry.Canonical.ReflexiveNilpotentFlowsCounterexample

open InfoGeometry.Canonical.ReflexiveNilpotentFlows

abbrev Mat2 := Matrix (Fin 2) (Fin 2) (ZMod 2)

/-- The upper matrix unit in the noncommutative ring of two-by-two matrices. -/
def d : Mat2 := !![0, 1; 0, 0]

/-- The lower matrix unit paired with `d`. -/
def b : Mat2 := !![0, 0; 1, 0]

/-- The resulting nontrivial involution. -/
def exchange : Mat2 := !![0, 1; 1, 0]

theorem d_sq : d * d = 0 := by decide

theorem b_sq : b * b = 0 := by decide

theorem d_b_d : d * b * d = d := by decide

theorem b_d_b : b * d * b = b := by decide

/-- The matrix-unit pair genuinely does not commute. -/
theorem d_mul_b_ne_b_mul_d : d * b ≠ b * d := by
  intro h
  have h₀₀ := congrArg (fun M : Mat2 => M 0 0) h
  norm_num [d, b, Matrix.mul_apply, Fin.sum_univ_two] at h₀₀

theorem weyl_eq_exchange : weyl d b = exchange := by
  decide

/-- The exact order is two, despite the general fourth-power identity. -/
theorem weyl_is_nontrivial_involution :
    weyl d b * weyl d b = 1 ∧ weyl d b ≠ 1 := by
  constructor
  · rw [weyl_eq_exchange]
    decide
  · rw [weyl_eq_exchange]
    intro h
    have h₀₁ := congrArg (fun M : Mat2 => M 0 1) h
    norm_num [exchange] at h₀₁

/-- This pair satisfies the owner hypotheses and witnesses that `W^4 = 1`
does not by itself assert that `W` has exact order four. -/
theorem fourth_power_one_with_order_two_counterexample :
    d * d = 0 ∧ b * b = 0 ∧ d * b * d = d ∧ b * d * b = b ∧
      d * b ≠ b * d ∧ weyl d b ^ 4 = 1 ∧
      weyl d b * weyl d b = 1 ∧ weyl d b ≠ 1 := by
  refine ⟨d_sq, b_sq, d_b_d, b_d_b, d_mul_b_ne_b_mul_d, ?_, ?_⟩
  · exact weyl_fourth d_sq b_sq d_b_d b_d_b
  · exact weyl_is_nontrivial_involution

end InfoGeometry.Canonical.ReflexiveNilpotentFlowsCounterexample

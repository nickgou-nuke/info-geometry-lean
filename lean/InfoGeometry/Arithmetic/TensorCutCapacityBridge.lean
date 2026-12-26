/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Quantum.MatrixTensorRank
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Arithmetic.TensorCutCapacityBridge

open scoped Kronecker

/-- Positive rank on a bipartition turns multiplicative tensor
composition into additive logarithmic measurement. -/
theorem log_rank_kronecker {K m n : Type*} [Field K]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m K) (B : Matrix n n K)
    (hA : A.rank ≠ 0) (hB : B.rank ≠ 0) :
    Real.log ((A ⊗ₖ B).rank : ℝ) =
      Real.log (A.rank : ℝ) + Real.log (B.rank : ℝ) := by
  rw [InfoGeometry.Quantum.MatrixTensorRank.rank_kronecker, Nat.cast_mul]
  exact Real.log_mul (by exact_mod_cast hA) (by exact_mod_cast hB)

/-- Wire capacity across each singleton cut must be at least n.
This is the scalar LP consequence of the cut-rank inequalities. -/
theorem triangle_cut_lower_bound (n x y z : ℝ)
    (ha : n ≤ x + y) (hb : n ≤ x + z) (hc : n ≤ y + z) :
    6 * n ≤ 4 * x + 3 * y + 5 * z := by
  linarith only [ha, hb, hc]

theorem triangle_cut_lp_exact (n : ℝ) (hn : 0 ≤ n) :
    ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      n ≤ x + y ∧ n ≤ x + z ∧ n ≤ y + z ∧
      4 * x + 3 * y + 5 * z = 6 * n := by
  refine ⟨n / 2, n / 2, n / 2,
    by linarith only [hn], by linarith only [hn], by linarith only [hn],
    ?_, ?_, ?_, ?_⟩
  all_goals linarith only

/-- Integral binary edge capacities for one shared bit. -/
theorem triangle_one_bit_lower_bound (x y z : ℕ)
    (ha : 1 ≤ x + y) (hb : 1 ≤ x + z) (hc : 1 ≤ y + z) :
    7 ≤ 4 * x + 3 * y + 5 * z := by
  by_cases hx : x = 0
  · subst hx
    linarith only [ha, hb]
  · have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx
    linarith only [hx1, hc]

theorem triangle_one_bit_attained :
    ∃ x y z : ℕ, 1 ≤ x + y ∧ 1 ≤ x + z ∧ 1 ≤ y + z ∧ 4 * x + 3 * y + 5 * z = 7 :=
  ⟨1, 1, 0, by decide, by decide, by decide, by decide⟩

/-- Dual cut weights for arbitrary metric triangle lengths. -/
theorem weighted_triangle_cut_lower_bound (a b c n x y z : ℝ)
    (h₁ : 0 ≤ a + b - c) (h₂ : 0 ≤ a + c - b) (h₃ : 0 ≤ b + c - a)
    (ha : n ≤ x + y) (hb : n ≤ x + z) (hc : n ≤ y + z) :
    (a + b + c) * n / 2 ≤ a * x + b * y + c * z := by
  have k₁ := mul_nonneg h₁ (sub_nonneg.mpr ha)
  have k₂ := mul_nonneg h₂ (sub_nonneg.mpr hb)
  have k₃ := mul_nonneg h₃ (sub_nonneg.mpr hc)
  nlinarith only [k₁, k₂, k₃]

end InfoGeometry.Arithmetic.TensorCutCapacityBridge

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Setoid.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed dyadic truncation and the order of its observable partitions

The carrier is `ℝ`. Signed truncation rounds magnitude toward zero on the grid
`2⁻ᵏ ℤ`. Its fibers form a native `Setoid ℝ`; reverse inclusion of those
equivalence relations orders increasing observational resolution.

The exact dilation law shifts the resolution index. No equivariance under
arbitrary real dilations or Lorentz boosts is asserted.
-/

noncomputable section

namespace InfoGeometry.Analysis.DyadicRefinement

private theorem two_pow_pos (k : ℕ) : 0 < (2 : ℝ) ^ k := by positivity

/-- Downward truncation on a dyadic grid, used on nonnegative magnitudes below. -/
def lower (k : ℕ) (x : ℝ) : ℝ :=
  (⌊x * (2 : ℝ) ^ k⌋ : ℝ) / (2 : ℝ) ^ k

/-- Signed dyadic truncation toward zero. -/
def truncate (k : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then lower k x else -lower k (-x)

@[simp] theorem lower_zero (k : ℕ) : lower k 0 = 0 := by simp [lower]

@[simp] theorem truncate_zero (k : ℕ) : truncate k 0 = 0 := by
  simp [truncate]

theorem truncate_of_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    truncate k x = lower k x := by simp [truncate, hx]

theorem truncate_of_nonpos (k : ℕ) {x : ℝ} (hx : x ≤ 0) :
    truncate k x = -lower k (-x) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp
  · simp [truncate, not_le_of_gt h]

theorem lower_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ lower k x := by
  unfold lower
  have hfl : (0 : ℤ) ≤ ⌊x * (2 : ℝ) ^ k⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg hx (two_pow_pos k).le)
  exact div_nonneg (by positivity) (two_pow_pos k).le

theorem lower_le (k : ℕ) (x : ℝ) : lower k x ≤ x := by
  exact (div_le_iff₀ (two_pow_pos k)).2 (Int.floor_le _)

theorem lower_mul (k : ℕ) (x : ℝ) :
    lower k x * (2 : ℝ) ^ k = (⌊x * (2 : ℝ) ^ k⌋ : ℝ) := by
  exact div_mul_cancel₀ _ (ne_of_gt (two_pow_pos k))

theorem lower_error (k : ℕ) (x : ℝ) :
    x - lower k x < 1 / (2 : ℝ) ^ k := by
  apply (lt_div_iff₀ (two_pow_pos k)).2
  rw [sub_mul, lower_mul]
  linarith [Int.lt_floor_add_one (x * (2 : ℝ) ^ k)]

/-- The absolute truncation error is strictly smaller than one grid spacing. -/
theorem truncate_error (k : ℕ) (x : ℝ) :
    |x - truncate k x| < 1 / (2 : ℝ) ^ k := by
  by_cases hx : 0 ≤ x
  · rw [truncate_of_nonneg k hx, abs_of_nonneg (sub_nonneg.mpr (lower_le k x))]
    exact lower_error k x
  · rw [truncate_of_nonpos k (le_of_not_ge hx)]
    have heq : x - -lower k (-x) = -((-x) - lower k (-x)) := by ring
    rw [heq, abs_neg, abs_of_nonneg (sub_nonneg.mpr (lower_le k (-x)))]
    exact lower_error k (-x)

private theorem floor_cast_floor_div_nat (x : ℝ) (n : ℕ) :
    ⌊(⌊x⌋ : ℝ) / (n : ℝ)⌋ = ⌊x / (n : ℝ)⌋ := by
  simp only [Int.floor_div_natCast, Int.floor_intCast]

/-- Coarse downward truncation absorbs a finer downward truncation. -/
theorem lower_coarse (k m : ℕ) (x : ℝ) :
    lower k (lower (k + m) x) = lower k x := by
  have ha := ne_of_gt (two_pow_pos k)
  have hb := ne_of_gt (two_pow_pos m)
  simp only [lower, pow_add]
  apply congrArg (fun z : ℤ => (z : ℝ) / (2 : ℝ) ^ k)
  calc
    ⌊((⌊x * ((2 : ℝ) ^ k * (2 : ℝ) ^ m)⌋ : ℝ) /
        ((2 : ℝ) ^ k * (2 : ℝ) ^ m)) * (2 : ℝ) ^ k⌋ =
        ⌊(⌊x * ((2 : ℝ) ^ k * (2 : ℝ) ^ m)⌋ : ℝ) / (2 : ℝ) ^ m⌋ := by
          congr 1
          field_simp [ha, hb]
    _ = ⌊x * ((2 : ℝ) ^ k * (2 : ℝ) ^ m) / (2 : ℝ) ^ m⌋ := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        floor_cast_floor_div_nat (x * ((2 : ℝ) ^ k * (2 : ℝ) ^ m)) (2 ^ m)
    _ = ⌊x * (2 : ℝ) ^ k⌋ := by
      congr 1
      field_simp [hb]

/-- A finer grid leaves every point of the coarser dyadic grid fixed. -/
theorem lower_grid (k m : ℕ) (z : ℤ) :
    lower (k + m) ((z : ℝ) / (2 : ℝ) ^ k) = (z : ℝ) / (2 : ℝ) ^ k := by
  have ha := ne_of_gt (two_pow_pos k)
  have hb := ne_of_gt (two_pow_pos m)
  simp only [lower, pow_add]
  have hmul : (z : ℝ) / (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (2 : ℝ) ^ m) =
      ((z * (2 : ℤ) ^ m : ℤ) : ℝ) := by
    push_cast
    field_simp [ha]
  rw [hmul, Int.floor_intCast]
  push_cast
  field_simp [ha, hb]

theorem lower_fine (k m : ℕ) (x : ℝ) :
    lower (k + m) (lower k x) = lower k x :=
  lower_grid k m ⌊x * (2 : ℝ) ^ k⌋

theorem truncate_coarse (k m : ℕ) (x : ℝ) :
    truncate k (truncate (k + m) x) = truncate k x := by
  by_cases hx : 0 ≤ x
  · simp only [truncate_of_nonneg (k + m) hx,
      truncate_of_nonneg k (lower_nonneg (k + m) hx), truncate_of_nonneg k hx]
    exact lower_coarse k m x
  · have hn : 0 ≤ -x := neg_nonneg.mpr (le_of_not_ge hx)
    simp only [truncate_of_nonpos (k + m) (le_of_not_ge hx),
      truncate_of_nonpos k (neg_nonpos.mpr (lower_nonneg (k + m) hn)),
      truncate_of_nonpos k (le_of_not_ge hx), neg_neg, lower_coarse]

theorem truncate_fine (k m : ℕ) (x : ℝ) :
    truncate (k + m) (truncate k x) = truncate k x := by
  by_cases hx : 0 ≤ x
  · simp only [truncate_of_nonneg k hx,
      truncate_of_nonneg (k + m) (lower_nonneg k hx)]
    exact lower_fine k m x
  · have hn : 0 ≤ -x := neg_nonneg.mpr (le_of_not_ge hx)
    simp only [truncate_of_nonpos k (le_of_not_ge hx),
      truncate_of_nonpos (k + m) (neg_nonpos.mpr (lower_nonneg k hn)),
      neg_neg, lower_fine]

/-- Composition retains exactly the coarser of the two resolutions. -/
theorem truncate_comp (k l : ℕ) (x : ℝ) :
    truncate k (truncate l x) = truncate (min k l) x := by
  rcases le_total k l with h | h
  · simpa only [Nat.add_sub_of_le h, min_eq_left h] using truncate_coarse k (l - k) x
  · simpa only [Nat.add_sub_of_le h, min_eq_right h] using truncate_fine l (k - l) x

@[simp] theorem truncate_idempotent (k : ℕ) (x : ℝ) :
    truncate k (truncate k x) = truncate k x := by simpa using truncate_comp k k x

theorem lower_scale (k m : ℕ) (x : ℝ) :
    lower k ((2 : ℝ) ^ m * x) = (2 : ℝ) ^ m * lower (k + m) x := by
  have ha := ne_of_gt (two_pow_pos k)
  have hb := ne_of_gt (two_pow_pos m)
  simp only [lower, pow_add]
  rw [show (2 : ℝ) ^ m * x * (2 : ℝ) ^ k =
      x * ((2 : ℝ) ^ k * (2 : ℝ) ^ m) by ring]
  field_simp [ha, hb]

/-- Exact equivariance under a dyadic dilation requires shifting resolution. -/
theorem truncate_scale (k m : ℕ) (x : ℝ) :
    truncate k ((2 : ℝ) ^ m * x) = (2 : ℝ) ^ m * truncate (k + m) x := by
  by_cases hx : 0 ≤ x
  · rw [truncate_of_nonneg k (mul_nonneg (two_pow_pos m).le hx),
      truncate_of_nonneg (k + m) hx, lower_scale]
  · rw [truncate_of_nonpos k
      (mul_nonpos_of_nonneg_of_nonpos (two_pow_pos m).le (le_of_not_ge hx)),
      truncate_of_nonpos (k + m) (le_of_not_ge hx)]
    rw [show -((2 : ℝ) ^ m * x) = (2 : ℝ) ^ m * (-x) by ring, lower_scale]
    ring

/-- Fixed-resolution truncation need not commute with a positive real dilation. -/
theorem truncate_dilation_counterexample :
    truncate 0 ((3 / 2 : ℝ) * (3 / 4)) ≠ (3 / 2 : ℝ) * truncate 0 (3 / 4) := by
  have hf : ⌊(3 / 2 : ℝ) * (3 / 4)⌋ = (1 : ℤ) :=
    Int.floor_eq_iff.mpr (by norm_num)
  have hg : ⌊(3 / 4 : ℝ)⌋ = (0 : ℤ) := Int.floor_eq_iff.mpr (by norm_num)
  have hleft : truncate 0 ((3 / 2 : ℝ) * (3 / 4)) = 1 := by
    rw [truncate_of_nonneg 0 (by norm_num)]
    simp only [lower, pow_zero, mul_one, div_one, hf, Int.cast_one]
  have hright : truncate 0 (3 / 4 : ℝ) = 0 := by
    rw [truncate_of_nonneg 0 (by norm_num)]
    simp only [lower, pow_zero, mul_one, div_one, hg, Int.cast_zero]
  rw [hleft, hright, mul_zero]
  norm_num

/-- An observational resolution is its fiber equivalence relation, ordered by refinement. -/
def resolution (k : ℕ) : OrderDual (Setoid ℝ) := Setoid.ker (truncate k)

theorem resolution_monotone : Monotone resolution := by
  intro k l h
  change Setoid.ker (truncate l) ≤ Setoid.ker (truncate k)
  intro x y hxy
  change truncate l x = truncate l y at hxy
  change truncate k x = truncate k y
  have hx : truncate k (truncate l x) = truncate k x := by
    simpa only [min_eq_left h] using truncate_comp k l x
  have hy : truncate k (truncate l y) = truncate k y := by
    simpa only [min_eq_left h] using truncate_comp k l y
  exact hx.symm.trans ((congrArg (truncate k) hxy).trans hy)

theorem truncate_unit_fraction (k : ℕ) :
    truncate k (1 / (2 : ℝ) ^ k) = 1 / (2 : ℝ) ^ k := by
  rw [truncate_of_nonneg k (by positivity)]
  simp [lower, ne_of_gt (two_pow_pos k)]

theorem truncate_half_grid (k : ℕ) :
    truncate k (1 / (2 : ℝ) ^ (k + 1)) = 0 := by
  rw [truncate_of_nonneg k (by positivity)]
  have ha := ne_of_gt (two_pow_pos k)
  have hmul : 1 / (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ k = 1 / 2 := by
    rw [pow_succ]
    field_simp [ha]
  have hf : ⌊(1 / 2 : ℝ)⌋ = (0 : ℤ) := Int.floor_eq_iff.mpr (by norm_num)
  rw [lower, hmul, hf]
  simp

theorem resolution_succ_not_le (k : ℕ) : ¬ resolution (k + 1) ≤ resolution k := by
  intro h
  change Setoid.ker (truncate k) ≤ Setoid.ker (truncate (k + 1)) at h
  have hrel : Setoid.ker (truncate k) (1 / (2 : ℝ) ^ (k + 1)) 0 := by
    change truncate k _ = truncate k 0
    rw [truncate_half_grid, truncate_zero]
  have hbad := h hrel
  change truncate (k + 1) (1 / (2 : ℝ) ^ (k + 1)) = truncate (k + 1) 0 at hbad
  rw [truncate_unit_fraction, truncate_zero] at hbad
  exact (one_div_ne_zero (ne_of_gt (two_pow_pos (k + 1)))) hbad

/-- Each additional binary digit strictly refines the partition of real inputs. -/
theorem resolution_strictMono : StrictMono resolution := by
  apply strictMono_nat_of_lt_succ
  intro k
  exact lt_of_le_not_ge (resolution_monotone (Nat.le_succ k)) (resolution_succ_not_le k)

/-- The natural resolution chain embeds in Mathlib's native order of equivalence relations. -/
def resolutionEmbedding : ℕ ↪o OrderDual (Setoid ℝ) :=
  OrderEmbedding.ofStrictMono resolution resolution_strictMono

end InfoGeometry.Analysis.DyadicRefinement

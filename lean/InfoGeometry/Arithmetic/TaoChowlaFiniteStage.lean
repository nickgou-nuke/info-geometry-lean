/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Arithmetic.BostConnesSystem
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Algebra.Order.Field

set_option autoImplicit false

/-!
# Constructive finite stage for logarithmic Chowla correlations

This file defines the real-parameter finite window and affine correlation,
then proves a finite weighted absolute bound.  Nonpositive integer inputs are
assigned Liouville value zero.  The comparison of this extension convention
with the paper's initial terms is not formalized here.
-/

namespace InfoGeometry.Arithmetic.TaoChowlaFiniteStage

open Filter
open scoped BigOperators
open InfoGeometry.Arithmetic.BostConnesSystem

noncomputable section

/-- Liouville on integers, extended by zero to nonpositive inputs. -/
def liouvilleInt (z : ℤ) : ℤ :=
  if 0 < z then liouville z.toNat else 0

/-- The extended integer Liouville function has real absolute value at most one. -/
theorem abs_liouvilleInt_le_one (z : ℤ) :
    |(liouvilleInt z : ℝ)| ≤ 1 := by
  by_cases hz : 0 < z
  · have hsquare : (liouville z.toNat : ℝ) ^ 2 = 1 := by
      have hInt : (liouville z.toNat : ℤ) ^ 2 = 1 := by
        nlinarith [liouville_sq z.toNat]
      exact_mod_cast hInt
    have hval : liouvilleInt z = liouville z.toNat := by
      simp [liouvilleInt, hz]
    rw [hval]
    change |(liouville z.toNat : ℝ)| ≤ 1
    apply abs_le.mpr
    constructor
    · nlinarith [sq_nonneg ((liouville z.toNat : ℝ) + 1)]
    · nlinarith [sq_nonneg ((liouville z.toNat : ℝ) - 1)]
  · simp [liouvilleInt, hz]

/-- Natural indices in the logarithmic window `x / ω(x) < n ≤ x`. -/
def logarithmicWindow (x : ℝ) (omega : ℝ → ℝ) : Finset ℕ :=
  (Finset.range (Nat.floor x + 1)).filter fun n =>
    0 < n ∧ x / omega x < (n : ℝ)

/--
The logarithmically weighted affine two-point Liouville sum on a finite
window.  The affine forms are `a₁ n + b₁` and `a₂ n + b₂`, computed in `ℤ`.
-/
def logWeightedAffineCorrelation (a1 a2 : ℕ+) (b1 b2 : ℤ)
    (omega : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ logarithmicWindow x omega,
    (1 / (n : ℝ)) *
      (liouvilleInt ((a1.val : ℤ) * (n : ℤ) + b1) : ℝ) *
      (liouvilleInt ((a2.val : ℤ) * (n : ℤ) + b2) : ℝ)

/-- Finite weighted correlations of functions bounded by one obey the trivial weight bound. -/
theorem abs_weighted_bounded_correlation_le_weight_sum
    {ι : Type*} [DecidableEq ι] (samples : Finset ι)
    (weight first second : ι → ℝ)
    (weight_nonneg : ∀ i ∈ samples, 0 ≤ weight i)
    (first_abs_le_one : ∀ i ∈ samples, |first i| ≤ 1)
    (second_abs_le_one : ∀ i ∈ samples, |second i| ≤ 1) :
    |∑ i ∈ samples, weight i * first i * second i| ≤
      ∑ i ∈ samples, weight i := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i hi
  have hproduct : |first i| * |second i| ≤ 1 := by
    calc
      |first i| * |second i| ≤ 1 * 1 :=
        mul_le_mul (first_abs_le_one i hi) (second_abs_le_one i hi)
          (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  rw [show weight i * first i * second i = weight i * (first i * second i) by ring,
    abs_mul, abs_of_nonneg (weight_nonneg i hi), abs_mul]
  calc
    weight i * (|first i| * |second i|) ≤ weight i * 1 :=
      mul_le_mul_of_nonneg_left hproduct (weight_nonneg i hi)
    _ = weight i := by ring

/--
At every real cutoff, the finite affine correlation is bounded by the
corresponding harmonic weight sum.  This estimate alone does not give
`o(log ω(x))` cancellation.
-/
theorem abs_logWeightedAffineCorrelation_le_harmonic
    (a1 a2 : ℕ+) (b1 b2 : ℤ) (omega : ℝ → ℝ) (x : ℝ) :
    |logWeightedAffineCorrelation a1 a2 b1 b2 omega x| ≤
      ∑ n ∈ logarithmicWindow x omega, 1 / (n : ℝ) := by
  unfold logWeightedAffineCorrelation
  apply abs_weighted_bounded_correlation_le_weight_sum
    (logarithmicWindow x omega) (fun n => 1 / (n : ℝ))
    (fun n => (liouvilleInt ((a1.val : ℤ) * (n : ℤ) + b1) : ℝ))
    (fun n => (liouvilleInt ((a2.val : ℤ) * (n : ℤ) + b2) : ℝ))
  · intro n hn
    have hnpos := (Finset.mem_filter.mp hn).2.1
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
    positivity
  · intro n hn
    exact abs_liouvilleInt_le_one _
  · intro n hn
    exact abs_liouvilleInt_le_one _

/-- The logarithmic window's harmonic weight is bounded by `1 + log x`. -/
theorem logWindow_harmonic_sum_le_one_add_log
    (omega : ℝ → ℝ) (x : ℝ) (hx : 1 ≤ x) :
    (∑ n ∈ logarithmicWindow x omega, 1 / (n : ℝ)) ≤ 1 + Real.log x := by
  calc
    (∑ n ∈ logarithmicWindow x omega, 1 / (n : ℝ)) ≤
        ∑ n ∈ Finset.Icc 1 (Nat.floor x), 1 / (n : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnRange, hnFilter⟩
        have hnLt : n < Nat.floor x + 1 := Finset.mem_range.mp hnRange
        have hnPos : 1 ≤ n := by omega
        exact Finset.mem_Icc.mpr ⟨hnPos, by omega⟩
      · intro n hn _
        have hnPos : 0 < (n : ℝ) := by
          have hnNat : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          exact_mod_cast hnNat
        positivity
    _ = (harmonic (Nat.floor x) : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      simp only [one_div]
    _ ≤ 1 + Real.log x := by
      exact_mod_cast harmonic_floor_le_one_add_log x hx

/-- Harmonic sums over a natural interval are differences of harmonic numbers. -/
theorem sum_Ioc_inv_eq_harmonic_sub {m n : ℕ} (hmn : m ≤ n) :
    (∑ k ∈ Finset.Ioc m n, (k : ℝ)⁻¹) =
      (harmonic n : ℝ) - (harmonic m : ℝ) := by
  refine Nat.le_induction ?_ ?_ n hmn
  · simp
  intro n hn ih
  rw [Finset.sum_Ioc_succ_top hn, harmonic_succ]
  push_cast
  rw [ih]
  ring

/-- Reindex a logarithmically weighted interval sum after translating its
sample index. The shifted interval and the shifted denominator are kept
explicit; later error estimates can therefore isolate both boundary terms
and the change from `1/n` to `1/(n-h)`. -/
theorem sum_Ioc_shift_reindex {m n h : ℕ} (f : ℕ → ℝ) :
    (∑ k ∈ Finset.Ioc m n, f (k + h) / (k : ℝ)) =
      ∑ k ∈ Finset.Ioc (m + h) (n + h), f k / ((k - h : ℕ) : ℝ) := by
  refine Finset.sum_bij (fun k _ => k + h) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Ioc] at hk ⊢
    omega
  · intro k hk k' hk' heq
    omega
  · intro k hk
    simp only [Finset.mem_Ioc] at hk
    refine ⟨k - h, ?_, ?_⟩
    · simp only [Finset.mem_Ioc]
      omega
    · omega
  · intro k hk
    simp

/-- Reindexing by a shift preserves the total logarithmic mass exactly when
the interval endpoints are translated with the samples. -/
theorem sum_Ioc_shifted_mass_eq (m n h : ℕ) :
    (∑ k ∈ Finset.Ioc (m + h) (n + h), 1 / ((k - h : ℕ) : ℝ)) =
      ∑ k ∈ Finset.Ioc m n, 1 / (k : ℝ) := by
  simpa using
    (sum_Ioc_shift_reindex (m := m) (n := n) (h := h)
      (fun _ => (1 : ℝ))).symm

/-- Split a finite interval sum at an interior endpoint. This packages the
disjoint boundary, overlap, and tail decomposition used in translation
estimates. -/
theorem sum_Ioc_split {m k n : ℕ} (f : ℕ → ℝ)
    (hmk : m ≤ k) (hkn : k ≤ n) :
    (∑ j ∈ Finset.Ioc m n, f j) =
      (∑ j ∈ Finset.Ioc m k, f j) +
        (∑ j ∈ Finset.Ioc k n, f j) := by
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hmk hkn]
  rw [Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]

/-- On the overlap of a window and its translate, the change in logarithmic
weight is controlled by `h/m` times the original weight. This is the
pointwise denominator-error term in the finite translation estimate. -/
theorem reciprocal_shift_difference_le (m k h : ℕ) (hm : 0 < m)
    (hkm : m + h ≤ k) :
    0 ≤ 1 / ((k - h : ℕ) : ℝ) - 1 / (k : ℝ) ∧
      1 / ((k - h : ℕ) : ℝ) - 1 / (k : ℝ) ≤
        (h : ℝ) / ((m : ℝ) * (k : ℝ)) := by
  have hmk : m ≤ k - h := Nat.le_sub_of_add_le hkm
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hkhR : 0 < ((k - h : ℕ) : ℝ) :=
    lt_of_lt_of_le hmR (by exact_mod_cast hmk)
  have hkR : 0 < (k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le hm (by omega : m ≤ k))
  have hweight :
      1 / ((k - h : ℕ) : ℝ) - 1 / (k : ℝ) =
        (h : ℝ) / ((k : ℝ) * ((k - h : ℕ) : ℝ)) := by
    have hcast : ((k - h : ℕ) : ℝ) + (h : ℝ) = (k : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (Nat.le_of_lt (by omega : h < k))
    rw [← hcast]
    field_simp
    ring
  have hratio :
      (h : ℝ) / ((k : ℝ) * ((k - h : ℕ) : ℝ)) ≤
        (h : ℝ) / ((m : ℝ) * (k : ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hnonneg : 0 ≤ (h : ℝ) * (k : ℝ) :=
      mul_nonneg (Nat.cast_nonneg h) hkR.le
    nlinarith [mul_le_mul_of_nonneg_left (show (m : ℝ) ≤ ((k - h : ℕ) : ℝ) by exact_mod_cast hmk) hnonneg]
  constructor
  · rw [hweight]
    positivity
  · rw [hweight]
    exact hratio

/-- The lower endpoint strip of width `h` has logarithmic mass at most
`h/m`, where `m` is the lower endpoint of the original interval. -/
theorem sum_Ioc_lower_strip_inv_le (m h : ℕ) (hm : 0 < m) :
    (∑ k ∈ Finset.Ioc m (m + h), 1 / (k : ℝ)) ≤
      (h : ℝ) / (m : ℝ) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hcard : (Finset.Ioc m (m + h)).card = h := by simp
  calc
    (∑ k ∈ Finset.Ioc m (m + h), 1 / (k : ℝ)) ≤
        ∑ _k ∈ Finset.Ioc m (m + h), 1 / (m : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      apply one_div_le_one_div_of_le hmR
      exact_mod_cast (Nat.le_of_lt (Finset.mem_Ioc.mp hk).1)
    _ = (h : ℝ) / (m : ℝ) := by
      simp [Finset.sum_const, hcard, nsmul_eq_mul]
      rw [div_eq_mul_inv]

/-- The upper endpoint strip of width `h` in the shifted interval also has
mass at most `h/m`, provided the intervals overlap past `m+h`. -/
theorem sum_Ioc_upper_strip_shifted_inv_le (m n h : ℕ) (hm : 0 < m)
    (hmn : m + h ≤ n) :
    (∑ k ∈ Finset.Ioc n (n + h),
      1 / ((k - h : ℕ) : ℝ)) ≤ (h : ℝ) / (m : ℝ) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hcard : (Finset.Ioc n (n + h)).card = h := by simp
  calc
    (∑ k ∈ Finset.Ioc n (n + h), 1 / ((k - h : ℕ) : ℝ)) ≤
        ∑ _k ∈ Finset.Ioc n (n + h), 1 / (m : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      apply one_div_le_one_div_of_le hmR
      have hkn := (Finset.mem_Ioc.mp hk).1
      have hmhk : m + h ≤ k := le_trans hmn (Nat.le_of_lt hkn)
      have hkm : m ≤ k - h := Nat.le_sub_of_add_le hmhk
      exact_mod_cast hkm
    _ = (h : ℝ) / (m : ℝ) := by
      simp [Finset.sum_const, hcard, nsmul_eq_mul]
      rw [div_eq_mul_inv]

/-- The total reciprocal-weight drift on the common interval is bounded by
the lower endpoint strip alone. This sharper summed estimate avoids charging
the drift once for every unit of logarithmic mass. -/
theorem sum_Ioc_reciprocal_shift_drift_le (m n h : ℕ) (hm : 0 < m)
    (hmh : m + h ≤ n) :
    (∑ k ∈ Finset.Ioc (m + h) n,
      (1 / ((k - h : ℕ) : ℝ) - 1 / (k : ℝ))) ≤
      (h : ℝ) / (m : ℝ) := by
  have hle : h ≤ n := by omega
  have hmn : m ≤ n - h := by omega
  have hshifted :
      (∑ k ∈ Finset.Ioc (m + h) n, 1 / ((k - h : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Ioc m (n - h), 1 / (k : ℝ) := by
    simpa [Nat.sub_add_cancel hle] using
      (sum_Ioc_shifted_mass_eq m (n - h) h)
  have hcommon :
      (∑ k ∈ Finset.Ioc (m + h) n,
        (1 / ((k - h : ℕ) : ℝ) - 1 / (k : ℝ))) =
        ((harmonic (n - h) : ℝ) - harmonic m) -
          ((harmonic n : ℝ) - harmonic (m + h)) := by
    rw [Finset.sum_sub_distrib, hshifted]
    simp only [one_div]
    rw [sum_Ioc_inv_eq_harmonic_sub hmn,
      sum_Ioc_inv_eq_harmonic_sub hmh]
  have htail_nonneg :
      0 ≤ ∑ k ∈ Finset.Ioc (n - h) n, 1 / (k : ℝ) :=
    Finset.sum_nonneg fun k hk => by
      have hkposNat : 0 < k := by
        rcases Finset.mem_Ioc.mp hk with ⟨hl, _⟩
        omega
      have hkpos : 0 < (k : ℝ) := by exact_mod_cast hkposNat
      positivity
  have htail_eq := sum_Ioc_inv_eq_harmonic_sub (Nat.sub_le n h)
  have htail_eq' :
      (∑ k ∈ Finset.Ioc (n - h) n, 1 / (k : ℝ)) =
        (harmonic n : ℝ) - harmonic (n - h) := by
    simpa [one_div] using htail_eq
  have htop : (harmonic (n - h) : ℝ) - harmonic n ≤ 0 := by
    linarith [htail_nonneg, htail_eq']
  have hbottom_eq := sum_Ioc_inv_eq_harmonic_sub (Nat.le_add_right m h)
  have hbottom_eq' :
      (∑ k ∈ Finset.Ioc m (m + h), 1 / (k : ℝ)) =
        (harmonic (m + h) : ℝ) - harmonic m := by
    simpa [one_div] using hbottom_eq
  have hbottom :
      (harmonic (m + h) : ℝ) - harmonic m ≤ (h : ℝ) / (m : ℝ) := by
    rw [← hbottom_eq']
    simpa [one_div] using sum_Ioc_lower_strip_inv_le m h hm
  rw [hcommon]
  linarith

/-- A bounded observable has nearly the same logarithmic average after a
small translation of its sample index. The error separates into the two
endpoint strips and the reciprocal-weight drift on the common interval. -/
theorem abs_Ioc_shift_weighted_sum_sub_le
    (m n h : ℕ) (hm : 0 < m) (hmh : m + h ≤ n)
    (f : ℕ → ℝ) (hf : ∀ k, |f k| ≤ 1) :
    |(∑ k ∈ Finset.Ioc m n, f (k + h) / (k : ℝ)) -
      ∑ k ∈ Finset.Ioc m n, f k / (k : ℝ)| ≤
        3 * ((h : ℝ) / (m : ℝ)) := by
  let middle := Finset.Ioc (m + h) n
  let upper := Finset.Ioc n (n + h)
  let lower := Finset.Ioc m (m + h)
  let scale : ℝ := (h : ℝ) / (m : ℝ)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hupper :
      (∑ k ∈ Finset.Ioc m n, f (k + h) / (k : ℝ)) =
        (∑ k ∈ middle, f k / ((k - h : ℕ) : ℝ)) +
          ∑ k ∈ upper, f k / ((k - h : ℕ) : ℝ) := by
    rw [sum_Ioc_shift_reindex]
    dsimp [middle, upper]
    exact sum_Ioc_split (fun k => f k / ((k - h : ℕ) : ℝ))
      (by omega) (by omega)
  have hlower :
      (∑ k ∈ Finset.Ioc m n, f k / (k : ℝ)) =
        (∑ k ∈ lower, f k / (k : ℝ)) +
          ∑ k ∈ middle, f k / (k : ℝ) := by
    dsimp [lower, middle]
    exact sum_Ioc_split (fun k => f k / (k : ℝ)) (by omega) hmh
  have hdiff :
      (∑ k ∈ Finset.Ioc m n, f (k + h) / (k : ℝ)) -
        ∑ k ∈ Finset.Ioc m n, f k / (k : ℝ) =
          (∑ k ∈ middle,
              (f k / ((k - h : ℕ) : ℝ) - f k / (k : ℝ))) +
            (∑ k ∈ upper, f k / ((k - h : ℕ) : ℝ)) -
              ∑ k ∈ lower, f k / (k : ℝ) := by
    rw [hupper, hlower]
    rw [Finset.sum_sub_distrib]
    ring
  have hmiddle_abs :
      |∑ k ∈ middle,
          (f k / ((k - h : ℕ) : ℝ) - f k / (k : ℝ))| ≤
        scale := by
    calc
      |∑ k ∈ middle,
          (f k / ((k - h : ℕ) : ℝ) - f k / (k : ℝ))| ≤
          ∑ k ∈ middle,
            |f k / ((k - h : ℕ) : ℝ) - f k / (k : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ middle,
          (1 / ((k - h : ℕ) : ℝ) - 1 / (k : ℝ)) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkh : m + h ≤ k := by
          dsimp [middle] at hk
          exact (Finset.mem_Ioc.mp hk).1.le
        have hrec := reciprocal_shift_difference_le m k h hm hkh
        have hterm :
            f k / ((k - h : ℕ) : ℝ) - f k / (k : ℝ) =
              f k * (1 / ((k - h : ℕ) : ℝ) - 1 / (k : ℝ)) := by ring
        rw [hterm, abs_mul, abs_of_nonneg hrec.1]
        calc
          |f k| * (1 / ((k - h : ℕ) : ℝ) - 1 / (k : ℝ)) ≤
              1 * (1 / ((k - h : ℕ) : ℝ) - 1 / (k : ℝ)) :=
            mul_le_mul_of_nonneg_right (hf k) hrec.1
          _ = 1 / ((k - h : ℕ) : ℝ) - 1 / (k : ℝ) := by ring
      _ ≤ scale := by
        dsimp [middle, scale]
        exact sum_Ioc_reciprocal_shift_drift_le m n h hm hmh
  have hupper_abs :
      |∑ k ∈ upper, f k / ((k - h : ℕ) : ℝ)| ≤
        (h : ℝ) / (m : ℝ) := by
    calc
      |∑ k ∈ upper, f k / ((k - h : ℕ) : ℝ)| ≤
          ∑ k ∈ upper, 1 / ((k - h : ℕ) : ℝ) := by
        calc
          _ ≤ ∑ k ∈ upper, |f k / ((k - h : ℕ) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro k hk
            have hkpos : 0 < ((k - h : ℕ) : ℝ) := by
              have hkm : m ≤ k - h := by
                dsimp [upper] at hk
                rcases Finset.mem_Ioc.mp hk with ⟨hnk, _⟩
                omega
              exact lt_of_lt_of_le hmR (by exact_mod_cast hkm)
            rw [abs_div, abs_of_pos hkpos]
            exact div_le_div_of_nonneg_right (hf k) hkpos.le
      _ ≤ _ := by simpa [upper] using sum_Ioc_upper_strip_shifted_inv_le m n h hm hmh
  have hlower_abs :
      |∑ k ∈ lower, f k / (k : ℝ)| ≤ (h : ℝ) / (m : ℝ) := by
    calc
      |∑ k ∈ lower, f k / (k : ℝ)| ≤
          ∑ k ∈ lower, 1 / (k : ℝ) := by
        calc
          _ ≤ ∑ k ∈ lower, |f k / (k : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro k hk
            have hkpos : 0 < (k : ℝ) := by
              have hmk : m ≤ k := by
                dsimp [lower] at hk
                exact (Finset.mem_Ioc.mp hk).1.le
              exact lt_of_lt_of_le hmR (by exact_mod_cast hmk)
            rw [abs_div, abs_of_pos hkpos]
            exact div_le_div_of_nonneg_right (hf k) hkpos.le
      _ ≤ _ := by simpa [lower] using sum_Ioc_lower_strip_inv_le m h hm
  have htriangle :
      |(∑ k ∈ middle,
          (f k / ((k - h : ℕ) : ℝ) - f k / (k : ℝ))) +
          (∑ k ∈ upper, f k / ((k - h : ℕ) : ℝ)) -
            ∑ k ∈ lower, f k / (k : ℝ)| ≤
        |∑ k ∈ middle,
          (f k / ((k - h : ℕ) : ℝ) - f k / (k : ℝ))| +
          |∑ k ∈ upper, f k / ((k - h : ℕ) : ℝ)| +
            |∑ k ∈ lower, f k / (k : ℝ)| := by
    calc
      _ ≤ |(∑ k ∈ middle,
          (f k / ((k - h : ℕ) : ℝ) - f k / (k : ℝ))) +
            (∑ k ∈ upper, f k / ((k - h : ℕ) : ℝ))| +
            |∑ k ∈ lower, f k / (k : ℝ)| := abs_sub _ _
      _ ≤ _ := by
        calc
          |(∑ k ∈ middle,
              (f k / ((k - h : ℕ) : ℝ) - f k / (k : ℝ))) +
              ∑ k ∈ upper, f k / ((k - h : ℕ) : ℝ)| +
              |∑ k ∈ lower, f k / (k : ℝ)| ≤
              (|∑ k ∈ middle,
                (f k / ((k - h : ℕ) : ℝ) - f k / (k : ℝ))| +
                |∑ k ∈ upper, f k / ((k - h : ℕ) : ℝ)|) +
                |∑ k ∈ lower, f k / (k : ℝ)| := by
                  gcongr
                  exact abs_add_le _ _
          _ = _ := by ring
  rw [hdiff]
  calc
    _ ≤ _ := htriangle
    _ ≤ 3 * scale := by
      dsimp [scale] at hmiddle_abs hupper_abs hlower_abs ⊢
      linarith

/-- Normalizing the finite shifted-sum estimate by the harmonic mass gives a
bound for logarithmic averages. All three contributions, including summed
reciprocal-weight drift, are bounded by the endpoint scale `h/m`. -/
theorem abs_Ioc_shift_weighted_average_sub_le
    (m n h : ℕ) (hm : 0 < m) (hmn : m < n) (hmh : m + h ≤ n)
    (f : ℕ → ℝ) (hf : ∀ k, |f k| ≤ 1) :
    |(∑ k ∈ Finset.Ioc m n, f (k + h) / (k : ℝ)) /
        (∑ k ∈ Finset.Ioc m n, 1 / (k : ℝ)) -
      (∑ k ∈ Finset.Ioc m n, f k / (k : ℝ)) /
        (∑ k ∈ Finset.Ioc m n, 1 / (k : ℝ))| ≤
      (3 * ((h : ℝ) / (m : ℝ))) /
        (∑ k ∈ Finset.Ioc m n, 1 / (k : ℝ)) := by
  let Z : ℝ := ∑ k ∈ Finset.Ioc m n, 1 / (k : ℝ)
  have hZpos : 0 < Z := by
    dsimp [Z]
    apply Finset.sum_pos
    · intro k hk
      have hkpos : 0 < (k : ℝ) := by
        exact_mod_cast Nat.lt_trans hm (Finset.mem_Ioc.mp hk).1
      positivity
    · exact Finset.nonempty_Ioc.mpr hmn
  have hsum := abs_Ioc_shift_weighted_sum_sub_le m n h hm hmh f hf
  have havg :
      (∑ k ∈ Finset.Ioc m n, f (k + h) / (k : ℝ)) / Z -
        (∑ k ∈ Finset.Ioc m n, f k / (k : ℝ)) / Z =
        ((∑ k ∈ Finset.Ioc m n, f (k + h) / (k : ℝ)) -
          ∑ k ∈ Finset.Ioc m n, f k / (k : ℝ)) / Z := by
    field_simp [ne_of_gt hZpos]
  rw [show (∑ k ∈ Finset.Ioc m n, 1 / (k : ℝ)) = Z by rfl, havg,
    abs_div, abs_of_pos hZpos]
  calc
    |(∑ k ∈ Finset.Ioc m n, f (k + h) / (k : ℝ)) -
        ∑ k ∈ Finset.Ioc m n, f k / (k : ℝ)| / Z ≤
      (3 * ((h : ℝ) / (m : ℝ))) / Z := by
        exact div_le_div_of_nonneg_right hsum hZpos.le
    _ = (3 * ((h : ℝ) / (m : ℝ))) / Z := rfl

/-- If `x/ω(x)≥1`, the logarithmic sample window is the corresponding
integer interval between the two floors. -/
theorem logarithmicWindow_eq_Ioc
    (x : ℝ) (omega : ℝ → ℝ)
    (hx : 1 ≤ x) (homega : 1 ≤ omega x) (homega_le : omega x ≤ x) :
    logarithmicWindow x omega =
      Finset.Ioc (Nat.floor (x / omega x)) (Nat.floor x) := by
  have hx0 : 0 ≤ x := le_trans (by norm_num : (0 : ℝ) ≤ 1) hx
  have hω0 : 0 < omega x := lt_of_lt_of_le zero_lt_one homega
  have hratio0 : 0 ≤ x / omega x := by positivity
  ext n
  simp only [logarithmicWindow, Finset.mem_filter, Finset.mem_range,
    Finset.mem_Ioc]
  have hfloor_ratio_pos : 0 < Nat.floor (x / omega x) :=
    Nat.floor_pos.mpr (by
      have hratio : 1 ≤ x / omega x := by
        rw [le_div_iff₀ hω0]
        simpa using homega_le
      exact hratio)
  constructor
  · rintro ⟨hnRange, hnPos, hratio⟩
    refine ⟨(Nat.floor_lt hratio0).2 hratio, ?_⟩
    omega
  · rintro ⟨hfloor, hnUpper⟩
    refine ⟨by omega, ?_, (Nat.floor_lt hratio0).1 hfloor⟩
    omega

/-- The normalized fixed-window translation estimate specialized to Tao's
real-parameter logarithmic window. The explicit floor-gap hypothesis records
the width needed for the chosen shift to fit inside the window. -/
theorem abs_logarithmicWindow_shift_weighted_average_sub_le
    (x : ℝ) (omega : ℝ → ℝ) (h : ℕ)
    (hx : 1 ≤ x) (homega : 1 ≤ omega x) (homega_le : omega x ≤ x)
    (hfloor_gap : Nat.floor (x / omega x) < Nat.floor x)
    (hshift : Nat.floor (x / omega x) + h ≤ Nat.floor x)
    (f : ℕ → ℝ) (hf : ∀ k, |f k| ≤ 1) :
    |(∑ k ∈ logarithmicWindow x omega, f (k + h) / (k : ℝ)) /
        (∑ k ∈ logarithmicWindow x omega, 1 / (k : ℝ)) -
      (∑ k ∈ logarithmicWindow x omega, f k / (k : ℝ)) /
        (∑ k ∈ logarithmicWindow x omega, 1 / (k : ℝ))| ≤
      (3 * ((h : ℝ) / (Nat.floor (x / omega x) : ℝ))) /
        (∑ k ∈ logarithmicWindow x omega, 1 / (k : ℝ)) := by
  have hratio : 1 ≤ x / omega x := by
    rw [le_div_iff₀ (by linarith : 0 < omega x)]
    nlinarith
  have hm : 0 < Nat.floor (x / omega x) :=
    Nat.floor_pos.mpr (by linarith)
  rw [logarithmicWindow_eq_Ioc x omega hx homega homega_le]
  exact abs_Ioc_shift_weighted_average_sub_le
    (Nat.floor (x / omega x)) (Nat.floor x) h hm hfloor_gap hshift f hf

/-- If `ω(x)→∞` and `ω(x)≤x` eventually, then every fixed natural shift
eventually fits inside Tao's logarithmic window. The lower cutoff grows no
faster than `x/2` once `ω(x)≥2`, while the upper cutoff is within one of `x`. -/
theorem eventually_logarithmicWindow_floor_gap_ge_fixed
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (h : ℕ) :
    ∀ᶠ x in atTop,
      Nat.floor (x / omega x) + h ≤ Nat.floor x := by
  let bound : ℝ := max 2 (2 * ((h + 1 : ℕ) : ℝ))
  have hlarge : ∀ᶠ x in atTop, bound ≤ omega x :=
    homega_atTop.eventually (Ici_mem_atTop bound)
  filter_upwards [hlarge, homega_upper] with x hbound hupper
  have hx_nonneg : 0 ≤ x := by
    have htwo : 2 ≤ omega x := le_trans (le_max_left _ _) hbound
    linarith [hupper]
  have homega_pos : 0 < omega x := by
    have htwo : 2 ≤ omega x := le_trans (le_max_left _ _) hbound
    linarith
  have homega_two : 2 ≤ omega x := by
    exact le_trans (le_max_left _ _) hbound
  have hx_large : 2 * ((h + 1 : ℕ) : ℝ) ≤ x := by
    dsimp [bound] at hbound
    exact le_trans (le_max_right _ _) (le_trans hbound hupper)
  have hratio_le : x / omega x ≤ x / 2 := by
    apply (div_le_div_iff₀ homega_pos (by norm_num : (0 : ℝ) < 2)).2
    nlinarith [mul_le_mul_of_nonneg_left homega_two hx_nonneg]
  have hroom : x / omega x + (h : ℝ) + 1 ≤ x := by
    have hh : (h : ℝ) + 1 ≤ x / 2 := by
      have : 2 * ((h + 1 : ℕ) : ℝ) ≤ x := hx_large
      have hcast : ((h + 1 : ℕ) : ℝ) = (h : ℝ) + 1 := by norm_num
      rw [hcast] at this
      nlinarith
    linarith
  have hfloor_ratio_le :
      (Nat.floor (x / omega x) : ℝ) ≤ x / omega x :=
    Nat.floor_le (div_nonneg hx_nonneg homega_pos.le)
  have hx_floor : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
  have hfloor_strict :
      (Nat.floor (x / omega x) : ℝ) + (h : ℝ) < Nat.floor x := by
    linarith
  exact_mod_cast hfloor_strict.le

/-- Under Tao's growth and window hypotheses, the logarithmic sample window is
eventually nonempty. This supplies the normalization domain for the finite
probability laws attached to that window. -/
theorem eventually_logarithmicWindow_nonempty
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x) :
    ∀ᶠ x in atTop, (logarithmicWindow x omega).Nonempty := by
  have hx : ∀ᶠ (x : ℝ) in atTop, 1 ≤ x := by
    exact Filter.eventually_atTop.2 ⟨1, fun x hx => hx⟩
  have hfit := eventually_logarithmicWindow_floor_gap_ge_fixed
    omega homega_atTop homega_upper 1
  filter_upwards [hx, homega_lower, homega_upper, hfit]
    with x hx hlower hupper hfit
  rw [logarithmicWindow_eq_Ioc x omega hx hlower hupper]
  apply Finset.nonempty_Ioc.mpr
  omega

/-- Every fixed bounded scalar observable has an asymptotically valid
fixed-window translation estimate under Tao's endpoint assumptions. This is
pointwise in the shift `h`; it gives no uniform estimate for growing shifts. -/
theorem eventually_abs_logarithmicWindow_shift_weighted_average_sub_le
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (h : ℕ) (f : ℕ → ℝ) (hf : ∀ k, |f k| ≤ 1) :
    ∀ᶠ x in atTop,
      |(∑ k ∈ logarithmicWindow x omega, f (k + h) / (k : ℝ)) /
          (∑ k ∈ logarithmicWindow x omega, 1 / (k : ℝ)) -
        (∑ k ∈ logarithmicWindow x omega, f k / (k : ℝ)) /
          (∑ k ∈ logarithmicWindow x omega, 1 / (k : ℝ))| ≤
        (3 * ((h : ℝ) / (Nat.floor (x / omega x) : ℝ))) /
          (∑ k ∈ logarithmicWindow x omega, 1 / (k : ℝ)) := by
  have hgap := eventually_logarithmicWindow_floor_gap_ge_fixed
    omega homega_atTop homega_upper h
  have hstrict := eventually_logarithmicWindow_floor_gap_ge_fixed
    omega homega_atTop homega_upper 1
  filter_upwards [hgap, hstrict, homega_lower, homega_upper]
    with x hshift hstrict hlo hup
  have hx : 1 ≤ x := le_trans hlo hup
  have hfloor_gap : Nat.floor (x / omega x) < Nat.floor x := by omega
  exact abs_logarithmicWindow_shift_weighted_average_sub_le
    x omega h hx hlo hup hfloor_gap hshift f hf

/-- One eventual logarithmic-window shift bound works simultaneously for
every scalar observable bounded by one. The eventuality depends on the fixed
shift and endpoint hypotheses, but not on the observable. -/
theorem eventually_uniform_abs_logarithmicWindow_shift_weighted_average_sub_le
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (h : ℕ) :
    ∀ᶠ x in atTop, ∀ f : ℕ → ℝ, (∀ k, |f k| ≤ 1) →
      |(∑ k ∈ logarithmicWindow x omega, f (k + h) / (k : ℝ)) /
          (∑ k ∈ logarithmicWindow x omega, 1 / (k : ℝ)) -
        (∑ k ∈ logarithmicWindow x omega, f k / (k : ℝ)) /
          (∑ k ∈ logarithmicWindow x omega, 1 / (k : ℝ))| ≤
        (3 * ((h : ℝ) / (Nat.floor (x / omega x) : ℝ))) /
          (∑ k ∈ logarithmicWindow x omega, 1 / (k : ℝ)) := by
  have hgap := eventually_logarithmicWindow_floor_gap_ge_fixed
    omega homega_atTop homega_upper h
  have hstrict := eventually_logarithmicWindow_floor_gap_ge_fixed
    omega homega_atTop homega_upper 1
  filter_upwards [hgap, hstrict, homega_lower, homega_upper]
    with x hshift hstrict hlo hup
  intro f hf
  have hx : 1 ≤ x := le_trans hlo hup
  have hfloor_gap : Nat.floor (x / omega x) < Nat.floor x := by omega
  exact abs_logarithmicWindow_shift_weighted_average_sub_le
    x omega h hx hlo hup hfloor_gap hshift f hf

/-- Uniform shift estimate for every translation that fits in the current
window. The eventual threshold depends only on the endpoint assumptions, not
on the shift or observable; the explicit fit hypotheses carry the scale
dependence. -/
theorem eventually_uniform_abs_logarithmicWindow_shift_weighted_average_sub_le_of_fits
    (omega : ℝ → ℝ)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x) :
    ∀ᶠ x in atTop, ∀ h : ℕ,
      Nat.floor (x / omega x) < Nat.floor x →
      Nat.floor (x / omega x) + h ≤ Nat.floor x →
      ∀ f : ℕ → ℝ, (∀ k, |f k| ≤ 1) →
        |(∑ k ∈ logarithmicWindow x omega, f (k + h) / (k : ℝ)) /
            (∑ k ∈ logarithmicWindow x omega, 1 / (k : ℝ)) -
          (∑ k ∈ logarithmicWindow x omega, f k / (k : ℝ)) /
            (∑ k ∈ logarithmicWindow x omega, 1 / (k : ℝ))| ≤
          (3 * ((h : ℝ) / (Nat.floor (x / omega x) : ℝ))) /
            (∑ k ∈ logarithmicWindow x omega, 1 / (k : ℝ)) := by
  have hx : ∀ᶠ (x : ℝ) in atTop, 1 ≤ x := by
    exact Filter.eventually_atTop.2 ⟨1, fun x hx => hx⟩
  filter_upwards [hx, homega_lower, homega_upper]
    with x hx hlo hup
  intro h hfloor_gap hshift f hf
  exact abs_logarithmicWindow_shift_weighted_average_sub_le
    x omega h hx hlo hup hfloor_gap hshift f hf

/-- The exact harmonic mass of Tao's logarithmic window is a difference of
harmonic numbers at its endpoint floors. -/
theorem logWindowMass_eq_harmonic_difference
    (x : ℝ) (omega : ℝ → ℝ)
    (hx : 1 ≤ x) (homega : 1 ≤ omega x) (homega_le : omega x ≤ x) :
    (∑ n ∈ logarithmicWindow x omega, 1 / (n : ℝ)) =
      (harmonic (Nat.floor x) : ℝ) -
        (harmonic (Nat.floor (x / omega x)) : ℝ) := by
  rw [logarithmicWindow_eq_Ioc x omega hx homega homega_le]
  have hfloor_le : Nat.floor (x / omega x) ≤ Nat.floor x := by
    apply Nat.floor_mono
    exact div_le_self (by linarith : 0 ≤ x) homega
  rw [show (∑ n ∈ Finset.Ioc (Nat.floor (x / omega x)) (Nat.floor x),
      1 / (n : ℝ)) =
      ∑ n ∈ Finset.Ioc (Nat.floor (x / omega x)) (Nat.floor x),
        (n : ℝ)⁻¹ by congr 1; funext n; rw [one_div]]
  exact sum_Ioc_inv_eq_harmonic_sub hfloor_le

/-- Tao's logarithmic window has harmonic mass within one of `log ω(x)`.
Consequently, when `ω(x)→∞`, this finite normalizer is asymptotic to
`log ω(x)`. -/
theorem logWindowMass_near_log_omega
    (x : ℝ) (omega : ℝ → ℝ)
    (hx : 1 ≤ x) (homega : 1 ≤ omega x) (homega_le : omega x ≤ x) :
    Real.log (omega x) - 1 ≤
        ∑ n ∈ logarithmicWindow x omega, 1 / (n : ℝ) ∧
      (∑ n ∈ logarithmicWindow x omega, 1 / (n : ℝ)) ≤
        Real.log (omega x) + 1 := by
  have hmass := logWindowMass_eq_harmonic_difference x omega hx homega homega_le
  have ht : 1 ≤ x / omega x := by
    rw [le_div_iff₀ (by linarith : 0 < omega x)]
    nlinarith
  have hxlog := log_le_harmonic_floor x (by linarith)
  have hxupper := harmonic_floor_le_one_add_log x hx
  have htlog := log_le_harmonic_floor (x / omega x) (by positivity)
  have htupper := harmonic_floor_le_one_add_log (x / omega x) ht
  have hlogs : Real.log x - Real.log (x / omega x) = Real.log (omega x) := by
    rw [Real.log_div (by positivity) (by linarith : omega x ≠ 0)]
    ring
  rw [hmass]
  constructor
  · rw [← hlogs]
    linarith
  · rw [← hlogs]
    linarith

/-- Under only the endpoint conditions `1≤ω(x)≤x` and `ω(x)→∞`, the
normalized logarithmic mass of Tao's window tends to one. This proves the
normalizer asymptotic independently of any Chowla cancellation. -/
theorem tendsto_logWindowMass_div_log_omega
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x) :
    Tendsto (fun x =>
      (∑ n ∈ logarithmicWindow x omega, 1 / (n : ℝ)) /
        Real.log (omega x)) atTop (nhds 1) := by
  let error : ℝ → ℝ := fun x =>
    (∑ n ∈ logarithmicWindow x omega, 1 / (n : ℝ)) -
      Real.log (omega x)
  have hlog_atTop : Tendsto (fun x => Real.log (omega x)) atTop atTop :=
    Real.tendsto_log_atTop.comp homega_atTop
  have herror_lower : ∀ᶠ x in atTop, -1 ≤ error x := by
    filter_upwards [homega_lower, homega_upper] with x hlo hup
    have hx : 1 ≤ x := le_trans hlo hup
    have hmass := logWindowMass_near_log_omega x omega hx hlo hup
    dsimp [error]
    linarith [hmass.1]
  have herror_upper : ∀ᶠ x in atTop, error x ≤ 1 := by
    filter_upwards [homega_lower, homega_upper] with x hlo hup
    have hx : 1 ≤ x := le_trans hlo hup
    have hmass := logWindowMass_near_log_omega x omega hx hlo hup
    dsimp [error]
    linarith [hmass.2]
  have herror_small : Tendsto (fun x => error x / Real.log (omega x))
      atTop (nhds 0) :=
    tendsto_bdd_div_atTop_nhds_zero herror_lower herror_upper hlog_atTop
  have hlog_pos : ∀ᶠ x in atTop, 0 < Real.log (omega x) :=
    hlog_atTop.eventually (Ioi_mem_atTop 0)
  have hratio_eq : ∀ᶠ x in atTop,
      ((∑ n ∈ logarithmicWindow x omega, 1 / (n : ℝ)) /
          Real.log (omega x)) =
        1 + error x / Real.log (omega x) := by
    filter_upwards [hlog_pos] with x hx
    dsimp [error]
    field_simp
    ring
  have hlimit : Tendsto (fun x => 1 + error x / Real.log (omega x))
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add herror_small
  exact (Filter.tendsto_congr' hratio_eq).2 hlimit

/-- The unnormalized harmonic mass of Tao's logarithmic window tends to
infinity whenever `ω(x)→∞` and the endpoint conditions hold eventually. -/
theorem tendsto_logWindowMass_atTop
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x) :
    Tendsto (fun x =>
      ∑ n ∈ logarithmicWindow x omega, 1 / (n : ℝ)) atTop atTop := by
  have hlog : Tendsto (fun x => Real.log (omega x)) atTop atTop :=
    Real.tendsto_log_atTop.comp homega_atTop
  have hlog_sub : Tendsto (fun x => Real.log (omega x) - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-1 : ℝ) hlog
  have hmass_lower : ∀ᶠ x in atTop,
      Real.log (omega x) - 1 ≤
        ∑ n ∈ logarithmicWindow x omega, 1 / (n : ℝ) := by
    filter_upwards [homega_lower, homega_upper] with x hlo hup
    exact (logWindowMass_near_log_omega x omega (le_trans hlo hup) hlo hup).1
  exact Filter.tendsto_atTop_mono' atTop hmass_lower hlog_sub

/-- For each fixed translation and each fixed bounded observable,
the normalized logarithmic-window average is asymptotically translation
invariant. This is the scalar-observable form of the finite shift estimate;
it does not assert entropy continuity for a growing state alphabet. -/
theorem tendsto_logarithmicWindow_shift_weighted_average_difference
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (h : ℕ) (f : ℕ → ℝ) (hf : ∀ k, |f k| ≤ 1) :
    Tendsto (fun x =>
      |(∑ k ∈ logarithmicWindow x omega, f (k + h) / (k : ℝ)) /
          (∑ k ∈ logarithmicWindow x omega, 1 / (k : ℝ)) -
        (∑ k ∈ logarithmicWindow x omega, f k / (k : ℝ)) /
          (∑ k ∈ logarithmicWindow x omega, 1 / (k : ℝ))|)
      atTop (nhds 0) := by
  let mass : ℝ → ℝ := fun x =>
    ∑ k ∈ logarithmicWindow x omega, 1 / (k : ℝ)
  have hmass : Tendsto mass atTop atTop := by
    simpa [mass] using
      tendsto_logWindowMass_atTop omega homega_atTop homega_lower homega_upper
  have hinv : Tendsto (fun x => (mass x)⁻¹) atTop (nhds 0) :=
    hmass.inv_tendsto_atTop
  have hsmall : Tendsto (fun x => (3 * (h : ℝ)) / mass x)
      atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds.mul hinv :
        Tendsto (fun x => (3 * (h : ℝ)) * (mass x)⁻¹) atTop (nhds (3 * (h : ℝ) * 0)))
  have hshift := eventually_abs_logarithmicWindow_shift_weighted_average_sub_le
    omega homega_atTop homega_lower homega_upper h f hf
  have hmass_pos : ∀ᶠ x in atTop, 0 < mass x :=
    hmass.eventually (Ioi_mem_atTop 0)
  have hupper : ∀ᶠ x in atTop,
      |(∑ k ∈ logarithmicWindow x omega, f (k + h) / (k : ℝ)) / mass x -
        (∑ k ∈ logarithmicWindow x omega, f k / (k : ℝ)) / mass x| ≤
          (3 * (h : ℝ)) / mass x := by
    filter_upwards [hshift, hmass_pos, homega_lower, homega_upper]
      with x hbound hmassx hlo hup
    have hratio : 1 ≤ x / omega x := by
      rw [le_div_iff₀ (by linarith : 0 < omega x)]
      nlinarith
    have hmpos : 0 < Nat.floor (x / omega x) :=
      Nat.floor_pos.mpr hratio
    have hmreal : 1 ≤ (Nat.floor (x / omega x) : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hmpos)
    have hquot : (h : ℝ) / (Nat.floor (x / omega x) : ℝ) ≤ (h : ℝ) := by
      apply (div_le_iff₀ (by positivity)).2
      have hnonneg : 0 ≤ (h : ℝ) := Nat.cast_nonneg h
      nlinarith [hnonneg]
    have hnum :
        3 * ((h : ℝ) / (Nat.floor (x / omega x) : ℝ)) ≤ 3 * (h : ℝ) :=
      mul_le_mul_of_nonneg_left hquot (by norm_num)
    have hscaled := div_le_div_of_nonneg_right hnum hmassx.le
    simpa [mass] using le_trans hbound hscaled
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hsmall
    (Filter.Eventually.of_forall fun x => abs_nonneg _)
    hupper

end

end InfoGeometry.Arithmetic.TaoChowlaFiniteStage

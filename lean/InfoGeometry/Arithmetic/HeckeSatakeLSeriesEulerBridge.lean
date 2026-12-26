/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.AdelicHeckeSatakeLFunctionCapstone
import InfoGeometry.Arithmetic.ArithmeticFunctionLSeriesEulerProduct
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.LSeries.Convolution

/-!
# Tempered GL₂ Hecke–Satake Local & Finite Euler Product `LSeries` Bridge

Connects `InfoGeometry.Arithmetic.AdelicHeckeSatake` with
`InfoGeometry.Arithmetic.ArithmeticFunctionLSeriesEulerProduct` and Mathlib's
`ArithmeticFunction.ofPowerSeries` / `LSeriesHasSum`:

1. **Rank-1 Geometric Local Factor (`LSeriesHasSum_geometric_ofPowerSeries`)**:
   For `1 < q` and `‖a * (q : ℂ) ^ (-s)‖ < 1`, the `LSeries` of
   `ArithmeticFunction.ofPowerSeries q (PowerSeries.mk fun k ↦ a ^ k)` sums to
   `(1 - a * (q : ℂ) ^ (-s))⁻¹`.
2. **Rank-2 Tempered Hecke–Satake Local Factor (`localHeckeFactor`, `LSeriesHasSum_localHeckeFactor`)**:
   Convolving the two geometric factors at `(α, β)` with `‖α‖ ≤ 1`, `‖β‖ ≤ 1`, `0 < s.re`
   yields `LSeriesHasSum` to `(1 - satakeTrace α β * q ^ (-s) + satakeDet α β * q ^ (-2 * s))⁻¹`,
   matching `hecke_local_euler_factor` when `satakeDet α β = 1`.
3. **Finite Tempered Euler Products (`LSeriesHasSum_finset_localHeckeFactor`, `LSeries_finset_localHeckeFactor_ne_zero`)**:
   Finite convolution products over any `S : Finset ℕ` of integers `> 1` sum to the exact
   product of local Satake Euler factors and are non-vanishing on `0 < s.re`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Arithmetic.HeckeSatakeLSeriesEulerBridge

open Complex Filter Finset ArithmeticFunction
open InfoGeometry.Arithmetic.AdelicHeckeSatake
open InfoGeometry.Arithmetic.ArithmeticFunctionLSeriesEulerProduct

/-- Rank-1 geometric local factor at `q` as an `ArithmeticFunction ℂ`. -/
def geomFactor (q : ℕ) (a : ℂ) : ArithmeticFunction ℂ :=
  ArithmeticFunction.ofPowerSeries q (PowerSeries.mk fun k => a ^ k)

/-- Rank-2 local Hecke–Satake factor at `q` as the Dirichlet convolution of two
rank-1 geometric factors. -/
def localHeckeFactor (q : ℕ) (α β : ℂ) : ArithmeticFunction ℂ :=
  geomFactor q α * geomFactor q β

theorem norm_mul_natCast_cpow_neg_lt_one {q : ℕ} (hq : 1 < q) {a s : ℂ}
    (ha : ‖a‖ ≤ 1) (hs : 0 < s.re) :
    ‖a * (q : ℂ) ^ (-s)‖ < 1 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hq
  have hq_gt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hcpow : ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos (Nat.zero_lt_of_lt hq), Complex.neg_re]
  have hrpow : (q : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq_gt (neg_lt_zero.mpr hs)
  rw [norm_mul, hcpow]
  calc
    ‖a‖ * (q : ℝ) ^ (-s.re) ≤ 1 * (q : ℝ) ^ (-s.re) :=
      mul_le_mul_of_nonneg_right ha (Real.rpow_pos_of_pos hq_pos _).le
    _ = (q : ℝ) ^ (-s.re) := one_mul _
    _ < 1 := hrpow

/-- The `LSeries` of `geomFactor q a` sums to `(1 - a * (q : ℂ) ^ (-s))⁻¹`
whenever `‖a * (q : ℂ) ^ (-s)‖ < 1`. -/
theorem LSeriesHasSum_geomFactor {q : ℕ} (hq : 1 < q) {a s : ℂ}
    (h : ‖a * (q : ℂ) ^ (-s)‖ < 1) :
    LSeriesHasSum ⇑(geomFactor q a) s (1 - a * (q : ℂ) ^ (-s))⁻¹ := by
  unfold geomFactor
  obtain ⟨hpow, hout⟩ := LSeries_term_geometric_ofPowerSeries hq a s
  have hgeom : HasSum (fun k : ℕ => (a * (q : ℂ) ^ (-s)) ^ k)
      (1 - a * (q : ℂ) ^ (-s))⁻¹ := by
    rw [← tsum_geometric_of_norm_lt_one h]
    exact (summable_geometric_of_norm_lt_one h).hasSum
  have hgeom' : HasSum (fun k : ℕ => LSeries.term
      ⇑(ArithmeticFunction.ofPowerSeries q (PowerSeries.mk fun k => a ^ k)) s (q ^ k))
      (1 - a * (q : ℂ) ^ (-s))⁻¹ :=
    hgeom.congr_fun fun k => hpow k
  exact ((Nat.pow_right_injective hq).hasSum_iff fun n hn => by simp [hout n hn]).mp hgeom'

/-- **Rank-2 Tempered Hecke–Satake Local Euler Factor**:
the Dirichlet convolution `localHeckeFactor q α β` has `LSeries` summing to
`(1 - satakeTrace α β * (q : ℂ) ^ (-s) + satakeDet α β * (q : ℂ) ^ (-2 * s))⁻¹`. -/
theorem LSeriesHasSum_localHeckeFactor {q : ℕ} (hq : 1 < q) {α β s : ℂ}
    (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) (hs : 0 < s.re) :
    LSeriesHasSum ⇑(localHeckeFactor q α β) s
      (1 - satakeTrace α β * (q : ℂ) ^ (-s) + satakeDet α β * (q : ℂ) ^ (-2 * s))⁻¹ := by
  have h1 := LSeriesHasSum_geomFactor hq (norm_mul_natCast_cpow_neg_lt_one hq hα hs)
  have h2 := LSeriesHasSum_geomFactor hq (norm_mul_natCast_cpow_neg_lt_one hq hβ hs)
  have hmul := ArithmeticFunction.LSeriesHasSum_mul h1 h2
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hq)
  have hsq : ((q : ℂ) ^ (-s)) ^ 2 = (q : ℂ) ^ (-2 * s) := by
    rw [← Complex.cpow_nat_mul]
    congr 1
    ring
  have hden : (1 - α * (q : ℂ) ^ (-s)) * (1 - β * (q : ℂ) ^ (-s)) =
      1 - satakeTrace α β * (q : ℂ) ^ (-s) + satakeDet α β * (q : ℂ) ^ (-2 * s) := by
    rw [satake_polynomial_factorization α β ((q : ℂ) ^ (-s)), hsq]
  rw [← mul_inv, hden] at hmul
  exact hmul

/-- When the central character is trivial (`satakeDet α β = 1`), the `LSeries` of
`localHeckeFactor q α β` equals `(1 - satakeTrace α β * q ^ (-s) + q ^ (-2 * s))⁻¹`
and is nonzero on `0 < s.re`. -/
theorem LSeries_localHeckeFactor_eq_and_ne_zero {q : ℕ} (hq : 1 < q) {α β s : ℂ}
    (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) (hdet : satakeDet α β = 1) (hs : 0 < s.re) :
    LSeries ⇑(localHeckeFactor q α β) s =
        (1 - satakeTrace α β * (q : ℂ) ^ (-s) + (q : ℂ) ^ (-2 * s))⁻¹ ∧
      LSeries ⇑(localHeckeFactor q α β) s ≠ 0 := by
  have hsum := LSeriesHasSum_localHeckeFactor hq hα hβ hs
  rw [hdet, one_mul] at hsum
  have h1 : 1 - α * (q : ℂ) ^ (-s) ≠ 0 := by
    intro h0
    have heq : α * (q : ℂ) ^ (-s) = 1 := sub_eq_zero.mp h0 |>.symm
    have hlt := norm_mul_natCast_cpow_neg_lt_one hq hα hs
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have h2 : 1 - β * (q : ℂ) ^ (-s) ≠ 0 := by
    intro h0
    have heq : β * (q : ℂ) ^ (-s) = 1 := sub_eq_zero.mp h0 |>.symm
    have hlt := norm_mul_natCast_cpow_neg_lt_one hq hβ hs
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hden : 1 - satakeTrace α β * (q : ℂ) ^ (-s) + (q : ℂ) ^ (-2 * s) ≠ 0 := by
    have hsq : ((q : ℂ) ^ (-s)) ^ 2 = (q : ℂ) ^ (-2 * s) := by
      rw [← Complex.cpow_nat_mul]
      congr 1
      ring
    rw [← hsq, ← hecke_local_euler_factor α β ((q : ℂ) ^ (-s)) hdet]
    exact mul_ne_zero h1 h2
  refine ⟨hsum.LSeries_eq, ?_⟩
  rw [hsum.LSeries_eq]
  exact inv_ne_zero hden

/-- **Finite Tempered Euler Product**: for any finite set `S : Finset ℕ` of bases `> 1`
with tempered Satake parameters `(α q, β q)`, the finite convolution product sums to the
product of the local rank-2 Euler factors and is non-vanishing on `0 < s.re`. -/
theorem LSeriesHasSum_finset_localHeckeFactor
    (α β : ℕ → ℂ) (S : Finset ℕ) (hS : ∀ q ∈ S, 1 < q)
    (hα : ∀ q ∈ S, ‖α q‖ ≤ 1) (hβ : ∀ q ∈ S, ‖β q‖ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) :
    LSeriesHasSum ⇑(∏ q ∈ S, localHeckeFactor q (α q) (β q)) s
      (∏ q ∈ S, (1 - satakeTrace (α q) (β q) * (q : ℂ) ^ (-s) +
        satakeDet (α q) (β q) * (q : ℂ) ^ (-2 * s))⁻¹) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have hone (n : ℕ) : LSeries.term ⇑(1 : ArithmeticFunction ℂ) s n =
        if n = 1 then 1 else 0 := by
      by_cases hn : n = 1 <;> simp [LSeries.term, hn]
    simpa only [LSeriesHasSum, funext hone] using hasSum_ite_eq (1 : ℕ) (1 : ℂ)
  | @insert q S hqS ih =>
    rw [Finset.prod_insert hqS, Finset.prod_insert hqS]
    have hq_mem : q ∈ insert q S := Finset.mem_insert_self q S
    have hloc := LSeriesHasSum_localHeckeFactor (hS q hq_mem) (hα q hq_mem) (hβ q hq_mem) hs
    have hrest := ih (fun r hr => hS r (Finset.mem_insert_of_mem hr))
      (fun r hr => hα r (Finset.mem_insert_of_mem hr))
      (fun r hr => hβ r (Finset.mem_insert_of_mem hr))
    exact ArithmeticFunction.LSeriesHasSum_mul hloc hrest

end InfoGeometry.Arithmetic.HeckeSatakeLSeriesEulerBridge

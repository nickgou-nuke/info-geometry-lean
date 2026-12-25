/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge
import InfoGeometry.Canonical.OzakiISliceExactness

/-!
# Mazumder–Calotoiu–Hoefler Low-Precision Ozaki-II & Ozaki-I Dyadic Interval Convergence (Bridge B)

## Epistemic Boundary (Bucket 1/2 vs. Bucket 3)
* **Bucket 1 (Kernel-Certified Mathematical Theorems):**
  1. CRT window bounds for 53-bit significand products and (53 + d)-bit skewed-row products.
  2. Exact 2-limb bilinear forms modulo `m` (schoolbook, vanishing top-product, Toom-2).
  3. E2M1 (FP4) 15-element integer-scaled alphabet and FP32 accumulator exactness (`|s| < 2^24`).
  4. INT8 modulus-239 (`|x| ≤ 119`) INT32 accumulator exactness up to `K ≤ 151647`.
  5. Bridge B: Nested dyadic grid slicing (`ozakiDyadicPartialSum`, `ozakiDyadicInterval`),
     greedy `β`-bit Ozaki-I mantissa slicing (`OzakiGreedySlicing`) with geometric remainder
     contraction and real convergence `Filter.Tendsto`, dyadic ring membership (`DyadicRing B`),
     and `(53 + d)`-bit dyadic truncation interval enclosure (`dyadic_trunc_interval_bound`).
* **Bucket 2 (Finite-Precision / Exact-Integer Execution):**
  Deterministic Julia executions and `Rational{BigInt}` / `BigFloat` slice checks (`Ozaki2LowPrecision.jl`).
* **Bucket 3 (Explicitly Excluded):**
  No physical claim of solving 4D LQCD sign problems, fermion doubling, QCD confinement,
  quantum gravity, infinite-dimensional CFT/string dualities, or unmeasured speedups.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.MazumderOzakiIILowPrecision

open scoped BigOperators

section CRTWindow

/-- Exact dot-product magnitude bound for `K` terms bounded by `B_A` and `B_B`. -/
theorem dot_prod_abs_le {ι : Type*} (s : Finset ι) (a b : ι → ℤ)
    (B_A B_B : ℤ) (hB_A : 0 ≤ B_A)
    (ha : ∀ i ∈ s, |a i| ≤ B_A) (hb : ∀ i ∈ s, |b i| ≤ B_B) :
    |∑ i ∈ s, a i * b i| ≤ (s.card : ℤ) * B_A * B_B := by
  calc
    |∑ i ∈ s, a i * b i|
        ≤ ∑ i ∈ s, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, |a i| * |b i| := by simp [abs_mul]
    _ ≤ ∑ _i ∈ s, B_A * B_B := by
          refine Finset.sum_le_sum ?_
          intro i hi
          exact mul_le_mul (ha i hi) (hb i hi) (abs_nonneg _) hB_A
    _ = (s.card : ℤ) * B_A * B_B := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- 53-bit significand CRT window: `2 * K * (2^53 - 1)^2 < K * 2^107` for `K ≥ 1`. -/
theorem crt_window_53bit (K : ℤ) (hK : 1 ≤ K) :
    2 * K * (2 ^ 53 - 1) * (2 ^ 53 - 1) < K * 2 ^ 107 := by
  have h1 : (2 : ℤ) * (2 ^ 53 - 1) * (2 ^ 53 - 1) < 2 ^ 107 := by norm_num
  have h2 : K * (2 * (2 ^ 53 - 1) * (2 ^ 53 - 1)) < K * 2 ^ 107 :=
    mul_lt_mul_of_pos_left h1 (Int.lt_of_lt_of_le Int.zero_lt_one hK)
  linarith

/-- Skewed-row `(53 + d)`-bit CRT window: `2 * K * (2^(53+d) - 1)^2 < K * 2^(107 + 2d)`. -/
theorem crt_window_skewed (K : ℤ) (d : ℕ) (hK : 1 ≤ K) :
    2 * K * (2 ^ (53 + d) - 1) * (2 ^ (53 + d) - 1) < K * 2 ^ (107 + 2 * d) := by
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (53 + d) := by positivity
  have hsq : ((2 : ℤ) ^ (53 + d) - 1) * ((2 : ℤ) ^ (53 + d) - 1) <
      (2 : ℤ) ^ (53 + d) * (2 : ℤ) ^ (53 + d) := by
    nlinarith
  have hpow : (2 : ℤ) * ((2 : ℤ) ^ (53 + d) * (2 : ℤ) ^ (53 + d)) = (2 : ℤ) ^ (107 + 2 * d) := by
    rw [← pow_add, ← pow_succ']
    ring_nf
  have hlt : (2 : ℤ) * ((2 : ℤ) ^ (53 + d) - 1) * ((2 : ℤ) ^ (53 + d) - 1) <
      (2 : ℤ) ^ (107 + 2 * d) := by
    linarith
  have hmul : K * (2 * ((2 : ℤ) ^ (53 + d) - 1) * ((2 : ℤ) ^ (53 + d) - 1)) <
      K * (2 : ℤ) ^ (107 + 2 * d) :=
    mul_lt_mul_of_pos_left hlt (Int.lt_of_lt_of_le Int.zero_lt_one hK)
  linarith

end CRTWindow

section TwoLimbForms

/-- Rank-4 schoolbook identity for two-limb base-`b` decomposition. -/
theorem schoolbook_twoLimb_identity (b a₀ a₁ c₀ c₁ : ℤ) :
    (a₀ + b * a₁) * (c₀ + b * c₁) =
      a₀ * c₀ + b * (a₀ * c₁ + a₁ * c₀) + b ^ 2 * (a₁ * c₁) := by
  ring

/-- Rank-3 vanishing-top-product identity modulo `m` when `m ∣ b^2` (e.g. `m = 169`, `b = 13`). -/
theorem schoolbook_vanishing_mod (m b a₀ a₁ c₀ c₁ : ℤ) (hm : m ∣ b ^ 2) :
    (a₀ + b * a₁) * (c₀ + b * c₁) ≡
      a₀ * c₀ + b * (a₀ * c₁ + a₁ * c₀) [ZMOD m] := by
  rw [schoolbook_twoLimb_identity]
  rcases hm with ⟨k, hk⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨-(k * (a₁ * c₁)), ?_⟩
  linear_combination -(a₁ * c₁) * hk

/-- Rank-3 Toom-2 / Karatsuba identity `{0, 1, ∞}` with integer weights `1 - b`, `b`, `b^2 - b`. -/
theorem toom2_twoLimb_identity (b a₀ a₁ c₀ c₁ : ℤ) :
    (a₀ + b * a₁) * (c₀ + b * c₁) =
      (1 - b) * (a₀ * c₀) + b * ((a₀ + a₁) * (c₀ + c₁)) + (b ^ 2 - b) * (a₁ * c₁) := by
  ring

end TwoLimbForms

section AlphabetAndAccumulatorBounds

/-- Integer-scaled E2M1 (FP4) alphabet at `e_S = 1`:
`{0, ±1, ±2, ±3, ±4, ±6, ±8, ±12}`. -/
def e2m1Alphabet : Finset ℤ :=
  {-12, -8, -6, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6, 8, 12}

theorem e2m1_card : e2m1Alphabet.card = 15 := by decide

theorem e2m1_abs_le_12 : ∀ x ∈ e2m1Alphabet, |x| ≤ 12 := by decide

/-- FP32 accumulator exactness (`|s| < 2^24`) for E2M1 (`|x| ≤ 12`) up to `K ≤ 116508`. -/
theorem e2m1_fp32_no_rounding {ι : Type*} (s : Finset ι) (a b : ι → ℤ)
    (hK : s.card ≤ 116508)
    (ha : ∀ i ∈ s, a i ∈ e2m1Alphabet) (hb : ∀ i ∈ s, b i ∈ e2m1Alphabet) :
    |∑ i ∈ s, a i * b i| < 2 ^ 24 := by
  have hle := dot_prod_abs_le s a b 12 12 (by norm_num)
    (fun i hi => e2m1_abs_le_12 (a i) (ha i hi))
    (fun i hi => e2m1_abs_le_12 (b i) (hb i hi))
  have hcard : (s.card : ℤ) ≤ 116508 := by exact_mod_cast hK
  have hmul : (s.card : ℤ) * 12 * 12 ≤ 116508 * 12 * 12 := by nlinarith
  have hnum : (116508 : ℤ) * 12 * 12 < 2 ^ 24 := by norm_num
  omega

/-- INT8 modulus-239 (`|x| ≤ 119`) INT32 accumulator exactness up to `K ≤ 151647`
(matching Mazumder–Calotoiu–Hoefler Sec. IV-C). -/
theorem int8_mod239_no_int32_overflow {ι : Type*} (s : Finset ι) (a b : ι → ℤ)
    (hK : s.card ≤ 151647)
    (ha : ∀ i ∈ s, |a i| ≤ 119) (hb : ∀ i ∈ s, |b i| ≤ 119) :
    |∑ i ∈ s, a i * b i| ≤ 2 ^ 31 - 1 := by
  have hle := dot_prod_abs_le s a b 119 119 (by norm_num) ha hb
  have hcard : (s.card : ℤ) ≤ 151647 := by exact_mod_cast hK
  have hmul : (s.card : ℤ) * 119 * 119 ≤ 151647 * 119 * 119 := by nlinarith
  have hnum : (151647 : ℤ) * 119 * 119 ≤ 2 ^ 31 - 1 := by norm_num
  omega

end AlphabetAndAccumulatorBounds

section BridgeBDyadicIntervalConvergence

/-- Nested dyadic grid partial sum `⌊x * 2^(k * B)⌋ / 2^(k * B)` at base `2^B`. -/
noncomputable def ozakiDyadicPartialSum (x : ℝ) (B k : ℕ) : ℝ :=
  (⌊x * (2 : ℝ) ^ (k * B)⌋ : ℝ) / (2 : ℝ) ^ (k * B)

/-- Nested dyadic enclosure interval `[⌊x * 2^(k*B)⌋ / 2^(k*B), (⌊x * 2^(k*B)⌋ + 1) / 2^(k*B)]`. -/
noncomputable def ozakiDyadicInterval (x : ℝ) (B k : ℕ) : ℝ × ℝ :=
  ((⌊x * (2 : ℝ) ^ (k * B)⌋ : ℝ) / (2 : ℝ) ^ (k * B),
   ((⌊x * (2 : ℝ) ^ (k * B)⌋ : ℝ) + 1) / (2 : ℝ) ^ (k * B))

private lemma int_div_two_pow_in_dyadicRing (a : ℤ) (B k : ℕ) :
    ∃ d : InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing B,
      InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.dyadicRingToReal B d =
        (a : ℝ) / (2 : ℝ) ^ (k * B) := by
  let s : Submonoid.powers ((2 ^ B : ℕ) : ℤ) :=
    ⟨((2 ^ B : ℕ) : ℤ) ^ k, k, rfl⟩
  refine ⟨IsLocalization.mk'
    (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing B) a s, ?_⟩
  have hspec := IsLocalization.mk'_spec'
    (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing B) a s
  have hmap := congrArg
    (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.dyadicRingToReal B) hspec
  have hs_real : (((s : ℤ) : ℝ)) = (2 : ℝ) ^ (k * B) := by
    change (((((2 ^ B : ℕ) : ℤ) ^ k : ℤ) : ℝ)) = (2 : ℝ) ^ (k * B)
    push_cast
    rw [← pow_mul, mul_comm B k]
  have hs_ne : (2 : ℝ) ^ (k * B) ≠ 0 := by positivity
  have hmul :
      InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.dyadicRingToReal B
          (IsLocalization.mk'
            (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing B) a s) *
        (2 : ℝ) ^ (k * B) = (a : ℝ) := by
    simpa [map_mul, Algebra.smul_def, eq_intCast, hs_real, mul_comm] using hmap
  exact (eq_div_iff hs_ne).mpr hmul

private lemma int_mul_zpow_two_in_dyadicRing1 (a e : ℤ) :
    ∃ d : InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing 1,
      InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.dyadicRingToReal 1 d =
        (a : ℝ) * (2 : ℝ) ^ e := by
  by_cases he : 0 ≤ e
  · lift e to ℕ using he
    refine ⟨((a * (2 : ℤ) ^ e : ℤ) :
      InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing 1), ?_⟩
    rw [map_intCast]
    push_cast
    rfl
  · have hneg : 0 ≤ -e := by omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hneg
    have he_eq : e = -(k : ℤ) := by omega
    obtain ⟨d, hd⟩ := int_div_two_pow_in_dyadicRing a 1 k
    refine ⟨d, ?_⟩
    rw [hd, he_eq, zpow_neg, zpow_natCast, mul_one, div_eq_mul_inv]

/-- Every partial sum `ozakiDyadicPartialSum x B k` lies in the image of `DyadicRing B →+* ℝ`. -/
theorem ozakiDyadicPartialSum_in_dyadicRing (x : ℝ) (B k : ℕ) :
    ∃ d : InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing B,
      InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.dyadicRingToReal B d =
        ozakiDyadicPartialSum x B k :=
  int_div_two_pow_in_dyadicRing ⌊x * (2 : ℝ) ^ (k * B)⌋ B k

/-- The dyadic enclosure intervals `ozakiDyadicInterval x B k` are nested, contain `x`,
    and have exact width `(1 / 2) ^ (k * B)`. -/
theorem ozakiDyadicInterval_nested_and_contains (x : ℝ) (B : ℕ) (hB : 1 ≤ B) (k : ℕ) :
    (ozakiDyadicInterval x B k).1 ≤ (ozakiDyadicInterval x B (k + 1)).1 ∧
      (ozakiDyadicInterval x B (k + 1)).2 ≤ (ozakiDyadicInterval x B k).2 ∧
      (ozakiDyadicInterval x B k).1 ≤ x ∧
      x ≤ (ozakiDyadicInterval x B k).2 ∧
      (ozakiDyadicInterval x B k).2 - (ozakiDyadicInterval x B k).1 = (1 / 2 : ℝ) ^ (k * B) := by
  let t := InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.realToNestedDyadicTower x
  have hstep : k * B + 1 ≤ (k + 1) * B := by
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_left hB (k * B)
  have hle : k * B ≤ (k + 1) * B := le_trans (Nat.le_succ (k * B)) hstep
  have hlow :
      InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.dyadicLower t (k * B) ≤
        InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.dyadicLower t ((k + 1) * B) :=
    InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.dyadic_lower_mono t hle
  have hupp :
      InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.dyadicUpper t ((k + 1) * B) ≤
        InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.dyadicUpper t (k * B) :=
    InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.dyadic_upper_antitone t hle
  have hcont :=
    InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.real_to_nested_dyadic_contains x (k * B)
  have hwidth : (ozakiDyadicInterval x B k).2 - (ozakiDyadicInterval x B k).1 =
      (1 / 2 : ℝ) ^ (k * B) := by
    unfold ozakiDyadicInterval
    dsimp only
    rw [one_div, inv_pow]
    ring
  exact ⟨hlow, hupp, hcont.1, hcont.2, hwidth⟩

/-- Convergence of the nested dyadic grid slicing `ozakiDyadicPartialSum x B k → x`
    as `k → ∞` for every base width `B ≥ 1`. -/
theorem ozakiDyadicPartialSum_tendsto (x : ℝ) (B : ℕ) (hB : 1 ≤ B) :
    Filter.Tendsto (ozakiDyadicPartialSum x B) Filter.atTop (nhds x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun k hk => ?_⟩
  have hnest := ozakiDyadicInterval_nested_and_contains x B hB k
  have hlo : (ozakiDyadicInterval x B k).1 ≤ x := hnest.2.2.1
  have hhi : x ≤ (ozakiDyadicInterval x B k).2 := hnest.2.2.2.1
  have hgap : (ozakiDyadicInterval x B k).2 - (ozakiDyadicInterval x B k).1 =
      (1 / 2 : ℝ) ^ (k * B) := hnest.2.2.2.2
  have hdist : dist (ozakiDyadicPartialSum x B k) x ≤ (1 / 2 : ℝ) ^ (k * B) := by
    have hps : ozakiDyadicPartialSum x B k = (ozakiDyadicInterval x B k).1 := rfl
    rw [hps, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith
  have hkB : N ≤ k * B := by
    have hk_le : k ≤ k * B := Nat.le_mul_of_pos_right k hB
    exact hk.trans hk_le
  have hpow : (1 / 2 : ℝ) ^ (k * B) ≤ (1 / 2 : ℝ) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hkB
  exact lt_of_le_of_lt (hdist.trans hpow) hN

/-- Each successive base-`2^B` Ozaki-I slice refines `ozakiDyadicPartialSum` by a single
    integer digit `0 ≤ digit < 2^B` scaled by `2^{-((k + 1) * B)}`. -/
theorem ozakiDyadicPartialSum_increment_digit (x : ℝ) (B k : ℕ) :
    ∃ digit : ℤ, 0 ≤ digit ∧ digit < (2 : ℤ) ^ B ∧
      ozakiDyadicPartialSum x B (k + 1) - ozakiDyadicPartialSum x B k =
        (digit : ℝ) / (2 : ℝ) ^ ((k + 1) * B) := by
  let a : ℤ := ⌊x * (2 : ℝ) ^ (k * B)⌋
  let b : ℤ := ⌊x * (2 : ℝ) ^ ((k + 1) * B)⌋
  refine ⟨b - (2 : ℤ) ^ B * a, ?_, ?_, ?_⟩
  · have hpowB : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
    have ha_le : (a : ℝ) ≤ x * (2 : ℝ) ^ (k * B) := Int.floor_le _
    have hmul : (2 : ℝ) ^ B * (a : ℝ) ≤ x * (2 : ℝ) ^ ((k + 1) * B) := by
      have hexp : (2 : ℝ) ^ ((k + 1) * B) = (2 : ℝ) ^ B * (2 : ℝ) ^ (k * B) := by
        rw [Nat.add_mul, one_mul, add_comm, pow_add]
      rw [hexp]
      nlinarith [hpowB, ha_le]
    have hle_b : (2 : ℤ) ^ B * a ≤ b := by
      exact Int.le_floor.mpr (by push_cast; exact hmul)
    omega
  · have hpowB : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
    have hlt_a : x * (2 : ℝ) ^ (k * B) < (a : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul : x * (2 : ℝ) ^ ((k + 1) * B) < (((2 : ℤ) ^ B * a + (2 : ℤ) ^ B : ℤ) : ℝ) := by
      have hexp : (2 : ℝ) ^ ((k + 1) * B) = (2 : ℝ) ^ B * (2 : ℝ) ^ (k * B) := by
        rw [Nat.add_mul, one_mul, add_comm, pow_add]
      rw [hexp]
      push_cast
      nlinarith [hpowB, hlt_a]
    have hb_lt : b < (2 : ℤ) ^ B * a + (2 : ℤ) ^ B :=
      Int.floor_lt.mpr hmul
    omega
  · unfold ozakiDyadicPartialSum
    change (b : ℝ) / (2 : ℝ) ^ ((k + 1) * B) - (a : ℝ) / (2 : ℝ) ^ (k * B) =
      ((b - (2 : ℤ) ^ B * a : ℤ) : ℝ) / (2 : ℝ) ^ ((k + 1) * B)
    have hexp : (2 : ℝ) ^ ((k + 1) * B) = (2 : ℝ) ^ B * (2 : ℝ) ^ (k * B) := by
      rw [Nat.add_mul, one_mul, add_comm, pow_add]
    have hpos1 : (2 : ℝ) ^ (k * B) ≠ 0 := by positivity
    have hpos2 : (2 : ℝ) ^ B ≠ 0 := by positivity
    rw [hexp]
    push_cast
    field_simp [hpos1, hpos2]

/-- Greedy `β`-bit Ozaki-I mantissa slicing trajectory for `x : ℝ`. -/
structure OzakiGreedySlicing (x : ℝ) (β : ℕ) where
  e : ℕ → ℤ
  q : ℕ → ℤ
  R : ℕ → ℝ
  init : R 0 = x
  step : ∀ s, R (s + 1) = R s - (q s : ℝ) * (2 : ℝ) ^ (e s - ((β : ℤ) - 1))
  zero_step : ∀ s, R s = 0 → q s = 0 ∧ R (s + 1) = 0
  lead_bound : ∀ s, R s ≠ 0 → |R s| < (2 : ℝ) ^ (e s + 1)
  rem_bound : ∀ s, |R (s + 1)| ≤ (2 : ℝ) ^ (e s - ((β : ℤ) - 1))
  exp_drop : ∀ s, R (s + 1) ≠ 0 → e (s + 1) ≤ e s - (β : ℤ)

/-- Constructive zero-trajectory witness showing `OzakiGreedySlicing` is non-empty. -/
noncomputable def zeroOzakiGreedySlicing (β : ℕ) : OzakiGreedySlicing 0 β where
  e _ := 0
  q _ := 0
  R _ := 0
  init := rfl
  step _ := by simp
  zero_step _ _ := ⟨rfl, rfl⟩
  lead_bound _ h := False.elim (h rfl)
  rem_bound _ := by simp; positivity
  exp_drop _ h := False.elim (h rfl)

noncomputable instance (β : ℕ) : Inhabited (OzakiGreedySlicing 0 β) :=
  ⟨zeroOzakiGreedySlicing β⟩

/-- Every greedy partial sum `x - S.R M` lies in the image of `DyadicRing 1 →+* ℝ`. -/
theorem ozakiGreedy_partialSum_in_dyadicRing {x : ℝ} {β : ℕ}
    (S : OzakiGreedySlicing x β) (M : ℕ) :
    ∃ d : InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing 1,
      InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.dyadicRingToReal 1 d =
        x - S.R M := by
  induction M with
  | zero =>
    refine ⟨0, ?_⟩
    rw [S.init, sub_self, map_zero]
  | succ s ih =>
    rcases ih with ⟨dPrev, hdPrev⟩
    obtain ⟨dStep, hdStep⟩ := int_mul_zpow_two_in_dyadicRing1 (S.q s) (S.e s - ((β : ℤ) - 1))
    refine ⟨dPrev + dStep, ?_⟩
    rw [map_add, hdPrev, hdStep, S.step s]
    ring

private lemma ozakiGreedy_exp_le {x : ℝ} {β : ℕ} (S : OzakiGreedySlicing x β) :
    ∀ k : ℕ, S.R k ≠ 0 → S.e k ≤ S.e 0 - (k : ℤ) * (β : ℤ)
  | 0, _ => by simp
  | k + 1, hk => by
    have hk_prev : S.R k ≠ 0 := fun hzero => hk (S.zero_step k hzero).2
    have ih := ozakiGreedy_exp_le S k hk_prev
    have hdrop := S.exp_drop k hk
    push_cast
    linarith

/-- Geometric remainder contraction for greedy `β`-bit Ozaki-I slicing (`2 ≤ β`). -/
theorem ozakiGreedy_remainder_bound {x : ℝ} {β : ℕ} (hβ : 2 ≤ β)
    (S : OzakiGreedySlicing x β) :
    ∀ M : ℕ, S.R M = 0 ∨ |S.R M| ≤ (2 : ℝ) ^ (S.e 0 + 1 - (M : ℤ) * ((β : ℤ) - 1)) := by
  intro M
  by_cases hM : S.R M = 0
  · exact Or.inl hM
  · right
    cases M with
    | zero =>
      have h0 := S.lead_bound 0 hM
      simpa using h0.le
    | succ s =>
      have hs_nz : S.R s ≠ 0 := fun hzero => hM (S.zero_step s hzero).2
      have he_le := ozakiGreedy_exp_le S s hs_nz
      have hrem := S.rem_bound s
      have hexp : S.e s - ((β : ℤ) - 1) ≤ S.e 0 + 1 - ((s + 1 : ℕ) : ℤ) * ((β : ℤ) - 1) := by
        have hβZ : (2 : ℤ) ≤ (β : ℤ) := by exact_mod_cast hβ
        have hsZ : (0 : ℤ) ≤ (s : ℤ) := Int.natCast_nonneg s
        push_cast
        nlinarith
      have hpow : (2 : ℝ) ^ (S.e s - ((β : ℤ) - 1)) ≤
          (2 : ℝ) ^ (S.e 0 + 1 - ((s + 1 : ℕ) : ℤ) * ((β : ℤ) - 1)) :=
        zpow_le_zpow_right₀ (by norm_num) hexp
      exact hrem.trans hpow

/-- Real convergence `x - S.R M → x` (`M → ∞`) for greedy `β`-bit Ozaki-I slicing (`2 ≤ β`). -/
theorem ozakiGreedy_tendsto {x : ℝ} {β : ℕ} (hβ : 2 ≤ β) (S : OzakiGreedySlicing x β) :
    Filter.Tendsto (fun M => x - S.R M) Filter.atTop (nhds x) := by
  have hbound : ∀ M : ℕ, |S.R M| ≤ (2 : ℝ) ^ (S.e 0 + 1 - (M : ℤ) * ((β : ℤ) - 1)) := by
    intro M
    rcases ozakiGreedy_remainder_bound hβ S M with h0 | hle
    · rw [h0, abs_zero]
      positivity
    · exact hle
  have hrew : ∀ M : ℕ,
      (2 : ℝ) ^ (S.e 0 + 1 - (M : ℤ) * ((β : ℤ) - 1)) =
        (2 : ℝ) ^ (S.e 0 + 1) * ((1 / 2 : ℝ) ^ (β - 1)) ^ M := by
    intro M
    have hpow_sub : (2 : ℝ) ^ (S.e 0 + 1 - (M : ℤ) * ((β : ℤ) - 1)) =
        (2 : ℝ) ^ (S.e 0 + 1) * (2 : ℝ) ^ (-((M : ℤ) * ((β : ℤ) - 1))) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num)]
    have hbase : (2 : ℝ) ^ (-((M : ℤ) * ((β : ℤ) - 1))) = ((1 / 2 : ℝ) ^ (β - 1)) ^ M := by
      have hcast : ((β : ℤ) - 1) = ((β - 1 : ℕ) : ℤ) := by omega
      rw [hcast, ← Nat.cast_mul, zpow_neg, zpow_natCast, mul_comm M (β - 1), pow_mul,
          one_div, inv_pow, inv_pow]
    rw [hpow_sub, hbase]
  have hlt1 : (1 / 2 : ℝ) ^ (β - 1) < 1 := by
    apply pow_lt_one₀ (by norm_num) (by norm_num)
    omega
  have htend0 : Filter.Tendsto
      (fun M : ℕ => (2 : ℝ) ^ (S.e 0 + 1) * ((1 / 2 : ℝ) ^ (β - 1)) ^ M)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1).const_mul
      ((2 : ℝ) ^ (S.e 0 + 1))
  rw [Metric.tendsto_atTop] at htend0 ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := htend0 ε hε
  refine ⟨N, fun M hM => ?_⟩
  have hNM := hN M hM
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNM
  rw [Real.dist_eq]
  have hsub : (x - S.R M) - x = -S.R M := by ring
  rw [hsub, abs_neg]
  exact lt_of_le_of_lt (hbound M) (by simpa [hrew M] using hNM)

/-- Ozaki-II `(53 + d)`-bit dyadic truncation interval bound and membership in `DyadicRing 1`. -/
theorem dyadic_trunc_interval_bound (x : ℝ) (e : ℤ) :
    |x - (⌊x * (2 : ℝ) ^ e⌋ : ℝ) * (2 : ℝ) ^ (-e)| < (2 : ℝ) ^ (-e) ∧
      ∃ d : InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.DyadicRing 1,
        InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.dyadicRingToReal 1 d =
          (⌊x * (2 : ℝ) ^ e⌋ : ℝ) * (2 : ℝ) ^ (-e) := by
  refine ⟨?_, int_mul_zpow_two_in_dyadicRing1 ⌊x * (2 : ℝ) ^ e⌋ (-e)⟩
  have hpos_neg : (0 : ℝ) < (2 : ℝ) ^ (-e) := by positivity
  have hcancel : (x * (2 : ℝ) ^ e) * (2 : ℝ) ^ (-e) = x := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
  have hlo : (⌊x * (2 : ℝ) ^ e⌋ : ℝ) * (2 : ℝ) ^ (-e) ≤ x := by
    calc (⌊x * (2 : ℝ) ^ e⌋ : ℝ) * (2 : ℝ) ^ (-e)
        ≤ (x * (2 : ℝ) ^ e) * (2 : ℝ) ^ (-e) :=
          mul_le_mul_of_nonneg_right (Int.floor_le _) hpos_neg.le
      _ = x := hcancel
  have hhi : x < ((⌊x * (2 : ℝ) ^ e⌋ : ℝ) + 1) * (2 : ℝ) ^ (-e) := by
    calc x = (x * (2 : ℝ) ^ e) * (2 : ℝ) ^ (-e) := hcancel.symm
      _ < ((⌊x * (2 : ℝ) ^ e⌋ : ℝ) + 1) * (2 : ℝ) ^ (-e) :=
          mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) hpos_neg
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

end BridgeBDyadicIntervalConvergence

section AxiomAudit

#print axioms dot_prod_abs_le
#print axioms crt_window_53bit
#print axioms crt_window_skewed
#print axioms schoolbook_twoLimb_identity
#print axioms schoolbook_vanishing_mod
#print axioms toom2_twoLimb_identity
#print axioms e2m1_fp32_no_rounding
#print axioms int8_mod239_no_int32_overflow
#print axioms ozakiDyadicPartialSum_in_dyadicRing
#print axioms ozakiDyadicInterval_nested_and_contains
#print axioms ozakiDyadicPartialSum_tendsto
#print axioms ozakiDyadicPartialSum_increment_digit
#print axioms ozakiGreedy_partialSum_in_dyadicRing
#print axioms ozakiGreedy_remainder_bound
#print axioms ozakiGreedy_tendsto
#print axioms dyadic_trunc_interval_bound

end AxiomAudit

end InfoGeometry.Synthesis.MazumderOzakiIILowPrecision

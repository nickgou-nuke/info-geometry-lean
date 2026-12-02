/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.OzakiIICRTExactness
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Ozaki Scheme I INT8 Bit-Slice Exactness & GB10 16-Modulus Ozaki II Comparison

This module formalizes the exact mathematical bounds for Ozaki Scheme I
(fixed-exponent INT8 bit-slicing, as used in Ootomo–Ozaki–Yokota `ozIMMU` and
Mukunoki et al.) alongside the 16-modulus GB10 (`sm_121`) extension of
`OzakiIICRTExactness`:

* `ozaki1_dot_product_bound` & `ozaki1_bitwidth_exact_accumulation`: exact
  accumulator non-overflow / error-free condition `2 * b + r ≤ p_acc` whenever
  inner dimension `K ≤ 2 ^ r` and signed slices satisfy `|a i|, |b i| ≤ 2 ^ b`;
* Concrete accumulator proofs for `FP32` (`p_acc = 24`, `K ≤ 64`, `b = 9`) and
  `INT32` Tensor Core IMMA (`p_acc = 31`, `K ≤ 2048` / `K ≤ 65536`, `b = 7`);
* `ozaki1_slice_dot_product_exact`, `ozaki1_triangular_pair_count`, and
  `ozaki1_triangular_truncation_error`: exact bilinear expansion over bit-slices,
  the quadratic triangular GEMM count `S * (S + 1) / 2` (yielding `36` for `S = 8`
  and `45` for `S = 9` in `ozIMMU`), and tail truncation bound;
* `gb10Moduli16`: 16-modulus pairwise-coprime CRT extension of `gb10Moduli15`
  fitting in `__uint128_t` (`2¹²⁵ < ∏ m_r < 2¹²⁸`), proving exact recovery up to
  `2¹¹⁷` (covering `2048 × 2048` 53-bit FP64 contractions) with strictly fewer
  INT8 GEMMs than Ozaki I for every `S ≥ 6`.
-/

namespace InfoGeometry.Canonical.OzakiISliceExactness

open scoped BigOperators
open InfoGeometry.Canonical.OzakiIICRTExactness

section OverflowAndBitwidth

/-- General signed integer dot-product bound: for `K` terms bounded by `B ≥ 0`,
`|∑ a_i b_i| ≤ K * B²`. -/
theorem ozaki1_dot_product_bound (K : ℕ) (B : ℤ) (hB : 0 ≤ B)
    (a b : Fin K → ℤ) (ha : ∀ i, |a i| ≤ B) (hb : ∀ i, |b i| ≤ B) :
    |∑ i : Fin K, a i * b i| ≤ (K : ℤ) * B ^ 2 := by
  calc
    |∑ i : Fin K, a i * b i|
        ≤ ∑ i : Fin K, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin K, |a i| * |b i| := by simp [abs_mul]
    _ ≤ ∑ _i : Fin K, B * B := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul (ha i) (hb i) (abs_nonneg _) hB
    _ = (K : ℤ) * B ^ 2 := by simp [sq]

/-- Signed `INT8` (`[-127, 127]`) dot products cannot overflow `INT32` for `K ≤ 2¹⁷`. -/
theorem ozaki1_int8_sym127_no_overflow (K : ℕ) (hK : K ≤ 2 ^ 17)
    (a b : Fin K → ℤ) (ha : ∀ i, |a i| ≤ 127) (hb : ∀ i, |b i| ≤ 127) :
    |∑ i : Fin K, a i * b i| < 2 ^ 31 := by
  have h := ozaki1_dot_product_bound K 127 (by norm_num) a b ha hb
  have hK' : (K : ℤ) ≤ (2 ^ 17 : ℤ) := by exact_mod_cast hK
  have hbound : (K : ℤ) * 127 ^ 2 ≤ (2 ^ 17 : ℤ) * 127 ^ 2 := by nlinarith
  linarith

/-- Symmetric two's-complement `INT8` (`[-128, 127]`, `|x| ≤ 128`) dot products
cannot overflow `INT32` for `K ≤ 2¹⁶ = 65536`. -/
theorem ozaki1_int8_sym128_no_overflow (K : ℕ) (hK : K ≤ 2 ^ 16)
    (a b : Fin K → ℤ) (ha : ∀ i, |a i| ≤ 128) (hb : ∀ i, |b i| ≤ 128) :
    |∑ i : Fin K, a i * b i| < 2 ^ 31 := by
  have h := ozaki1_dot_product_bound K 128 (by norm_num) a b ha hb
  have hK' : (K : ℤ) ≤ (2 ^ 16 : ℤ) := by exact_mod_cast hK
  have hbound : (K : ℤ) * 128 ^ 2 ≤ (2 ^ 16 : ℤ) * 128 ^ 2 := by nlinarith
  linarith

/-- Large-`K` (`K ≤ 2048`) bound used on `2048 × 2048` benchmarks: `|∑ a_i b_i| ≤ 2²⁵ < 2³¹`. -/
theorem ozaki1_largeK_2048_no_overflow (K : ℕ) (hK : K ≤ 2048)
    (a b : Fin K → ℤ) (ha : ∀ i, |a i| ≤ 128) (hb : ∀ i, |b i| ≤ 128) :
    |∑ i : Fin K, a i * b i| ≤ 2 ^ 25 ∧ |∑ i : Fin K, a i * b i| < 2 ^ 31 := by
  have h := ozaki1_dot_product_bound K 128 (by norm_num) a b ha hb
  have hK' : (K : ℤ) ≤ 2048 := by exact_mod_cast hK
  have h25 : |∑ i : Fin K, a i * b i| ≤ 2 ^ 25 := by nlinarith
  exact ⟨h25, by linarith⟩

/-- **Ozaki Scheme I Bit-Width Exactness Criterion** (Ozaki 2012 / Mukunoki / Ootomo):
whenever `K ≤ 2 ^ r`, `2 * b + r ≤ p_acc`, and each slice satisfies `|a i|, |b_s i| ≤ 2 ^ b`,
the exact integer dot product fits inside `[-2 ^ p_acc, 2 ^ p_acc]` with zero rounding error. -/
theorem ozaki1_bitwidth_exact_accumulation (K r b p_acc : ℕ)
    (hK : K ≤ 2 ^ r) (hw : 2 * b + r ≤ p_acc)
    (a b_s : Fin K → ℤ)
    (ha : ∀ i, |a i| ≤ (2 : ℤ) ^ b)
    (hb : ∀ i, |b_s i| ≤ (2 : ℤ) ^ b) :
    |∑ i : Fin K, a i * b_s i| ≤ (2 : ℤ) ^ p_acc := by
  have h := ozaki1_dot_product_bound K ((2 : ℤ) ^ b) (by positivity) a b_s ha hb
  have hK' : (K : ℤ) ≤ (2 : ℤ) ^ r := by exact_mod_cast hK
  have hsq : ((2 : ℤ) ^ b) ^ 2 = (2 : ℤ) ^ (2 * b) := by
    rw [← pow_mul, mul_comm b 2]
  have hpow : (2 : ℤ) ^ r * ((2 : ℤ) ^ b) ^ 2 = (2 : ℤ) ^ (2 * b + r) := by
    rw [hsq, mul_comm, ← pow_add]
  have hmono : (2 : ℤ) ^ (2 * b + r) ≤ (2 : ℤ) ^ p_acc :=
    pow_le_pow_right₀ (by norm_num) hw
  have hKb : (K : ℤ) * ((2 : ℤ) ^ b) ^ 2 ≤ (2 : ℤ) ^ r * ((2 : ℤ) ^ b) ^ 2 :=
    mul_le_mul_of_nonneg_right hK' (by positivity)
  exact h.trans (hKb.trans (hpow ▸ hmono))

/-- Mukunoki et al. FP32 accumulator instantiation (`p_acc = 24`, `K ≤ 64 = 2⁶`, `b = 9`):
`2 * 9 + 6 = 24`, giving zero-rounding accumulation in FP32. -/
theorem ozaki1_fp32_k64_9bit_exact (K : ℕ) (hK : K ≤ 64)
    (a b_s : Fin K → ℤ) (ha : ∀ i, |a i| ≤ 2 ^ 9) (hb : ∀ i, |b_s i| ≤ 2 ^ 9) :
    |∑ i : Fin K, a i * b_s i| ≤ 2 ^ 24 := by
  exact ozaki1_bitwidth_exact_accumulation K 6 9 24
    (by simpa using hK) (by norm_num) a b_s ha hb

/-- Ootomo–Ozaki–Yokota INT32 Tensor Core instantiation (`p_acc = 31`, `K ≤ 2048 = 2¹¹`, `b = 7`):
`2 * 7 + 11 = 25 ≤ 31`. -/
theorem ozaki1_int32_k2048_7bit_exact (K : ℕ) (hK : K ≤ 2048)
    (a b_s : Fin K → ℤ) (ha : ∀ i, |a i| ≤ 2 ^ 7) (hb : ∀ i, |b_s i| ≤ 2 ^ 7) :
    |∑ i : Fin K, a i * b_s i| ≤ 2 ^ 25 ∧ |∑ i : Fin K, a i * b_s i| < 2 ^ 31 := by
  have h := ozaki1_bitwidth_exact_accumulation K 11 7 25
    (by simpa using hK) (by norm_num) a b_s ha hb
  exact ⟨h, lt_of_le_of_lt h (by norm_num)⟩

/-- Maximum `7`-bit INT8 Tensor Core error-free `K` horizon (`K ≤ 65536 = 2¹⁶`, `2*7 + 16 = 30 < 31`):
fits strictly inside signed `INT32` without overflow. -/
theorem ozaki1_int32_k65536_7bit_lt_two_pow_31 (K : ℕ) (hK : K ≤ 65536)
    (a b_s : Fin K → ℤ) (ha : ∀ i, |a i| ≤ 2 ^ 7) (hb : ∀ i, |b_s i| ≤ 2 ^ 7) :
    |∑ i : Fin K, a i * b_s i| < 2 ^ 31 := by
  have h := ozaki1_bitwidth_exact_accumulation K 16 7 30
    (by simpa using hK) (by norm_num) a b_s ha hb
  exact lt_of_le_of_lt h (by norm_num)

end OverflowAndBitwidth

section BilinearExpansionAndTriangle

/-- **Exact Ozaki Scheme I Bit-Slice Bilinear Expansion**:
multiplying two `S`-slice expansions with step `2⁻ᵇ` expands identically into the double
sum over slice pairs `(p, q) : Fin S × Fin S` of exact integer inner products
`∑ i, a p i * b_s q i` scaled by `2^{-(b * (p + q))}`. -/
theorem ozaki1_slice_dot_product_exact (K S b : ℕ)
    (a b_s : Fin S → Fin K → ℤ) :
    (∑ i : Fin K,
      (∑ p : Fin S, (a p i : ℝ) * (2 : ℝ) ^ (-((b * p.val : ℕ) : ℤ))) *
      (∑ q : Fin S, (b_s q i : ℝ) * (2 : ℝ) ^ (-((b * q.val : ℕ) : ℤ)))) =
      ∑ p : Fin S, ∑ q : Fin S,
        (2 : ℝ) ^ (-((b * (p.val + q.val) : ℕ) : ℤ)) *
          ((∑ i : Fin K, a p i * b_s q i : ℤ) : ℝ) := by
  have hexp : ∀ i : Fin K,
      (∑ p : Fin S, (a p i : ℝ) * (2 : ℝ) ^ (-((b * p.val : ℕ) : ℤ))) *
      (∑ q : Fin S, (b_s q i : ℝ) * (2 : ℝ) ^ (-((b * q.val : ℕ) : ℤ))) =
      ∑ p : Fin S, ∑ q : Fin S,
        (2 : ℝ) ^ (-((b * (p.val + q.val) : ℕ) : ℤ)) *
          (((a p i * b_s q i : ℤ) : ℝ)) := by
    intro i
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hz :
        (2 : ℝ) ^ (-((b * p.val : ℕ) : ℤ)) * (2 : ℝ) ^ (-((b * q.val : ℕ) : ℤ)) =
          (2 : ℝ) ^ (-((b * (p.val + q.val) : ℕ) : ℤ)) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      push_cast
      ring
    rw [Int.cast_mul]
    linear_combination ((a p i : ℝ) * (b_s q i : ℝ)) * hz
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_sum, ← Int.cast_sum]

private lemma sum_filter_lt_eq_sub (S p : ℕ) (hp : p < S) :
    (Finset.univ.filter fun q : Fin S => p + q.val < S).card = S - p := by
  have hiff : ∀ q : Fin S, (p + q.val < S) ↔ q.val < S - p := by
    intro q
    omega
  simp_rw [hiff]
  have hinj : ∀ a ∈ (Finset.univ.filter fun q : Fin S => q.val < S - p),
      ∀ b ∈ (Finset.univ.filter fun q : Fin S => q.val < S - p),
      a.val = b.val → a = b := fun _ _ _ _ h => Fin.ext h
  rw [← Finset.card_image_of_injOn hinj]
  have himg :
      (Finset.univ.filter fun q : Fin S => q.val < S - p).image Fin.val =
        Finset.range (S - p) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hx
      exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [himg, Finset.card_range]

private lemma sum_sub_range_mul_two (S : ℕ) :
    (∑ p ∈ Finset.range S, (S - p)) * 2 = S * (S + 1) := by
  induction S with
  | zero => simp
  | succ S ih =>
      have hs :
          ∑ p ∈ Finset.range (S + 1), (S + 1 - p) =
            (∑ p ∈ Finset.range S, (S - p)) + (S + 1) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      rw [hs, Nat.add_mul, ih]
      ring

/-- **Quadratic Triangular GEMM Count for Ozaki Scheme I**:
the number of lower-triangle slice pairs `(p, q)` with `p + q < S` satisfies
`count * 2 = S * (S + 1)` (`36` for `S = 8`, `45` for `S = 9` in `ozIMMU`). -/
theorem ozaki1_triangular_pair_count (S : ℕ) :
    ((Finset.univ.filter fun pq : Fin S × Fin S => pq.1.val + pq.2.val < S).card) * 2 =
      S * (S + 1) := by
  have hcard :
      (Finset.univ.filter fun pq : Fin S × Fin S => pq.1.val + pq.2.val < S).card =
        ∑ p : Fin S, (Finset.univ.filter fun q : Fin S => p.val + q.val < S).card := by
    rw [Finset.card_filter]
    have hprod : (Finset.univ : Finset (Fin S × Fin S)) =
        (Finset.univ : Finset (Fin S)) ×ˢ (Finset.univ : Finset (Fin S)) := by
      ext ⟨a, b⟩
      simp
    rw [hprod, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.card_filter]
  rw [hcard]
  have hsum_fin :
      ∑ p : Fin S, (Finset.univ.filter fun q : Fin S => p.val + q.val < S).card =
        ∑ p : Fin S, (S - p.val) :=
    Finset.sum_congr rfl fun p _ => sum_filter_lt_eq_sub S p.val p.isLt
  rw [hsum_fin, Fin.sum_univ_eq_sum_range (fun p => S - p), sum_sub_range_mul_two]

theorem ozaki1_triangular_count_8 :
    (Finset.univ.filter fun pq : Fin 8 × Fin 8 => pq.1.val + pq.2.val < 8).card = 36 := by
  have h := ozaki1_triangular_pair_count 8
  omega

theorem ozaki1_triangular_count_9 :
    (Finset.univ.filter fun pq : Fin 9 × Fin 9 => pq.1.val + pq.2.val < 9).card = 45 := by
  have h := ozaki1_triangular_pair_count 9
  omega

/-- **Upper-Triangle Tail Truncation Bound** for Ozaki Scheme I:
dropping all slice pairs `p + q ≥ S` incurs total magnitude at most
`S² * K * B² * 2^{-(b * S)}`. -/
theorem ozaki1_triangular_truncation_error (K S b : ℕ) (B : ℤ) (hB : 0 ≤ B)
    (a b_s : Fin S → Fin K → ℤ)
    (ha : ∀ p i, |a p i| ≤ B) (hb : ∀ q i, |b_s q i| ≤ B) :
    |∑ p : Fin S, ∑ q : Fin S,
      if S ≤ p.val + q.val then
        (2 : ℝ) ^ (-((b * (p.val + q.val) : ℕ) : ℤ)) *
          ((∑ i : Fin K, a p i * b_s q i : ℤ) : ℝ)
      else 0| ≤
      (S : ℝ) ^ 2 * ((K : ℝ) * (B : ℝ) ^ 2 * (2 : ℝ) ^ (-((b * S : ℕ) : ℤ))) := by
  have hterm : ∀ p q : Fin S,
      |if S ≤ p.val + q.val then
        (2 : ℝ) ^ (-((b * (p.val + q.val) : ℕ) : ℤ)) *
          ((∑ i : Fin K, a p i * b_s q i : ℤ) : ℝ)
      else 0| ≤
      (K : ℝ) * (B : ℝ) ^ 2 * (2 : ℝ) ^ (-((b * S : ℕ) : ℤ)) := by
    intro p q
    split_ifs with hpq
    · have hdotI : |∑ i : Fin K, a p i * b_s q i| ≤ (K : ℤ) * B ^ 2 :=
        ozaki1_dot_product_bound K B hB (a p) (b_s q) (ha p) (hb q)
      have hdotR : |((∑ i : Fin K, a p i * b_s q i : ℤ) : ℝ)| ≤ (K : ℝ) * (B : ℝ) ^ 2 := by
        exact_mod_cast hdotI
      have hexp_le :
          (2 : ℝ) ^ (-((b * (p.val + q.val) : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((b * S : ℕ) : ℤ)) := by
        apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        have hmul : b * S ≤ b * (p.val + q.val) := Nat.mul_le_mul_left b hpq
        omega
      rw [abs_mul, abs_of_pos (by positivity)]
      calc
        (2 : ℝ) ^ (-((b * (p.val + q.val) : ℕ) : ℤ)) *
            |((∑ i : Fin K, a p i * b_s q i : ℤ) : ℝ)|
            ≤ (2 : ℝ) ^ (-((b * S : ℕ) : ℤ)) * ((K : ℝ) * (B : ℝ) ^ 2) :=
              mul_le_mul hexp_le hdotR (abs_nonneg _) (by positivity)
        _ = (K : ℝ) * (B : ℝ) ^ 2 * (2 : ℝ) ^ (-((b * S : ℕ) : ℤ)) := by ring
    · simp only [abs_zero]
      positivity
  calc
    |∑ p : Fin S, ∑ q : Fin S,
        if S ≤ p.val + q.val then
          (2 : ℝ) ^ (-((b * (p.val + q.val) : ℕ) : ℤ)) *
            ((∑ i : Fin K, a p i * b_s q i : ℤ) : ℝ)
        else 0|
        ≤ ∑ p : Fin S, |∑ q : Fin S,
            if S ≤ p.val + q.val then
              (2 : ℝ) ^ (-((b * (p.val + q.val) : ℕ) : ℤ)) *
                ((∑ i : Fin K, a p i * b_s q i : ℤ) : ℝ)
            else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : Fin S, ∑ q : Fin S,
            |if S ≤ p.val + q.val then
              (2 : ℝ) ^ (-((b * (p.val + q.val) : ℕ) : ℤ)) *
                ((∑ i : Fin K, a p i * b_s q i : ℤ) : ℝ)
            else 0| := by
        refine Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Fin S, ∑ _q : Fin S,
          ((K : ℝ) * (B : ℝ) ^ 2 * (2 : ℝ) ^ (-((b * S : ℕ) : ℤ))) := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hterm p q
    _ = (S : ℝ) ^ 2 * ((K : ℝ) * (B : ℝ) ^ 2 * (2 : ℝ) ^ (-((b * S : ℕ) : ℤ))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end BilinearExpansionAndTriangle

section GB10Moduli16Comparison

/-- Extended 16-modulus pairwise-coprime CRT table for GB10 (`sm_121`) supporting
large `K ≤ 2048` 53-bit FP64 contractions inside `__uint128_t`. -/
def gb10Moduli16 : List ℕ :=
  gb10Moduli15 ++ [191]

theorem gb10Moduli16_pos : ∀ m ∈ gb10Moduli16, 0 < m := by
  decide

theorem gb10Moduli16_pairwise_coprime : gb10Moduli16.Pairwise Nat.Coprime := by
  decide

theorem gb10Moduli16_prod_gt_two_pow_125 : (2 ^ 125 : ℤ) < (gb10Moduli16.prod : ℤ) := by
  norm_num [gb10Moduli16, gb10Moduli15]

/-- Fits strictly below `2¹²⁸`, guaranteeing zero overflow in GPU `__uint128_t` Garner accumulation. -/
theorem gb10Moduli16_prod_lt_two_pow_128 : (gb10Moduli16.prod : ℤ) < 2 ^ 128 := by
  norm_num [gb10Moduli16, gb10Moduli15]

/-- Exact Garner CRT recovery for every 53-bit fixed-point dot product up to
`K = 2048` (`|C| ≤ 2048 * (2⁵³)² = 2¹¹⁷`). -/
theorem gb10Moduli16_exact_largeK_recovery (C : ℤ) (hC : |C| ≤ 2 ^ 117) :
    symmetricCenter gb10Moduli16.prod
        (garnerReconstruct gb10Moduli16 (gb10Moduli16.map fun m => C % (m : ℤ))) = C := by
  apply ozaki_ii_garner_exact_recovery gb10Moduli16 gb10Moduli16_pos gb10Moduli16_pairwise_coprime
  have h2 : 2 * |C| ≤ (2 ^ 125 : ℤ) := by
    have : (2 : ℤ) * 2 ^ 117 = 2 ^ 118 := by norm_num
    nlinarith
  exact lt_of_le_of_lt h2 gb10Moduli16_prod_gt_two_pow_125

/-- For every Ozaki Scheme I split count `S ≥ 6`, both 15-modulus and 16-modulus
Ozaki II CRT require strictly fewer INT8 GEMMs than Ozaki I's `S * (S + 1) / 2` triangle. -/
theorem ozaki2_fewer_gemms_than_ozaki1 (S : ℕ) (hS : 6 ≤ S) :
    gb10Moduli15.length < S * (S + 1) / 2 ∧
      gb10Moduli16.length < S * (S + 1) / 2 := by
  have htri : 42 ≤ S * (S + 1) := by nlinarith
  have hdiv : 21 ≤ S * (S + 1) / 2 := by omega
  have hl15 : gb10Moduli15.length = 15 := by decide
  have hl16 : gb10Moduli16.length = 16 := by decide
  omega

end GB10Moduli16Comparison

end InfoGeometry.Canonical.OzakiISliceExactness

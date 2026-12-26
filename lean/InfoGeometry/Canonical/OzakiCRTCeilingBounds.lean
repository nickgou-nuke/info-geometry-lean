/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Ozaki-II INT8 CRT Bit-Budget and Moduli-Ceiling Bounds

Foundational, kernel-checked theorems establishing:

1. **Centered CRT Uniqueness & Product-Width Exactness:**
   For pairwise coprime moduli `S` with product `P = ∏ m ∈ S, m`, a dot product of `k`
   terms with `p`-bit signed integer operands (`|f r|, |g r| < 2^p`) is recovered uniquely
   from its residues modulo `m ∈ S` whenever `2 * k * 2^(2*p) ≤ P`.
2. **INT8 × INT8 → INT32 Tensor Core Accumulator Exactness:**
   For `|a r|, |b r| ≤ 127` and `k ≤ 133144`, `|∑ r, a r * b r| < 2^31` (sharp).
3. **Universal INT8 Pairwise-Coprime Moduli Ceiling (`|S| ≤ 54`):**
   There are exactly 54 primes in `[2, 256]`. By injecting `m ↦ m.minFac` into
   `primesLe256`, any pairwise coprime set of moduli in `[2, 256]` has cardinality `≤ 54`.
   In particular, **64 pairwise coprime INT8 moduli do not exist**.
4. **Universal INT8 Product Bit-Budget Ceiling (`P < 2^363`):**
   Every modulus `m ∈ [2, 256]` divides `∏ p ∈ primesLe256, maxPP256 p < 2^363`.
   Hence single-limb INT8 CRT cannot achieve 496 bits or single-limb `Float64x4`
   (`p = 212`, `2 * 2^424`).
5. **Constructive Witnesses for `GB10_MODULI_16` and `GB10_MODULI_32`:**
   - `GB10_MODULI_16`: 16 pairwise coprime moduli in `[2, 256]`, `P > 2^125`
     (exact `FP64 × FP64` for `p = 53`, `k ≤ 2^18`).
   - `GB10_MODULI_32`: 32 pairwise coprime moduli in `[2, 256]`, `P > 2^239`
     (exact `Double64 × Double64` for `p = 106`, `k ≤ 2^26`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

namespace InfoGeometry.Canonical.OzakiCRTCeilingBounds

open scoped BigOperators

/-! ## 1. Centered CRT Uniqueness & Product-Width Bound -/

/-- Centered CRT uniqueness: two integers in `(-P/2, P/2)` congruent mod `P` are equal. -/
theorem centered_crt_unique {P : ℕ} {a b : ℤ}
    (hdiv : (P : ℤ) ∣ a - b)
    (ha : 2 * |a| < (P : ℤ))
    (hb : 2 * |b| < (P : ℤ)) : a = b := by
  have hsub : |a - b| < (P : ℤ) := by
    have htri : |a - b| ≤ |a| + |b| := abs_sub a b
    linarith
  have hzero : a - b = 0 := Int.eq_zero_of_abs_lt_dvd hdiv hsub
  omega

/-- Triangle inequality bound for an integer dot product of length `k`. -/
theorem int_dot_abs_le {k : ℕ} (f g : Fin k → ℤ) {BA BB : ℤ}
    (hBA : 0 ≤ BA)
    (hf : ∀ r, |f r| ≤ BA) (hg : ∀ r, |g r| ≤ BB) :
    |∑ r : Fin k, f r * g r| ≤ (k : ℤ) * BA * BB := by
  calc
    |∑ r : Fin k, f r * g r|
        ≤ ∑ r : Fin k, |f r * g r| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r : Fin k, |f r| * |g r| := by
        refine Finset.sum_congr rfl fun r _ => abs_mul _ _
    _ ≤ ∑ _r : Fin k, BA * BB := by
        refine Finset.sum_le_sum fun r _ => ?_
        exact mul_le_mul (hf r) (hg r) (abs_nonneg _) hBA
    _ = (k : ℤ) * (BA * BB) := by simp
    _ = (k : ℤ) * BA * BB := by ring

/-- If pairwise coprime natural moduli each divide `d : ℤ`, their product divides `d`. -/
theorem pairwise_coprime_dvd_prod {S : Finset ℕ} {d : ℤ}
    (hcop : (S : Set ℕ).Pairwise Nat.Coprime)
    (hd : ∀ m ∈ S, (m : ℤ) ∣ d) :
    ((∏ m ∈ S, m : ℕ) : ℤ) ∣ d := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Nat.cast_mul]
      have hcop_s : (s : Set ℕ).Pairwise Nat.Coprime :=
        hcop.mono (by simp [Set.subset_insert])
      have hd_a : (a : ℤ) ∣ d := hd a (Finset.mem_insert_self a s)
      have hd_s : ((∏ m ∈ s, m : ℕ) : ℤ) ∣ d :=
        ih hcop_s (fun m hm => hd m (Finset.mem_insert_of_mem hm))
      have hnat_cop : Nat.Coprime a (∏ m ∈ s, m) :=
        Nat.Coprime.prod_right fun m hm =>
          hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hm)
            (fun h => ha (h ▸ hm))
      have hint_cop : IsCoprime (a : ℤ) ((∏ m ∈ s, m : ℕ) : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr hnat_cop
      exact hint_cop.mul_dvd hd_a hd_s

/-- Exact CRT recovery for a dot product of `p`-bit signed integers (`|f r|, |g r| < 2^p`). -/
theorem crt_gemm_product_width_exact {k p : ℕ} {S : Finset ℕ}
    (f g : Fin k → ℤ) (c : ℤ)
    (hcop : (S : Set ℕ).Pairwise Nat.Coprime)
    (hf : ∀ r, |f r| < (2 : ℤ) ^ p)
    (hg : ∀ r, |g r| < (2 : ℤ) ^ p)
    (hwidth : 2 * k * 2 ^ (2 * p) ≤ ∏ m ∈ S, m)
    (hc_range : 2 * |c| < ((∏ m ∈ S, m : ℕ) : ℤ))
    (hmod : ∀ m ∈ S, (m : ℤ) ∣ (∑ r : Fin k, f r * g r) - c) :
    c = ∑ r : Fin k, f r * g r := by
  by_cases hk : k = 0
  · subst hk
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hmod ⊢
    have hdiv : ((∏ m ∈ S, m : ℕ) : ℤ) ∣ 0 - c := pairwise_coprime_dvd_prod hcop hmod
    have h0 : 2 * |(0 : ℤ)| < ((∏ m ∈ S, m : ℕ) : ℤ) := by
      have hpos : (0 : ℤ) ≤ 2 * |c| := by positivity
      simp only [abs_zero, mul_zero]
      linarith
    exact (centered_crt_unique hdiv h0 hc_range).symm
  · have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ p - 1 := by
      have : (1 : ℤ) ≤ (2 : ℤ) ^ p := one_le_pow₀ (by norm_num)
      linarith
    have hfle : ∀ r, |f r| ≤ (2 : ℤ) ^ p - 1 := fun r => by linarith [hf r]
    have hgle : ∀ r, |g r| ≤ (2 : ℤ) ^ p - 1 := fun r => by linarith [hg r]
    have hdot := int_dot_abs_le f g hpos hfle hgle
    have hsq : ((2 : ℤ) ^ p - 1) * ((2 : ℤ) ^ p - 1) < (2 : ℤ) ^ (2 * p) := by
      have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ p := one_le_pow₀ (by norm_num)
      have h2 : (2 : ℤ) ^ (2 * p) = (2 : ℤ) ^ p * (2 : ℤ) ^ p := by
        rw [two_mul, pow_add]
      nlinarith
    have hdot_lt : |∑ r : Fin k, f r * g r| < (k : ℤ) * (2 : ℤ) ^ (2 * p) := by
      have hk_pos : (0 : ℤ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
      have hmul : (k : ℤ) * (((2 : ℤ) ^ p - 1) * ((2 : ℤ) ^ p - 1)) <
          (k : ℤ) * (2 : ℤ) ^ (2 * p) := mul_lt_mul_of_pos_left hsq hk_pos
      linarith [mul_assoc (k : ℤ) ((2 : ℤ) ^ p - 1) ((2 : ℤ) ^ p - 1)]
    have hwidth_z : (2 : ℤ) * (k : ℤ) * (2 : ℤ) ^ (2 * p) ≤ ((∏ m ∈ S, m : ℕ) : ℤ) := by
      exact_mod_cast hwidth
    have hsum_range : 2 * |∑ r : Fin k, f r * g r| < ((∏ m ∈ S, m : ℕ) : ℤ) := by
      linarith
    have hdiv := pairwise_coprime_dvd_prod hcop hmod
    exact (centered_crt_unique hdiv hsum_range hc_range).symm

/-! ## 2. INT8 × INT8 → INT32 Tensor Core Accumulator Exactness -/

/-- Exact signed INT32 accumulation for INT8 operands (`|a r|, |b r| ≤ 127`) up to `k = 133144`
    (sharp: `133144 * 127^2 = 2147479576 < 2^31 < 2147495705 = 133145 * 127^2`). -/
theorem int8_tensorcore_acc_exact {k : ℕ} (a b : Fin k → ℤ)
    (ha : ∀ r, |a r| ≤ 127) (hb : ∀ r, |b r| ≤ 127) (hk : k ≤ 133144) :
    |∑ r : Fin k, a r * b r| < (2 : ℤ) ^ 31 := by
  have h := int_dot_abs_le a b (by norm_num) ha hb
  have hk_z : (k : ℤ) ≤ 133144 := by exact_mod_cast hk
  norm_num at h ⊢
  linarith

/-- Sharpness witness: `k = 133145` already overflows signed INT32 (`133145 * 127^2 ≥ 2^31`). -/
theorem int8_tensorcore_acc_sharp : (2 : ℤ) ^ 31 ≤ (133145 : ℤ) * 127 * 127 := by
  norm_num

/-! ## 3. Universal INT8 Pairwise-Coprime Moduli Ceiling (`|S| ≤ 54`) -/

/-- All primes in `[2, 256]`. -/
def primesList256 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]

/-- Finite set of all primes in `[2, 256]`. -/
def primesLe256 : Finset ℕ := primesList256.toFinset

/-- Helper predicate: `n` is in `primesList256` or has a prime divisor `≤ 13`. -/
private def okUpTo256 (n : ℕ) : Bool :=
  n ∈ primesList256 || n % 2 == 0 || n % 3 == 0 || n % 5 == 0 ||
    n % 7 == 0 || n % 11 == 0 || n % 13 == 0

private def checkInterval (lo hi : ℕ) : Bool :=
  match hi with
  | 0 => true
  | h + 1 =>
      if h < lo then true
      else okUpTo256 h && checkInterval lo h

private theorem check_chunk_1 : checkInterval 2 66 = true := by decide
private theorem check_chunk_2 : checkInterval 66 130 = true := by decide
private theorem check_chunk_3 : checkInterval 130 194 = true := by decide
private theorem check_chunk_4 : checkInterval 194 257 = true := by decide

private theorem okUpTo256_of_checkInterval {lo hi n : ℕ}
    (h : checkInterval lo hi = true) (hlo : lo ≤ n) (hhi : n < hi) :
    okUpTo256 n = true := by
  induction hi with
  | zero => omega
  | succ m ih =>
      unfold checkInterval at h
      have hnot : ¬ (m < lo) := by omega
      simp only [hnot, ↓reduceIte, Bool.and_eq_true] at h
      by_cases heq : n = m
      · exact heq ▸ h.1
      · exact ih h.2 (by omega)

/-- Every integer in `[2, 256]` is either in `primesList256` or divisible by a prime `≤ 13`. -/
private theorem ok_mem_or_small_prime_dvd {n : ℕ} (h2 : 2 ≤ n) (h256 : n ≤ 256) :
    n ∈ primesList256 ∨ 2 ∣ n ∨ 3 ∣ n ∨ 5 ∣ n ∨ 7 ∣ n ∨ 11 ∣ n ∨ 13 ∣ n := by
  have hok : okUpTo256 n = true := by
    by_cases h1 : n < 66
    · exact okUpTo256_of_checkInterval check_chunk_1 h2 h1
    · by_cases h2' : n < 130
      · exact okUpTo256_of_checkInterval check_chunk_2 (by omega) h2'
      · by_cases h3 : n < 194
        · exact okUpTo256_of_checkInterval check_chunk_3 (by omega) h3
        · exact okUpTo256_of_checkInterval check_chunk_4 (by omega) (by omega)
  unfold okUpTo256 at hok
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with (((((h | h) | h) | h) | h) | h) | h
  · left; exact h
  · right; left; exact Nat.dvd_of_mod_eq_zero h
  · right; right; left; exact Nat.dvd_of_mod_eq_zero h
  · right; right; right; left; exact Nat.dvd_of_mod_eq_zero h
  · right; right; right; right; left; exact Nat.dvd_of_mod_eq_zero h
  · right; right; right; right; right; left; exact Nat.dvd_of_mod_eq_zero h
  · right; right; right; right; right; right; exact Nat.dvd_of_mod_eq_zero h

/-- Every prime in `[2, 256]` lies in `primesList256` (via small-factor exclusion). -/
private theorem mem_primesList256_of_prime_aux {p : ℕ} (hp : Nat.Prime p) (hle : p ≤ 256) :
    p ∈ primesList256 := by
  have hgt1 : 2 ≤ p := hp.two_le
  rcases ok_mem_or_small_prime_dvd hgt1 hle with hmem | h | h | h | h | h | h
  · exact hmem
  · have hq := (hp.eq_one_or_self_of_dvd 2 h).resolve_left (by omega)
    rw [← hq]; decide
  · have hq := (hp.eq_one_or_self_of_dvd 3 h).resolve_left (by omega)
    rw [← hq]; decide
  · have hq := (hp.eq_one_or_self_of_dvd 5 h).resolve_left (by omega)
    rw [← hq]; decide
  · have hq := (hp.eq_one_or_self_of_dvd 7 h).resolve_left (by omega)
    rw [← hq]; decide
  · have hq := (hp.eq_one_or_self_of_dvd 11 h).resolve_left (by omega)
    rw [← hq]; decide
  · have hq := (hp.eq_one_or_self_of_dvd 13 h).resolve_left (by omega)
    rw [← hq]; decide

/-- Exactly 54 primes satisfy `2 ≤ p ≤ 256`. -/
theorem card_primesLe256 : primesLe256.card = 54 := by
  decide

/-- Every element of `primesLe256` is prime and lies in `[2, 256]`. -/
theorem mem_primesLe256_bounds {p : ℕ} (hp : p ∈ primesLe256) :
    2 ≤ p ∧ p ≤ 256 := by
  have h : ∀ q ∈ primesList256, 2 ≤ q ∧ q ≤ 256 := by decide
  exact h p (List.mem_toFinset.mp hp)

/-- Any prime in `[2, 256]` is a member of `primesLe256`. -/
theorem mem_primesLe256_of_prime {p : ℕ} (hp : Nat.Prime p) (hle : p ≤ 256) :
    p ∈ primesLe256 :=
  List.mem_toFinset.mpr (mem_primesList256_of_prime_aux hp hle)

/-- Universal INT8 moduli ceiling: at most 54 pairwise coprime integers exist in `[2, 256]`. -/
theorem pairwise_coprime_le_256_card_le_54 {S : Finset ℕ}
    (hbound : ∀ m ∈ S, 2 ≤ m ∧ m ≤ 256)
    (hcop : (S : Set ℕ).Pairwise Nat.Coprime) : S.card ≤ 54 := by
  have hmaps : ∀ m ∈ S, m.minFac ∈ primesLe256 := by
    intro m hm
    have ⟨hm2, hm256⟩ := hbound m hm
    have hprime : Nat.Prime m.minFac := Nat.minFac_prime (by omega)
    have hle : m.minFac ≤ 256 := (Nat.minFac_le (by omega)).trans hm256
    exact mem_primesLe256_of_prime hprime hle
  have hinj : Set.InjOn Nat.minFac (S : Set ℕ) := by
    intro a ha b hb heq
    by_contra hne
    have hcop_ab : Nat.Coprime a b := hcop ha hb hne
    have ha2 : 2 ≤ a := (hbound a ha).1
    have hpa : Nat.Prime a.minFac := Nat.minFac_prime (by omega)
    have hdvd_a : a.minFac ∣ a := Nat.minFac_dvd a
    have hdvd_b : a.minFac ∣ b := heq ▸ Nat.minFac_dvd b
    have hdvd_gcd : a.minFac ∣ Nat.gcd a b := Nat.dvd_gcd hdvd_a hdvd_b
    rw [hcop_ab] at hdvd_gcd
    exact hpa.not_dvd_one hdvd_gcd
  calc
    S.card ≤ primesLe256.card := Finset.card_le_card_of_injOn Nat.minFac hmaps hinj
    _ = 54 := card_primesLe256

/-- Impossibility theorem: there is NO set of 64 pairwise coprime INT8 moduli in `[2, 256]`. -/
theorem no_64_pairwise_coprime_int8_moduli :
    ¬ ∃ S : Finset ℕ,
        S.card = 64 ∧
        (∀ m ∈ S, 2 ≤ m ∧ m ≤ 256) ∧
        (S : Set ℕ).Pairwise Nat.Coprime := by
  rintro ⟨S, hcard, hbound, hcop⟩
  have hle := pairwise_coprime_le_256_card_le_54 hbound hcop
  omega

/-! ## 4. Universal INT8 Product Bit-Budget Ceiling (`P < 2^363`) -/

/-- Largest power of a prime `p` not exceeding `256`. -/
def maxPP256 (p : ℕ) : ℕ :=
  if p = 2 then 256
  else if p = 3 then 243
  else if p = 5 then 125
  else if p = 7 then 49
  else if p = 11 then 121
  else if p = 13 then 169
  else p

/-- Maximum product achievable by any pairwise coprime subset of `[2, 256]`. -/
def maxInt8PrimePowerProd : ℕ :=
  (primesList256.map maxPP256).prod

/-- The list `primesList256` has no duplicates. -/
theorem primesList256_nodup : primesList256.Nodup := by
  decide

/-- Equality between the list product and the finset product over `primesLe256`. -/
theorem maxInt8PrimePowerProd_eq_finset_prod :
    maxInt8PrimePowerProd = ∏ p ∈ primesLe256, maxPP256 p := by
  unfold maxInt8PrimePowerProd primesLe256
  exact (List.prod_toFinset maxPP256 primesList256_nodup).symm

/-- Numerical upper bound on the universal INT8 CRT product: `P < 2^363`. -/
theorem maxInt8PrimePowerProd_lt : maxInt8PrimePowerProd < 2 ^ 363 := by
  have hsplit : (2 : ℕ) ^ 363 = 2 ^ 181 * 2 ^ 182 := by rw [← pow_add]
  rw [hsplit]
  norm_num [maxInt8PrimePowerProd, primesList256, maxPP256]

/-- For every prime `p` and exponent `e` with `p ^ e ≤ 256`, `p ^ e ∣ maxPP256 p`. -/
private theorem prime_pow_dvd_maxPP256 {p e : ℕ} (hp : Nat.Prime p) (hle : p ^ e ≤ 256) :
    p ^ e ∣ maxPP256 p := by
  by_cases h13 : p ≤ 13
  · have hp2 := hp.two_le
    have hmem : p ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) := by
      interval_cases p
      · decide
      · decide
      · exact absurd hp (by decide)
      · decide
      · exact absurd hp (by decide)
      · decide
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
      · decide
      · exact absurd hp (by decide)
      · decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · have he : e ≤ 8 := by
        by_contra h; push Not at h
        have : 2 ^ 9 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) h
        omega
      have : maxPP256 2 = 2 ^ 8 := by norm_num [maxPP256]
      rw [this]; exact Nat.pow_dvd_pow 2 he
    · have he : e ≤ 5 := by
        by_contra h; push Not at h
        have : 3 ^ 6 ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num) h
        omega
      have : maxPP256 3 = 3 ^ 5 := by norm_num [maxPP256]
      rw [this]; exact Nat.pow_dvd_pow 3 he
    · have he : e ≤ 3 := by
        by_contra h; push Not at h
        have : 5 ^ 4 ≤ 5 ^ e := Nat.pow_le_pow_right (by norm_num) h
        omega
      have : maxPP256 5 = 5 ^ 3 := by norm_num [maxPP256]
      rw [this]; exact Nat.pow_dvd_pow 5 he
    · have he : e ≤ 2 := by
        by_contra h; push Not at h
        have : 7 ^ 3 ≤ 7 ^ e := Nat.pow_le_pow_right (by norm_num) h
        omega
      have : maxPP256 7 = 7 ^ 2 := by norm_num [maxPP256]
      rw [this]; exact Nat.pow_dvd_pow 7 he
    · have he : e ≤ 2 := by
        by_contra h; push Not at h
        have : 11 ^ 3 ≤ 11 ^ e := Nat.pow_le_pow_right (by norm_num) h
        omega
      have : maxPP256 11 = 11 ^ 2 := by norm_num [maxPP256]
      rw [this]; exact Nat.pow_dvd_pow 11 he
    · have he : e ≤ 2 := by
        by_contra h; push Not at h
        have : 13 ^ 3 ≤ 13 ^ e := Nat.pow_le_pow_right (by norm_num) h
        omega
      have : maxPP256 13 = 13 ^ 2 := by norm_num [maxPP256]
      rw [this]; exact Nat.pow_dvd_pow 13 he
  · have hp17 : 17 ≤ p := by
      by_contra hlt
      have hp14 : 14 ≤ p ∧ p ≤ 16 := by omega
      interval_cases p
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
    have he : e ≤ 1 := by
      by_contra h; push Not at h
      have h1 : 17 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp17 2
      have h2 : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right (by omega) h
      omega
    have hmax : maxPP256 p = p := by
      unfold maxPP256
      split_ifs <;> omega
    rw [hmax]
    interval_cases e
    · simp
    · simp

/-- Every `m ∈ [2, 256]` divides `maxInt8PrimePowerProd`. -/
theorem dvd_maxInt8PrimePowerProd {m : ℕ} (hm2 : 2 ≤ m) (hm256 : m ≤ 256) :
    m ∣ maxInt8PrimePowerProd := by
  have hm_ne : m ≠ 0 := by omega
  rw [maxInt8PrimePowerProd_eq_finset_prod]
  have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
    Nat.prod_primeFactors_pow_factorization hm_ne
  have hsub : m.primeFactors ⊆ primesLe256 := by
    intro p hp
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hple : p ≤ 256 := (Nat.le_of_dvd (by omega) hdvd).trans hm256
    exact mem_primesLe256_of_prime hpp hple
  have hdiv_sub :
      (∏ p ∈ m.primeFactors, p ^ m.factorization p) ∣ ∏ p ∈ m.primeFactors, maxPP256 p := by
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ^ m.factorization p ∣ m := Nat.ordProj_dvd m p
    have hle : p ^ m.factorization p ≤ 256 := (Nat.le_of_dvd (by omega) hdvd).trans hm256
    exact prime_pow_dvd_maxPP256 hpp hle
  have hsub_dvd : (∏ p ∈ m.primeFactors, maxPP256 p) ∣ ∏ p ∈ primesLe256, maxPP256 p :=
    Finset.prod_dvd_prod_of_subset m.primeFactors primesLe256 maxPP256 hsub
  rw [hfac]
  exact hdiv_sub.trans hsub_dvd

/-- `maxInt8PrimePowerProd` is strictly positive. -/
theorem maxInt8PrimePowerProd_pos : 0 < maxInt8PrimePowerProd := by
  rw [maxInt8PrimePowerProd_eq_finset_prod]
  refine Finset.prod_pos fun p hp => ?_
  have ⟨hp2, _⟩ := mem_primesLe256_bounds hp
  unfold maxPP256
  split_ifs <;> omega

/-- Universal INT8 CRT product upper bound: `∏ m ∈ S, m ≤ maxInt8PrimePowerProd`. -/
theorem pairwise_coprime_le_256_prod_le {S : Finset ℕ}
    (hbound : ∀ m ∈ S, 2 ≤ m ∧ m ≤ 256)
    (hcop : (S : Set ℕ).Pairwise Nat.Coprime) :
    (∏ m ∈ S, m) ≤ maxInt8PrimePowerProd := by
  have hdvd_aux : ∀ T : Finset ℕ,
      (∀ m ∈ T, 2 ≤ m ∧ m ≤ 256) →
      (T : Set ℕ).Pairwise Nat.Coprime →
      (∏ m ∈ T, m) ∣ maxInt8PrimePowerProd := by
    intro T
    classical
    induction T using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert a s ha ih =>
        intro hb hc
        rw [Finset.prod_insert ha]
        have hda := dvd_maxInt8PrimePowerProd
          (hb a (Finset.mem_insert_self a s)).1 (hb a (Finset.mem_insert_self a s)).2
        have hds := ih (fun m hm => hb m (Finset.mem_insert_of_mem hm))
          (hc.mono (by simp [Set.subset_insert]))
        have hnat_cop : Nat.Coprime a (∏ m ∈ s, m) :=
          Nat.Coprime.prod_right fun m hm =>
            hc (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hm)
              (fun h => ha (h ▸ hm))
        exact hnat_cop.mul_dvd_of_dvd_of_dvd hda hds
  exact Nat.le_of_dvd maxInt8PrimePowerProd_pos (hdvd_aux S hbound hcop)

/-- Universal INT8 CRT bit-budget ceiling: `∏ m ∈ S, m < 2^363`. -/
theorem pairwise_coprime_le_256_prod_lt_pow363 {S : Finset ℕ}
    (hbound : ∀ m ∈ S, 2 ≤ m ∧ m ≤ 256)
    (hcop : (S : Set ℕ).Pairwise Nat.Coprime) :
    (∏ m ∈ S, m) < 2 ^ 363 :=
  lt_of_le_of_lt (pairwise_coprime_le_256_prod_le hbound hcop) maxInt8PrimePowerProd_lt

/-- No single-limb INT8 CRT modulus set can reach 496 bits. -/
theorem no_496bit_single_limb_int8_crt :
    ¬ ∃ S : Finset ℕ,
        (∀ m ∈ S, 2 ≤ m ∧ m ≤ 256) ∧
        (S : Set ℕ).Pairwise Nat.Coprime ∧
        2 ^ 496 ≤ ∏ m ∈ S, m := by
  rintro ⟨S, hbound, hcop, hge⟩
  have hlt := pairwise_coprime_le_256_prod_lt_pow363 hbound hcop
  have : 2 ^ 363 < 2 ^ 496 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  exact not_lt_of_ge hge (lt_trans hlt this)

/-- No single-limb INT8 CRT modulus set can multiply 212-bit (`Float64x4`) inputs exactly. -/
theorem no_float64x4_single_limb_int8_crt :
    ¬ ∃ S : Finset ℕ,
        (∀ m ∈ S, 2 ≤ m ∧ m ≤ 256) ∧
        (S : Set ℕ).Pairwise Nat.Coprime ∧
        2 * 1 * 2 ^ (2 * 212) ≤ ∏ m ∈ S, m := by
  rintro ⟨S, hbound, hcop, hge⟩
  have hlt := pairwise_coprime_le_256_prod_lt_pow363 hbound hcop
  have hrew : 2 * 1 * 2 ^ (2 * 212) = 2 ^ 425 := by
    rw [show 2 * 212 = 424 by rfl, mul_one, mul_comm, ← pow_succ]
  rw [hrew] at hge
  have : 2 ^ 363 < 2 ^ 425 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  exact not_lt_of_ge hge (lt_trans hlt this)

/-! ## 5. Constructive Witnesses for `GB10_MODULI_16` and `GB10_MODULI_32` -/

/-- Exact 16-modulus INT8 CRT basis used by `Ozaki2CRT` (`libozaki2_crt.so` & CPU bridge). -/
def gb10Moduli16 : List ℕ :=
  [256, 255, 253, 251, 247, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191]

/-- Exact 32-modulus INT8 CRT basis enabling true 106-bit `Double64 × Double64` GEMM. -/
def gb10Moduli32 : List ℕ :=
  gb10Moduli16 ++ [181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103]

theorem gb10Moduli16_length : gb10Moduli16.length = 16 := by decide

theorem gb10Moduli16_bounds : ∀ m ∈ gb10Moduli16, 2 ≤ m ∧ m ≤ 256 := by decide

theorem gb10Moduli16_pairwise_coprime : gb10Moduli16.Pairwise Nat.Coprime := by decide

theorem gb10Moduli16_prod_gt : 2 ^ 125 < gb10Moduli16.prod := by
  norm_num [gb10Moduli16]

/-- `GB10_MODULI_16` suffices for exact `FP64 × FP64` (`p = 53`) up to `k = 2^18`. -/
theorem gb10Moduli16_exact_fp64 : 2 * (2 ^ 18) * 2 ^ (2 * 53) ≤ gb10Moduli16.prod := by
  have h := gb10Moduli16_prod_gt
  norm_num at h ⊢
  omega

theorem gb10Moduli32_length : gb10Moduli32.length = 32 := by decide

theorem gb10Moduli32_bounds : ∀ m ∈ gb10Moduli32, 2 ≤ m ∧ m ≤ 256 := by decide

theorem gb10Moduli32_pairwise_coprime : gb10Moduli32.Pairwise Nat.Coprime := by decide

theorem gb10Moduli32_prod_gt : 2 ^ 239 < gb10Moduli32.prod := by
  norm_num [gb10Moduli32, gb10Moduli16]

/-- `GB10_MODULI_32` suffices for exact `Double64 × Double64` (`p = 106`) up to `k = 2^26`. -/
theorem gb10Moduli32_exact_double64 : 2 * (2 ^ 26) * 2 ^ (2 * 106) ≤ gb10Moduli32.prod := by
  have h := gb10Moduli32_prod_gt
  norm_num at h ⊢
  omega

end InfoGeometry.Canonical.OzakiCRTCeilingBounds

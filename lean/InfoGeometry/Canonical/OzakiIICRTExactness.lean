/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic
set_option autoImplicit false

/-!
# Ozaki Scheme II CRT & Garner Mixed-Radix Exactness

This module formalizes the exact integer arithmetic foundations for
Ozaki Scheme II (modular INT8 -> INT32 matrix multiplication with Garner
Chinese Remainder Theorem reconstruction):

* `int32_dot_product_no_overflow`: for dimension `K ≤ 64` and signed `INT8`
  residues `|a i|, |b i| ≤ 128`, the unreduced accumulator satisfies
  `|∑ a_i b_i| ≤ 64 * 128² < 2³¹`, guaranteeing zero `INT32` overflow;
* `ozaki_ii_crt_exact_recovery` & `modEq_prod_of_forall_modEq`: unique
  symmetric-residue recovery over `ℤ` whenever `2 * |C| < ∏ m_r`;
* `garnerReconstruct` & `ozaki_ii_garner_exact_recovery`: constructive Garner
  mixed-radix CRT reconstruction proved over arbitrary pairwise-coprime positive
  moduli lists `ms : List ℕ` (without `native_decide`);
* `gb10Moduli15`: verification that the prototype's 15-modulus table
  `[256, 255, 253, 251, 247, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193]`
  is strictly positive, pairwise coprime, exceeds `2¹¹⁴`, and exactly recovers
  every integer dot product satisfying `|C| ≤ 2¹¹³`. These are **pairwise-coprime
  moduli, not 15 primes**: the table contains `256` and values greater than `127`.
  Consequently, the CRT recovery result alone does not give a finite-field channel
  interpretation or establish a `p ≤ 127` byte-dot-product bound. The source-table
  packed-dot and reciprocal-reduction refinement is recorded separately in
  `BitwordCliffordPeirceAlgebra`.
-/

namespace InfoGeometry.Canonical.OzakiIICRTExactness

open scoped BigOperators

/-- Pointwise congruent integer representatives have congruent dot products.
This is the algebraic residue step used by the Gauss/Garner recovery owners;
it does not assert that the representatives are signed bytes or were produced
by a particular quantizer. -/
theorem int8_dot_product_residue_congruent {K : ℕ} (m : ℤ)
    (a b a' b' : Fin K → ℤ)
    (ha : ∀ i, a' i ≡ a i [ZMOD m])
    (hb : ∀ i, b' i ≡ b i [ZMOD m]) :
    (∑ i : Fin K, a' i * b' i) ≡ (∑ i : Fin K, a i * b i) [ZMOD m] := by
  apply Int.ModEq.sum
  intro i _
  exact (ha i).mul (hb i)

/-- A length-at-most-64 dot product of signed 53-bit integer mantissas has
absolute value at most `2^112`. This is an integer range bound only; it does
not model floating-point rounding or a tensor-core accumulator. -/
theorem mantissa53_dot_product_abs_le_two_pow_112 {K : ℕ} (hK : K ≤ 64)
    (a b : Fin K → ℤ) (ha : ∀ i, |a i| ≤ 2 ^ 53)
    (hb : ∀ i, |b i| ≤ 2 ^ 53) :
    |∑ i : Fin K, a i * b i| ≤ 2 ^ 112 := by
  calc
    |∑ i : Fin K, a i * b i|
        ≤ ∑ i : Fin K, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin K, |a i| * |b i| := by simp [abs_mul]
    _ ≤ ∑ _i : Fin K, (2 : ℤ) ^ 53 * 2 ^ 53 := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul (ha i) (hb i) (abs_nonneg _) (by positivity)
    _ = (K : ℤ) * 2 ^ 106 := by simp
    _ ≤ 64 * 2 ^ 106 := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (by positivity)
    _ = 2 ^ 112 := by norm_num

section OverflowAndRecovery

/-- Bound on `INT32` accumulation for `K ≤ 64` signed `INT8` residues in `[-128, 127]`:
`64 * 128² = 2²⁰ < 2³¹`, guaranteeing zero `INT32` overflow prior to `mod m_r`. -/
theorem int32_dot_product_no_overflow (K : ℕ) (hK : K ≤ 64)
    (a b : Fin K → ℤ) (ha : ∀ i, |a i| ≤ 128) (hb : ∀ i, |b i| ≤ 128) :
    |∑ i : Fin K, a i * b i| ≤ 64 * 128 ^ 2 := by
  calc
    |∑ i : Fin K, a i * b i|
        ≤ ∑ i : Fin K, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin K, |a i| * |b i| := by simp [abs_mul]
    _ ≤ ∑ _i : Fin K, (128 : ℤ) * 128 := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul (ha i) (hb i) (abs_nonneg _) (by norm_num)
    _ = (K : ℤ) * 128 ^ 2 := by simp [sq]
    _ ≤ 64 * 128 ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (by norm_num)

theorem int32_dot_product_lt_two_pow_31 (K : ℕ) (hK : K ≤ 64)
    (a b : Fin K → ℤ) (ha : ∀ i, |a i| ≤ 128) (hb : ∀ i, |b i| ≤ 128) :
    |∑ i : Fin K, a i * b i| < 2 ^ 31 := by
  have h := int32_dot_product_no_overflow K hK a b ha hb
  linarith

/-- Symmetric-residue uniqueness over `ℤ`: if `2 * |C| < M` and `C_hat` lies in the
symmetric interval `(-M/2, M/2]` (`-M < 2 * C_hat ≤ M`) with `C_hat ≡ C [ZMOD M]`,
then `C_hat = C`. -/
theorem ozaki_ii_crt_exact_recovery (C C_hat M : ℤ)
    (hM : 0 < M)
    (h_bound : 2 * |C| < M)
    (h_range : -M < 2 * C_hat ∧ 2 * C_hat ≤ M)
    (h_congr : C_hat ≡ C [ZMOD M]) :
    C_hat = C := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h_congr.symm
  have hC_pos : 2 * C < M :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_abs_self C) (by norm_num)) h_bound
  have hC_neg : -M < 2 * C := by
    have h1 : 2 * (-C) < M :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (neg_le_abs C) (by norm_num)) h_bound
    linarith
  have hdiff : |C_hat - C| < M := by
    rw [abs_lt]
    constructor <;> linarith [h_range.1, h_range.2]
  have hk0 : k = 0 := by
    by_contra hne
    have habs : 1 ≤ |k| := Int.one_le_abs hne
    have hge : M ≤ |C_hat - C| := by
      rw [hk, abs_mul, abs_of_pos hM]
      nlinarith
    linarith
  rw [hk0, mul_zero] at hk
  linarith

/-- Combining congruences over any pairwise-coprime list of moduli into congruence
modulo their product. -/
theorem modEq_prod_of_forall_modEq (x y : ℤ) :
    ∀ ms : List ℕ, ms.Pairwise Nat.Coprime →
      (∀ m ∈ ms, x ≡ y [ZMOD (m : ℤ)]) →
      x ≡ y [ZMOD (ms.prod : ℤ)]
  | [], _, _ => by
      simp [Int.modEq_iff_dvd]
  | m :: ms, hpair, hfor => by
      rw [List.pairwise_cons] at hpair
      have hhead : x ≡ y [ZMOD (m : ℤ)] := hfor m (by simp)
      have htail : x ≡ y [ZMOD (ms.prod : ℤ)] :=
        modEq_prod_of_forall_modEq x y ms hpair.2 fun k hk => hfor k (by simp [hk])
      have hcop : Nat.Coprime m ms.prod :=
        Nat.coprime_list_prod_right_iff.mpr hpair.1
      rw [List.prod_cons, Nat.cast_mul]
      exact (Int.modEq_and_modEq_iff_modEq_mul
        (by simpa [Int.natAbs_natCast, ← Nat.cast_list_prod] using hcop)).mp ⟨hhead, htail⟩

end OverflowAndRecovery

section GarnerCRT

/-- Canonical modular inverse representative of `a : ℤ` modulo `m : ℕ` via Bézout
coefficient `Int.gcdA`. -/
def modInvInt (a : ℤ) (m : ℕ) : ℤ :=
  Int.gcdA a (m : ℤ) % (m : ℤ)

theorem mul_modInvInt_modEq_one {a : ℤ} {m : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime a.natAbs m) :
    a * modInvInt a m ≡ 1 [ZMOD (m : ℤ)] := by
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hgcd : (Nat.gcd a.natAbs m : ℤ) = (1 : ℤ) := by
    exact_mod_cast hcop.gcd_eq_one
  have hbez := Int.gcd_eq_gcd_ab a (m : ℤ)
  have hgcd' : (Int.gcd a (m : ℤ) : ℤ) = 1 := by
    simpa [Int.gcd_def, Int.natAbs_natCast] using hgcd
  rw [hgcd'] at hbez
  have hmod1 : a * Int.gcdA a (m : ℤ) ≡ 1 [ZMOD (m : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨Int.gcdB a (m : ℤ), ?_⟩
    linarith
  have hmod2 : a * (Int.gcdA a (m : ℤ) % (m : ℤ)) ≡ a * Int.gcdA a (m : ℤ) [ZMOD (m : ℤ)] := by
    exact Int.ModEq.mul_left a (Int.mod_modEq _ _)
  exact hmod2.trans hmod1

/-- Garner mixed-radix loop maintaining `(P, acc)` invariant `0 ≤ acc < P` and
updating `u = ((r - acc) * P⁻¹) mod m`, `acc' = acc + u * P`. -/
def garnerAux (P : ℕ) (acc : ℤ) : List ℕ → List ℤ → ℤ
  | [], _ => acc
  | m :: ms, [] => garnerAux (P * m) acc ms []
  | m :: ms, r :: rs =>
      let u : ℤ := ((r - acc) * modInvInt (P : ℤ) m) % (m : ℤ)
      garnerAux (P * m) (acc + u * (P : ℤ)) ms rs

/-- Top-level Garner CRT reconstruction from moduli `ms` and residues `rs`. -/
def garnerReconstruct (ms : List ℕ) (rs : List ℤ) : ℤ :=
  garnerAux 1 0 ms rs

/-- Map a nonnegative canonical residue in `[0, M)` to the symmetric interval
`(-M/2, M/2]`. -/
def symmetricCenter (M : ℕ) (x : ℤ) : ℤ :=
  if 2 * x ≤ (M : ℤ) then x else x - (M : ℤ)

theorem symmetricCenter_modEq (M : ℕ) (x : ℤ) :
    symmetricCenter M x ≡ x [ZMOD (M : ℤ)] := by
  unfold symmetricCenter
  split_ifs
  · rfl
  · rw [Int.modEq_iff_dvd]
    exact ⟨1, by ring⟩

theorem symmetricCenter_range {M : ℕ} {x : ℤ} (hx0 : 0 ≤ x) (hxM : x < (M : ℤ)) :
    -(M : ℤ) < 2 * symmetricCenter M x ∧ 2 * symmetricCenter M x ≤ (M : ℤ) := by
  unfold symmetricCenter
  split_ifs with h
  · exact ⟨by linarith [hx0, hxM], h⟩
  · constructor <;> linarith [hx0, hxM]

/-- Signed symmetric residue for input encoding. Unlike `symmetricCenter`,
which uses `(-M/2, M/2]` for final CRT reconstruction, this convention uses
`[-M/2, M/2)` and therefore maps the half-modulus tie to the negative endpoint.
For `M = 256`, the result lies in the signed-byte range. -/
def signedSymmetricCenter (M : ℕ) (x : ℤ) : ℤ :=
  x - (M : ℤ) * ((2 * x + (M : ℤ)) / (2 * (M : ℤ)))

/-- Signed centering preserves the residue class for every modulus. -/
theorem signedSymmetricCenter_modEq (M : ℕ) (x : ℤ) :
    signedSymmetricCenter M x ≡ x [ZMOD (M : ℤ)] := by
  unfold signedSymmetricCenter
  rw [Int.modEq_iff_dvd]
  refine ⟨(2 * x + (M : ℤ)) / (2 * (M : ℤ)), ?_⟩
  ring

/-- The signed representative occupies the half-open interval
`[-M/2, M/2)`, expressed without rational arithmetic. -/
theorem signedSymmetricCenter_range (M : ℕ) (x : ℤ) (hM : 0 < M) :
    -(M : ℤ) ≤ 2 * signedSymmetricCenter M x ∧
      2 * signedSymmetricCenter M x < (M : ℤ) := by
  have hMZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hden : (0 : ℤ) < 2 * (M : ℤ) := by omega
  have hdiv :
      (2 * x + (M : ℤ)) % (2 * (M : ℤ)) +
        2 * ((M : ℤ) * ((2 * x + (M : ℤ)) / (2 * (M : ℤ)))) =
          2 * x + (M : ℤ) := by
    rw [← mul_assoc]
    exact Int.emod_add_mul_ediv (2 * x + (M : ℤ)) (2 * (M : ℤ))
  have hrem_nonneg :
      0 ≤ (2 * x + (M : ℤ)) % (2 * (M : ℤ)) :=
    Int.emod_nonneg _ (ne_of_gt hden)
  have hrem_lt :
      (2 * x + (M : ℤ)) % (2 * (M : ℤ)) < 2 * (M : ℤ) :=
    Int.emod_lt_of_pos _ hden
  unfold signedSymmetricCenter
  constructor <;> omega

/-- The signed residue at modulus 256 is always representable by a signed
8-bit integer, including the tie `128`, which is represented as `-128`. -/
theorem signedSymmetricCenter_int8_range (x : ℤ) :
    -128 ≤ signedSymmetricCenter 256 x ∧ signedSymmetricCenter 256 x ≤ 127 := by
  have h := signedSymmetricCenter_range 256 x (by norm_num)
  omega

/-- The even-modulus tie uses the negative signed-byte representative. -/
theorem signedSymmetricCenter_256_tie : signedSymmetricCenter 256 128 = -128 := by
  norm_num [signedSymmetricCenter]

/-- An INT8 dot product of length below `2^17` cannot overflow a signed
INT32 accumulator: each input lies in `[-128,127]`, so every product has
absolute value at most `128^2`, and the strict length bound gives
`|sum| < 2^31`. -/
theorem int8_dotProduct_no_int32_overflow {q : ℕ} (hq : q < 2 ^ 17)
    (a b : Fin q → ℤ)
    (ha : ∀ k, -128 ≤ a k ∧ a k ≤ 127)
    (hb : ∀ k, -128 ≤ b k ∧ b k ≤ 127) :
    |∑ k : Fin q, a k * b k| < 2 ^ 31 := by
  have hterm (k : Fin q) : |a k * b k| ≤ (128 : ℤ) ^ 2 := by
    rw [abs_mul]
    have ha' : |a k| ≤ (128 : ℤ) := by
      rw [abs_le]
      rcases ha k with ⟨hlo, hhi⟩
      constructor <;> omega
    have hb' : |b k| ≤ (128 : ℤ) := by
      rw [abs_le]
      rcases hb k with ⟨hlo, hhi⟩
      constructor <;> omega
    nlinarith [abs_nonneg (a k), abs_nonneg (b k)]
  calc
    |∑ k : Fin q, a k * b k|
        ≤ ∑ k : Fin q, |a k * b k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin q, (128 : ℤ) ^ 2 :=
      Finset.sum_le_sum fun k _ => hterm k
    _ = (q : ℤ) * (128 : ℤ) ^ 2 := by simp
    _ < 2 ^ 31 := by
      have hqZ : (q : ℤ) < (2 : ℤ) ^ 17 := by exact_mod_cast hq
      have h128 : 0 < (128 : ℤ) ^ 2 := by positivity
      calc
        (q : ℤ) * (128 : ℤ) ^ 2 < (2 : ℤ) ^ 17 * (128 : ℤ) ^ 2 :=
          mul_lt_mul_of_pos_right hqZ h128
        _ = (2 : ℤ) ^ 31 := by norm_num

theorem garnerAux_bounds :
    ∀ (ms : List ℕ) (rs : List ℤ) (P : ℕ) (acc : ℤ),
      0 < P → (∀ m ∈ ms, 0 < m) → 0 ≤ acc → acc < (P : ℤ) →
      0 ≤ garnerAux P acc ms rs ∧ garnerAux P acc ms rs < (P * ms.prod : ℤ)
  | [], _, P, acc, _, _, ha0, haP => by
      simpa [garnerAux] using ⟨ha0, haP⟩
  | m :: ms, [], P, acc, hP, hmpos, ha0, haP => by
      have hm : 0 < m := hmpos m (by simp)
      have hPm : 0 < P * m := Nat.mul_pos hP hm
      have haPm : acc < ((P * m : ℕ) : ℤ) := by
        have h1 : (P : ℤ) ≤ (P : ℤ) * (m : ℤ) :=
          le_mul_of_one_le_right (by positivity) (by exact_mod_cast hm)
        push_cast
        linarith
      simpa [garnerAux, List.prod_cons, mul_assoc] using
        garnerAux_bounds ms [] (P * m) acc hPm
          (fun k hk => hmpos k (by simp [hk])) ha0 haPm
  | m :: ms, r :: rs, P, acc, hP, hmpos, ha0, haP => by
      have hm : 0 < m := hmpos m (by simp)
      have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
      have hPZ : (0 : ℤ) ≤ (P : ℤ) := by positivity
      set u : ℤ := ((r - acc) * modInvInt (P : ℤ) m) % (m : ℤ)
      have hu0 : 0 ≤ u := Int.emod_nonneg _ (ne_of_gt hmZ)
      have hum : u < (m : ℤ) := Int.emod_lt_of_pos _ hmZ
      have ha0' : 0 ≤ acc + u * (P : ℤ) := by nlinarith
      have haPm : acc + u * (P : ℤ) < ((P * m : ℕ) : ℤ) := by
        have hu_le : u ≤ (m : ℤ) - 1 := by omega
        push_cast
        nlinarith
      have ih := garnerAux_bounds ms rs (P * m) (acc + u * (P : ℤ))
        (Nat.mul_pos hP hm) (fun k hk => hmpos k (by simp [hk])) ha0' haPm
      simpa [garnerAux, List.prod_cons, mul_assoc] using ih

theorem garnerAux_modEq_prev :
    ∀ (ms : List ℕ) (rs : List ℤ) (P : ℕ) (acc : ℤ),
      garnerAux P acc ms rs ≡ acc [ZMOD (P : ℤ)]
  | [], _, _, acc => rfl
  | m :: ms, [], P, acc => by
      have ih := garnerAux_modEq_prev ms [] (P * m) acc
      have hdiv : (P : ℤ) ∣ ((P * m : ℕ) : ℤ) := by
        push_cast
        exact dvd_mul_right _ _
      exact ih.of_dvd hdiv
  | m :: ms, r :: rs, P, acc => by
      set u : ℤ := ((r - acc) * modInvInt (P : ℤ) m) % (m : ℤ)
      have ih := garnerAux_modEq_prev ms rs (P * m) (acc + u * (P : ℤ))
      have hdiv : (P : ℤ) ∣ ((P * m : ℕ) : ℤ) := by
        push_cast
        exact dvd_mul_right _ _
      have h1 : garnerAux P acc (m :: ms) (r :: rs) ≡ acc + u * (P : ℤ) [ZMOD (P : ℤ)] :=
        ih.of_dvd hdiv
      have h2 : acc + u * (P : ℤ) ≡ acc [ZMOD (P : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-u, by ring⟩
      exact h1.trans h2

theorem garnerAux_map_modEq_mem :
    ∀ (ms : List ℕ) (P : ℕ) (acc C : ℤ),
      ms.Pairwise Nat.Coprime →
      (∀ m ∈ ms, 0 < m) →
      (∀ m ∈ ms, Nat.Coprime P m) →
      ∀ m ∈ ms,
        garnerAux P acc ms (ms.map fun k => C % (k : ℤ)) ≡ C [ZMOD (m : ℤ)]
  | [], _, _, _, _, _, _, m, hm => by simp at hm
  | m₀ :: ms, P, acc, C, hpair, hmpos, hcopP, m, hm => by
      rw [List.pairwise_cons] at hpair
      have hm₀ : 0 < m₀ := hmpos m₀ (by simp)
      have hPm₀ : Nat.Coprime P m₀ := hcopP m₀ (by simp)
      set r₀ : ℤ := C % (m₀ : ℤ)
      set u : ℤ := ((r₀ - acc) * modInvInt (P : ℤ) m₀) % (m₀ : ℤ)
      set acc' : ℤ := acc + u * (P : ℤ)
      have hprev :
          garnerAux (P * m₀) acc' ms (ms.map fun k => C % (k : ℤ)) ≡
            acc' [ZMOD ((P * m₀ : ℕ) : ℤ)] :=
        garnerAux_modEq_prev ms _ (P * m₀) acc'
      have hstep_m₀ :
          garnerAux (P * m₀) acc' ms (ms.map fun k => C % (k : ℤ)) ≡ C [ZMOD (m₀ : ℤ)] := by
        have hm₀_dvd : (m₀ : ℤ) ∣ ((P * m₀ : ℕ) : ℤ) := by
          push_cast; exact dvd_mul_left _ _
        have h1 := hprev.of_dvd hm₀_dvd
        have hinv : (P : ℤ) * modInvInt (P : ℤ) m₀ ≡ 1 [ZMOD (m₀ : ℤ)] :=
          mul_modInvInt_modEq_one hm₀ (by simpa [Int.natAbs_natCast] using hPm₀)
        have hu_mod : u ≡ (r₀ - acc) * modInvInt (P : ℤ) m₀ [ZMOD (m₀ : ℤ)] :=
          Int.mod_modEq _ _
        have hacc' : acc' ≡ r₀ [ZMOD (m₀ : ℤ)] := by
          calc
            acc + u * (P : ℤ)
                ≡ acc + ((r₀ - acc) * modInvInt (P : ℤ) m₀) * (P : ℤ) [ZMOD (m₀ : ℤ)] :=
                  Int.ModEq.add_left acc (hu_mod.mul_right (P : ℤ))
            _ = acc + (r₀ - acc) * ((P : ℤ) * modInvInt (P : ℤ) m₀) := by ring
            _ ≡ acc + (r₀ - acc) * 1 [ZMOD (m₀ : ℤ)] :=
                  Int.ModEq.add_left acc (Int.ModEq.mul_left (r₀ - acc) hinv)
            _ = r₀ := by ring
        exact h1.trans (hacc'.trans (Int.mod_modEq C (m₀ : ℤ)))
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm_tail
      · simpa [garnerAux, List.map_cons] using hstep_m₀
      · have hcop_tail : ∀ k ∈ ms, Nat.Coprime (P * m₀) k := fun k hk =>
          (hcopP k (by simp [hk])).mul_left (hpair.1 k hk)
        simpa [garnerAux, List.map_cons] using
          garnerAux_map_modEq_mem ms (P * m₀) acc' C hpair.2
            (fun k hk => hmpos k (by simp [hk])) hcop_tail m hm_tail

/-- **Full Garner Mixed-Radix Ozaki II Exactness Theorem**:
for any pairwise-coprime positive moduli list `ms : List ℕ` and any integer
`C : ℤ` satisfying `2 * |C| < ms.prod`, Garner reconstruction from the modular
residues `[C % m | m ∈ ms]` followed by symmetric centering recovers `C`
identically over `ℤ`. -/
theorem ozaki_ii_garner_exact_recovery
    (ms : List ℕ) (hpos : ∀ m ∈ ms, 0 < m) (hpair : ms.Pairwise Nat.Coprime)
    (C : ℤ) (h_bound : 2 * |C| < (ms.prod : ℤ)) :
    symmetricCenter ms.prod (garnerReconstruct ms (ms.map fun m => C % (m : ℤ))) = C := by
  set rs : List ℤ := ms.map fun m => C % (m : ℤ)
  set raw : ℤ := garnerReconstruct ms rs
  have hMposN : 0 < ms.prod := List.prod_pos hpos
  have hMposZ : (0 : ℤ) < (ms.prod : ℤ) := by exact_mod_cast hMposN
  have hbounds : 0 ≤ raw ∧ raw < (ms.prod : ℤ) := by
    simpa [raw, garnerReconstruct] using
      garnerAux_bounds ms rs 1 0 Nat.one_pos hpos (le_refl 0) (by norm_num)
  have hmem : ∀ m ∈ ms, raw ≡ C [ZMOD (m : ℤ)] :=
    garnerAux_map_modEq_mem ms 1 0 C hpair hpos (fun m _ => Nat.coprime_one_left m)
  have hprod : raw ≡ C [ZMOD (ms.prod : ℤ)] :=
    modEq_prod_of_forall_modEq raw C ms hpair hmem
  have hcenter_congr : symmetricCenter ms.prod raw ≡ C [ZMOD (ms.prod : ℤ)] :=
    (symmetricCenter_modEq ms.prod raw).trans hprod
  have hcenter_range :
      -(ms.prod : ℤ) < 2 * symmetricCenter ms.prod raw ∧
        2 * symmetricCenter ms.prod raw ≤ (ms.prod : ℤ) :=
    symmetricCenter_range hbounds.1 hbounds.2
  exact ozaki_ii_crt_exact_recovery C (symmetricCenter ms.prod raw) (ms.prod : ℤ)
    hMposZ h_bound hcenter_range hcenter_congr

/-- Garner reconstruction preserves the residue assigned to each modulus,
provided the modulus list is pairwise coprime and the accumulated prefix is
coprime to every remaining modulus. -/
theorem garnerAux_map_modEq_mem_of_residue_function :
    ∀ (ms : List ℕ) (P : ℕ) (acc : ℤ) (r : ℕ → ℤ),
      ms.Pairwise Nat.Coprime →
      (∀ m ∈ ms, 0 < m) →
      (∀ m ∈ ms, Nat.Coprime P m) →
      ∀ m ∈ ms,
        garnerAux P acc ms (ms.map r) ≡ r m [ZMOD (m : ℤ)]
  | [], _, _, _, _, _, _, m, hm => by simp at hm
  | m₀ :: ms, P, acc, r, hpair, hmpos, hcopP, m, hm => by
      rw [List.pairwise_cons] at hpair
      have hm₀ : 0 < m₀ := hmpos m₀ (by simp)
      have hPm₀ : Nat.Coprime P m₀ := hcopP m₀ (by simp)
      set r₀ : ℤ := r m₀
      set u : ℤ := ((r₀ - acc) * modInvInt (P : ℤ) m₀) % (m₀ : ℤ)
      set acc' : ℤ := acc + u * (P : ℤ)
      have hprev :
          garnerAux (P * m₀) acc' ms (ms.map r) ≡
            acc' [ZMOD ((P * m₀ : ℕ) : ℤ)] :=
        garnerAux_modEq_prev ms (ms.map r) (P * m₀) acc'
      have hstep_m₀ :
          garnerAux (P * m₀) acc' ms (ms.map r) ≡ r m₀ [ZMOD (m₀ : ℤ)] := by
        have hm₀_dvd : (m₀ : ℤ) ∣ ((P * m₀ : ℕ) : ℤ) := by
          push_cast
          exact dvd_mul_left _ _
        have h1 := hprev.of_dvd hm₀_dvd
        have hinv : (P : ℤ) * modInvInt (P : ℤ) m₀ ≡ 1 [ZMOD (m₀ : ℤ)] :=
          mul_modInvInt_modEq_one hm₀ (by simpa [Int.natAbs_natCast] using hPm₀)
        have hu_mod :
            u ≡ (r₀ - acc) * modInvInt (P : ℤ) m₀ [ZMOD (m₀ : ℤ)] :=
          Int.mod_modEq _ _
        have hacc' : acc' ≡ r₀ [ZMOD (m₀ : ℤ)] := by
          calc
            acc + u * (P : ℤ)
                ≡ acc + ((r₀ - acc) * modInvInt (P : ℤ) m₀) * (P : ℤ) [ZMOD (m₀ : ℤ)] :=
                  Int.ModEq.add_left acc (hu_mod.mul_right (P : ℤ))
            _ = acc + (r₀ - acc) * ((P : ℤ) * modInvInt (P : ℤ) m₀) := by ring
            _ ≡ acc + (r₀ - acc) * 1 [ZMOD (m₀ : ℤ)] :=
                  Int.ModEq.add_left acc (Int.ModEq.mul_left (r₀ - acc) hinv)
            _ = r₀ := by ring
        exact h1.trans hacc'
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm_tail
      · simpa [garnerAux, List.map_cons] using hstep_m₀
      · have hcop_tail : ∀ k ∈ ms, Nat.Coprime (P * m₀) k := fun k hk =>
          (hcopP k (by simp [hk])).mul_left (hpair.1 k hk)
        simpa [garnerAux, List.map_cons] using
          garnerAux_map_modEq_mem_of_residue_function ms (P * m₀) acc' r hpair.2
            (fun k hk => hmpos k (by simp [hk])) hcop_tail m hm_tail

/-- Exact Garner recovery from arbitrary residue representatives known to be
congruent to the target modulo each modulus. This recovers the missing
implication between per-modulus dot-product congruences and final CRT
reconstruction; it does not construct byte quantization representatives. -/
theorem ozaki_ii_garner_exact_recovery_of_residue_congruence
    (ms : List ℕ) (hpos : ∀ m ∈ ms, 0 < m) (hpair : ms.Pairwise Nat.Coprime)
    (C : ℤ) (h_bound : 2 * |C| < (ms.prod : ℤ))
    (residue : ℕ → ℤ)
    (hresidue : ∀ m ∈ ms, residue m ≡ C [ZMOD (m : ℤ)]) :
    symmetricCenter ms.prod
      (garnerReconstruct ms (ms.map fun m => residue m % (m : ℤ))) = C := by
  set normalizedResidue : ℕ → ℤ := fun m => residue m % (m : ℤ)
  set rs : List ℤ := ms.map normalizedResidue
  set raw : ℤ := garnerReconstruct ms rs
  have hMposN : 0 < ms.prod := List.prod_pos hpos
  have hMposZ : (0 : ℤ) < (ms.prod : ℤ) := by exact_mod_cast hMposN
  have hbounds : 0 ≤ raw ∧ raw < (ms.prod : ℤ) := by
    simpa [raw, garnerReconstruct] using
      garnerAux_bounds ms rs 1 0 Nat.one_pos hpos (le_refl 0) (by norm_num)
  have hmem : ∀ m ∈ ms, raw ≡ C [ZMOD (m : ℤ)] := by
    intro m hm
    have hraw := garnerAux_map_modEq_mem_of_residue_function ms 1 0 normalizedResidue
      hpair hpos (fun k _ => Nat.coprime_one_left k) m hm
    have hnormalized : normalizedResidue m ≡ residue m [ZMOD (m : ℤ)] := by
      exact Int.mod_modEq _ _
    simpa [raw, rs, garnerReconstruct, normalizedResidue] using
      hraw.trans (hnormalized.trans (hresidue m hm))
  have hprod : raw ≡ C [ZMOD (ms.prod : ℤ)] :=
    modEq_prod_of_forall_modEq raw C ms hpair hmem
  have hcenter_congr : symmetricCenter ms.prod raw ≡ C [ZMOD (ms.prod : ℤ)] :=
    (symmetricCenter_modEq ms.prod raw).trans hprod
  have hcenter_range :
      -(ms.prod : ℤ) < 2 * symmetricCenter ms.prod raw ∧
        2 * symmetricCenter ms.prod raw ≤ (ms.prod : ℤ) :=
    symmetricCenter_range hbounds.1 hbounds.2
  exact ozaki_ii_crt_exact_recovery C (symmetricCenter ms.prod raw) (ms.prod : ℤ)
    hMposZ h_bound hcenter_range hcenter_congr

end GarnerCRT

section GB10Moduli15

/-- Verified 15-modulus pairwise-coprime CRT table for GB10 (`sm_121`)
`INT8 × INT8 → INT32` Ozaki Scheme II matrix multiplication. -/
def gb10Moduli15 : List ℕ :=
  [256, 255, 253, 251, 247, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193]

/-- The prototype table explicitly contains the radix-256 channel. -/
theorem gb10Moduli15_contains_256 : 256 ∈ gb10Moduli15 := by
  decide

/-- The prototype CRT table does not satisfy the separate small-modulus
condition `m ≤ 127` used by the simple 224910 accumulator estimate. -/
theorem gb10Moduli15_not_bounded_by_127 :
    ¬ ∀ m ∈ gb10Moduli15, m ≤ 127 := by
  intro h
  have h256 := h 256 gb10Moduli15_contains_256
  norm_num at h256

theorem gb10Moduli15_pos : ∀ m ∈ gb10Moduli15, 0 < m := by
  decide

theorem gb10Moduli15_pairwise_coprime : gb10Moduli15.Pairwise Nat.Coprime := by
  decide

theorem gb10Moduli15_prod_gt_two_pow_114 : (2 ^ 114 : ℤ) < (gb10Moduli15.prod : ℤ) := by
  norm_num [gb10Moduli15]

/-- Exact recovery guarantee for every complex-FMD `K = 64` 53-bit fixed-point
integer dot product `|C| ≤ 2¹¹³` under the GB10 15-modulus CRT pipeline. -/
theorem gb10Moduli15_exact_fmd_recovery (C : ℤ) (hC : |C| ≤ 2 ^ 113) :
    symmetricCenter gb10Moduli15.prod
        (garnerReconstruct gb10Moduli15 (gb10Moduli15.map fun m => C % (m : ℤ))) = C := by
  apply ozaki_ii_garner_exact_recovery gb10Moduli15 gb10Moduli15_pos gb10Moduli15_pairwise_coprime
  have h2 : 2 * |C| ≤ (2 ^ 114 : ℤ) := by
    have : (2 : ℤ) * 2 ^ 113 = 2 ^ 114 := by norm_num
    nlinarith [hC]
  exact lt_of_le_of_lt h2 gb10Moduli15_prod_gt_two_pow_114

end GB10Moduli15

/-- Sixteen pairwise-coprime channel moduli listed in Ozaki Scheme II,
Eq. (19) of arXiv:2504.08009v4. This table is distinct from the prototype's
15-channel GB10 table above. -/
def ozakiSchemeIIModuli16 : List ℕ :=
  [256, 255, 253, 251, 247, 239, 233, 229, 227, 223, 217, 211, 199, 197, 193, 191]

/-- Every channel modulus in the paper's 16-channel table is positive. -/
theorem ozakiSchemeIIModuli16_pos :
    ∀ m ∈ ozakiSchemeIIModuli16, 0 < m := by
  norm_num [ozakiSchemeIIModuli16]

/-- The paper's 16 channel moduli are pairwise coprime. -/
theorem ozakiSchemeIIModuli16_pairwise_coprime :
    ozakiSchemeIIModuli16.Pairwise Nat.Coprime := by
  decide

/-- The product of the paper's channel moduli exceeds `2^125`. -/
theorem ozakiSchemeIIModuli16_prod_gt_two_pow_125 :
    (2 : ℕ) ^ 125 < ozakiSchemeIIModuli16.prod := by
  norm_num [ozakiSchemeIIModuli16]

/-! ## Integer two-product reconstruction over a 2M modulus -/

section TwoM

variable {R : Type*} [CommRing R]

/-- The plus encoding for the two-product complex multiplication algorithm. -/
def twoMPlus {m k : ℕ} (s : R)
    (Areal Aimag : Matrix (Fin m) (Fin k) R) : Matrix (Fin m) (Fin k) R :=
  Areal + s • Aimag

/-- The minus encoding for the two-product complex multiplication algorithm. -/
def twoMMinus {m k : ℕ} (s : R)
    (Areal Aimag : Matrix (Fin m) (Fin k) R) : Matrix (Fin m) (Fin k) R :=
  Areal - s • Aimag

lemma twoM_real_scalar (s half a b c d : R) (hs : s * s = -1)
    (hhalf : half * 2 = 1) :
    half * ((a + s * c) * (b + s * d) + (a - s * c) * (b - s * d)) =
      a * b - c * d := by
  calc
    half * ((a + s * c) * (b + s * d) + (a - s * c) * (b - s * d)) =
        (half * 2) * (a * b + s * s * (c * d)) := by ring
    _ = a * b - c * d := by rw [hhalf, hs]; ring

lemma twoM_imag_scalar (s half a b c d : R) (hs : s * s = -1)
    (hhalf : half * 2 = 1) :
    (half * s) * ((a - s * c) * (b - s * d) -
      (a + s * c) * (b + s * d)) = a * d + c * b := by
  calc
    (half * s) * ((a - s * c) * (b - s * d) -
      (a + s * c) * (b + s * d)) =
        -(2 * half) * (s * s) * (a * d + c * b) := by ring
    _ = (half * 2) * (a * d + c * b) := by rw [hs]; ring
    _ = a * d + c * b := by rw [hhalf]; ring

/-- Exact two-GEMM reconstruction identity over a commutative ring containing
an element s with s² = -1 and a half scalar. This is the per-modulus algebraic
step: the inputs are the real and imaginary integer matrices reduced to that
modulus; it does not assert floating-point quantization or CRT recovery. -/
theorem twoM_matrix_product_reconstruct
    {m k n : ℕ} (s half : R) (hs : s * s = -1) (hhalf : half * 2 = 1)
    (Areal Aimag : Matrix (Fin m) (Fin k) R)
    (Breal Bimag : Matrix (Fin k) (Fin n) R) :
    half •
        (twoMPlus s Areal Aimag * twoMPlus s Breal Bimag +
          twoMMinus s Areal Aimag * twoMMinus s Breal Bimag) =
      Areal * Breal - Aimag * Bimag ∧
    (half * s) •
        (twoMMinus s Areal Aimag * twoMMinus s Breal Bimag -
          twoMPlus s Areal Aimag * twoMPlus s Breal Bimag) =
      Areal * Bimag + Aimag * Breal := by
  constructor
  · ext i j
    simp only [twoMPlus, twoMMinus, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.sub_apply, Matrix.mul_apply]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    exact twoM_real_scalar s half (Areal i x) (Breal x j)
      (Aimag i x) (Bimag x j) hs hhalf
  · ext i j
    simp only [twoMPlus, twoMMinus, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.sub_apply, Matrix.mul_apply]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    exact twoM_imag_scalar s half (Areal i x) (Breal x j)
      (Aimag i x) (Bimag x j) hs hhalf

end TwoM

end InfoGeometry.Canonical.OzakiIICRTExactness

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric-Modulo CRT Exactness for Integer Matrix Products (Ozaki Scheme II)

Pure algebraic kernels for exact modular matrix multiplication over `ℤ`:
1. Symmetric modulo `smod a m = a - m * ⌊(2a + m) / (2m)⌋`, half-open range
   `-m ≤ 2 * smod a m < m`, and unique recovery under `y ≡ x [ZMOD M]`.
2. Signed 8-bit to signed 32-bit inner-product no-overflow bound (`q < 2^17`).
3. Per-modulus Chinese Remainder Theorem congruence for both binary matrix
   products `A' * B'` and triple matrix products `A' * B' * C'`.
4. Explicit non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℤ`.
-/

set_option autoImplicit false

namespace InfoGeometry.PureMath.OzakiIIModularGEMM

open scoped BigOperators Matrix

/-- Exact symmetric modulo `smod a m = a - m * ⌊(2a + m) / (2m)⌋`.
    For `m = 256`, this maps `ℤ` directly into `[-128, 127]` (`128 ↦ -128`). -/
def smod (a : ℤ) (m : ℕ) : ℤ :=
  a - (m : ℤ) * ((2 * a + (m : ℤ)) / (2 * (m : ℤ)))

theorem smod_mod_eq (a : ℤ) (m : ℕ) : smod a m ≡ a [ZMOD (m : ℤ)] := by
  unfold smod
  rw [Int.modEq_iff_dvd]
  refine ⟨(2 * a + (m : ℤ)) / (2 * (m : ℤ)), ?_⟩
  ring

/-- Exact half-open symmetric range `-m ≤ 2 * smod a m < m` for any `m > 0`. -/
theorem smod_bounds (a : ℤ) {m : ℕ} (hm : 0 < m) :
    -(m : ℤ) ≤ 2 * smod a m ∧ 2 * smod a m < (m : ℤ) := by
  unfold smod
  have hm' : (0 : ℤ) < 2 * (m : ℤ) :=
    mul_pos (by decide : (0 : ℤ) < 2) (Int.natCast_pos.mpr hm)
  have hdiv : (2 * a + (m : ℤ)) % (2 * (m : ℤ)) +
      2 * ((m : ℤ) * ((2 * a + (m : ℤ)) / (2 * (m : ℤ)))) = 2 * a + (m : ℤ) := by
    rw [← mul_assoc]
    exact Int.emod_add_mul_ediv (2 * a + (m : ℤ)) (2 * (m : ℤ))
  have hlo : 0 ≤ (2 * a + (m : ℤ)) % (2 * (m : ℤ)) :=
    Int.emod_nonneg _ (ne_of_gt hm')
  have hhi : (2 * a + (m : ℤ)) % (2 * (m : ℤ)) < 2 * (m : ℤ) :=
    Int.emod_lt_of_pos _ hm'
  omega

/-- Unique recovery theorem: if `y ≡ x [ZMOD M]` and `-M ≤ 2x < M`, then `smod y M = x`. -/
theorem smod_eq_of_mod_eq {x y : ℤ} {M : ℕ} (hM : 0 < M)
    (hmod : y ≡ x [ZMOD (M : ℤ)])
    (hlo : -(M : ℤ) ≤ 2 * x) (hhi : 2 * x < (M : ℤ)) :
    smod y M = x := by
  have h1 : smod y M ≡ x [ZMOD (M : ℤ)] := (smod_mod_eq y M).trans hmod
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h1
  obtain ⟨hslo, hshi⟩ := smod_bounds y hM
  have hk_eq : k = 0 := by
    have hMpos : (0 : ℤ) < (M : ℤ) := by omega
    have hlt : 2 * ((M : ℤ) * k) < 2 * (M : ℤ) := by linarith [hlo, hshi]
    have hgt : -(2 * (M : ℤ)) < 2 * ((M : ℤ) * k) := by linarith [hhi, hslo]
    have hk1 : k < 1 := by nlinarith
    have hkm1 : -1 < k := by nlinarith
    omega
  rw [hk_eq, mul_zero] at hk
  linarith

/-- Exact signed 8-bit to signed 32-bit inner-product no-overflow bound:
    for `q < 2^17` and entries in `[-128, 127]`, `|∑ k, a k * b k| < 2^31`. -/
theorem int8_dot_product_no_int32_overflow {q : ℕ} (hq : q < 2 ^ 17)
    (a b : Fin q → ℤ)
    (ha : ∀ k, -128 ≤ a k ∧ a k ≤ 127)
    (hb : ∀ k, -128 ≤ b k ∧ b k ≤ 127) :
    |∑ k : Fin q, a k * b k| < 2 ^ 31 := by
  have hterm : ∀ k : Fin q, |a k * b k| ≤ 128 * 128 := by
    intro k
    rw [abs_mul]
    have ha' : |a k| ≤ 128 := abs_le.mpr ⟨(ha k).1, by linarith [(ha k).2]⟩
    have hb' : |b k| ≤ 128 := abs_le.mpr ⟨(hb k).1, by linarith [(hb k).2]⟩
    nlinarith [abs_nonneg (a k), abs_nonneg (b k)]
  calc |∑ k : Fin q, a k * b k|
      ≤ ∑ k : Fin q, |a k * b k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin q, (128 * 128 : ℤ) := Finset.sum_le_sum fun k _ => hterm k
    _ = (q : ℤ) * (128 * 128) := by simp
    _ < 2 ^ 31 := by
        have hq' : (q : ℤ) < 2 ^ 17 := Int.ofNat_lt.mpr hq
        omega

/-- Finite-sum compatibility of integer modular equivalence. -/
lemma int_mod_eq_sum {ι : Type*} (S : Finset ι) (f g : ι → ℤ) (n : ℤ)
    (h : ∀ x ∈ S, f x ≡ g x [ZMOD n]) :
    ∑ x ∈ S, f x ≡ ∑ x ∈ S, g x [ZMOD n] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Int.ModEq.refl]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

/-- Per-modulus CRT congruence for a binary integer matrix product `A' * B'`. -/
theorem crt_matrix_entry_mod_eq
    {p q r s : ℕ}
    (A' : Matrix (Fin p) (Fin q) ℤ) (B' : Matrix (Fin q) (Fin r) ℤ)
    (A_res : Fin s → Matrix (Fin p) (Fin q) ℤ)
    (B_res : Fin s → Matrix (Fin q) (Fin r) ℤ)
    (C_res : Fin s → Matrix (Fin p) (Fin r) ℤ)
    (m : Fin s → ℕ) (M_cof y_inv : Fin s → ℤ)
    (hA : ∀ t i k, A_res t i k ≡ A' i k [ZMOD (m t : ℤ)])
    (hB : ∀ t k j, B_res t k j ≡ B' k j [ZMOD (m t : ℤ)])
    (hC : ∀ t i j, C_res t i j ≡ (A_res t * B_res t) i j [ZMOD (m t : ℤ)])
    (hinv : ∀ t, M_cof t * y_inv t ≡ 1 [ZMOD (m t : ℤ)])
    (hdvd : ∀ t u, u ≠ t → (m t : ℤ) ∣ M_cof u)
    (t : Fin s) (i : Fin p) (j : Fin r) :
    (∑ u : Fin s, C_res u i j * (M_cof u * y_inv u)) ≡ (A' * B') i j [ZMOD (m t : ℤ)] := by
  have hprod : C_res t i j ≡ (A' * B') i j [ZMOD (m t : ℤ)] := by
    refine (hC t i j).trans ?_
    simp only [Matrix.mul_apply]
    exact int_mod_eq_sum Finset.univ _ _ _ fun k _ => (hA t i k).mul (hB t k j)
  have hterm : ∀ u : Fin s,
      C_res u i j * (M_cof u * y_inv u) ≡
        (if u = t then (A' * B') i j else 0) [ZMOD (m t : ℤ)] := by
    intro u
    by_cases hu : u = t
    · subst hu
      simpa using hprod.mul (hinv u)
    · simp only [if_neg hu]
      rw [Int.modEq_zero_iff_dvd]
      obtain ⟨c, hc⟩ := hdvd t u hu
      exact ⟨C_res u i j * (c * y_inv u), by rw [hc]; ring⟩
  have hsum := int_mod_eq_sum Finset.univ _ _ _ fun u _ => hterm u
  simpa using hsum

/-- Per-modulus CRT congruence for a triple integer matrix product `A' * B' * C'`,
    supporting single-pass fused evaluation of sandwich maps `T * X * T`. -/
theorem crt_triple_matrix_entry_mod_eq
    {p q r w s : ℕ}
    (A' : Matrix (Fin p) (Fin q) ℤ)
    (B' : Matrix (Fin q) (Fin r) ℤ)
    (C' : Matrix (Fin r) (Fin w) ℤ)
    (A_res : Fin s → Matrix (Fin p) (Fin q) ℤ)
    (B_res : Fin s → Matrix (Fin q) (Fin r) ℤ)
    (C_res : Fin s → Matrix (Fin r) (Fin w) ℤ)
    (D_res : Fin s → Matrix (Fin p) (Fin w) ℤ)
    (m : Fin s → ℕ) (M_cof y_inv : Fin s → ℤ)
    (hA : ∀ t i k, A_res t i k ≡ A' i k [ZMOD (m t : ℤ)])
    (hB : ∀ t k j, B_res t k j ≡ B' k j [ZMOD (m t : ℤ)])
    (hC : ∀ t j l, C_res t j l ≡ C' j l [ZMOD (m t : ℤ)])
    (hD : ∀ t i l, D_res t i l ≡ (A_res t * B_res t * C_res t) i l [ZMOD (m t : ℤ)])
    (hinv : ∀ t, M_cof t * y_inv t ≡ 1 [ZMOD (m t : ℤ)])
    (hdvd : ∀ t u, u ≠ t → (m t : ℤ) ∣ M_cof u)
    (t : Fin s) (i : Fin p) (l : Fin w) :
    (∑ u : Fin s, D_res u i l * (M_cof u * y_inv u)) ≡
      (A' * B' * C') i l [ZMOD (m t : ℤ)] := by
  have hAB : ∀ i₀ j₀, (A_res t * B_res t) i₀ j₀ ≡ (A' * B') i₀ j₀ [ZMOD (m t : ℤ)] := by
    intro i₀ j₀
    simp only [Matrix.mul_apply]
    exact int_mod_eq_sum Finset.univ _ _ _ fun k _ => (hA t i₀ k).mul (hB t k j₀)
  have hprod : D_res t i l ≡ (A' * B' * C') i l [ZMOD (m t : ℤ)] := by
    refine (hD t i l).trans ?_
    simp only [Matrix.mul_apply]
    exact int_mod_eq_sum Finset.univ _ _ _ fun j _ => (hAB i j).mul (hC t j l)
  have hterm : ∀ u : Fin s,
      D_res u i l * (M_cof u * y_inv u) ≡
        (if u = t then (A' * B' * C') i l else 0) [ZMOD (m t : ℤ)] := by
    intro u
    by_cases hu : u = t
    · subst hu
      simpa using hprod.mul (hinv u)
    · simp only [if_neg hu]
      rw [Int.modEq_zero_iff_dvd]
      obtain ⟨c, hc⟩ := hdvd t u hu
      exact ⟨D_res u i l * (c * y_inv u), by rw [hc, mul_assoc (m t : ℤ), mul_left_comm]⟩
  have hsum := int_mod_eq_sum Finset.univ _ _ _ fun u _ => hterm u
  simpa using hsum

/-- Non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem mat2_int_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A := by
  refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0,
          Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

#print axioms smod_mod_eq
#print axioms smod_bounds
#print axioms smod_eq_of_mod_eq
#print axioms int8_dot_product_no_int32_overflow
#print axioms int_mod_eq_sum
#print axioms crt_matrix_entry_mod_eq
#print axioms crt_triple_matrix_entry_mod_eq
#print axioms mat2_int_noncomm

end InfoGeometry.PureMath.OzakiIIModularGEMM

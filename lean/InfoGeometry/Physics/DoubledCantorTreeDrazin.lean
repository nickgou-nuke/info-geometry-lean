/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Nat.Bits
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-!
# Doubled Cantor Tree Drazin

Finite-depth binary Cantor tree Dirac decomposition `D_n = d_n + δ_n`, chiral
anticommutation, nilpotency `D_n^(n+1) = 0`, and exact Hamming-cube path counts.
-/

set_option autoImplicit false

namespace InfoGeometry.Physics

open Matrix Finset BigOperators

noncomputable section

section CantorBitGeometry

/-- Binary Hamming weight (popcount) of a natural number `x`:
    counts the number of `1`-bits in `x`, serving as the Cantor tree depth grading. -/
def bitWeight : ℕ → ℕ
  | 0 => 0
  | x + 1 => (x + 1) % 2 + bitWeight ((x + 1) / 2)

@[simp] theorem bitWeight_zero : bitWeight 0 = 0 := by simp [bitWeight]

theorem bitWeight_succ_eq (x : ℕ) :
    bitWeight (x + 1) = (x + 1) % 2 + bitWeight ((x + 1) / 2) := by
  rw [bitWeight]

theorem bitWeight_two_mul (x : ℕ) : bitWeight (2 * x) = bitWeight x := by
  cases x with
  | zero => simp
  | succ x =>
    rw [show 2 * (x + 1) = (2 * x + 1) + 1 by omega, bitWeight_succ_eq]
    have hmod : ((2 * x + 1) + 1) % 2 = 0 := by omega
    have hdiv : ((2 * x + 1) + 1) / 2 = x + 1 := by omega
    rw [hmod, hdiv, zero_add]

theorem bitWeight_two_mul_add_one (x : ℕ) : bitWeight (2 * x + 1) = bitWeight x + 1 := by
  rw [bitWeight_succ_eq]
  have hmod : (2 * x + 1) % 2 = 1 := by omega
  have hdiv : (2 * x + 1) / 2 = x := by omega
  rw [hmod, hdiv, add_comm]

/-- Every `x < 2 ^ n` has at most `n` ones in its binary expansion (`bitWeight x ≤ n`). -/
theorem bitWeight_le_of_lt_two_pow : ∀ (n x : ℕ), x < 2 ^ n → bitWeight x ≤ n
  | 0, x, hx => by
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp
  | n + 1, x, hx => by
    rcases Nat.even_or_odd x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [← two_mul, bitWeight_two_mul]
      have hy : y < 2 ^ n := by
        rw [pow_succ'] at hx; omega
      exact le_trans (bitWeight_le_of_lt_two_pow n y hy) (Nat.le_succ n)
    · rw [bitWeight_two_mul_add_one]
      have hy : y < 2 ^ n := by
        rw [pow_succ'] at hx; omega
      exact Nat.succ_le_succ (bitWeight_le_of_lt_two_pow n y hy)

/-- Forward single-bit Cantor hop relation:
`j ≺ᵢ i` iff `i = j + 2 ^ b` with bit `b` of `j` equal to `0` (`(j / 2 ^ b) % 2 = 0`). -/
def IsCantorStep (j i : ℕ) : Prop :=
  ∃ b : ℕ, (j / 2 ^ b) % 2 = 0 ∧ i = j + 2 ^ b

instance (j i : ℕ) : Decidable (IsCantorStep j i) := by
  unfold IsCantorStep
  exact decidable_of_iff (∃ b ∈ Finset.range (i + 1), (j / 2 ^ b) % 2 = 0 ∧ i = j + 2 ^ b)
    ⟨fun ⟨b, _, h⟩ => ⟨b, h⟩, fun ⟨b, h1, h2⟩ => ⟨b, Finset.mem_range.mpr (by
      have hb : b < 2 ^ b := Nat.lt_two_pow_self
      omega), h1, h2⟩⟩

/-- Every forward Cantor step increases `bitWeight` by exact `+1`. -/
theorem bitWeight_add_two_pow_of_bit_zero :
    ∀ (b j : ℕ), (j / 2 ^ b) % 2 = 0 → bitWeight (j + 2 ^ b) = bitWeight j + 1
  | 0, j, hbit => by
    simp only [pow_zero, Nat.div_one] at hbit
    obtain ⟨y, rfl⟩ := Nat.even_iff.mpr hbit
    rw [pow_zero, ← two_mul, bitWeight_two_mul_add_one, bitWeight_two_mul]
  | b + 1, j, hbit => by
    rcases Nat.even_or_odd j with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [← two_mul] at hbit ⊢
      have hy_bit : (y / 2 ^ b) % 2 = 0 := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by omega)] at hbit
        exact hbit
      have hfac : 2 * y + 2 ^ (b + 1) = 2 * (y + 2 ^ b) := by rw [pow_succ']; ring
      rw [hfac, bitWeight_two_mul, bitWeight_two_mul, bitWeight_add_two_pow_of_bit_zero b y hy_bit]
    · have hy_bit : (y / 2 ^ b) % 2 = 0 := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul] at hbit
        have hdiv2 : (2 * y + 1) / 2 = y := by omega
        rw [hdiv2] at hbit
        exact hbit
      have hfac : (2 * y + 1) + 2 ^ (b + 1) = 2 * (y + 2 ^ b) + 1 := by rw [pow_succ']; ring
      rw [hfac, bitWeight_two_mul_add_one, bitWeight_two_mul_add_one,
        bitWeight_add_two_pow_of_bit_zero b y hy_bit]

theorem bitWeight_of_isCantorStep {j i : ℕ} (h : IsCantorStep j i) :
    bitWeight i = bitWeight j + 1 := by
  rcases h with ⟨b, hbit, rfl⟩
  exact bitWeight_add_two_pow_of_bit_zero b j hbit

private lemma one_bit_count_eq_bitWeight :
    ∀ (k x : ℕ), x < 2 ^ k →
      ((Finset.range k).filter fun b => (x / 2 ^ b) % 2 = 1).card = bitWeight x
  | 0, x, hx => by
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp
  | k + 1, x, hx => by
    have hsplit : Finset.range (k + 1) = insert 0 ((Finset.range k).image Nat.succ) := by
      ext b
      cases b with
      | zero => simp
      | succ b => simp
    rw [hsplit, Finset.filter_insert]
    have h0_not_mem : (0 : ℕ) ∉ ((Finset.range k).image Nat.succ).filter
        (fun b => (x / 2 ^ b) % 2 = 1) := by
      simp
    rcases Nat.even_or_odd x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [← two_mul, bitWeight_two_mul]
      have hy : y < 2 ^ k := by rw [pow_succ'] at hx; omega
      have hbit0 : ((2 * y) / 2 ^ 0) % 2 ≠ 1 := by omega
      rw [if_neg hbit0, Finset.filter_image]
      have himg :
          ((Finset.range k).filter (fun b => ((2 * y) / 2 ^ b.succ) % 2 = 1)).image Nat.succ =
          ((Finset.range k).filter (fun b => (y / 2 ^ b) % 2 = 1)).image Nat.succ := by
        congr 1; ext b; simp only [Finset.mem_filter, Nat.succ_eq_add_one, pow_succ',
          ← Nat.div_div_eq_div_mul, Nat.mul_div_right y (by omega : 0 < 2)]
      rw [himg, Finset.card_image_of_injective _ Nat.succ_injective]
      exact one_bit_count_eq_bitWeight k y hy
    · rw [bitWeight_two_mul_add_one]
      have hy : y < 2 ^ k := by rw [pow_succ'] at hx; omega
      have hbit0 : ((2 * y + 1) / 2 ^ 0) % 2 = 1 := by omega
      rw [if_pos hbit0, Finset.card_insert_of_notMem h0_not_mem, Finset.filter_image]
      have himg :
          ((Finset.range k).filter (fun b => ((2 * y + 1) / 2 ^ b.succ) % 2 = 1)).image Nat.succ =
          ((Finset.range k).filter (fun b => (y / 2 ^ b) % 2 = 1)).image Nat.succ := by
        congr 1; ext b
        have hdiv2 : (2 * y + 1) / 2 = y := by omega
        simp only [Finset.mem_filter, Nat.succ_eq_add_one, pow_succ',
          ← Nat.div_div_eq_div_mul, hdiv2]
      rw [himg, Finset.card_image_of_injective _ Nat.succ_injective,
        one_bit_count_eq_bitWeight k y hy]

end CantorBitGeometry

section DoubledCantorTriple

variable (𝕜 : Type*) [CommRing 𝕜]

/-- **Cantor Tree-Depth Chirality `Γ_n` on `Fin (2 ^ n)`:**
    `(Γ_n)_{i, j} = δ_{i, j} (-1)^{bitWeight i}`. -/
def cantorΓ (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) 𝕜 :=
  Matrix.diagonal fun i : Fin (2 ^ n) => (-1 : 𝕜) ^ bitWeight (i : ℕ)

/-- **Even-Parity Cantor Forward Hopping `d_n`:**
    Hops `j → i` (`IsCantorStep j i`) from even-depth nodes (`Even (bitWeight j)`). -/
def cantor_d (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) 𝕜 :=
  Matrix.of fun i j : Fin (2 ^ n) =>
    if Even (bitWeight (j : ℕ)) ∧ IsCantorStep (j : ℕ) (i : ℕ) then 1 else 0

/-- **Odd-Parity Cantor Forward Hopping `δ_n`:**
    Hops `j → i` (`IsCantorStep j i`) from odd-depth nodes (`Odd (bitWeight j)`). -/
def cantor_δ (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) 𝕜 :=
  Matrix.of fun i j : Fin (2 ^ n) =>
    if Odd (bitWeight (j : ℕ)) ∧ IsCantorStep (j : ℕ) (i : ℕ) then 1 else 0

/-- **Total Cantor Tree Dirac Operator `D_n = d_n + δ_n`:**
    Sums all single-bit forward Cantor transitions `j → j + 2^b`. -/
def cantorD (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) 𝕜 :=
  Matrix.of fun i j : Fin (2 ^ n) =>
    if IsCantorStep (j : ℕ) (i : ℕ) then 1 else 0

theorem cantorD_eq_add (n : ℕ) : cantorD 𝕜 n = cantor_d 𝕜 n + cantor_δ 𝕜 n := by
  ext i j
  simp only [cantorD, cantor_d, cantor_δ, Matrix.add_apply, Matrix.of_apply]
  rcases Nat.even_or_odd (bitWeight (j : ℕ)) with he | ho
  · have hno : ¬Odd (bitWeight (j : ℕ)) := Nat.not_odd_iff_even.mpr he
    simp [he, hno]
  · have hne : ¬Even (bitWeight (j : ℕ)) := Nat.not_even_iff_odd.mpr ho
    simp [ho, hne]

/-- `d_n² = 0` because each forward Cantor step flips `bitWeight` parity from even to odd. -/
theorem cantor_d_sq (n : ℕ) : cantor_d 𝕜 n * cantor_d 𝕜 n = 0 := by
  ext i j
  simp only [cantor_d, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h1 : Even (bitWeight (l : ℕ)) ∧ IsCantorStep (l : ℕ) (i : ℕ)
  · by_cases h2 : Even (bitWeight (j : ℕ)) ∧ IsCantorStep (j : ℕ) (l : ℕ)
    · exfalso
      have hw := bitWeight_of_isCantorStep h2.2
      have hodd : Odd (bitWeight (l : ℕ)) := by rw [hw]; exact h2.1.add_odd odd_one
      exact (Nat.not_odd_iff_even.mpr h1.1) hodd
    · simp [h2]
  · simp [h1]

/-- `δ_n² = 0` because each forward Cantor step flips `bitWeight` parity from odd to even. -/
theorem cantor_δ_sq (n : ℕ) : cantor_δ 𝕜 n * cantor_δ 𝕜 n = 0 := by
  ext i j
  simp only [cantor_δ, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h1 : Odd (bitWeight (l : ℕ)) ∧ IsCantorStep (l : ℕ) (i : ℕ)
  · by_cases h2 : Odd (bitWeight (j : ℕ)) ∧ IsCantorStep (j : ℕ) (l : ℕ)
    · exfalso
      have hw := bitWeight_of_isCantorStep h2.2
      have hev : Even (bitWeight (l : ℕ)) := by rw [hw]; exact h2.1.add_odd odd_one
      exact (Nat.not_even_iff_odd.mpr h1.1) hev
    · simp [h2]
  · simp [h1]

/-- `Γ_n² = 1`. -/
theorem cantorΓ_sq (n : ℕ) : cantorΓ 𝕜 n * cantorΓ 𝕜 n = 1 := by
  ext i j
  simp only [cantorΓ, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp [← pow_add, ← two_mul, pow_mul]
    · intro l _ hli; simp [hli]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · rw [Finset.sum_eq_zero]
    · simp [hij]
    · intro l _
      by_cases hil : i = l
      · subst hil; simp [hij]
      · simp [hil]

/-- Chiral anticommutation `Γ_n * d_n = -d_n * Γ_n`. -/
theorem cantorΓ_anticomm_d (n : ℕ) :
    cantorΓ 𝕜 n * cantor_d 𝕜 n = -(cantor_d 𝕜 n * cantorΓ 𝕜 n) := by
  ext i j
  simp only [cantorΓ, cantor_d, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.of_apply, Matrix.neg_apply]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · by_cases h : Even (bitWeight (j : ℕ)) ∧ IsCantorStep (j : ℕ) (i : ℕ)
    · have hw := bitWeight_of_isCantorStep h.2
      simp [h, hw, pow_succ']
    · simp [h]
  · intro l _ hlj; simp [hlj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro l _ hli; simp [Ne.symm hli]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Chiral anticommutation `Γ_n * δ_n = -δ_n * Γ_n`. -/
theorem cantorΓ_anticomm_δ (n : ℕ) :
    cantorΓ 𝕜 n * cantor_δ 𝕜 n = -(cantor_δ 𝕜 n * cantorΓ 𝕜 n) := by
  ext i j
  simp only [cantorΓ, cantor_δ, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.of_apply, Matrix.neg_apply]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · by_cases h : Odd (bitWeight (j : ℕ)) ∧ IsCantorStep (j : ℕ) (i : ℕ)
    · have hw := bitWeight_of_isCantorStep h.2
      simp [h, hw, pow_succ']
    · simp [h]
  · intro l _ hlj; simp [hlj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro l _ hli; simp [Ne.symm hli]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Explicit non-commutativity witness for `n = 1` (`Fin 2`): `Γ_1 * d_1 ≠ d_1 * Γ_1`. -/
theorem cantor_noncomm_witness [Nontrivial 𝕜] (h2 : (2 : 𝕜) ≠ 0) :
    ∃ A B : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) 𝕜, A * B ≠ B * A := by
  refine ⟨cantorΓ 𝕜 1, cantor_d 𝕜 1, ?_⟩
  intro h
  have h10 := congr_fun (congr_fun h ⟨1, by omega⟩) ⟨0, by omega⟩
  have hstep : IsCantorStep 0 1 := ⟨0, by simp, by simp⟩
  simp only [cantorΓ, cantor_d, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at h10
  have bw1 : bitWeight 1 = 1 := by simpa using bitWeight_two_mul_add_one 0
  rw [bitWeight_zero, bw1] at h10
  have hev0 : Even (0 : ℕ) := ⟨0, rfl⟩
  have hno1 : ¬Even (1 : ℕ) := Nat.not_even_one
  simp only [hev0, hno1, hstep, true_and, false_and, ↓reduceIte, pow_zero, pow_one, mul_one,
    mul_zero, zero_mul, add_zero, zero_add] at h10
  apply h2
  have : (-1 : 𝕜) = 1 := by simpa [hstep] using h10
  calc
    (2 : 𝕜) = 1 + 1 := one_add_one_eq_two.symm
    _ = 1 - (-1) := by rw [sub_neg_eq_add]
    _ = 1 - 1 := by rw [this]
    _ = 0 := sub_self 1

/-- **Support Property of `D_n^m`:**
    `(D_n^m)_{i, j} ≠ 0` implies `bitWeight i = bitWeight j + m`. -/
theorem cantorD_pow_support (n : ℕ) :
    ∀ (m : ℕ) (i j : Fin (2 ^ n)),
      bitWeight (i : ℕ) ≠ bitWeight (j : ℕ) + m → (cantorD 𝕜 n ^ m) i j = 0
  | 0, i, j, hw => by
    simp only [pow_zero, Matrix.one_apply, Nat.add_zero]
    have hij : i ≠ j := fun h => hw (by subst h; rfl)
    simp [hij]
  | m + 1, i, j, hw => by
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hstep : IsCantorStep (l : ℕ) (i : ℕ)
    · have hli := bitWeight_of_isCantorStep hstep
      have hlj : bitWeight (l : ℕ) ≠ bitWeight (j : ℕ) + m := by omega
      rw [cantorD_pow_support n m l j hlj, mul_zero]
    · simp [cantorD, hstep]

/-- **Exact Drazin Nilpotency `D_n^{n + 1} = 0` on `Fin (2 ^ n)`:**
    Because `0 ≤ bitWeight j` and `bitWeight i ≤ n`, no pair `(i, j)` can satisfy
    `bitWeight i = bitWeight j + (n + 1)`. -/
theorem cantorD_pow_succ_zero (n : ℕ) : cantorD 𝕜 n ^ (n + 1) = 0 := by
  ext i j
  apply cantorD_pow_support 𝕜 n (n + 1) i j
  have hi : bitWeight (i : ℕ) ≤ n := bitWeight_le_of_lt_two_pow n (i : ℕ) i.2
  omega

/-- **General Hamming-Cube Path Count (`(D_n^m)_{M, 0} = m!` for `bitWeight M = m`):**
    By induction on `m`, every vertex `M < 2^n` of Hamming weight `m` has exact entry `m!`. -/
theorem cantorD_pow_weight_eq_factorial (n : ℕ) :
    ∀ (m : ℕ) (M : Fin (2 ^ n)),
      bitWeight (M : ℕ) = m →
      (cantorD 𝕜 n ^ m) M ⟨0, Nat.two_pow_pos n⟩ = (Nat.factorial m : 𝕜)
  | 0, M, hM => by
    have hM0 : (M : ℕ) = 0 := by
      cases hval : (M : ℕ) with
      | zero => rfl
      | succ x =>
        exfalso
        have hpos : ∀ y : ℕ, 1 ≤ bitWeight (y + 1) := by
          intro y
          induction y using Nat.strong_induction_on with
          | ind y ih =>
            rw [bitWeight_succ_eq]
            by_cases hmod : (y + 1) % 2 = 1
            · omega
            · have hdiv : 1 ≤ (y + 1) / 2 := by omega
              obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le' hdiv
              have hzlt : z < y := by
                have hy_mod : y % 2 = 1 := by omega
                have hdiv_eq : (y + 1) / 2 = y / 2 + 1 := by omega
                omega
              have := ih z hzlt
              rw [← hz] at this
              omega
        have := hpos x
        rw [hval] at hM
        omega
    have hMeq : M = ⟨0, Nat.two_pow_pos n⟩ := Fin.ext hM0
    subst hMeq
    simp [pow_zero]
  | m + 1, M, hM => by
    rw [pow_succ', Matrix.mul_apply]
    let preds := Finset.univ.filter fun L : Fin (2 ^ n) => IsCantorStep (L : ℕ) (M : ℕ)
    have hsum_filter :
        (∑ L : Fin (2 ^ n), cantorD 𝕜 n M L * (cantorD 𝕜 n ^ m) L ⟨0, Nat.two_pow_pos n⟩) =
          ∑ _L ∈ preds, (Nat.factorial m : 𝕜) := by
      simp only [cantorD, Matrix.of_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun L hL => ?_
      have hstep : IsCantorStep (L : ℕ) (M : ℕ) := (Finset.mem_filter.mp hL).2
      have hL_wt : bitWeight (L : ℕ) = m := by
        have := bitWeight_of_isCantorStep hstep
        omega
      exact cantorD_pow_weight_eq_factorial n m L hL_wt
    have hcard : preds.card = m + 1 := by
      rw [← hM, ← one_bit_count_eq_bitWeight n (M : ℕ) M.2]
      refine Finset.card_bij
        (fun L _ => Classical.choose (Finset.mem_filter.mp ‹L ∈ preds›).2)
        (fun L hL => ?_)
        (fun L₁ h₁ L₂ h₂ heq => ?_)
        (fun b hb => ?_)
      · have hstep := (Finset.mem_filter.mp hL).2
        have hspec := Classical.choose_spec hstep
        have hb0 : (L : ℕ) / 2 ^ (Classical.choose hstep) % 2 = 0 := hspec.1
        have hMeq : (M : ℕ) = (L : ℕ) + 2 ^ (Classical.choose hstep) := hspec.2
        have hb_lt : Classical.choose hstep < n := by
          by_contra hge
          have hpow : 2 ^ n ≤ 2 ^ Classical.choose hstep :=
            Nat.pow_le_pow_right (by omega) (le_of_not_gt hge)
          have hMlt := M.2
          omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt, ?_⟩
        have hdiv : ((L : ℕ) + 2 ^ Classical.choose hstep) / 2 ^ Classical.choose hstep =
            (L : ℕ) / 2 ^ Classical.choose hstep + 1 :=
          Nat.add_div_right _ (Nat.two_pow_pos _)
        rw [← hMeq] at hdiv
        rw [hdiv]
        omega
      · have h1 := (Classical.choose_spec (Finset.mem_filter.mp h₁).2).2
        have h2 := (Classical.choose_spec (Finset.mem_filter.mp h₂).2).2
        rw [heq] at h1
        apply Fin.ext
        omega
      · have hb' := Finset.mem_filter.mp hb
        have hb_lt : b < n := Finset.mem_range.mp hb'.1
        have hb_bit : ((M : ℕ) / 2 ^ b) % 2 = 1 := hb'.2
        have h2b_le : 2 ^ b ≤ (M : ℕ) := by
          by_contra hlt
          have hdiv0 : (M : ℕ) / 2 ^ b = 0 := Nat.div_eq_of_lt (lt_of_not_ge hlt)
          rw [hdiv0] at hb_bit
          simp at hb_bit
        let L : Fin (2 ^ n) := ⟨(M : ℕ) - 2 ^ b, Nat.lt_of_le_of_lt (Nat.sub_le _ _) M.2⟩
        have hL_step : IsCantorStep (L : ℕ) (M : ℕ) := by
          refine ⟨b, ?_, by simp only [L, Fin.val_mk]; omega⟩
          have hM_eq : (M : ℕ) = ((M : ℕ) - 2 ^ b) + 2 ^ b := by omega
          have hdiv : (M : ℕ) / 2 ^ b = ((M : ℕ) - 2 ^ b) / 2 ^ b + 1 := by
            conv_lhs => rw [hM_eq]
            exact Nat.add_div_right _ (Nat.two_pow_pos _)
          rw [hdiv] at hb_bit
          simp only [L]
          omega
        refine ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_univ L, hL_step⟩, ?_⟩
        have hspec := Classical.choose_spec hL_step
        have hL_eq : (M : ℕ) = (L : ℕ) + 2 ^ Classical.choose hL_step := hspec.2
        have hpow_eq : 2 ^ Classical.choose hL_step = 2 ^ b := by
          simp only [L] at hL_eq; omega
        exact Nat.pow_right_injective (by omega) hpow_eq
    rw [hsum_filter, Finset.sum_const, hcard, nsmul_eq_mul, Nat.factorial_succ]
    push_cast
    ring

/-- **Exact Non-Degeneracy of Drazin Index `k = n + 1` (`(D_n^n)_{2^n - 1, 0} = n!`):**
    Proves `D_n^n ≠ 0` in characteristic zero, so the Drazin index is strictly `k = n + 1`. -/
theorem cantorD_pow_n_corner (n : ℕ) :
    (cantorD 𝕜 n ^ n) ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.zero_lt_one⟩
      ⟨0, Nat.two_pow_pos n⟩ = (Nat.factorial n : 𝕜) := by
  apply cantorD_pow_weight_eq_factorial
  clear * - n
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ']
      omega
    dsimp only at ih ⊢
    rw [hpow, bitWeight_two_mul_add_one, ih]

end DoubledCantorTriple

end

end InfoGeometry.Physics

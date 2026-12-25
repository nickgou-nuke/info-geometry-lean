/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stoilova & Van der Jeugt (2026): Parity Operator Spectrum from Character Formulas

Native Mathlib encodings of finite combinatorial identities and displayed
operator/matrix data. Character branching and representation-theoretic
consequences are recorded as explicit targets where this file does not prove
them:
  N. I. Stoilova and J. Van der Jeugt,
  "Spectrum of the parity operator for parafermions and parabosons from character formulas",
  *SciPost Phys. Proc.* / arXiv:2611.23957v1 (2026).

## Contents
1. **Partitions & Alternating Sum `|lam|_a` (Eq. 2.3–2.6):**
   - `partAltSum`, `oddPartsCount`, `partAltSum_bounds_of_antitone`.
   - Conjugate columns via `conjPartAt` and Eq. (2.5):
     `conjPartAltSum M lam = (oddPartsCount lam : ℤ)` under a width bound.
   - Eq. (2.6) in finite-vector form:
     `two_mul_conjPartAltSum_eq_sign_sum`.
2. **Horizontal Strips & Paired-Row `so(2n+2)` Branching (Eq. 4.6–4.9):**
   - `IsHorizontalStrip`, `IsEvenPaired`, `IsOddPaired`.
   - `evenPaired_strip_weight_diff_evenLen` and its padded source form:
     `|lam| - |μ| = |μ|_a` (odd `n`, Eq. 4.7).
   - `oddPaired_strip_weight_diff_oddLen` and its padded source form:
     `|lam| - |μ| = p - |μ|_a` (even `n`, Eq. 4.9).
3. **Parafermion Parity Spectrum in `W±(p)` (Eq. 4.10–4.11):**
   - `parafermionParityEig`, sheet-reflection antisymmetry, and `|P| ≤ p` bound.
4. **Paraboson Parity Spectrum & `osp(2|2n)` Characters (Eq. 6.2–6.5):**
   - `parabosonParityEig`, exact equivalence with `p - n + ∑ (-1)^{μ_i}` (Eq. 6.5),
     spectrum bounds `[p - 2 * min p n, p]`, and the `n = 3` 3D oscillator witnesses.
5. **Formula and diagram data:** finite Young diagram, Schur alternant,
   triangular interlacing data, root diagrams, operator relation predicates,
   and displayed matrix block layouts. These data definitions do not prove
   character branching laws or general Lie-superalgebra representations.
-/

set_option autoImplicit false

open scoped BigOperators
namespace InfoGeometry.Superalgebra.Stoilova2026ParityCharacterSpectrumBridge

section PartitionsAndAlternatingSum

/-- Alternating sum of parts `|λ|_a = ∑_{i=0}^{n-1} (-1)^i λ_i` (Eq. 2.3). -/
def partAltSum {n : ℕ} (lam : Fin n → ℕ) : ℤ :=
  ∑ i : Fin n, (-1 : ℤ) ^ i.1 * (lam i : ℤ)

/-- Number of odd parts of `λ : Fin n → ℕ`. -/
def oddPartsCount {n : ℕ} (lam : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => Odd (lam i))).card

/-- Conjugate partition part `λ'_k = #{i : Fin n | k < λ i}` for column `k : ℕ`. -/
def conjPartAt {n : ℕ} (lam : Fin n → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => k < lam i)).card

/-- Alternating sum of the conjugate partition `|λ'|_a = ∑_{k < M} (-1)^k λ'_k`. -/
def conjPartAltSum (M : ℕ) {n : ℕ} (lam : Fin n → ℕ) : ℤ :=
  ∑ k ∈ Finset.range M, (-1 : ℤ) ^ k * (conjPartAt lam k : ℤ)

private lemma alt_sum_range_eq_odd (m : ℕ) :
    (∑ k ∈ Finset.range m, (-1 : ℤ) ^ k) = if Odd m then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd m with hm | hm
    · obtain ⟨r, rfl⟩ := hm
      have hodd : Odd (r + r + 1) := ⟨r, by omega⟩
      have hnot : ¬ Odd (r + r) := by
        rw [Nat.not_odd_iff_even]; exact ⟨r, rfl⟩
      simp only [hodd, hnot, ↓reduceIte, zero_add]
      rw [show r + r = 2 * r by omega, pow_mul]
      norm_num
    · obtain ⟨r, rfl⟩ := hm
      have hnot : ¬ Odd (2 * r + 1 + 1) := by
        rw [Nat.not_odd_iff_even]; exact ⟨r + 1, by omega⟩
      have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩
      simp only [hodd, hnot, ↓reduceIte]
      rw [pow_add, pow_mul]
      norm_num

/-- **Stoilova–Van der Jeugt (2026) Eq. (2.5):**
For any `lam : Fin n → ℕ` bounded by `M` (`∀ i, lam i ≤ M`), the alternating sum of the
conjugate partition `|λ'|_a` equals the number of odd parts of `lam`. -/
theorem conjPartAltSum_eq_oddPartsCount {n : ℕ} (M : ℕ) (lam : Fin n → ℕ)
    (hbound : ∀ i : Fin n, lam i ≤ M) :
    conjPartAltSum M lam = (oddPartsCount lam : ℤ) := by
  unfold conjPartAltSum conjPartAt oddPartsCount
  have h1 : (∑ k ∈ Finset.range M, (-1 : ℤ) ^ k *
      ((Finset.univ.filter (fun i : Fin n => k < lam i)).card : ℤ)) =
      ∑ k ∈ Finset.range M, ∑ i : Fin n, (if k < lam i then (-1 : ℤ) ^ k else 0) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  rw [h1, Finset.sum_comm]
  have h2 : (∑ i : Fin n, ∑ k ∈ Finset.range M, (if k < lam i then (-1 : ℤ) ^ k else 0)) =
      ∑ i : Fin n, (if Odd (lam i) then (1 : ℤ) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    have hsplit : (∑ k ∈ Finset.range M, (if k < lam i then (-1 : ℤ) ^ k else 0)) =
        ∑ k ∈ Finset.range (lam i), (-1 : ℤ) ^ k := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h (hbound i), h⟩⟩
    rw [hsplit, alt_sum_range_eq_odd]
  rw [h2, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> norm_num

/-- **Stoilova–Van der Jeugt (2026) Eq. (2.6):**
`2 * #(odd parts of lam) = n - ∑_{i=0}^{n-1} (-1)^{λ_i}`. -/
theorem two_mul_oddPartsCount_eq {n : ℕ} (lam : Fin n → ℕ) :
    (2 : ℤ) * (oddPartsCount lam : ℤ) = (n : ℤ) - ∑ i : Fin n, (-1 : ℤ) ^ (lam i) := by
  unfold oddPartsCount
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  have hterm : ∀ i : Fin n,
      (2 : ℤ) * ((if Odd (lam i) then 1 else 0 : ℕ) : ℤ) = (1 : ℤ) - (-1 : ℤ) ^ (lam i) := by
    intro i
    rcases Nat.even_or_odd (lam i) with he | ho
    · have hnot : ¬ Odd (lam i) := Nat.not_odd_iff_even.mpr he
      obtain ⟨r, hr⟩ := he
      simp only [hnot, ↓reduceIte, Nat.cast_zero, mul_zero]
      rw [hr, show r + r = 2 * r by omega, pow_mul]
      norm_num
    · simp only [ho, ↓reduceIte, Nat.cast_one, mul_one]
      obtain ⟨r, hr⟩ := ho
      rw [hr, pow_add, pow_mul]
      norm_num
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]

/-- Finite-vector form of Eq. (2.6), obtained by combining (2.5) with the
parity count identity. The width bound makes the truncated conjugate sum exact. -/
theorem two_mul_conjPartAltSum_eq_sign_sum {n : ℕ} (M : ℕ)
    (lam : Fin n → ℕ) (hbound : ∀ i : Fin n, lam i ≤ M) :
    (2 : ℤ) * conjPartAltSum M lam =
      (n : ℤ) - ∑ i : Fin n, (-1 : ℤ) ^ (lam i) := by
  rw [conjPartAltSum_eq_oddPartsCount M lam hbound]
  exact two_mul_oddPartsCount_eq lam

/-- Alternating sum `|λ|_a` is non-negative and bounded by `λ₀` for antitone partitions. -/
theorem partAltSum_bounds_of_antitone :
    ∀ {n : ℕ} (lam : Fin n → ℕ), Antitone lam →
      0 ≤ partAltSum lam ∧ (∀ h0 : 0 < n, partAltSum lam ≤ (lam ⟨0, h0⟩ : ℤ))
  | 0, _, _ => by
    refine ⟨by simp [partAltSum], fun h0 => (Nat.not_lt_zero 0 h0).elim⟩
  | 1, lam, _ => by
    refine ⟨?_, ?_⟩
    · unfold partAltSum; rw [Fin.sum_univ_one]; simp
    · intro _; unfold partAltSum; rw [Fin.sum_univ_one]; simp
  | n + 2, lam, hanti => by
    let tail : Fin n → ℕ := fun i => lam ⟨i.1 + 2, by omega⟩
    have htail_anti : Antitone tail := fun i j hij => hanti (by exact Fin.mk_le_mk.mpr (by have := Fin.le_def.mp hij; omega))
    have ih := partAltSum_bounds_of_antitone tail htail_anti
    have hsplit : partAltSum lam =
        (lam ⟨0, by omega⟩ : ℤ) - (lam ⟨1, by omega⟩ : ℤ) + partAltSum tail := by
      unfold partAltSum
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, zero_add, pow_one,
        neg_mul]
      have h1 : (Fin.succ (0 : Fin (n + 1)) : Fin (n + 2)) = ⟨1, by omega⟩ := rfl
      have h0 : (0 : Fin (n + 2)) = ⟨0, by omega⟩ := rfl
      rw [h1, h0]
      have htail : (∑ i : Fin n, (-1 : ℤ) ^ (i.1 + 1 + 1) * (lam i.succ.succ : ℤ)) =
          partAltSum tail := by
        unfold partAltSum tail
        apply Finset.sum_congr rfl
        intro i _
        have hval : (i.succ.succ : Fin (n + 2)) = ⟨i.1 + 2, by omega⟩ := by
          ext; dsimp [Fin.val_succ]
        have hpow : (-1 : ℤ) ^ (i.1 + 1 + 1) = (-1 : ℤ) ^ i.1 := by
          rw [show i.1 + 1 + 1 = i.1 + 2 by omega, pow_add]; norm_num
        rw [hval, hpow]
      rw [htail]
      unfold partAltSum
      have hcomm : (∑ i : Fin n, (-1 : ℤ) ^ i.1 * (tail i : ℤ)) =
          ∑ x : Fin n, (tail x : ℤ) * (-1 : ℤ) ^ x.1 :=
        Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [hcomm]
      ring
    have h01 : (lam ⟨1, by omega⟩ : ℤ) ≤ (lam ⟨0, by omega⟩ : ℤ) := by
      exact_mod_cast hanti (Fin.mk_le_mk.mpr (by omega) : (⟨0, by omega⟩ : Fin (n + 2)) ≤ (⟨1, by omega⟩ : Fin (n + 2)))
    refine ⟨by linarith [ih.1], fun _ => ?_⟩
    rw [hsplit]
    rcases n with _ | n'
    · have htail0 : partAltSum tail = 0 := by simp [partAltSum]
      have h1_nonneg : (0 : ℤ) ≤ (lam ⟨1, by omega⟩ : ℤ) := Nat.cast_nonneg _
      linarith
    · have h12 : (lam ⟨2, by omega⟩ : ℤ) ≤ (lam ⟨1, by omega⟩ : ℤ) := by
        exact_mod_cast hanti (Fin.mk_le_mk.mpr (by omega) : (⟨1, by omega⟩ : Fin (n' + 3)) ≤ (⟨2, by omega⟩ : Fin (n' + 3)))
      have htail_le := ih.2 (Nat.succ_pos n')
      change partAltSum tail ≤ (lam ⟨2, by omega⟩ : ℤ) at htail_le
      linarith

end PartitionsAndAlternatingSum

section LastZeroPadding

/-- Add the trailing zero used to place a length-`n` partition in a length-`n+1`
coordinate space. -/
def padZeroLast {n : ℕ} (μ : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  Fin.snoc μ 0

@[simp] theorem padZeroLast_castSucc {n : ℕ} (μ : Fin n → ℕ) (i : Fin n) :
    padZeroLast μ i.castSucc = μ i := by
  simp [padZeroLast]

@[simp] theorem padZeroLast_last {n : ℕ} (μ : Fin n → ℕ) :
    padZeroLast μ (Fin.last n) = 0 := by
  simp [padZeroLast]

theorem padZeroLast_sum {n : ℕ} (μ : Fin n → ℕ) :
    (∑ i : Fin (n + 1), (padZeroLast μ i : ℤ)) =
      ∑ i : Fin n, (μ i : ℤ) := by
  rw [Fin.sum_univ_castSucc]
  simp [padZeroLast]

theorem partAltSum_padZeroLast {n : ℕ} (μ : Fin n → ℕ) :
    partAltSum (padZeroLast μ) = partAltSum μ := by
  unfold partAltSum
  rw [Fin.sum_univ_castSucc]
  simp [padZeroLast]

end LastZeroPadding

section HorizontalStripsAndSoBranching

/-- `λ - μ` is a horizontal strip (interlaced partitions, p. 4). -/
def IsHorizontalStrip {n : ℕ} (lam μ : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, μ i ≤ lam i) ∧
  (∀ i : Fin n, ∀ hi : i.1 + 1 < n, lam ⟨i.1 + 1, hi⟩ ≤ μ i)

/-- Paired-row partition for odd `n` (`λ_{2k} = λ_{2k+1}`, set `E'` in Eq. 4.5). -/
def IsEvenPaired {n : ℕ} (lam : Fin n → ℕ) : Prop :=
  ∀ k : ℕ, ∀ hk : 2 * k + 1 < n, lam ⟨2 * k, by omega⟩ = lam ⟨2 * k + 1, hk⟩

/-- Paired-row partition for even `n` (`λ_0 = p`, `λ_{2k+1} = λ_{2k+2}`, set `O'` in Eq. 4.8). -/
def IsOddPaired {n : ℕ} (p : ℕ) (lam : Fin n → ℕ) : Prop :=
  (∀ h0 : 0 < n, lam ⟨0, h0⟩ = p) ∧
  (∀ k : ℕ, ∀ hk : 2 * k + 2 < n, lam ⟨2 * k + 1, by omega⟩ = lam ⟨2 * k + 2, hk⟩)

/-- Equal-length helper for Eq. (4.7): paired rows in `λ` and a horizontal strip
give the alternating sum of `μ`. The paper's source-length statement, where
`lam` has two more coordinates than `μ`, is `evenPaired_strip_weight_diff_padded`.
-/
theorem evenPaired_strip_weight_diff_evenLen :
    ∀ {m : ℕ} (lam μ : Fin (2 * m) → ℕ),
      IsEvenPaired lam → IsHorizontalStrip lam μ →
      ((∑ i : Fin (2 * m), (lam i : ℤ)) - (∑ i : Fin (2 * m), (μ i : ℤ))) = partAltSum μ
  | 0, _, _, _, _ => by simp [partAltSum]
  | m + 1, lam, μ, hpair, hstrip => by
    let lam' : Fin (2 * m) → ℕ := fun i => lam ⟨i.1 + 2, by omega⟩
    let μ' : Fin (2 * m) → ℕ := fun i => μ ⟨i.1 + 2, by omega⟩
    have hpair' : IsEvenPaired lam' := by
      intro k hk
      dsimp [lam']
      convert hpair (k + 1) (by omega) using 2 <;> ext <;> dsimp <;> omega
    have hstrip' : IsHorizontalStrip lam' μ' := by
      refine ⟨fun i => hstrip.1 ⟨i.1 + 2, by omega⟩, fun i hi => ?_⟩
      dsimp [lam', μ']
      have hi' := hstrip.2 ⟨i.1 + 2, by omega⟩ (by dsimp; omega)
      convert hi' using 2
    have ih := evenPaired_strip_weight_diff_evenLen lam' μ' hpair' hstrip'
    have h01 : lam ⟨0, by omega⟩ = lam ⟨1, by omega⟩ := hpair 0 (by omega)
    have h10 : lam ⟨1, by omega⟩ ≤ μ ⟨0, by omega⟩ := hstrip.2 ⟨0, by omega⟩ (by dsimp; omega)
    have h0le : μ ⟨0, by omega⟩ ≤ lam ⟨0, by omega⟩ := hstrip.1 ⟨0, by omega⟩
    have hμ0 : μ ⟨0, by omega⟩ = lam ⟨0, by omega⟩ := le_antisymm h0le (h01 ▸ h10)
    have hsumLam : (∑ i : Fin (2 * (m + 1)), (lam i : ℤ)) =
        (lam ⟨0, by omega⟩ : ℤ) + (lam ⟨1, by omega⟩ : ℤ) + ∑ i : Fin (2 * m), (lam' i : ℤ) := by
      let f : Fin (2 * m + 2) → ℤ := fun i => (lam ⟨i.1, by omega⟩ : ℤ)
      have heq : (∑ i : Fin (2 * (m + 1)), (lam i : ℤ)) = ∑ i : Fin (2 * m + 2), f i :=
        Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ => rfl
      rw [heq, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [f, Fin.val_zero, Fin.val_succ, lam']
      ring
    have hsumμ : (∑ i : Fin (2 * (m + 1)), (μ i : ℤ)) =
        (μ ⟨0, by omega⟩ : ℤ) + (μ ⟨1, by omega⟩ : ℤ) + ∑ i : Fin (2 * m), (μ' i : ℤ) := by
      let f : Fin (2 * m + 2) → ℤ := fun i => (μ ⟨i.1, by omega⟩ : ℤ)
      have heq : (∑ i : Fin (2 * (m + 1)), (μ i : ℤ)) = ∑ i : Fin (2 * m + 2), f i :=
        Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ => rfl
      rw [heq, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [f, Fin.val_zero, Fin.val_succ, μ']
      ring
    have halt : partAltSum μ =
        (μ ⟨0, by omega⟩ : ℤ) - (μ ⟨1, by omega⟩ : ℤ) + partAltSum μ' := by
      unfold partAltSum
      let f : Fin (2 * m + 2) → ℤ := fun i => (-1 : ℤ) ^ i.1 * (μ ⟨i.1, by omega⟩ : ℤ)
      have heq : (∑ i : Fin (2 * (m + 1)), (-1 : ℤ) ^ i.1 * (μ i : ℤ)) =
          ∑ i : Fin (2 * m + 2), f i :=
        Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ => rfl
      rw [heq, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [f, Fin.val_zero, pow_zero, one_mul, Fin.val_succ, zero_add, pow_one, neg_mul]
      have htail : (∑ i : Fin (2 * m), (-1 : ℤ) ^ (i.1 + 1 + 1) * (μ ⟨i.1 + 1 + 1, by omega⟩ : ℤ)) =
          ∑ i : Fin (2 * m), (-1 : ℤ) ^ i.1 * (μ' i : ℤ) := by
        apply Finset.sum_congr rfl
        intro i _
        have hpow : (-1 : ℤ) ^ (i.1 + 1 + 1) = (-1 : ℤ) ^ i.1 := by
          rw [show i.1 + 1 + 1 = i.1 + 2 by omega, pow_add]; norm_num
        rw [hpow]
      rw [htail]
      ring
    rw [hsumLam, hsumμ, halt, h01, hμ0]
    linarith [ih]

/-- Equal-length helper for Eq. (4.9), with `λ₀ = p` and paired rows
`λ_{2k+1} = λ_{2k+2}`. The paper's source-length statement, with `μ` one
coordinate shorter than `lam`, is `oddPaired_strip_weight_diff_padded`. -/
theorem oddPaired_strip_weight_diff_oddLen {m : ℕ} (p : ℕ)
    (lam μ : Fin (2 * m + 1) → ℕ)
    (hpair : IsOddPaired p lam) (hstrip : IsHorizontalStrip lam μ) :
    ((∑ i : Fin (2 * m + 1), (lam i : ℤ)) - (∑ i : Fin (2 * m + 1), (μ i : ℤ))) =
      (p : ℤ) - partAltSum μ := by
  let lam' : Fin (2 * m) → ℕ := fun i => lam ⟨i.1 + 1, by omega⟩
  let μ' : Fin (2 * m) → ℕ := fun i => μ ⟨i.1 + 1, by omega⟩
  have hpair' : IsEvenPaired lam' := by
    intro k hk
    simpa [lam', Nat.add_assoc] using hpair.2 k (by omega)
  have hstrip' : IsHorizontalStrip lam' μ' := by
    refine ⟨fun i => hstrip.1 ⟨i.1 + 1, by omega⟩, fun i hi => ?_⟩
    dsimp [lam', μ']
    have hi' := hstrip.2 ⟨i.1 + 1, by omega⟩ (by dsimp; omega)
    convert hi' using 2
  have hdiff := evenPaired_strip_weight_diff_evenLen lam' μ' hpair' hstrip'
  have h0 : lam ⟨0, by omega⟩ = p := hpair.1 (by omega)
  have hsumLam : (∑ i : Fin (2 * m + 1), (lam i : ℤ)) =
      (p : ℤ) + ∑ i : Fin (2 * m), (lam' i : ℤ) := by
    rw [Fin.sum_univ_succ, show lam 0 = p from h0]
    rfl
  have hsumμ : (∑ i : Fin (2 * m + 1), (μ i : ℤ)) =
      (μ ⟨0, by omega⟩ : ℤ) + ∑ i : Fin (2 * m), (μ' i : ℤ) := by
    rw [Fin.sum_univ_succ]
    rfl
  have halt : partAltSum μ = (μ ⟨0, by omega⟩ : ℤ) - partAltSum μ' := by
    unfold partAltSum
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
    have h0' : (0 : Fin (2 * m + 1)) = ⟨0, by omega⟩ := rfl
    rw [h0']
    have htail :
        (∑ i : Fin (2 * m), (-1 : ℤ) ^ (i.1 + 1) * (μ i.succ : ℤ)) =
          -∑ i : Fin (2 * m), (-1 : ℤ) ^ i.1 * (μ' i : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hval : (i.succ : Fin (2 * m + 1)) = ⟨i.1 + 1, by omega⟩ := rfl
      rw [hval, pow_succ]
      dsimp [μ']
      ring
    rw [htail]
    ring
  rw [hsumLam, hsumμ, halt]
  linarith [hdiff]

/-- The finite example printed below Eq. (4.6): removing the horizontal strip
from `(7,7,4,4)` leaves `(7,5,4,1)`, with five boxes and alternating sum five. -/
def paperEvenPairedStripLambda : Fin 4 → ℕ := ![7, 7, 4, 4]

def paperEvenPairedStripMu : Fin 4 → ℕ := ![7, 5, 4, 1]

theorem paper_even_paired_strip_example :
    IsEvenPaired paperEvenPairedStripLambda ∧
    IsHorizontalStrip paperEvenPairedStripLambda paperEvenPairedStripMu ∧
    (∑ i : Fin 4, (paperEvenPairedStripLambda i : ℤ)) -
      (∑ i : Fin 4, (paperEvenPairedStripMu i : ℤ)) = 5 ∧
    partAltSum paperEvenPairedStripMu = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl <;> norm_num [paperEvenPairedStripLambda]
  · refine ⟨fun i => ?_, fun i hi => ?_⟩
    · fin_cases i <;> norm_num [paperEvenPairedStripLambda, paperEvenPairedStripMu]
    · fin_cases i
      · norm_num [paperEvenPairedStripLambda, paperEvenPairedStripMu]
      · norm_num [paperEvenPairedStripLambda, paperEvenPairedStripMu]
      · norm_num [paperEvenPairedStripLambda, paperEvenPairedStripMu]
      · dsimp at hi; omega
  · simp [Fin.sum_univ_four, paperEvenPairedStripLambda, paperEvenPairedStripMu]
  · simp [partAltSum, Fin.sum_univ_four, paperEvenPairedStripMu]

end HorizontalStripsAndSoBranching

section ParafermionAndParabosonParitySpectrum

/-- Parafermion parity eigenvalue in `W±(p)` of `so(2n+2)` (Eq. 4.10–4.11):
    `±(-1)^n (p - 2|μ|_a)`. -/
def parafermionParityEig (plusSheet : Bool) (n p : ℕ) (μ : Fin n → ℕ) : ℤ :=
  (if plusSheet then 1 else -1) * (-1 : ℤ) ^ n * ((p : ℤ) - 2 * partAltSum μ)

theorem parafermionParityEig_sheet_neg (n p : ℕ) (μ : Fin n → ℕ) :
    parafermionParityEig false n p μ = -parafermionParityEig true n p μ := by
  unfold parafermionParityEig
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

theorem parafermionParityEig_abs_le (plusSheet : Bool) (n p : ℕ) (μ : Fin n → ℕ)
    (hanti : Antitone μ) (hbound : ∀ i : Fin n, μ i ≤ p) :
    |parafermionParityEig plusSheet n p μ| ≤ p := by
  unfold parafermionParityEig
  have hb := partAltSum_bounds_of_antitone μ hanti
  have halt_nonneg : 0 ≤ partAltSum μ := hb.1
  have halt_le : partAltSum μ ≤ p := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [partAltSum]
    · exact le_trans (hb.2 hn) (Int.ofNat_le.mpr (hbound ⟨0, hn⟩))
  have hdiff : |((p : ℤ) - 2 * partAltSum μ)| ≤ p := by
    rw [abs_le]
    constructor <;> linarith
  have hsign : |(if plusSheet then (1 : ℤ) else -1) * (-1 : ℤ) ^ n| = 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    cases plusSheet <;> simp
  rw [abs_mul, hsign, one_mul]
  exact hdiff

/-- Paraboson parity eigenvalue in `V±(p)` of `osp(2|2n)` (Eq. 6.2):
    `±(p - 2|μ'|_a) = ±(p - 2 * oddPartsCount μ)`. -/
def parabosonParityEig (plusSheet : Bool) (p : ℕ) {n : ℕ} (μ : Fin n → ℕ) : ℤ :=
  (if plusSheet then 1 else -1) * ((p : ℤ) - 2 * (oddPartsCount μ : ℤ))

/-- **Stoilova–Van der Jeugt (2026) Eq. (6.5):**
In `V+(p)`, `p - 2|μ'|_a = p - n + ∑_{i=0}^{n-1} (-1)^{μ_i}`. -/
theorem parabosonParityEig_eq_alt_pow (p : ℕ) {n : ℕ} (μ : Fin n → ℕ) :
    parabosonParityEig true p μ =
      (p : ℤ) - (n : ℤ) + ∑ i : Fin n, (-1 : ℤ) ^ (μ i) := by
  unfold parabosonParityEig
  simp only [↓reduceIte, one_mul]
  have h := two_mul_oddPartsCount_eq μ
  linarith

/-- Spectrum bounds for `V+(p)` (p. 10): `p - 2n ≤ P ≤ p`, and when `p ≤ n` with
    `#{i | μ i ≠ 0} ≤ p`, `-p ≤ P ≤ p`. -/
theorem parabosonParityEig_bounds (p : ℕ) {n : ℕ} (μ : Fin n → ℕ) :
    (p : ℤ) - 2 * (n : ℤ) ≤ parabosonParityEig true p μ ∧
    parabosonParityEig true p μ ≤ p := by
  unfold parabosonParityEig oddPartsCount
  simp only [↓reduceIte, one_mul]
  have hle : (Finset.univ.filter (fun i : Fin n => Odd (μ i))).card ≤ n := by
    calc (Finset.univ.filter (fun i : Fin n => Odd (μ i))).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := Finset.card_fin n
  have hleZ : ((Finset.univ.filter (fun i : Fin n => Odd (μ i))).card : ℤ) ≤ n :=
    Int.ofNat_le.mpr hle
  constructor <;> linarith

theorem parabosonParityEig_bounds_of_len_le (p : ℕ) {n : ℕ} (μ : Fin n → ℕ)
    (hlen : (Finset.univ.filter (fun i : Fin n => μ i ≠ 0)).card ≤ p) :
    -(p : ℤ) ≤ parabosonParityEig true p μ ∧ parabosonParityEig true p μ ≤ p := by
  unfold parabosonParityEig oddPartsCount
  simp only [↓reduceIte, one_mul]
  have hsub : Finset.univ.filter (fun i : Fin n => Odd (μ i)) ⊆
      Finset.univ.filter (fun i : Fin n => μ i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro h0
    rw [h0] at hi
    exact absurd hi (by decide)
  have hle : (Finset.univ.filter (fun i : Fin n => Odd (μ i))).card ≤ p :=
    le_trans (Finset.card_le_card hsub) hlen
  have hleZ : ((Finset.univ.filter (fun i : Fin n => Odd (μ i))).card : ℤ) ≤ p :=
    Int.ofNat_le.mpr hle
  constructor <;> linarith

/-- Concrete `n = 3` (3D paraboson oscillator, p. 11) parity eigenvalue witnesses. -/
theorem paraboson_3d_oscillator_witnesses :
    parabosonParityEig true 1 (![0, 0, 0]) = 1 ∧
    parabosonParityEig true 1 (![1, 0, 0]) = -1 ∧
    parabosonParityEig true 1 (![2, 0, 0]) = 1 ∧
    parabosonParityEig true 2 (![1, 1, 0]) = -2 ∧
    parabosonParityEig true 3 (![1, 1, 1]) = -3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [parabosonParityEig_eq_alt_pow]; norm_num [Fin.sum_univ_three])

end ParafermionAndParabosonParitySpectrum

section SourceFormulaAndDiagramEncodings

/-! Finite diagram and formula encodings taken from the paper. These definitions
do not assert representation-theoretic character identities; the Schur
branching law below is an explicit proposition whose proof remains separate. -/

/-- Row-length vector for the example `λ = (3,2,2,1,0)` in Eq. (2.1). -/
def paperPartition221 : Fin 5 → ℕ := ![3, 2, 2, 1, 0]

/-- Mathlib Young diagram for the positive rows of the example in (2.1). -/
def paperYoungDiagram221 : YoungDiagram :=
  YoungDiagram.ofRowLens [3, 2, 2, 1] (by decide)

theorem paperYoungDiagram221_rows :
    paperYoungDiagram221.rowLens = [3, 2, 2, 1] := by
  unfold paperYoungDiagram221
  apply YoungDiagram.rowLens_ofRowLens_eq_self
  intro x hx
  simp at hx
  omega

theorem paperYoungDiagram221_size : paperYoungDiagram221.card = 8 := by
  rw [← YoungDiagram.sum_rowLens_eq_card, paperYoungDiagram221_rows]
  rfl

theorem paperYoungDiagram221_transpose_involutive :
    paperYoungDiagram221.transpose.transpose = paperYoungDiagram221 :=
  YoungDiagram.transpose_transpose _

/-- Conjugate row lengths in Eq. (2.2), padded with two zeros. -/
def paperConjugate221 : Fin 5 → ℕ := fun i =>
  (Finset.univ.filter (fun j : Fin 5 => i.1 < paperPartition221 j)).card

theorem paperConjugate221_parts : paperConjugate221 = ![4, 3, 1, 0, 0] := by
  funext i
  fin_cases i <;> rfl

theorem paperPartition221_alternating_sum : partAltSum paperPartition221 = 2 := by
  simp [partAltSum, Fin.sum_univ_five, paperPartition221]

/-- The numerator alternant in Schur's determinant formula (Eq. (2.7)), with
zero-based indices corresponding to the paper's exponent `λ_j + n - j`. -/
def schurAlternantNumerator {R : Type*} [CommRing R] {n : ℕ}
    (lam : Fin n → ℕ) (x : Fin n → R) : R :=
  Matrix.det (fun i j => x i ^ (lam j + (n - (j.1 + 1))))

/-- Vandermonde denominator in Eq. (2.7). -/
def schurAlternantDenominator {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) : R :=
  Matrix.det (fun i j => x i ^ (n - (j.1 + 1)))

/-- Schur's alternant quotient, evaluated in a field. -/
def schurAlternant {R : Type*} [Field R] {n : ℕ}
    (lam : Fin n → ℕ) (x : Fin n → R) : R :=
  schurAlternantNumerator lam x / schurAlternantDenominator x

theorem schurAlternant_mul_denominator {R : Type*} [Field R] {n : ℕ}
    (lam : Fin n → ℕ) (x : Fin n → R)
    (hden : schurAlternantDenominator x ≠ 0) :
    schurAlternant lam x * schurAlternantDenominator x = schurAlternantNumerator lam x := by
  exact div_mul_cancel₀ _ hden

/-- Interlacing form of the horizontal-strip condition for partitions of lengths
`n+1` and `n`: `lam₀ ≥ μ₀ ≥ lam₁ ≥ μ₁ ≥ … ≥ μₙ₋₁ ≥ lamₙ`. -/
def IsHorizontalStripNext {n : ℕ} (lam : Fin (n + 1) → ℕ) (μ : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, μ i ≤ lam i.castSucc) ∧
  (∀ i : Fin n, lam i.succ ≤ μ i)

/-- A source-sized horizontal strip remains a same-sized horizontal strip after
padding its shorter partition by a trailing zero. -/
theorem isHorizontalStripNext_padZeroLast {n : ℕ}
    (lam : Fin (n + 1) → ℕ) (μ : Fin n → ℕ)
    (h : IsHorizontalStripNext lam μ) : IsHorizontalStrip lam (padZeroLast μ) := by
  refine ⟨?_, ?_⟩
  · intro i
    cases i using Fin.lastCases with
    | cast j => simpa [padZeroLast] using h.1 j
    | last => simp [padZeroLast]
  · intro i hi
    cases i using Fin.lastCases with
    | cast j =>
        have hidx : (⟨(Fin.castSucc j).val + 1, hi⟩ : Fin (n + 1)) = j.succ := by
          apply Fin.ext
          rfl
        rw [hidx]
        simpa [padZeroLast] using h.2 j
    | last => dsimp [Fin.last] at hi; omega

/-- Finite set of all vectors bounded coordinatewise by the first `n` parts of
`lam`; it supplies a finite ambient set for Eq. (4.6). -/
noncomputable def boundedSubvectors {n : ℕ} (lam : Fin (n + 1) → ℕ) :
    Finset (Fin n → ℕ) := by
  classical
  exact Finset.univ.image
    (fun v : ∀ i : Fin n, Fin (lam i.castSucc + 1) => fun i => (v i).val)

/-- Source-sized form of Eq. (4.7), with `μ : Fin (2*m+1)` padded by a final
zero to match the even length of `lam`. -/
theorem evenPaired_strip_weight_diff_padded {m : ℕ}
    (lam : Fin (2 * m + 2) → ℕ) (μ : Fin (2 * m + 1) → ℕ)
    (hpair : IsEvenPaired lam) (hstrip : IsHorizontalStripNext lam μ) :
    ((∑ i : Fin (2 * m + 2), (lam i : ℤ)) -
      (∑ i : Fin (2 * m + 1), (μ i : ℤ))) = partAltSum μ := by
  have hstrip' : IsHorizontalStrip lam (padZeroLast μ) :=
    isHorizontalStripNext_padZeroLast lam μ hstrip
  have hmain := evenPaired_strip_weight_diff_evenLen (m := m + 1) lam (padZeroLast μ) hpair hstrip'
  rw [← padZeroLast_sum μ, ← partAltSum_padZeroLast μ]
  exact hmain

/-- Source-sized form of Eq. (4.9), with `μ : Fin (2*m)` padded by a final
zero to match the odd length of `lam`. -/
theorem oddPaired_strip_weight_diff_padded {m : ℕ} (p : ℕ)
    (lam : Fin (2 * m + 1) → ℕ) (μ : Fin (2 * m) → ℕ)
    (hpair : IsOddPaired p lam) (hstrip : IsHorizontalStripNext lam μ) :
    ((∑ i : Fin (2 * m + 1), (lam i : ℤ)) -
      (∑ i : Fin (2 * m), (μ i : ℤ))) = (p : ℤ) - partAltSum μ := by
  have hstrip' : IsHorizontalStrip lam (padZeroLast μ) :=
    isHorizontalStripNext_padZeroLast lam μ hstrip
  have hmain := oddPaired_strip_weight_diff_oddLen p lam (padZeroLast μ) hpair hstrip'
  rw [← padZeroLast_sum μ, ← partAltSum_padZeroLast μ]
  exact hmain

open scoped Classical in
/-- Exact Schur-alternant version of the branching identity (Eq. (4.6)),
including the nonzero-denominator hypotheses needed to interpret each quotient.
This proposition is a formal target; this module does not prove it. -/
def SchurAlternantBranchingLaw {R : Type*} [Field R] : Prop :=
  ∀ {n : ℕ} (lam : Fin (n + 1) → ℕ) (x : Fin (n + 1) → R), Antitone lam →
    schurAlternantDenominator x ≠ 0 →
    schurAlternantDenominator (fun i => x i.castSucc) ≠ 0 →
    schurAlternant lam x =
      ∑ μ ∈ (boundedSubvectors lam).filter (fun μ => IsHorizontalStripNext lam μ),
        schurAlternant μ (fun i => x i.castSucc) *
          x (Fin.last n) ^ ((∑ i : Fin (n + 1), lam i) - (∑ i : Fin n, μ i))

/-- A finite triangular interlacing array with `n+1` rows numbered `0` to `n`;
row `r` has `r` entries, so the top row has length `n`. `interlaces` is the
adjacent-row betweenness condition for a type-A Gelfand–Zetlin pattern. -/
structure GZPattern (n : ℕ) where
  row : ∀ r : Fin (n + 1), Fin r.1 → ℕ
  row_antitone : ∀ r, Antitone (row r)
  interlaces : ∀ (r : Fin n) (i : Fin r.1),
    row r.succ i.castSucc ≥ row r.castSucc i ∧
    row r.castSucc i ≥ row r.succ i.succ

def GZPattern.topRow {n : ℕ} (P : GZPattern n) : Fin n → ℕ :=
  P.row (Fin.last n)

/-- The paraboson GZ restriction `ℓ(μ) ≤ p` from §6. -/
def GZPattern.topLength {n : ℕ} (P : GZPattern n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => P.topRow i ≠ 0)).card

def GZPattern.ParabosonBound {n : ℕ} (P : GZPattern n) (p : ℕ) : Prop :=
  P.topLength ≤ p

/-- The parafermion highest-row bound from §4: every top-row part is at most
the order `p`. -/
def GZPattern.ParafermionBound {n : ℕ} (P : GZPattern n) (p : ℕ) : Prop :=
  ∀ i, P.topRow i ≤ p

/-- Type-D graph relation for the `D_(n+1)` branching diagrams in §4, for
`n ≥ 3`. The two fork nodes attach to the terminal spine node. -/
def typeDEdges {n : ℕ} (_hn : 3 ≤ n) (i j : Fin (n + 1)) : Prop :=
  ((i.1 + 1 = j.1 ∧ i.1 + 1 < n - 1) ∨
    (j.1 + 1 = i.1 ∧ j.1 + 1 < n - 1)) ∨
  ((i.1 = n - 2 ∧ (j.1 = n - 1 ∨ j.1 = n)) ∨
    (j.1 = n - 2 ∧ (i.1 = n - 1 ∨ i.1 = n)))

/-- Type-B chain relation for the `so(2n+1)` diagram in §4. -/
def typeBEdges {n : ℕ} (i j : Fin n) : Prop :=
  i.1 + 1 = j.1 ∨ j.1 + 1 = i.1

def typeDPlusLabel {n : ℕ} (p : ℕ) (i : Fin (n + 1)) : ℕ :=
  if i.1 = n then p else 0

def typeDMinusLabel {n : ℕ} (p : ℕ) (i : Fin (n + 1)) : ℕ :=
  if i.1 = n - 1 then p else 0

def typeBHighestWeightLabel {n : ℕ} (p : ℕ) (i : Fin n) : ℕ :=
  if i.1 = n - 1 then p else 0

/-- Simple-root vectors for the two orthosymplectic diagrams in §6. -/
def osp2SimpleRoot (n : ℕ) (r : Fin (n + 1)) : Fin (n + 1) → ℤ :=
  fun i =>
    if r.1 < n then
      if i.1 = r.1 then 1 else if i.1 = r.1 + 1 then -1 else 0
    else if i.1 = n then 2 else 0

def osp1SimpleRoot (n : ℕ) (r : Fin n) : Fin n → ℤ :=
  fun i =>
    if r.1 + 1 < n then
      if i.1 = r.1 then 1 else if i.1 = r.1 + 1 then -1 else 0
    else if i.1 + 1 = n then 1 else 0

end SourceFormulaAndDiagramEncodings

section FockLabelsAndOperatorPresentations

/-- Fermion occupation number and parity from (3.2)–(3.3). A Boolean vector is
the finite occupation label `θᵢ ∈ {0,1}`. -/
def fermionOccupationNumber {n : ℕ} (θ : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if θ i then 1 else 0

def fermionOccupationParity {n : ℕ} (θ : Fin n → Bool) : ℤ :=
  (-1 : ℤ) ^ fermionOccupationNumber θ

/-- Boson occupation number and parity from (5.2)–(5.3). -/
def bosonOccupationNumber {n : ℕ} (μ : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, μ i

def bosonOccupationParity {n : ℕ} (μ : Fin n → ℕ) : ℤ :=
  (-1 : ℤ) ^ bosonOccupationNumber μ

private theorem int_neg_one_pow_sq (k : ℕ) : ((-1 : ℤ) ^ k) ^ 2 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : ((-1 : ℤ) ^ (k + 1)) ^ 2 = (((-1 : ℤ) ^ k) * (-1)) ^ 2 := by
      rw [pow_succ (-1 : ℤ) k]
    rw [h1, mul_pow, ih]
    norm_num

theorem fermionOccupationParity_sq {n : ℕ} (θ : Fin n → Bool) :
    fermionOccupationParity θ ^ 2 = 1 := by
  exact int_neg_one_pow_sq _

theorem bosonOccupationParity_sq {n : ℕ} (μ : Fin n → ℕ) :
    bosonOccupationParity μ ^ 2 = 1 := by
  exact int_neg_one_pow_sq _

/-- Creation/annihilation sign used in Eqs. (3.5) and (5.5). -/
inductive ModeSign where
  | plus
  | minus
  deriving DecidableEq

instance : Fintype ModeSign where
  elems := {.plus, .minus}
  complete := by rintro (_ | _) <;> simp

def ModeSign.toInt : ModeSign → ℤ
  | .plus => 1
  | .minus => -1

def ModeSign.absDiff (ε η : ModeSign) : ℕ :=
  Int.natAbs (ε.toInt - η.toInt)

def commutator {A : Type*} [Ring A] (x y : A) : A := x * y - y * x

def anticommutator {A : Type*} [Ring A] (x y : A) : A := x * y + y * x

/-- Canonical anticommutation relations (3.1) on a noncommutative ring carrier. -/
def CAR {A : Type*} [Ring A] {n : ℕ}
    (create annihilate : Fin n → A) : Prop :=
  (∀ i j, anticommutator (create i) (create j) = 0) ∧
  (∀ i j, anticommutator (annihilate i) (annihilate j) = 0) ∧
  (∀ i j, anticommutator (annihilate i) (create j) = if i = j then 1 else 0)

/-- Canonical commutation relations (5.1) on a noncommutative ring carrier. -/
def CCR {A : Type*} [Ring A] {n : ℕ}
    (create annihilate : Fin n → A) : Prop :=
  (∀ i j, commutator (create i) (create j) = 0) ∧
  (∀ i j, commutator (annihilate i) (annihilate j) = 0) ∧
  (∀ i j, commutator (annihilate i) (create j) = if i = j then 1 else 0)

/-- Quadratic parity relations (3.4) and (5.4). This is a relation predicate,
not a construction of a parity operator. -/
def ParityQuadraticRelations {A : Type*} [Ring A] {n : ℕ}
    (P : A) (create annihilate : Fin n → A) : Prop :=
  anticommutator P P = 2 ∧
  (∀ i, anticommutator P (create i) = 0) ∧
  (∀ i, anticommutator P (annihilate i) = 0)

def signedModeDifference {A : Type*} [Ring A] (ε η : ModeSign) : A :=
  ((ε.toInt - η.toInt : ℤ) : A)

def absoluteModeDifference {A : Type*} [Ring A] (ε η : ModeSign) : A :=
  (ModeSign.absDiff ε η : A)

/-- Parafermion triple relations (3.5)–(3.7), as exact conditional identities
for arbitrary operators in a ring. They do not assert existence of a
representation or identify the presented algebra. -/
def ParafermionTripleRelations {A : Type*} [Ring A] {n : ℕ}
    (a : ModeSign → Fin n → A) (P : A) : Prop :=
  (∀ i j k ξ η ε,
    commutator (commutator (a ξ i) (a η j)) (a ε k) =
      (if j = k then absoluteModeDifference ε η * a ξ i else 0) -
      (if i = k then absoluteModeDifference ε ξ * a η j else 0)) ∧
  (∀ j ξ, commutator (commutator P (a ξ j)) P = (-4 : A) * a ξ j) ∧
  (∀ i k ξ ε,
    commutator (commutator (a ξ i) P) (a ε k) =
      if i = k then -(absoluteModeDifference ε ξ * P) else 0)

/-- Paraboson triple relations (5.5)–(5.7), as exact conditional identities
for arbitrary operators in a ring. -/
def ParabosonTripleRelations {A : Type*} [Ring A] {n : ℕ}
    (a : ModeSign → Fin n → A) (P : A) : Prop :=
  (∀ i j k ξ η ε,
    commutator (anticommutator (a ξ i) (a η j)) (a ε k) =
      (if j = k then signedModeDifference ε η * a ξ i else 0) +
      (if i = k then signedModeDifference ε ξ * a η j else 0)) ∧
  (∀ j ξ, commutator (commutator P (a ξ j)) P = (-4 : A) * a ξ j) ∧
  (∀ i k ξ ε,
    anticommutator (commutator (a ξ i) P) (a ε k) =
      if i = k then -(signedModeDifference ε ξ * P) else 0)

end FockLabelsAndOperatorPresentations

section MatrixDiagramData

/-- Indexing of the four blocks `n,n,1,1` in (3.8)–(3.12). -/
abbrev SoMatrixIndex (n : ℕ) := Fin n ⊕ (Fin n ⊕ (Fin 1 ⊕ Fin 1))

def oneByOne (c : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => c

def columnBlock {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  fun i _ => x i

def rowBlock {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin 1) (Fin n) ℝ :=
  fun _ i => x i

private def matFromRows {m₁ m₂ n : Type*} {R : Type*}
    (A : Matrix m₁ n R) (B : Matrix m₂ n R) : Matrix (m₁ ⊕ m₂) n R :=
  Matrix.of (Sum.elim A B)

private def matFromCols {m n₁ n₂ : Type*} {R : Type*}
    (A : Matrix m n₁ R) (B : Matrix m n₂ R) : Matrix m (n₁ ⊕ n₂) R :=
  Matrix.of (fun i => Sum.elim (A i) (B i))

/-- Symmetric bilinear form `B` in Eq. (3.8). -/
def soBilinearForm {n : ℕ} :
    Matrix (SoMatrixIndex n) (SoMatrixIndex n) ℝ :=
  Matrix.fromBlocks
    (0 : Matrix (Fin n) (Fin n) ℝ)
    (matFromCols (1 : Matrix (Fin n) (Fin n) ℝ)
      (0 : Matrix (Fin n) (Fin 1 ⊕ Fin 1) ℝ))
    (matFromRows (1 : Matrix (Fin n) (Fin n) ℝ)
      (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin n) ℝ))
    (Matrix.fromBlocks
      (0 : Matrix (Fin n) (Fin n) ℝ)
      (0 : Matrix (Fin n) (Fin 1 ⊕ Fin 1) ℝ)
      (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin n) ℝ)
      (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (0 : Matrix (Fin 1) (Fin 1) ℝ)))

/-- Orthogonal Lie-algebra equation (3.9) for the form (3.8). -/
def soLieEquation {n : ℕ} (X : Matrix (SoMatrixIndex n) (SoMatrixIndex n) ℝ) : Prop :=
  X.transpose * soBilinearForm + soBilinearForm * X = 0

/-- Matrix unit used in the Cartan and generator formulas (3.11)–(3.12) and
(5.9)–(5.10). -/
def matrixUnit {α : Type*} [DecidableEq α] (i j : α) : Matrix α α ℝ :=
  fun r c => if r = i ∧ c = j then 1 else 0

def soIndexFirst {n : ℕ} (i : Fin n) : SoMatrixIndex n := Sum.inl i
def soIndexSecond {n : ℕ} (i : Fin n) : SoMatrixIndex n := Sum.inr (Sum.inl i)
def soIndexThird {n : ℕ} : SoMatrixIndex n := Sum.inr (Sum.inr (Sum.inl 0))
def soIndexFourth {n : ℕ} : SoMatrixIndex n := Sum.inr (Sum.inr (Sum.inr 0))

/-- Cartan generators (3.11) and the displayed parafermion matrices (3.12). -/
def soCartan {n : ℕ} (i : Fin n) : Matrix (SoMatrixIndex n) (SoMatrixIndex n) ℝ :=
  matrixUnit (soIndexFirst i) (soIndexFirst i) -
    matrixUnit (soIndexSecond i) (soIndexSecond i)

def soCartanLast {n : ℕ} : Matrix (SoMatrixIndex n) (SoMatrixIndex n) ℝ :=
  matrixUnit (soIndexThird (n := n)) (soIndexThird (n := n)) -
    matrixUnit (soIndexFourth (n := n)) (soIndexFourth (n := n))

def soCreate {n : ℕ} (i : Fin n) : Matrix (SoMatrixIndex n) (SoMatrixIndex n) ℝ :=
  matrixUnit (soIndexFirst i) (soIndexThird (n := n)) -
    matrixUnit (soIndexFourth (n := n)) (soIndexSecond i) +
    matrixUnit (soIndexFirst i) (soIndexFourth (n := n)) -
    matrixUnit (soIndexThird (n := n)) (soIndexSecond i)

def soAnnihilate {n : ℕ} (i : Fin n) : Matrix (SoMatrixIndex n) (SoMatrixIndex n) ℝ :=
  matrixUnit (soIndexThird (n := n)) (soIndexFirst i) -
    matrixUnit (soIndexSecond i) (soIndexFourth (n := n)) +
    matrixUnit (soIndexFourth (n := n)) (soIndexFirst i) -
    matrixUnit (soIndexSecond i) (soIndexThird (n := n))

def soParityMatrix {n : ℕ} : Matrix (SoMatrixIndex n) (SoMatrixIndex n) ℝ :=
  (2 : ℝ) • soCartanLast

theorem soParityMatrix_eq_two_cartanLast {n : ℕ} :
    soParityMatrix (n := n) = (2 : ℝ) • soCartanLast := rfl

/-- Block data for the general matrix in Eq. (3.10). -/
structure SoMatrixBlocks (n : ℕ) where
  a : Matrix (Fin n) (Fin n) ℝ
  b : Matrix (Fin n) (Fin n) ℝ
  d : Matrix (Fin n) (Fin n) ℝ
  x : Fin n → ℝ
  y : Fin n → ℝ
  x' : Fin n → ℝ
  y' : Fin n → ℝ
  f : ℝ
  b_skew : b.transpose = -b
  d_skew : d.transpose = -d

/-- The displayed block matrix (3.10), with every row/column block typed. -/
def SoMatrixBlocks.toMatrix {n : ℕ} (S : SoMatrixBlocks n) :
    Matrix (SoMatrixIndex n) (SoMatrixIndex n) ℝ :=
  Matrix.fromBlocks
    S.a
    (matFromCols S.b
      (matFromCols (columnBlock S.x) (columnBlock S.y)))
    (matFromRows S.d
      (matFromRows (rowBlock (-S.y')) (rowBlock (-S.x'))))
    (Matrix.fromBlocks
      (-S.a.transpose)
      (matFromCols (columnBlock S.x') (columnBlock S.y'))
      (matFromRows (rowBlock (-S.y)) (rowBlock (-S.x)))
      (Matrix.fromBlocks (oneByOne S.f) (0 : Matrix (Fin 1) (Fin 1) ℝ)
        (0 : Matrix (Fin 1) (Fin 1) ℝ) (oneByOne (-S.f))))

/-- Indexing of the four blocks `1,1,n,n` in (5.8)–(5.10). -/
abbrev OspMatrixIndex (n : ℕ) := Fin 1 ⊕ (Fin 1 ⊕ (Fin n ⊕ Fin n))

def ospIndexFirst {n : ℕ} : OspMatrixIndex n := Sum.inl 0
def ospIndexSecond {n : ℕ} : OspMatrixIndex n := Sum.inr (Sum.inl 0)
def ospIndexThird {n : ℕ} (i : Fin n) : OspMatrixIndex n := Sum.inr (Sum.inr (Sum.inl i))
def ospIndexFourth {n : ℕ} (i : Fin n) : OspMatrixIndex n := Sum.inr (Sum.inr (Sum.inr i))

/-- Block data for the general `osp(2|2n)` matrix in Eq. (5.8). -/
structure OspMatrixBlocks (n : ℕ) where
  f : ℝ
  x : Fin n → ℝ
  y : Fin n → ℝ
  x' : Fin n → ℝ
  y' : Fin n → ℝ
  a : Matrix (Fin n) (Fin n) ℝ
  b : Matrix (Fin n) (Fin n) ℝ
  c : Matrix (Fin n) (Fin n) ℝ
  b_symm : b.transpose = b
  c_symm : c.transpose = c

/-- The displayed supermatrix block layout (5.8). The matrix type records the
coordinates; it does not by itself prove a Lie-superalgebra representation. -/
def OspMatrixBlocks.toMatrix {n : ℕ} (S : OspMatrixBlocks n) :
    Matrix (OspMatrixIndex n) (OspMatrixIndex n) ℝ :=
  Matrix.fromBlocks
    (oneByOne S.f)
    (matFromCols (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (matFromCols (rowBlock S.x) (rowBlock S.x')))
    (matFromRows (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (matFromRows (columnBlock S.y') (columnBlock (-S.y))))
    (Matrix.fromBlocks
      (oneByOne (-S.f))
      (matFromCols (rowBlock S.y) (rowBlock S.y'))
      (matFromRows (columnBlock S.x) (columnBlock (-S.x)))
      (Matrix.fromBlocks S.a S.b S.c (-S.a.transpose)))

/-- Cartan matrices (5.9), generators and parity matrix (5.10). -/
def ospCartan0 {n : ℕ} : Matrix (OspMatrixIndex n) (OspMatrixIndex n) ℝ :=
  matrixUnit (ospIndexFirst (n := n)) (ospIndexFirst (n := n)) -
    matrixUnit (ospIndexSecond (n := n)) (ospIndexSecond (n := n))

def ospCartan {n : ℕ} (i : Fin n) : Matrix (OspMatrixIndex n) (OspMatrixIndex n) ℝ :=
  matrixUnit (ospIndexThird i) (ospIndexThird i) -
    matrixUnit (ospIndexFourth i) (ospIndexFourth i)

def ospCreate {n : ℕ} (i : Fin n) : Matrix (OspMatrixIndex n) (OspMatrixIndex n) ℝ :=
  -matrixUnit (ospIndexFirst (n := n)) (ospIndexFourth i) -
    matrixUnit (ospIndexThird i) (ospIndexSecond (n := n)) +
    matrixUnit (ospIndexSecond (n := n)) (ospIndexFourth i) +
    matrixUnit (ospIndexThird i) (ospIndexFirst (n := n))

def ospAnnihilate {n : ℕ} (i : Fin n) : Matrix (OspMatrixIndex n) (OspMatrixIndex n) ℝ :=
  matrixUnit (ospIndexFourth i) (ospIndexFirst (n := n)) -
    matrixUnit (ospIndexSecond (n := n)) (ospIndexThird i) -
    matrixUnit (ospIndexFourth i) (ospIndexSecond (n := n)) +
    matrixUnit (ospIndexFirst (n := n)) (ospIndexThird i)

def ospParityMatrix {n : ℕ} : Matrix (OspMatrixIndex n) (OspMatrixIndex n) ℝ :=
  (2 : ℝ) • ospCartan0

end MatrixDiagramData

end InfoGeometry.Superalgebra.Stoilova2026ParityCharacterSpectrumBridge

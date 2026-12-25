/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

set_option autoImplicit false

namespace InfoGeometry.PureMath.Osp132Pin55EmbeddingBridge

open scoped Matrix

def etaWitt10 : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j =>
    if i.val + 5 = j.val ∨ j.val + 5 = i.val then 1 else 0

def paraK10 : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j =>
    if i = j then (if i.val < 5 then 1 else -1) else 0

noncomputable def projPlus10 : Matrix (Fin 10) (Fin 10) ℝ :=
  (1 / 2 : ℝ) • (1 + paraK10)

noncomputable def projMinus10 : Matrix (Fin 10) (Fin 10) ℝ :=
  (1 / 2 : ℝ) • (1 - paraK10)

theorem eta_witt10_symm_inv :
    etaWitt10.transpose = etaWitt10 ∧ etaWitt10 * etaWitt10 = 1 := by
  constructor
  · ext i j; simp only [etaWitt10, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : j.val + 5 = i.val ∨ i.val + 5 = j.val
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  · ext i j
    rw [Matrix.mul_apply]
    have hsum : (∑ k : Fin 10, etaWitt10 i k * etaWitt10 k j) =
        if i = j then 1 else 0 := by
      fin_cases i <;> fin_cases j <;>
        norm_num [etaWitt10, Fin.sum_univ_succ]
    simpa [Matrix.one_apply] using hsum

theorem para_k10_sq : paraK10 * paraK10 = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [paraK10, Matrix.one_apply, Fin.sum_univ_succ]

theorem para_k10_anti_metric :
    paraK10.transpose * etaWitt10 * paraK10 = -etaWitt10 := by
  ext i j
  have hk_sym : ∀ a b : Fin 10, paraK10 b a = paraK10 a b := by
    intro a b
    simp only [paraK10, Matrix.of_apply]
    by_cases h : b = a
    · subst h; simp
    · have h' : a ≠ b := fun e => h e.symm
      simp [h, h']
  have h1 : (paraK10.transpose * etaWitt10) i j = paraK10 i i * etaWitt10 i j := by
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · simp [Matrix.transpose_apply]
    · intro k _ hk
      simp [Matrix.transpose_apply, paraK10, hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h2 : (paraK10.transpose * etaWitt10 * paraK10) i j =
      (paraK10.transpose * etaWitt10) i j * paraK10 j j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · intro k _ hk; simp [paraK10, hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [Matrix.neg_apply, h2, h1]
  simp only [etaWitt10, paraK10, Matrix.of_apply, ↓reduceIte]
  by_cases h : i.val + 5 = j.val ∨ j.val + 5 = i.val
  · rw [if_pos h]
    by_cases hi : i.val < 5
    · have hj : ¬ j.val < 5 := by omega
      simp [hi, hj]
    · have hj : j.val < 5 := by omega
      simp [hi, hj]
  · rw [if_neg h]; ring

theorem proj10_both_isotropic :
    projPlus10.transpose * etaWitt10 * projPlus10 = 0 ∧
    projMinus10.transpose * etaWitt10 * projMinus10 = 0 := by
  have hk_sym : paraK10.transpose = paraK10 := by
    ext i j
    simp only [paraK10, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := fun e => h e.symm
      simp [h, h']
  have hanti := para_k10_anti_metric
  rw [hk_sym] at hanti
  have hsum0 : etaWitt10 * paraK10 + paraK10 * etaWitt10 = 0 := by
    have hkp := congrArg (fun M => M * paraK10) hanti
    have hsq := para_k10_sq
    simp only [Matrix.mul_assoc, hsq, Matrix.mul_one, Matrix.neg_mul] at hkp
    rw [hkp]
    abel
  have h1 : (1 + paraK10) * etaWitt10 * (1 + paraK10) = 0 := by
    calc (1 + paraK10) * etaWitt10 * (1 + paraK10)
        = (etaWitt10 + paraK10 * etaWitt10) * (1 + paraK10) := by
            rw [Matrix.add_mul, Matrix.one_mul]
      _ = etaWitt10 + etaWitt10 * paraK10 + (paraK10 * etaWitt10 + paraK10 * etaWitt10 * paraK10) := by
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.mul_one]
      _ = etaWitt10 + etaWitt10 * paraK10 + (paraK10 * etaWitt10 + (-etaWitt10)) := by
            rw [hanti]
      _ = etaWitt10 * paraK10 + paraK10 * etaWitt10 := by abel
      _ = 0 := hsum0
  have h2 : (1 - paraK10) * etaWitt10 * (1 - paraK10) = 0 := by
    calc (1 - paraK10) * etaWitt10 * (1 - paraK10)
        = (etaWitt10 - paraK10 * etaWitt10) * (1 - paraK10) := by
            rw [Matrix.sub_mul, Matrix.one_mul]
      _ = (etaWitt10 - etaWitt10 * paraK10) - (paraK10 * etaWitt10 - paraK10 * etaWitt10 * paraK10) := by
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_one]
      _ = (etaWitt10 - etaWitt10 * paraK10) - (paraK10 * etaWitt10 - (-etaWitt10)) := by
            rw [hanti]
      _ = -(etaWitt10 * paraK10 + paraK10 * etaWitt10) := by abel
      _ = 0 := by rw [hsum0, neg_zero]
  constructor
  · dsimp only [projPlus10]
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one, hk_sym]
    simp only [Matrix.smul_mul, Matrix.mul_smul, h1, smul_zero]
  · dsimp only [projMinus10]
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, hk_sym]
    simp only [Matrix.smul_mul, Matrix.mul_smul, h2, smul_zero]

def isSoMetric {n : ℕ} (η X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.transpose * η + η * X = 0

def etaDiag6 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => if i = j then (if i.val < 2 then 1 else -1) else 0

def etaDiag10 : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j => if i = j then (if i.val < 5 then 1 else -1) else 0

def idx6To10 (i : Fin 6) : Fin 10 :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 5
  | 3 => 6
  | 4 => 7
  | _ => 8

def idx10To6 (i : Fin 10) : Option (Fin 6) :=
  match i.val with
  | 0 => some 0
  | 1 => some 1
  | 5 => some 2
  | 6 => some 3
  | 7 => some 4
  | 8 => some 5
  | _ => none

def embed6To10 (A : Matrix (Fin 6) (Fin 6) ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j =>
    match idx10To6 i, idx10To6 j with
    | some a, some b => A a b
    | _, _ => 0

private lemma idx10To6_idx6To10 (a : Fin 6) : idx10To6 (idx6To10 a) = some a := by
  fin_cases a <;> rfl

private lemma idx10To6_eq_some (i : Fin 10) (a : Fin 6) (h : idx10To6 i = some a) :
    i = idx6To10 a := by
  fin_cases i <;> fin_cases a <;> simp [idx10To6, idx6To10] at h ⊢

private lemma etaDiag10_idx6 (a b : Fin 6) :
    etaDiag10 (idx6To10 a) (idx6To10 b) = etaDiag6 a b := by
  fin_cases a <;> fin_cases b <;> simp [etaDiag10, etaDiag6, idx6To10]

private lemma sum_fin10_eq_fin6 (f : Fin 10 → ℝ)
    (h2 : f 2 = 0) (h3 : f 3 = 0) (h4 : f 4 = 0) (h9 : f 9 = 0) :
    ∑ k : Fin 10, f k = ∑ k : Fin 6, f (idx6To10 k) := by
  simp [Fin.sum_univ_succ, idx6To10, h2, h3, h4, h9]

theorem embed6_to_10_injective : Function.Injective embed6To10 := by
  intro A B h
  ext a b
  have hab := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ => M (idx6To10 a) (idx6To10 b)) h
  simpa [embed6To10, idx10To6_idx6To10] using hab

theorem embed6_to_10_mul (A B : Matrix (Fin 6) (Fin 6) ℝ) :
    embed6To10 A * embed6To10 B = embed6To10 (A * B) := by
  ext i j
  rw [Matrix.mul_apply]
  have hzero : ∀ k : Fin 10, idx10To6 k = none → embed6To10 A i k * embed6To10 B k j = 0 := by
    intro k hk; simp [embed6To10, hk]
  rw [sum_fin10_eq_fin6 _ (hzero 2 rfl) (hzero 3 rfl) (hzero 4 rfl) (hzero 9 rfl)]
  simp only [embed6To10, Matrix.of_apply, idx10To6_idx6To10]
  cases hi : idx10To6 i with
  | none => simp
  | some a =>
    cases hj : idx10To6 j with
    | none => simp
    | some b => simp [Matrix.mul_apply]

theorem embed6_to_10_bracket (A B : Matrix (Fin 6) (Fin 6) ℝ) :
    embed6To10 A * embed6To10 B - embed6To10 B * embed6To10 A =
      embed6To10 (A * B - B * A) := by
  rw [embed6_to_10_mul, embed6_to_10_mul]
  ext i j
  simp only [embed6To10, Matrix.sub_apply, Matrix.of_apply]
  cases idx10To6 i <;> cases idx10To6 j <;> simp

theorem embed6_to_10_so24_to_so55 (A : Matrix (Fin 6) (Fin 6) ℝ)
    (hA : isSoMetric etaDiag6 A) : isSoMetric etaDiag10 (embed6To10 A) := by
  unfold isSoMetric at hA ⊢
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  have hLzero : ∀ k : Fin 10, idx10To6 k = none → embed6To10 A k i * etaDiag10 k j = 0 := by
    intro k hk; simp [embed6To10, hk]
  have hRzero : ∀ k : Fin 10, idx10To6 k = none → etaDiag10 i k * embed6To10 A k j = 0 := by
    intro k hk; simp [embed6To10, hk]
  rw [sum_fin10_eq_fin6 _ (hLzero 2 rfl) (hLzero 3 rfl) (hLzero 4 rfl) (hLzero 9 rfl)]
  rw [sum_fin10_eq_fin6 _ (hRzero 2 rfl) (hRzero 3 rfl) (hRzero 4 rfl) (hRzero 9 rfl)]
  simp only [embed6To10, Matrix.of_apply, idx10To6_idx6To10]
  have hdiag_none_L : ∀ (b : Fin 6) (k : Fin 6), idx10To6 i = none → etaDiag10 (idx6To10 k) j = 0 →
      (0 : ℝ) * etaDiag10 (idx6To10 k) j = 0 := fun _ _ _ _ => zero_mul _
  cases hi : idx10To6 i with
  | none =>
    cases hj : idx10To6 j with
    | none => simp
    | some b =>
      simp only [zero_mul, Finset.sum_const_zero, zero_add]
      apply Finset.sum_eq_zero; intro k _
      have hne : i ≠ idx6To10 k := by
        rintro rfl; simp [idx10To6_idx6To10] at hi
      simp [etaDiag10, hne]
  | some a =>
    cases hj : idx10To6 j with
    | none =>
      simp only [mul_zero, Finset.sum_const_zero, add_zero]
      apply Finset.sum_eq_zero; intro k _
      have hne : idx6To10 k ≠ j := by
        rintro rfl; simp [idx10To6_idx6To10] at hj
      simp [etaDiag10, hne]
    | some b =>
      have hab : (A.transpose * etaDiag6 + etaDiag6 * A) a b = 0 := by
        have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M a b) hA
        simpa using h
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply] at hab
      rw [idx10To6_eq_some i a hi, idx10To6_eq_some j b hj]
      simp only [etaDiag10_idx6]
      exact hab

def eta13 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if i = j then (if i.val = 0 then -1 else 1) else 0

def etaConf6 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    if i.val < 4 ∧ j.val < 4 then
      (if i = j then (if i.val = 0 then -1 else 1) else 0)
    else if (i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4) then 1
    else 0

def embedIso13ToSo24 (L : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    if hi : i.val < 4 then
      if hj : j.val < 4 then L ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else if j.val = 4 then v ⟨i.val, hi⟩
      else 0
    else if i.val = 5 then
      if hj : j.val < 4 then -(eta13 ⟨j.val, hj⟩ ⟨j.val, hj⟩ * v ⟨j.val, hj⟩)
      else 0
    else 0

private lemma eta13_so_entry (L : Matrix (Fin 4) (Fin 4) ℝ) (hL : isSoMetric eta13 L)
    (a b : Fin 4) : L b a * eta13 b b + eta13 a a * L a b = 0 := by
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M a b) hL
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
  have h1 : ∑ k : Fin 4, L k a * eta13 k b = L b a * eta13 b b := by
    rw [Finset.sum_eq_single b]
    · intro k _ hk; simp [eta13, hk]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  have h2 : ∑ k : Fin 4, eta13 a k * L k b = eta13 a a * L a b := by
    rw [Finset.sum_eq_single a]
    · intro k _ hk; simp [eta13, hk.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [h1, h2] at h
  exact h

theorem embed_iso13_in_so24 (L : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ)
    (hL : isSoMetric eta13 L) : isSoMetric etaConf6 (embedIso13ToSo24 L v) := by
  unfold isSoMetric
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  have hE := eta13_so_entry L hL
  fin_cases i <;> fin_cases j <;>
    simp [embedIso13ToSo24, etaConf6, eta13, Fin.sum_univ_succ]
  all_goals
    first
    | (ring; done)
    | (have := hE 0 0; norm_num [eta13] at this; linarith)
    | (have := hE 0 1; norm_num [eta13] at this; linarith)
    | (have := hE 0 2; norm_num [eta13] at this; linarith)
    | (have := hE 0 3; norm_num [eta13] at this; linarith)
    | (have := hE 1 0; norm_num [eta13] at this; linarith)
    | (have := hE 1 1; norm_num [eta13] at this; linarith)
    | (have := hE 1 2; norm_num [eta13] at this; linarith)
    | (have := hE 1 3; norm_num [eta13] at this; linarith)
    | (have := hE 2 0; norm_num [eta13] at this; linarith)
    | (have := hE 2 1; norm_num [eta13] at this; linarith)
    | (have := hE 2 2; norm_num [eta13] at this; linarith)
    | (have := hE 2 3; norm_num [eta13] at this; linarith)
    | (have := hE 3 0; norm_num [eta13] at this; linarith)
    | (have := hE 3 1; norm_num [eta13] at this; linarith)
    | (have := hE 3 2; norm_num [eta13] at this; linarith)
    | (have := hE 3 3; norm_num [eta13] at this; linarith)

theorem embed_iso13_bracket (L1 L2 : Matrix (Fin 4) (Fin 4) ℝ) (v1 v2 : Fin 4 → ℝ)
    (hL1 : isSoMetric eta13 L1) (hL2 : isSoMetric eta13 L2) :
    embedIso13ToSo24 L1 v1 * embedIso13ToSo24 L2 v2 -
    embedIso13ToSo24 L2 v2 * embedIso13ToSo24 L1 v1 =
      embedIso13ToSo24 (L1 * L2 - L2 * L1) (L1.mulVec v2 - L2.mulVec v1) := by
  ext i j
  have hE1 := eta13_so_entry L1 hL1
  have hE2 := eta13_so_entry L2 hL2
  have heq_row : ∀ (L : Matrix (Fin 4) (Fin 4) ℝ)
      (hE : ∀ a b : Fin 4, L b a * eta13 b b + eta13 a a * L a b = 0)
      (v : Fin 4 → ℝ) (j' : Fin 4),
      ∑ k : Fin 4, -(eta13 k k * v k) * L k j' =
        eta13 j' j' * (L.mulVec v) j' := by
    intro L hE v j'
    have hkj : ∀ k : Fin 4, -(eta13 k k * v k) * L k j' =
        eta13 j' j' * (L j' k * v k) := by
      intro k
      have hk := hE j' k
      calc -(eta13 k k * v k) * L k j'
          = -(L k j' * eta13 k k) * v k := by ring
        _ = (eta13 j' j' * L j' k) * v k := by rw [eq_neg_of_add_eq_zero_left hk]; ring
        _ = eta13 j' j' * (L j' k * v k) := by ring
    simp only [hkj, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  have hrow5 : ∀ (j' : Fin 4),
      (∑ k : Fin 4, -(eta13 k k * v1 k) * L2 k j') -
      (∑ k : Fin 4, -(eta13 k k * v2 k) * L1 k j') =
        -(eta13 j' j' * (L1.mulVec v2 j' - L2.mulVec v1 j')) := by
    intro j'
    rw [heq_row L2 hE2 v1 j', heq_row L1 hE1 v2 j']
    ring
  have hsum6 : ∀ (f : Fin 6 → ℝ),
      ∑ k : Fin 6, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
    intro f; simp only [Fin.sum_univ_six]
  simp only [Matrix.sub_apply, Matrix.mul_apply, hsum6]
  have h4 : ∀ (L : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) (c : Fin 6),
      embedIso13ToSo24 L v 4 c = 0 := by
    intro L v c; simp [embedIso13ToSo24]
  have h5c : ∀ (L : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) (r : Fin 6),
      embedIso13ToSo24 L v r 5 = 0 := by
    intro L v r; simp [embedIso13ToSo24]
  simp only [h4, h5c, mul_zero, zero_mul, add_zero]
  by_cases hi : i.val < 4
  · by_cases hj : j.val < 4
    · simp [embedIso13ToSo24, Matrix.of_apply, hi, hj, Matrix.sub_apply, Matrix.mul_apply,
            Fin.sum_univ_four]
    · by_cases hj4 : j.val = 4
      · simp [embedIso13ToSo24, Matrix.of_apply, hi, hj4, Pi.sub_apply,
              Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · have hj5 : j.val = 5 := by omega
        simp [embedIso13ToSo24, Matrix.of_apply, hi, hj4, hj5]
  · by_cases hi5 : i.val = 5
    · by_cases hj : j.val < 4
      · have hr := hrow5 ⟨j.val, hj⟩
        simp only [Fin.sum_univ_four] at hr
        simp [embedIso13ToSo24, Matrix.of_apply, hi, hi5, hj, Pi.sub_apply]
        linarith [hr]
      · by_cases hj4 : j.val = 4
        · simp [embedIso13ToSo24, Matrix.of_apply, hi, hi5, hj, hj4]
          ring
        · have hj5 : j.val = 5 := by omega
          simp [embedIso13ToSo24, Matrix.of_apply, hi, hi5, hj, hj4, hj5]
    · have hi4 : i.val = 4 := by omega
      simp [embedIso13ToSo24, Matrix.of_apply, hi, hi5, hi4]

def sympForm (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun i j =>
    if i.val + n = j.val then 1
    else if j.val + n = i.val then -1
    else 0

theorem symp_form_skew (n : ℕ) : (sympForm n).transpose = -(sympForm n) := by
  ext i j
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 i
  simp only [sympForm, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
  by_cases h1 : j.val + n = i.val
  · have h2 : ¬ (i.val + n = j.val) := by omega
    rw [if_pos h1, if_neg h2, if_pos h1]; norm_num
  · by_cases h2 : i.val + n = j.val
    · rw [if_neg h1, if_pos h2, if_pos h2]
    · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]; norm_num

def isSp (n : ℕ) (X : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) : Prop :=
  X.transpose * sympForm n + sympForm n * X = 0

theorem sp_bracket_closed (n : ℕ) (X Y : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hX : isSp n X) (hY : isSp n Y) : isSp n (X * Y - Y * X) := by
  unfold isSp at hX hY ⊢
  have hX' : X.transpose * sympForm n = -(sympForm n * X) := eq_neg_of_add_eq_zero_left hX
  have hY' : Y.transpose * sympForm n = -(sympForm n * Y) := eq_neg_of_add_eq_zero_left hY
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.sub_mul, Matrix.mul_sub]
  simp only [Matrix.mul_assoc]
  rw [hX', hY', Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hY', hX']
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  abel

def ospOddOdd {n : ℕ} (q1 q2 : Fin (2 * n) → ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun i j =>
    q1 i * ((sympForm n).mulVec q2 j) + q2 i * ((sympForm n).mulVec q1 j)

theorem osp_odd_odd_symm {n : ℕ} (q1 q2 : Fin (2 * n) → ℝ) :
    ospOddOdd q1 q2 = ospOddOdd q2 q1 := by
  ext i j
  simp only [ospOddOdd, Matrix.of_apply]
  ring

theorem osp_odd_odd_in_sp {n : ℕ} (q1 q2 : Fin (2 * n) → ℝ) :
    isSp n (ospOddOdd q1 q2) := by
  unfold isSp
  ext i j
  have hskew : ∀ a b : Fin (2 * n), sympForm n b a = -sympForm n a b := by
    intro a b
    have h := congrArg (fun M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ => M a b) (symp_form_skew n)
    simpa [Matrix.transpose_apply] using h
  have hvec : ∀ (q : Fin (2 * n) → ℝ) (j' : Fin (2 * n)),
      ∑ k : Fin (2 * n), q k * sympForm n k j' = -((sympForm n).mulVec q j') := by
    intro q j'
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hskew k j']
    ring
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
             ospOddOdd, Matrix.of_apply, Matrix.zero_apply]
  have hL : (∑ k : Fin (2 * n),
      (q1 k * (sympForm n).mulVec q2 i + q2 k * (sympForm n).mulVec q1 i) * sympForm n k j) =
      -((sympForm n).mulVec q2 i * (sympForm n).mulVec q1 j +
        (sympForm n).mulVec q1 i * (sympForm n).mulVec q2 j) := by
    calc (∑ k : Fin (2 * n),
            (q1 k * (sympForm n).mulVec q2 i + q2 k * (sympForm n).mulVec q1 i) * sympForm n k j)
        = (sympForm n).mulVec q2 i * (∑ k : Fin (2 * n), q1 k * sympForm n k j) +
          (sympForm n).mulVec q1 i * (∑ k : Fin (2 * n), q2 k * sympForm n k j) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro k _; ring
      _ = -((sympForm n).mulVec q2 i * (sympForm n).mulVec q1 j +
            (sympForm n).mulVec q1 i * (sympForm n).mulVec q2 j) := by
            rw [hvec q1 j, hvec q2 j]; ring
  have hR : (∑ k : Fin (2 * n),
      sympForm n i k * (q1 k * (sympForm n).mulVec q2 j + q2 k * (sympForm n).mulVec q1 j)) =
      (sympForm n).mulVec q1 i * (sympForm n).mulVec q2 j +
      (sympForm n).mulVec q2 i * (sympForm n).mulVec q1 j := by
    calc (∑ k : Fin (2 * n),
            sympForm n i k * (q1 k * (sympForm n).mulVec q2 j + q2 k * (sympForm n).mulVec q1 j))
        = (∑ k : Fin (2 * n), sympForm n i k * q1 k) * (sympForm n).mulVec q2 j +
          (∑ k : Fin (2 * n), sympForm n i k * q2 k) * (sympForm n).mulVec q1 j := by
            simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro k _; ring
      _ = (sympForm n).mulVec q1 i * (sympForm n).mulVec q2 j +
          (sympForm n).mulVec q2 i * (sympForm n).mulVec q1 j := rfl
  rw [hL, hR]
  ring

theorem osp_even_odd_equivariant {n : ℕ} (X : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hX : isSp n X) (q1 q2 : Fin (2 * n) → ℝ) :
    X * ospOddOdd q1 q2 - ospOddOdd q1 q2 * X =
      ospOddOdd (X.mulVec q1) q2 + ospOddOdd q1 (X.mulVec q2) := by
  ext i j
  have hrow : ∀ (q : Fin (2 * n) → ℝ) (j' : Fin (2 * n)),
      ∑ k : Fin (2 * n), (sympForm n).mulVec q k * X k j' =
        -((sympForm n).mulVec (X.mulVec q) j') := by
    intro q j'
    have hmat : ∀ m : Fin (2 * n),
        (∑ k : Fin (2 * n), X k j' * sympForm n k m) =
          -(∑ k : Fin (2 * n), sympForm n j' k * X k m) := by
      intro m
      have h := congrArg (fun M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ => M j' m) hX
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
      linarith
    simp only [Matrix.mulVec, dotProduct]
    calc (∑ k, (∑ m, sympForm n k m * q m) * X k j')
        = ∑ k, ∑ m, q m * (X k j' * sympForm n k m) := by
            apply Finset.sum_congr rfl; intro k _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro m _; ring
      _ = ∑ m, q m * (∑ k, X k j' * sympForm n k m) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro m _; rw [← Finset.mul_sum]
      _ = -(∑ m, q m * (∑ k, sympForm n j' k * X k m)) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro m _; rw [hmat m]; ring
      _ = -(∑ k, sympForm n j' k * (∑ m, X k m * q m)) := by
            congr 1
            calc (∑ m, q m * (∑ k, sympForm n j' k * X k m))
                = ∑ m, ∑ k, sympForm n j' k * (X k m * q m) := by
                    apply Finset.sum_congr rfl; intro m _
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl; intro k _; ring
              _ = ∑ k, ∑ m, sympForm n j' k * (X k m * q m) := Finset.sum_comm
              _ = ∑ k, sympForm n j' k * (∑ m, X k m * q m) := by
                    apply Finset.sum_congr rfl; intro k _; rw [← Finset.mul_sum]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, ospOddOdd, Matrix.of_apply]
  have h1 : (∑ k, X i k * (q1 k * (sympForm n).mulVec q2 j + q2 k * (sympForm n).mulVec q1 j)) =
      X.mulVec q1 i * (sympForm n).mulVec q2 j + X.mulVec q2 i * (sympForm n).mulVec q1 j := by
    calc (∑ k, X i k * (q1 k * (sympForm n).mulVec q2 j + q2 k * (sympForm n).mulVec q1 j))
        = (∑ k, X i k * q1 k) * (sympForm n).mulVec q2 j +
          (∑ k, X i k * q2 k) * (sympForm n).mulVec q1 j := by
            simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro k _; ring
      _ = X.mulVec q1 i * (sympForm n).mulVec q2 j + X.mulVec q2 i * (sympForm n).mulVec q1 j := rfl
  have h2 : (∑ k, (q1 i * (sympForm n).mulVec q2 k + q2 i * (sympForm n).mulVec q1 k) * X k j) =
      q1 i * (∑ k, (sympForm n).mulVec q2 k * X k j) +
      q2 i * (∑ k, (sympForm n).mulVec q1 k * X k j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [h1, h2, hrow q2 j, hrow q1 j]
  ring

theorem osp_odd_odd_odd_jacobi {n : ℕ} (q1 q2 q3 : Fin (2 * n) → ℝ) :
    (ospOddOdd q1 q2).mulVec q3 +
    (ospOddOdd q2 q3).mulVec q1 +
    (ospOddOdd q3 q1).mulVec q2 = 0 := by
  ext i
  have hskew : ∀ u v : Fin (2 * n) → ℝ,
      dotProduct ((sympForm n).mulVec u) v + dotProduct ((sympForm n).mulVec v) u = 0 := by
    intro u v
    have hs : ∀ a b : Fin (2 * n), sympForm n b a = -sympForm n a b := by
      intro a b
      have h := congrArg (fun M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ => M a b) (symp_form_skew n)
      simpa [Matrix.transpose_apply] using h
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul]
    calc (∑ i', ∑ j', sympForm n i' j' * u j' * v i') + (∑ i', ∑ j', sympForm n i' j' * v j' * u i')
        = (∑ i', ∑ j', sympForm n i' j' * u j' * v i') + (∑ j', ∑ i', sympForm n i' j' * v j' * u i') := by
            congr 1; exact Finset.sum_comm
      _ = ∑ i', ∑ j', (sympForm n i' j' + sympForm n j' i') * (u j' * v i') := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro i' _
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro j' _; ring
      _ = 0 := by
            apply Finset.sum_eq_zero; intro i' _
            apply Finset.sum_eq_zero; intro j' _
            rw [hs i' j']; ring
  have happ : ∀ (u v w : Fin (2 * n) → ℝ) (i' : Fin (2 * n)),
      (ospOddOdd u v).mulVec w i' =
        u i' * dotProduct ((sympForm n).mulVec v) w +
        v i' * dotProduct ((sympForm n).mulVec u) w := by
    intro u v w i'
    calc (ospOddOdd u v).mulVec w i'
        = ∑ j', (u i' * (sympForm n).mulVec v j' + v i' * (sympForm n).mulVec u j') * w j' := rfl
      _ = u i' * (∑ j', (sympForm n).mulVec v j' * w j') +
          v i' * (∑ j', (sympForm n).mulVec u j' * w j') := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro j' _; ring
      _ = u i' * dotProduct ((sympForm n).mulVec v) w +
          v i' * dotProduct ((sympForm n).mulVec u) w := rfl
  simp only [Pi.add_apply, Pi.zero_apply, happ]
  calc (q1 i * dotProduct ((sympForm n).mulVec q2) q3 + q2 i * dotProduct ((sympForm n).mulVec q1) q3) +
       (q2 i * dotProduct ((sympForm n).mulVec q3) q1 + q3 i * dotProduct ((sympForm n).mulVec q2) q1) +
       (q3 i * dotProduct ((sympForm n).mulVec q1) q2 + q1 i * dotProduct ((sympForm n).mulVec q3) q2)
      = q1 i * (dotProduct ((sympForm n).mulVec q2) q3 + dotProduct ((sympForm n).mulVec q3) q2) +
        q2 i * (dotProduct ((sympForm n).mulVec q3) q1 + dotProduct ((sympForm n).mulVec q1) q3) +
        q3 i * (dotProduct ((sympForm n).mulVec q1) q2 + dotProduct ((sympForm n).mulVec q2) q1) := by ring
    _ = 0 := by rw [hskew q2 q3, hskew q3 q1, hskew q1 q2]; ring

theorem osp1_32_odd_odd_in_sp32 (q1 q2 : Fin (2 * 16) → ℝ) :
    isSp 16 (ospOddOdd q1 q2) :=
  osp_odd_odd_in_sp q1 q2

theorem osp1_32_odd_odd_odd_jacobi (q1 q2 q3 : Fin (2 * 16) → ℝ) :
    (ospOddOdd q1 q2).mulVec q3 +
    (ospOddOdd q2 q3).mulVec q1 +
    (ospOddOdd q3 q1).mulVec q2 = 0 :=
  osp_odd_odd_odd_jacobi q1 q2 q3

def witnessA4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0
def witnessB4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
theorem mat4_real_noncomm : witnessA4 * witnessB4 ≠ witnessB4 * witnessA4 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 1) h
  norm_num [witnessA4, witnessB4, Matrix.mul_apply, Fin.sum_univ_four] at h01

def witnessA6 : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0
def witnessB6 : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
theorem mat6_real_noncomm : witnessA6 * witnessB6 ≠ witnessB6 * witnessA6 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 0 1) h
  norm_num [witnessA6, witnessB6, Matrix.mul_apply, Fin.sum_univ_succ] at h01

def witnessA10 : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0
def witnessB10 : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
theorem mat10_real_noncomm : witnessA10 * witnessB10 ≠ witnessB10 * witnessA10 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ => M 0 1) h
  norm_num [witnessA10, witnessB10, Matrix.mul_apply, Fin.sum_univ_succ] at h01

def witnessA32 : Matrix (Fin (2 * 16)) (Fin (2 * 16)) ℝ :=
  Matrix.of fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0
def witnessB32 : Matrix (Fin (2 * 16)) (Fin (2 * 16)) ℝ :=
  Matrix.of fun i j => if i.val = 0 ∧ j.val = 1 then 1 else 0
theorem mat32_real_noncomm : witnessA32 * witnessB32 ≠ witnessB32 * witnessA32 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin (2 * 16)) (Fin (2 * 16)) ℝ => M 0 1) h
  simp [witnessA32, witnessB32, Matrix.mul_apply] at h01

#print axioms eta_witt10_symm_inv
#print axioms para_k10_sq
#print axioms para_k10_anti_metric
#print axioms proj10_both_isotropic
#print axioms embed6_to_10_injective
#print axioms embed6_to_10_mul
#print axioms embed6_to_10_bracket
#print axioms embed6_to_10_so24_to_so55
#print axioms embed_iso13_in_so24
#print axioms embed_iso13_bracket
#print axioms symp_form_skew
#print axioms sp_bracket_closed
#print axioms osp_odd_odd_symm
#print axioms osp_odd_odd_in_sp
#print axioms osp_even_odd_equivariant
#print axioms osp_odd_odd_odd_jacobi
#print axioms osp1_32_odd_odd_in_sp32
#print axioms osp1_32_odd_odd_odd_jacobi
#print axioms mat4_real_noncomm
#print axioms mat6_real_noncomm
#print axioms mat10_real_noncomm
#print axioms mat32_real_noncomm

end InfoGeometry.PureMath.Osp132Pin55EmbeddingBridge

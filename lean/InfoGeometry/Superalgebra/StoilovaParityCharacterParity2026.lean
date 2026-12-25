/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stoilova & Van der Jeugt (2026): Spectrum of the Parity Operator from Character Formulas

Formalizes in native Mathlib v4.36.0 the combinatorial and representation-theoretic
structures of N. I. Stoilova & J. Van der Jeugt,
*"Spectrum of the parity operator for parafermions and parabosons from character formulas"*
(arXiv:2611.23957v1, Nov 2026):

1. **Alternating Sum of Parts `|λ|_a` & Conjugate Odd-Parts Identity (Sec. 2, Eqs. 2.3–2.6):**
   - `altSum` on `List ℕ`, `oddCount`, `signSum`, and `conjList`.
   - `two_mul_oddCount_eq_length_sub_signSum`: `2 * #(odd parts λ) = n - ∑ (-1)^{λ_i}`.
   - `altSum_conjList_eq_oddCount`: `|λ'|_a = #(odd parts λ)` (Eq. 2.5), yielding
     `two_mul_altSum_conjList_eq_length_sub_signSum`: `2 * |λ'|_a = n - ∑ (-1)^{λ_i}` (Eq. 2.6).
2. **Horizontal Strip Interlacing & Box-Count Formulas (Sec. 4, pp. 6–7):**
   - `HorizontalStrip λ μ`: `λ₁ ≥ μ₁ ≥ λ₂ ≥ μ₂ ≥ ...`.
   - `horizontalStrip_odd_boxCount` (`E'` family, odd `n`): `|λ| - |μ| = |μ|_a`.
   - `horizontalStrip_even_boxCount` (`O'` family, even `n`): `|λ| - |μ| = p - |μ|_a`.
3. **Parafermion `W±(p)` & Paraboson `V±(p)` Parity Eigenvalues (Eqs. 4.10, 4.11, 6.2, 6.5):**
   - `parafermionParityEig` = `±(-1)^n (p - 2|μ|_a)` and `parabosonParityEig` = `±(p - 2|μ'|_a)`.
   - Boundedness `-p ≤ P_eig ≤ p` for `W±(p)` when `μ` is antitone with `μ 0 ≤ p`.
   - Parity congruence `P_eig ≡ p [ZMOD 2]` and `W+ / W-`, `V+ / V-` sign-flip duality.
4. **Concrete `n = 3` Paraboson Generating-Function Witnesses (Sec. 6, p. 11).**
-/

set_option autoImplicit false

namespace InfoGeometry.Superalgebra.StoilovaParityCharacter2026

-- ============================================================================
-- Section 1: Alternating Sum of Parts & Conjugate Odd-Parts Identity
-- ============================================================================

section PartitionCombinatorics

/-- Alternating sum of parts `|l|_a = ∑_{i} (-1)^i l_i` (0-indexed, matching
    `∑_{i=1}^n (-1)^{i+1} λ_i` in Eq. (2.3)). -/
def altSum : List ℕ → ℤ
  | [] => 0
  | x :: xs => (x : ℤ) - altSum xs

/-- Number of odd parts in a list `l`. -/
def oddCount (l : List ℕ) : ℕ :=
  (l.filter (fun x => decide (x % 2 = 1))).length

/-- Parity sign sum `∑_{i} (-1)^{l_i}` (Eq. (2.6)). -/
def signSum (l : List ℕ) : ℤ :=
  (l.map (fun x => (-1 : ℤ) ^ x)).sum

/-- Conjugate partition truncated to `m` columns: `k`-th part is `#{i | l_i ≥ k + 1}`. -/
def conjList (m : ℕ) (l : List ℕ) : List ℕ :=
  (List.range m).map (fun k => (l.filter (fun x => decide (k + 1 ≤ x))).length)

@[simp]
theorem altSum_nil : altSum [] = 0 := rfl

@[simp]
theorem altSum_cons (x : ℕ) (xs : List ℕ) :
    altSum (x :: xs) = (x : ℤ) - altSum xs := rfl

theorem altSum_replicate_zero : ∀ m : ℕ, altSum (List.replicate m 0) = 0
  | 0 => rfl
  | m + 1 => by
    simp [List.replicate_succ, altSum_replicate_zero m]

theorem altSum_replicate_one : ∀ x : ℕ, altSum (List.replicate x 1) = (x % 2 : ℕ)
  | 0 => by simp
  | 1 => by simp
  | x + 2 => by
    have ih := altSum_replicate_one x
    simp only [List.replicate_succ, altSum_cons] at ih ⊢
    have hmod : (x + 2) % 2 = x % 2 := by omega
    rw [hmod]
    linarith

theorem altSum_append (a b : List ℕ) :
    altSum (a ++ b) = altSum a + (-1 : ℤ) ^ a.length * altSum b := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, altSum_cons, List.length_cons, pow_succ]
    rw [ih]
    ring

theorem altSum_zipWith_add (a b : List ℕ) (h : a.length = b.length) :
    altSum (List.zipWith (· + ·) a b) = altSum a + altSum b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zipWith_cons_cons, altSum_cons, Nat.cast_add]
      rw [ih ys h]
      ring

private theorem altSum_indicator_lt (x m : ℕ) (hx : x ≤ m) :
    altSum ((List.range m).map (fun k => if k < x then 1 else 0)) = (x % 2 : ℕ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hx
  rw [List.range_add, List.map_append, altSum_append]
  have hleft : (List.range x).map (fun k => if k < x then 1 else 0) = List.replicate x 1 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      simp [show i < x by simpa using hi1]
  have hright :
      (List.range r).map (fun k => if x + k < x then 1 else 0) = List.replicate r 0 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      simp [show ¬ (x + i < x) by omega]
  have hmap_shift :
      (List.map (fun a => x + a) (List.range r)).map (fun k => if k < x then 1 else 0) =
        (List.range r).map (fun k => if x + k < x then 1 else 0) := by
    simp [List.map_map, Function.comp_def]
  rw [hleft, hmap_shift, hright, altSum_replicate_one, altSum_replicate_zero]
  ring

theorem conjList_cons (m x : ℕ) (xs : List ℕ) :
    conjList m (x :: xs) =
      List.zipWith (· + ·)
        ((List.range m).map (fun k => if k < x then 1 else 0))
        (conjList m xs) := by
  apply List.ext_getElem
  · simp [conjList]
  · intro i hi1 hi2
    have him : i < m := by simpa [conjList] using hi1
    simp only [conjList, List.getElem_map, List.getElem_range, List.getElem_zipWith]
    by_cases hix : i < x
    · have hle : i + 1 ≤ x := by omega
      simp [hix, hle, Nat.add_comm]
    · have hle : ¬ (i + 1 ≤ x) := by omega
      simp [hix, hle]

/-- **Eq. (2.5) of Stoilova–Van der Jeugt (2026):**
    The alternating sum of parts of the conjugate partition `λ'` equals the number
    of odd parts of `λ`: `|λ'|_a = #(odd parts of λ)`. -/
theorem altSum_conjList_eq_oddCount (m : ℕ) (l : List ℕ) (hm : ∀ x ∈ l, x ≤ m) :
    altSum (conjList m l) = (oddCount l : ℤ) := by
  induction l with
  | nil =>
    have hzero : conjList m [] = List.replicate m 0 := by
      apply List.ext_getElem <;> simp [conjList]
    rw [hzero, altSum_replicate_zero]
    rfl
  | cons x xs ih =>
    have hx : x ≤ m := hm x (by simp)
    have hxs : ∀ y ∈ xs, y ≤ m := fun y hy => hm y (by simp [hy])
    rw [conjList_cons, altSum_zipWith_add]
    · rw [altSum_indicator_lt x m hx, ih hxs]
      simp only [oddCount, List.filter_cons]
      rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
      · have hd : decide (x % 2 = 1) = false := by simp [h0]
        rw [hd, h0]
        simp
      · have hd : decide (x % 2 = 1) = true := by simp [h1]
        rw [hd, h1]
        simp [Nat.add_comm]
    · simp [conjList]

/-- **Odd-parts vs. `(-1)^{λ_i}` identity:**
    `2 * #(odd parts of l) = l.length - ∑ (-1)^{l_i}`. -/
theorem two_mul_oddCount_eq_length_sub_signSum (l : List ℕ) :
    2 * (oddCount l : ℤ) = (l.length : ℤ) - signSum l := by
  induction l with
  | nil => simp [oddCount, signSum]
  | cons x xs ih =>
    simp only [oddCount, signSum, List.filter_cons, List.map_cons, List.sum_cons,
      List.length_cons] at ih ⊢
    have hpow : (-1 : ℤ) ^ x = if x % 2 = 0 then 1 else -1 := by
      rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
      · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
        simp [pow_mul]
      · have hmod : x % 2 ≠ 0 := by omega
        simp [hmod]
        obtain ⟨k, hk⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
        rw [hk, pow_add, pow_mul]
        norm_num
    rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
    · simp only [hpow, h0, ↓reduceIte] at ih ⊢
      norm_num
      linarith
    · have hd : decide (x % 2 = 1) = true := by simp [h1]
      have hne : x % 2 ≠ 0 := by omega
      simp only [hd, hpow, hne, ↓reduceIte, List.length_cons] at ih ⊢
      push_cast
      linarith

/-- **Eq. (2.6) of Stoilova–Van der Jeugt (2026):**
    `2 * |λ'|_a = n - ∑_{i=1}^n (-1)^{λ_i}`. -/
theorem two_mul_altSum_conjList_eq_length_sub_signSum
    (m : ℕ) (l : List ℕ) (hm : ∀ x ∈ l, x ≤ m) :
    2 * altSum (conjList m l) = (l.length : ℤ) - signSum l := by
  rw [altSum_conjList_eq_oddCount m l hm]
  exact two_mul_oddCount_eq_length_sub_signSum l

end PartitionCombinatorics

-- ============================================================================
-- Section 2: Finite-Tuple Alternating Sum & Horizontal Strip Box-Count Laws
-- ============================================================================

section HorizontalStrips

/-- Weight `|μ| = ∑ i, μ i` on `Fin n → ℕ`. -/
def finWeight {n : ℕ} (μ : Fin n → ℕ) : ℤ :=
  ∑ i : Fin n, (μ i : ℤ)

/-- Alternating sum `|μ|_a = ∑_{i=0}^{n-1} (-1)^i μ_i` on `Fin n → ℕ`. -/
def finAltSum {n : ℕ} (μ : Fin n → ℕ) : ℤ :=
  ∑ i : Fin n, (-1 : ℤ) ^ i.1 * (μ i : ℤ)

/-- Horizontal strip interlacing `λ - μ`: `λ₁ ≥ μ₁ ≥ λ₂ ≥ μ₂ ≥ ...`. -/
def HorizontalStrip {n : ℕ} (lam mu : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, mu i ≤ lam i) ∧
  (∀ i : Fin n, ∀ h : i.1 + 1 < n, lam ⟨i.1 + 1, h⟩ ≤ mu i)

/-- **Bounds on `finAltSum` for an antitone tuple:**
    If `μ₀ ≥ μ₁ ≥ ... ≥ μ_{n-1} ≥ 0`, then `0 ≤ |μ|_a ≤ μ₀`. -/
theorem finAltSum_bounds {n : ℕ} (μ : Fin n → ℕ) (hμ : Antitone μ) :
    0 ≤ finAltSum μ ∧ (n ≠ 0 → ∀ h0 : 0 < n, finAltSum μ ≤ (μ ⟨0, h0⟩ : ℤ)) := by
  induction n with
  | zero =>
    simp [finAltSum]
  | succ k ih =>
    have hnonneg : 0 ≤ finAltSum μ := by
      have hpair : ∀ m : ℕ, ∀ (f : Fin m → ℕ), Antitone f → 0 ≤ finAltSum f := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ihm =>
          intro f hf
          match m with
          | 0 => simp [finAltSum]
          | 1 => simp [finAltSum]
          | m' + 2 =>
            let tail : Fin m' → ℕ := fun j => f ⟨j.1 + 2, by omega⟩
            have htail : Antitone tail := by
              intro a b hab
              exact hf (by exact Nat.add_le_add_right hab 2)
            have iht := ihm m' (by omega) tail htail
            have hstep : finAltSum f =
                ((f ⟨0, by omega⟩ : ℤ) - (f ⟨1, by omega⟩ : ℤ)) + finAltSum tail := by
              unfold finAltSum
              rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
              simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, zero_add, pow_one,
                neg_one_mul]
              have htail_sum :
                  ∑ i : Fin m', (-1 : ℤ) ^ (i.1 + 1 + 1) * (f i.succ.succ : ℤ) =
                    ∑ i : Fin m', (-1 : ℤ) ^ i.1 * (tail i : ℤ) := by
                refine Finset.sum_congr rfl (fun i _ => ?_)
                have hpow2 : (-1 : ℤ) ^ (i.1 + 1 + 1) = (-1 : ℤ) ^ i.1 := by
                  rw [add_assoc, pow_add]; norm_num
                rw [hpow2]
                rfl
              rw [htail_sum]
              have hf0 : (f 0 : ℤ) = (f ⟨0, by omega⟩ : ℤ) := rfl
              have hf1 : (f (Fin.succ 0) : ℤ) = (f ⟨1, by omega⟩ : ℤ) := rfl
              linarith
            have hdiff : (f ⟨1, by omega⟩ : ℤ) ≤ (f ⟨0, by omega⟩ : ℤ) := by
              exact_mod_cast hf (Fin.mk_le_mk.mpr (by omega))
            linarith
      exact hpair (k + 1) μ hμ
    refine ⟨hnonneg, fun _ h0 => ?_⟩
    let tail : Fin k → ℕ := fun j => μ ⟨j.1 + 1, by omega⟩
    have htail : Antitone tail := fun a b hab => hμ (Nat.add_le_add_right hab 1)
    have htail_nonneg : 0 ≤ finAltSum tail := (ih tail htail).1
    have hpeel : finAltSum μ = (μ ⟨0, h0⟩ : ℤ) - finAltSum tail := by
      unfold finAltSum
      rw [Fin.sum_univ_succ]
      have hpow1 : ∀ x : Fin k, (-1 : ℤ) ^ (x.1 + 1) = -((-1 : ℤ) ^ x.1) := by
        intro x; rw [pow_succ]; ring
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
      have hsum : ∑ x : Fin k, (-1 : ℤ) ^ (x.1 + 1) * (μ x.succ : ℤ) =
          - ∑ x : Fin k, (-1 : ℤ) ^ x.1 * (tail x : ℤ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [hpow1 x]
        change -((-1 : ℤ) ^ x.1) * (μ ⟨x.1 + 1, by omega⟩ : ℤ) =
          -((-1 : ℤ) ^ x.1 * (μ ⟨x.1 + 1, by omega⟩ : ℤ))
        ring
      rw [hsum]
      have hz : (μ 0 : ℤ) = (μ ⟨0, h0⟩ : ℤ) := rfl
      linarith
    linarith

/-- **Parity congruence:** `finWeight μ` and `finAltSum μ` have the same parity mod 2. -/
theorem finWeight_sub_finAltSum_even {n : ℕ} (μ : Fin n → ℕ) :
    ∃ k : ℤ, finWeight μ - finAltSum μ = 2 * k := by
  unfold finWeight finAltSum
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin n,
      ∃ c : ℤ, (μ i : ℤ) - (-1 : ℤ) ^ i.1 * (μ i : ℤ) = 2 * c := by
    intro i
    rcases Nat.mod_two_eq_zero_or_one i.1 with h0 | h1
    · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
      refine ⟨0, ?_⟩
      rw [hq, pow_mul]
      norm_num
    · obtain ⟨q, hq⟩ : ∃ q, i.1 = 2 * q + 1 := ⟨i.1 / 2, by omega⟩
      refine ⟨(μ i : ℤ), ?_⟩
      rw [hq, pow_add, pow_mul]
      norm_num
      ring
  choose c hc using hterm
  refine ⟨∑ i : Fin n, c i, ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => hc i)

private theorem sum_fin_two_mul (k : ℕ) (f : Fin (2 * k) → ℤ) :
    (∑ i : Fin (2 * k), f i) =
      ∑ j : Fin k, (f ⟨2 * j.1, by omega⟩ + f ⟨2 * j.1 + 1, by omega⟩) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (∑ i : Fin (2 * (k + 1)), f i) =
        (∑ i : Fin (2 * k), f ⟨i.1, by omega⟩) +
          f ⟨2 * k, by omega⟩ + f ⟨2 * k + 1, by omega⟩ := by
      change (∑ i : Fin ((2 * k + 1) + 1), f i) = _
      rw [Fin.sum_univ_castSucc]
      change (∑ i : Fin (2 * k + 1), f i.castSucc) + f ⟨2 * k + 1, by omega⟩ = _
      rw [Fin.sum_univ_castSucc]
      rfl
    have h2 : (∑ j : Fin (k + 1), (f ⟨2 * j.1, by omega⟩ + f ⟨2 * j.1 + 1, by omega⟩)) =
        (∑ j : Fin k, (f ⟨2 * j.1, by omega⟩ + f ⟨2 * j.1 + 1, by omega⟩)) +
          (f ⟨2 * k, by omega⟩ + f ⟨2 * k + 1, by omega⟩) := by
      rw [Fin.sum_univ_castSucc]
      simp
    rw [h1, h2, ih (fun i => f ⟨i.1, by omega⟩)]
    ring

private theorem sum_fin_two_mul_add_one (k : ℕ) (f : Fin (2 * k + 1) → ℤ) :
    (∑ i : Fin (2 * k + 1), f i) =
      (∑ j : Fin k, (f ⟨2 * j.1, by omega⟩ + f ⟨2 * j.1 + 1, by omega⟩)) +
        f ⟨2 * k, by omega⟩ := by
  rw [Fin.sum_univ_castSucc]
  rw [sum_fin_two_mul k (fun i => f i.castSucc)]
  rfl

private theorem finAltSum_two_mul (k : ℕ) (μ : Fin (2 * k) → ℕ) :
    finAltSum μ =
      ∑ j : Fin k, ((μ ⟨2 * j.1, by omega⟩ : ℤ) - (μ ⟨2 * j.1 + 1, by omega⟩ : ℤ)) := by
  unfold finAltSum
  rw [sum_fin_two_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have he : (-1 : ℤ) ^ (2 * j.1) = 1 := by rw [pow_mul]; norm_num
  have ho : (-1 : ℤ) ^ (2 * j.1 + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
  rw [he, ho]
  ring

private theorem finAltSum_two_mul_add_one (k : ℕ) (μ : Fin (2 * k + 1) → ℕ) :
    finAltSum μ =
      (∑ j : Fin k, ((μ ⟨2 * j.1, by omega⟩ : ℤ) - (μ ⟨2 * j.1 + 1, by omega⟩ : ℤ))) +
        (μ ⟨2 * k, by omega⟩ : ℤ) := by
  unfold finAltSum
  rw [sum_fin_two_mul_add_one]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl (fun j _ => ?_)) ?_
  · have he : (-1 : ℤ) ^ (2 * j.1) = 1 := by rw [pow_mul]; norm_num
    have ho : (-1 : ℤ) ^ (2 * j.1 + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [he, ho]
    ring
  · have he : (-1 : ℤ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    rw [he, one_mul]

/-- **Horizontal strip box-count for `E'` (odd `n = 2*k + 1`, Sec. 4, p. 7):**
    If `λ_{2j} = λ_{2j+1}` for `j < k`, `λ_{2k} = 0`, and `λ - μ` is a horizontal strip,
    then `|λ| - |μ| = |μ|_a`. -/
theorem horizontalStrip_odd_boxCount {k : ℕ} (lam mu : Fin (2 * k + 1) → ℕ)
    (hs : HorizontalStrip lam mu)
    (heven : ∀ j : Fin k,
      lam ⟨2 * j.1, by omega⟩ = lam ⟨2 * j.1 + 1, by omega⟩)
    (hlast : lam ⟨2 * k, by omega⟩ = 0) :
    finWeight lam - finWeight mu = finAltSum mu := by
  have hmu_even : ∀ j : Fin k, mu ⟨2 * j.1, by omega⟩ = lam ⟨2 * j.1, by omega⟩ := by
    intro j
    have hj := j.isLt
    have h1 : mu ⟨2 * j.1, by omega⟩ ≤ lam ⟨2 * j.1, by omega⟩ :=
      hs.1 ⟨2 * j.1, by omega⟩
    have h2 : lam ⟨2 * j.1 + 1, by omega⟩ ≤ mu ⟨2 * j.1, by omega⟩ :=
      hs.2 ⟨2 * j.1, by omega⟩ (by dsimp; omega)
    have h3 : lam ⟨2 * j.1, by omega⟩ = lam ⟨2 * j.1 + 1, by omega⟩ := heven j
    exact le_antisymm h1 (h3 ▸ h2)
  have hmu_last : mu ⟨2 * k, by omega⟩ = 0 := by
    have h1 := hs.1 ⟨2 * k, by omega⟩
    omega
  unfold finWeight
  rw [sum_fin_two_mul_add_one, sum_fin_two_mul_add_one, finAltSum_two_mul_add_one]
  rw [hlast, hmu_last]
  simp only [Nat.cast_zero, add_zero]
  have hsub :
      (∑ j : Fin k, ((lam ⟨2 * j.1, by omega⟩ : ℤ) + (lam ⟨2 * j.1 + 1, by omega⟩ : ℤ))) -
      (∑ j : Fin k, ((mu ⟨2 * j.1, by omega⟩ : ℤ) + (mu ⟨2 * j.1 + 1, by omega⟩ : ℤ))) =
      ∑ j : Fin k, ((mu ⟨2 * j.1, by omega⟩ : ℤ) - (mu ⟨2 * j.1 + 1, by omega⟩ : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hje : (lam ⟨2 * j.1, by omega⟩ : ℤ) = (lam ⟨2 * j.1 + 1, by omega⟩ : ℤ) := by
      exact_mod_cast heven j
    have hjm : (mu ⟨2 * j.1, by omega⟩ : ℤ) = (lam ⟨2 * j.1, by omega⟩ : ℤ) := by
      exact_mod_cast hmu_even j
    linarith
  linarith

/-- **Horizontal strip box-count for `O'` (even `n = 2*k + 2`, Sec. 4, p. 7):**
    If `λ₀ = p`, `λ_{2j+1} = λ_{2j+2}` for `j < k`, `λ_{2k+1} = 0`, and `λ - μ` is a
    horizontal strip, then `|λ| - |μ| = p - |μ|_a`. -/
theorem horizontalStrip_even_boxCount {k : ℕ} (p : ℕ) (lam mu : Fin (2 * k + 2) → ℕ)
    (hs : HorizontalStrip lam mu)
    (hfirst : lam ⟨0, by omega⟩ = p)
    (hodd : ∀ j : Fin k,
      lam ⟨2 * j.1 + 1, by omega⟩ = lam ⟨2 * j.1 + 2, by omega⟩)
    (hlast : lam ⟨2 * k + 1, by omega⟩ = 0) :
    finWeight lam - finWeight mu = (p : ℤ) - finAltSum mu := by
  have hmu_odd : ∀ j : Fin k, mu ⟨2 * j.1 + 1, by omega⟩ = lam ⟨2 * j.1 + 1, by omega⟩ := by
    intro j
    have hj := j.isLt
    have h1 : mu ⟨2 * j.1 + 1, by omega⟩ ≤ lam ⟨2 * j.1 + 1, by omega⟩ :=
      hs.1 ⟨2 * j.1 + 1, by omega⟩
    have h2 : lam ⟨2 * j.1 + 2, by omega⟩ ≤ mu ⟨2 * j.1 + 1, by omega⟩ :=
      hs.2 ⟨2 * j.1 + 1, by omega⟩ (by dsimp; omega)
    have h3 : lam ⟨2 * j.1 + 1, by omega⟩ = lam ⟨2 * j.1 + 2, by omega⟩ := hodd j
    exact le_antisymm h1 (h3 ▸ h2)
  have hmu_last : mu ⟨2 * k + 1, by omega⟩ = 0 := by
    have h1 := hs.1 ⟨2 * k + 1, by omega⟩
    omega
  -- Peel off index `0` and index `2*k + 1` to expose `k` shifted pairs `(2j+1, 2j+2)`.
  have hsplit : ∀ f : Fin (2 * k + 2) → ℤ,
      (∑ i : Fin (2 * k + 2), f i) =
        f ⟨0, by omega⟩ +
          (∑ j : Fin k, (f ⟨2 * j.1 + 1, by omega⟩ + f ⟨2 * j.1 + 2, by omega⟩)) +
          f ⟨2 * k + 1, by omega⟩ := by
    intro f
    rw [Fin.sum_univ_succ]
    have htail : (∑ i : Fin (2 * k + 1), f i.succ) =
        (∑ j : Fin k, (f ⟨2 * j.1 + 1, by omega⟩ + f ⟨2 * j.1 + 2, by omega⟩)) +
          f ⟨2 * k + 1, by omega⟩ := by
      rw [sum_fin_two_mul_add_one]
      rfl
    rw [htail]
    have hf0 : f 0 = f ⟨0, by omega⟩ := rfl
    linarith
  unfold finWeight
  rw [hsplit (fun i => (lam i : ℤ)), hsplit (fun i => (mu i : ℤ))]
  rw [hfirst, hlast, hmu_last]
  simp only [Nat.cast_zero, add_zero]
  have halt : finAltSum mu =
      (mu ⟨0, by omega⟩ : ℤ) -
        ∑ j : Fin k, ((mu ⟨2 * j.1 + 1, by omega⟩ : ℤ) - (mu ⟨2 * j.1 + 2, by omega⟩ : ℤ)) := by
    unfold finAltSum
    rw [Fin.sum_univ_succ]
    have htail : ∑ i : Fin (2 * k + 1), (-1 : ℤ) ^ i.succ.1 * (mu i.succ : ℤ) =
        -(∑ j : Fin k, ((mu ⟨2 * j.1 + 1, by omega⟩ : ℤ) - (mu ⟨2 * j.1 + 2, by omega⟩ : ℤ))) := by
      rw [sum_fin_two_mul_add_one]
      have hlast0 : (-1 : ℤ) ^ (⟨2 * k, by omega⟩ : Fin (2 * k + 1)).succ.1 *
          (mu (⟨2 * k, by omega⟩ : Fin (2 * k + 1)).succ : ℤ) = 0 := by
        change (-1 : ℤ) ^ (2 * k + 1) * (mu ⟨2 * k + 1, by omega⟩ : ℤ) = 0
        rw [hmu_last]
        simp
      rw [hlast0, add_zero, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have ho : (-1 : ℤ) ^ (2 * j.1 + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
      have he : (-1 : ℤ) ^ (2 * j.1 + 2) = 1 := by
        have h2 : 2 * j.1 + 2 = 2 * (j.1 + 1) := by omega
        rw [h2, pow_mul]
        norm_num
      change (-1 : ℤ) ^ (2 * j.1 + 1) * (mu ⟨2 * j.1 + 1, by omega⟩ : ℤ) +
          (-1 : ℤ) ^ (2 * j.1 + 2) * (mu ⟨2 * j.1 + 2, by omega⟩ : ℤ) =
        -((mu ⟨2 * j.1 + 1, by omega⟩ : ℤ) - (mu ⟨2 * j.1 + 2, by omega⟩ : ℤ))
      rw [ho, he]
      ring
    simp only [Fin.val_zero, pow_zero, one_mul]
    rw [htail]
    have hm0 : (mu 0 : ℤ) = (mu ⟨0, by omega⟩ : ℤ) := rfl
    linarith
  have hdiff :
      (∑ j : Fin k, ((lam ⟨2 * j.1 + 1, by omega⟩ : ℤ) + (lam ⟨2 * j.1 + 2, by omega⟩ : ℤ))) -
      (∑ j : Fin k, ((mu ⟨2 * j.1 + 1, by omega⟩ : ℤ) + (mu ⟨2 * j.1 + 2, by omega⟩ : ℤ))) =
      ∑ j : Fin k, ((mu ⟨2 * j.1 + 1, by omega⟩ : ℤ) - (mu ⟨2 * j.1 + 2, by omega⟩ : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hjo : (lam ⟨2 * j.1 + 1, by omega⟩ : ℤ) = (lam ⟨2 * j.1 + 2, by omega⟩ : ℤ) := by
      exact_mod_cast hodd j
    have hjm : (mu ⟨2 * j.1 + 1, by omega⟩ : ℤ) = (lam ⟨2 * j.1 + 1, by omega⟩ : ℤ) := by
      exact_mod_cast hmu_odd j
    linarith
  linarith

end HorizontalStrips

-- ============================================================================
-- Section 3: Parafermion W±(p) & Paraboson V±(p) Parity Eigenvalues
-- ============================================================================

section ParityEigenvalues

/-- **Eqs. (4.10)–(4.11) of Stoilova–Van der Jeugt (2026):**
    Parity eigenvalue on `W±(p)` for `so(2n + 2) ⊃ so(2n + 1)`:
    `±(-1)^n (p - 2|μ|_a)` (`sign = true` for `W+(p)`, `false` for `W-(p)`). -/
def parafermionParityEig (sign : Bool) (n p : ℕ) (μ : Fin n → ℕ) : ℤ :=
  (if sign then (1 : ℤ) else -1) * (-1 : ℤ) ^ n * ((p : ℤ) - 2 * finAltSum μ)

/-- **Eq. (6.2) of Stoilova–Van der Jeugt (2026):**
    Parity eigenvalue on `V±(p)` for `osp(2|2n) ⊃ osp(1|2n)`:
    `±(p - 2|μ'|_a) = ±(p - 2 * #(odd parts of μ))`. -/
def parabosonParityEig (sign : Bool) (p : ℕ) (μ : List ℕ) : ℤ :=
  (if sign then (1 : ℤ) else -1) * ((p : ℤ) - 2 * (oddCount μ : ℤ))

theorem parafermionParityEig_sign_flip (sign : Bool) (n p : ℕ) (μ : Fin n → ℕ) :
    parafermionParityEig (!sign) n p μ = -parafermionParityEig sign n p μ := by
  cases sign <;> simp [parafermionParityEig]

theorem parabosonParityEig_sign_flip (sign : Bool) (p : ℕ) (μ : List ℕ) :
    parabosonParityEig (!sign) p μ = -parabosonParityEig sign p μ := by
  cases sign <;> simp [parabosonParityEig]

/-- **Spectrum Bounds for Parafermion `W±(p)`:**
    If `μ` is antitone and bounded above by `p`, then `-p ≤ P_eig ≤ p`. -/
theorem parafermionParityEig_bounds (sign : Bool) {n : ℕ} (p : ℕ) (μ : Fin n → ℕ)
    (hμ : Antitone μ) (hmax : ∀ i : Fin n, μ i ≤ p) :
    -(p : ℤ) ≤ parafermionParityEig sign n p μ ∧
      parafermionParityEig sign n p μ ≤ (p : ℤ) := by
  have hb := finAltSum_bounds μ hμ
  have hlo : 0 ≤ finAltSum μ := hb.1
  have hhi : finAltSum μ ≤ (p : ℤ) := by
    by_cases hn : n = 0
    · subst hn
      simp [finAltSum]
    · have h0 : 0 < n := Nat.pos_of_ne_zero hn
      have h1 := hb.2 hn h0
      have h2 : (μ ⟨0, h0⟩ : ℤ) ≤ (p : ℤ) := by exact_mod_cast hmax ⟨0, h0⟩
      linarith
  have hcore : -(p : ℤ) ≤ (p : ℤ) - 2 * finAltSum μ ∧
      (p : ℤ) - 2 * finAltSum μ ≤ (p : ℤ) := by
    constructor <;> linarith
  have hpow : (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 := by
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · left; obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h0; simp [pow_mul]
    · right; obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      rw [hk, pow_add, pow_mul]; norm_num
  unfold parafermionParityEig
  cases sign <;> rcases hpow with hp | hp <;> simp only [hp, ↓reduceIte, Bool.false_eq_true] <;>
    constructor <;> linarith

/-- **Mod-2 Parity Congruence for Parafermion `W±(p)`:**
    Every `P`-eigenvalue is congruent to `p` modulo `2`. -/
theorem parafermionParityEig_modEq (sign : Bool) (n p : ℕ) (μ : Fin n → ℕ) :
    parafermionParityEig sign n p μ ≡ (p : ℤ) [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]
  have hpow : (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 := by
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · left; obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h0; simp [pow_mul]
    · right; obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      rw [hk, pow_add, pow_mul]; norm_num
  unfold parafermionParityEig
  cases sign <;> rcases hpow with hp | hp <;> simp only [hp, ↓reduceIte, Bool.false_eq_true]
  · refine ⟨(p : ℤ) - finAltSum μ, ?_⟩; ring
  · refine ⟨finAltSum μ, ?_⟩; ring
  · refine ⟨finAltSum μ, ?_⟩; ring
  · refine ⟨(p : ℤ) - finAltSum μ, ?_⟩; ring

/-- **Mod-2 Parity Congruence for Paraboson `V±(p)` (Sec. 6, p. 11):**
    Every `P`-eigenvalue in `V±(p)` is congruent to `p` modulo `2`. -/
theorem parabosonParityEig_modEq (sign : Bool) (p : ℕ) (μ : List ℕ) :
    parabosonParityEig sign p μ ≡ (p : ℤ) [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]
  unfold parabosonParityEig
  cases sign <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨(p : ℤ) - (oddCount μ : ℤ), ?_⟩; ring
  · refine ⟨(oddCount μ : ℤ), ?_⟩; ring

/-- **KMS / Generating-Function Exponent Law (Eq. 6.5):**
    `p - 2|μ'|_a = p - n + ∑_{i=1}^n (-1)^{μ_i}` for `μ.length = n`. -/
theorem parabosonParityEig_pos_eq_length_add_signSum (p : ℕ) (μ : List ℕ) :
    parabosonParityEig true p μ = (p : ℤ) - (μ.length : ℤ) + signSum μ := by
  unfold parabosonParityEig
  simp only [↓reduceIte]
  have h := two_mul_oddCount_eq_length_sub_signSum μ
  linarith

end ParityEigenvalues

-- ============================================================================
-- Section 4: Concrete Paraboson Generating-Function Witnesses (Sec. 6, p. 11)
-- ============================================================================

section ConcreteWitnesses

/-- `p = 1` (ordinary 3D boson): `μ = [1,0,0]` gives `P⁻¹`, `μ = [2,0,0]` gives `P⁺¹`. -/
theorem witness_paraboson_p1_deg1 :
    parabosonParityEig true 1 [1, 0, 0] = -1 := by
  decide

theorem witness_paraboson_p1_deg2 :
    parabosonParityEig true 1 [2, 0, 0] = 1 := by
  decide

/-- `p = 2`: `μ = [1,0,0]` gives `P⁰ = 1` (eigenvalue `0`), `μ = [1,1,0]` gives `P⁻²`. -/
theorem witness_paraboson_p2_deg1 :
    parabosonParityEig true 2 [1, 0, 0] = 0 := by
  decide

theorem witness_paraboson_p2_deg2_11 :
    parabosonParityEig true 2 [1, 1, 0] = -2 := by
  decide

/-- `p = 3`: `μ = [1,1,1]` gives `P^(3 - 6) = P⁻³`, `μ = [2,1,0]` gives `P^(3 - 2) = P¹`. -/
theorem witness_paraboson_p3_111 :
    parabosonParityEig true 3 [1, 1, 1] = -3 := by
  decide

theorem witness_paraboson_p3_210 :
    parabosonParityEig true 3 [2, 1, 0] = 1 := by
  decide

/-- Concrete `so(2n+2)` parafermion `W+(p)` witness: `n = 3, p = 3, μ = (3, 1, 1)` gives `|μ|_a = 3`, `P_eig = 3`. -/
theorem witness_parafermion_wplus_n3_p3 :
    parafermionParityEig true 3 3 ![3, 1, 1] = 3 := by
  decide

end ConcreteWitnesses

end InfoGeometry.Superalgebra.StoilovaParityCharacter2026

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Convex.Combination
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Tree.Basic

/-!
# Marginals on a finite chart of ordered binary parses

Each leaf consumes one token. The chart records half-open intervals and
forgets the labels at internal nodes. A finite forest specifies the allowed
trees. Probability weights may come from any distribution on that forest.
No grammar normalization or inside–outside algorithm is needed here.
-/

namespace InfoGeometry.LLM.ParseMarginals

open Finset

variable {α D : Type*} {n : ℕ}

/-- All constituent intervals in the tree starting at boundary `k`. -/
def spans : BinaryTree α → ℕ → Finset (ℕ × ℕ)
  | .nil, k => {(k, k + 1)}
  | .node _ l r, k => insert (k, k + (l.numLeaves + r.numLeaves))
      (spans l k ∪ spans r (k + l.numLeaves))

/-- Crossing requires strict interleaving, excluding touching and nesting. -/
def Crosses (p q : ℕ × ℕ) : Prop :=
  (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) ∨
  (q.1 < p.1 ∧ p.1 < q.2 ∧ q.2 < p.2)

theorem span_bounds (T : BinaryTree α) (k : ℕ) {p : ℕ × ℕ} (hp : p ∈ spans T k) :
    k ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ k + T.numLeaves := by
  induction T generalizing k with
  | nil =>
    simp only [spans, mem_singleton] at hp
    simp [hp]
  | node a l r ihl ihr =>
    simp only [spans, mem_insert, mem_union] at hp
    rw [BinaryTree.numLeaves]
    rcases hp with rfl | hp | hp
    · have hl := l.numLeaves_pos
      dsimp only
      omega
    · have hl := ihl k hp
      omega
    · have hr := ihr (k + l.numLeaves) hp
      omega

/-- Noncrossing is a consequence of the ordered binary tree recursion. -/
theorem noncrossing (T : BinaryTree α) (k : ℕ) {p q : ℕ × ℕ}
    (hp : p ∈ spans T k) (hq : q ∈ spans T k) : ¬ Crosses p q := by
  induction T generalizing k with
  | nil =>
    simp only [spans, mem_singleton] at hp hq
    simp [Crosses, hp, hq]
  | node a l r ihl ihr =>
    have bp := span_bounds (.node a l r) k hp
    have bq := span_bounds (.node a l r) k hq
    rw [BinaryTree.numLeaves] at bp bq
    simp only [spans, mem_insert, mem_union] at hp hq
    rcases hp with hp | hp
    · rw [hp]
      simp only [Crosses]
      omega
    rcases hq with hq | hq
    · rw [hq]
      simp only [Crosses]
      omega
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact ihl k hp hq
    · have bl := span_bounds l k hp
      have br := span_bounds r (k + l.numLeaves) hq
      unfold Crosses
      omega
    · have br := span_bounds r (k + l.numLeaves) hp
      have bl := span_bounds l k hq
      unfold Crosses
      omega
    · exact ihr (k + l.numLeaves) hp hq

theorem root_mem (T : BinaryTree α) (k : ℕ) : (k, k + T.numLeaves) ∈ spans T k := by
  cases T <;> simp [spans]

theorem first_leaf_mem (T : BinaryTree α) (k : ℕ) : (k, k + 1) ∈ spans T k := by
  induction T with
  | nil => simp [spans]
  | node _ _ _ ih _ =>
    rw [spans]
    exact mem_insert_of_mem (mem_union_left _ ih)

/-- A chart on `n` tokens is indexed by pairs of token boundaries. -/
abbrev Cell (n : ℕ) := Fin (n + 1) × Fin (n + 1)

def endpoints (p : Cell n) : ℕ × ℕ := (p.1.val, p.2.val)

noncomputable def incidence (T : {t : BinaryTree α // t.numLeaves = n}) (p : Cell n) : ℝ :=
  if endpoints p ∈ spans T.val 0 then 1 else 0

variable (F : D → {t : BinaryTree α // t.numLeaves = n})

/-- The feasible chart is the convex hull of the forest's incidence vectors. -/
noncomputable def chart : Set (Cell n → ℝ) :=
  convexHull ℝ (Set.range (fun d => incidence (F d)))

/-- Crossing spans are mutually exclusive throughout the convex hull.
A mixture can give both positive probability, but their sum is at most one. -/
theorem crossing_bound {x : Cell n → ℝ} (hx : x ∈ chart F)
    (p q : Cell n) (hpq : Crosses (endpoints p) (endpoints q)) :
    x p + x q ≤ 1 := by
  have hc : Convex ℝ {y : Cell n → ℝ | y p + y q ≤ 1} := by
    intro y hy z hz a b ha hb hab
    change y p + y q ≤ 1 at hy
    change z p + z q ≤ 1 at hz
    change a * y p + b * z p + (a * y q + b * z q) ≤ 1
    rw [add_add_add_comm, ← mul_add, ← mul_add]
    exact (add_le_add (mul_le_mul_of_nonneg_left hy ha)
      (mul_le_mul_of_nonneg_left hz hb)).trans_eq (by rw [mul_one, mul_one, hab])
  unfold chart at hx
  refine convexHull_min ?_ hc hx
  rintro _ ⟨d, rfl⟩
  change incidence (F d) p + incidence (F d) q ≤ 1
  by_cases hp : endpoints p ∈ spans (F d).val 0
  · have hq : endpoints q ∉ spans (F d).val 0 :=
      fun h => noncrossing _ _ hp h hpq
    simp [incidence, hp, hq]
  · simp only [incidence, if_neg hp, zero_add]
    split
    · exact le_rfl
    · exact zero_le_one

variable [Fintype D] (w : D → ℝ)

/-- Averaging with the posterior weights gives span marginals. -/
noncomputable def marginal : Cell n → ℝ := ∑ d, w d • incidence (F d)

theorem marginal_mem (hw : ∀ d, 0 ≤ w d) (hs : ∑ d, w d = 1) :
    marginal F w ∈ chart F :=
  mem_convexHull_of_exists_fintype w (fun d => incidence (F d)) hw hs
    (fun d => ⟨d, rfl⟩) rfl

theorem marginal_nonneg (hw : ∀ d, 0 ≤ w d) (p : Cell n) : 0 ≤ marginal F w p := by
  simp only [marginal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine sum_nonneg fun d _ => mul_nonneg (hw d) ?_
  unfold incidence
  split
  · exact zero_le_one
  · exact le_rfl

theorem marginal_eq_one (hs : ∑ d, w d = 1) (p : Cell n)
    (h : ∀ d, endpoints p ∈ spans (F d).val 0) : marginal F w p = 1 := by
  simp only [marginal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Eq.trans (Finset.sum_congr rfl ?_) hs
  intro d _
  rw [incidence, if_pos (h d), mul_one]

/-- The first leaf and the root have the same left boundary. For at least
two tokens these are distinct chart cells, each of probability one. -/
theorem first_row_gt_one (hw : ∀ d, 0 ≤ w d) (hs : ∑ d, w d = 1) (hn : 2 ≤ n) :
    1 < ∑ j : Fin (n + 1), marginal F w (0, j) := by
  let l : Fin (n + 1) := ⟨1, by omega⟩
  let r := Fin.last n
  have hne : l ≠ r := by
    intro he
    have hval : 1 = n := congrArg Fin.val he
    exact (show 1 < n from hn).ne hval
  have hl : marginal F w (0, l) = 1 :=
    marginal_eq_one F w hs _ (fun d => first_leaf_mem (F d).val 0)
  have hr : marginal F w (0, r) = 1 := by
    apply marginal_eq_one F w hs
    intro d
    have h := root_mem (F d).val 0
    rw [(F d).property, zero_add] at h
    exact h
  have hle : (∑ j ∈ ({l, r} : Finset (Fin (n + 1))), marginal F w (0, j)) ≤
      ∑ j : Fin (n + 1), marginal F w (0, j) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => marginal_nonneg F w hw (0, j)
  rw [sum_pair hne, hl, hr] at hle
  exact (lt_add_of_pos_right _ zero_lt_one).trans_le hle

end InfoGeometry.LLM.ParseMarginals

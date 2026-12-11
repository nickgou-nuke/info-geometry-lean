/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ReductiveShearCausalPoset
import Mathlib.Order.Antichain
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.FinCases
set_option autoImplicit false

/-!
# Antichains and explicit subdivision paths in the existing twelve-node poset

The carrier, order, and nineteen cover edges are reused unchanged from
`ReductiveShearCausalPoset`. They are exactly the graph also specified by the
noncommutative CRT intake. This file adds its missing finite invariants:
the cover-height partition and exact minimal/maximal bound sets, the width
four and its unique attaining antichain, and failure of a greatest lower
bound for the final two branches.

The nine routes between the three left and three right branch vertices are
native paths in `SimpleGraph.hasse Node`. Their internal vertices are pairwise
disjoint and avoid every branch vertex. These are explicit subdivision data;
this file does not introduce or assert a formal planarity predicate. The
graph's labels do not imply any ring-theoretic theorem.
-/

namespace InfoGeometry.Canonical.ReductiveShearCausalPoset

open Node

/-! ## Cover heights and exact extremal bounds -/

/-- Exactly seventeen covers increase the displayed height by one. -/
theorem card_unit_height_coverEdges :
    (coverEdges.filter fun ab => height ab.2 = height ab.1 + 1).card = 17 := by
  decide

/-- These are exactly the covers that skip a displayed height level. -/
theorem jump_coverEdges_eq :
    (coverEdges.filter fun ab => height ab.2 ≠ height ab.1 + 1) =
      {(a3, a9), (a4, a10)} := by
  decide

/-- Both exceptional covers increase height by exactly two. -/
theorem height_two_coverEdges_eq :
    (coverEdges.filter fun ab => height ab.2 = height ab.1 + 2) =
      {(a3, a9), (a4, a10)} := by
  decide

/-- The two primitive labels have exactly these minimal common upper bounds. -/
theorem minimal_upperBounds_primitives_iff (x : Node) :
    Minimal (fun y => y ∈ upperBounds ({a1, a2} : Set Node)) x ↔
      x = a4 ∨ x = a5 := by
  simp only [Minimal, upperBounds, Set.mem_ofPred_eq]
  cases x <;> decide

/-- The two opposite-operation labels have two incomparable minimal upper bounds. -/
theorem minimal_upperBounds_opposite_operations_iff (x : Node) :
    Minimal (fun y => y ∈ upperBounds ({a4, a5} : Set Node)) x ↔
      x = a8 ∨ x = a10 := by
  simp only [Minimal, upperBounds, Set.mem_ofPred_eq]
  cases x <;> decide

/-- The final branches have exactly three maximal common lower bounds. -/
theorem maximal_lowerBounds_final_pair_iff (x : Node) :
    Maximal (fun y => y ∈ lowerBounds ({a9, a10} : Set Node)) x ↔
      x = a3 ∨ x = a4 ∨ x = a5 := by
  simp only [Maximal, lowerBounds, Set.mem_ofPred_eq]
  cases x <;> decide

/-- Four chains partition the carrier; the last two are singleton chains. -/
def chainIndex : Node → Fin 4
  | a0 | a1 | a3 | a7 | a10 | a11 => 0
  | a2 | a4 | a8 | a9 => 1
  | a5 => 2
  | a6 => 3

theorem comparable_of_chainIndex_eq (a b : Node) :
    chainIndex a = chainIndex b → a ≤ b ∨ b ≤ a := by
  cases a <;> cases b <;> decide

theorem chainIndex_eq_two_iff (a : Node) : chainIndex a = 2 ↔ a = a5 := by
  cases a <;> decide

theorem chainIndex_eq_three_iff (a : Node) : chainIndex a = 3 ↔ a = a6 := by
  cases a <;> decide

/-- Restricting the four-chain partition to an antichain is injective. -/
theorem chainIndex_injOn_antichain (s : Finset Node)
    (hs : IsAntichain (· ≤ ·) (s : Set Node)) : Set.InjOn chainIndex (s : Set Node) := by
  intro a ha b hb hab
  obtain h | h := comparable_of_chainIndex_eq a b hab
  · exact hs.eq ha hb h
  · exact hs.eq' ha hb h

/-- The four-chain partition bounds every antichain, without enumerating
all subsets of the carrier. -/
theorem antichain_card_le_four (s : Finset Node)
    (hs : IsAntichain (· ≤ ·) (s : Set Node)) : s.card ≤ 4 := by
  calc
    s.card = (s.image chainIndex).card :=
      (Finset.card_image_of_injOn (chainIndex_injOn_antichain s hs)).symm
    _ ≤ (Finset.univ : Finset (Fin 4)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = 4 := by decide

/-- The four pairwise incomparable middle vertices. -/
def middleFour : Finset Node := {a3, a4, a5, a6}

theorem middleFour_card : middleFour.card = 4 := by decide

theorem middleFour_isAntichain :
    IsAntichain (· ≤ ·) (middleFour : Set Node) := by
  unfold IsAntichain Set.Pairwise
  intro x hx y hy hxy
  change x ∈ middleFour at hx
  change y ∈ middleFour at hy
  simp only [middleFour, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl <;>
    first | exact False.elim (hxy rfl) | simp [le_iff_mem_lowerIdeal, lowerIdeal]

private theorem mem_middleFour_of_comparisons (a : Node)
    (h5l : a ≤ a5 → a = a5) (h5r : a5 ≤ a → a = a5)
    (h6l : a ≤ a6 → a = a6) (h6r : a6 ≤ a → a = a6) : a ∈ middleFour := by
  revert h5l h5r h6l h6r
  cases a <;> decide

/-- A maximum-size antichain meets both singleton chains, forcing its
remaining vertices to be exactly `a3` and `a4`. -/
theorem antichain_eq_middleFour_of_card_eq_four (s : Finset Node)
    (hs : IsAntichain (· ≤ ·) (s : Set Node)) (hcard : s.card = 4) :
    s = middleFour := by
  have himage : s.image chainIndex = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn (chainIndex_injOn_antichain s hs), hcard]
    decide
  have h5 : a5 ∈ s := by
    have hmem : (2 : Fin 4) ∈ s.image chainIndex := by rw [himage]; simp
    obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hmem
    exact (chainIndex_eq_two_iff a).mp heq ▸ ha
  have h6 : a6 ∈ s := by
    have hmem : (3 : Fin 4) ∈ s.image chainIndex := by rw [himage]; simp
    obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hmem
    exact (chainIndex_eq_three_iff a).mp heq ▸ ha
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    exact mem_middleFour_of_comparisons a
      (hs.eq ha h5) (hs.eq' ha h5) (hs.eq ha h6) (hs.eq' ha h6)
  · rw [middleFour_card, hcard]

/-- This states both the exact width and the unique attaining antichain. -/
theorem antichain_card_eq_four_iff (s : Finset Node)
    (hs : IsAntichain (· ≤ ·) (s : Set Node)) :
    s.card = 4 ↔ s = middleFour := by
  constructor
  · exact antichain_eq_middleFour_of_card_eq_four s hs
  · rintro rfl
    exact middleFour_card

/-- The final branches have three incomparable maximal common lower bounds,
so their meet does not exist in this partial order. -/
theorem final_pair_no_glb : ¬ ∃ x : Node, IsGLB ({a9, a10} : Set Node) x := by
  simp only [IsGLB, IsGreatest, upperBounds, lowerBounds, Set.mem_ofPred_eq]
  decide

/-- Left branch vertices of the explicit `K₃,₃` subdivision routes. -/
def k33Left : Fin 3 → Node
  | 0 => a1
  | 1 => a2
  | 2 => a9

/-- Right branch vertices of the same routes. -/
def k33Right : Fin 3 → Node
  | 0 => a3
  | 1 => a4
  | 2 => a5

theorem k33Left_injective : Function.Injective k33Left := by decide

theorem k33Right_injective : Function.Injective k33Right := by decide

theorem k33_branches_disjoint :
    Disjoint (Finset.univ.image k33Left) (Finset.univ.image k33Right) := by decide

private theorem hasse_forward (a b : Node) (h : Edge a b) :
    (SimpleGraph.hasse Node).Adj a b := Or.inl ((edge_iff_covBy a b).mp h)

private theorem hasse_backward (a b : Node) (h : Edge b a) :
    (SimpleGraph.hasse Node).Adj a b := Or.inr ((edge_iff_covBy b a).mp h)

/-- All nine branch-to-branch walks. The three nonsingle-edge routes are
`a2-a6-a7-a3`, `a9-a11-a10-a4`, and `a9-a8-a5`. -/
def k33Walk : (i j : Fin 3) →
    (SimpleGraph.hasse Node).Walk (k33Left i) (k33Right j)
  | 0, 0 => .cons (hasse_forward a1 a3 (by decide)) .nil
  | 0, 1 => .cons (hasse_forward a1 a4 (by decide)) .nil
  | 0, 2 => .cons (hasse_forward a1 a5 (by decide)) .nil
  | 1, 0 => .cons (hasse_forward a2 a6 (by decide))
      (.cons (hasse_forward a6 a7 (by decide))
        (.cons (hasse_backward a7 a3 (by decide)) .nil))
  | 1, 1 => .cons (hasse_forward a2 a4 (by decide)) .nil
  | 1, 2 => .cons (hasse_forward a2 a5 (by decide)) .nil
  | 2, 0 => .cons (hasse_backward a9 a3 (by decide)) .nil
  | 2, 1 => .cons (hasse_forward a9 a11 (by decide))
      (.cons (hasse_backward a11 a10 (by decide))
        (.cons (hasse_backward a10 a4 (by decide)) .nil))
  | 2, 2 => .cons (hasse_backward a9 a8 (by decide))
      (.cons (hasse_backward a8 a5 (by decide)) .nil)

/-- Each displayed walk is a native simple path, proved from its support. -/
theorem k33Walk_isPath (i j : Fin 3) : (k33Walk i j).IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  fin_cases i <;> fin_cases j <;> decide

theorem k33Walk_length_pos (i j : Fin 3) : 0 < (k33Walk i j).length := by
  fin_cases i <;> fin_cases j <;> decide

/-- The actual internal vertices, obtained by removing the two endpoints
from the native walk support. -/
def k33Interior (i j : Fin 3) : Finset Node :=
  ((k33Walk i j).support.dropLast.tail).toFinset

private theorem k33Interior_empty_or (p : Fin 3 × Fin 3) :
    k33Interior p.1 p.2 = ∅ ∨ p = (1, 0) ∨ p = (2, 1) ∨ p = (2, 2) := by
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> first | exact Or.inl (by decide) | simp

/-- Distinct routes have disjoint internal-vertex sets. -/
theorem k33Interior_pairwise_disjoint :
    Pairwise (fun p q : Fin 3 × Fin 3 =>
      Disjoint (k33Interior p.1 p.2) (k33Interior q.1 q.2)) := by
  intro p q hpq
  rcases k33Interior_empty_or p with hp | rfl | rfl | rfl
  · simp [hp]
  all_goals
    rcases k33Interior_empty_or q with hq | rfl | rfl | rfl
    · simp [hq]
    all_goals first | exact False.elim (hpq rfl) | decide

/-- No internal vertex is one of the six branch vertices. -/
theorem k33Interior_disjoint_branches (i j : Fin 3) :
    Disjoint (k33Interior i j)
      (Finset.univ.image k33Left ∪ Finset.univ.image k33Right) := by
  fin_cases i <;> fin_cases j <;> decide

end InfoGeometry.Canonical.ReductiveShearCausalPoset

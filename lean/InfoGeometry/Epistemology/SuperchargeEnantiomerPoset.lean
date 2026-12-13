/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Cover
import Mathlib.Order.Bounds.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option autoImplicit false

/-!
# Finite order underlying the supplied supercharge–enantiomer diagram

This module formalizes only the 12-node combinatorial diagram and its listed
cover relation. Node labels do not establish the analytic or physical claims
associated with them. The supplied longest-chain labels are strictly
increasing along the order but are not a graded rank: `A3 ⋖ A9` skips a level.
-/

namespace InfoGeometry.Epistemology.SuperchargeEnantiomerPoset

/-- The twelve labels in the supplied diagram. -/
inductive Node where
  | A0 | A1 | A2 | A3 | A4 | A5 | A6 | A7 | A8 | A9 | A10 | A11
  deriving DecidableEq, Repr

open Node

instance : Fintype Node where
  elems := {A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11}
  complete v := by cases v <;> decide

/-- The immediate predecessors, transcribed from the 19 listed covers. -/
def predecessors : Node → Finset Node
  | A0 => ∅
  | A1 | A2 => {A0}
  | A3 => {A1}
  | A4 | A5 => {A1, A2}
  | A6 => {A2}
  | A7 => {A3, A5, A6}
  | A8 => {A4, A5}
  | A9 => {A3, A8}
  | A10 => {A4, A7}
  | A11 => {A9, A10}

/-- An edge in the displayed orientation. -/
def Edge (a b : Node) : Prop := a ∈ predecessors b

instance : DecidableRel Edge := fun _ _ => inferInstanceAs (Decidable (_ ∈ _))

/-- Reflexive ancestor table for the transitive closure of the listed edges. -/
def ancestors : Node → Finset Node
  | A0 => {A0}
  | A1 => {A0, A1}
  | A2 => {A0, A2}
  | A3 => {A0, A1, A3}
  | A4 => {A0, A1, A2, A4}
  | A5 => {A0, A1, A2, A5}
  | A6 => {A0, A2, A6}
  | A7 => {A0, A1, A2, A3, A5, A6, A7}
  | A8 => {A0, A1, A2, A4, A5, A8}
  | A9 => {A0, A1, A2, A3, A4, A5, A8, A9}
  | A10 => {A0, A1, A2, A3, A4, A5, A6, A7, A10}
  | A11 => Finset.univ

set_option maxRecDepth 4096 in
instance : PartialOrder Node where
  le a b := a ∈ ancestors b
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableLE Node := fun a b => inferInstanceAs (Decidable (a ∈ ancestors b))
instance : DecidableLT Node := fun a b => inferInstanceAs (Decidable (a ≤ b ∧ ¬ b ≤ a))

/-- The supplied longest-chain labels, used only as a monotone height. -/
def height : Node → ℕ
  | A0 => 0
  | A1 | A2 => 1
  | A3 | A4 | A5 | A6 => 2
  | A7 | A8 => 3
  | A9 | A10 => 4
  | A11 => 5

theorem card_nodes : Fintype.card Node = 12 := by decide

theorem card_cover_edges : (Finset.univ.sum fun b : Node => (predecessors b).card) = 19 := by
  decide

set_option maxRecDepth 4096 in
theorem height_strictMono : StrictMono height := by decide

set_option maxRecDepth 4096 in
theorem edge_iff_covBy : ∀ a b : Node, Edge a b ↔ a ⋖ b := by
  unfold CovBy
  decide

private theorem predecessor_step :
    ∀ a b : Node, a < b → ∃ p : Node, a ≤ p ∧ Edge p b := by
  decide

/-- The ancestor table is exactly reflexive-transitive edge reachability. -/
theorem le_iff_reflTransGen (a b : Node) :
    a ≤ b ↔ Relation.ReflTransGen Edge a b := by
  constructor
  · intro hab
    generalize hn : height b = n
    induction n using Nat.strong_induction_on generalizing a b with
    | ind n ih =>
      by_cases heq : a = b
      · subst a
        exact Relation.ReflTransGen.refl
      · have hlt : a < b := lt_of_le_of_ne hab heq
        obtain ⟨p, hap, hpb⟩ := predecessor_step a b hlt
        have hp : height p < n := by
          rw [← hn]
          exact height_strictMono ((edge_iff_covBy p b).mp hpb).1
        exact Relation.ReflTransGen.tail (ih (height p) hp a p hap rfl) hpb
  · intro h
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => exact le_trans ih ((edge_iff_covBy _ _).mp h).1.le

instance : OrderBot Node where
  bot := A0
  bot_le := by decide

instance : OrderTop Node where
  top := A11
  le_top := by decide

/-- Every listed incoming edge set is an antichain. -/
theorem incoming_predecessors_antichain :
    ∀ a b v : Node, Edge a v → Edge b v → a ≤ b → a = b := by decide

/-- The four middle nodes form an antichain of cardinality four. -/
def middleAntichain : Finset Node := {A3, A4, A5, A6}

theorem middleAntichain_card : middleAntichain.card = 4 := by decide

theorem middleAntichain_pairwise_incomparable :
    ∀ ⦃a b : Node⦄, a ∈ middleAntichain → b ∈ middleAntichain → a ≠ b → ¬ a ≤ b := by
  decide

/-- The four chains in the supplied Dilworth partition, indexed by `Fin 4`. -/
def chainClass : Node → Fin 4
  | A0 | A1 | A3 | A9 | A11 => 0
  | A2 | A4 | A8 => 1
  | A5 | A7 | A10 => 2
  | A6 => 3

/-- Nodes assigned to one chain by `chainClass` are comparable. -/
theorem same_chain_comparable :
    ∀ a b : Node, chainClass a = chainClass b → a ≤ b ∨ b ≤ a := by
  decide

/-- Every antichain has at most one element in each chain of the partition. -/
def IsAntichain (s : Finset Node) : Prop :=
  ∀ ⦃a b : Node⦄, a ∈ s → b ∈ s → a ≠ b → ¬ a ≤ b

/-- The four-chain partition proves the matching upper bound on antichain size. -/
theorem antichain_card_le_four (s : Finset Node) (hs : IsAntichain s) : s.card ≤ 4 := by
  have hmap : Set.MapsTo chainClass (s : Set Node)
      ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) := by
    intro x hx
    simp
  have hinj : (s : Set Node).InjOn chainClass := by
    intro a ha b hb hab
    by_contra hne
    rcases same_chain_comparable a b hab with h | h
    · exact (hs ha hb hne) h
    · exact (hs hb ha (Ne.symm hne)) h
  calc
    s.card ≤ Finset.univ.card := Finset.card_le_card_of_injOn chainClass hmap hinj
    _ = 4 := by decide

theorem middleAntichain_isAntichain : IsAntichain middleAntichain := by
  intro a b ha hb hne
  exact middleAntichain_pairwise_incomparable ha hb hne

/-- Width four, expressed by a universal upper bound and an attained antichain. -/
theorem max_antichain_cardinality_eq_four :
    (∀ s : Finset Node, IsAntichain s → s.card ≤ 4) ∧
      ∃ s : Finset Node, IsAntichain s ∧ s.card = 4 := by
  exact ⟨fun s hs => antichain_card_le_four s hs,
    ⟨middleAntichain, middleAntichain_isAntichain, middleAntichain_card⟩⟩

/-- The common upper bounds of A4 and A5 are exactly A8, A9, A10, and A11. -/
theorem common_upper_bounds_A4_A5 (u : Node) :
    A4 ≤ u ∧ A5 ≤ u ↔ u = A8 ∨ u = A9 ∨ u = A10 ∨ u = A11 := by
  cases u <;> decide

/-- The two minimal common upper bounds are exactly A8 and A10. -/
theorem minimal_upper_bounds_A4_A5 (u : Node) :
    (A4 ≤ u ∧ A5 ≤ u ∧
      ∀ v : Node, (A4 ≤ v ∧ A5 ≤ v) → v ≤ u → u ≤ v) ↔
      u = A8 ∨ u = A10 := by
  cases u <;> decide

/-- The common lower bounds of A9 and A10 are exactly A0 through A5. -/
theorem common_lower_bounds_A9_A10 (l : Node) :
    l ≤ A9 ∧ l ≤ A10 ↔ l = A0 ∨ l = A1 ∨ l = A2 ∨ l = A3 ∨ l = A4 ∨ l = A5 := by
  cases l <;> decide

/-- The three maximal common lower bounds are exactly A3, A4, and A5. -/
theorem maximal_lower_bounds_A9_A10 (l : Node) :
    (l ≤ A9 ∧ l ≤ A10 ∧
      ∀ v : Node, (v ≤ A9 ∧ v ≤ A10) → l ≤ v → v ≤ l) ↔
      l = A3 ∨ l = A4 ∨ l = A5 := by
  cases l <;> decide

/-- The listed diagram has no join of A4 and A5. -/
theorem no_join_A4_A5 :
    ¬ ∃ j : Node, A4 ≤ j ∧ A5 ≤ j ∧ ∀ u : Node, (A4 ≤ u ∧ A5 ≤ u) → j ≤ u := by
  decide

/-- The listed diagram has no meet of A9 and A10. -/
theorem no_meet_A9_A10 :
    ¬ ∃ m : Node, m ≤ A9 ∧ m ≤ A10 ∧ ∀ l : Node, (l ≤ A9 ∧ l ≤ A10) → l ≤ m := by
  decide

theorem join_A9_A10 :
    A9 ≤ A11 ∧ A10 ≤ A11 ∧ ∀ u : Node, (A9 ≤ u ∧ A10 ≤ u) → A11 ≤ u := by
  decide

/-- A3-to-A9 is a cover despite the supplied height difference of two. -/
theorem A3_cover_A9 : A3 ⋖ A9 := by
  exact (edge_iff_covBy A3 A9).mp (by decide)

theorem A3_A9_height_gap : height A9 = height A3 + 2 := by decide

end InfoGeometry.Epistemology.SuperchargeEnantiomerPoset

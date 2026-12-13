/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Logic.Relation
import Mathlib.Order.Cover
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Antichain
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
set_option autoImplicit false

/-!
# The twelve-node anomaly-bridge dependency diagram

This module checks the finite diagram supplied in the anomaly-bridge intake.
Its vertex labels do not assert implications between the operator, index, or
cohomology claims attached to them. Those implications require separate owner
theorems.

The nineteen input edges are exactly the covers of a bounded partial order.
The displayed height is strictly monotone, but the order admits no rank that
increases by one on every cover. Its width is four, with a unique antichain of
that cardinality, and it is not a lattice. Two explicit maximal saturated
chains have five and six vertices.

The final section constructs nine native paths in the undirected Hasse graph,
with six distinct branch vertices and pairwise disjoint interiors avoiding
the branch vertices. These are the explicit branch-path data for a subdivision
of `K₃,₃`. No predicate for planar embeddings or theorem connecting such a
predicate to subdivisions is introduced here.
-/

namespace InfoGeometry.Order.AnomalyBridgeDependencyPoset

/-- The twelve labels, in the order used by the intake table. -/
inductive Node
  | a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | a9 | a10 | a11
  deriving DecidableEq, Repr

open Node
open scoped BigOperators

instance : Fintype Node where
  elems := {a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11}
  complete x := by cases x <;> decide

/-- Exactly the lower-cover lists in the supplied table. -/
def predecessors : Node → Finset Node
  | a0 => ∅
  | a1 | a2 => {a0}
  | a3 => {a1}
  | a4 | a5 => {a1, a2}
  | a6 => {a2}
  | a7 => {a3, a5, a6}
  | a8 => {a4, a5}
  | a9 => {a3, a8}
  | a10 => {a4, a7}
  | a11 => {a9, a10}

def Edge (a b : Node) : Prop := a ∈ predecessors b

instance : DecidableRel Edge := fun _ _ => inferInstanceAs (Decidable (_ ∈ _))

/-- Reflexive ancestor table; its equality to edge reachability is proved below. -/
def ancestors : Node → Finset Node
  | a0 => {a0}
  | a1 => {a0, a1}
  | a2 => {a0, a2}
  | a3 => {a0, a1, a3}
  | a4 => {a0, a1, a2, a4}
  | a5 => {a0, a1, a2, a5}
  | a6 => {a0, a2, a6}
  | a7 => {a0, a1, a2, a3, a5, a6, a7}
  | a8 => {a0, a1, a2, a4, a5, a8}
  | a9 => {a0, a1, a2, a3, a4, a5, a8, a9}
  | a10 => {a0, a1, a2, a3, a4, a5, a6, a7, a10}
  | a11 => Finset.univ

set_option maxRecDepth 4096 in
instance : PartialOrder Node where
  le a b := a ∈ ancestors b
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableLE Node := fun a b => inferInstanceAs (Decidable (a ∈ ancestors b))
instance : DecidableLT Node := fun a b => inferInstanceAs (Decidable (a ≤ b ∧ ¬ b ≤ a))

instance : OrderBot Node where
  bot := a0
  bot_le := by decide

instance : OrderTop Node where
  top := a11
  le_top := by decide

theorem card_node : Fintype.card Node = 12 := by decide

/-- The supplied levels; these are a strict height, not a cover rank. -/
def height : Node → ℕ
  | a0 => 0
  | a1 | a2 => 1
  | a3 | a4 | a5 | a6 => 2
  | a7 | a8 => 3
  | a9 | a10 => 4
  | a11 => 5

set_option maxRecDepth 4096 in
theorem height_strictMono : StrictMono height := by decide

set_option maxRecDepth 4096 in
theorem edge_iff_covBy : ∀ a b : Node, Edge a b ↔ a ⋖ b := by
  unfold CovBy
  decide

theorem edge_height_lt {a b : Node} (h : Edge a b) : height a < height b :=
  height_strictMono ((edge_iff_covBy a b).mp h).1

theorem transGen_height_lt {a b : Node} (h : Relation.TransGen Edge a b) :
    height a < height b := by
  induction h with
  | single h => exact edge_height_lt h
  | tail _ h ih => exact lt_trans ih (edge_height_lt h)

theorem no_directed_cycle (a : Node) : ¬ Relation.TransGen Edge a a := by
  intro h
  exact (Nat.lt_irrefl _) (transGen_height_lt h)

private theorem predecessor_step :
    ∀ a b : Node, a < b → ∃ p : Node, a ≤ p ∧ Edge p b := by decide

/-- The computational order is exactly reflexive transitive edge reachability. -/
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
      · obtain ⟨p, hap, hpb⟩ := predecessor_step a b (lt_of_le_of_ne hab heq)
        have hp : height p < n := by rw [← hn]; exact edge_height_lt hpb
        exact Relation.ReflTransGen.tail (ih (height p) hp a p hap rfl) hpb
  · intro h
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => exact le_trans ih ((edge_iff_covBy _ _).mp h).1.le

theorem lt_iff_transGen (a b : Node) : a < b ↔ Relation.TransGen Edge a b := by
  constructor
  · intro h
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp
        ((le_iff_reflTransGen a b).mp h.le) with heq | hp
    · exact False.elim ((ne_of_lt h) heq.symm)
    · exact hp
  · intro h
    induction h with
    | single h => exact ((edge_iff_covBy _ _).mp h).1
    | tail _ h ih => exact lt_trans ih ((edge_iff_covBy _ _).mp h).1

theorem bottom_reaches_all (a : Node) : Relation.ReflTransGen Edge a0 a :=
  (le_iff_reflTransGen a0 a).mp bot_le

theorem all_reach_top (a : Node) : Relation.ReflTransGen Edge a a11 :=
  (le_iff_reflTransGen a a11).mp le_top

def edges : Finset (Node × Node) := Finset.univ.filter fun p => Edge p.1 p.2

theorem card_edges : edges.card = 19 := by decide

def unitStepEdges : Finset (Node × Node) :=
  edges.filter fun p => height p.2 = height p.1 + 1

def jumpEdges : Finset (Node × Node) :=
  edges.filter fun p => height p.2 = height p.1 + 2

theorem card_unitStepEdges : unitStepEdges.card = 17 := by decide

theorem jumpEdges_eq : jumpEdges = {(a3, a9), (a4, a10)} := by decide

theorem card_jumpEdges : jumpEdges.card = 2 := by decide

theorem edges_partition :
    edges = unitStepEdges ∪ jumpEdges ∧ Disjoint unitStepEdges jumpEdges := by decide

/-- Paths from `a1` to `a9` have respectively two and three cover steps. -/
theorem no_cover_rank :
    ¬ ∃ r : Node → ℕ, ∀ a b : Node, a ⋖ b → r b = r a + 1 := by
  rintro ⟨r, hr⟩
  have h13 := hr a1 a3 ((edge_iff_covBy _ _).mp (by decide))
  have h39 := hr a3 a9 ((edge_iff_covBy _ _).mp (by decide))
  have h14 := hr a1 a4 ((edge_iff_covBy _ _).mp (by decide))
  have h48 := hr a4 a8 ((edge_iff_covBy _ _).mp (by decide))
  have h89 := hr a8 a9 ((edge_iff_covBy _ _).mp (by decide))
  omega

/-! ## Width and its unique maximum antichain -/

def middleAntichain : Finset Node := {a3, a4, a5, a6}

theorem middleAntichain_isAntichain :
    IsAntichain (· ≤ ·) (middleAntichain : Set Node) := by
  intro a ha b hb hab
  simp [middleAntichain] at ha hb
  fin_cases a <;> fin_cases b <;> simp_all [LE.le, ancestors]

theorem card_middleAntichain : middleAntichain.card = 4 := by decide

/-- Fibers are the chains `{0,1,3,7,10,11}`, `{2,4,8,9}`, `{5}`, `{6}`. -/
def chainColor : Node → Fin 4
  | a0 | a1 | a3 | a7 | a10 | a11 => 0
  | a2 | a4 | a8 | a9 => 1
  | a5 => 2
  | a6 => 3

private theorem same_color_comparable :
    ∀ a b : Node, chainColor a = chainColor b → a ≤ b ∨ b ≤ a := by decide

theorem antichain_color_injOn {s : Finset Node}
    (hs : IsAntichain (· ≤ ·) (s : Set Node)) : Set.InjOn chainColor (s : Set Node) := by
  intro a ha b hb hab
  rcases same_color_comparable a b hab with h | h
  · exact hs.eq ha hb h
  · exact hs.eq' ha hb h

theorem antichain_card_le_four {s : Finset Node}
    (hs : IsAntichain (· ≤ ·) (s : Set Node)) : s.card ≤ 4 := by
  have h := Finset.card_le_card_of_injOn (s := s) (t := (Finset.univ : Finset (Fin 4)))
    chainColor (by intro a ha; exact Finset.mem_univ _)
    (antichain_color_injOn hs)
  simpa using h

private theorem color_two : ∀ a : Node, chainColor a = 2 ↔ a = a5 := by decide

private theorem color_three : ∀ a : Node, chainColor a = 3 ↔ a = a6 := by decide

private theorem incomparable_with_a5_a6 :
    ∀ a : Node, (a ≤ a5 → a = a5) → (a5 ≤ a → a = a5) →
      (a ≤ a6 → a = a6) → (a6 ≤ a → a = a6) → a ∈ middleAntichain := by decide

theorem four_element_antichain_unique {s : Finset Node}
    (hs : IsAntichain (· ≤ ·) (s : Set Node)) (hc : s.card = 4) :
    s = middleAntichain := by
  have himage : (s.image chainColor).card = 4 :=
    (Finset.card_image_of_injOn (antichain_color_injOn hs)).trans hc
  have hall : s.image chainColor = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [himage]; decide)
  have h5 : a5 ∈ s := by
    have hmem : (2 : Fin 4) ∈ s.image chainColor := by rw [hall]; exact Finset.mem_univ _
    obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hmem
    simpa only [(color_two a).mp heq] using ha
  have h6 : a6 ∈ s := by
    have hmem : (3 : Fin 4) ∈ s.image chainColor := by rw [hall]; exact Finset.mem_univ _
    obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hmem
    simpa only [(color_three a).mp heq] using ha
  have hsub : s ⊆ middleAntichain := by
    intro a ha
    exact incomparable_with_a5_a6 a (hs.eq ha h5) (hs.eq' ha h5)
      (hs.eq ha h6) (hs.eq' ha h6)
  exact Finset.eq_of_subset_of_card_le hsub
    (by simpa only [card_middleAntichain, hc] using (le_rfl : 4 ≤ 4))

/-- Four is the greatest attained antichain cardinality, i.e. the width. -/
theorem width_four :
    IsGreatest {n : ℕ | ∃ s : Finset Node,
      IsAntichain (· ≤ ·) (s : Set Node) ∧ s.card = n} 4 := by
  constructor
  · exact ⟨middleAntichain, middleAntichain_isAntichain, card_middleAntichain⟩
  · rintro n ⟨s, hs, rfl⟩
    exact antichain_card_le_four hs

theorem unique_maximum_antichain :
    ∃! s : Finset Node, IsAntichain (· ≤ ·) (s : Set Node) ∧ s.card = 4 := by
  refine ⟨middleAntichain, ⟨middleAntichain_isAntichain, card_middleAntichain⟩, ?_⟩
  intro s hs
  exact four_element_antichain_unique hs.1 hs.2

/-! ## Bounds and failure of lattice operations -/

theorem minimal_upper_bounds_a1_a2 :
    ∀ u : Node, Minimal (fun v => v ∈ upperBounds ({a1, a2} : Set Node)) u ↔
      u = a4 ∨ u = a5 := by
  unfold Minimal upperBounds
  decide

theorem minimal_upper_bounds_a4_a5 :
    ∀ u : Node, Minimal (fun v => v ∈ upperBounds ({a4, a5} : Set Node)) u ↔
      u = a8 ∨ u = a10 := by
  unfold Minimal upperBounds
  decide

theorem maximal_lower_bounds_a9_a10 :
    ∀ u : Node, Maximal (fun v => v ∈ lowerBounds ({a9, a10} : Set Node)) u ↔
      u = a3 ∨ u = a4 ∨ u = a5 := by
  unfold Maximal lowerBounds
  decide

theorem no_join_a1_a2 : ¬ ∃ u : Node, IsLUB ({a1, a2} : Set Node) u := by
  unfold IsLUB IsLeast upperBounds lowerBounds
  decide

theorem no_join_a4_a5 : ¬ ∃ u : Node, IsLUB ({a4, a5} : Set Node) u := by
  unfold IsLUB IsLeast upperBounds lowerBounds
  decide

theorem terminal_isLUB : IsLUB ({a9, a10} : Set Node) a11 := by
  unfold IsLUB IsLeast upperBounds lowerBounds
  decide

theorem terminal_no_isGLB : ¬ ∃ u : Node, IsGLB ({a9, a10} : Set Node) u := by
  unfold IsGLB IsGreatest lowerBounds upperBounds
  decide

/-- There is no binary supremum operation for this particular partial order. -/
theorem no_sup_operation :
    ¬ ∃ sup : Node → Node → Node, ∀ a b : Node, IsLUB ({a, b} : Set Node) (sup a b) := by
  rintro ⟨sup, hsup⟩
  exact no_join_a1_a2 ⟨sup a1 a2, hsup a1 a2⟩

/-! ## Unequal maximal saturated chains -/

def shortChain : List Node := [a0, a1, a3, a9, a11]

def longChain : List Node := [a0, a1, a3, a7, a10, a11]

theorem shortChain_edges : shortChain.IsChain Edge := by decide

theorem longChain_edges : longChain.IsChain Edge := by decide

theorem shortChain_saturated : shortChain.IsChain (fun a b => a ⋖ b) := by
  simpa only [← edge_iff_covBy] using shortChain_edges

theorem longChain_saturated : longChain.IsChain (fun a b => a ⋖ b) := by
  simpa only [← edge_iff_covBy] using longChain_edges

theorem shortChain_isChain : IsChain (· ≤ ·) (shortChain.toFinset : Set Node) := by
  unfold IsChain Set.Pairwise
  decide

theorem longChain_isChain : IsChain (· ≤ ·) (longChain.toFinset : Set Node) := by
  unfold IsChain Set.Pairwise
  decide

private theorem shortChain_maximal_test :
    ∀ a : Node, (∀ b ∈ shortChain.toFinset, a ≤ b ∨ b ≤ a) →
      a ∈ shortChain.toFinset := by decide

private theorem longChain_maximal_test :
    ∀ a : Node, (∀ b ∈ longChain.toFinset, a ≤ b ∨ b ≤ a) →
      a ∈ longChain.toFinset := by decide

theorem shortChain_isMaxChain : IsMaxChain (· ≤ ·) (shortChain.toFinset : Set Node) := by
  refine ⟨shortChain_isChain, ?_⟩
  intro t ht hst
  apply Set.Subset.antisymm hst
  intro a ha
  exact shortChain_maximal_test a (fun b hb => ht.total ha (hst hb))

theorem longChain_isMaxChain : IsMaxChain (· ≤ ·) (longChain.toFinset : Set Node) := by
  refine ⟨longChain_isChain, ?_⟩
  intro t ht hst
  apply Set.Subset.antisymm hst
  intro a ha
  exact longChain_maximal_test a (fun b hb => ht.total ha (hst hb))

theorem shortChain_card : shortChain.toFinset.card = 5 := by decide

theorem longChain_card : longChain.toFinset.card = 6 := by decide

theorem shortChain_length : shortChain.length = 5 := rfl

theorem longChain_length : longChain.length = 6 := rfl

private def heightIndex (a : Node) : Fin 6 :=
  ⟨height a, by cases a <;> decide⟩

private theorem heightIndex_eq_of_comparable :
    ∀ a b : Node, (a ≤ b ∨ b ≤ a) → heightIndex a = heightIndex b → a = b := by decide

theorem chain_card_le_six {s : Finset Node}
    (hs : IsChain (· ≤ ·) (s : Set Node)) : s.card ≤ 6 := by
  have hinj : Set.InjOn heightIndex (s : Set Node) := by
    intro a ha b hb heq
    exact heightIndex_eq_of_comparable a b (hs.total ha hb) heq
  have h := Finset.card_le_card_of_injOn (s := s) (t := (Finset.univ : Finset (Fin 6)))
    heightIndex (by intro a ha; exact Finset.mem_univ _) hinj
  simpa using h

/-- Six vertices, or five strict steps, is the maximum chain size. -/
theorem maximum_chain_card_six :
    IsGreatest {n : ℕ | ∃ s : Finset Node, IsChain (· ≤ ·) (s : Set Node) ∧ s.card = n} 6 := by
  constructor
  · exact ⟨longChain.toFinset, longChain_isChain, longChain_card⟩
  · rintro n ⟨s, hs, rfl⟩
    exact chain_card_le_six hs

/-! ## Explicit undirected `K₃,₃` branch paths -/

/-- Forget edge orientation; this is the native simple Hasse graph. -/
def hasseGraph : SimpleGraph Node := SimpleGraph.fromRel Edge

instance : DecidableRel hasseGraph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel Edge).Adj)

theorem hasseGraph_card_edges : hasseGraph.edgeFinset.card = 19 := by decide

def leftBranch : Fin 3 → Node := ![a1, a2, a9]

def rightBranch : Fin 3 → Node := ![a3, a4, a5]

def branchVertex : Fin 3 ⊕ Fin 3 → Node := Sum.elim leftBranch rightBranch

theorem branchVertex_injective : Function.Injective branchVertex := by decide

def branchVertices : Finset Node := {a1, a2, a9, a3, a4, a5}

theorem branchVertices_eq_image : Finset.univ.image branchVertex = branchVertices := by decide

theorem card_branchVertices : branchVertices.card = 6 := by decide

/-- Rows start at `1,2,9`; columns end at `3,4,5`. The three subdivided paths are
`2-6-7-3`, `9-11-10-4`, and `9-8-5`; the other six paths are single edges. -/
def branchWalk13 : hasseGraph.Walk a1 a3 := .cons (by decide) .nil
def branchWalk14 : hasseGraph.Walk a1 a4 := .cons (by decide) .nil
def branchWalk15 : hasseGraph.Walk a1 a5 := .cons (by decide) .nil
def branchWalk23 : hasseGraph.Walk a2 a3 :=
  .cons (v := a6) (by decide)
    (.cons (v := a7) (by decide) (.cons (v := a3) (by decide) .nil))
def branchWalk24 : hasseGraph.Walk a2 a4 := .cons (by decide) .nil
def branchWalk25 : hasseGraph.Walk a2 a5 := .cons (by decide) .nil
def branchWalk93 : hasseGraph.Walk a9 a3 := .cons (by decide) .nil
def branchWalk94 : hasseGraph.Walk a9 a4 :=
  .cons (v := a11) (by decide)
    (.cons (v := a10) (by decide) (.cons (v := a4) (by decide) .nil))
def branchWalk95 : hasseGraph.Walk a9 a5 :=
  .cons (v := a8) (by decide) (.cons (v := a5) (by decide) .nil)

private theorem branchWalk13_isPath : branchWalk13.IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  simp [branchWalk13, SimpleGraph.Walk.support]

private theorem branchWalk14_isPath : branchWalk14.IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  simp [branchWalk14, SimpleGraph.Walk.support]

private theorem branchWalk15_isPath : branchWalk15.IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  simp [branchWalk15, SimpleGraph.Walk.support]

private theorem branchWalk23_isPath : branchWalk23.IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  simp [branchWalk23, SimpleGraph.Walk.support]

private theorem branchWalk24_isPath : branchWalk24.IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  simp [branchWalk24, SimpleGraph.Walk.support]

private theorem branchWalk25_isPath : branchWalk25.IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  simp [branchWalk25, SimpleGraph.Walk.support]

private theorem branchWalk93_isPath : branchWalk93.IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  simp [branchWalk93, SimpleGraph.Walk.support]

private theorem branchWalk94_isPath : branchWalk94.IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  simp [branchWalk94, SimpleGraph.Walk.support]

private theorem branchWalk95_isPath : branchWalk95.IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  simp [branchWalk95, SimpleGraph.Walk.support]

/-- The nine verified path endpoints enumerate every left-to-right branch pair. -/
def branchEndpointPairs : Finset (Node × Node) :=
  {(a1, a3), (a1, a4), (a1, a5), (a2, a3), (a2, a4), (a2, a5),
    (a9, a3), (a9, a4), (a9, a5)}

theorem branchEndpointPairs_eq_product :
    branchEndpointPairs = ({a1, a2, a9} : Finset Node).product {a3, a4, a5} := by decide

/-- Internal vertices of each of the nine explicit paths. -/
def branchInterior13 : Finset Node := ((branchWalk13.support.tail.dropLast).toFinset)
def branchInterior14 : Finset Node := ((branchWalk14.support.tail.dropLast).toFinset)
def branchInterior15 : Finset Node := ((branchWalk15.support.tail.dropLast).toFinset)
def branchInterior23 : Finset Node := {a6, a7}
def branchInterior24 : Finset Node := ((branchWalk24.support.tail.dropLast).toFinset)
def branchInterior25 : Finset Node := ((branchWalk25.support.tail.dropLast).toFinset)
def branchInterior93 : Finset Node := ((branchWalk93.support.tail.dropLast).toFinset)
def branchInterior94 : Finset Node := {a11, a10}
def branchInterior95 : Finset Node := {a8}

theorem branchInterior13_eq : branchInterior13 = ∅ := by decide
theorem branchInterior14_eq : branchInterior14 = ∅ := by decide
theorem branchInterior15_eq : branchInterior15 = ∅ := by decide
theorem branchInterior23_eq :
    (branchWalk23.support.tail.dropLast).toFinset = branchInterior23 := by
  simp [branchInterior23, branchWalk23, SimpleGraph.Walk.support]
theorem branchInterior24_eq : branchInterior24 = ∅ := by decide
theorem branchInterior25_eq : branchInterior25 = ∅ := by decide
theorem branchInterior93_eq : branchInterior93 = ∅ := by decide
theorem branchInterior94_eq :
    (branchWalk94.support.tail.dropLast).toFinset = branchInterior94 := by
  simp [branchInterior94, branchWalk94, SimpleGraph.Walk.support]
theorem branchInterior95_eq :
    (branchWalk95.support.tail.dropLast).toFinset = branchInterior95 := by
  simp [branchInterior95, branchWalk95, SimpleGraph.Walk.support]

/-- Finite table of the nine computed path interiors in endpoint order. -/
def branchInteriorAt : Fin 9 → Finset Node :=
  ![branchInterior13, branchInterior14, branchInterior15, branchInterior23,
    branchInterior24, branchInterior25, branchInterior93, branchInterior94,
    branchInterior95]

theorem branchInteriors_all_pairwise_disjoint :
    ∀ i j : Fin 9, i ≠ j → Disjoint (branchInteriorAt i) (branchInteriorAt j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [branchInteriorAt] <;> decide

theorem branchInteriors_all_avoid_branches :
    ∀ i : Fin 9, Disjoint (branchInteriorAt i) branchVertices := by
  intro i
  fin_cases i <;> decide

theorem branchInteriors_union_eq :
    (Finset.univ.biUnion branchInteriorAt) = {a6, a7, a8, a10, a11} := by decide

theorem branchInteriors_avoid_branches :
    (branchInterior13 ∪ branchInterior14 ∪ branchInterior15 ∪ branchInterior23 ∪
      branchInterior24 ∪ branchInterior25 ∪ branchInterior93 ∪ branchInterior94 ∪
      branchInterior95) ∩ branchVertices = ∅ := by decide

theorem branchInteriors_pairwise_disjoint :
    Disjoint branchInterior23 branchInterior94 ∧
    Disjoint branchInterior23 branchInterior95 ∧
    Disjoint branchInterior94 branchInterior95 := by decide

theorem all_internal_vertices :
    branchInterior13 ∪ branchInterior14 ∪ branchInterior15 ∪ branchInterior23 ∪
      branchInterior24 ∪ branchInterior25 ∪ branchInterior93 ∪ branchInterior94 ∪
      branchInterior95 = {a6, a7, a8, a10, a11} := by decide

theorem branchWalk_total_length :
    branchWalk13.length + branchWalk14.length + branchWalk15.length +
      branchWalk23.length + branchWalk24.length + branchWalk25.length +
      branchWalk93.length + branchWalk94.length + branchWalk95.length = 14 := by
  simp [branchWalk13, branchWalk14, branchWalk15, branchWalk23, branchWalk24,
    branchWalk25, branchWalk93, branchWalk94, branchWalk95,
    SimpleGraph.Walk.length]

end InfoGeometry.Order.AnomalyBridgeDependencyPoset

#print axioms InfoGeometry.Order.AnomalyBridgeDependencyPoset.no_cover_rank
#print axioms InfoGeometry.Order.AnomalyBridgeDependencyPoset.width_four
#print axioms InfoGeometry.Order.AnomalyBridgeDependencyPoset.maximum_chain_card_six
#print axioms InfoGeometry.Order.AnomalyBridgeDependencyPoset.branchWalk23_isPath
#print axioms InfoGeometry.Order.AnomalyBridgeDependencyPoset.branchWalk94_isPath
#print axioms InfoGeometry.Order.AnomalyBridgeDependencyPoset.branchInteriors_all_pairwise_disjoint

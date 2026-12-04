/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ReductiveShearCausalPoset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Chain
import Mathlib.Order.Antichain

/-!
# Additional certificates for the existing twelve-node dependency order

Section V of the 2026-12-03 relativistic FMD intake repeats exactly the node
and edge table owned by `ReductiveShearCausalPoset`. This file reuses that
carrier and order, rather than introducing a second copy with physical names.

The new results classify the maximum antichain, the relevant minimal upper
and maximal lower bounds, and the two height-jump edges. Nine explicit simple
undirected paths, with pairwise disjoint interiors avoiding their six branch
vertices, supply a subdivision certificate for the complete bipartite graph
on three plus three vertices.

These are finite combinatorial results. They do not prove physical causality,
Lorentz covariance, positivity of a Dirac Hamiltonian, or consistency of the
physical interpretations attached to the twelve labels. The path certificates
are expressed using native `List.IsChain` and `List.Nodup`; this file does not
introduce a planar-embedding predicate or claim a theorem in such an API.
-/

namespace InfoGeometry.Canonical.ReductiveShearCausalPoset

open Node

/-! ## Width and the unique maximum antichain -/

/-- The four mutually incomparable labels at displayed height two. -/
def fourWayAntichain : Finset Node := {a3, a4, a5, a6}

theorem fourWayAntichain_card : fourWayAntichain.card = 4 := by decide

theorem fourWayAntichain_isAntichain :
    IsAntichain (fun a b : Node => a ≤ b) (fourWayAntichain : Set Node) := by
  change ∀ ⦃a : Node⦄, a ∈ fourWayAntichain →
    ∀ ⦃b : Node⦄, b ∈ fourWayAntichain → a ≠ b → ¬ a ≤ b
  decide

-- There are only 4096 subsets. `decide +kernel` reduces this finite table
-- directly in the kernel, avoiding the elaborator's reduction-depth limit.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem finite_antichain_card_certificate :
    ∀ s : Finset Node,
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ a ≤ b) →
      s.card ≤ 4 ∧ (s.card = 4 → s = fourWayAntichain) := by
  decide +kernel

/-- Every antichain has at most four elements. -/
theorem antichain_card_le_four (s : Finset Node)
    (hs : IsAntichain (fun a b : Node => a ≤ b) (s : Set Node)) :
    s.card ≤ 4 :=
  (finite_antichain_card_certificate s (fun _ ha _ hb hab => hs ha hb hab)).1

/-- Equality in the width bound determines the antichain uniquely. -/
theorem antichain_card_four_iff (s : Finset Node)
    (hs : IsAntichain (fun a b : Node => a ≤ b) (s : Set Node)) :
    s.card = 4 ↔ s = fourWayAntichain := by
  constructor
  · exact (finite_antichain_card_certificate s
      (fun _ ha _ hb hab => hs ha hb hab)).2
  · rintro rfl
    exact fourWayAntichain_card

/-! ## Minimal upper bounds and the missing meet -/

/-- The primitive pair has precisely two incomparable minimal upper bounds. -/
theorem minimal_upper_primitives_iff (x : Node) :
    Minimal (fun u : Node => u ∈ upperBounds ({a1, a2} : Set Node)) x ↔
      x = a4 ∨ x = a5 := by
  simp only [Minimal, upperBounds, Set.mem_ofPred_eq]
  cases x <;> decide

/-- Both proposed resolutions are minimal; neither is the least upper bound. -/
theorem minimal_upper_opposite_operations_iff (x : Node) :
    Minimal (fun u : Node => u ∈ upperBounds ({a4, a5} : Set Node)) x ↔
      x = a8 ∨ x = a10 := by
  simp only [Minimal, upperBounds, Set.mem_ofPred_eq]
  cases x <;> decide

/-- The final pair has three incomparable maximal lower bounds. -/
theorem maximal_lower_final_pair_iff (x : Node) :
    Maximal (fun u : Node => u ∈ lowerBounds ({a9, a10} : Set Node)) x ↔
      x = a3 ∨ x = a4 ∨ x = a5 := by
  simp only [Maximal, lowerBounds, Set.mem_ofPred_eq]
  cases x <;> decide

/-- The existing join of `a9` and `a10` is not accompanied by a meet. -/
theorem final_pair_no_glb :
    ¬ ∃ x : Node, IsGLB ({a9, a10} : Set Node) x := by
  simp only [IsGLB, IsGreatest, upperBounds, lowerBounds, Set.mem_ofPred_eq]
  decide

/-! ## Displayed height is not a grading -/

/-- Seventeen covers increase the supplied height by one. -/
theorem card_unit_height_edges :
    (coverEdges.filter fun ab => height ab.2 = height ab.1 + 1).card = 17 := by
  decide

/-- The two remaining covers jump by two, despite being genuine covers. -/
theorem double_height_edges :
    (coverEdges.filter fun ab => height ab.2 = height ab.1 + 2) =
      {(a3, a9), (a4, a10)} := by
  decide

/-! ## Explicit undirected K₃,₃ subdivision paths -/

/-- The three left branch vertices. -/
def k33Left (i : Fin 3) : Node :=
  match i.val with
  | 0 => a1
  | 1 => a2
  | _ => a9

/-- The three right branch vertices. -/
def k33Right (j : Fin 3) : Node :=
  match j.val with
  | 0 => a3
  | 1 => a4
  | _ => a5

/-- The undirected edge paths. All vertices and edges are from the existing
cover table; the three longer paths have interiors `{a6,a7}`, `{a11,a10}`,
and `{a8}`. -/
def k33Path (i j : Fin 3) : List Node :=
  match i.val, j.val with
  | 0, 0 => [a1, a3]
  | 0, 1 => [a1, a4]
  | 0, _ => [a1, a5]
  | 1, 0 => [a2, a6, a7, a3]
  | 1, 1 => [a2, a4]
  | 1, _ => [a2, a5]
  | _, 0 => [a9, a3]
  | _, 1 => [a9, a11, a10, a4]
  | _, _ => [a9, a8, a5]

/-- Interior vertices, with both endpoints removed. -/
def k33Interior (i j : Fin 3) : Finset Node :=
  ((k33Path i j).dropLast.tail).toFinset

theorem k33Left_injective : Function.Injective k33Left := by decide

theorem k33Right_injective : Function.Injective k33Right := by decide

theorem k33_branch_vertices_disjoint :
    ∀ i j : Fin 3, k33Left i ≠ k33Right j := by decide

/-- Every listed path joins its advertised left and right branch vertices. -/
theorem k33Path_endpoints :
    ∀ i j : Fin 3,
      (k33Path i j).head? = some (k33Left i) ∧
      (k33Path i j).getLast? = some (k33Right j) := by
  decide

/-- Every consecutive pair is an edge of the undirected Hasse graph. -/
theorem k33Path_isChain :
    ∀ i j : Fin 3,
      (k33Path i j).IsChain (fun a b => Edge a b ∨ Edge b a) := by
  decide

/-- Each path is simple: it never visits a vertex twice. -/
theorem k33Path_nodup : ∀ i j : Fin 3, (k33Path i j).Nodup := by decide

/-- Interiors of distinct edge paths are disjoint. -/
theorem k33Interiors_pairwise_disjoint :
    ∀ p q : Fin 3 × Fin 3, p ≠ q →
      Disjoint (k33Interior p.1 p.2) (k33Interior q.1 q.2) := by
  decide

/-- No edge path passes through another branch vertex in its interior. -/
theorem k33Interiors_avoid_branches :
    ∀ i j k : Fin 3,
      k33Left k ∉ k33Interior i j ∧ k33Right k ∉ k33Interior i j := by
  decide

end InfoGeometry.Canonical.ReductiveShearCausalPoset

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import SelfReference.AgentMemoryPythonPort

set_option autoImplicit false

/-!
# Finite matching semantics for memory-topology diagram comparison

This owner formalizes the mathematical bottleneck distance's finite matching
semantics over exact rational coordinates, preserving point multiplicity by
indexing each diagram with `Fin n`. It is not a formalization of the pinned
`agent_memory_topology.py` comparator: that Python implementation filters
finite points, sorts their persistence lifetimes, pads the shorter list with
zeros, and averages absolute differences. The exact-rational arithmetic core
of that routine is defined separately in `AgentMemoryPythonPort`; this owner
formalizes matching-based bottleneck semantics instead.

It proves threshold monotonicity, symmetry, and zero self-comparison. It does
not formalize NumPy `float64` arithmetic, Ripser output, or runtime conversion
from NumPy arrays. Those are separate implementation-refinement obligations.
-/

namespace SelfReference.AgentMemoryPythonPort

/-- A finite persistence-diagram point represented by exact birth and death
coordinates. The Python adapter must supply finite rows with birth no later
than death. -/
local notation "DiagramPoint" => ℚ × ℚ

/-- The exact `L∞` cost between two birth/death points. -/
def diagramPointCost (left right : DiagramPoint) : ℚ :=
  max |left.1 - right.1| |left.2 - right.2|

/-- Cost of matching a point to the diagonal in `L∞` distance. For a valid
persistence point, this is half its lifetime. -/
def diagramDiagonalCost (point : DiagramPoint) : ℚ :=
  (point.2 - point.1) / 2

/-- Valid finite persistence points have birth no later than death. -/
def FiniteDiagramValid {n : Nat} (diagram : Fin n → DiagramPoint) : Prop :=
  ∀ i, (diagram i).1 ≤ (diagram i).2

/-- The unique diagram with no finite points in this matching model. This
empty-domain fact is separate from the Python comparator, whose aggregate is
zero when no dimension contributes and which does not build this graph. -/
def emptyFiniteDiagram : Fin 0 → DiagramPoint := Fin.elim0

/-- Diagonal-augmented bipartite edge cost used by the finite bottleneck
matching characterization.

Left vertices are the points of `A` and one diagonal copy for each point of
`B`; right vertices are the points of `B` and one diagonal copy for each
point of `A`. An `Option.none` edge is forbidden. -/
def augmentedDiagramEdgeCost {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint) :
    (Fin n ⊕ Fin m) → (Fin m ⊕ Fin n) → Option ℚ
  | .inl i, .inl j => some (diagramPointCost (A i) (B j))
  | .inl i, .inr i' => if i = i' then some (diagramDiagonalCost (A i)) else none
  | .inr j, .inl j' => if j = j' then some (diagramDiagonalCost (B j)) else none
  | .inr _, .inr _ => some 0

/-- A perfect diagonal-augmented matching exists at threshold `ε` exactly
when a bijection of the augmented finite vertex sets uses only edges of cost
at most `ε`. -/
def BottleneckWithin {n m : Nat} (A : Fin n → DiagramPoint)
    (B : Fin m → DiagramPoint) (ε : ℚ) : Prop :=
  0 ≤ ε ∧ FiniteDiagramValid A ∧ FiniteDiagramValid B ∧
    ∃ matching : (Fin n ⊕ Fin m) ≃ (Fin m ⊕ Fin n),
      ∀ row, ∃ cost,
        augmentedDiagramEdgeCost A B row (matching row) = some cost ∧ cost ≤ ε

/-- Match every diagram point to its own diagonal copy. -/
def diagonalAugmentedMatching (n m : Nat) :
    (Fin n ⊕ Fin m) ≃ (Fin m ⊕ Fin n) where
  toFun
    | .inl i => .inr i
    | .inr j => .inl j
  invFun
    | .inl j => .inr j
    | .inr i => .inl i
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl

/-- A threshold that dominates every point-to-diagonal cost always admits a
perfect matching: send every point to its diagonal copy. -/
theorem bottleneckWithin_of_diagonal_bounds {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint) (ε : ℚ)
    (hε : 0 ≤ ε)
    (hA : FiniteDiagramValid A) (hB : FiniteDiagramValid B)
    (hAε : ∀ i, diagramDiagonalCost (A i) ≤ ε)
    (hBε : ∀ j, diagramDiagonalCost (B j) ≤ ε) :
    BottleneckWithin A B ε := by
  refine ⟨hε, hA, hB, diagonalAugmentedMatching n m, ?_⟩
  intro row
  cases row with
  | inl i =>
      exact ⟨diagramDiagonalCost (A i), by simp [diagonalAugmentedMatching,
        augmentedDiagramEdgeCost], hAε i⟩
  | inr j =>
      exact ⟨diagramDiagonalCost (B j), by simp [diagonalAugmentedMatching,
        augmentedDiagramEdgeCost], hBε j⟩

theorem diagramPointCost_comm (left right : DiagramPoint) :
    diagramPointCost left right = diagramPointCost right left := by
  simp [diagramPointCost, abs_sub_comm]

/-- Swapping the two diagrams transposes the augmented cost matrix. -/
theorem augmentedDiagramEdgeCost_swap {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint)
    (row : Fin n ⊕ Fin m) (column : Fin m ⊕ Fin n) :
    augmentedDiagramEdgeCost A B row column =
      augmentedDiagramEdgeCost B A column row := by
  cases row with
  | inl i =>
      cases column with
      | inl j => simp [augmentedDiagramEdgeCost, diagramPointCost_comm]
      | inr i' =>
          by_cases h : i = i'
          · subst i'
            simp [augmentedDiagramEdgeCost]
          · have h' : i' ≠ i := Ne.symm h
            simp [augmentedDiagramEdgeCost, h, h']
  | inr j =>
      cases column with
      | inl j' =>
          by_cases h : j = j'
          · subst j'
            simp [augmentedDiagramEdgeCost]
          · have h' : j' ≠ j := Ne.symm h
            simp [augmentedDiagramEdgeCost, h, h']
      | inr i => simp [augmentedDiagramEdgeCost]

/-- Increasing the allowed bottleneck threshold preserves every feasible
augmented perfect matching. -/
theorem bottleneckWithin_mono {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint)
    {ε₁ ε₂ : ℚ} (hle : ε₁ ≤ ε₂)
    (hmatch : BottleneckWithin A B ε₁) : BottleneckWithin A B ε₂ := by
  rcases hmatch with ⟨hε, hA, hB, matching, hmatching⟩
  refine ⟨le_trans hε hle, hA, hB, matching, ?_⟩
  intro row
  obtain ⟨cost, hcost, hbound⟩ := hmatching row
  exact ⟨cost, hcost, le_trans hbound hle⟩

/-- The diagonal-augmented bottleneck feasibility relation is symmetric in
the two finite diagrams, including their multiplicities. -/
theorem bottleneckWithin_comm {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint)
    (ε : ℚ) : BottleneckWithin A B ε ↔ BottleneckWithin B A ε := by
  constructor
  · intro hmatch
    rcases hmatch with ⟨hε, hA, hB, matching, hmatching⟩
    refine ⟨hε, hB, hA, matching.symm, ?_⟩
    intro row
    obtain ⟨cost, hcost, hbound⟩ := hmatching (matching.symm row)
    refine ⟨cost, ?_, hbound⟩
    rw [augmentedDiagramEdgeCost_swap]
    simpa using hcost
  · intro hmatch
    rcases hmatch with ⟨hε, hB, hA, matching, hmatching⟩
    refine ⟨hε, hA, hB, matching.symm, ?_⟩
    intro row
    obtain ⟨cost, hcost, hbound⟩ := hmatching (matching.symm row)
    refine ⟨cost, ?_, hbound⟩
    rw [augmentedDiagramEdgeCost_swap]
    simpa using hcost

/-- A valid finite diagram matches itself with bottleneck threshold zero. -/
theorem bottleneckWithin_self {n : Nat}
    (A : Fin n → DiagramPoint) (hA : FiniteDiagramValid A) :
    BottleneckWithin A A 0 := by
  refine ⟨le_rfl, hA, hA, Equiv.refl _, ?_⟩
  intro row
  cases row with
  | inl i =>
      refine ⟨0, ?_, le_rfl⟩
      simp [augmentedDiagramEdgeCost, diagramPointCost]
  | inr i =>
      exact ⟨0, by simp [augmentedDiagramEdgeCost], le_rfl⟩

/-- For two empty diagrams, nonnegative thresholds are exactly the feasible
ones in this matching model. This theorem is independent of the Python
comparator's aggregate-zero behavior when no dimension contributes. -/
theorem bottleneckWithin_empty_iff (ε : ℚ) :
    BottleneckWithin emptyFiniteDiagram emptyFiniteDiagram ε ↔ 0 ≤ ε := by
  constructor
  · intro h
    exact h.1
  · intro hε
    refine ⟨hε, ?_, ?_, Equiv.refl _, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro row
      cases row with
      | inl i => exact Fin.elim0 i
      | inr i => exact Fin.elim0 i

end SelfReference.AgentMemoryPythonPort

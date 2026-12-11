/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import SelfReference.AgentMemoryBottleneck

set_option autoImplicit false

/-!
# Exact finite bottleneck values for memory-topology diagrams

This owner turns the diagonal-augmented matching feasibility predicate into a
finite exact-rational optimization problem. It proves that the feasible
threshold set has a least value and that the value is attained by a compatible
matching. This captures the mathematical target of the Python comparator;
NumPy `float64`, candidate-array construction, and its binary-search runtime
remain separate refinement obligations.
-/

namespace SelfReference.AgentMemoryPythonPort

local notation "DiagramPoint" => ℚ × ℚ

/-- A matching is edge-compatible when it never uses a forbidden augmented
edge. -/
def bottleneckMatchingCompatible {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint)
    (matching : (Fin n ⊕ Fin m) ≃ (Fin m ⊕ Fin n)) : Prop :=
  ∀ row, ∃ cost,
    augmentedDiagramEdgeCost A B row (matching row) = some cost

/-- Finite edge costs for one augmented bijection, with zero included for an
empty row set and the Python empty-diagram convention. -/
noncomputable def bottleneckMatchingCostCandidates {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint)
    (matching : (Fin n ⊕ Fin m) ≃ (Fin m ⊕ Fin n)) : Finset ℚ := by
  classical
  exact insert 0 (Finset.univ.image fun row =>
    (augmentedDiagramEdgeCost A B row (matching row)).getD 0)

/-- The candidate set for a fixed matching is nonempty because it includes
zero. -/
theorem bottleneckMatchingCostCandidates_nonempty {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint)
    (matching : (Fin n ⊕ Fin m) ≃ (Fin m ⊕ Fin n)) :
    (bottleneckMatchingCostCandidates A B matching).Nonempty := by
  classical
  exact ⟨0, Finset.mem_insert_self _ _⟩

/-- The maximum selected edge cost, with zero included as the empty-diagram
convention. -/
noncomputable def bottleneckMatchingCost {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint)
    (matching : (Fin n ⊕ Fin m) ≃ (Fin m ⊕ Fin n)) : ℚ :=
  (bottleneckMatchingCostCandidates A B matching).max'
    (bottleneckMatchingCostCandidates_nonempty A B matching)

/-- Every selected edge cost is bounded by the matching's finite maximum. -/
theorem bottleneckMatchingCost_edge_le {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint)
    (matching : (Fin n ⊕ Fin m) ≃ (Fin m ⊕ Fin n)) (row : Fin n ⊕ Fin m) :
    (augmentedDiagramEdgeCost A B row (matching row)).getD 0 ≤
      bottleneckMatchingCost A B matching := by
  classical
  have hmem : (augmentedDiagramEdgeCost A B row (matching row)).getD 0 ∈
      bottleneckMatchingCostCandidates A B matching := by
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    exact ⟨row, Finset.mem_univ _, rfl⟩
  exact Finset.le_max' (bottleneckMatchingCostCandidates A B matching)
    ((augmentedDiagramEdgeCost A B row (matching row)).getD 0) hmem

/-- Matching costs are nonnegative, including when both diagrams are empty. -/
theorem bottleneckMatchingCost_nonneg {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint)
    (matching : (Fin n ⊕ Fin m) ≃ (Fin m ⊕ Fin n)) :
    0 ≤ bottleneckMatchingCost A B matching := by
  classical
  exact Finset.le_max' (bottleneckMatchingCostCandidates A B matching) 0
    (Finset.mem_insert_self _ _)

/-- Since the maximum is taken over a finite nonempty set, it is either the
zero sentinel or the cost of one selected augmented edge. -/
theorem bottleneckMatchingCost_is_zero_or_edge {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint)
    (matching : (Fin n ⊕ Fin m) ≃ (Fin m ⊕ Fin n))
    (hcompatible : bottleneckMatchingCompatible A B matching) :
    bottleneckMatchingCost A B matching = 0 ∨
      ∃ row cost,
        augmentedDiagramEdgeCost A B row (matching row) = some cost ∧
          bottleneckMatchingCost A B matching = cost := by
  classical
  have hmem := Finset.max'_mem (bottleneckMatchingCostCandidates A B matching)
    (bottleneckMatchingCostCandidates_nonempty A B matching)
  change bottleneckMatchingCost A B matching ∈
    bottleneckMatchingCostCandidates A B matching at hmem
  rcases Finset.mem_insert.mp hmem with hzero | himage
  · exact Or.inl hzero
  · obtain ⟨row, _hrow, hvalue⟩ := Finset.mem_image.mp himage
    obtain ⟨cost, hcost⟩ := hcompatible row
    right
    refine ⟨row, cost, hcost, ?_⟩
    calc
      bottleneckMatchingCost A B matching =
          (augmentedDiagramEdgeCost A B row (matching row)).getD 0 := hvalue.symm
      _ = cost := by simp [hcost]

/-- A finite superset of the Python comparator's edge-cost candidates.
Point-pair and diagonal costs occur among these augmented entries; forbidden
entries are mapped to zero and the zero sentinel is always included. Thus
this set is suitable for bounding the exact matching value, but it is not
claimed to equal the Python candidate array in every nonempty case. -/
noncomputable def bottleneckEdgeCandidates {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint) : Finset ℚ := by
  classical
  exact insert 0 ((Finset.univ.product Finset.univ).image fun pair =>
    (augmentedDiagramEdgeCost A B pair.1 pair.2).getD 0)

/-- Every compatible matching cost is one of the finite augmented edge
candidates. -/
theorem bottleneckMatchingCost_mem_edgeCandidates {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint)
    (matching : (Fin n ⊕ Fin m) ≃ (Fin m ⊕ Fin n))
    (hcompatible : bottleneckMatchingCompatible A B matching) :
    bottleneckMatchingCost A B matching ∈ bottleneckEdgeCandidates A B := by
  classical
  rcases bottleneckMatchingCost_is_zero_or_edge A B matching hcompatible with hzero | hedge
  · rw [hzero]
    exact Finset.mem_insert_self _ _
  · obtain ⟨row, cost, hcost, hvalue⟩ := hedge
    rw [hvalue]
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    exact ⟨(row, matching row), Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by simp [hcost]⟩

/-- Exact rational counterpart of the Python comparator's finite candidate
array: cross-diagram point costs and both point-to-diagonal cost lists, with
the comparator's special singleton zero candidate when both diagrams are
empty. This formalizes candidate construction over `ℚ`; it does not claim
refinement of NumPy `float64` arithmetic. -/
noncomputable def bottleneckPythonCandidateCosts {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint) : Finset ℚ := by
  classical
  if h : n = 0 ∧ m = 0 then
    exact {0}
  else
    exact ((Finset.univ.product Finset.univ).image fun pair =>
        diagramPointCost (A pair.1) (B pair.2)) ∪
      (Finset.univ.image fun i => diagramDiagonalCost (A i)) ∪
      (Finset.univ.image fun j => diagramDiagonalCost (B j))

/-- In the nonempty-input branch, every point-pair cost is among the exact
Python-style candidates. -/
theorem diagramPointCost_mem_bottleneckPythonCandidateCosts {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint)
    (hnm : ¬ (n = 0 ∧ m = 0)) (i : Fin n) (j : Fin m) :
    diagramPointCost (A i) (B j) ∈ bottleneckPythonCandidateCosts A B := by
  classical
  simp [bottleneckPythonCandidateCosts, hnm]

/-- In the nonempty-input branch, every left point-to-diagonal cost is among
the exact Python-style candidates. -/
theorem diagramDiagonalCost_left_mem_bottleneckPythonCandidateCosts
    {n m : Nat} (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint)
    (hnm : ¬ (n = 0 ∧ m = 0)) (i : Fin n) :
    diagramDiagonalCost (A i) ∈ bottleneckPythonCandidateCosts A B := by
  classical
  simp [bottleneckPythonCandidateCosts, hnm]

/-- In the nonempty-input branch, every right point-to-diagonal cost is among
the exact Python-style candidates. -/
theorem diagramDiagonalCost_right_mem_bottleneckPythonCandidateCosts
    {n m : Nat} (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint)
    (hnm : ¬ (n = 0 ∧ m = 0)) (j : Fin m) :
    diagramDiagonalCost (B j) ∈ bottleneckPythonCandidateCosts A B := by
  classical
  simp [bottleneckPythonCandidateCosts, hnm]

/-- The Python comparator's explicit empty-input branch consists of exactly
the singleton candidate zero. -/
theorem bottleneckPythonCandidateCosts_empty :
    bottleneckPythonCandidateCosts emptyFiniteDiagram emptyFiniteDiagram = {0} := by
  classical
  simp [bottleneckPythonCandidateCosts]

/-- Every compatible augmented edge has a cost that is a Python-style
point/diagonal candidate, except for the diagonal-to-diagonal zero edge. -/
theorem augmentedDiagramEdgeCost_mem_pythonCandidates_or_zero {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint)
    (hnm : ¬ (n = 0 ∧ m = 0))
    (row : Fin n ⊕ Fin m) (column : Fin m ⊕ Fin n) (cost : ℚ)
    (hedge : augmentedDiagramEdgeCost A B row column = some cost) :
    cost ∈ bottleneckPythonCandidateCosts A B ∨ cost = 0 := by
  classical
  cases row with
  | inl i =>
      cases column with
      | inl j =>
          simp only [augmentedDiagramEdgeCost] at hedge
          injection hedge with h
          subst cost
          exact Or.inl (diagramPointCost_mem_bottleneckPythonCandidateCosts
            A B hnm i j)
      | inr i' =>
          by_cases h : i = i'
          · subst i'
            simp only [augmentedDiagramEdgeCost, ↓reduceIte] at hedge
            injection hedge with hc
            subst cost
            exact Or.inl (diagramDiagonalCost_left_mem_bottleneckPythonCandidateCosts
              A B hnm i)
          · simp only [augmentedDiagramEdgeCost, h, ↓reduceIte] at hedge
            cases hedge
  | inr j =>
      cases column with
      | inl j' =>
          by_cases h : j = j'
          · subst j'
            simp only [augmentedDiagramEdgeCost, ↓reduceIte] at hedge
            injection hedge with hc
            subst cost
            exact Or.inl (diagramDiagonalCost_right_mem_bottleneckPythonCandidateCosts
              A B hnm j)
          · simp only [augmentedDiagramEdgeCost, h, ↓reduceIte] at hedge
            cases hedge
      | inr i =>
          simp only [augmentedDiagramEdgeCost] at hedge
          injection hedge with hc
          exact Or.inr hc.symm

/-- Valid diagrams assign nonnegative rational costs to every permitted
augmented edge, including the zero diagonal-to-diagonal edges. -/
theorem augmentedDiagramEdgeCost_nonneg_of_valid {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint)
    (hA : FiniteDiagramValid A) (hB : FiniteDiagramValid B)
    (row : Fin n ⊕ Fin m) (column : Fin m ⊕ Fin n) (cost : ℚ)
    (hedge : augmentedDiagramEdgeCost A B row column = some cost) :
    0 ≤ cost := by
  cases row with
  | inl i =>
      cases column with
      | inl j =>
          simp only [augmentedDiagramEdgeCost] at hedge
          injection hedge with hc
          subst cost
          unfold diagramPointCost
          exact le_trans (abs_nonneg _) (le_max_left _ _)
      | inr i' =>
          by_cases h : i = i'
          · subst i'
            simp only [augmentedDiagramEdgeCost, ↓reduceIte] at hedge
            injection hedge with hc
            subst cost
            unfold diagramDiagonalCost
            exact div_nonneg (sub_nonneg.mpr (hA i)) (by norm_num)
          · simp only [augmentedDiagramEdgeCost, h, ↓reduceIte] at hedge
            cases hedge
  | inr j =>
      cases column with
      | inl j' =>
          by_cases h : j = j'
          · subst j'
            simp only [augmentedDiagramEdgeCost, ↓reduceIte] at hedge
            injection hedge with hc
            subst cost
            unfold diagramDiagonalCost
            exact div_nonneg (sub_nonneg.mpr (hB j)) (by norm_num)
          · simp only [augmentedDiagramEdgeCost, h, ↓reduceIte] at hedge
            cases hedge
      | inr i =>
          simp only [augmentedDiagramEdgeCost] at hedge
          injection hedge with hc
          subst cost
          exact le_rfl

/-- Every permitted edge out of a real left point is represented in the
nonempty Python-style candidate set; such an edge cannot be the diagonal to
diagonal zero sentinel. -/
theorem augmentedDiagramEdgeCost_leftPoint_mem_pythonCandidates {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint)
    (hnm : ¬ (n = 0 ∧ m = 0)) (i : Fin n)
    (column : Fin m ⊕ Fin n) (cost : ℚ)
    (hedge : augmentedDiagramEdgeCost A B (Sum.inl i) column = some cost) :
    cost ∈ bottleneckPythonCandidateCosts A B := by
  classical
  cases column with
  | inl j =>
      simp only [augmentedDiagramEdgeCost] at hedge
      injection hedge with hc
      subst cost
      exact diagramPointCost_mem_bottleneckPythonCandidateCosts A B hnm i j
  | inr i' =>
      by_cases h : i = i'
      · subst i'
        simp only [augmentedDiagramEdgeCost, ↓reduceIte] at hedge
        injection hedge with hc
        subst cost
        exact diagramDiagonalCost_left_mem_bottleneckPythonCandidateCosts A B hnm i
      · simp only [augmentedDiagramEdgeCost, h, ↓reduceIte] at hedge
        cases hedge

/-- Every permitted edge into a real right point is represented in the
nonempty Python-style candidate set, even when its source is a diagonal copy. -/
theorem augmentedDiagramEdgeCost_rightPoint_mem_pythonCandidates {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint)
    (hnm : ¬ (n = 0 ∧ m = 0)) (row : Fin n ⊕ Fin m) (j : Fin m)
    (cost : ℚ)
    (hedge : augmentedDiagramEdgeCost A B row (Sum.inl j) = some cost) :
    cost ∈ bottleneckPythonCandidateCosts A B := by
  classical
  cases row with
  | inl i =>
      simp only [augmentedDiagramEdgeCost] at hedge
      injection hedge with hc
      subst cost
      exact diagramPointCost_mem_bottleneckPythonCandidateCosts A B hnm i j
  | inr j' =>
      by_cases h : j' = j
      · subst j'
        simp only [augmentedDiagramEdgeCost, ↓reduceIte] at hedge
        injection hedge with hc
        subst cost
        exact diagramDiagonalCost_right_mem_bottleneckPythonCandidateCosts A B hnm j
      · simp only [augmentedDiagramEdgeCost, h, ↓reduceIte] at hedge
        cases hedge

/-- Cost-threshold feasibility for a fixed compatible matching is equivalent
to bounding its maximum selected edge cost. -/
theorem bottleneckMatchingCost_le_iff {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint)
    (matching : (Fin n ⊕ Fin m) ≃ (Fin m ⊕ Fin n))
    (hcompatible : bottleneckMatchingCompatible A B matching) (ε : ℚ)
    (hε : 0 ≤ ε) :
    bottleneckMatchingCost A B matching ≤ ε ↔
      ∀ row, ∃ cost,
        augmentedDiagramEdgeCost A B row (matching row) = some cost ∧ cost ≤ ε := by
  constructor
  · intro h row
    obtain ⟨cost, hcost⟩ := hcompatible row
    refine ⟨cost, hcost, ?_⟩
    have hrow := bottleneckMatchingCost_edge_le A B matching row
    simpa [hcost] using le_trans hrow h
  · intro h
    apply Finset.max'_le (bottleneckMatchingCostCandidates A B matching)
      (bottleneckMatchingCostCandidates_nonempty A B matching) ε
    intro candidate hcandidate
    rcases Finset.mem_insert.mp hcandidate with hzero | hrowCost
    · simpa [hzero] using hε
    · obtain ⟨row, _hrow, hvalue⟩ := Finset.mem_image.mp hrowCost
      obtain ⟨cost, hcost, hbound⟩ := h row
      have hcandidate_eq : candidate = cost := by
        calc
          candidate = (augmentedDiagramEdgeCost A B row (matching row)).getD 0 := hvalue.symm
          _ = cost := by simp [hcost]
      simpa [hcandidate_eq] using hbound

/-- The finite set of augmented bijections that avoid forbidden edges. -/
noncomputable def bottleneckCompatibleMatchings {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint) :
    Finset ((Fin n ⊕ Fin m) ≃ (Fin m ⊕ Fin n)) := by
  classical
  exact Finset.univ.filter (bottleneckMatchingCompatible A B)

/-- The possible exact bottleneck costs of compatible augmented bijections. -/
noncomputable def bottleneckCandidateCosts {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint) : Finset ℚ := by
  classical
  exact (bottleneckCompatibleMatchings A B).image (bottleneckMatchingCost A B)

theorem diagonalAugmentedMatching_compatible {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint) :
    bottleneckMatchingCompatible A B (diagonalAugmentedMatching n m) := by
  intro row
  cases row with
  | inl i => exact ⟨diagramDiagonalCost (A i), by simp [diagonalAugmentedMatching,
      augmentedDiagramEdgeCost]⟩
  | inr j => exact ⟨diagramDiagonalCost (B j), by simp [diagonalAugmentedMatching,
      augmentedDiagramEdgeCost]⟩

theorem bottleneckCompatibleMatchings_nonempty {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint) :
    (bottleneckCompatibleMatchings A B).Nonempty := by
  classical
  refine ⟨diagonalAugmentedMatching n m, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    diagonalAugmentedMatching_compatible A B⟩⟩

theorem bottleneckCandidateCosts_nonempty {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint) :
    (bottleneckCandidateCosts A B).Nonempty := by
  classical
  obtain ⟨matching, hmatching⟩ := bottleneckCompatibleMatchings_nonempty A B
  refine ⟨bottleneckMatchingCost A B matching, Finset.mem_image.mpr ?_⟩
  exact ⟨matching, hmatching, rfl⟩

/-- Exact rational bottleneck value: the least maximum edge cost among
compatible diagonal-augmented matchings. -/
noncomputable def bottleneckValue {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint) : ℚ :=
  (bottleneckCandidateCosts A B).min' (bottleneckCandidateCosts_nonempty A B)

/-- The exact bottleneck value is feasible and is no larger than any other
feasible threshold. Thus it is the attained minimum of the matching
feasibility predicate, not merely an infimum or a search approximation. -/
theorem bottleneckValue_is_least_feasible {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint)
    (hA : FiniteDiagramValid A) (hB : FiniteDiagramValid B) :
    BottleneckWithin A B (bottleneckValue A B) ∧
      ∀ ε, BottleneckWithin A B ε → bottleneckValue A B ≤ ε := by
  classical
  let candidates := bottleneckCandidateCosts A B
  let hne := bottleneckCandidateCosts_nonempty A B
  let value := candidates.min' hne
  have hvalue_mem : value ∈ candidates := Finset.min'_mem candidates hne
  obtain ⟨matching, hmatching, hcost_eq⟩ := Finset.mem_image.mp hvalue_mem
  have hcompatible : bottleneckMatchingCompatible A B matching :=
    (Finset.mem_filter.mp hmatching).2
  have hvalue_nonneg : 0 ≤ value := by
    rw [← hcost_eq]
    exact bottleneckMatchingCost_nonneg A B matching
  have hvalue_bound : bottleneckMatchingCost A B matching ≤ value := by
    rw [hcost_eq]
  have hfeasible : BottleneckWithin A B value := by
    refine ⟨hvalue_nonneg, hA, hB, matching, ?_⟩
    exact (bottleneckMatchingCost_le_iff A B matching hcompatible value
      hvalue_nonneg).mp hvalue_bound
  refine ⟨?_, ?_⟩
  · simpa [bottleneckValue, candidates, hne, value] using hfeasible
  · intro ε hε
    rcases hε with ⟨hε_nonneg, _hAε, _hBε, other, hother⟩
    have hotherCompatible : bottleneckMatchingCompatible A B other := by
      intro row
      obtain ⟨cost, hcost, _⟩ := hother row
      exact ⟨cost, hcost⟩
    have hotherBound : bottleneckMatchingCost A B other ≤ ε :=
      (bottleneckMatchingCost_le_iff A B other hotherCompatible ε hε_nonneg).mpr hother
    have hotherMem : bottleneckMatchingCost A B other ∈ candidates := by
      apply Finset.mem_image.mpr
      refine ⟨other, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hotherCompatible⟩
    have hmin := Finset.min'_le candidates (bottleneckMatchingCost A B other) hotherMem
    simpa [bottleneckValue, candidates, hne, value] using le_trans hmin hotherBound

/-- The least threshold lies in the finite augmented edge-cost superset
containing the Python comparator's candidates. Exact equality with the
Python candidate array is a separate refinement obligation. -/
theorem bottleneckValue_mem_edgeCandidates {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint) :
    bottleneckValue A B ∈ bottleneckEdgeCandidates A B := by
  classical
  have hmem : bottleneckValue A B ∈ bottleneckCandidateCosts A B := by
    exact Finset.min'_mem (bottleneckCandidateCosts A B)
      (bottleneckCandidateCosts_nonempty A B)
  obtain ⟨matching, hmatching, hcostEq⟩ := Finset.mem_image.mp hmem
  have hcompatible : bottleneckMatchingCompatible A B matching :=
    (Finset.mem_filter.mp hmatching).2
  rw [← hcostEq]
  exact bottleneckMatchingCost_mem_edgeCandidates A B matching hcompatible

/-- For valid finite diagrams, the exact bottleneck optimum is one of the
Python comparator's rational point-pair or diagonal candidates (or the
special zero candidate when both diagrams are empty). This is a theorem about
the exact-`ℚ` semantics; it does not identify NumPy `float64` execution with
that semantics. -/
theorem bottleneckValue_mem_bottleneckPythonCandidateCosts {n m : Nat}
    (A : Fin n → DiagramPoint) (B : Fin m → DiagramPoint)
    (hA : FiniteDiagramValid A) (hB : FiniteDiagramValid B) :
    bottleneckValue A B ∈ bottleneckPythonCandidateCosts A B := by
  classical
  by_cases hempty : n = 0 ∧ m = 0
  · rcases hempty with ⟨hn, hm⟩
    subst n
    subst m
    have hAeq : A = emptyFiniteDiagram := by
      funext i
      exact Fin.elim0 i
    have hBeq : B = emptyFiniteDiagram := by
      funext j
      exact Fin.elim0 j
    have hemptyValid : FiniteDiagramValid emptyFiniteDiagram := by
      intro i
      exact Fin.elim0 i
    have hleastEmpty := bottleneckValue_is_least_feasible
      emptyFiniteDiagram emptyFiniteDiagram hemptyValid hemptyValid
    have hvalueEmpty_nonneg :
        0 ≤ bottleneckValue emptyFiniteDiagram emptyFiniteDiagram :=
      (bottleneckWithin_empty_iff _).mp hleastEmpty.1
    have hvalueEmpty_le :
        bottleneckValue emptyFiniteDiagram emptyFiniteDiagram ≤ 0 :=
      hleastEmpty.2 0 ((bottleneckWithin_empty_iff 0).mpr le_rfl)
    have hvalueEmpty :
        bottleneckValue emptyFiniteDiagram emptyFiniteDiagram = 0 :=
      le_antisymm hvalueEmpty_le hvalueEmpty_nonneg
    rw [hAeq, hBeq, hvalueEmpty, bottleneckPythonCandidateCosts_empty]
    simp
  · have hnm : ¬ (n = 0 ∧ m = 0) := hempty
    obtain ⟨hfeasible, hleast⟩ := bottleneckValue_is_least_feasible A B hA hB
    rcases hfeasible with ⟨hv_nonneg, _hA, _hB, matching, hedgeBounds⟩
    have hcompatible : bottleneckMatchingCompatible A B matching := by
      intro row
      obtain ⟨cost, hcost, _hbound⟩ := hedgeBounds row
      exact ⟨cost, hcost⟩
    have hmax_le : bottleneckMatchingCost A B matching ≤ bottleneckValue A B :=
      (bottleneckMatchingCost_le_iff A B matching hcompatible
        (bottleneckValue A B) hv_nonneg).mpr hedgeBounds
    have hmatching_feasible : BottleneckWithin A B
        (bottleneckMatchingCost A B matching) := by
      refine ⟨bottleneckMatchingCost_nonneg A B matching, hA, hB, matching, ?_⟩
      exact (bottleneckMatchingCost_le_iff A B matching hcompatible
        (bottleneckMatchingCost A B matching)
        (bottleneckMatchingCost_nonneg A B matching)).mp le_rfl
    have hvalue_le : bottleneckValue A B ≤ bottleneckMatchingCost A B matching :=
      hleast (bottleneckMatchingCost A B matching) hmatching_feasible
    have hvalue_eq_max : bottleneckValue A B = bottleneckMatchingCost A B matching :=
      le_antisymm hvalue_le hmax_le
    rcases lt_or_eq_of_le hv_nonneg with hv_pos | hv_zero
    · rcases bottleneckMatchingCost_is_zero_or_edge A B matching hcompatible with
        hmax_zero | ⟨row, cost, hedge, hmax_eq⟩
      · rw [← hvalue_eq_max] at hmax_zero
        exact False.elim ((ne_of_gt hv_pos) hmax_zero)
      · have hcost_eq_value : cost = bottleneckValue A B := by
          calc
            cost = bottleneckMatchingCost A B matching := hmax_eq.symm
            _ = bottleneckValue A B := hvalue_eq_max.symm
        rcases augmentedDiagramEdgeCost_mem_pythonCandidates_or_zero
            A B hnm row (matching row) cost hedge with hmem | hcost_zero
        · rw [← hcost_eq_value]
          exact hmem
        · rw [hcost_eq_value] at hcost_zero
          exact False.elim ((ne_of_gt hv_pos) hcost_zero)
    · have hvalue_zero : bottleneckValue A B = 0 := hv_zero.symm
      by_cases hn : n = 0
      · have hm : 0 < m := Nat.pos_of_ne_zero (fun hm => hnm ⟨hn, hm⟩)
        let j : Fin m := ⟨0, hm⟩
        let row : Fin n ⊕ Fin m := matching.symm (Sum.inl j)
        have hmap : matching row = Sum.inl j := by
          dsimp [row]
          exact matching.apply_symm_apply (Sum.inl j)
        cases hrow : row with
        | inl i =>
            subst n
            exact Fin.elim0 i
        | inr j' =>
            subst n
            obtain ⟨cost, hedge, hbound⟩ := hedgeBounds row
            have hmap' : matching (Sum.inr j') = Sum.inl j := by
              simpa [hrow] using hmap
            have hedgeRow : augmentedDiagramEdgeCost A B (Sum.inr j')
                (matching (Sum.inr j')) = some cost := by
              simpa [hrow] using hedge
            rw [hmap'] at hedgeRow
            have hedge' : augmentedDiagramEdgeCost A B (Sum.inr j') (Sum.inl j) =
                some cost := by
              exact hedgeRow
            have hcost_nonneg := augmentedDiagramEdgeCost_nonneg_of_valid
              A B hA hB (Sum.inr j') (Sum.inl j) cost hedge'
            have hcost_zero : cost = 0 := by
              apply le_antisymm
              · simpa [hvalue_zero] using hbound
              · exact hcost_nonneg
            have hdiag : cost = diagramDiagonalCost (B j') := by
              simp only [augmentedDiagramEdgeCost] at hedge'
              split at hedge'
              · injection hedge' with hc
                exact hc.symm
              · cases hedge'
            have hdiag_zero : diagramDiagonalCost (B j') = 0 :=
              hdiag.symm.trans hcost_zero
            rw [hvalue_zero, ← hdiag_zero]
            exact diagramDiagonalCost_right_mem_bottleneckPythonCandidateCosts
              A B hnm j'
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        let i : Fin n := ⟨0, hnpos⟩
        obtain ⟨cost, hedge, hbound⟩ := hedgeBounds (Sum.inl i)
        have hcost_nonneg := augmentedDiagramEdgeCost_nonneg_of_valid
          A B hA hB (Sum.inl i) (matching (Sum.inl i)) cost hedge
        have hcost_zero : cost = 0 := by
          apply le_antisymm
          · simpa [hvalue_zero] using hbound
          · exact hcost_nonneg
        have hmem := augmentedDiagramEdgeCost_leftPoint_mem_pythonCandidates
          A B hnm i (matching (Sum.inl i)) cost hedge
        rw [hvalue_zero, ← hcost_zero]
        exact hmem

/-- The exact bottleneck value of two empty diagrams is zero, matching the
explicit empty-input branch of the Python comparator. -/
theorem bottleneckValue_empty :
    bottleneckValue emptyFiniteDiagram emptyFiniteDiagram = 0 := by
  have hvalid : FiniteDiagramValid emptyFiniteDiagram := by
    intro i
    exact Fin.elim0 i
  have hleast := bottleneckValue_is_least_feasible emptyFiniteDiagram
    emptyFiniteDiagram hvalid hvalid
  have hnonneg : 0 ≤ bottleneckValue emptyFiniteDiagram emptyFiniteDiagram := by
    exact (bottleneckWithin_empty_iff _).mp hleast.1
  have hle : bottleneckValue emptyFiniteDiagram emptyFiniteDiagram ≤ 0 :=
    hleast.2 0 ((bottleneckWithin_empty_iff 0).mpr le_rfl)
  exact le_antisymm hle hnonneg

end SelfReference.AgentMemoryPythonPort

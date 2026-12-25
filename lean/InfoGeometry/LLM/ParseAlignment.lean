/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.FiniteParse
import InfoGeometry.LLM.AlignmentPolytope

/-!
# Parse posteriors and permutation readouts

Reconstructed on 2026-12-15 from preserved grammar and alignment owners.
An ordered parse is not a permutation. A supplied readout assigns one
permutation to each selected derivation; the same posterior is then used
for every edge. The resulting coupling is a convex mixture of exactly
those alignments. Duplicate readouts retain their distinct parse weights.
-/

noncomputable section

namespace InfoGeometry.LLM.ParseAlignment

open Matrix Convexity InfoGeometry.BalancedAttention

variable {D n : Type*} [Fintype D] [DecidableEq D] [DecidableEq n]

/-- Derivations whose readout sends the selected source to the selected target. -/
def edgeEvent (align : D → Equiv.Perm n) (i j : n) : Finset D :=
  Finset.univ.filter fun d => align d i = j

omit [DecidableEq D] in
@[simp] theorem mem_edgeEvent (align : D → Equiv.Perm n) (i j : n) (d : D) :
    d ∈ edgeEvent align i j ↔ align d i = j := by
  simp [edgeEvent]

/-- Jointly average the hard alignment matrices with one posterior on parses. -/
def coupling (p : StdSimplex ℝ D) (align : D → Equiv.Perm n) : Matrix n n ℝ :=
  ∑ d, p.weights d • (align d).permMatrix ℝ

/-- A matrix entry is an event probability on the original derivation space. -/
theorem coupling_entry (p : StdSimplex ℝ D) (align : D → Equiv.Perm n) (i j : n) :
    coupling p align i j = FiniteParse.eventMass p.weights (edgeEvent align i j) := by
  simp only [coupling, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    FiniteParse.eventMass]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : align d i = j
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, h]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, h]

omit [DecidableEq D] in
theorem coupling_mem_alignmentHull (p : StdSimplex ℝ D) (align : D → Equiv.Perm n) :
    coupling p align ∈ alignmentHull (Set.range align) := by
  exact (mem_alignmentHull_range_iff align _).mpr
    ⟨p.weights, p.nonneg, p.total_of_fintype, rfl⟩

omit [DecidableEq D] in
/-- Any parse posterior whose hard readouts are three-position cyclic shifts
inherits the quantitative `3/8` obstruction from the restricted alignment hull.
The condition is on every derivation's readout, so the bound applies to their
full posterior mixture, including duplicate readouts. -/
theorem coupling_cyclic_obstruction_gap
    (p : StdSimplex ℝ D) (align : D → Equiv.Perm (Fin 3))
    (halign : ∀ d, align d ∈ Set.range cyclicShift) :
    (3 / 8 : ℝ) ≤ max
      |cyclicObstruction 0 0 - coupling p align 0 0|
      |cyclicObstruction 2 2 - coupling p align 2 2| := by
  have hsubset : Set.range align ⊆ Set.range cyclicShift := by
    rintro σ ⟨d, rfl⟩
    exact halign d
  have hmem : coupling p align ∈ alignmentHull (Set.range cyclicShift) :=
    (convexHull_mono (Set.image_mono hsubset)) (coupling_mem_alignmentHull p align)
  exact cyclicObstruction_hull_gap_ge_three_eighths (coupling p align) hmem

omit [DecidableEq D] in
/-- Convex-hull membership is equivalent to an actual posterior on the
supplied derivation labels, even if several labels have the same readout. -/
theorem realizable_iff (align : D → Equiv.Perm n) (P : Matrix n n ℝ) :
    P ∈ alignmentHull (Set.range align) ↔ ∃ p : StdSimplex ℝ D, coupling p align = P := by
  constructor
  · intro h
    obtain ⟨w, hw, hs, he⟩ := (mem_alignmentHull_range_iff align P).mp h
    let p : StdSimplex ℝ D := {
      weights := Finsupp.equivFunOnFinite.symm w
      nonneg := by intro d; simpa using hw d
      total := by simpa [Finsupp.sum_fintype] using hs }
    refine ⟨p, ?_⟩
    simpa [coupling, p] using he
  · rintro ⟨p, rfl⟩
    exact coupling_mem_alignmentHull p align

/-- A grammatical implication between events survives the shared posterior. -/
theorem event_le_edge (p : StdSimplex ℝ D) (align : D → Equiv.Perm n)
    (s : Finset D) (i j : n) (h : ∀ d ∈ s, align d i = j) :
    FiniteParse.eventMass p.weights s ≤ coupling p align i j := by
  rw [coupling_entry]
  apply FiniteParse.eventMass_mono p.weights p.nonneg
  intro d hd
  exact (mem_edgeEvent align i j d).mpr (h d hd)

theorem forbidden_edge (p : StdSimplex ℝ D) (align : D → Equiv.Perm n)
    (i j : n) (h : ∀ d, align d i ≠ j) : coupling p align i j = 0 := by
  rw [coupling_entry]
  simp [FiniteParse.eventMass, edgeEvent, h]

variable [Fintype n]

omit [DecidableEq D] in
/-- Unit row and column marginals are inherited from the permutation readouts. -/
theorem coupling_bistochastic (p : StdSimplex ℝ D) (align : D → Equiv.Perm n) :
    coupling p align ∈ doublyStochastic ℝ n :=
  alignmentHull_subset_doublyStochastic _ (coupling_mem_alignmentHull p align)

omit [DecidableEq D] in
theorem row_mass (p : StdSimplex ℝ D) (align : D → Equiv.Perm n) (i : n) :
    ∑ j, coupling p align i j = 1 :=
  sum_row_of_mem_doublyStochastic (coupling_bistochastic p align) i

omit [DecidableEq D] in
theorem column_mass (p : StdSimplex ℝ D) (align : D → Equiv.Perm n) (j : n) :
    ∑ i, coupling p align i j = 1 :=
  sum_col_of_mem_doublyStochastic (coupling_bistochastic p align) j

omit [DecidableEq D] in
/-- An excluded hard alignment cannot be manufactured by mixing parses. -/
theorem excluded_permutation (p : StdSimplex ℝ D) (align : D → Equiv.Perm n)
    (σ : Equiv.Perm n) (hσ : σ ∉ Set.range align) :
    coupling p align ≠ σ.permMatrix ℝ := by
  intro he
  have hm := coupling_mem_alignmentHull p align
  rw [he, permMatrix_mem_alignmentHull_iff] at hm
  exact hσ hm

end InfoGeometry.LLM.ParseAlignment

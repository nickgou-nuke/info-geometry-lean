/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.AlignmentPolytope
import InfoGeometry.LLM.ParseMarginals

/-!
# Coupling a monolingual chart and a permutation readout

A model with both readouts supplies a tree F d and a permutation r d for
each derivation. Marginalizing the same posterior enforces implications
between spans and edges. Separate convex-hull membership can lose them.
-/

namespace InfoGeometry.BalancedAttention

open InfoGeometry.LLM.ParseMarginals

variable {α D : Type*} {n : ℕ} [Fintype D]
variable (F : D → {t : BinaryTree α // t.numLeaves = n}) (r : D → Equiv.Perm (Fin n))

/-- One distribution must realize both observations of the same derivation. -/
def jointMarginals (x : Cell n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ w : D → ℝ, (∀ d, 0 ≤ w d) ∧ (∑ d, w d) = 1 ∧ marginal F w = x ∧
    ∑ d, w d • (r d).permMatrix ℝ = P

variable {x : Cell n → ℝ} {P : Matrix (Fin n) (Fin n) ℝ}

theorem jointMarginals_projections (h : jointMarginals F r x P) :
    x ∈ chart F ∧ P ∈ alignmentHull (Set.range r) := by
  obtain ⟨w, hw, hs, rfl, he⟩ := h
  exact ⟨marginal_mem F w hw hs, (mem_alignmentHull_range_iff r P).mpr ⟨w, hw, hs, he⟩⟩

/-- Every derivation with this span takes this edge. Therefore its posterior
span probability is bounded by the edge probability. -/
theorem jointMarginals_span_le_edge (h : jointMarginals F r x P) (p : Cell n) (i j : Fin n)
    (himplies : ∀ d, endpoints p ∈ spans (F d).val 0 → r d i = j) :
    x p ≤ P i j := by
  obtain ⟨w, hw, _, rfl, rfl⟩ := h
  simp only [marginal, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (hw d)
  by_cases hd : endpoints p ∈ spans (F d).val 0
  · simp [incidence, hd, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, himplies d hd]
  · rw [incidence, if_neg hd]
    exact nonneg_of_mem_doublyStochastic permMatrix_mem_doublyStochastic

/-- Conditional obstruction. If one derivation has the span and another
misses its forced edge, the two separate hulls contain an incompatible pair. -/
theorem separate_hulls_insufficient (p : Cell n) (i j : Fin n)
    (himplies : ∀ d, endpoints p ∈ spans (F d).val 0 → r d i = j)
    (d e : D) (hd : endpoints p ∈ spans (F d).val 0) (he : r e i ≠ j) :
    incidence (F d) ∈ chart F ∧ (r e).permMatrix ℝ ∈ alignmentHull (Set.range r) ∧
      ¬ jointMarginals F r (incidence (F d)) ((r e).permMatrix ℝ) := by
  refine ⟨subset_convexHull ℝ _ ⟨d, rfl⟩,
    (permMatrix_mem_alignmentHull_iff _ _).mpr ⟨e, rfl⟩, ?_⟩
  intro h
  have hle := jointMarginals_span_le_edge F r h p i j himplies
  have hz : (r e).permMatrix ℝ i j = 0 := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, he, Ne.symm he]
  rw [incidence, if_pos hd, hz] at hle
  exact zero_lt_one.not_ge hle

end InfoGeometry.BalancedAttention

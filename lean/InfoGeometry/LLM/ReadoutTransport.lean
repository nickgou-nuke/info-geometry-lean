/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.KrausAttentionReadout
import InfoGeometry.Optimization.Majorization
import InfoGeometry.Quantum.KrausSinkhorn
import InfoGeometry.Routing.RectangularLogSinkhorn

/-!
# Rectangular Kraus readouts, transport and majorization

The marginal constraints determine the diagonals of the two identity images.
The matrix-unit construction realizes every feasible table with both identity
images diagonal. For general families diagonal scalings commute with readout,
while the off-diagonal terms of the full images remain unconstrained.
-/

namespace InfoGeometry.BalancedAttention

open Matrix
open InfoGeometry.Optimization
open InfoGeometry.Quantum.KrausSinkhorn
open InfoGeometry.Routing.RectangularLogSinkhorn

variable {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]
variable [DecidableEq I] [DecidableEq J]

/-- Feasibility of the measured table constrains precisely the diagonal entries. -/
theorem krausTransition_mem_transportPolytope_iff
    (A : R → Matrix I J ℝ) (a : I → ℝ) (b : J → ℝ) :
    (fun i j => krausTransition A i j) ∈ transportPolytope a b ↔
      diag (push A 1) = a ∧ diag (pull A 1) = b := by
  have hr (i : I) : (∑ j, krausTransition A i j) = diag (push A 1) i := by
    simpa only [push, Matrix.mul_one, diag_apply] using krausTransition_row_sum A i
  have hc (j : J) : (∑ i, krausTransition A i j) = diag (pull A 1) j := by
    simpa only [pull, push, transpose_transpose, Matrix.mul_one, diag_apply] using
      krausTransition_col_sum A j
  constructor
  · intro h
    exact ⟨funext fun i => (hr i).symm.trans (h.2.1 i),
      funext fun j => (hc j).symm.trans (h.2.2 j)⟩
  · rintro ⟨ha, hb⟩
    exact ⟨krausTransition_nonneg A, fun i => (hr i).trans (congrFun ha i),
      fun j => (hc j).trans (congrFun hb j)⟩

/-- Arbitrary real diagonal multipliers act by their entrywise squares. -/
theorem krausTransition_reweight_diagonal
    (A : R → Matrix I J ℝ) (x : I → ℝ) (y : J → ℝ) :
    krausTransition (reweight A (diagonal x) (diagonal y)) =
      diagonal (fun i => (x i) ^ 2) * krausTransition A * diagonal (fun j => (y j) ^ 2) := by
  apply Matrix.ext
  intro i j
  simp only [krausTransition, Matrix.of_apply, reweight, Matrix.mul_diagonal,
    Matrix.diagonal_mul, mul_pow, Finset.mul_sum, Finset.sum_mul]

/-- The classical scaling orbit is the measured orbit of square-root congruences. -/
theorem krausTransition_reweight_root
    (A : R → Matrix I J ℝ) (u : I → ℝ) (v : J → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) :
    krausTransition (reweight A (root u) (root v)) =
      diagonal u * krausTransition A * diagonal v := by
  unfold root
  rw [krausTransition_reweight_diagonal,
    show (fun i => (Real.sqrt (u i)) ^ 2) = u from funext fun i => Real.sq_sqrt (hu i),
    show (fun j => (Real.sqrt (v j)) ^ 2) = v from funext fun j => Real.sq_sqrt (hv j)]

/-- Reading the matrix-unit realization on each basis state recovers the table. -/
theorem krausTransition_transition (K : Matrix I J ℝ) (hK : ∀ i j, 0 ≤ K i j) :
    krausTransition (transition K) = K := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← diag_kraus_diagonal]
  change diag (push (transition K) (diagonal (Pi.single j 1))) = _
  rw [push_transition K hK, diag_diagonal]
  funext i
  simp only [Matrix.diagonal_apply_eq, Matrix.mulVec_apply_eq_sum]

/-- A prescribed plan admits a realization with both *full* identity images
diagonal. This construction allows zero entries and vanishing marginals. -/
theorem transportPolytope_iff_exists_kraus
    (K : Matrix I J ℝ) (a : I → ℝ) (b : J → ℝ) :
    (fun i j => K i j) ∈ transportPolytope a b ↔
      ∃ A : I × J → Matrix I J ℝ, krausTransition A = K ∧
        push A 1 = diagonal a ∧ pull A 1 = diagonal b := by
  constructor
  · intro h
    refine ⟨transition K, krausTransition_transition K h.1, ?_, ?_⟩
    · rw [push_transition K h.1]
      apply congrArg diagonal
      funext i
      simp only [Matrix.one_apply_eq, mul_one]
      exact h.2.1 i
    · rw [pull_transition K h.1]
      apply congrArg diagonal
      funext j
      simp only [Matrix.one_apply_eq, mul_one]
      exact h.2.2 j
  · rintro ⟨A, rfl, ha, hb⟩
    apply (krausTransition_mem_transportPolytope_iff A a b).mpr
    rw [ha, hb, diag_diagonal, diag_diagonal]
    exact ⟨rfl, rfl⟩

/-- A square family satisfying both completeness laws majorizes its measured
output on diagonal inputs. Signed vectors are allowed. -/
theorem kraus_readout_majorized (A : R → Matrix I I ℝ)
    (hf : push A 1 = 1) (hb : pull A 1 = 1) (p : I → ℝ) :
    majorized (diag (push A (diagonal p))) p := by
  rw [show diag (push A (diagonal p)) = krausTransition A *ᵥ p from diag_kraus_diagonal A p]
  apply majorized_of_mem_doublyStochastic
  exact krausTransition_mem_doublyStochastic A
    (by simpa only [pull, push, Matrix.mul_one, transpose_transpose] using hb)
    (by simpa only [push, Matrix.mul_one] using hf)

/-- Majorization is equivalent to exact diagonal-to-diagonal transport by some
unital trace-preserving real Kraus family with at most one slot per pair. -/
theorem majorized_iff_exists_kraus_diagonal (q p : I → ℝ) :
    majorized q p ↔ ∃ A : I × I → Matrix I I ℝ,
      push A 1 = 1 ∧ pull A 1 = 1 ∧ push A (diagonal p) = diagonal q := by
  constructor
  · intro h
    obtain ⟨M, hM, hp⟩ := (majorized_iff_exists_doublyStochastic q p).mp h
    obtain ⟨hn, hr, hc⟩ := mem_doublyStochastic_iff_sum.mp hM
    refine ⟨transition M, ?_, ?_, ?_⟩
    · rw [push_transition M hn]
      simp only [Matrix.one_apply_eq, mul_one, hr, diagonal_one]
    · rw [pull_transition M hn]
      simp only [Matrix.one_apply_eq, mul_one, hc, diagonal_one]
    · rw [push_transition M hn, ← hp]
      apply congrArg diagonal
      funext i
      simp only [Matrix.diagonal_apply_eq, Matrix.mulVec_apply_eq_sum]
  · rintro ⟨A, hf, hb, hq⟩
    simpa only [hq, diag_diagonal] using kraus_readout_majorized A hf hb p

end InfoGeometry.BalancedAttention

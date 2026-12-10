/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.NoncommutativeKrausChannel
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Basic.Real.Star
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Classical readout of finite real Kraus families

Columns index input coordinates and rows index output coordinates. The
readout takes the diagonal after applying the full matrix action to a
diagonal input. The output itself can have off-diagonal entries.
-/

noncomputable section

namespace InfoGeometry.BalancedAttention

open Matrix
open InfoGeometry.OperatorAlgebra.NoncommutativeKrausChannel

variable {m n κ : Type*} [Fintype κ]

/-- Squared amplitudes summed over the Kraus index. -/
def krausTransition (K : κ → Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j => ∑ k, (K k i j) ^ 2

theorem krausTransition_nonneg (K : κ → Matrix m n ℝ) (i : m) (j : n) :
    0 ≤ krausTransition K i j :=
  Finset.sum_nonneg fun k _ => sq_nonneg (K k i j)

/-- A measurement in the output basis after a real Kraus action on a
diagonal input is exactly multiplication by the transition table. -/
theorem diag_kraus_diagonal [Fintype n] [DecidableEq n]
    (K : κ → Matrix m n ℝ) (p : n → ℝ) :
    Matrix.diag (∑ k, K k * Matrix.diagonal p * (K k)ᵀ) = krausTransition K *ᵥ p := by
  funext i
  rw [Matrix.diag_apply, Matrix.sum_apply]
  calc
    _ = ∑ k, ∑ j, (K k i j) ^ 2 * p j := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply, pow_two, mul_right_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [krausTransition, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]

/-- The row marginal reads the diagonal of the forward image of the identity. -/
theorem krausTransition_row_sum [Fintype n] (K : κ → Matrix m n ℝ) (i : m) :
    (∑ j, krausTransition K i j) = (∑ k, K k * (K k)ᵀ) i i := by
  simp only [krausTransition, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.transpose_apply, pow_two]
  exact Finset.sum_comm

/-- The column marginal reads the diagonal of the dual image of the identity. -/
theorem krausTransition_col_sum [Fintype m] (K : κ → Matrix m n ℝ) (j : n) :
    (∑ i, krausTransition K i j) = (∑ k, (K k)ᵀ * K k) j j := by
  simp only [krausTransition, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.transpose_apply, pow_two]
  exact Finset.sum_comm

variable [Fintype n] [DecidableEq n]

/-- The two operator completeness laws give the two classical marginals. -/
theorem krausTransition_mem_doublyStochastic (K : κ → Matrix n n ℝ)
    (htrace : ∑ k, (K k)ᵀ * K k = 1) (hunital : ∑ k, K k * (K k)ᵀ = 1) :
    krausTransition K ∈ doublyStochastic ℝ n := by
  refine mem_doublyStochastic_iff_sum.mpr ⟨krausTransition_nonneg K, ?_, ?_⟩
  · intro i
    rw [krausTransition_row_sum, hunital, Matrix.one_apply_eq]
  · intro j
    rw [krausTransition_col_sum, htrace, Matrix.one_apply_eq]

/-- A single distribution on permutations reproduces every diagonal readout.
Only the measured action on diagonal inputs is decomposed. -/
theorem exists_perm_mixture_kraus_readout (K : κ → Matrix n n ℝ)
    (htrace : ∑ k, (K k)ᵀ * K k = 1) (hunital : ∑ k, K k * (K k)ᵀ = 1) :
    ∃ w : Equiv.Perm n → ℝ, (∀ σ, 0 ≤ w σ) ∧ (∑ σ, w σ) = 1 ∧
      ∀ p : n → ℝ, Matrix.diag (krausChannel K (Matrix.diagonal p)) =
        ∑ σ, w σ • (σ.permMatrix ℝ *ᵥ p) := by
  obtain ⟨w, hw, hmass, hmix⟩ := exists_eq_sum_perm_of_mem_doublyStochastic
    (krausTransition_mem_doublyStochastic K htrace hunital)
  refine ⟨w, hw, hmass, fun p => ?_⟩
  simp only [krausChannel, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [diag_kraus_diagonal, ← hmix, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]

/-- A single real orthogonal amplitude matrix gives an orthostochastic table. -/
theorem orthogonal_sq_mem_doublyStochastic (U : Matrix n n ℝ)
    (hl : Uᵀ * U = 1) (hr : U * Uᵀ = 1) :
    (Matrix.of fun i j => (U i j) ^ 2) ∈ doublyStochastic ℝ n := by
  simpa only [krausTransition, Fintype.sum_unique] using
    krausTransition_mem_doublyStochastic (fun _ : Unit => U)
      (by simpa only [Fintype.sum_unique] using hl)
      (by simpa only [Fintype.sum_unique] using hr)

/-- For two real amplitude components the real parts of the two unitary
identities suffice. No assumption on their cross terms is required. -/
theorem amplitudePair_mem_doublyStochastic (A B : Matrix n n ℝ)
    (hl : Aᵀ * A + Bᵀ * B = 1) (hr : A * Aᵀ + B * Bᵀ = 1) :
    (Matrix.of fun i j => (A i j) ^ 2 + (B i j) ^ 2) ∈ doublyStochastic ℝ n := by
  have h := krausTransition_mem_doublyStochastic (fun b : Bool => cond b A B)
    (by rw [Fintype.sum_bool]; exact hl)
    (by rw [Fintype.sum_bool]; exact hr)
  simp only [krausTransition, Fintype.sum_bool] at h
  exact h

end InfoGeometry.BalancedAttention

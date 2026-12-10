/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Star
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Forgetting context in a real amplitude table

The entries of `F` are amplitudes. Their squares carry joint mass. We keep
the word index first, as in `Quantum.MatrixBoundaryPurification`, and extend
the real two-index convention of `BipartiteSeparabilityAndPeirceEntanglement`
to arbitrary finite vocabulary and context types.

The two binary tables below induce exactly the same joint probability
distribution. One sign change makes the reduced state mixed, so this
distinction cannot be inferred from classical joint frequencies alone.
-/

noncomputable section

namespace InfoGeometry.Quantum.ContextReduction

open Matrix

variable {W C : Type*}

/-- Outer product of the joint word-context amplitude. -/
def joint (F : Matrix W C ℝ) : Matrix (W × C) (W × C) ℝ :=
  vecMulVec (fun p => F p.1 p.2) (fun p => F p.1 p.2)

theorem joint_posSemidef [Fintype W] [Fintype C] (F : Matrix W C ℝ) :
    (joint F).PosSemidef := by
  let v : W × C → ℝ := fun p => F p.1 p.2
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · unfold Matrix.IsHermitian
    apply Matrix.ext
    intro i j
    exact mul_comm (v j) (v i)
  · intro x
    change 0 ≤ x ⬝ᵥ vecMulVec v v *ᵥ x
    rw [dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct, smul_eq_mul, dotProduct_comm v x]
    exact mul_self_nonneg _

variable [Fintype C]

/-- Partial trace over the second factor. No normalization by context count. -/
def traceContext : Matrix (W × C) (W × C) ℝ →ₗ[ℝ] Matrix W W ℝ where
  toFun X := Matrix.of fun i j => ∑ c, X (i, c) (j, c)
  map_add' X Y := by
    apply Matrix.ext
    intro i j
    simp [Finset.sum_add_distrib]
  map_smul' r X := by
    apply Matrix.ext
    intro i j
    simp [Finset.mul_sum]

theorem traceContext_apply (X : Matrix (W × C) (W × C) ℝ) (i j : W) :
    traceContext X i j = ∑ c, X (i, c) (j, c) := rfl

theorem trace_traceContext [Fintype W] (X : Matrix (W × C) (W × C) ℝ) :
    trace (traceContext X) = trace X := by
  simp only [Matrix.trace, diag_apply, traceContext_apply]
  rw [Fintype.sum_prod_type]

section Slices

variable [Fintype W] [DecidableEq W] [DecidableEq C]

/-- The rectangular Kraus operator that reads a single context slice. -/
def slice (c : C) : Matrix W (W × C) ℝ :=
  Matrix.of fun i => Pi.single (i, c) 1

theorem slice_apply (X : Matrix (W × C) (W × C) ℝ) (c : C) (i j : W) :
    (slice (W := W) c * X * (slice (W := W) c)ᵀ) i j = X (i, c) (j, c) := by
  change (fun p => Pi.single (i, c) (1 : ℝ) ⬝ᵥ (fun q => X q p)) ⬝ᵥ
    Pi.single (j, c) (1 : ℝ) = _
  rw [dotProduct_single_one, single_one_dotProduct]

theorem traceContext_kraus (X : Matrix (W × C) (W × C) ℝ) :
    traceContext X = ∑ c : C, slice (W := W) c * X * (slice (W := W) c)ᵀ := by
  apply Matrix.ext
  intro i j
  simp only [traceContext_apply, Matrix.sum_apply, slice_apply]

end Slices

/-- Discarding two registers successively agrees with discarding the joint
register. The explicit change of indices preserves their order. -/
theorem traceContext_twice {B : Type*} [Fintype B]
    (X : Matrix ((W × B) × C) ((W × B) × C) ℝ) :
    traceContext (traceContext X) =
      traceContext (X.submatrix (Equiv.prodAssoc W B C).symm (Equiv.prodAssoc W B C).symm) := by
  apply Matrix.ext
  intro i j
  simp only [traceContext_apply, Fintype.sum_prod_type, submatrix_apply]
  rfl

theorem traceContext_posSemidef {X : Matrix (W × C) (W × C) ℝ}
    (hX : X.PosSemidef) : (traceContext X).PosSemidef := by
  have h : traceContext X =
      ∑ c : C, X.submatrix (fun w => (w, c)) (fun w => (w, c)) := by
    apply Matrix.ext
    intro i j
    simp only [traceContext_apply, Matrix.sum_apply, submatrix_apply]
  rw [h]
  apply Matrix.posSemidef_sum
  intro c _
  exact hX.submatrix (fun w => (w, c))

/-- Positivity survives applying the channel to every block of a reference system. -/
theorem traceContext_amplification_posSemidef {R : Type*}
    {X : Matrix (R × (W × C)) (R × (W × C)) ℝ} (hX : X.PosSemidef) :
    (Matrix.of fun a b : R × W =>
      traceContext (X.submatrix (Prod.mk a.1) (Prod.mk b.1)) a.2 b.2).PosSemidef := by
  let e : (R × W) × C → R × (W × C) := fun p => (p.1.1, p.1.2, p.2)
  change (traceContext (X.submatrix e e)).PosSemidef
  exact traceContext_posSemidef (hX.submatrix e)

/-- Gram matrix on the retained word index. -/
def reduced (F : Matrix W C ℝ) : Matrix W W ℝ := F * Fᵀ

theorem reduced_apply (F : Matrix W C ℝ) (i j : W) :
    reduced F i j = ∑ c, F i c * F j c := rfl

theorem traceContext_joint (F : Matrix W C ℝ) :
    traceContext (joint F) = reduced F := by
  apply Matrix.ext
  intro i j
  rfl

theorem reduced_posSemidef [Fintype W] (F : Matrix W C ℝ) :
    (reduced F).PosSemidef := by
  rw [← traceContext_joint]
  exact traceContext_posSemidef (joint_posSemidef F)

theorem reduced_diag (F : Matrix W C ℝ) (i : W) :
    reduced F i i = ∑ c, F i c ^ 2 := by
  simp only [reduced_apply, sq]

theorem trace_reduced [Fintype W] (F : Matrix W C ℝ) :
    trace (reduced F) = ∑ i, ∑ c, F i c ^ 2 := by
  simp only [Matrix.trace, diag_apply, reduced_diag]

theorem joint_idempotent [Fintype W] (F : Matrix W C ℝ) (h : trace (reduced F) = 1) :
    IsIdempotentElem (joint F) := by
  have ht : trace (joint F) = 1 := by
    rw [← trace_traceContext, traceContext_joint, h]
  unfold joint at ht ⊢
  rw [trace_vecMulVec] at ht
  rw [IsIdempotentElem, vecMulVec_mul_vecMulVec, ht, one_smul]

section Binary

/-- A single relative sign distinguishes these equally weighted tables. -/
def binaryAmplitude (flip : Bool) : Matrix Bool Bool ℝ :=
  Matrix.of fun i j =>
    if flip = true ∧ i = true ∧ j = true then -(1 / 2) else 1 / 2

theorem binary_probabilities (flip i j : Bool) :
    binaryAmplitude flip i j ^ 2 = 1 / 4 := by
  rw [binaryAmplitude, Matrix.of_apply]
  split <;> norm_num

theorem binary_mass (flip : Bool) : trace (reduced (binaryAmplitude flip)) = 1 := by
  rw [trace_reduced]
  norm_num [Fintype.sum_bool, binary_probabilities]

theorem binary_joint_pure (flip : Bool) :
    (joint (binaryAmplitude flip)).PosSemidef ∧
    trace (joint (binaryAmplitude flip)) = 1 ∧
    IsIdempotentElem (joint (binaryAmplitude flip)) := by
  exact ⟨joint_posSemidef _,
    by rw [← trace_traceContext, traceContext_joint, binary_mass],
    joint_idempotent _ (binary_mass flip)⟩

theorem binary_product :
    ∃ u v : Bool → ℝ, ∀ i j, binaryAmplitude false i j = u i * v j := by
  exact ⟨fun _ => 1, fun _ => 1 / 2, fun i j => by simp [binaryAmplitude]⟩

/-- The cross products would agree for every factorization as a single tensor. -/
theorem binary_nonproduct :
    ¬ ∃ u v : Bool → ℝ, ∀ i j, binaryAmplitude true i j = u i * v j := by
  rintro ⟨u, v, h⟩
  have he : binaryAmplitude true false false * binaryAmplitude true true true =
      binaryAmplitude true false true * binaryAmplitude true true false := by
    simp only [h]
    ring
  norm_num [binaryAmplitude] at he

theorem binary_flat_pure : IsIdempotentElem (reduced (binaryAmplitude false)) := by
  unfold IsIdempotentElem
  apply Matrix.ext
  intro i j
  norm_num [Matrix.mul_apply, reduced_apply, Fintype.sum_bool, binaryAmplitude]

theorem binary_signed_reduced :
    reduced (binaryAmplitude true) = (1 / 2 : ℝ) • (1 : Matrix Bool Bool ℝ) := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;>
    norm_num [reduced_apply, Fintype.sum_bool, binaryAmplitude, Matrix.one_apply]

/-- The mixed marginal has purity one half. Both joint states have purity one. -/
theorem binary_signed_mixed :
    let ρ := reduced (binaryAmplitude true)
    trace (ρ * ρ) = 1 / 2 ∧ ¬ IsIdempotentElem ρ := by
  dsimp only
  have ht : trace (reduced (binaryAmplitude true) * reduced (binaryAmplitude true)) = 1 / 2 := by
    rw [binary_signed_reduced, smul_mul_assoc, one_mul, trace_smul, trace_smul]
    norm_num
  refine ⟨ht, fun h => ?_⟩
  rw [h.eq, binary_mass] at ht
  norm_num at ht

end Binary

end InfoGeometry.Quantum.ContextReduction

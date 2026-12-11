/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Core.IdempotentIdealLifting
import Mathlib.LinearAlgebra.Matrix.Ideal
set_option autoImplicit false

/-!
# Idempotent and orthogonal-frame lifting in finite matrix rings

The ideal is Mathlib's native `Ideal.matrix`. Its powers are bounded by the
matrices over the corresponding coefficient ideal powers. Thus nilpotence
passes to every finite matrix ring, and the same polynomial correction and
Mathlib's simultaneous orthogonal-frame lifting theorem apply there.
-/

namespace InfoGeometry.Algebra.MatrixIdempotentIdealLifting

open InfoGeometry.Core.IdempotentGraphGrassmannian

variable {R : Type*} [Ring R]
variable (d : Type*) [Fintype d] [DecidableEq d]

instance matrix_isTwoSided (K : Ideal R) [K.IsTwoSided] :
    (K.matrix d).IsTwoSided where
  mul_mem_of_left {A} B hA := by
    intro i j
    rw [Matrix.mul_apply]
    exact K.sum_mem fun k _ => K.mul_mem_right _ (hA i k)

/-- Matrix multiplication only forms sums of products from the coefficient
ideal. This direction suffices to transport its nilpotence bound. -/
theorem matrix_pow_le (K : Ideal R) (n : ℕ) :
    (K.matrix d) ^ n ≤ (K ^ n).matrix d := by
  induction n with
  | zero =>
      simp only [Submodule.pow_zero, Ideal.one_eq_top, Ideal.matrix_top, le_refl]
  | succ n ih =>
      rw [Submodule.pow_succ, Submodule.pow_succ]
      apply Ideal.mul_le.mpr
      intro A hA B hB i j
      rw [Matrix.mul_apply]
      exact (K ^ n * K).sum_mem fun k _ => Ideal.mul_mem_mul (ih hA i k) (hB k j)

/-- The same exponent kills the matrix ideal. -/
theorem matrix_pow_eq_bot (K : Ideal R) {m : ℕ} (hK : K ^ m = ⊥) :
    (K.matrix d) ^ m = ⊥ := by
  apply le_antisymm _ bot_le
  simpa only [hK, Ideal.matrix_bot] using matrix_pow_le d K m

/-- A matrix whose idempotency defect has entries in a nilpotent ideal has
an explicit corrected matrix, with entrywise residue preservation. -/
theorem matrix_idempotent_lift (K : Ideal R) [K.IsTwoSided]
    {E : Matrix d d R} (hE : ∀ i j, idempotencyDefect E i j ∈ K)
    {m n : ℕ} (hK : K ^ m = ⊥) (hmn : m ≤ 2 ^ n) :
    IsIdempotentElem (newtonPeirceStep^[n] E) ∧
      ∀ i j, (newtonPeirceStep^[n] E - E) i j ∈ K :=
  newtonPeirceStep_iterates_lift_of_ideal_pow_eq_bot (K.matrix d) hE
    (matrix_pow_eq_bot d K hK) hmn

/-- Entire finite complete orthogonal frames lift in the matrix ring. -/
theorem matrix_completeOrthogonalIdempotents_lift (K : Ideal R) [K.IsTwoSided]
    {m : ℕ} (hK : K ^ m = ⊥)
    {ι : Type*} [Fintype ι] {e : ι → Matrix d d R ⧸ K.matrix d}
    (he : CompleteOrthogonalIdempotents e) :
    ∃ e' : ι → Matrix d d R, CompleteOrthogonalIdempotents e' ∧
      Ideal.Quotient.mk (K.matrix d) ∘ e' = e :=
  completeOrthogonalIdempotents_lift_of_ideal_pow_eq_bot
    (K.matrix d) (matrix_pow_eq_bot d K hK) he

end InfoGeometry.Algebra.MatrixIdempotentIdealLifting

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Tactic.Linarith

/-!
# Positive inner products and negative Clifford squares

This is the precise obstruction to the intake's simultaneous assumptions that
all real Majorana generators are symmetric and a timelike generator squares to
`-1`. The carrier is an ordinary positive real inner product space. An
indefinite pairing, a skew-adjoint generator, and a densely defined unbounded
operator with a specified domain are separate mathematical settings.
-/

namespace InfoGeometry.Algebra.MajoranaSignatureObstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A symmetric real operator with square `-id` forces every vector to vanish. -/
theorem eq_zero_of_symmetric_square_neg_id (A : E →ₗ[ℝ] E)
    (hA : A.IsSymmetric) (hsq : ∀ x, A (A x) = -x) (x : E) : x = 0 := by
  have h := hA (A x) x
  rw [hsq x, inner_neg_left] at h
  have hx : (0 : ℝ) ≤ inner ℝ x x := real_inner_self_nonneg
  have hAx : (0 : ℝ) ≤ inner ℝ (A x) (A x) := real_inner_self_nonneg
  have hz : inner ℝ x x = 0 := by linarith
  exact (inner_self_eq_zero).mp hz

/-- On a nonzero positive real inner product space, the timelike Clifford
square is incompatible with a symmetric generator. -/
theorem symmetric_square_ne_neg_one [Nontrivial E] (A : Module.End ℝ E)
    (hA : A.IsSymmetric) : A * A ≠ -1 := by
  intro hsq
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  apply hx
  apply eq_zero_of_symmetric_square_neg_id A hA
  intro y
  have hy := congrArg (fun T : Module.End ℝ E => T y) hsq
  simpa using hy

/-- A real internal phase with square `-id` must fail ordinary symmetry on a
nonzero positive inner product space. This does not exclude a Krein adjoint. -/
theorem phase_not_symmetric [Nontrivial E] (K : Module.End ℝ E)
    (hK : K * K = -1) : ¬ K.IsSymmetric := by
  intro hs
  exact symmetric_square_ne_neg_one K hs hK

end InfoGeometry.Algebra.MajoranaSignatureObstruction

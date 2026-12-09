/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.PrimeCircleSieveKernel
import InfoGeometry.Canonical.MoorePenrose

/-!
# Certified finite sieve inverse identities

The reciprocal matrix constructed in `PrimeCircleSieveKernel` satisfies the
repository's existing Moore–Penrose and index-one Drazin predicates.  The
inverse laws are proved for this actual matrix; no inverse witness is assumed.
The canonical range projector is the composite projector, so its complement
is the prime-coordinate kernel projector.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.PrimeCircleSieve

open InfoGeometry.Canonical.MoorePenrose
open InfoGeometry.Canonical.Drazin

/-- The explicit reciprocal satisfies all four native canonical Penrose laws. -/
theorem collisionInverse_isMoorePenroseInverse (N : ℕ) :
    IsMoorePenroseInverse (collisionMatrix N) (collisionInverse N) := by
  refine IsMoorePenroseInverse.mk
    (collisionMatrix_inverse_collisionMatrix N)
    (collisionInverse_matrix_collisionInverse N) ?_ ?_
  · rw [collisionMatrix_mul_collisionInverse]
    exact (compositeProjector_isHermitian N).star_eq
  · rw [collisionInverse_mul_collisionMatrix]
    exact (compositeProjector_isHermitian N).star_eq

/-- The same explicit reciprocal is an index-one Drazin inverse. -/
theorem collisionInverse_isDrazinInverse (N : ℕ) :
    IsDrazinInverse (collisionMatrix N) (collisionInverse N) 1 := by
  refine IsDrazinInverse.mk ?_ (collisionInverse_matrix_collisionInverse N) ?_
  · rw [collisionMatrix_mul_collisionInverse, collisionInverse_mul_collisionMatrix]
  · simp only [Nat.reduceAdd, pow_two, pow_one]
    rw [mul_assoc, collisionMatrix_mul_collisionInverse,
      collisionMatrix_mul_compositeProjector]

/-- The canonical Moore–Penrose range projector selects composite coordinates. -/
theorem moorePenrose_rangeProjector_eq_composite (N : ℕ) :
    IsMoorePenroseInverse.rightProjector (collisionMatrix N) (collisionInverse N) =
      compositeProjector N :=
  collisionMatrix_mul_collisionInverse N

/-- The canonical Drazin range projector selects the same composite coordinates. -/
theorem drazin_rangeProjector_eq_composite (N : ℕ) :
    IsDrazinInverse.projection (collisionMatrix N) (collisionInverse N) =
      compositeProjector N :=
  collisionMatrix_mul_collisionInverse N

end InfoGeometry.Arithmetic.PrimeCircleSieve

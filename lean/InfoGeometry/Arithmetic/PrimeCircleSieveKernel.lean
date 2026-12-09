/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.PrimeCircleSieve
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NormNum

/-!
# Finite collision operators for the prime circle sieve

`Fin N` labels the integers `2, …, N + 1`; `N = 0` is allowed.  Each chain is
an actual diagonal real matrix, and its coefficient is membership in the
arithmetic owner's proper nontrivial divisor set.  The finite collision
operator is the sum of these chain projectors.  Its kernel is exactly the
range of the prime-coordinate orthogonal projector.

The composite projector has coefficients zero or one; the collision matrix
weights composite coordinates by their number of proper nontrivial divisors.
No infinite-dimensional operator domain or convergence assertion is made here.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.PrimeCircleSieve

open scoped BigOperators Matrix

/-- Chain `d` selects proper multiples in the window `2, …, N + 1`. -/
def chainProjector (N d : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i => if d ∈ collisionDivisors (i.val + 2) then 1 else 0

/-- The collision multiplicity as a diagonal finite operator. -/
def collisionMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i => (collisionCount (i.val + 2) : ℝ)

/-- The prime-coordinate projector in the same finite window. -/
def primeProjector (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i => if Nat.Prime (i.val + 2) then 1 else 0

/-- The unweighted complementary projector onto composite coordinates. -/
def compositeProjector (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - primeProjector N

/-- Coordinate formula for a chain's action on a finite vector. -/
@[simp] theorem chainProjector_mulVec (N d : ℕ) (x : Fin N → ℝ) (i : Fin N) :
    (chainProjector N d *ᵥ x) i =
      (if d ∈ collisionDivisors (i.val + 2) then 1 else 0) * x i := by
  exact Matrix.mulVec_diagonal _ _ _

/-- Coordinate formula for the collision operator. -/
@[simp] theorem collisionMatrix_mulVec (N : ℕ) (x : Fin N → ℝ) (i : Fin N) :
    (collisionMatrix N *ᵥ x) i = (collisionCount (i.val + 2) : ℝ) * x i := by
  exact Matrix.mulVec_diagonal _ _ _

/-- Coordinate formula for the prime projector. -/
@[simp] theorem primeProjector_mulVec (N : ℕ) (x : Fin N → ℝ) (i : Fin N) :
    (primeProjector N *ᵥ x) i = (if Nat.Prime (i.val + 2) then 1 else 0) * x i := by
  exact Matrix.mulVec_diagonal _ _ _

/-- The collision eigenvalue on a coordinate vector is its arithmetic count. -/
theorem collisionMatrix_single (N : ℕ) (i : Fin N) :
    collisionMatrix N *ᵥ Pi.single i (1 : ℝ) =
      (collisionCount (i.val + 2) : ℝ) • Pi.single i (1 : ℝ) := by
  ext j
  rw [collisionMatrix_mulVec]
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

/-- Each chain operator is idempotent. -/
theorem chainProjector_idempotent (N d : ℕ) :
    chainProjector N d * chainProjector N d = chainProjector N d := by
  unfold chainProjector
  rw [Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  by_cases h : d ∈ collisionDivisors (i.val + 2) <;> simp [h]

/-- Each real chain operator is Hermitian. -/
theorem chainProjector_isHermitian (N d : ℕ) : (chainProjector N d).IsHermitian :=
  Matrix.isHermitian_diagonal _

/-- Chain operators are positive semidefinite. -/
theorem chainProjector_posSemidef (N d : ℕ) : (chainProjector N d).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  dsimp only
  split_ifs <;> norm_num

/-- All chains act by commuting coordinate selections. -/
theorem chainProjectors_commute (N d e : ℕ) :
    Commute (chainProjector N d) (chainProjector N e) :=
  Matrix.commute_diagonal _ _

/-- The finite collision matrix is the finite sum of all contributing chains. -/
theorem collisionMatrix_eq_sum_chainProjector (N : ℕ) :
    collisionMatrix N = ∑ d ∈ Finset.range (N + 2), chainProjector N d := by
  classical
  ext i j
  rw [Matrix.sum_apply]
  by_cases hij : i = j
  · subst j
    simp only [collisionMatrix, chainProjector, Matrix.diagonal_apply_eq]
    exact (sum_collisionIndicator (R := ℝ) (n := i.val + 2) (B := N + 2) (by omega)).symm
  · simp [collisionMatrix, chainProjector, hij]

/-- Positivity is established from the actual nonnegative diagonal weights. -/
theorem collisionMatrix_posSemidef (N : ℕ) : (collisionMatrix N).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  exact Nat.cast_nonneg _

/-- The real collision coefficient vanishes precisely at a prime. -/
theorem collisionWeight_eq_zero_iff_prime (N : ℕ) (i : Fin N) :
    (collisionCount (i.val + 2) : ℝ) = 0 ↔ Nat.Prime (i.val + 2) := by
  rw [Nat.cast_eq_zero]
  exact collisionCount_eq_zero_iff_prime (by omega)

/-- The prime-coordinate matrix is idempotent. -/
theorem primeProjector_idempotent (N : ℕ) :
    primeProjector N * primeProjector N = primeProjector N := by
  unfold primeProjector
  rw [Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  by_cases hp : Nat.Prime (i.val + 2) <;> simp [hp]

/-- The prime-coordinate matrix is Hermitian for the standard Euclidean metric. -/
theorem primeProjector_isHermitian (N : ℕ) : (primeProjector N).IsHermitian :=
  Matrix.isHermitian_diagonal _

/-- The prime projector and collision matrix annihilate one another. -/
theorem collisionMatrix_mul_primeProjector (N : ℕ) :
    collisionMatrix N * primeProjector N = 0 := by
  unfold collisionMatrix primeProjector
  rw [Matrix.diagonal_mul_diagonal]
  apply Matrix.diagonal_eq_zero.mpr
  funext i
  by_cases hp : Nat.Prime (i.val + 2)
  · simp [hp, (collisionWeight_eq_zero_iff_prime N i).mpr hp]
  · simp [hp]

theorem primeProjector_mul_collisionMatrix (N : ℕ) :
    primeProjector N * collisionMatrix N = 0 := by
  calc
    primeProjector N * collisionMatrix N = collisionMatrix N * primeProjector N :=
      (Matrix.commute_diagonal _ _).eq
    _ = 0 := collisionMatrix_mul_primeProjector N

/-- Native linear-map range/kernel equality: this is the finite kernel projector. -/
theorem range_primeProjector_eq_ker_collisionMatrix (N : ℕ) :
    LinearMap.range (primeProjector N).toLin' =
      LinearMap.ker (collisionMatrix N).toLin' := by
  unfold primeProjector collisionMatrix
  rw [Matrix.range_diagonal, Matrix.ker_diagonal_toLin']
  have hs : {i : Fin N | (if Nat.Prime (i.val + 2) then (1 : ℝ) else 0) ≠ 0} =
      {i : Fin N | (collisionCount (i.val + 2) : ℝ) = 0} := by
    ext i
    rw [Set.mem_setOf_eq, Set.mem_setOf_eq, collisionWeight_eq_zero_iff_prime]
    by_cases hp : Nat.Prime (i.val + 2) <;> simp [hp]
  rw [hs]

/-- The kernel is the span, expressed as a native supremum of coordinate ranges,
of precisely the prime coordinates in the finite window. -/
theorem ker_collisionMatrix_eq_prime_coordinates (N : ℕ) :
    LinearMap.ker (collisionMatrix N).toLin' =
      ⨆ i ∈ {i : Fin N | Nat.Prime (i.val + 2)},
        LinearMap.range (LinearMap.single ℝ (fun _ : Fin N => ℝ) i) := by
  unfold collisionMatrix
  rw [Matrix.ker_diagonal_toLin']
  simp_rw [collisionWeight_eq_zero_iff_prime]

/-- Composite projection has coefficients zero or one, without collision weights. -/
theorem compositeProjector_eq_diagonal (N : ℕ) :
    compositeProjector N =
      Matrix.diagonal (fun i : Fin N => if Nat.Prime (i.val + 2) then 0 else (1 : ℝ)) := by
  unfold compositeProjector primeProjector
  rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
  apply congrArg Matrix.diagonal
  funext i
  by_cases hp : Nat.Prime (i.val + 2) <;> simp [hp]

theorem compositeProjector_idempotent (N : ℕ) :
    compositeProjector N * compositeProjector N = compositeProjector N := by
  rw [compositeProjector_eq_diagonal, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  by_cases hp : Nat.Prime (i.val + 2) <;> simp [hp]

theorem compositeProjector_isHermitian (N : ℕ) : (compositeProjector N).IsHermitian := by
  rw [compositeProjector_eq_diagonal]
  exact Matrix.isHermitian_diagonal _

/-- The collision matrix is supported on the composite part. -/
theorem collisionMatrix_mul_compositeProjector (N : ℕ) :
    collisionMatrix N * compositeProjector N = collisionMatrix N := by
  rw [compositeProjector, mul_sub, mul_one, collisionMatrix_mul_primeProjector, sub_zero]

/-- The reciprocal collision matrix, with reciprocal zero equal to zero. -/
def collisionInverse (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i => (collisionCount (i.val + 2) : ℝ)⁻¹

/-- Multiplication by the explicit reciprocal yields the composite projector. -/
theorem collisionMatrix_mul_collisionInverse (N : ℕ) :
    collisionMatrix N * collisionInverse N = compositeProjector N := by
  rw [collisionMatrix, collisionInverse, Matrix.diagonal_mul_diagonal,
    compositeProjector_eq_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  by_cases hp : Nat.Prime (i.val + 2)
  · simp [hp, (collisionWeight_eq_zero_iff_prime N i).mpr hp]
  · have hc : (collisionCount (i.val + 2) : ℝ) ≠ 0 := by
      exact fun hz => hp ((collisionWeight_eq_zero_iff_prime N i).mp hz)
    simp [hp, hc]

theorem collisionInverse_mul_collisionMatrix (N : ℕ) :
    collisionInverse N * collisionMatrix N = compositeProjector N := by
  calc
    collisionInverse N * collisionMatrix N = collisionMatrix N * collisionInverse N :=
      (Matrix.commute_diagonal _ _).eq
    _ = compositeProjector N := collisionMatrix_mul_collisionInverse N

/-- Explicit kernel-projector formula `P₀ = 1 - K K⁺`. -/
theorem primeProjector_eq_one_sub_collision_product (N : ℕ) :
    primeProjector N = 1 - collisionMatrix N * collisionInverse N := by
  rw [collisionMatrix_mul_collisionInverse, compositeProjector, sub_sub_cancel]

/-- The first Penrose reconstruction identity. -/
theorem collisionMatrix_inverse_collisionMatrix (N : ℕ) :
    collisionMatrix N * collisionInverse N * collisionMatrix N = collisionMatrix N := by
  rw [mul_assoc, collisionInverse_mul_collisionMatrix,
    collisionMatrix_mul_compositeProjector]

/-- The second Penrose reconstruction identity. -/
theorem collisionInverse_matrix_collisionInverse (N : ℕ) :
    collisionInverse N * collisionMatrix N * collisionInverse N = collisionInverse N := by
  unfold collisionInverse collisionMatrix
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  by_cases hc : (collisionCount (i.val + 2) : ℝ) = 0 <;> simp [hc]

end InfoGeometry.Arithmetic.PrimeCircleSieve

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.OperatorAlgebra.OperatorMobiusChart
import InfoGeometry.OperatorAlgebra.OperatorMobiusAutomorphy
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Power and generalized-inverse obstructions to operator automorphy

Squaring arbitrary noncommuting units does not give a multiplicative weight.
The obstruction is an exact ordered commutator; a concrete pair of invertible
integral matrices witnesses it. Scalar characters remain available through actual
monoid homomorphisms.

Replacing a denominator inverse by an arbitrary generalized inverse leaves
a support defect. A singular self-adjoint idempotent satisfies the four
Penrose equations with itself but still fails to reconstruct numerator `1`.
These are algebraic boundary results, not claims about analytic cusps.
-/

namespace InfoGeometry.OperatorAlgebra

/-- The exact noncommutative obstruction to a naive weight-two rule. -/
theorem automorphy_square_defect {A : Type*} [Ring A] (u v : A) :
    (u * v) ^ 2 - u ^ 2 * v ^ 2 = u * (v * u - u * v) * v := by
  noncomm_ring

/-- Among group elements, the weight-two rule holds precisely for commuting
pairs. No additive or commutative-ring hypothesis is needed. -/
theorem automorphy_square_mul_iff_commute {H : Type*} [Group H] (u v : H) :
    (u * v) ^ 2 = u ^ 2 * v ^ 2 ↔ Commute u v := by
  constructor
  · intro h
    have h' : u * (v * u) * v = u * (u * v) * v := by
      simpa only [pow_two, mul_assoc] using h
    have hvu : v * u = u * v := mul_left_cancel (mul_right_cancel h')
    exact hvu.symm
  · intro h
    exact h.mul_pow 2

/-- Numerator reconstruction by a candidate inverse is exactly a right
support condition. Generalized-inverse identities do not remove this defect. -/
theorem rightFraction_reconstruction_iff {A : Type*} [Ring A] (x q d : A) :
    (x * q) * d = x ↔ x * (1 - q * d) = 0 := by
  simp only [mul_sub, mul_one, sub_eq_zero, mul_assoc]
  exact eq_comm

/-- A noncommuting pair of genuine units, not singular matrix surrogates. -/
theorem automorphy_units_not_commute :
    ¬ Commute automorphyUpperUnit automorphyLowerUnit := by
  intro h
  exact automorphy_units_mul_ne h.eq

/-- Consequently the naive weight-two rule really fails on integral units. -/
theorem automorphy_units_square_not_multiplicative :
    (automorphyUpperUnit * automorphyLowerUnit) ^ 2 ≠
      automorphyUpperUnit ^ 2 * automorphyLowerUnit ^ 2 := by
  intro h
  exact automorphy_units_not_commute
    ((automorphy_square_mul_iff_commute _ _).mp h)

/-- Squaring the actual denominator factor fails the cocycle law on the
full matrix domain, at every point, for the two integral unipotents. -/
theorem rightScaling_square_cocycle_fails
    (z : (Set.univ : Set (Matrix (Fin 2) (Fin 2) ℤ))) :
    letI := rightScalingDomainAction (Matrix (Fin 2) (Fin 2) ℤ)
    let J := rightScalingAutomorphyFactor (Matrix (Fin 2) (Fin 2) ℤ)
    J (automorphyUpperUnit * automorphyLowerUnit) z ^ 2 ≠
      J automorphyUpperUnit (automorphyLowerUnit • z) ^ 2 *
        J automorphyLowerUnit z ^ 2 := by
  exact automorphy_units_square_not_multiplicative

/-- The projection onto the first coordinate in the actual matrix carrier. -/
def automorphyBoundaryProjection : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 0]

/-- The projection is its own Moore–Penrose candidate: all four native
matrix equations hold. This does not assert it is a unit. -/
theorem automorphyBoundaryProjection_penrose :
    let p := automorphyBoundaryProjection
    p * p * p = p ∧ p * p * p = p ∧
      (p * p).conjTranspose = p * p ∧ (p * p).conjTranspose = p * p := by
  decide

/-- A self-adjoint idempotent generalized denominator cannot reconstruct an
arbitrary numerator. Here numerator `1` leaves the complementary projection. -/
theorem automorphyBoundaryProjection_reconstruction_fails :
    (1 : Matrix (Fin 2) (Fin 2) ℤ) * automorphyBoundaryProjection *
      automorphyBoundaryProjection ≠ 1 := by
  decide

end InfoGeometry.OperatorAlgebra

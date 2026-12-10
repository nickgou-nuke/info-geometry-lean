/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring
import InfoGeometry.Geometry.AnharmonicPunctures
set_option autoImplicit false

/-!
# Polynomial coordinates on two punctured projective-line charts

For two independent coordinates `z,w`, the map is
`(u,v) = (z*w, (1-z)*(1-w))`. Its coordinates determine the sum and
product of `z,w`, hence the native polynomial
`X^2 - C (1+u-v) * X + C u`.

The contract is algebraic. Over a commutative ring the polynomial factors as
`(X-C z)*(X-C w)` and its coefficient discriminant is `(z-w)^2`. Over an
integral domain every fiber through a supplied pair consists exactly of that
pair and its exchange; the discriminant vanishes exactly on the diagonal.
No characteristic restriction or division is needed for these statements.

The complex specialization reuses `AnharmonicPunctures.Punctured`, the affine
chart `ℂ \ {0,1}` of `ℙ¹ \ {0,1,∞}`. The two coordinates remain independent.
Nonzero `u,v` characterize exclusion of both finite punctures in each factor.
The exact fiber description is the scope of the double-cover terminology:
this file does not construct a global covering map or assert surjectivity.
-/

namespace InfoGeometry.Geometry.PuncturedCrossRatioDoubleCover

open Polynomial

section CommRing

variable {R : Type*} [CommRing R]

/-- The two polynomial cross-ratio coordinates of an ordered pair. -/
def crossRatios (z w : R) : R × R :=
  (z * w, (1 - z) * (1 - w))

/-- The monic quadratic determined by the two cross-ratio coordinates. -/
noncomputable def reconstructionPolynomial (u v : R) : Polynomial R :=
  X ^ 2 - C (1 + u - v) * X + C u

/-- Exchanging the two independent coordinates preserves both readouts. -/
theorem crossRatios_swap (z w : R) : crossRatios w z = crossRatios z w := by
  apply Prod.ext <;> simp [crossRatios, mul_comm]

/-- The readouts determine the sum of the two coordinates. -/
theorem crossRatios_sum (z w : R) :
    1 + (crossRatios z w).1 - (crossRatios z w).2 = z + w := by
  dsimp [crossRatios]
  ring

/-- Reconstruction is a factorization in Mathlib's native polynomial ring. -/
theorem reconstructionPolynomial_factorization (z w : R) :
    reconstructionPolynomial (crossRatios z w).1 (crossRatios z w).2 =
      (X - C z) * (X - C w) := by
  unfold reconstructionPolynomial
  rw [crossRatios_sum]
  change X ^ 2 - C (z + w) * X + C (z * w) = _
  simp only [map_add, map_mul]
  ring

/-- Evaluating the reconstruction polynomial retains both coordinate factors. -/
theorem reconstructionPolynomial_eval (z w x : R) :
    (reconstructionPolynomial (crossRatios z w).1 (crossRatios z w).2).eval x =
      (x - z) * (x - w) := by
  rw [reconstructionPolynomial_factorization]
  simp

/-- The first coordinate is a root of the reconstructed polynomial. -/
theorem reconstructionPolynomial_root_left (z w : R) :
    (reconstructionPolynomial (crossRatios z w).1 (crossRatios z w).2).IsRoot z := by
  change (reconstructionPolynomial (crossRatios z w).1 (crossRatios z w).2).eval z = 0
  rw [reconstructionPolynomial_eval]
  simp

/-- The second coordinate is a root of the reconstructed polynomial. -/
theorem reconstructionPolynomial_root_right (z w : R) :
    (reconstructionPolynomial (crossRatios z w).1 (crossRatios z w).2).IsRoot w := by
  change (reconstructionPolynomial (crossRatios z w).1 (crossRatios z w).2).eval w = 0
  rw [reconstructionPolynomial_eval]
  simp

/-- The coefficient discriminant is the square of the coordinate difference. -/
theorem crossRatios_discriminant (z w : R) :
    (1 + (crossRatios z w).1 - (crossRatios z w).2) ^ 2 -
        4 * (crossRatios z w).1 = (z - w) ^ 2 := by
  dsimp [crossRatios]
  ring

end CommRing

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- In an integral domain the two displayed coordinates are all the roots. -/
theorem reconstructionPolynomial_isRoot_iff (z w x : R) :
    (reconstructionPolynomial (crossRatios z w).1 (crossRatios z w).2).IsRoot x ↔
      x = z ∨ x = w := by
  change (reconstructionPolynomial (crossRatios z w).1 (crossRatios z w).2).eval x = 0 ↔ _
  simp only [reconstructionPolynomial_eval, mul_eq_zero, sub_eq_zero]

/-- The two polynomial readouts determine an ordered pair up to exchange. -/
theorem crossRatios_eq_iff (z w z' w' : R) :
    crossRatios z w = crossRatios z' w' ↔
      (z = z' ∧ w = w') ∨ (z = w' ∧ w = z') := by
  constructor
  · intro h
    have hprod : z * w = z' * w' := congrArg Prod.fst h
    have hsum : z + w = z' + w' := by
      calc
        z + w = 1 + (crossRatios z w).1 - (crossRatios z w).2 :=
          (crossRatios_sum z w).symm
        _ = 1 + (crossRatios z' w').1 - (crossRatios z' w').2 := by rw [h]
        _ = z' + w' := crossRatios_sum z' w'
    have hfactor : (z - z') * (z - w') = 0 := by
      calc
        (z - z') * (z - w') = z ^ 2 - (z' + w') * z + z' * w' := by ring
        _ = z ^ 2 - (z + w) * z + z * w := by rw [← hsum, ← hprod]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hfactor with hz | hz
    · have hzz' : z = z' := sub_eq_zero.mp hz
      left
      refine ⟨hzz', ?_⟩
      have hsum' : z' + w = z' + w' := by simpa only [hzz'] using hsum
      exact add_left_cancel hsum'
    · have hzw' : z = w' := sub_eq_zero.mp hz
      right
      refine ⟨hzw', ?_⟩
      have hsum' : w' + w = w' + z' := by
        simpa only [hzw', add_comm z' w'] using hsum
      exact add_left_cancel hsum'
  · rintro (⟨hz, hw⟩ | ⟨hz, hw⟩)
    · simp only [hz, hw]
    · simpa only [hz, hw] using crossRatios_swap z' w'

/-- The fiber through a supplied pair contains exactly it and its exchange. -/
theorem crossRatios_fiber (z w : R) :
    {p : R × R | crossRatios p.1 p.2 = crossRatios z w} = {(z, w), (w, z)} := by
  ext p
  rcases p with ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  exact crossRatios_eq_iff a b z w

/-- The discriminant vanishes precisely when the two coordinates coincide. -/
theorem crossRatios_discriminant_eq_zero_iff (z w : R) :
    (1 + (crossRatios z w).1 - (crossRatios z w).2) ^ 2 -
        4 * (crossRatios z w).1 = 0 ↔ z = w := by
  rw [crossRatios_discriminant]
  constructor
  · intro h
    have hprod : (z - w) * (z - w) = 0 := by simpa only [pow_two] using h
    rcases mul_eq_zero.mp hprod with hz | hz <;> exact sub_eq_zero.mp hz
  · intro h
    simp [h]

/-- Excluding zero and one in each factor is equivalent to nonzero readouts. -/
theorem crossRatios_nonzero_iff (z w : R) :
    (crossRatios z w).1 ≠ 0 ∧ (crossRatios z w).2 ≠ 0 ↔
      (z ≠ 0 ∧ z ≠ 1) ∧ (w ≠ 0 ∧ w ≠ 1) := by
  constructor
  · rintro ⟨hu, hv⟩
    change z * w ≠ 0 at hu
    change (1 - z) * (1 - w) ≠ 0 at hv
    rcases mul_ne_zero_iff.mp hu with ⟨hz0, hw0⟩
    rcases mul_ne_zero_iff.mp hv with ⟨hz1, hw1⟩
    refine ⟨⟨hz0, ?_⟩, ⟨hw0, ?_⟩⟩
    · intro h
      exact hz1 (by simp [h])
    · intro h
      exact hw1 (by simp [h])
  · rintro ⟨⟨hz0, hz1⟩, ⟨hw0, hw1⟩⟩
    change z * w ≠ 0 ∧ (1 - z) * (1 - w) ≠ 0
    exact ⟨mul_ne_zero hz0 hw0,
      mul_ne_zero (sub_ne_zero.mpr hz1.symm) (sub_ne_zero.mpr hw1.symm)⟩

end Domain

section ComplexPunctures

/-- The existing thrice-punctured chart gives two nonzero polynomial readouts. -/
theorem punctured_crossRatios_nonzero (z w : AnharmonicPunctures.Punctured) :
    (crossRatios z.val w.val).1 ≠ 0 ∧
      (crossRatios z.val w.val).2 ≠ 0 :=
  (crossRatios_nonzero_iff z.val w.val).2 ⟨z.property, w.property⟩

/-- Equality of punctured-chart readouts has only the exchange ambiguity. -/
theorem punctured_crossRatios_eq_iff (z w z' w' : AnharmonicPunctures.Punctured) :
    crossRatios z.val w.val = crossRatios z'.val w'.val ↔
      (z = z' ∧ w = w') ∨ (z = w' ∧ w = z') := by
  constructor
  · intro h
    rcases (crossRatios_eq_iff z.val w.val z'.val w'.val).1 h with h | h
    · exact Or.inl ⟨Subtype.ext h.1, Subtype.ext h.2⟩
    · exact Or.inr ⟨Subtype.ext h.1, Subtype.ext h.2⟩
  · rintro (⟨hz, hw⟩ | ⟨hz, hw⟩)
    · simp only [hz, hw]
    · simpa only [hz, hw] using crossRatios_swap z'.val w'.val

end ComplexPunctures

end InfoGeometry.Geometry.PuncturedCrossRatioDoubleCover

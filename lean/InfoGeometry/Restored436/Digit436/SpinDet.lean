/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Restored436.Digit436.PointCount
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

@[expose] public section

/-!
# A two-spinor determinant and a separate incidence pairing

The formulas use transpose. On real coordinates these are also the formulas
for conjugate transpose. The split pairing exchanges the two coordinate blocks,
whereas the momentum matrix only sees the last block of each four-vector.
-/

namespace InfoGeometry.Arithmetic.SpinDet

open InfoGeometry.Arithmetic.PointCount

variable {R : Type*} [CommRing R]

/-- Sum of two outer products in two coordinates. -/
def momentum (u v : Fin 2 → R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.vecMulVec u u + Matrix.vecMulVec v v

theorem det_momentum (u v : Fin 2 → R) :
    (momentum u v).det = (u 0 * v 1 - u 1 * v 0) ^ 2 := by
  simp only [momentum, Matrix.det_fin_two, Matrix.add_apply, Matrix.vecMulVec_apply]
  ring

theorem hiddenMatrix_sq (t : R) :
    hiddenMatrix (t ^ 2) = momentum ![1, 1] ![0, t] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hiddenMatrix, momentum, pow_two]

/-- The prime-field kernel jump for this family occurs precisely at divisors of t. -/
theorem spin_kernel_count (p t : ℕ) [hp : Fact (Nat.Prime p)] :
    Fintype.card {v : Fin 2 → ZMod p // (momentum ![1, 1] ![0, (t : ZMod p)]).mulVec v = 0} =
      if p ∣ t then p else 1 := by
  have hd : p ∣ t ^ 2 ↔ p ∣ t :=
    ⟨hp.out.dvd_of_dvd_pow, fun h => dvd_pow h (by decide)⟩
  let c (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    Fintype.card {v : Fin 2 → ZMod p // A.mulVec v = 0}
  have he : momentum ![1, 1] ![0, (t : ZMod p)] = hiddenMatrix ((↑(t ^ 2) : ZMod p)) := by
    rw [Nat.cast_pow, hiddenMatrix_sq]
  refine (congrArg c he).trans ?_
  exact (kernel_count p (t ^ 2)).trans (by simp only [hd])

/-- Projection onto the last two coordinates. -/
def spin (z : Fin 4 → R) : Fin 2 → R := ![z 2, z 3]

/-- Covector coefficients in the split bilinear form of type (2,2) over the reals. -/
def dual (y : Fin 4 → R) : Fin 4 → R := ![y 2, y 3, y 0, y 1]

def pairing (z y : Fin 4 → R) : R := dotProduct z (dual y)

/-- Independent changes of representative scale the two polynomial tests differently. -/
theorem scale_tests (a b : R) (z y : Fin 4 → R) :
    pairing (a • z) (b • y) = (a * b) * pairing z y ∧
    (momentum (spin (a • z)) (spin (b • y))).det =
      (a * b) ^ 2 * (momentum (spin z) (spin y)).det := by
  constructor
  · simp [pairing, dual, dotProduct, Fin.sum_univ_four, smul_eq_mul]
    ring
  · simp [det_momentum, spin, smul_eq_mul]
    ring

/-- The first two coordinates of the two vectors already form the identity matrix. -/
theorem independent_pair (s t : R) :
    LinearIndependent R ![![1, 0, 1, 0], ![0, 1, s, t]] := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  fin_cases i
  · simpa [smul_eq_mul] using congrFun hg 0
  · simpa [smul_eq_mul] using congrFun hg 1

/-- The pairing s and the projected determinant t² vary independently. -/
theorem realize (s t : R) :
    ∃ z y : Fin 4 → R, LinearIndependent R ![z, y] ∧
      pairing z y = s ∧ (momentum (spin z) (spin y)).det = t ^ 2 := by
  refine ⟨![1, 0, 1, 0], ![0, 1, s, t], independent_pair s t, ?_, ?_⟩
  · simp [pairing, dual, dotProduct, Fin.sum_univ_four]
  · simp [det_momentum, spin]

/-- Non-incidence can hold even for equal spin projections. -/
theorem nonincident_zero_det (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ z y : Fin 4 → R, LinearIndependent R ![z, y] ∧
      pairing z y ≠ 0 ∧ spin z = spin y ∧ (momentum (spin z) (spin y)).det = 0 := by
  refine ⟨![1, 0, 1, 0], ![0, 1, 1, 0], independent_pair 1 0, ?_, rfl, ?_⟩
  · simp [pairing, dual, dotProduct, Fin.sum_univ_four]
  · simp [det_momentum, spin]

/-- Incidence can hold even for an invertible momentum matrix. -/
theorem incident_unit_det (R : Type*) [CommRing R] :
    ∃ z y : Fin 4 → R, LinearIndependent R ![z, y] ∧
      pairing z y = 0 ∧ (momentum (spin z) (spin y)).det = 1 := by
  simpa using realize (0 : R) 1

end InfoGeometry.Arithmetic.SpinDet

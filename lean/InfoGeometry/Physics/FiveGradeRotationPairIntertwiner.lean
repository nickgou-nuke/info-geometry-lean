/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Clifford.Cl55CARSpinAutomorphism
import InfoGeometry.Clifford.Cl55FourierGradeReadout
import InfoGeometry.Clifford.Cl55SpinBivectorImage
import InfoGeometry.Clifford.Cl55MixedGeneratorSpinBivector
import Mathlib.Algebra.Lie.OfAssociative

set_option autoImplicit false

/-!
# Five-mode orbital rotations on the native `Cl(5,5)` CAR algebra

This file uses the five existing CAR modes on `Cl55`.  Its elementary
rotation is the skew matrix-unit current `Eᵢⱼ - Eⱼᵢ`, represented by the
corresponding difference of centered CAR bilinears.  We prove its native
bivector membership, its action on one-mode and pair operators, and its
preservation of the number grading.

This is the standard five-dimensional mode action.  It is not an identified
spin-2 nuclear `so(3)` representation.  No finite Spin element integrating
these infinitesimal generators, preservation of the fixed Minkowski slice,
or physical pair-breaking law is asserted here.
-/

noncomputable section

namespace InfoGeometry.Physics.FiveGradeRotationPairIntertwiner

open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Clifford.Cl55SpinBivectorImage
open InfoGeometry.OperatorAlgebra

local instance cl55LieRing : LieRing Cl55 := LieRing.ofAssociativeRing

/-- The skew matrix-unit current acting on modes `i` and `j`. -/
def orbitalRotation55 (i j : Fin 5) : Cl55 :=
  mixedGenerator55 i j - mixedGenerator55 j i

/-- Ordered pair creation and annihilation words on the native CAR carrier. -/
def pairCreation55 (i j : Fin 5) : Cl55 := creation55 i * creation55 j

def pairAnnihilation55 (i j : Fin 5) : Cl55 :=
  annihilation55 i * annihilation55 j

/-- Every elementary skew mode rotation is a native `so(5,5)` bivector. -/
theorem orbitalRotation55_mem_spinBivector55 (i j : Fin 5) :
    orbitalRotation55 i j ∈ (SpinBivector55 : LieSubalgebra ℝ Cl55) := by
  exact (SpinBivector55 : LieSubalgebra ℝ Cl55).sub_mem
    (mixedGenerator55_mem_spinBivector55 i j)
    (mixedGenerator55_mem_spinBivector55 j i)

/-- The skew current has number-adjoint grade zero. -/
def orbitalRotation55Bivector (i j : Fin 5) : SpinBivector55 :=
  ⟨orbitalRotation55 i j, orbitalRotation55_mem_spinBivector55 i j⟩

/-- The same generator in the existing `32 × 32` spinor-matrix realization
lies in the strict image of the native bivector Lie algebra. -/
theorem orbitalRotation55_matrix_mem_spinImage (i j : Fin 5) :
    IsSpinConnectionCoefficient
      (spinBivectorMatrixLinear (orbitalRotation55Bivector i j)) := by
  exact LinearMap.mem_range_self _ _

theorem orbitalRotation55_mem_grade_zero (i j : Fin 5) :
    orbitalRotation55 i j ∈ cl55GradeSubmodule 0 := by
  exact (cl55GradeSubmodule 0).sub_mem
    (mixedGenerator55_mem_grade_zero i j)
    (mixedGenerator55_mem_grade_zero j i)

private theorem commutator_mul_right55 (X Y Z : Cl55) :
    X * (Y * Z) - (Y * Z) * X =
      (X * Y - Y * X) * Z + Y * (X * Z - Z * X) := by
  noncomm_ring

/-- The elementary currents satisfy the standard `so(5)` matrix-unit
bracket.  This verifies closure and fixes the sign convention for the mode
indices. -/
theorem orbitalRotation55_commutator (i j k l : Fin 5) :
    orbitalRotation55 i j * orbitalRotation55 k l -
        orbitalRotation55 k l * orbitalRotation55 i j =
      (if j = k then orbitalRotation55 i l else 0) -
        (if j = l then orbitalRotation55 i k else 0) -
        (if i = k then orbitalRotation55 j l else 0) +
        (if i = l then orbitalRotation55 j k else 0) := by
  calc
    _ = (mixedGenerator55 i j * mixedGenerator55 k l -
          mixedGenerator55 k l * mixedGenerator55 i j) -
        (mixedGenerator55 i j * mixedGenerator55 l k -
          mixedGenerator55 l k * mixedGenerator55 i j) -
        (mixedGenerator55 j i * mixedGenerator55 k l -
          mixedGenerator55 k l * mixedGenerator55 j i) +
        (mixedGenerator55 j i * mixedGenerator55 l k -
          mixedGenerator55 l k * mixedGenerator55 j i) := by
            simp only [orbitalRotation55, sub_mul, mul_sub]
            noncomm_ring
    _ = (if j = k then mixedGenerator55 i l else 0) -
        (if i = l then mixedGenerator55 k j else 0) -
        ((if j = l then mixedGenerator55 i k else 0) -
          (if i = k then mixedGenerator55 l j else 0)) -
        ((if i = k then mixedGenerator55 j l else 0) -
          (if j = l then mixedGenerator55 k i else 0)) +
        ((if i = l then mixedGenerator55 j k else 0) -
          (if j = k then mixedGenerator55 l i else 0)) := by
            rw [mixedGenerator55_commutator_mixedGenerator,
              mixedGenerator55_commutator_mixedGenerator,
              mixedGenerator55_commutator_mixedGenerator,
              mixedGenerator55_commutator_mixedGenerator]
    _ = _ := by
      by_cases hjk : j = k <;> by_cases hjl : j = l <;>
        by_cases hik : i = k <;> by_cases hil : i = l
      all_goals simp_all [orbitalRotation55, eq_comm] <;> noncomm_ring

/-- The infinitesimal orbital action on one creation mode. -/
theorem orbitalRotation55_commutator_creation (i j k : Fin 5) :
    orbitalRotation55 i j * creation55 k -
        creation55 k * orbitalRotation55 i j =
      (if j = k then creation55 i else 0) -
        (if i = k then creation55 j else 0) := by
  calc
    _ = (mixedGenerator55 i j * creation55 k -
          creation55 k * mixedGenerator55 i j) -
        (mixedGenerator55 j i * creation55 k -
          creation55 k * mixedGenerator55 j i) := by
            simp only [orbitalRotation55, sub_mul, mul_sub]
            noncomm_ring
    _ = _ := by
      rw [mixedGenerator55_commutator_creation,
        mixedGenerator55_commutator_creation]

/-- The infinitesimal orbital action on one annihilation mode. -/
theorem orbitalRotation55_commutator_annihilation (i j k : Fin 5) :
    orbitalRotation55 i j * annihilation55 k -
        annihilation55 k * orbitalRotation55 i j =
      (if i = k then -(annihilation55 j) else 0) -
        (if j = k then -(annihilation55 i) else 0) := by
  calc
    _ = (mixedGenerator55 i j * annihilation55 k -
          annihilation55 k * mixedGenerator55 i j) -
        (mixedGenerator55 j i * annihilation55 k -
          annihilation55 k * mixedGenerator55 j i) := by
            simp only [orbitalRotation55, sub_mul, mul_sub]
            noncomm_ring
    _ = _ := by
      rw [mixedGenerator55_commutator_annihilation,
        mixedGenerator55_commutator_annihilation]

/-- Pair creation transforms by the induced exterior-square action. -/
theorem orbitalRotation55_commutator_pairCreation (i j k l : Fin 5) :
    orbitalRotation55 i j * pairCreation55 k l -
        pairCreation55 k l * orbitalRotation55 i j =
      ((if j = k then creation55 i else 0) -
        (if i = k then creation55 j else 0)) * creation55 l +
      creation55 k * ((if j = l then creation55 i else 0) -
        (if i = l then creation55 j else 0)) := by
  rw [pairCreation55, commutator_mul_right55,
    orbitalRotation55_commutator_creation,
    orbitalRotation55_commutator_creation]

/-- Pair annihilation transforms by the induced exterior-square action. -/
theorem orbitalRotation55_commutator_pairAnnihilation (i j k l : Fin 5) :
    orbitalRotation55 i j * pairAnnihilation55 k l -
        pairAnnihilation55 k l * orbitalRotation55 i j =
      ((if i = k then -(annihilation55 j) else 0) -
        (if j = k then -(annihilation55 i) else 0)) * annihilation55 l +
      annihilation55 k * ((if i = l then -(annihilation55 j) else 0) -
        (if j = l then -(annihilation55 i) else 0)) := by
  rw [pairAnnihilation55, commutator_mul_right55,
    orbitalRotation55_commutator_annihilation,
    orbitalRotation55_commutator_annihilation]

/-- The infinitesimal skew rotation commutes with the number operator. -/
theorem orbitalRotation55_commutes_numberOperator (i j : Fin 5) :
    numberOperator55 * orbitalRotation55 i j -
        orbitalRotation55 i j * numberOperator55 = 0 := by
  have h := orbitalRotation55_mem_grade_zero i j
  change HasOperatorGrade numberOperator55 (orbitalRotation55 i j) 0 at h
  simpa [HasOperatorGrade] using h

/-- The orbital commutator preserves every number-operator grade. -/
theorem orbitalRotation55_commutator_preserves_grade
    (i j : Fin 5) (k : ℤ) {X : Cl55}
    (hX : X ∈ cl55GradeSubmodule k) :
    orbitalRotation55 i j * X - X * orbitalRotation55 i j ∈
      cl55GradeSubmodule k := by
  have h₁ := mixedGenerator55_commutator_preserves_grade i j k hX
  have h₂ := mixedGenerator55_commutator_preserves_grade j i k hX
  have h₁' : mixedGenerator55 i j * X - X * mixedGenerator55 i j ∈
      cl55GradeSubmodule k := h₁
  have h₂' : mixedGenerator55 j i * X - X * mixedGenerator55 j i ∈
      cl55GradeSubmodule k := h₂
  have hsub :
      (mixedGenerator55 i j * X - X * mixedGenerator55 i j) -
        (mixedGenerator55 j i * X - X * mixedGenerator55 j i) ∈
        cl55GradeSubmodule k := (cl55GradeSubmodule k).sub_mem h₁' h₂'
  have heq :
      orbitalRotation55 i j * X - X * orbitalRotation55 i j =
        (mixedGenerator55 i j * X - X * mixedGenerator55 i j) -
          (mixedGenerator55 j i * X - X * mixedGenerator55 j i) := by
    simp only [orbitalRotation55, sub_mul, mul_sub]
    noncomm_ring
  rw [heq]
  exact hsub

/-- Pair-creation currents remain in the `+2` number grade under every
orbital rotation; this is a kinematic sector statement, not an instability
criterion. -/
theorem orbitalRotation55_preserves_pairCreation_grade
    (i j k l : Fin 5) :
    orbitalRotation55 i j * pairCreation55 k l -
        pairCreation55 k l * orbitalRotation55 i j ∈ cl55GradeSubmodule 2 := by
  apply orbitalRotation55_commutator_preserves_grade i j 2
  change HasOperatorGrade numberOperator55 (creation55 k * creation55 l) 2
  exact grade_mul (creation55_mem_grade_one k) (creation55_mem_grade_one l)

/-- Pair-annihilation currents remain in the `-2` number grade under every
orbital rotation. -/
theorem orbitalRotation55_preserves_pairAnnihilation_grade
    (i j k l : Fin 5) :
    orbitalRotation55 i j * pairAnnihilation55 k l -
        pairAnnihilation55 k l * orbitalRotation55 i j ∈
          cl55GradeSubmodule (-2) := by
  apply orbitalRotation55_commutator_preserves_grade i j (-2)
  change HasOperatorGrade numberOperator55
    (annihilation55 k * annihilation55 l) (-2)
  exact grade_mul (annihilation55_mem_grade_neg_one k)
    (annihilation55_mem_grade_neg_one l)

end InfoGeometry.Physics.FiveGradeRotationPairIntertwiner

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases

/-!
# Certified affine charts for operator Möbius transformations

The homogeneous operation is native `Matrix.mulVec`, exactly the operation
used by `InfoGeometry.OperatorAlgebra.operatorMobiusAction`. This elementary
owner introduces its column affine chart `(az+b)(cz+d)⁻¹`, retaining the
order of every coefficient. A denominator is inverted only through a native
unit whose value is proved equal to that denominator.

The results are algebraic. There is no implicit upper half-space, positivity,
domain preservation, holomorphy, or assertion for nonassociative coefficients.
-/

namespace InfoGeometry.OperatorAlgebra

variable {A : Type*} [Semiring A]

/-- Numerator of the native homogeneous action on the column `![z,1]`. -/
def mobiusNumerator (g : Matrix (Fin 2) (Fin 2) A) (z : A) : A :=
  Matrix.mulVec g ![z, 1] 0

/-- Denominator of the same homogeneous action. -/
def mobiusDenominator (g : Matrix (Fin 2) (Fin 2) A) (z : A) : A :=
  Matrix.mulVec g ![z, 1] 1

@[simp] theorem mobiusNumerator_eq (g : Matrix (Fin 2) (Fin 2) A) (z : A) :
    mobiusNumerator g z = g 0 0 * z + g 0 1 := by
  simp [mobiusNumerator, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp] theorem mobiusDenominator_eq (g : Matrix (Fin 2) (Fin 2) A) (z : A) :
    mobiusDenominator g z = g 1 0 * z + g 1 1 := by
  simp [mobiusDenominator, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- A right affine fraction with an explicit unit. Its denominator certificate
is supplied to the theorems, so the definition contains no choice of inverse. -/
def mobiusFraction (g : Matrix (Fin 2) (Fin 2) A) (z : A) (u : Aˣ) : A :=
  mobiusNumerator g z * (↑(u⁻¹) : A)

/-- Reconstruction is valid because the denominator is the certified unit. -/
theorem mobiusFraction_mul_denominator
    (g : Matrix (Fin 2) (Fin 2) A) (z : A) (u : Aˣ)
    (hu : (u : A) = mobiusDenominator g z) :
    mobiusFraction g z u * mobiusDenominator g z = mobiusNumerator g z := by
  rw [← hu, mobiusFraction, mul_assoc, Units.inv_mul, mul_one]

/-- Normalize the actual homogeneous pair, multiplying its common factor on
the right. This ties the affine chart to the existing native pair action. -/
theorem mobius_mulVec_factorization
    (g : Matrix (Fin 2) (Fin 2) A) (z : A) (u : Aˣ)
    (hu : (u : A) = mobiusDenominator g z) :
    Matrix.mulVec g ![z, 1] = fun i => ![mobiusFraction g z u, 1] i * (u : A) := by
  ext i
  fin_cases i
  · change mobiusNumerator g z = mobiusFraction g z u * (u : A)
    rw [hu, mobiusFraction_mul_denominator g z u hu]
  · change mobiusDenominator g z = 1 * (u : A)
    rw [one_mul, hu]

/-- The numerator factorizes in the same order as the denominator. -/
theorem mobiusNumerator_mul
    (g h : Matrix (Fin 2) (Fin 2) A) (z : A) (u : Aˣ)
    (hu : (u : A) = mobiusDenominator h z) :
    mobiusNumerator (g * h) z =
      mobiusNumerator g (mobiusFraction h z u) * (u : A) := by
  have hrec : mobiusFraction h z u * (u : A) = mobiusNumerator h z := by
    rw [hu, mobiusFraction_mul_denominator h z u hu]
  calc
    mobiusNumerator (g * h) z =
        g 0 0 * mobiusNumerator h z + g 0 1 * mobiusDenominator h z := by
      simp only [mobiusNumerator_eq, mobiusDenominator_eq, Matrix.mul_apply,
        Fin.sum_univ_two]
      noncomm_ring
    _ = g 0 0 * (mobiusFraction h z u * (u : A)) + g 0 1 * (u : A) := by
      rw [hrec, hu]
    _ = mobiusNumerator g (mobiusFraction h z u) * (u : A) := by
      rw [mobiusNumerator_eq]
      noncomm_ring

/-- Ordered denominator cocycle on an admissible affine chart. -/
theorem mobiusDenominator_mul
    (g h : Matrix (Fin 2) (Fin 2) A) (z : A) (u : Aˣ)
    (hu : (u : A) = mobiusDenominator h z) :
    mobiusDenominator (g * h) z =
      mobiusDenominator g (mobiusFraction h z u) * (u : A) := by
  have hrec : mobiusFraction h z u * (u : A) = mobiusNumerator h z := by
    rw [hu, mobiusFraction_mul_denominator h z u hu]
  calc
    mobiusDenominator (g * h) z =
        g 1 0 * mobiusNumerator h z + g 1 1 * mobiusDenominator h z := by
      simp only [mobiusNumerator_eq, mobiusDenominator_eq, Matrix.mul_apply,
        Fin.sum_univ_two]
      noncomm_ring
    _ = g 1 0 * (mobiusFraction h z u * (u : A)) + g 1 1 * (u : A) := by
      rw [hrec, hu]
    _ = mobiusDenominator g (mobiusFraction h z u) * (u : A) := by
      rw [mobiusDenominator_eq]
      noncomm_ring

/-- The product of successive unit certificates certifies the composite
denominator; the order is `v*u`, not `u*v`. -/
theorem mobiusDenominator_unit_mul
    (g h : Matrix (Fin 2) (Fin 2) A) (z : A) (u v : Aˣ)
    (hu : (u : A) = mobiusDenominator h z)
    (hv : (v : A) = mobiusDenominator g (mobiusFraction h z u)) :
    ((v * u : Aˣ) : A) = mobiusDenominator (g * h) z := by
  rw [Units.val_mul, hv, mobiusDenominator_mul g h z u hu]

/-- Composition of right fractions. A certificate for the second denominator
is only needed to interpret `v*u` as a denominator, as proved above. -/
theorem mobiusFraction_mul
    (g h : Matrix (Fin 2) (Fin 2) A) (z : A) (u v : Aˣ)
    (hu : (u : A) = mobiusDenominator h z) :
    mobiusFraction (g * h) z (v * u) =
      mobiusFraction g (mobiusFraction h z u) v := by
  change mobiusNumerator (g * h) z * (↑((v * u)⁻¹) : A) =
    mobiusNumerator g (mobiusFraction h z u) * (↑(v⁻¹) : A)
  rw [mobiusNumerator_mul g h z u hu, mul_inv_rev, Units.val_mul,
    ← mul_assoc, Units.mul_inv_cancel_right]

@[simp] theorem mobiusNumerator_one (z : A) :
    mobiusNumerator (1 : Matrix (Fin 2) (Fin 2) A) z = z := by
  simp [mobiusNumerator]

@[simp] theorem mobiusDenominator_one (z : A) :
    mobiusDenominator (1 : Matrix (Fin 2) (Fin 2) A) z = 1 := by
  simp [mobiusDenominator]

@[simp] theorem mobiusFraction_one (z : A) :
    mobiusFraction (1 : Matrix (Fin 2) (Fin 2) A) z 1 = z := by
  simp [mobiusFraction]

/-- A denominator unit is unique, so the chart is independent of its proof. -/
theorem mobiusFraction_unit_congr
    (g : Matrix (Fin 2) (Fin 2) A) (z : A) (u v : Aˣ)
    (hu : (u : A) = mobiusDenominator g z)
    (hv : (v : A) = mobiusDenominator g z) :
    mobiusFraction g z u = mobiusFraction g z v := by
  have huv : u = v := Units.ext (hu.trans hv.symm)
  rw [huv]

/-- The upper unipotent homogeneous matrix, whose affine chart is translation. -/
def automorphyUpperMatrix : Matrix (Fin 2) (Fin 2) A := !![1, 1; 0, 1]

/-- The opposite unipotent homogeneous matrix. -/
def automorphyLowerMatrix : Matrix (Fin 2) (Fin 2) A := !![1, 0; 1, 1]

section RingWitness

variable {A : Type*} [Ring A] [Nontrivial A]

/-- The two unipotent generators fail to commute over every nontrivial ring. -/
theorem automorphy_unipotents_mul_ne :
    automorphyUpperMatrix (A := A) * automorphyLowerMatrix (A := A) ≠
      automorphyLowerMatrix (A := A) * automorphyUpperMatrix (A := A) := by
  intro h
  have h00 := congrArg (fun m : Matrix (Fin 2) (Fin 2) A => m 0 0) h
  simp [automorphyUpperMatrix, automorphyLowerMatrix, Matrix.mul_apply,
    Fin.sum_univ_two] at h00

end RingWitness

/-- Upper integral unipotent, equipped with its actual two-sided inverse. -/
def automorphyUpperUnit : (Matrix (Fin 2) (Fin 2) ℤ)ˣ where
  val := automorphyUpperMatrix
  inv := !![1, -1; 0, 1]
  val_inv := by decide
  inv_val := by decide

/-- Lower integral unipotent, equipped with its actual two-sided inverse. -/
def automorphyLowerUnit : (Matrix (Fin 2) (Fin 2) ℤ)ˣ where
  val := automorphyLowerMatrix
  inv := !![1, 0; -1, 1]
  val_inv := by decide
  inv_val := by decide

/-- The unit group of the chart's matrix ring contains noncommuting elements. -/
theorem automorphy_units_mul_ne :
    automorphyUpperUnit * automorphyLowerUnit ≠
      automorphyLowerUnit * automorphyUpperUnit := by
  intro h
  exact automorphy_unipotents_mul_ne (congrArg (fun u : (Matrix (Fin 2) (Fin 2) ℤ)ˣ =>
    (u : Matrix (Fin 2) (Fin 2) ℤ)) h)

end InfoGeometry.OperatorAlgebra

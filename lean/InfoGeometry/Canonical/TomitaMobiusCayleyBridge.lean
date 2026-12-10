/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Tactic
import InfoGeometry.Canonical.ComplexMatrixTomitaCommutantDuality
import InfoGeometry.Canonical.TomitaTakesakiTrifactor
import InfoGeometry.OperatorAlgebra.MatrixCayleyGeometry

set_option autoImplicit false

/-!
# Ring-equivalence naturality of Cayley squashing and the finite Tomita map

The abstract theorem is stated for arbitrary unital rings with an explicitly
supplied unit denominator: any unital ring homomorphism (in particular, a ring
equivalence) transports the noncommutative Cayley fraction without changing
factor order. The same transport theorem covers general right-ordered
fractional-linear expressions. For a finite faithful matrix density factor,
the existing algebraic Tomita density automorphism is the inner map
`X ↦ ρ X ρ⁻¹`, so the naturality theorem applies. The concrete `M₂(ℂ)` witness
shows that a noncentral observable and its Cayley image need not be fixed by
that map.

This is finite algebraic density conjugation, not construction of the real-time
Tomita modular group `ρ^(it) X ρ^(-it)` or its analytic continuation.
-/

namespace InfoGeometry.Canonical.TomitaMobiusCayleyBridge

/-- Right-ordered noncommutative fractional linear transformation
`(a*x+b) * (c*x+d)⁻¹`, with the denominator supplied as a unit. -/
def operatorMobiusSquash {R : Type*} [Ring R]
    (a b x : R) (denom : Rˣ) : R :=
  (a * x + b) * (↑(denom⁻¹) : R)

/-- Noncommutative Cayley squashing with a named denominator unit. The
hypothesis that `d` represents `1 + x` is kept separate so the ring-generic
transport theorem needs no division-ring or commutativity assumptions. -/
def cayleySquash {R : Type*} [Ring R] (x : R) (d : Rˣ) : R :=
  (1 - x) * (↑(d⁻¹) : R)

/-- Any unital ring homomorphism transports a noncommutative fractional-linear
expression, preserving the order of every factor. Ring equivalences are a
special case. -/
theorem ringHom_operatorMobiusSquash {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (a b x : R) (denom : Rˣ) :
    f (operatorMobiusSquash a b x denom) =
      operatorMobiusSquash (f a) (f b) (f x)
        (Units.map f.toMonoidHom denom) := by
  simp [operatorMobiusSquash]

/-- The denominator unit is transported as the corresponding fractional
linear denominator; this is the exact relation required to interpret the
expression as `(a*x+b) * (c*x+d)⁻¹`. -/
theorem ringHom_operatorMobius_denominator {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (c d x : R) (denom : Rˣ)
    (hdenom : (denom : R) = c * x + d) :
    (Units.map f.toMonoidHom denom : S) = f c * f x + f d := by
  rw [Units.coe_map, hdenom]
  simp [map_add, map_mul]

/-- The Cayley fraction is the special fractional-linear expression with
numerator coefficients `(-1, 1)`. -/
theorem cayleySquash_eq_operatorMobiusSquash {R : Type*} [Ring R]
    (x : R) (d : Rˣ) :
    cayleySquash x d = operatorMobiusSquash (-1) 1 x d := by
  simp only [cayleySquash, operatorMobiusSquash, neg_one_mul]
  rw [sub_eq_add_neg, add_comm]

/-- A ring homomorphism transports the specified Cayley denominator `1 + x`;
this applies in particular to ring equivalences and inner modular maps. -/
theorem ringHom_cayley_denominator {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (x : R) (d : Rˣ) (hd : (d : R) = 1 + x) :
    (Units.map f.toMonoidHom d : S) = 1 + f x := by
  rw [Units.coe_map, hd]
  simp [map_add]

/-- Any unital ring homomorphism transports the Cayley fraction and its
denominator unit. -/
theorem ringHom_cayleySquash {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (x : R) (d : Rˣ) :
    f (cayleySquash x d) =
      cayleySquash (f x) (Units.map f.toMonoidHom d) := by
  simp [cayleySquash]

namespace ComplexMatrixTomita

open InfoGeometry.Canonical.ComplexMatrixTomitaCommutantDuality
open InfoGeometry.OperatorAlgebra.MatrixCayleyGeometry

/-- The invertible density matrix of a finite Tomita factor as a native unit. -/
def densityUnit {n : ℕ} (F : PositiveComplexDensityFactor n) : (HSMat n)ˣ where
  val := F.rho
  inv := F.rhoInv
  val_inv := F.rho_mul_rhoInv
  inv_val := F.rhoInv_mul_rho

/-- The existing finite algebraic Tomita automorphism at the density matrix
is exactly the modular operator action `X ↦ ρ X ρ⁻¹`. -/
theorem modularAutomorphism_densityUnit_apply {n : ℕ}
    (F : PositiveComplexDensityFactor n) (X : HSMat n) :
    InfoGeometry.Canonical.TomitaTakesakiTrifactor.modularAutomorphism
      (densityUnit F) X = modularOpC F X := rfl

/-- The finite Tomita density automorphism transports the exact noncommutative
Cayley fraction, including the denominator unit. This is the finite modular
specialization of the ring-hom naturality theorem above. -/
theorem modularAutomorphism_cayleySquash {n : ℕ}
    (F : PositiveComplexDensityFactor n) (X : HSMat n)
    (d : (HSMat n)ˣ) (hd : (d : HSMat n) = 1 + X) :
    let σ := InfoGeometry.Canonical.TomitaTakesakiTrifactor.modularAutomorphism
      (densityUnit F)
    σ (cayleySquash X d) =
        cayleySquash (σ X)
          (Units.map
            (InfoGeometry.Canonical.TomitaTakesakiTrifactor.modularAutomorphismRingHom
              (densityUnit F)).toMonoidHom d) ∧
      (Units.map
        (InfoGeometry.Canonical.TomitaTakesakiTrifactor.modularAutomorphismRingHom
          (densityUnit F)).toMonoidHom d : HSMat n) = 1 + σ X := by
  dsimp
  exact ⟨ringHom_cayleySquash
      (InfoGeometry.Canonical.TomitaTakesakiTrifactor.modularAutomorphismRingHom
        (densityUnit F)) X d,
    ringHom_cayley_denominator
      (InfoGeometry.Canonical.TomitaTakesakiTrifactor.modularAutomorphismRingHom
        (densityUnit F)) X d hd⟩

/-- The finite modular automorphism transports every invertible source
Cayley denominator to an invertible target denominator. -/
theorem modularAutomorphism_cayley_denominator_isUnit {n : ℕ}
    (F : PositiveComplexDensityFactor n) (X : HSMat n)
    [Invertible (1 + X)] :
    IsUnit (1 + InfoGeometry.Canonical.TomitaTakesakiTrifactor.modularAutomorphism
      (densityUnit F) X) := by
  let σHom := InfoGeometry.Canonical.TomitaTakesakiTrifactor.modularAutomorphismRingHom
    (densityUnit F)
  let d : (HSMat n)ˣ := unitOfInvertible (1 + X)
  refine ⟨Units.map σHom.toMonoidHom d, ?_⟩
  exact ringHom_cayley_denominator σHom X d rfl

/-- Matrix Cayley and the unit-denominator definition are definitionally the
same fraction on the canonical unit supplied by an `Invertible` witness. -/
theorem matrixCayley_eq_cayleySquash {n : ℕ} (X : HSMat n)
    [Invertible (1 + X)] :
    cayley X = cayleySquash X (unitOfInvertible (1 + X)) := by
  rw [cayley_eq_invOf]
  rfl

/-- Finite Tomita density conjugation commutes with the matrix Cayley
transform whenever both denominator inverses are defined. The mapped unit
proof identifies the target denominator, rather than assuming a commuting
surrogate. -/
theorem modularAutomorphism_cayley {n : ℕ}
    (F : PositiveComplexDensityFactor n) (X : HSMat n)
    [Invertible (1 + X)]
    [Invertible (1 + InfoGeometry.Canonical.TomitaTakesakiTrifactor.modularAutomorphism
      (densityUnit F) X)] :
    InfoGeometry.Canonical.TomitaTakesakiTrifactor.modularAutomorphism
      (densityUnit F) (cayley X) =
    cayley (InfoGeometry.Canonical.TomitaTakesakiTrifactor.modularAutomorphism
      (densityUnit F) X) := by
  let σ := InfoGeometry.Canonical.TomitaTakesakiTrifactor.modularAutomorphism
    (densityUnit F)
  let σHom := InfoGeometry.Canonical.TomitaTakesakiTrifactor.modularAutomorphismRingHom
    (densityUnit F)
  let d : (HSMat n)ˣ := unitOfInvertible (1 + X)
  let d' : (HSMat n)ˣ := Units.map σHom.toMonoidHom d
  have hd : (d : HSMat n) = 1 + X := rfl
  have hd' : (d' : HSMat n) = 1 + σ X := by
    exact ringHom_cayley_denominator σHom X d hd
  have hu : d' = unitOfInvertible (1 + σ X) := Units.ext hd'
  rw [matrixCayley_eq_cayleySquash X,
    matrixCayley_eq_cayleySquash (σ X), ← hu]
  exact ringHom_cayleySquash σHom X d

/-- Finite Tomita density conjugation fixes an observable exactly when that
observable commutes with the density matrix. Reuses the existing algebraic
Tomita owner rather than introducing a second inner-automorphism API. -/
theorem modularAutomorphism_density_fixed_iff {n : ℕ}
    (F : PositiveComplexDensityFactor n) (X : HSMat n) :
    InfoGeometry.Canonical.TomitaTakesakiTrifactor.modularAutomorphism
      (densityUnit F) X = X ↔ Commute F.rho X := by
  simpa [densityUnit, Commute, SemiconjBy] using
    (InfoGeometry.Canonical.TomitaTakesakiTrifactor.modularAutomorphism_fixed_iff_commutes
      (densityUnit F) X)

/-- The Cayley squashing preserves exactly the same fixed-point centralizer as
finite Tomita density conjugation. This uses the existing noncommutative
matrix theorem `commute_cayley_iff`; no diagonal or scalar replacement is made. -/
theorem modularCayley_fixed_iff {n : ℕ} (F : PositiveComplexDensityFactor n)
    (X : HSMat n) [Invertible (1 + X)] :
    InfoGeometry.Canonical.TomitaTakesakiTrifactor.modularAutomorphism
      (densityUnit F) (cayley X) = cayley X ↔
    InfoGeometry.Canonical.TomitaTakesakiTrifactor.modularAutomorphism
      (densityUnit F) X = X := by
  simpa only [modularAutomorphism_density_fixed_iff] using
    (commute_cayley_iff F.rho X)

end ComplexMatrixTomita

/-! ## Explicit noncommuting `2 × 2` Tomita / centralizer witness -/

open ComplexMatrixTomita
open InfoGeometry.Canonical.ComplexMatrixTomitaCommutantDuality
open InfoGeometry.OperatorAlgebra.MatrixCayleyGeometry
open Matrix
open scoped BigOperators

/-- Rational Hermitian invertible square-root factor whose density square is
`diag(9/25, 16/25)`. -/
noncomputable def densityFactor2 : PositiveComplexDensityFactor 2 where
  r := !![(3 / 5 : ℂ), 0; 0, 4 / 5]
  rInv := !![(5 / 3 : ℂ), 0; 0, 5 / 4]
  r_herm := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.conjTranspose_apply]
  rInv_herm := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.conjTranspose_apply]
  r_mul_rInv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  rInv_mul_r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- The first strictly upper-triangular matrix unit in `M₂(ℂ)`. -/
def matrixE12 : HSMat 2 := !![0, 1; 0, 0]

theorem matrixE12_sq_zero : matrixE12 * matrixE12 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [matrixE12, Matrix.mul_apply, Fin.sum_univ_two]

theorem densityFactor2_rho : densityFactor2.rho = !![(9 / 25 : ℂ), 0; 0, 16 / 25] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [PositiveComplexDensityFactor.rho, densityFactor2,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem densityFactor2_rho_trace_one : Matrix.trace densityFactor2.rho = 1 := by
  rw [densityFactor2_rho]
  norm_num [Matrix.trace]

theorem densityFactor2_modularE12 :
    InfoGeometry.Canonical.TomitaTakesakiTrifactor.modularAutomorphism
      (densityUnit densityFactor2) matrixE12 = (9 / 16 : ℂ) • matrixE12 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [InfoGeometry.Canonical.TomitaTakesakiTrifactor.modularAutomorphism,
      densityUnit, PositiveComplexDensityFactor.rho,
      PositiveComplexDensityFactor.rhoInv, densityFactor2, matrixE12,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem densityFactor2_does_not_fix_E12 :
    InfoGeometry.Canonical.TomitaTakesakiTrifactor.modularAutomorphism
      (densityUnit densityFactor2) matrixE12 ≠ matrixE12 := by
  rw [densityFactor2_modularE12]
  intro h
  have h01 := congrArg (fun X : HSMat 2 => X 0 1) h
  norm_num [matrixE12] at h01

theorem densityFactor2_E12_not_centralizer :
    ¬ Commute densityFactor2.rho matrixE12 := by
  intro h
  have hfix :=
    (modularAutomorphism_density_fixed_iff densityFactor2 matrixE12).2 h
  exact densityFactor2_does_not_fix_E12 hfix

/-- In `M₂(ℂ)`, the Cayley transform of this square-zero witness is noncentral
for the same faithful density: the centralizer is preserved exactly, by the
abstract matrix theorem. -/
theorem densityFactor2_cayley_E12_not_centralizer :
    ¬ Commute densityFactor2.rho (cayley matrixE12) := by
  let _ : Invertible (1 + matrixE12) :=
    { invOf := 1 - matrixE12
      invOf_mul_self := by noncomm_ring [matrixE12_sq_zero]
      mul_invOf_self := by noncomm_ring [matrixE12_sq_zero] }
  intro h
  have hobs :
      InfoGeometry.Canonical.TomitaTakesakiTrifactor.modularAutomorphism
        (densityUnit densityFactor2) (cayley matrixE12) = cayley matrixE12 :=
    (modularAutomorphism_density_fixed_iff densityFactor2
      (cayley matrixE12)).2 h
  have hfix := (modularCayley_fixed_iff densityFactor2 matrixE12).1 hobs
  exact densityFactor2_does_not_fix_E12 hfix

end InfoGeometry.Canonical.TomitaMobiusCayleyBridge

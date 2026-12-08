/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Clifford.Cl11GradedTensorUntwist
import InfoGeometry.Clifford.RealSpacetimeQuaternion

/-!
# The native real conformal Clifford algebra and its null affine chart

The quadratic module is the orthogonal sum of the existing `(1,1)` split
plane and the existing `(1,3)` spacetime module. Its Clifford algebra is the
native Mathlib quotient, and its matrix realization reuses the proved graded
tensor untwisting equivalence. The full algebra has real dimension 64 and is
isomorphic to two-by-two matrices over the existing quaternionic spacetime
realization. No spinor-ideal or Lorentzian spectral-price assertion is made.

The affine chart retains the quadratic term for every spacetime vector,
including non-null vectors. The Clifford anticommutator of two chart vectors
recovers minus the squared Lorentzian interval.
-/

noncomputable section

namespace InfoGeometry.Clifford.RealConformalGeometry

open HestenesCl14
open Cl11GradedTensorUntwist
open scoped Matrix

abbrev V24 := (ℝ × ℝ) × V14

/-- The quadratic form with two positive and four negative squares. -/
def Q24 : QuadraticForm ℝ V24 := Cl11Matrix.q11.prod Q14

abbrev Cl24 := CliffordAlgebra Q24

/-- Native graded Clifford untwisting into two-by-two spacetime blocks. -/
def matrixEquiv : Cl24 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) Cl14 :=
  splitCliffordEquivMatrix Q14

/-- Full real quaternionic realization; the matrix entries remain noncommutative. -/
def quaternionMatrixEquiv :
    Cl24 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) RealSpacetimeQuaternion.QuaternionMatrix :=
  matrixEquiv.trans RealSpacetimeQuaternion.cl13QuaternionEquiv.mapMatrix

theorem cl24_finrank : Module.finrank ℝ Cl24 = 64 := by
  rw [matrixEquiv.toLinearEquiv.finrank_eq, Module.finrank_matrix,
    HestenesEvenPauliEquiv.cliffordAlgebra14_finrank]
  norm_num

theorem Q14_coordinates (x : V14) :
    Q14 x = x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2 := by
  simp [Q14_apply, qCoeff, Fin.sum_univ_succ]
  ring

@[simp] theorem Q24_apply (X : V24) :
    Q24 X = X.1.1 ^ 2 - X.1.2 ^ 2 + Q14 X.2 := by
  simp [Q24, Cl11Matrix.q11_apply]

/-- Coordinate form of the declared signature convention. -/
theorem Q24_coordinates (X : V24) :
    Q24 X = X.1.1 ^ 2 - X.1.2 ^ 2 + X.2 0 ^ 2 -
      X.2 1 ^ 2 - X.2 2 ^ 2 - X.2 3 ^ 2 := by
  rw [Q24_apply, Q14_coordinates]
  ring

/-- Normalized null representative of a spacetime event. -/
def conformalPoint (x : V14) : V24 :=
  (((Q14 x - 1) / 2, (Q14 x + 1) / 2), x)

/-- The point at infinity in the same real quadratic carrier. -/
def infinity : V24 := ((1, 1), 0)

@[simp] theorem conformalPoint_normalized (x : V14) :
    (conformalPoint x).1.2 - (conformalPoint x).1.1 = 1 := by
  dsimp [conformalPoint]
  ring

@[simp] theorem conformalPoint_isNull (x : V14) :
    Q24 (conformalPoint x) = 0 := by
  rw [Q24_apply]
  dsimp [conformalPoint]
  ring

theorem conformalPoint_ne_zero (x : V14) : conformalPoint x ≠ 0 := by
  intro h
  have hn := conformalPoint_normalized x
  rw [h] at hn
  norm_num at hn

theorem conformalPoint_injective : Function.Injective conformalPoint := by
  intro x y h
  exact congrArg Prod.snd h

/-- The affine chart covers exactly the normalized part of the null cone. -/
theorem conformalPoint_eq_of_normalized_null (X : V24)
    (hq : Q24 X = 0) (hn : X.1.2 - X.1.1 = 1) :
    conformalPoint X.2 = X := by
  rcases X with ⟨⟨p, m⟩, x⟩
  have hq' : p ^ 2 - m ^ 2 + Q14 x = 0 := by simpa using hq
  change m - p = 1 at hn
  have hm : m = p + 1 := by linarith only [hn]
  rw [hm] at hq'
  apply Prod.ext
  · apply Prod.ext
    · change (Q14 x - 1) / 2 = p
      nlinarith
    · change (Q14 x + 1) / 2 = m
      nlinarith
  · rfl

/-- Polarization of the ambient quadratic form gives the physical interval. -/
theorem polar_conformalPoint (x y : V14) :
    QuadraticMap.polar Q24 (conformalPoint x) (conformalPoint y) =
      -Q14 (x - y) := by
  simp only [QuadraticMap.polar, conformalPoint_isNull, sub_zero]
  rw [Q24_apply]
  change ((Q14 x - 1) / 2 + (Q14 y - 1) / 2) ^ 2 -
      ((Q14 x + 1) / 2 + (Q14 y + 1) / 2) ^ 2 + Q14 (x + y) =
        -Q14 (x - y)
  simp only [Q14_coordinates, Pi.add_apply, Pi.sub_apply]
  ring

/-- The precise quadratic defect when interpolating two affine events. -/
theorem conformalPoint_affine_defect (x y : V14) (t : ℝ) :
    conformalPoint ((1 - t) • x + t • y) =
      (1 - t) • conformalPoint x + t • conformalPoint y -
        (t * (1 - t) * Q14 (x - y) / 2) • infinity := by
  have hq : Q14 ((1 - t) • x + t • y) =
      (1 - t) * Q14 x + t * Q14 y - t * (1 - t) * Q14 (x - y) := by
    simp only [Q14_coordinates, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  apply Prod.ext
  · apply Prod.ext
    · change (Q14 ((1 - t) • x + t • y) - 1) / 2 =
        (1 - t) * ((Q14 x - 1) / 2) + t * ((Q14 y - 1) / 2) -
          (t * (1 - t) * Q14 (x - y) / 2) * 1
      rw [hq]
      ring
    · change (Q14 ((1 - t) • x + t • y) + 1) / 2 =
        (1 - t) * ((Q14 x + 1) / 2) + t * ((Q14 y + 1) / 2) -
          (t * (1 - t) * Q14 (x - y) / 2) * 1
      rw [hq]
      ring
  · simp [conformalPoint, infinity]

/-- Null separation makes affine interpolation linear in conformal coordinates. -/
theorem conformalPoint_affine_of_null (x y : V14) (t : ℝ)
    (hxy : Q14 (x - y) = 0) :
    conformalPoint ((1 - t) • x + t • y) =
      (1 - t) • conformalPoint x + t • conformalPoint y := by
  rw [conformalPoint_affine_defect, hxy]
  simp

/-- An event represented inside the actual Clifford quotient. -/
def pointVector (x : V14) : Cl24 := CliffordAlgebra.ι Q24 (conformalPoint x)

@[simp] theorem pointVector_sq (x : V14) : pointVector x * pointVector x = 0 := by
  change CliffordAlgebra.ι Q24 (conformalPoint x) *
    CliffordAlgebra.ι Q24 (conformalPoint x) = 0
  rw [CliffordAlgebra.ι_sq_scalar, conformalPoint_isNull, map_zero]

theorem pointVector_anticommutator (x y : V14) :
    pointVector x * pointVector y + pointVector y * pointVector x =
      algebraMap ℝ Cl24 (-Q14 (x - y)) := by
  rw [pointVector, pointVector, CliffordAlgebra.ι_mul_ι_add_swap,
    polar_conformalPoint]

/-- The full generator image displays the Koszul twist on the spacetime block. -/
theorem matrixEquiv_iota (v : V24) :
    matrixEquiv (CliffordAlgebra.ι Q24 v) =
      !![ι14 v.2, algebraMap ℝ Cl14 (v.1.1 - v.1.2);
         algebraMap ℝ Cl14 (v.1.1 + v.1.2), -ι14 v.2] := by
  rcases v with ⟨⟨p, m⟩, x⟩
  change untwistEquiv Q14
    (CliffordAlgebra.prodEquiv Cl11Matrix.q11 Q14
      (CliffordAlgebra.ι (Cl11Matrix.q11.prod Q14) ((p, m), x))) = _
  simp only [CliffordAlgebra.prodEquiv_apply, CliffordAlgebra.ofProd_ι_mk,
    map_add, untwistEquiv_tmul, map_one, mul_one, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [outerInsert, gradedInsert, offDiagonalEquiv_ι]

/-- The event matrix retains its quadratic lower-left term. -/
theorem matrixEquiv_pointVector (x : V14) :
    matrixEquiv (pointVector x) =
      !![ι14 x, -1; algebraMap ℝ Cl14 (Q14 x), -ι14 x] := by
  rw [pointVector, matrixEquiv_iota]
  have hsub : (Q14 x - 1) / 2 - (Q14 x + 1) / 2 = -1 := by ring
  have hadd : (Q14 x - 1) / 2 + (Q14 x + 1) / 2 = Q14 x := by ring
  change !![ι14 x, algebraMap ℝ Cl14 ((Q14 x - 1) / 2 - (Q14 x + 1) / 2);
    algebraMap ℝ Cl14 ((Q14 x - 1) / 2 + (Q14 x + 1) / 2), -ι14 x] = _
  rw [hsub, hadd]
  simp only [map_neg, map_one]

end InfoGeometry.Clifford.RealConformalGeometry

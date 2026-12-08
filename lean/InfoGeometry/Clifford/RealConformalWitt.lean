/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Clifford.RealConformalChirality

/-!
# Witt signs and certified conformal translation

The null pair has anticommutator `-2`. Its half commutator is minus the ordered
plane `ePlus * eMinus`. Translation is an explicit unit of the native real
Clifford algebra, with a proved inverse. Its conjugation and kernel transport
hold for every spacetime vector, without dividing by its quadratic norm.
No exponential, Spin-group membership, or minimal-spinor-ideal claim is made.
-/

noncomputable section
namespace InfoGeometry.Clifford.RealConformalWitt

open HestenesCl14 RealConformalGeometry RealConformalChirality
open scoped Matrix

def origin : Cl24 := pointVector 0
def infinityVector : Cl24 := CliffordAlgebra.ι Q24 infinity
def E : Cl24 := ePlus * eMinus

@[simp] theorem matrixEquiv_origin : matrixEquiv origin = !![0, -1; 0, 0] := by
  simp [origin, matrixEquiv_pointVector]

@[simp] theorem matrixEquiv_infinityVector :
    matrixEquiv infinityVector = !![0, 0; 2, 0] := by
  simp [infinityVector, matrixEquiv_iota, infinity]
  exact one_add_one_eq_two

@[simp] theorem matrixEquiv_E : matrixEquiv E = !![1, 0; 0, -1] := by
  simp only [E, map_mul, matrixEquiv_ePlus, matrixEquiv_eMinus]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem origin_sq : origin * origin = 0 := pointVector_sq 0

theorem infinityVector_sq : infinityVector * infinityVector = 0 := by
  apply matrixEquiv.injective
  simp only [map_mul, map_zero, matrixEquiv_infinityVector]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem E_sq : E * E = 1 := by
  apply matrixEquiv.injective
  simp only [map_mul, map_one, matrixEquiv_E]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem origin_mul_infinity : origin * infinityVector = -1 - E := by
  apply matrixEquiv.injective
  simp only [map_mul, map_sub, map_neg, map_one, matrixEquiv_origin,
    matrixEquiv_infinityVector, matrixEquiv_E]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem infinity_mul_origin : infinityVector * origin = -1 + E := by
  apply matrixEquiv.injective
  simp only [map_mul, map_add, map_neg, map_one, matrixEquiv_origin,
    matrixEquiv_infinityVector, matrixEquiv_E]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem witt_half_commutator :
    (1 / 2 : ℝ) • (origin * infinityVector - infinityVector * origin) = -E := by
  rw [origin_mul_infinity, infinity_mul_origin]
  module

/-- A Witt idempotent; primitivity in the full algebra is not asserted. -/
def wittProjector : Cl24 := (1 / 2 : ℝ) • (1 + E)

@[simp] theorem matrixEquiv_wittProjector :
    matrixEquiv wittProjector = !![1, 0; 0, 0] := by
  simp only [wittProjector, map_smul, map_add, map_one, matrixEquiv_E]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply]
  module

theorem wittProjector_idempotent : wittProjector * wittProjector = wittProjector := by
  apply matrixEquiv.injective
  simp only [map_mul, matrixEquiv_wittProjector]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem origin_mul_wittProjector : origin * wittProjector = 0 := by
  apply matrixEquiv.injective
  simp only [map_mul, map_zero, matrixEquiv_origin, matrixEquiv_wittProjector]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem infinity_mul_wittProjector : infinityVector * wittProjector = infinityVector := by
  apply matrixEquiv.injective
  simp only [map_mul, matrixEquiv_infinityVector, matrixEquiv_wittProjector]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Finite translation polynomial, with the sign fixed by the null-pair convention. -/
def translation (x : V14) : Cl24 :=
  1 - (1 / 2 : ℝ) • (CliffordAlgebra.ι Q24 (0, x) * infinityVector)

@[simp] theorem matrixEquiv_translation (x : V14) :
    matrixEquiv (translation x) = !![1, 0; ι14 x, 1] := by
  simp only [translation, map_sub, map_one, map_smul, map_mul,
    matrixEquiv_iota, matrixEquiv_infinityVector]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_two]
  module

theorem translation_zero : translation 0 = 1 := by
  simp only [translation, Prod.mk_zero_zero, map_zero, zero_mul, smul_zero, sub_zero]

theorem translation_mul (x y : V14) : translation x * translation y = translation (x + y) := by
  apply matrixEquiv.injective
  simp only [map_mul, matrixEquiv_translation]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem translation_mul_neg (x : V14) : translation x * translation (-x) = 1 := by
  rw [translation_mul, add_neg_cancel, translation_zero]

theorem translation_neg_mul (x : V14) : translation (-x) * translation x = 1 := by
  rw [translation_mul, neg_add_cancel, translation_zero]

/-- The two-sided inverse is certified inside Mathlib's native unit type. -/
def translationUnit (x : V14) : Cl24ˣ where
  val := translation x
  inv := translation (-x)
  val_inv := translation_mul_neg x
  inv_val := translation_neg_mul x

/-- Every affine event is a conjugate of the origin, including non-null events. -/
theorem translation_origin_conjugation (x : V14) :
    translation x * origin * translation (-x) = pointVector x := by
  apply matrixEquiv.injective
  simp only [map_mul, matrixEquiv_translation, matrixEquiv_origin,
    matrixEquiv_pointVector]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, CliffordAlgebra.ι_sq_scalar]

/-- Incidence transports by a certified unit on the full Clifford carrier. -/
theorem incidence_transport (x : V14) (ψ : Cl24) :
    pointVector x * ψ = 0 ↔
      origin * ((↑((translationUnit x)⁻¹) : Cl24) * ψ) = 0 := by
  change pointVector x * ψ = 0 ↔ origin * (translation (-x) * ψ) = 0
  have hfactor : pointVector x * ψ =
      translation x * (origin * (translation (-x) * ψ)) := by
    rw [← translation_origin_conjugation]
    simp only [mul_assoc]
  constructor
  · intro h
    have h' := congrArg (fun z : Cl24 => translation (-x) * z) (hfactor.symm.trans h)
    simp only [← mul_assoc, translation_neg_mul, one_mul, mul_zero] at h'
    simpa only [mul_assoc] using h'
  · intro h
    rw [hfactor, h, mul_zero]

end InfoGeometry.Clifford.RealConformalWitt

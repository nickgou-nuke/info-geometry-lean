/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Restored436.Operator436.OperatorCrossRatio
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A cross-ratio changed by a genuine matrix fractional transformation

The coefficient ring is M₂(ℚ). All required inverses have concrete unit
certificates. The outer two-by-two matrix is itself a matrix of coefficients
and acts on this ring by conjugation.
-/

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Arithmetic.Transport.CrossRatioWitness

abbrev A := Matrix (Fin 2) (Fin 2) ℚ

def C : Aˣ := shearUnit (1 : ℚ)

def g : A := C

def fourth : A := !![1, 0; 0, 2]

def lastDifference : Aˣ where
  val := !![-1, 0; 0, -2]
  inv := !![-1, 0; 0, -(1 / 2 : ℚ)]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem difference_certificate : (0 : A) - fourth = (lastDifference : A) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [fourth, lastDifference]

def projection : A := !![1, 0; 0, 0]

theorem source_domain :
    IsUnit ((2 : A) - 1) ∧ IsUnit ((0 : A) - fourth) := by
  constructor
  · have h : (2 : A) - 1 = 1 := by norm_num
    rw [h]
    exact isUnit_one
  · rw [difference_certificate]
    exact lastDifference.isUnit

theorem block_unit : IsUnit (!![g, 0; 0, g] : Matrix (Fin 2) (Fin 2) A) :=
  (diagonalBlock C).isUnit

theorem chart_unit (z : A) : IsUnit ((0 : A) * z + g) := by
  simpa only [zero_mul, zero_add, g] using C.isUnit

theorem original_value : crossRatio (0 : A) 2 1 fourth = projection := by
  unfold crossRatio
  have h : (2 : A) - 1 = 1 := by norm_num
  rw [h, difference_certificate, Ring.inverse_one, Ring.inverse_unit lastDifference]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fourth, projection, lastDifference, Matrix.mul_apply, Matrix.ofNat_apply,
      Fin.sum_univ_two]

theorem source_noncommute : g * projection ≠ projection * g := by
  intro h
  have he := congrArg (fun M : A => M 0 1) h
  norm_num [g, C, shearUnit, shear, projection, Matrix.mul_apply, Fin.sum_univ_two] at he

theorem exists_noncommuting :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℚ, X * Y ≠ Y * X :=
  ⟨g, projection, source_noncommute⟩

theorem transformed_domain :
    IsUnit (fractional g 0 0 g (2 : A) - fractional g 0 0 g (1 : A)) ∧
      IsUnit (fractional g 0 0 g (0 : A) - fractional g 0 0 g fourth) :=
  crossRatio_domain g 0 0 g 0 2 1 fourth block_unit
    (chart_unit _) (chart_unit _) (chart_unit _) (chart_unit _)
    source_domain.1 source_domain.2

theorem transformed_value :
    crossRatio (fractional g 0 0 g (0 : A)) (fractional g 0 0 g (2 : A))
        (fractional g 0 0 g (1 : A)) (fractional g 0 0 g fourth) =
      !![1, -1; 0, 0] := by
  rw [crossRatio_covariant _ _ _ _ _ _ _ _ block_unit
      (chart_unit _) (chart_unit _) (chart_unit _) (chart_unit _)]
  rw [original_value]
  simp only [weight, mul_zero, sub_zero]
  change (C : A) * projection * Ring.inverse (C : A) = _
  rw [Ring.inverse_unit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [C, shearUnit, shear, projection, Matrix.mul_apply, Fin.sum_univ_two]

/-- Covariance does not imply equality of the two cross-ratios. -/
theorem transformed_ne_original :
    crossRatio (fractional g 0 0 g (0 : A)) (fractional g 0 0 g (2 : A))
        (fractional g 0 0 g (1 : A)) (fractional g 0 0 g fourth) ≠
      crossRatio (0 : A) 2 1 fourth := by
  rw [transformed_value, original_value]
  intro h
  have he := congrArg (fun M : A => M 0 1) h
  norm_num [projection] at he

end InfoGeometry.Arithmetic.Transport.CrossRatioWitness

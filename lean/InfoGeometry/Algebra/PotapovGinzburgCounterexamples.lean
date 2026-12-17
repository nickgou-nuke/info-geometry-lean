/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.PotapovGinzburg
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Finite PG domain counterexamples

All matrices in this file are actual `2 × 2` real matrices. With
`P = diag(1,0)` and `W = !![1,1;1,0]`, both `W` and the PG numerator are units,
but the original PG denominator is singular. The complementary chart and
the inverse-input chart are nevertheless defined and equal to the same
nonzero square-zero matrix.

A second example takes `W = P`. Both signed-metric expansivity defects are
positive semidefinite, but `W` is singular. Its complementary chart is `P`.
The final example `!![2,1;1,0]` satisfies both expansivity conditions and is
a unit, while retaining a singular original PG denominator.
-/

namespace InfoGeometry.Algebra.PotapovGinzburgCounterexamples

open Matrix
open InfoGeometry.Core.PeirceDecomposition
open InfoGeometry.Algebra.PotapovGinzburg

noncomputable section

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- The first coordinate projection. -/
def P : Mat := !![1, 0; 0, 0]

/-- An invertible input with singular lower-right compression. -/
def W : Mat := !![1, 1; 1, 0]

/-- The projection and input already used below do not commute. -/
theorem P_mul_W_ne_W_mul_P : P * W ≠ W * P := by
  intro h
  have h01 := congrArg (fun M : Mat => M 0 1) h
  norm_num [P, W, Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem P_mul_self : P * P = P := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P, Matrix.mul_apply, Fin.sum_univ_two]

theorem P_star : star P = P := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.star_apply]

/-- The input's two-sided inverse is supplied explicitly. -/
def WUnit : Matˣ where
  val := W
  inv := !![0, 1; 1, -1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [W, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [W, Matrix.mul_apply, Fin.sum_univ_two]

/-- The upper-triangular numerator and its actual inverse. -/
def numeratorUnit : Matˣ where
  val := !![1, 1; 0, 1]
  inv := !![1, -1; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem numerator_W : numerator P W = (numeratorUnit : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [numerator, complementIdempotent, P, W, numeratorUnit,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem denominator_W : denominator P W = !![1, 0; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [denominator, complementIdempotent, P, W,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem W_isUnit : IsUnit W := ⟨WUnit, rfl⟩

theorem numerator_W_isUnit : IsUnit (numerator P W) :=
  ⟨numeratorUnit, numerator_W.symm⟩

/-- A zero second column rules out a left inverse, hence a two-sided unit. -/
theorem denominator_W_not_isUnit : ¬ IsUnit (denominator P W) := by
  intro hD
  have h := inverse_mul_denominator P W hD
  have h11 := congrArg (fun M : Mat => M 1 1) h
  have hzero (M : Mat) : (M * denominator P W) 1 1 = 0 := by
    rw [denominator_W]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hzero] at h11
  norm_num at h11

/-- This is a counterexample with a genuine self-adjoint idempotent, not
merely an arbitrary affine parameter. -/
theorem input_numerator_units_do_not_force_denominator_unit :
    ∃ p w : Mat, p * p = p ∧ star p = p ∧ IsUnit w ∧
      IsUnit (numerator p w) ∧ ¬ IsUnit (denominator p w) :=
  ⟨P, W, P_mul_self, P_star, W_isUnit, numerator_W_isUnit,
    denominator_W_not_isUnit⟩

/-- The complementary chart's concrete value. -/
def nilpotentChart : Mat := !![1, -1; 1, -1]

theorem complement_chart_W :
    transform (complementIdempotent P) W
        (isUnit_denominator_complement P W numerator_W_isUnit) = nilpotentChart := by
  apply (transform_eq_iff _ _ _ _).2
  rw [numerator_complement, denominator_complement, numerator_W, denominator_W]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nilpotentChart, numeratorUnit, Matrix.mul_apply, Fin.sum_univ_two]

/-- Input inversion remains meaningful even though the original chart is
outside its domain. -/
theorem inverse_input_chart_W :
    transform P (↑(WUnit⁻¹) : Mat)
        (isUnit_denominator_inv P WUnit numerator_W_isUnit) = nilpotentChart := by
  exact (transform_inv_eq_complement P WUnit numerator_W_isUnit).trans complement_chart_W

theorem nilpotentChart_ne_zero : nilpotentChart ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : Mat => M 0 0) h
  norm_num [nilpotentChart] at h00

theorem nilpotentChart_mul_self : nilpotentChart * nilpotentChart = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nilpotentChart, Matrix.mul_apply, Fin.sum_univ_two]

theorem nilpotentChart_not_isUnit : ¬ IsUnit nilpotentChart := by
  intro h
  have hzero : IsUnit (0 : Mat) := by
    simpa only [nilpotentChart_mul_self] using h.mul h
  exact not_isUnit_zero hzero

/-- The valid complementary chart need not itself be invertible. -/
theorem complement_chart_W_not_isUnit :
    ¬ IsUnit (transform (complementIdempotent P) W
      (isUnit_denominator_complement P W numerator_W_isUnit)) := by
  rw [complement_chart_W]
  exact nilpotentChart_not_isUnit

/-! ## A singular input with both signed-metric expansivity defects positive -/

theorem P_not_isUnit : ¬ IsUnit P := by
  intro hP
  have h := Units.inv_mul hP.unit
  have h11 := congrArg (fun M : Mat => M 1 1) h
  rw [hP.unit_spec] at h11
  norm_num [P, Matrix.mul_apply, Fin.sum_univ_two] at h11

theorem numerator_P : numerator P P = 1 := by
  rw [numerator, P_mul_self, add_complementIdempotent]

theorem denominator_P : denominator P P = P := by
  rw [denominator, complement_mul_idempotent P P_mul_self, zero_add]

theorem numerator_P_isUnit : IsUnit (numerator P P) := by
  rw [numerator_P]
  exact isUnit_one

theorem complement_chart_P :
    transform (complementIdempotent P) P
      (isUnit_denominator_complement P P numerator_P_isUnit) = P := by
  apply (transform_eq_iff _ _ _ _).2
  rw [numerator_complement, denominator_complement, denominator_P, numerator_P, mul_one]

theorem complement_P_posSemidef : (complementIdempotent P).PosSemidef := by
  have hgram : (complementIdempotent P)ᴴ * complementIdempotent P =
      complementIdempotent P := by
    change star (complementIdempotent P) * complementIdempotent P = _
    rw [complementIdempotent_star P P_star, complementIdempotent_sq P P_mul_self]
  simpa only [hgram] using Matrix.posSemidef_conjTranspose_mul_self (complementIdempotent P)

theorem projection_right_defect :
    star P * (P - complementIdempotent P) * P -
        (P - complementIdempotent P) = complementIdempotent P := by
  rw [P_star, mul_sub, P_mul_self, idempotent_mul_complement P P_mul_self,
    sub_zero, P_mul_self]
  abel

theorem projection_left_defect :
    P * (P - complementIdempotent P) * star P -
        (P - complementIdempotent P) = complementIdempotent P := by
  rw [P_star]
  simpa only [P_star] using projection_right_defect

/-- Both native positive-semidefinite matrix defects coexist with a
noninvertible input. -/
theorem singular_projection_bi_expansive :
    (star P * (P - complementIdempotent P) * P -
      (P - complementIdempotent P)).PosSemidef ∧
    (P * (P - complementIdempotent P) * star P -
      (P - complementIdempotent P)).PosSemidef ∧ ¬ IsUnit P := by
  refine ⟨?_, ?_, P_not_isUnit⟩
  · rw [projection_right_defect]
    exact complement_P_posSemidef
  · rw [projection_left_defect]
    exact complement_P_posSemidef

/-! ## An invertible bi-expansive input whose original PG denominator is singular -/

def expansiveInput : Mat := !![2, 1; 1, 0]

def expansiveInputUnit : Matˣ where
  val := expansiveInput
  inv := !![0, 1; 1, -2]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [expansiveInput, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [expansiveInput, Matrix.mul_apply, Fin.sum_univ_two]

def expansiveNumeratorUnit : Matˣ where
  val := !![2, 1; 0, 1]
  inv := !![1 / 2, -1 / 2; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem expansiveInput_isUnit : IsUnit expansiveInput := ⟨expansiveInputUnit, rfl⟩

theorem numerator_expansiveInput :
    numerator P expansiveInput = (expansiveNumeratorUnit : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [numerator, complementIdempotent, P, expansiveInput, expansiveNumeratorUnit,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem numerator_expansiveInput_isUnit : IsUnit (numerator P expansiveInput) :=
  ⟨expansiveNumeratorUnit, numerator_expansiveInput.symm⟩

theorem denominator_expansiveInput : denominator P expansiveInput = denominator P W := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [denominator, complementIdempotent, P, expansiveInput, W,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem denominator_expansiveInput_not_isUnit : ¬ IsUnit (denominator P expansiveInput) := by
  rw [denominator_expansiveInput]
  exact denominator_W_not_isUnit

/-- Both metric defects have this explicit real Gram factor. -/
def expansiveGramFactor : Mat := !![1, 1; 1, 1]

theorem expansiveInput_right_defect_gram :
    star expansiveInput * (P - complementIdempotent P) * expansiveInput -
        (P - complementIdempotent P) = star expansiveGramFactor * expansiveGramFactor := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [expansiveInput, expansiveGramFactor, P, complementIdempotent,
      Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]

theorem expansiveInput_left_defect_gram :
    expansiveInput * (P - complementIdempotent P) * star expansiveInput -
        (P - complementIdempotent P) = star expansiveGramFactor * expansiveGramFactor := by
  have hstar : star expansiveInput = expansiveInput := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [expansiveInput, Matrix.star_apply]
  simpa only [hstar] using expansiveInput_right_defect_gram

/-- Even two-sided expansivity plus invertibility of `W` and its numerator
does not give the original chart's denominator-unit hypothesis. -/
theorem bi_expansive_units_do_not_force_denominator_unit :
    (star expansiveInput * (P - complementIdempotent P) * expansiveInput -
      (P - complementIdempotent P)).PosSemidef ∧
    (expansiveInput * (P - complementIdempotent P) * star expansiveInput -
      (P - complementIdempotent P)).PosSemidef ∧
    IsUnit expansiveInput ∧ IsUnit (numerator P expansiveInput) ∧
      ¬ IsUnit (denominator P expansiveInput) := by
  refine ⟨?_, ?_, expansiveInput_isUnit, numerator_expansiveInput_isUnit,
    denominator_expansiveInput_not_isUnit⟩
  · rw [expansiveInput_right_defect_gram]
    exact Matrix.posSemidef_conjTranspose_mul_self expansiveGramFactor
  · rw [expansiveInput_left_defect_gram]
    exact Matrix.posSemidef_conjTranspose_mul_self expansiveGramFactor

end

end InfoGeometry.Algebra.PotapovGinzburgCounterexamples

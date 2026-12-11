/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.PeirceMoebiusCocycle
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A rational matrix obstruction to the early chart formula

The cut and both off-diagonal generators are native `2 × 2` rational
matrices. They satisfy the actual Peirce support equations. The early
candidate `P + (a+b) + ab - (ab+ba)a` is not idempotent, and reversing the
two shear factors changes the genuine conjugate. This is a finite matrix
counterexample to the conflicting formula, not a statement about a manifold.
-/

namespace InfoGeometry.OperatorAlgebra.PeirceSpine.ChartSignCounterexample

open Matrix

abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ

def cut : Mat := !![1, 0; 0, 0]
def upper : Mat := !![0, 1; 0, 0]
def lower : Mat := !![0, 0; 1, 0]

/-- The rational matrix units realize an idempotent cut and its two
opposite Peirce corners. -/
theorem matrix_units_peirce_support :
    cut * cut = cut ∧ conePlus cut upper = upper ∧ coneMinus cut lower = lower := by
  refine ⟨?_, ?_, ?_⟩ <;>
    apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [cut, upper, lower, conePlus, coneMinus,
        Matrix.mul_apply, Fin.sum_univ_two]

/-- Unlike the proposed dressed expression below, the actual upper shear
has a certified chart. At the zero coordinate the affine output is the
nonzero upper matrix unit, with denominator the lower projection. -/
theorem upper_shear_at_zero :
    PeirceMoebiusCocycle.denominator cut (1 + upper) 0 = 1 - cut ∧
      PeirceMoebiusCocycle.fraction cut (1 + upper) 0 (1 - cut) = upper := by
  obtain ⟨hP, hU, _⟩ := matrix_units_peirce_support
  simpa only [hU, zero_add] using PeirceMoebiusCocycle.upper_shear_chart hP upper 0

/-- The opposite corner generators do not commute in the actual matrix ring. -/
theorem upper_lower_noncommute : upper * lower ≠ lower * upper := by
  intro h
  have h00 := congrArg (fun M : Mat => M 0 0) h
  norm_num [upper, lower, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- The source's early proposed dressed expression. Its factor order is
kept exactly as supplied. -/
def earlyClaim : Mat :=
  cut + (upper + lower) + upper * lower - (upper * lower + lower * upper) * upper

/-- The `(0,0)` entries of the proposed expression and its square are
respectively `2` and `4`, so the proposed expression is not idempotent. -/
theorem early_claim_not_idempotent : earlyClaim * earlyClaim ≠ earlyClaim := by
  intro h
  have h00 := congrArg (fun M : Mat => M 0 0) h
  norm_num [earlyClaim, cut, upper, lower, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- The opposite ordered conjugations have distinct `(0,0)` entries.
Both are actual products of matrices, not scalar stand-ins. -/
theorem opposite_conjugations_ne :
    (1 + upper) * (cut + lower) * (1 - upper) ≠
      (1 - upper) * (cut + lower) * (1 + upper) := by
  intro h
  have h00 := congrArg (fun M : Mat => M 0 0) h
  norm_num [cut, upper, lower, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-!
# The reversed middle product fails already over `M₂(ℤ)`

For `Z = 1` and the involution `D`, the matrix `T` is a two-sided inverse of
`-Z⁻¹ - C D⁻¹`. Even with both pivot inverses, the proposed correction with
this order is not a right inverse of the denominator. The matrix `R` gives
the actual two-sided inverse, so singularity is not the explanation.
-/

theorem reversed_middle_product_fails :
    let D : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
    let C : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 0]
    let T : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 1; 0, -1]
    let R : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, -1]
    D * D = 1 ∧ T * (-1 - C * D) = 1 ∧ (-1 - C * D) * T = 1 ∧
      (C + D) * R = 1 ∧ R * (C + D) = 1 ∧
      (C + D) * (D + D * C * T * D) ≠ 1 := by
  decide

end InfoGeometry.OperatorAlgebra.PeirceSpine.ChartSignCounterexample

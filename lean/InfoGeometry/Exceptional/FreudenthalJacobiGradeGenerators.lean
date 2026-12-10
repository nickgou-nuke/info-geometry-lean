/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Exceptional.FreudenthalFiveGradedJacobiClosure
import InfoGeometry.Exceptional.FreudenthalSymplecticContactGrading
import InfoGeometry.Exceptional.FreudenthalContactNormalization

/-!
# Homogeneous generators detected by Jacobi defects

The legacy five-graded bracket has a nonzero Jacobiator in an extreme/charge
lane. These lemmas locate the exact defect in the already-defined contact
grading: the positive lane generates degree `+1`, and its dual generates
degree `-1`. The statements localize the defect; they do not assert that the
legacy bracket is a Lie bracket.
-/

noncomputable section

set_option autoImplicit false

namespace InfoGeometry.Exceptional.Freudenthal

variable {J : Type*} [AddCommGroup J] [Module ℝ J]
variable (D : CubicJordanDatum J)

/-- The positive extreme/charge Jacobi defect lies in the native degree `+1`
contact-grade submodule. -/
theorem fiveJacobiator_extreme_plus_minus_charge_plus_mem_grade_one
    (a b : ℝ) (y : FreudenthalCharge J) :
    fiveJacobiator D (genEplus D a) (genEminus D b) (injChargePlus D y) ∈
      symplecticContactGradeSpace D 1 := by
  rw [fiveJacobiator_extreme_plus_minus_charge_plus]
  exact injChargePlus_contact_grade D _

/-- In the dual lane, the exact Jacobiator is a negative-charge generator. -/
theorem fiveJacobiator_extreme_minus_plus_charge_minus
    (a b : ℝ) (y : FreudenthalCharge J) :
    fiveJacobiator D (genEminus D a) (genEplus D b) (injChargeMinus D y) =
      injChargeMinus D ((-2 * a * b) • y) := by
  apply FiveGradedCarrier.ext <;>
    simp [fiveJacobiator, fiveGradedBracket, genEplus, genEminus, injChargeMinus]
  module

/-- The dual Jacobi defect lies in the native degree `-1` contact-grade
submodule. -/
theorem fiveJacobiator_extreme_minus_plus_charge_minus_mem_grade_minus_one
    (a b : ℝ) (y : FreudenthalCharge J) :
    fiveJacobiator D (genEminus D a) (genEplus D b) (injChargeMinus D y) ∈
      symplecticContactGradeSpace D (-1) := by
  rw [fiveJacobiator_extreme_minus_plus_charge_minus]
  exact injChargeMinus_contact_grade D _

/-- The mixed coefficient-normalization defect is itself an explicit
degree `-1` generator in the contact grading. Its charge value is computed
by `contactMixedJacobiMinus_eq`; universal vanishing forces the canonical
coefficients by `contactMixedJacobiMinus_vanishes_iff_of_nontrivial`. -/
theorem contact_mixed_jacobi_defect_generates_grade_minus_one
    (c d : ℝ) (x y z : FreudenthalCharge J) :
    injChargeMinus D (contactMixedJacobiMinus D c d x y z) ∈
      symplecticContactGradeSpace D (-1) := by
  exact injChargeMinus_contact_grade D _

/-- Every degree `+2` scalar generator is produced by a bracket of two
degree `+1` charge generators. The chosen charge pair is the scalar symplectic
coordinate pair, scaled to realize an arbitrary coefficient. -/
theorem genEplus_from_grade_one_bracket (a : ℝ) :
    ∃ x y : FreudenthalCharge J,
      ⁅injChargePlus D x, injChargePlus D y⁆ = genEplus D a := by
  refine ⟨(a / 2) • (⟨1, 0, 0, 0⟩ : FreudenthalCharge J),
    ⟨0, 1, 0, 0⟩, ?_⟩
  rw [symplecticContact_plus1_plus1]
  congr 1
  simp [FreudenthalCharge.symplecticForm]
  ring

/-- Every degree `-2` scalar generator is produced by a bracket of two
degree `-1` charge generators. -/
theorem genEminus_from_grade_minus_one_bracket (a : ℝ) :
    ∃ x y : FreudenthalCharge J,
      ⁅injChargeMinus D x, injChargeMinus D y⁆ = genEminus D a := by
  refine ⟨(-a / 2) • (⟨1, 0, 0, 0⟩ : FreudenthalCharge J),
    ⟨0, 1, 0, 0⟩, ?_⟩
  rw [symplecticContact_minus1_minus1]
  congr 1
  simp [FreudenthalCharge.symplecticForm]
  ring

/-- The degree-zero scale generator is produced by the two extreme scalar
generators. -/
theorem genHscale_from_extreme_bracket (a : ℝ) :
    ⁅genEplus D a, genEminus D 1⁆ = genHscale D a := by
  apply FiveGradedCarrier.ext <;>
    simp [symplecticContact_lieBracket_eq, symplecticContactBracket,
      genEplus, genEminus, genHscale]

/-- Mixed degree `-1` and `+1` generators produce the grade-zero symplectic
rank-two action together with its scale component. -/
theorem mixed_grade_bracket_generates_zero_grade
    (x y : FreudenthalCharge J) :
    ⁅injChargeMinus D x, injChargePlus D y⁆ =
      injSympZero D (mixedSymplecticBracket D x y) +
        genHscale D (FreudenthalCharge.symplecticForm D x y) := by
  apply FiveGradedCarrier.ext <;>
    simp [symplecticContact_lieBracket_eq, symplecticContactBracket,
      injChargeMinus, injChargePlus, injSympZero, genHscale,
      symplecticForm_zero_right]

end InfoGeometry.Exceptional.Freudenthal

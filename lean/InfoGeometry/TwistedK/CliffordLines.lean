/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Two odd operators on a real graded plane
The operators from (1.14) give representations of the two Clifford lines.
The grading operator is diagonal with entries +1 and -1.
-/
namespace InfoGeometry.TwistedK
open Matrix

abbrev PlaneEnd := Matrix (Fin 2) (Fin 2) ℝ

def oddPositive : PlaneEnd := !![0, 1; 1, 0]
def oddNegative : PlaneEnd := !![0, -1; 1, 0]
def grading : PlaneEnd := !![1, 0; 0, -1]

theorem oddPositive_sq : oddPositive * oddPositive = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [oddPositive, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem oddNegative_sq : oddNegative * oddNegative = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [oddNegative, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem odd_anticommute : oddPositive * oddNegative = -(oddNegative * oddPositive) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [oddPositive, oddNegative, Matrix.mul_apply, Fin.sum_univ_two]

theorem odd_noncomm : oddPositive * oddNegative ≠ oddNegative * oddPositive := by
  intro h
  have h00 := congrArg (fun M : PlaneEnd => M 0 0) h
  norm_num [oddPositive, oddNegative, Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem grading_sq : grading * grading = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [grading, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem grading_oddPositive : grading * oddPositive = -(oddPositive * grading) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [grading, oddPositive, Matrix.mul_apply, Fin.sum_univ_two]

theorem grading_oddNegative : grading * oddNegative = -(oddNegative * grading) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [grading, oddNegative, Matrix.mul_apply, Fin.sum_univ_two]

/-- The positive quadratic line, with the convention Q(t) = t². -/
noncomputable def positiveLine : QuadraticForm ℝ ℝ := QuadraticMap.sq

/-- The matrix representation induced by the positive odd operator. -/
noncomputable def positiveRepresentation : CliffordAlgebra positiveLine →ₐ[ℝ] PlaneEnd :=
  (CliffordAlgebra.lift positiveLine)
    ⟨LinearMap.toSpanSingleton ℝ PlaneEnd oddPositive, by
      intro t
      simp only [LinearMap.toSpanSingleton_apply, smul_mul_smul_comm,
        oddPositive_sq, positiveLine, QuadraticMap.sq_apply,
        Algebra.algebraMap_eq_smul_one]⟩

theorem positiveRepresentation_ι (t : ℝ) :
    positiveRepresentation (CliffordAlgebra.ι positiveLine t) = t • oddPositive := by
  exact CliffordAlgebra.lift_ι_apply _ _ _

/-- The negative quadratic line, with Q(t) = -t². -/
noncomputable def negativeLine : QuadraticForm ℝ ℝ := -positiveLine

/-- The second odd operator represents the negative Clifford line. -/
noncomputable def negativeRepresentation : CliffordAlgebra negativeLine →ₐ[ℝ] PlaneEnd :=
  (CliffordAlgebra.lift negativeLine)
    ⟨LinearMap.toSpanSingleton ℝ PlaneEnd oddNegative, by
      intro t
      simp only [LinearMap.toSpanSingleton_apply, smul_mul_smul_comm,
        oddNegative_sq, negativeLine, positiveLine, _root_.neg_apply,
        QuadraticMap.sq_apply, map_neg, Algebra.algebraMap_eq_smul_one,
        smul_neg]⟩

theorem negativeRepresentation_ι (t : ℝ) :
    negativeRepresentation (CliffordAlgebra.ι negativeLine t) = t • oddNegative := by
  exact CliffordAlgebra.lift_ι_apply _ _ _

end InfoGeometry.TwistedK

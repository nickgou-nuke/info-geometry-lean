/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

set_option autoImplicit false

namespace InfoGeometry.Synthesis.GunaydinQuasiconformalGrading

section CanonicalGrading

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Canonical commutation relation `[Y, P] = 1`. -/
def isCanonicalPair (Y P : A) : Prop :=
  Y * P - P * Y = 1

/-- Günaydin Slide 30 dilatation operator `D = (1/2) • (Y * P + P * Y)`. -/
noncomputable def dilatation (Y P : A) : A :=
  (1 / 2 : ℝ) • (Y * P + P * Y)

/-- Lower grade-2 conformal generator `K₋ = (1/2) • (Y * Y)`. -/
noncomputable def lowerGrade (Y : A) : A :=
  (1 / 2 : ℝ) • (Y * Y)

/-- Upper grade-2 conformal generator `K₊ = (1/2) • (P * P)`. -/
noncomputable def upperGrade (P : A) : A :=
  (1 / 2 : ℝ) • (P * P)

/-- Exact dilatation form `D = P * Y + (1/2) • 1` under `[Y, P] = 1`. -/
theorem dilatation_eq_py_add_half (Y P : A) (h : isCanonicalPair Y P) :
    dilatation Y P = P * Y + (1 / 2 : ℝ) • (1 : A) := by
  have hYP : Y * P = P * Y + 1 := eq_add_of_sub_eq' h
  dsimp only [dilatation]
  rw [hYP, add_right_comm, ← two_smul ℝ (P * Y), smul_add, smul_smul]
  norm_num

/-- With `[Y, P] = 1`, `[D, Y] = -Y` and `[D, P] = +P`. -/
theorem dilatation_grading (Y P : A) (h : isCanonicalPair Y P) :
    (dilatation Y P * Y - Y * dilatation Y P = -Y) ∧
    (dilatation Y P * P - P * dilatation Y P = P) := by
  have hYP : Y * P = P * Y + 1 := eq_add_of_sub_eq' h
  have hD := dilatation_eq_py_add_half Y P h
  constructor
  · rw [hD]
    calc (P * Y + (1 / 2 : ℝ) • (1 : A)) * Y - Y * (P * Y + (1 / 2 : ℝ) • (1 : A))
        = (P * Y) * Y - (Y * P) * Y +
            ((1 / 2 : ℝ) • (1 : A) * Y - Y * (1 / 2 : ℝ) • (1 : A)) := by noncomm_ring
      _ = (P * Y) * Y - (P * Y + 1) * Y + 0 := by
            rw [hYP, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, sub_self]
      _ = -Y := by noncomm_ring
  · rw [hD]
    calc (P * Y + (1 / 2 : ℝ) • (1 : A)) * P - P * (P * Y + (1 / 2 : ℝ) • (1 : A))
        = P * (Y * P) - P * (P * Y) +
            ((1 / 2 : ℝ) • (1 : A) * P - P * (1 / 2 : ℝ) • (1 : A)) := by noncomm_ring
      _ = P * (P * Y + 1) - P * (P * Y) + 0 := by
            rw [hYP, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, sub_self]
      _ = P := by noncomm_ring

/-- Exact `ad_D` eigenvalue `-2` on `K₋ = (1/2) • Y²` (via Leibniz rule). -/
theorem lower_grade_grading (Y P : A) (h : isCanonicalPair Y P) :
    dilatation Y P * lowerGrade Y - lowerGrade Y * dilatation Y P =
      -(2 : ℝ) • lowerGrade Y := by
  have hDY : dilatation Y P * Y - Y * dilatation Y P = -Y := (dilatation_grading Y P h).1
  dsimp only [lowerGrade]
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
  have hleib : dilatation Y P * (Y * Y) - (Y * Y) * dilatation Y P =
      (dilatation Y P * Y - Y * dilatation Y P) * Y +
      Y * (dilatation Y P * Y - Y * dilatation Y P) := by noncomm_ring
  rw [hleib, hDY]
  have hneg : (-Y) * Y + Y * (-Y) = -(2 : ℝ) • (Y * Y) := by
    rw [neg_mul, mul_neg, ← neg_add, ← two_smul ℝ (Y * Y), neg_smul]
  rw [hneg, smul_comm]

/-- Exact `ad_D` eigenvalue `+2` on `K₊ = (1/2) • P²` (via Leibniz rule). -/
theorem upper_grade_grading (Y P : A) (h : isCanonicalPair Y P) :
    dilatation Y P * upperGrade P - upperGrade P * dilatation Y P =
      (2 : ℝ) • upperGrade P := by
  have hDP : dilatation Y P * P - P * dilatation Y P = P := (dilatation_grading Y P h).2
  dsimp only [upperGrade]
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
  have hleib : dilatation Y P * (P * P) - (P * P) * dilatation Y P =
      (dilatation Y P * P - P * dilatation Y P) * P +
      P * (dilatation Y P * P - P * dilatation Y P) := by noncomm_ring
  rw [hleib, hDP, ← two_smul ℝ (P * P), smul_comm]

/-- Full `sl(2, ℝ)` bracket `[K₋, K₊] = D`. -/
theorem lower_upper_comm_eq_dilatation (Y P : A) (h : isCanonicalPair Y P) :
    lowerGrade Y * upperGrade P - upperGrade P * lowerGrade Y = dilatation Y P := by
  have hYP : Y * P = P * Y + 1 := eq_add_of_sub_eq' h
  have hY2P : Y * Y * P - P * (Y * Y) = (2 : ℝ) • Y := by
    calc Y * Y * P - P * (Y * Y)
        = Y * (Y * P - P * Y) + (Y * P - P * Y) * Y := by noncomm_ring
      _ = Y * 1 + 1 * Y := by rw [h]
      _ = (2 : ℝ) • Y := by rw [mul_one, one_mul, two_smul]
  have hcomm : (Y * Y) * (P * P) - (P * P) * (Y * Y) = (2 : ℝ) • (Y * P + P * Y) := by
    calc (Y * Y) * (P * P) - (P * P) * (Y * Y)
        = (Y * Y * P - P * (Y * Y)) * P + P * (Y * Y * P - P * (Y * Y)) := by noncomm_ring
      _ = ((2 : ℝ) • Y) * P + P * ((2 : ℝ) • Y) := by rw [hY2P]
      _ = (2 : ℝ) • (Y * P + P * Y) := by
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_add]
  dsimp only [lowerGrade, upperGrade, dilatation]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul, smul_smul, ← smul_sub, hcomm, smul_smul]
  norm_num

/-- Index-2 nilpotency of `K₋ = (1/2) • Y²` whenever `Y³ = 0`. -/
theorem lower_grade_nilpotent (Y : A) (hY3 : Y * Y * Y = 0) :
    lowerGrade Y * lowerGrade Y = 0 := by
  dsimp only [lowerGrade]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have hK2 : Y * Y * (Y * Y) = (Y * Y * Y) * Y := by noncomm_ring
  rw [hK2, hY3, zero_mul, smul_zero]

end CanonicalGrading

section MatrixWitnesses

open scoped Matrix

/-- Non-trivial index-3 Jordan block `Y` whose square yields a nonzero index-2
    nilpotent generator `K₋ = (1/2) • Y² ≠ 0`, `K₋² = 0`. -/
def jordan3Shift : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0;
     0, 0, 1;
     0, 0, 0]

theorem jordan3_lower_grade_witness :
    lowerGrade jordan3Shift ≠ 0 ∧
    lowerGrade jordan3Shift * lowerGrade jordan3Shift = 0 := by
  constructor
  · intro h
    have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) h
    norm_num [lowerGrade, jordan3Shift, Matrix.mul_apply, Fin.sum_univ_three] at h02
  · apply lower_grade_nilpotent
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [jordan3Shift, Matrix.mul_apply, Fin.sum_univ_three]

def witnessA3 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
def witnessB3 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]

theorem mat3_real_noncomm : witnessA3 * witnessB3 ≠ witnessB3 * witnessA3 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h
  norm_num [witnessA3, witnessB3, Matrix.mul_apply, Fin.sum_univ_three] at h01

end MatrixWitnesses

#print axioms dilatation_eq_py_add_half
#print axioms dilatation_grading
#print axioms lower_grade_grading
#print axioms upper_grade_grading
#print axioms lower_upper_comm_eq_dilatation
#print axioms lower_grade_nilpotent
#print axioms jordan3_lower_grade_witness
#print axioms mat3_real_noncomm

end InfoGeometry.Synthesis.GunaydinQuasiconformalGrading

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.SplitCliffordTwoModeCAR

/-!
# Concrete nuclear five-grading in the two-mode CAR matrix algebra

The generic Freudenthal bracket candidate has a separately identified mixed
Jacobi obstruction. This file closes the nuclear five-grade lane on a concrete
carrier instead of assuming that obstruction away.

The associative algebra `M₄(ℝ)` carries the two-mode Jordan--Wigner CAR
representation. Its commutator is an ordinary Lie bracket. The centered total
occupation operator defines an adjoint grading with weights `-2,-1,0,1,2`:

* pair annihilation/creation have grades `-2/+2`;
* single annihilation/creation maps have grades `-1/+1`;
* their mixed commutators have grade `0`.

Jacobi is inherited from associative matrix multiplication and is proved for
all matrices, not stored as a field or assumed cellwise.
-/

noncomputable section

namespace InfoGeometry.Physics.NuclearTwoModeFiveGradeLieModel

open Matrix
open InfoGeometry.Canonical.SplitCliffordTwoModeCAR
open InfoGeometry.Canonical

abbrev M4R := InfoGeometry.Algebra.FiniteSpin.Mat4R

/-- Associative matrix commutator. -/
def comm (X Y : M4R) : M4R :=
  X * Y - Y * X

/-- Global Jacobi identity on the concrete operator carrier. -/
theorem comm_jacobi (X Y Z : M4R) :
    comm X (comm Y Z) + comm Y (comm Z X) + comm Z (comm X Y) = 0 := by
  simp only [comm]
  noncomm_ring

/-- Adjoint derivation law. -/
theorem comm_derivation (H X Y : M4R) :
    comm H (comm X Y) = comm (comm H X) Y + comm X (comm H Y) := by
  simp only [comm]
  noncomm_ring

/-- Occupation of the first CAR mode. -/
def number1 : M4R := a1Dag * a1

/-- Occupation of the second CAR mode. -/
def number2 : M4R := a2Dag * a2

/-- Centered total occupation, with spectrum `-1,0,0,1`. -/
def gradingOperator : M4R :=
  number1 + number2 - 1

/-- Pair creation and annihilation extremes. -/
def pairCreation : M4R := a1Dag * a2Dag

def pairAnnihilation : M4R := a2 * a1

/-- Explicit grading matrix. -/
theorem gradingOperator_eq_diagonal :
    gradingOperator =
      !![-1, 0, 0, 0;
          0, 0, 0, 0;
          0, 0, 0, 0;
          0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gradingOperator, number1, number2, a1, a1Dag, a2, a2Dag,
      Matrix.mul_apply, Fin.sum_univ_four]

/-- Adjoint eigenspace predicate for the integer grading. -/
def HasGrade (k : ℤ) (X : M4R) : Prop :=
  comm gradingOperator X = (k : ℝ) • X

/-- Scalar compatibility of the commutator. -/
theorem comm_smul_left (c : ℝ) (X Y : M4R) :
    comm (c • X) Y = c • comm X Y := by
  simp [comm, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- Scalar compatibility of the commutator. -/
theorem comm_smul_right (c : ℝ) (X Y : M4R) :
    comm X (c • Y) = c • comm X Y := by
  simp [comm, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- Brackets add grades. -/
theorem comm_hasGrade
    {k l : ℤ} {X Y : M4R}
    (hX : HasGrade k X) (hY : HasGrade l Y) :
    HasGrade (k + l) (comm X Y) := by
  unfold HasGrade at hX hY ⊢
  rw [comm_derivation, hX, hY,
    comm_smul_left, comm_smul_right, ← add_smul]
  simp only [Int.cast_add]

/-- Grade `+1` creation operators. -/
theorem a1Dag_grade : HasGrade 1 a1Dag := by
  unfold HasGrade
  rw [gradingOperator_eq_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [comm, a1Dag,
      Matrix.mul_apply, Fin.sum_univ_four]

theorem a2Dag_grade : HasGrade 1 a2Dag := by
  unfold HasGrade
  rw [gradingOperator_eq_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [comm, a2Dag,
      Matrix.mul_apply, Fin.sum_univ_four]

/-- Grade `-1` annihilation operators. -/
theorem a1_grade : HasGrade (-1) a1 := by
  unfold HasGrade
  rw [gradingOperator_eq_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [comm, a1,
      Matrix.mul_apply, Fin.sum_univ_four]

theorem a2_grade : HasGrade (-1) a2 := by
  unfold HasGrade
  rw [gradingOperator_eq_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [comm, a2,
      Matrix.mul_apply, Fin.sum_univ_four]

private theorem hasGrade_mul
    {k l : ℤ} {X Y : M4R} (hX : HasGrade k X) (hY : HasGrade l Y) :
    HasGrade (k + l) (X * Y) := by
  unfold HasGrade at hX hY ⊢
  calc
    _ = comm gradingOperator X * Y + X * comm gradingOperator Y := by
      unfold comm
      noncomm_ring
    _ = (k : ℝ) • (X * Y) + (l : ℝ) • (X * Y) := by
      rw [hX, hY, smul_mul_assoc, mul_smul_comm]
    _ = _ := by rw [← add_smul, Int.cast_add]

/-- Extreme pair operators have grades `±2`. -/
theorem pairCreation_grade : HasGrade 2 pairCreation :=
  hasGrade_mul a1Dag_grade a2Dag_grade

theorem pairAnnihilation_grade : HasGrade (-2) pairAnnihilation :=
  hasGrade_mul a2_grade a1_grade

theorem grading_pairCreation :
    comm gradingOperator pairCreation = (2 : ℝ) • pairCreation :=
  pairCreation_grade

theorem grading_pairAnnihilation :
    comm gradingOperator pairAnnihilation = (-2 : ℝ) • pairAnnihilation :=
  by simpa [HasGrade] using pairAnnihilation_grade

/-- Same-sign odd brackets generate the extreme pair lanes. -/
theorem creation_bracket_generates_pair :
    comm a1Dag a2Dag = (2 : ℝ) • pairCreation := by
  have h := eq_neg_of_add_eq_zero_right cross_creation_anticommute
  unfold comm pairCreation
  rw [h, sub_neg_eq_add, two_smul]

theorem annihilation_bracket_generates_pair :
    comm a1 a2 = (-2 : ℝ) • pairAnnihilation := by
  have h := eq_neg_of_add_eq_zero_left cross_annihilate_anticommute
  unfold comm pairAnnihilation
  rw [h, neg_smul, two_smul]
  abel

private theorem comm_product_eq_anticommutators (X Y Z : M4R) :
    comm (X * Y) Z = X * (Y * Z + Z * Y) - (Z * X + X * Z) * Y := by
  unfold comm
  noncomm_ring

/-- Extreme action closes on the adjacent odd lanes. -/
theorem pairCreation_comm_a1 :
    comm pairCreation a1 = -a2Dag := by
  rw [pairCreation, comm_product_eq_anticommutators, cross_mixed_anticommute_rev,
    mode1_car_identity]
  simp

private theorem cross_a1Dag_a2 :
    a1Dag * a2 + a2 * a1Dag = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [a1Dag, a2, Matrix.mul_apply, Fin.sum_univ_four]

theorem pairCreation_comm_a2 :
    comm pairCreation a2 = a1Dag := by
  have hLocal : a2Dag * a2 + a2 * a2Dag = (1 : M4R) := by
    simpa only [add_comm] using mode2_car_identity
  have hCross : a2 * a1Dag + a1Dag * a2 = 0 := by
    simpa only [add_comm] using cross_a1Dag_a2
  rw [pairCreation, comm_product_eq_anticommutators, hLocal, hCross]
  simp

theorem pairAnnihilation_comm_a1Dag :
    comm pairAnnihilation a1Dag = a2 := by
  rw [pairAnnihilation, comm_product_eq_anticommutators, mode1_car_identity,
    cross_a1Dag_a2]
  simp

theorem pairAnnihilation_comm_a2Dag :
    comm pairAnnihilation a2Dag = -a1 := by
  have hLocal : a2Dag * a2 + a2 * a2Dag = (1 : M4R) := by
    simpa only [add_comm] using mode2_car_identity
  rw [pairAnnihilation, comm_product_eq_anticommutators, cross_mixed_anticommute, hLocal]
  simp

/-- The extreme operators and the grading operator form an `sl₂` triple. -/
theorem pair_extreme_bracket :
    comm pairCreation pairAnnihilation = gradingOperator := by
  calc
    _ = comm pairCreation a2 * a1 + a2 * comm pairCreation a1 := by
      unfold comm pairAnnihilation
      noncomm_ring
    _ = gradingOperator := by
      rw [pairCreation_comm_a2, pairCreation_comm_a1, mul_neg,
        eq_sub_of_add_eq mode2_car_identity]
      unfold gradingOperator number1 number2
      abel

/-- Mixed odd brackets lie in the zero-grade eigenspace by the general grade
addition theorem. -/
theorem mixed_a1_a1Dag_grade_zero :
    HasGrade 0 (comm a1 a1Dag) := by
  simpa using comm_hasGrade a1_grade a1Dag_grade

theorem mixed_a1_a2Dag_grade_zero :
    HasGrade 0 (comm a1 a2Dag) := by
  simpa using comm_hasGrade a1_grade a2Dag_grade

theorem mixed_a2_a1Dag_grade_zero :
    HasGrade 0 (comm a2 a1Dag) := by
  simpa using comm_hasGrade a2_grade a1Dag_grade

theorem mixed_a2_a2Dag_grade_zero :
    HasGrade 0 (comm a2 a2Dag) := by
  simpa using comm_hasGrade a2_grade a2Dag_grade

/-- The concrete five-grade relation packet has global Jacobi because it lives
inside an associative matrix algebra. -/
theorem concrete_nuclear_five_grade_packet (X Y Z : M4R) :
    comm X (comm Y Z) + comm Y (comm Z X) + comm Z (comm X Y) = 0 ∧
      HasGrade 2 pairCreation ∧
      HasGrade 1 a1Dag ∧
      HasGrade 1 a2Dag ∧
      HasGrade 0 (comm a1 a1Dag) ∧
      HasGrade (-1) a1 ∧
      HasGrade (-1) a2 ∧
      HasGrade (-2) pairAnnihilation ∧
      comm pairCreation pairAnnihilation = gradingOperator := by
  exact ⟨comm_jacobi X Y Z,
    pairCreation_grade, a1Dag_grade, a2Dag_grade,
    mixed_a1_a1Dag_grade_zero,
    a1_grade, a2_grade, pairAnnihilation_grade,
    pair_extreme_bracket⟩

/-- The grade `+2` monopole pair is the obstruction to commuting the two
grade `+1` creation operators: CAR anticommutativity makes their commutator
exactly twice the pair creation. -/
theorem pairCreation_from_noncommutativity :
    comm a1Dag a2Dag = (2 : ℝ) • pairCreation := by
  unfold comm pairCreation
  have hrev : a2Dag * a1Dag = -(a1Dag * a2Dag) := by
    rw [← add_eq_zero_iff_eq_neg]
    simpa [add_comm] using cross_creation_anticommute
  rw [hrev, sub_neg_eq_add, two_smul]

/-- The dual grade `-2` pair annihilation emerges from the same obstruction
on the annihilation operators. -/
theorem pairAnnihilation_from_noncommutativity :
    comm a2 a1 = (2 : ℝ) • pairAnnihilation := by
  unfold comm pairAnnihilation
  have hrev : a1 * a2 = -(a2 * a1) := by
    rw [← add_eq_zero_iff_eq_neg]
    exact cross_annihilate_anticommute
  rw [hrev, sub_neg_eq_add, two_smul]

/-- The grade `+2` label is inherited by the commutator itself, not only by
the pair operator: noncommutativity produces the next grade. -/
theorem grade_two_commutator_from_grade_one :
    HasGrade 2 (comm a1Dag a2Dag) := by
  rw [pairCreation_from_noncommutativity]
  unfold HasGrade at *
  rw [comm_smul_right, pairCreation_grade]
  simp

/-- The grade `-2` label is inherited by the dual obstruction. -/
theorem grade_neg_two_commutator_from_grade_neg_one :
    HasGrade (-2) (comm a2 a1) := by
  rw [pairAnnihilation_from_noncommutativity]
  unfold HasGrade at *
  rw [comm_smul_right, pairAnnihilation_grade]
  simp

end InfoGeometry.Physics.NuclearTwoModeFiveGradeLieModel

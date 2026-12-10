/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import Mathlib.Algebra.Lie.OfAssociative
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Physics.NuclearTwoModeFiveGradeSubmodules
import InfoGeometry.Physics.NuclearFiveGradeCommonCarrierLieHom
import InfoGeometry.Physics.NuclearPairCAR

/-!
# Degree-zero `sl₂` inside the concrete nuclear five-grading

The two CAR modes carry an internal number-preserving `sl₂` action.  Its
raising and lowering currents exchange the two one-particle modes, while the
Cartan element is their occupation difference.  All three operators belong to
the zero lane of the total-occupation five-grading.

This is a mathematical degree-zero symmetry and selection-rule packet.  A
physical interpretation as spin, isospin, or another doublet action requires
a separately supplied identification of the two modes.
-/

noncomputable section

namespace InfoGeometry.Physics.NuclearFiveGradeDegreeZeroSL2

open Matrix
open InfoGeometry.Canonical.SplitCliffordTwoModeCAR
open InfoGeometry.Physics.NuclearTwoModeFiveGradeLieModel
open InfoGeometry.Physics.NuclearTwoModeFiveGradeSubmodules
open InfoGeometry.Physics.NuclearFiveGradeCommonCarrierRepresentation
open InfoGeometry.Physics.NuclearFiveGradeCommonCarrierLieHom
open InfoGeometry.Physics.NuclearQuasiparticleCAR (QuasiparticleCAR)
local notation "M4R" => InfoGeometry.Physics.NuclearTwoModeFiveGradeLieModel.M4R

local instance : LieRing M4R := LieRing.ofAssociativeRing
local instance : LieRing Operator := LieRing.ofAssociativeRing

/-- Number-preserving raising current from mode two to mode one. -/
def degreeZeroRaise : InfoGeometry.Physics.NuclearTwoModeFiveGradeLieModel.M4R :=
  a1Dag * a2

/-- Number-preserving lowering current from mode one to mode two. -/
def degreeZeroLower : InfoGeometry.Physics.NuclearTwoModeFiveGradeLieModel.M4R :=
  a2Dag * a1

/-- Occupation-difference Cartan element. -/
def degreeZeroCartan : InfoGeometry.Physics.NuclearTwoModeFiveGradeLieModel.M4R :=
  number1 - number2

private def realTwoModeCAR : QuasiparticleCAR (Fin 2) M4R where
  a := ![a1, a2]
  adag := ![a1Dag, a2Dag]
  anticomm_a_a := by
    intro i j
    fin_cases i <;> fin_cases j
    · simp [mode1_square_zero]
    · simpa using cross_annihilate_anticommute
    · simpa [add_comm] using cross_annihilate_anticommute
    · simp [mode2_square_zero]
  anticomm_adag_adag := by
    intro i j
    fin_cases i <;> fin_cases j
    · simp [mode1Dag_square_zero]
    · simpa using cross_creation_anticommute
    · simpa [add_comm] using cross_creation_anticommute
    · simp [mode2Dag_square_zero]
  anticomm_a_adag := by
    intro i j
    fin_cases i <;> fin_cases j
    · simpa using mode1_car_identity
    · simpa using cross_mixed_anticommute
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [a1Dag, a2, Matrix.mul_apply, Fin.sum_univ_four]
    · simpa using mode2_car_identity

private theorem scattering_grade_zero (i j : Fin 2) :
    HasGrade 0 (realTwoModeCAR.scatteringOp i j) := by
  change QuasiparticleCAR.comm
      (realTwoModeCAR.scatteringOp 0 0 + realTwoModeCAR.scatteringOp 1 1 - 1)
      (realTwoModeCAR.scatteringOp i j) = ((0 : ℤ) : ℝ) • _
  calc
    _ = QuasiparticleCAR.comm (realTwoModeCAR.scatteringOp 0 0)
          (realTwoModeCAR.scatteringOp i j) +
        QuasiparticleCAR.comm (realTwoModeCAR.scatteringOp 1 1)
          (realTwoModeCAR.scatteringOp i j) := by
      unfold QuasiparticleCAR.comm
      noncomm_ring
    _ = _ := by
      simp only [realTwoModeCAR.comm_scatteringOp_scatteringOp, Int.cast_zero, zero_smul]
      fin_cases i <;> fin_cases j <;>
        simp [Ne.symm Fin.zero_ne_one]

/-- The degree-zero triple is explicitly contained in the zero lane. -/
theorem degreeZeroRaise_grade : HasGrade 0 degreeZeroRaise :=
  scattering_grade_zero 0 1

theorem degreeZeroLower_grade : HasGrade 0 degreeZeroLower :=
  scattering_grade_zero 1 0

theorem degreeZeroCartan_grade : HasGrade 0 degreeZeroCartan := by
  change realTwoModeCAR.scatteringOp 0 0 - realTwoModeCAR.scatteringOp 1 1 ∈ gradeSpace 0
  exact (gradeSpace 0).sub_mem (scattering_grade_zero 0 0) (scattering_grade_zero 1 1)

private theorem comm_degreeZeroCartan_eq_sub (X : M4R) :
    NuclearTwoModeFiveGradeLieModel.comm degreeZeroCartan X =
      QuasiparticleCAR.comm (realTwoModeCAR.scatteringOp 0 0) X -
        QuasiparticleCAR.comm (realTwoModeCAR.scatteringOp 1 1) X := by
  change QuasiparticleCAR.comm
      (realTwoModeCAR.scatteringOp 0 0 - realTwoModeCAR.scatteringOp 1 1) X = _
  unfold QuasiparticleCAR.comm
  noncomm_ring

/-- Exact `sl₂` bracket relations. -/
theorem degreeZeroCartan_comm_raise :
    NuclearTwoModeFiveGradeLieModel.comm degreeZeroCartan degreeZeroRaise =
      (2 : ℝ) • degreeZeroRaise := by
  rw [comm_degreeZeroCartan_eq_sub]
  change QuasiparticleCAR.comm (realTwoModeCAR.scatteringOp 0 0)
      (realTwoModeCAR.scatteringOp 0 1) -
    QuasiparticleCAR.comm (realTwoModeCAR.scatteringOp 1 1)
      (realTwoModeCAR.scatteringOp 0 1) = (2 : ℝ) • realTwoModeCAR.scatteringOp 0 1
  rw [realTwoModeCAR.comm_scatteringOp_scatteringOp,
    realTwoModeCAR.comm_scatteringOp_scatteringOp]
  simp [Ne.symm Fin.zero_ne_one, two_smul]

theorem degreeZeroCartan_comm_lower :
    NuclearTwoModeFiveGradeLieModel.comm degreeZeroCartan degreeZeroLower =
      (-2 : ℝ) • degreeZeroLower := by
  rw [comm_degreeZeroCartan_eq_sub]
  change QuasiparticleCAR.comm (realTwoModeCAR.scatteringOp 0 0)
      (realTwoModeCAR.scatteringOp 1 0) -
    QuasiparticleCAR.comm (realTwoModeCAR.scatteringOp 1 1)
      (realTwoModeCAR.scatteringOp 1 0) = (-2 : ℝ) • realTwoModeCAR.scatteringOp 1 0
  rw [realTwoModeCAR.comm_scatteringOp_scatteringOp,
    realTwoModeCAR.comm_scatteringOp_scatteringOp]
  simp [Ne.symm Fin.zero_ne_one, neg_smul, two_smul]
  abel

theorem degreeZero_raise_comm_lower :
    NuclearTwoModeFiveGradeLieModel.comm degreeZeroRaise degreeZeroLower = degreeZeroCartan := by
  change QuasiparticleCAR.comm (realTwoModeCAR.scatteringOp 0 1)
      (realTwoModeCAR.scatteringOp 1 0) =
    realTwoModeCAR.scatteringOp 0 0 - realTwoModeCAR.scatteringOp 1 1
  simp [realTwoModeCAR.comm_scatteringOp_scatteringOp]

private theorem scattering_comm_creation (i j k : Fin 2) :
    QuasiparticleCAR.comm (realTwoModeCAR.scatteringOp i j) (realTwoModeCAR.adag k) =
      if j = k then realTwoModeCAR.adag i else 0 := by
  calc
    _ = realTwoModeCAR.adag i *
          (realTwoModeCAR.a j * realTwoModeCAR.adag k +
            realTwoModeCAR.adag k * realTwoModeCAR.a j) -
        (realTwoModeCAR.adag k * realTwoModeCAR.adag i +
          realTwoModeCAR.adag i * realTwoModeCAR.adag k) * realTwoModeCAR.a j := by
      unfold QuasiparticleCAR.scatteringOp QuasiparticleCAR.comm
      noncomm_ring
    _ = _ := by
      rw [realTwoModeCAR.anticomm_a_adag, realTwoModeCAR.anticomm_adag_adag]
      split_ifs <;> simp

/-- Cartan weights of the one-particle creation doublet. -/
theorem degreeZeroCartan_comm_a1Dag :
    NuclearTwoModeFiveGradeLieModel.comm degreeZeroCartan a1Dag = a1Dag := by
  rw [comm_degreeZeroCartan_eq_sub]
  change QuasiparticleCAR.comm (realTwoModeCAR.scatteringOp 0 0) (realTwoModeCAR.adag 0) -
    QuasiparticleCAR.comm (realTwoModeCAR.scatteringOp 1 1) (realTwoModeCAR.adag 0) =
      realTwoModeCAR.adag 0
  rw [scattering_comm_creation, scattering_comm_creation]
  simp [Ne.symm Fin.zero_ne_one]

theorem degreeZeroCartan_comm_a2Dag :
    NuclearTwoModeFiveGradeLieModel.comm degreeZeroCartan a2Dag = -a2Dag := by
  rw [comm_degreeZeroCartan_eq_sub]
  change QuasiparticleCAR.comm (realTwoModeCAR.scatteringOp 0 0) (realTwoModeCAR.adag 1) -
    QuasiparticleCAR.comm (realTwoModeCAR.scatteringOp 1 1) (realTwoModeCAR.adag 1) =
      -realTwoModeCAR.adag 1
  rw [scattering_comm_creation, scattering_comm_creation]
  simp

/-- Raising/lowering selection rules on the creation doublet. -/
theorem degreeZeroRaise_comm_a2Dag :
    NuclearTwoModeFiveGradeLieModel.comm degreeZeroRaise a2Dag = a1Dag := by
  change QuasiparticleCAR.comm (realTwoModeCAR.scatteringOp 0 1) (realTwoModeCAR.adag 1) =
    realTwoModeCAR.adag 0
  simp [scattering_comm_creation]

theorem degreeZeroRaise_comm_a1Dag :
    NuclearTwoModeFiveGradeLieModel.comm degreeZeroRaise a1Dag = 0 := by
  change QuasiparticleCAR.comm (realTwoModeCAR.scatteringOp 0 1) (realTwoModeCAR.adag 0) = 0
  simp [scattering_comm_creation, Ne.symm Fin.zero_ne_one]

theorem degreeZeroLower_comm_a1Dag :
    NuclearTwoModeFiveGradeLieModel.comm degreeZeroLower a1Dag = a2Dag := by
  change QuasiparticleCAR.comm (realTwoModeCAR.scatteringOp 1 0) (realTwoModeCAR.adag 0) =
    realTwoModeCAR.adag 1
  simp [scattering_comm_creation]

theorem degreeZeroLower_comm_a2Dag :
    NuclearTwoModeFiveGradeLieModel.comm degreeZeroLower a2Dag = 0 := by
  change QuasiparticleCAR.comm (realTwoModeCAR.scatteringOp 1 0) (realTwoModeCAR.adag 1) = 0
  simp [scattering_comm_creation]

/-- The common-carrier Lie representation preserves this degree-zero `sl₂`
triple and its brackets. -/
theorem represented_degreeZero_sl2_packet :
    RepresentedHasGrade 0 (representation degreeZeroRaise) ∧
      RepresentedHasGrade 0 (representation degreeZeroLower) ∧
      RepresentedHasGrade 0 (representation degreeZeroCartan) ∧
      ⁅commonRepresentationLieHom degreeZeroCartan,
          commonRepresentationLieHom degreeZeroRaise⁆ =
        (2 : ℝ) • commonRepresentationLieHom degreeZeroRaise ∧
      ⁅commonRepresentationLieHom degreeZeroRaise,
          commonRepresentationLieHom degreeZeroLower⁆ =
        commonRepresentationLieHom degreeZeroCartan := by
  refine ⟨representation_preserves_grade degreeZeroRaise_grade,
    representation_preserves_grade degreeZeroLower_grade,
    representation_preserves_grade degreeZeroCartan_grade, ?_, ?_⟩
  · calc
      ⁅commonRepresentationLieHom degreeZeroCartan,
          commonRepresentationLieHom degreeZeroRaise⁆ =
          commonRepresentationLieHom (NuclearTwoModeFiveGradeLieModel.comm
            degreeZeroCartan degreeZeroRaise) :=
        (commonRepresentationLieHom.map_lie _ _).symm
      _ = commonRepresentationLieHom ((2 : ℝ) • degreeZeroRaise) := by
        rw [degreeZeroCartan_comm_raise]
      _ = (2 : ℝ) • commonRepresentationLieHom degreeZeroRaise :=
        map_smul commonRepresentationLieHom _ _
  · calc
      ⁅commonRepresentationLieHom degreeZeroRaise,
          commonRepresentationLieHom degreeZeroLower⁆ =
          commonRepresentationLieHom (NuclearTwoModeFiveGradeLieModel.comm
            degreeZeroRaise degreeZeroLower) :=
        (commonRepresentationLieHom.map_lie _ _).symm
      _ = commonRepresentationLieHom degreeZeroCartan := by
        rw [degreeZero_raise_comm_lower]

/-- Complete degree-zero symmetry and selection-rule packet. -/
theorem degree_zero_sl2_selection_packet :
    HasGrade 0 degreeZeroRaise ∧
      HasGrade 0 degreeZeroLower ∧
      HasGrade 0 degreeZeroCartan ∧
      NuclearTwoModeFiveGradeLieModel.comm degreeZeroCartan degreeZeroRaise =
        (2 : ℝ) • degreeZeroRaise ∧
      NuclearTwoModeFiveGradeLieModel.comm degreeZeroCartan degreeZeroLower =
        (-2 : ℝ) • degreeZeroLower ∧
      NuclearTwoModeFiveGradeLieModel.comm degreeZeroRaise degreeZeroLower = degreeZeroCartan ∧
      NuclearTwoModeFiveGradeLieModel.comm degreeZeroCartan a1Dag = a1Dag ∧
      NuclearTwoModeFiveGradeLieModel.comm degreeZeroCartan a2Dag = -a2Dag ∧
      NuclearTwoModeFiveGradeLieModel.comm degreeZeroRaise a2Dag = a1Dag ∧
      NuclearTwoModeFiveGradeLieModel.comm degreeZeroLower a1Dag = a2Dag := by
  exact ⟨degreeZeroRaise_grade, degreeZeroLower_grade,
    degreeZeroCartan_grade, degreeZeroCartan_comm_raise,
    degreeZeroCartan_comm_lower, degreeZero_raise_comm_lower,
    degreeZeroCartan_comm_a1Dag, degreeZeroCartan_comm_a2Dag,
    degreeZeroRaise_comm_a2Dag, degreeZeroLower_comm_a1Dag⟩

end InfoGeometry.Physics.NuclearFiveGradeDegreeZeroSL2

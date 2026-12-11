/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import Mathlib.Algebra.Lie.OfAssociative
import InfoGeometry.Algebra.Sp4ContactGrading
import InfoGeometry.Physics.NuclearFiveGradeGeneratorRepresentation
set_option autoImplicit false

/-!
# Canonical identification of the two-mode CAR algebra with contact `sp(4, ℝ)`

The CAR Lie subalgebra and `InfoGeometry.Algebra.Sp4Contact.Sp` use symplectic
forms related by an explicit diagonal basis change.  This file proves the
resulting Lie-algebra equivalence and records the grading-element sign.  The
identified algebra is ordinary `sp(4, ℝ)`, not a Lie superalgebra.
-/

noncomputable section

namespace InfoGeometry.Physics.NuclearTwoModeCanonicalSp4Bridge

open Matrix
open InfoGeometry.Algebra.Sp4Contact
open InfoGeometry.Canonical.SplitCliffordTwoModeCAR
open InfoGeometry.Physics.NuclearTwoModeFiveGradeLieModel
open InfoGeometry.Physics.NuclearFiveGradeGeneratorRepresentation

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

local notation "M4R" => NuclearTwoModeFiveGradeLieModel.M4R
local notation "NuclearSp4" => NuclearFiveGradeGeneratorRepresentation.carLieSubalgebra
local notation "CanonicalSp4" => InfoGeometry.Algebra.Sp4Contact.Sp

/-- Diagonal basis change relating the two matrix representatives. -/
def contactBasisChange : M4R :=
  !![(1 : ℝ), 0, 0, 0;
     0, 1, 0, 0;
     0, 0, -1, 0;
     0, 0, 0, 1]

theorem contactBasisChange_transpose : contactBasisChangeᵀ = contactBasisChange := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [contactBasisChange]

theorem contactBasisChange_sq : contactBasisChange * contactBasisChange = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [contactBasisChange, Matrix.mul_apply, Fin.sum_univ_four]

theorem canonicalOmega_eq_basis_change :
    InfoGeometry.Algebra.Sp4Contact.omega =
      contactBasisChange * NuclearFiveGradeGeneratorRepresentation.symplecticOmega4 *
        contactBasisChange := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [InfoGeometry.Algebra.Sp4Contact.omega,
      NuclearFiveGradeGeneratorRepresentation.symplecticOmega4,
      contactBasisChange, Matrix.mul_apply, Fin.sum_univ_four]

theorem nuclearOmega_eq_basis_change :
    NuclearFiveGradeGeneratorRepresentation.symplecticOmega4 =
      contactBasisChange * InfoGeometry.Algebra.Sp4Contact.omega * contactBasisChange := by
  rw [canonicalOmega_eq_basis_change]
  calc
    NuclearFiveGradeGeneratorRepresentation.symplecticOmega4 =
        contactBasisChange * contactBasisChange *
          NuclearFiveGradeGeneratorRepresentation.symplecticOmega4 *
          (contactBasisChange * contactBasisChange) := by
            rw [contactBasisChange_sq]
            noncomm_ring
    _ = contactBasisChange *
          (contactBasisChange * NuclearFiveGradeGeneratorRepresentation.symplecticOmega4 *
            contactBasisChange) * contactBasisChange := by noncomm_ring

theorem matrixIdentification_mul (X Y : M4R) :
    (contactBasisChange * X * contactBasisChange) *
        (contactBasisChange * Y * contactBasisChange) =
      contactBasisChange * (X * Y) * contactBasisChange := by
  calc
    (contactBasisChange * X * contactBasisChange) *
        (contactBasisChange * Y * contactBasisChange) =
      contactBasisChange * X * (contactBasisChange * contactBasisChange) * Y *
        contactBasisChange := by noncomm_ring
    _ = contactBasisChange * (X * Y) * contactBasisChange := by
      rw [contactBasisChange_sq]
      noncomm_ring

/-- Conjugation by the basis-change matrix. -/
def matrixIdentification (X : M4R) : M4R :=
  contactBasisChange * X * contactBasisChange

theorem matrixIdentification_involutive (X : M4R) :
    matrixIdentification (matrixIdentification X) = X := by
  calc
    matrixIdentification (matrixIdentification X) =
        (contactBasisChange * contactBasisChange) * X *
          (contactBasisChange * contactBasisChange) := by
            simp only [matrixIdentification]
            noncomm_ring
    _ = X := by rw [contactBasisChange_sq]; simp

theorem matrixIdentification_add (X Y : M4R) :
    matrixIdentification (X + Y) = matrixIdentification X + matrixIdentification Y := by
  simp [matrixIdentification, mul_add, add_mul]

theorem matrixIdentification_smul (r : ℝ) (X : M4R) :
    matrixIdentification (r • X) = r • matrixIdentification X := by
  simp [matrixIdentification, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

theorem matrixIdentification_lie (X Y : M4R) :
    matrixIdentification (X * Y - Y * X) =
      matrixIdentification X * matrixIdentification Y -
        matrixIdentification Y * matrixIdentification X := by
  simp only [matrixIdentification, Matrix.mul_sub, sub_mul]
  rw [matrixIdentification_mul, matrixIdentification_mul]

private theorem matrixIdentification_preserves_sp4 (X : NuclearSp4) :
    matrixIdentification X.1 ∈ InfoGeometry.Algebra.Sp4Contact.algebra := by
  rw [InfoGeometry.Algebra.Sp4Contact.mem_algebra_iff]
  have hX0 : NuclearFiveGradeGeneratorRepresentation.symplecticOmega4 * X.1 +
      X.1ᵀ * NuclearFiveGradeGeneratorRepresentation.symplecticOmega4 = 0 := X.2
  have hX : X.1ᵀ * NuclearFiveGradeGeneratorRepresentation.symplecticOmega4 +
      NuclearFiveGradeGeneratorRepresentation.symplecticOmega4 * X.1 = 0 := by
    rw [add_comm]
    exact hX0
  calc
    (matrixIdentification X.1)ᵀ * InfoGeometry.Algebra.Sp4Contact.omega +
        InfoGeometry.Algebra.Sp4Contact.omega * matrixIdentification X.1 =
      matrixIdentification (X.1ᵀ * NuclearFiveGradeGeneratorRepresentation.symplecticOmega4) +
        matrixIdentification (NuclearFiveGradeGeneratorRepresentation.symplecticOmega4 * X.1) := by
          simp only [matrixIdentification, Matrix.transpose_mul,
            contactBasisChange_transpose]
          rw [← mul_assoc contactBasisChange X.1ᵀ contactBasisChange]
          rw [canonicalOmega_eq_basis_change,
            ← matrixIdentification_mul, ← matrixIdentification_mul]
    _ = 0 := by rw [← matrixIdentification_add, hX]; simp [matrixIdentification]

private theorem matrixIdentification_preserves_nuclear (X : CanonicalSp4) :
    matrixIdentification X.1 ∈ NuclearSp4 := by
  change NuclearFiveGradeGeneratorRepresentation.symplecticOmega4 *
      matrixIdentification X.1 + (matrixIdentification X.1)ᵀ *
        NuclearFiveGradeGeneratorRepresentation.symplecticOmega4 = 0
  have hX : (X : M4R)ᵀ * InfoGeometry.Algebra.Sp4Contact.omega +
      InfoGeometry.Algebra.Sp4Contact.omega * (X : M4R) = 0 :=
    (InfoGeometry.Algebra.Sp4Contact.mem_algebra_iff (X : M4R)).mp X.property
  calc
    NuclearFiveGradeGeneratorRepresentation.symplecticOmega4 * matrixIdentification X.1 +
        (matrixIdentification X.1)ᵀ *
          NuclearFiveGradeGeneratorRepresentation.symplecticOmega4 =
      matrixIdentification (InfoGeometry.Algebra.Sp4Contact.omega * X.1) +
        matrixIdentification (X.1ᵀ * InfoGeometry.Algebra.Sp4Contact.omega) := by
          simp only [matrixIdentification, Matrix.transpose_mul,
            contactBasisChange_transpose]
          rw [← mul_assoc contactBasisChange X.1ᵀ contactBasisChange]
          rw [nuclearOmega_eq_basis_change,
            ← matrixIdentification_mul, ← matrixIdentification_mul]
    _ = 0 := by
      rw [← matrixIdentification_add, add_comm, hX]
      simp [matrixIdentification]

/-- Explicit linear map induced by the matrix identification. -/
def nuclearToCanonicalLinear : NuclearSp4 →ₗ[ℝ] CanonicalSp4 where
  toFun X := ⟨matrixIdentification X.1, matrixIdentification_preserves_sp4 X⟩
  map_add' X Y := by
    apply Subtype.ext
    exact matrixIdentification_add X.1 Y.1
  map_smul' r X := by
    apply Subtype.ext
    exact matrixIdentification_smul r X.1

/-- The canonical symplectic carrier maps back to the CAR symplectic carrier. -/
def canonicalToNuclearLinear : CanonicalSp4 →ₗ[ℝ] NuclearSp4 where
  toFun X := ⟨matrixIdentification X.1, matrixIdentification_preserves_nuclear X⟩
  map_add' X Y := by
    apply Subtype.ext
    exact matrixIdentification_add X.1 Y.1
  map_smul' r X := by
    apply Subtype.ext
    exact matrixIdentification_smul r X.1

/-- Lie homomorphism from the two-mode CAR carrier to canonical contact `sp(4, ℝ)`. -/
def nuclearToCanonical : NuclearSp4 →ₗ⁅ℝ⁆ CanonicalSp4 where
  toLinearMap := nuclearToCanonicalLinear
  map_lie' {X Y} := by
    apply Subtype.ext
    change matrixIdentification (X.1 * Y.1 - Y.1 * X.1) =
      matrixIdentification X.1 * matrixIdentification Y.1 -
        matrixIdentification Y.1 * matrixIdentification X.1
    exact matrixIdentification_lie X.1 Y.1

theorem nuclearToCanonical_injective : Function.Injective nuclearToCanonical := by
  intro X Y h
  apply Subtype.ext
  have hm := congrArg Subtype.val h
  change matrixIdentification X.1 = matrixIdentification Y.1 at hm
  calc
    X.1 = matrixIdentification (matrixIdentification X.1) :=
      (matrixIdentification_involutive X.1).symm
    _ = matrixIdentification (matrixIdentification Y.1) := by rw [hm]
    _ = Y.1 := matrixIdentification_involutive Y.1

theorem nuclearToCanonical_surjective : Function.Surjective nuclearToCanonical := by
  intro Y
  refine ⟨canonicalToNuclearLinear Y, ?_⟩
  apply Subtype.ext
  change matrixIdentification (matrixIdentification Y.1) = Y.1
  exact matrixIdentification_involutive Y.1

/-- The two concrete carriers are canonically isomorphic as ordinary Lie algebras. -/
def nuclearToCanonicalEquiv : NuclearSp4 ≃ₗ⁅ℝ⁆ CanonicalSp4 :=
  LieEquiv.ofBijective nuclearToCanonical
    ⟨nuclearToCanonical_injective, nuclearToCanonical_surjective⟩

theorem nuclearToCanonicalEquiv_finrank : Module.finrank ℝ NuclearSp4 = 10 := by
  rw [nuclearToCanonicalEquiv.toLinearEquiv.finrank_eq]
  exact InfoGeometry.Algebra.Sp4Contact.finrank_sp

/-- The CAR grading element maps to the negative of the canonical contact
Euler element, so the two grade conventions are opposite. -/
theorem nuclear_grading_maps_to_contact :
    nuclearToCanonicalEquiv
      ⟨NuclearTwoModeFiveGradeLieModel.gradingOperator,
        NuclearFiveGradeGeneratorRepresentation.representM4R_mem_carLieSubalgebra .cartan⟩ =
      -InfoGeometry.Algebra.Sp4Contact.gradingElement := by
  apply Subtype.ext
  ext i j
  change matrixIdentification NuclearTwoModeFiveGradeLieModel.gradingOperator i j =
    -((InfoGeometry.Algebra.Sp4Contact.gradingElement : Mat) i j)
  dsimp [InfoGeometry.Algebra.Sp4Contact.gradingElement,
    InfoGeometry.Algebra.Sp4Contact.generator,
    InfoGeometry.Algebra.Sp4Contact.matrixOfCoordinates]
  fin_cases i <;> fin_cases j <;>
    (simp only [matrixIdentification, contactBasisChange,
      NuclearTwoModeFiveGradeLieModel.gradingOperator,
      NuclearTwoModeFiveGradeLieModel.number1,
      NuclearTwoModeFiveGradeLieModel.number2,
      a1, a2, a1Dag, a2Dag, Matrix.sub_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_four]; norm_num [Pi.single_apply])

end InfoGeometry.Physics.NuclearTwoModeCanonicalSp4Bridge

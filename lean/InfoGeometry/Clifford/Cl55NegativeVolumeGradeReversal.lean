/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.Cl55NegativeFiveCentralPhase
import InfoGeometry.Clifford.Cl55NegativeFiveWittBridge
import InfoGeometry.Clifford.Cl55NativeInternalFiveGrading
set_option autoImplicit false

/-!
# The internal negative volume reverses the native five-grading

Ordinary conjugation by the existing unit `pinToUnits globalSheetPin` sends
each native creation operator to minus the corresponding annihilation
operator, and conversely. Its action on the raw number is `N ↦ 5 - N`;
the actual centered number therefore changes sign. The same concrete
automorphism reverses every native commutator eigenspace and restricts to
the already certified 55-dimensional Lie-generated carrier.

This is the internal Clifford action. Its minus signs on odd generators
distinguish it from the twisted Pin vector action. No scalar complex phase
is identified with the grading element or with a geometric complex map.
-/

noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace InfoGeometry.Clifford.Cl55NegativeVolumeGradeReversal

open scoped BigOperators Matrix
open Clifford55 Cl55GlobalSheetParaMetricBridge ChiralLorentzCARLift
open Cl55NativeInternalFiveGrading Cl55WittCalibratedRepresentation
open Cl55NegativeFiveEmbedding Cl55NegativeFiveCentralPhase Cl55NegativeFiveWittBridge
open InfoGeometry.OperatorAlgebra
open InfoGeometry.Canonical.Cl55WittFullLieClosure
open InfoGeometry.Canonical.Cl55WittInternalFiveGrading
open InfoGeometry.Canonical.Cl55WittCAR

/-- The native negative volume intertwines creation with minus annihilation. -/
theorem R_T_creation55 (i : Fin 5) :
    R_T * creation55 i = -(annihilation55 i * R_T) := by
  have hsheet : globalSheetReflection (nbar_pair i) = n_pair i := by
    simp [globalSheetReflection, nbar_pair, n_pair, e_pos, f_neg]
  simpa only [creation55, annihilation55, hsheet, mul_smul_comm,
    smul_mul_assoc, smul_neg, neg_mul] using
    congrArg (fun z : Cl55 => (1 / 2 : ℝ) • z)
      (R_T_vector_intertwining (nbar_pair i))

/-- The reverse CAR intertwining uses the same native element and sign. -/
theorem R_T_annihilation55 (i : Fin 5) :
    R_T * annihilation55 i = -(creation55 i * R_T) := by
  have hsheet : globalSheetReflection (n_pair i) = nbar_pair i := by
    simp [globalSheetReflection, nbar_pair, n_pair, e_pos, f_neg]
  simpa only [creation55, annihilation55, hsheet, mul_smul_comm,
    smul_mul_assoc, smul_neg, neg_mul] using
    congrArg (fun z : Cl55 => (1 / 2 : ℝ) • z)
      (R_T_vector_intertwining (n_pair i))

private theorem sheetUnit_coe : (pinToUnits globalSheetPin : Cl55) = R_T :=
  globalSheetPin_coe_eq_R_T

private theorem sheetUnit_inv_coe :
    (↑((pinToUnits globalSheetPin)⁻¹) : Cl55) = -R_T := by
  have hR : R_T * (-R_T) = (1 : Cl55) := by
    rw [mul_neg, ← pow_two, R_T_sq]
    simp
  calc
    (↑((pinToUnits globalSheetPin)⁻¹) : Cl55) =
        (↑((pinToUnits globalSheetPin)⁻¹) : Cl55) * 1 := (mul_one _).symm
    _ = (↑((pinToUnits globalSheetPin)⁻¹) : Cl55) * (R_T * (-R_T)) := by rw [hR]
    _ = -R_T := by
      rw [← sheetUnit_coe, ← mul_assoc, Units.inv_mul, one_mul]

/-- The actual existing Clifford unit acts by ordinary inner conjugation. -/
def globalSheetConjugation : Cl55 ≃ₐ[ℝ] Cl55 :=
  { unitConjugationRingEquiv (pinToUnits globalSheetPin) with
    commutes' := by
      intro r
      change unitConjugation (pinToUnits globalSheetPin)
        (algebraMap ℝ Cl55 r) = algebraMap ℝ Cl55 r
      rw [Algebra.algebraMap_eq_smul_one, unitConjugation_smul,
        unitConjugation_one] }

@[simp] theorem globalSheetConjugation_apply (X : Cl55) :
    globalSheetConjugation X = R_T * X * (-R_T) := by
  change (pinToUnits globalSheetPin : Cl55) * X *
    (↑((pinToUnits globalSheetPin)⁻¹) : Cl55) = _
  rw [sheetUnit_coe, sheetUnit_inv_coe]

@[simp] theorem globalSheetConjugation_involutive (X : Cl55) :
    globalSheetConjugation (globalSheetConjugation X) = X := by
  rw [globalSheetConjugation_apply, globalSheetConjugation_apply]
  calc
    R_T * (R_T * X * (-R_T)) * (-R_T) = R_T ^ 2 * X * R_T ^ 2 := by
      noncomm_ring
    _ = X := by simp only [R_T_sq, neg_one_mul, mul_neg_one, neg_neg]

@[simp] theorem globalSheetConjugation_creation55 (i : Fin 5) :
    globalSheetConjugation (creation55 i) = -annihilation55 i := by
  rw [globalSheetConjugation_apply, R_T_creation55]
  calc
    -(annihilation55 i * R_T) * (-R_T) = annihilation55 i * R_T ^ 2 := by
      noncomm_ring
    _ = -annihilation55 i := by rw [R_T_sq, mul_neg_one]

@[simp] theorem globalSheetConjugation_annihilation55 (i : Fin 5) :
    globalSheetConjugation (annihilation55 i) = -creation55 i := by
  rw [globalSheetConjugation_apply, R_T_annihilation55]
  calc
    -(creation55 i * R_T) * (-R_T) = creation55 i * R_T ^ 2 := by
      noncomm_ring
    _ = -creation55 i := by rw [R_T_sq, mul_neg_one]

theorem globalSheetConjugation_occupation (i : Fin 5) :
    globalSheetConjugation (creation55 i * annihilation55 i) =
      1 - creation55 i * annihilation55 i := by
  rw [map_mul, globalSheetConjugation_creation55,
    globalSheetConjugation_annihilation55, neg_mul_neg]
  exact eq_sub_of_add_eq (annihilation55_creation55_anticommutator i)

/-- Signed pair exchange complements the actual five-mode occupation. -/
theorem globalSheetConjugation_numberOperator55 :
    globalSheetConjugation numberOperator55 = 5 - numberOperator55 := by
  simp only [numberOperator55, map_sum, globalSheetConjugation_occupation,
    Finset.sum_sub_distrib]
  norm_num

/-- The ordinary commutator with the same fixed native number changes sign. -/
theorem globalSheetConjugation_number_commutator (X : Cl55) :
    globalSheetConjugation (numberOperator55 * X - X * numberOperator55) =
      -(numberOperator55 * globalSheetConjugation X -
        globalSheetConjugation X * numberOperator55) := by
  rw [map_sub, map_mul, map_mul, globalSheetConjugation_numberOperator55]
  noncomm_ring

/-- The centered native element already calibrated to the matrix number. -/
def centeredNumber55 : Cl55 := numberOperator55 - (5 / 2 : ℝ) • (1 : Cl55)

theorem centeredNumber55_calibration :
    cl55WittRepresentation centeredNumber55 =
      InfoGeometry.Canonical.Cl55WittLieRouting.numberOperator :=
  cl55WittRepresentation_centeredNumber

theorem globalSheetConjugation_centeredNumber55 :
    globalSheetConjugation centeredNumber55 = -centeredNumber55 := by
  simp only [centeredNumber55, map_sub, map_smul, map_one,
    globalSheetConjugation_numberOperator55]
  have hfive : (5 : Cl55) = (5 : ℝ) • (1 : Cl55) := by
    rw [Algebra.smul_def, mul_one]
    exact (map_natCast (algebraMap ℝ Cl55) 5).symm
  rw [hfive]
  module

/-- The concrete internal complex element anticommutes with the centered grader. -/
theorem R_T_anticommutes_centeredNumber55 :
    R_T * centeredNumber55 = -(centeredNumber55 * R_T) := by
  have h := congrArg (fun z : Cl55 => z * R_T)
    globalSheetConjugation_centeredNumber55
  have hR : (-R_T) * R_T = (1 : Cl55) := by
    rw [neg_mul, ← pow_two, R_T_sq]
    simp
  rw [globalSheetConjugation_apply] at h
  simpa only [mul_assoc, hR, mul_one, neg_mul] using h

theorem centeredNumber55_commutator (X : Cl55) :
    centeredNumber55 * X - X * centeredNumber55 =
      numberOperator55 * X - X * numberOperator55 := by
  simp only [centeredNumber55, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one]
  abel

theorem centeredNumber55_gradeSubmodule (k : ℤ) :
    gradeSubmodule centeredNumber55 k = cl55GradeSubmodule k := by
  ext X
  change (centeredNumber55 * X - X * centeredNumber55 = (k : ℝ) • X) ↔
    (numberOperator55 * X - X * numberOperator55 = (k : ℝ) • X)
  rw [centeredNumber55_commutator]

/-- A concrete automorphism reverses the existing native grade submodules. -/
theorem globalSheetConjugation_gradeSubmodule_map (k : ℤ) :
    Submodule.map globalSheetConjugation.toLinearMap (cl55GradeSubmodule k) =
      cl55GradeSubmodule (-k) := by
  rw [← centeredNumber55_gradeSubmodule k, ← centeredNumber55_gradeSubmodule (-k)]
  exact algEquiv_map_gradeSubmodule_neg globalSheetConjugation centeredNumber55 k
    globalSheetConjugation_centeredNumber55

theorem globalSheetConjugation_grade_mem (k : ℤ) {X : Cl55}
    (hX : X ∈ cl55GradeSubmodule k) :
    globalSheetConjugation X ∈ cl55GradeSubmodule (-k) := by
  rw [← globalSheetConjugation_gradeSubmodule_map k]
  exact ⟨X, hX, rfl⟩

theorem globalSheetConjugation_nativeLie_mem {X : Cl55}
    (hX : X ∈ cl55LieGeneratedSubalgebra) :
    globalSheetConjugation X ∈ cl55LieGeneratedSubalgebra := by
  change X ∈ LieSubalgebra.lieSpan ℝ Cl55 cl55LieGenerators at hX
  induction hX using LieSubalgebra.lieSpan_induction with
  | mem X hX =>
      rcases hX with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [globalSheetConjugation_creation55]
        exact cl55LieGeneratedSubalgebra.neg_mem
          (annihilation55_mem_cl55LieGeneratedSubalgebra i)
      · rw [globalSheetConjugation_annihilation55]
        exact cl55LieGeneratedSubalgebra.neg_mem
          (creation55_mem_cl55LieGeneratedSubalgebra i)
  | zero => simp
  | add X Y hX hY ihX ihY =>
      simpa only [map_add] using cl55LieGeneratedSubalgebra.add_mem ihX ihY
  | smul a X hX ihX =>
      simpa only [map_smul] using cl55LieGeneratedSubalgebra.smul_mem a ihX
  | lie X Y hX hY ihX ihY =>
      simpa only [LieRing.of_associative_ring_bracket, map_sub, map_mul] using
        cl55LieGeneratedSubalgebra.lie_mem ihX ihY

theorem globalSheetConjugation_nativeLie_map :
    cl55LieGeneratedSubalgebra.map globalSheetConjugation.toAlgHom.toLieHom =
      cl55LieGeneratedSubalgebra := by
  apply le_antisymm
  · rintro _ ⟨X, hX, rfl⟩
    exact globalSheetConjugation_nativeLie_mem hX
  · intro X hX
    exact ⟨globalSheetConjugation X, globalSheetConjugation_nativeLie_mem hX,
      globalSheetConjugation_involutive X⟩

/-- Restriction to the actual closed native 55-dimensional Lie carrier. -/
def nativeFiveGradeSheetLieEquiv :
    cl55LieGeneratedSubalgebra ≃ₗ⁅ℝ⁆ cl55LieGeneratedSubalgebra :=
  globalSheetConjugation.toLieEquiv.ofSubalgebras _ _ globalSheetConjugation_nativeLie_map

/-- Every component of the owned internal decomposition acquires the opposite
actual commutator eigenweight under this internal Clifford action. -/
theorem native_component_grade_reversal (i : WittLane) (X : internalLane i) :
    globalSheetConjugation (nativeWittFiveGradeEquiv.symm X.1 : Cl55) ∈
      cl55GradeSubmodule (-i.degree) :=
  globalSheetConjugation_grade_mem i.degree (native_component_grade i X)

/-- The same inner automorphism fixes the actual negative Clifford image pointwise. -/
theorem globalSheetConjugation_fixed_negativeFiveRange {X : Cl55}
    (hX : X ∈ negativeFiveCliffordMap.range) : globalSheetConjugation X = X := by
  obtain ⟨Y, rfl⟩ := hX
  change unitConjugation (pinToUnits globalSheetPin) (negativeFiveCliffordMap Y) = _
  apply unitConjugation_fixed_of_commute
  rw [sheetUnit_coe]
  exact (R_T_commutes_negativeFive_image Y).eq

/-- It therefore centralizes the actual fifteen-dimensional compact Lie sector. -/
theorem globalSheetConjugation_fixed_nativeCompact
    (X : nativeCompactNegativeLieSubalgebra) :
    globalSheetConjugation (X : Cl55) = (X : Cl55) :=
  globalSheetConjugation_fixed_negativeFiveRange
    (nativeCompactNegativeLieSubalgebra_le_negativeFiveRange X.property)

/-- On the full native Lie closure, the calibrated internal action is exactly
negative transpose. This identifies the map, without a real-form classification. -/
theorem globalSheetConjugation_calibrated_neg_transpose {X : Cl55}
    (hX : X ∈ cl55LieGeneratedSubalgebra) :
    cl55WittRepresentation (globalSheetConjugation X) =
      -(cl55WittRepresentation X)ᵀ := by
  have ha (i : Fin 5) : (annihilation i)ᵀ = creation i := by
    rw [← creation_transpose i, Matrix.transpose_transpose]
  change X ∈ LieSubalgebra.lieSpan ℝ Cl55 cl55LieGenerators at hX
  induction hX using LieSubalgebra.lieSpan_induction with
  | mem X hX =>
      rcases hX with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp only [globalSheetConjugation_creation55, map_neg,
          cl55WittRepresentation_annihilation55, cl55WittRepresentation_creation55,
          creation_transpose]
      · simp only [globalSheetConjugation_annihilation55, map_neg,
          cl55WittRepresentation_creation55, cl55WittRepresentation_annihilation55, ha]
  | zero => simp
  | add X Y hX hY ihX ihY =>
      simp only [map_add, ihX, ihY, Matrix.transpose_add, neg_add]
  | smul a X hX ihX =>
      simp only [map_smul, ihX, Matrix.transpose_smul, smul_neg]
  | lie X Y hX hY ihX ihY =>
      change cl55WittRepresentation (globalSheetConjugation (X * Y - Y * X)) =
        -(cl55WittRepresentation (X * Y - Y * X))ᵀ
      simp only [map_sub, map_mul, ihX, ihY, Matrix.transpose_sub, Matrix.transpose_mul]
      noncomm_ring

/-- The owned native/matrix five-grade equivalence reads the same restricted action. -/
theorem nativeFiveGradeSheetLieEquiv_matrix (X : cl55LieGeneratedSubalgebra) :
    (nativeWittFiveGradeEquiv (nativeFiveGradeSheetLieEquiv X) :
        InfoGeometry.Clifford.Cl11TensorTower.MatStage 5) =
      -(nativeWittFiveGradeEquiv X :
        InfoGeometry.Clifford.Cl11TensorTower.MatStage 5)ᵀ :=
  globalSheetConjugation_calibrated_neg_transpose X.property

end InfoGeometry.Clifford.Cl55NegativeVolumeGradeReversal

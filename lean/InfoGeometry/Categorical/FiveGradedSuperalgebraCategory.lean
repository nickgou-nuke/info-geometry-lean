/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Algebra.SupergradedBracket

/-!
# Native Mathlib Category of 5-Graded Superalgebras and Universal Complement Map

This module formalizes the abstract 5-grading Peirce structure (`SplitPeirceFrame`),
the ambient three-sector matrix algebra `gl(p₊ | p₀ | p₋)` (`GLThreeSector`), the
native Mathlib `CategoryTheory.Category (FiveGradedObj R)` of 5-graded Lie algebras
and Lie superalgebras, the reduction interface `ThreeSectorRealization`, and the
functorial/universal complement map (`CoreSplitCat R`, `complementFunctor`,
`coreInclusion`, `extractCore`, `dualSwapFunctor`, and
`complement_universal_factorization`).
-/

set_option autoImplicit false

namespace InfoGeometry.Categorical.FiveGradedSuperalgebraCategory

open CategoryTheory
open InfoGeometry.Algebra

universe u uR uA

private lemma nua_map_sub {R : Type uR} [CommRing R] {A B : Type uA} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (φ : A →ₙₐ[R] B) (x y : A) :
    φ (x - y) = φ x - φ y :=
  eq_sub_of_add_eq (by rw [← map_add, sub_add_cancel])

private lemma nua_map_neg {R : Type uR} [CommRing R] {A B : Type uA} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (φ : A →ₙₐ[R] B) (x : A) :
    φ (-x) = -φ x := by
  rw [← zero_sub, nua_map_sub, map_zero, zero_sub]

private lemma nua_map_zsmul {R : Type uR} [CommRing R] {A B : Type uA} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (φ : A →ₙₐ[R] B) (k : ℤ) (x : A) :
    φ (k • x) = k • φ x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_zsmul, one_zsmul, map_add, ih, add_zsmul, one_zsmul]
  | pred n ih =>
    rw [sub_zsmul, one_zsmul, map_add, nua_map_neg, ih, sub_zsmul, one_zsmul]

/-! ## 1. Abstract 5-Graded Split Peirce Frame -/

/-- Orthogonal idempotents `(Pp, Pm)` in an associative ring `A`, inducing the
central projector `P0 = 1 - Pp - Pm`, the 5-grading Cartan operator `Z_grade = Pp - Pm`,
the chiral `ℤ₂` parity involution `Gamma5 = Pp - P0 + Pm`, and the 5 Peirce grade
projections. -/
structure SplitPeirceFrame (A : Type u) [Ring A] where
  Pp : A
  Pm : A
  hpp : Pp * Pp = Pp
  hmm : Pm * Pm = Pm
  hpm : Pp * Pm = 0
  hmp : Pm * Pp = 0

instance {A : Type u} [Ring A] : Inhabited (SplitPeirceFrame A) where
  default :=
    { Pp := 0
      Pm := 0
      hpp := zero_mul 0
      hmm := zero_mul 0
      hpm := zero_mul 0
      hmp := zero_mul 0 }

namespace SplitPeirceFrame

variable {A : Type u} [Ring A] (F : SplitPeirceFrame A)

/-- Central projector `P₀ = 1 - P₊ - P₋`. -/
def P0 : A := 1 - F.Pp - F.Pm

/-- 5-grading Cartan operator `Z_grade = P₊ - P₋`. -/
def Z_grade : A := F.Pp - F.Pm

/-- Chiral `ℤ₂` parity involution `Γ₅ = P₊ - P₀ + P₋`. -/
def Gamma5 : A := F.Pp - F.P0 + F.Pm

/-- Grade `+2` Peirce projection `P₊ X P₋`. -/
def gradeP2 (X : A) : A := F.Pp * X * F.Pm

/-- Grade `+1` Peirce projection `P₊ X P₀ + P₀ X P₋`. -/
def gradeP1 (X : A) : A := F.Pp * X * F.P0 + F.P0 * X * F.Pm

/-- Grade `0` Peirce projection `P₊ X P₊ + P₀ X P₀ + P₋ X P₋`. -/
def grade0 (X : A) : A := F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm

/-- Grade `-1` Peirce projection `P₀ X P₊ + P₋ X P₀`. -/
def gradeM1 (X : A) : A := F.P0 * X * F.Pp + F.Pm * X * F.P0

/-- Grade `-2` Peirce projection `P₋ X P₊`. -/
def gradeM2 (X : A) : A := F.Pm * X * F.Pp

/-! ### Projector and Operator Identities -/

@[simp]
lemma P0_idem : F.P0 * F.P0 = F.P0 := by
  unfold P0
  calc
    (1 - F.Pp - F.Pm) * (1 - F.Pp - F.Pm)
      = 1 - 2 * F.Pp - 2 * F.Pm + F.Pp * F.Pp + F.Pp * F.Pm + F.Pm * F.Pp + F.Pm * F.Pm := by
          noncomm_ring
    _ = 1 - F.Pp - F.Pm := by
          rw [F.hpp, F.hpm, F.hmp, F.hmm]
          noncomm_ring

@[simp]
lemma Pp_P0 : F.Pp * F.P0 = 0 := by
  unfold P0
  calc
    F.Pp * (1 - F.Pp - F.Pm) = F.Pp - F.Pp * F.Pp - F.Pp * F.Pm := by noncomm_ring
    _ = 0 := by rw [F.hpp, F.hpm]; noncomm_ring

@[simp]
lemma P0_Pp : F.P0 * F.Pp = 0 := by
  unfold P0
  calc
    (1 - F.Pp - F.Pm) * F.Pp = F.Pp - F.Pp * F.Pp - F.Pm * F.Pp := by noncomm_ring
    _ = 0 := by rw [F.hpp, F.hmp]; noncomm_ring

@[simp]
lemma Pm_P0 : F.Pm * F.P0 = 0 := by
  unfold P0
  calc
    F.Pm * (1 - F.Pp - F.Pm) = F.Pm - F.Pm * F.Pp - F.Pm * F.Pm := by noncomm_ring
    _ = 0 := by rw [F.hmp, F.hmm]; noncomm_ring

@[simp]
lemma P0_Pm : F.P0 * F.Pm = 0 := by
  unfold P0
  calc
    (1 - F.Pp - F.Pm) * F.Pm = F.Pm - F.Pp * F.Pm - F.Pm * F.Pm := by noncomm_ring
    _ = 0 := by rw [F.hpm, F.hmm]; noncomm_ring

lemma Pp_mul_Pp_mul (X : A) : F.Pp * (F.Pp * X) = F.Pp * X := by
  rw [← mul_assoc, F.hpp]

lemma Pm_mul_Pm_mul (X : A) : F.Pm * (F.Pm * X) = F.Pm * X := by
  rw [← mul_assoc, F.hmm]

lemma P0_mul_P0_mul (X : A) : F.P0 * (F.P0 * X) = F.P0 * X := by
  rw [← mul_assoc, F.P0_idem]

lemma Pp_mul_Pm_mul (X : A) : F.Pp * (F.Pm * X) = 0 := by
  rw [← mul_assoc, F.hpm, zero_mul]

lemma Pm_mul_Pp_mul (X : A) : F.Pm * (F.Pp * X) = 0 := by
  rw [← mul_assoc, F.hmp, zero_mul]

lemma Pp_mul_P0_mul (X : A) : F.Pp * (F.P0 * X) = 0 := by
  rw [← mul_assoc, F.Pp_P0, zero_mul]

lemma P0_mul_Pp_mul (X : A) : F.P0 * (F.Pp * X) = 0 := by
  rw [← mul_assoc, F.P0_Pp, zero_mul]

lemma Pm_mul_P0_mul (X : A) : F.Pm * (F.P0 * X) = 0 := by
  rw [← mul_assoc, F.Pm_P0, zero_mul]

lemma P0_mul_Pm_mul (X : A) : F.P0 * (F.Pm * X) = 0 := by
  rw [← mul_assoc, F.P0_Pm, zero_mul]

theorem partition_of_unity : F.Pp + F.P0 + F.Pm = 1 := by
  unfold P0
  noncomm_ring

theorem Gamma5_eq_one_sub_two_P0 : F.Gamma5 = 1 - 2 * F.P0 := by
  unfold Gamma5 P0
  noncomm_ring

@[simp]
lemma Z_grade_Pp : F.Z_grade * F.Pp = F.Pp := by
  unfold Z_grade
  calc
    (F.Pp - F.Pm) * F.Pp = F.Pp * F.Pp - F.Pm * F.Pp := by noncomm_ring
    _ = F.Pp := by rw [F.hpp, F.hmp, sub_zero]

@[simp]
lemma Pp_Z_grade : F.Pp * F.Z_grade = F.Pp := by
  unfold Z_grade
  calc
    F.Pp * (F.Pp - F.Pm) = F.Pp * F.Pp - F.Pp * F.Pm := by noncomm_ring
    _ = F.Pp := by rw [F.hpp, F.hpm, sub_zero]

@[simp]
lemma Z_grade_Pm : F.Z_grade * F.Pm = -F.Pm := by
  unfold Z_grade
  calc
    (F.Pp - F.Pm) * F.Pm = F.Pp * F.Pm - F.Pm * F.Pm := by noncomm_ring
    _ = -F.Pm := by rw [F.hpm, F.hmm, zero_sub]

@[simp]
lemma Pm_Z_grade : F.Pm * F.Z_grade = -F.Pm := by
  unfold Z_grade
  calc
    F.Pm * (F.Pp - F.Pm) = F.Pm * F.Pp - F.Pm * F.Pm := by noncomm_ring
    _ = -F.Pm := by rw [F.hmp, F.hmm, zero_sub]

@[simp]
lemma Z_grade_P0 : F.Z_grade * F.P0 = 0 := by
  unfold Z_grade
  calc
    (F.Pp - F.Pm) * F.P0 = F.Pp * F.P0 - F.Pm * F.P0 := by noncomm_ring
    _ = 0 := by rw [F.Pp_P0, F.Pm_P0, sub_zero]

@[simp]
lemma P0_Z_grade : F.P0 * F.Z_grade = 0 := by
  unfold Z_grade
  calc
    F.P0 * (F.Pp - F.Pm) = F.P0 * F.Pp - F.P0 * F.Pm := by noncomm_ring
    _ = 0 := by rw [F.P0_Pp, F.P0_Pm, sub_zero]

theorem Z_grade_cube : F.Z_grade * F.Z_grade * F.Z_grade = F.Z_grade := by
  unfold Z_grade
  calc
    (F.Pp - F.Pm) * (F.Pp - F.Pm) * (F.Pp - F.Pm)
      = (F.Pp * F.Pp - F.Pp * F.Pm - F.Pm * F.Pp + F.Pm * F.Pm) * (F.Pp - F.Pm) := by
          noncomm_ring
    _ = (F.Pp + F.Pm) * (F.Pp - F.Pm) := by rw [F.hpp, F.hpm, F.hmp, F.hmm]; noncomm_ring
    _ = F.Pp * F.Pp - F.Pp * F.Pm + F.Pm * F.Pp - F.Pm * F.Pm := by noncomm_ring
    _ = F.Pp - F.Pm := by rw [F.hpp, F.hpm, F.hmp, F.hmm]; noncomm_ring

@[simp]
lemma Gamma5_Pp : F.Gamma5 * F.Pp = F.Pp := by
  unfold Gamma5
  calc
    (F.Pp - F.P0 + F.Pm) * F.Pp = F.Pp * F.Pp - F.P0 * F.Pp + F.Pm * F.Pp := by noncomm_ring
    _ = F.Pp := by rw [F.hpp, F.P0_Pp, F.hmp]; noncomm_ring

@[simp]
lemma Pp_Gamma5 : F.Pp * F.Gamma5 = F.Pp := by
  unfold Gamma5
  calc
    F.Pp * (F.Pp - F.P0 + F.Pm) = F.Pp * F.Pp - F.Pp * F.P0 + F.Pp * F.Pm := by noncomm_ring
    _ = F.Pp := by rw [F.hpp, F.Pp_P0, F.hpm]; noncomm_ring

@[simp]
lemma Gamma5_Pm : F.Gamma5 * F.Pm = F.Pm := by
  unfold Gamma5
  calc
    (F.Pp - F.P0 + F.Pm) * F.Pm = F.Pp * F.Pm - F.P0 * F.Pm + F.Pm * F.Pm := by noncomm_ring
    _ = F.Pm := by rw [F.hpm, F.P0_Pm, F.hmm]; noncomm_ring

@[simp]
lemma Pm_Gamma5 : F.Pm * F.Gamma5 = F.Pm := by
  unfold Gamma5
  calc
    F.Pm * (F.Pp - F.P0 + F.Pm) = F.Pm * F.Pp - F.Pm * F.P0 + F.Pm * F.Pm := by noncomm_ring
    _ = F.Pm := by rw [F.hmp, F.Pm_P0, F.hmm]; noncomm_ring

@[simp]
lemma Gamma5_P0 : F.Gamma5 * F.P0 = -F.P0 := by
  unfold Gamma5
  calc
    (F.Pp - F.P0 + F.Pm) * F.P0 = F.Pp * F.P0 - F.P0 * F.P0 + F.Pm * F.P0 := by noncomm_ring
    _ = -F.P0 := by rw [F.Pp_P0, F.P0_idem, F.Pm_P0]; noncomm_ring

@[simp]
lemma P0_Gamma5 : F.P0 * F.Gamma5 = -F.P0 := by
  unfold Gamma5
  calc
    F.P0 * (F.Pp - F.P0 + F.Pm) = F.P0 * F.Pp - F.P0 * F.P0 + F.P0 * F.Pm := by noncomm_ring
    _ = -F.P0 := by rw [F.P0_Pp, F.P0_idem, F.P0_Pm]; noncomm_ring

@[simp]
theorem Gamma5_sq : F.Gamma5 * F.Gamma5 = 1 := by
  rw [Gamma5_eq_one_sub_two_P0]
  calc
    (1 - 2 * F.P0) * (1 - 2 * F.P0) = 1 - 4 * F.P0 + 4 * (F.P0 * F.P0) := by noncomm_ring
    _ = 1 := by rw [F.P0_idem]; noncomm_ring

theorem Z_grade_comm_Gamma5 : F.Z_grade * F.Gamma5 = F.Gamma5 * F.Z_grade := by
  calc
    F.Z_grade * F.Gamma5 = (F.Pp - F.Pm) * F.Gamma5 := rfl
    _ = F.Pp * F.Gamma5 - F.Pm * F.Gamma5 := by noncomm_ring
    _ = F.Pp - F.Pm := by rw [F.Pp_Gamma5, F.Pm_Gamma5]
    _ = F.Gamma5 * F.Pp - F.Gamma5 * F.Pm := by rw [F.Gamma5_Pp, F.Gamma5_Pm]
    _ = F.Gamma5 * F.Z_grade := by unfold Z_grade; noncomm_ring

/-! ### Peirce 5-Grade Decomposition, Eigenvalues, Parity, and Nilpotency -/

theorem grade_decomposition (X : A) :
    X = F.gradeP2 X + F.gradeP1 X + F.grade0 X + F.gradeM1 X + F.gradeM2 X := by
  have h1 : (F.Pp + F.P0 + F.Pm) * X * (F.Pp + F.P0 + F.Pm) = X := by
    rw [F.partition_of_unity, one_mul, mul_one]
  conv_lhs => rw [← h1]
  unfold gradeP2 gradeP1 grade0 gradeM1 gradeM2
  noncomm_ring

theorem Z_grade_comm_gradeP2 (X : A) :
    SupergradedBracket.commutator F.Z_grade (F.gradeP2 X) = (2 : ℤ) • F.gradeP2 X := by
  unfold SupergradedBracket.commutator gradeP2
  calc
    F.Z_grade * (F.Pp * X * F.Pm) - F.Pp * X * F.Pm * F.Z_grade
      = (F.Z_grade * F.Pp) * X * F.Pm - F.Pp * X * (F.Pm * F.Z_grade) := by noncomm_ring
    _ = F.Pp * X * F.Pm - F.Pp * X * (-F.Pm) := by rw [F.Z_grade_Pp, F.Pm_Z_grade]
    _ = (2 : ℤ) • (F.Pp * X * F.Pm) := by
      rw [two_zsmul]
      noncomm_ring

theorem Z_grade_comm_gradeP1 (X : A) :
    SupergradedBracket.commutator F.Z_grade (F.gradeP1 X) = (1 : ℤ) • F.gradeP1 X := by
  unfold SupergradedBracket.commutator gradeP1
  calc
    F.Z_grade * (F.Pp * X * F.P0 + F.P0 * X * F.Pm) -
        (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.Z_grade
      = (F.Z_grade * F.Pp) * X * F.P0 + (F.Z_grade * F.P0) * X * F.Pm -
          (F.Pp * X * (F.P0 * F.Z_grade) + F.P0 * X * (F.Pm * F.Z_grade)) := by noncomm_ring
    _ = F.Pp * X * F.P0 + 0 * X * F.Pm - (F.Pp * X * 0 + F.P0 * X * (-F.Pm)) := by
          rw [F.Z_grade_Pp, F.Z_grade_P0, F.P0_Z_grade, F.Pm_Z_grade]
    _ = (1 : ℤ) • (F.Pp * X * F.P0 + F.P0 * X * F.Pm) := by
          rw [one_zsmul]
          noncomm_ring

theorem Z_grade_comm_grade0 (X : A) :
    SupergradedBracket.commutator F.Z_grade (F.grade0 X) = (0 : ℤ) • F.grade0 X := by
  unfold SupergradedBracket.commutator grade0
  calc
    F.Z_grade * (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) -
        (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) * F.Z_grade
      = (F.Z_grade * F.Pp) * X * F.Pp + (F.Z_grade * F.P0) * X * F.P0 +
          (F.Z_grade * F.Pm) * X * F.Pm -
          (F.Pp * X * (F.Pp * F.Z_grade) + F.P0 * X * (F.P0 * F.Z_grade) +
            F.Pm * X * (F.Pm * F.Z_grade)) := by noncomm_ring
    _ = F.Pp * X * F.Pp + 0 * X * F.P0 + (-F.Pm) * X * F.Pm -
          (F.Pp * X * F.Pp + F.P0 * X * 0 + F.Pm * X * (-F.Pm)) := by
          rw [F.Z_grade_Pp, F.Z_grade_P0, F.Z_grade_Pm, F.Pp_Z_grade, F.P0_Z_grade, F.Pm_Z_grade]
    _ = (0 : ℤ) • (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) := by
          rw [zero_zsmul]
          noncomm_ring

theorem Z_grade_comm_gradeM1 (X : A) :
    SupergradedBracket.commutator F.Z_grade (F.gradeM1 X) = (-1 : ℤ) • F.gradeM1 X := by
  unfold SupergradedBracket.commutator gradeM1
  calc
    F.Z_grade * (F.P0 * X * F.Pp + F.Pm * X * F.P0) -
        (F.P0 * X * F.Pp + F.Pm * X * F.P0) * F.Z_grade
      = (F.Z_grade * F.P0) * X * F.Pp + (F.Z_grade * F.Pm) * X * F.P0 -
          (F.P0 * X * (F.Pp * F.Z_grade) + F.Pm * X * (F.P0 * F.Z_grade)) := by noncomm_ring
    _ = 0 * X * F.Pp + (-F.Pm) * X * F.P0 - (F.P0 * X * F.Pp + F.Pm * X * 0) := by
          rw [F.Z_grade_P0, F.Z_grade_Pm, F.Pp_Z_grade, F.P0_Z_grade]
    _ = (-1 : ℤ) • (F.P0 * X * F.Pp + F.Pm * X * F.P0) := by
          rw [neg_one_zsmul]
          noncomm_ring

theorem Z_grade_comm_gradeM2 (X : A) :
    SupergradedBracket.commutator F.Z_grade (F.gradeM2 X) = (-2 : ℤ) • F.gradeM2 X := by
  unfold SupergradedBracket.commutator gradeM2
  calc
    F.Z_grade * (F.Pm * X * F.Pp) - F.Pm * X * F.Pp * F.Z_grade
      = (F.Z_grade * F.Pm) * X * F.Pp - F.Pm * X * (F.Pp * F.Z_grade) := by noncomm_ring
    _ = (-F.Pm) * X * F.Pp - F.Pm * X * F.Pp := by rw [F.Z_grade_Pm, F.Pp_Z_grade]
    _ = (-2 : ℤ) • (F.Pm * X * F.Pp) := by
      rw [neg_zsmul, two_zsmul]
      noncomm_ring

theorem Gamma5_conj_gradeP2 (X : A) :
    F.Gamma5 * F.gradeP2 X * F.Gamma5 = F.gradeP2 X := by
  unfold gradeP2
  calc
    F.Gamma5 * (F.Pp * X * F.Pm) * F.Gamma5
      = (F.Gamma5 * F.Pp) * X * (F.Pm * F.Gamma5) := by noncomm_ring
    _ = F.Pp * X * F.Pm := by rw [F.Gamma5_Pp, F.Pm_Gamma5]

theorem Gamma5_conj_gradeP1 (X : A) :
    F.Gamma5 * F.gradeP1 X * F.Gamma5 = -F.gradeP1 X := by
  unfold gradeP1
  calc
    F.Gamma5 * (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.Gamma5
      = (F.Gamma5 * F.Pp) * X * (F.P0 * F.Gamma5) +
          (F.Gamma5 * F.P0) * X * (F.Pm * F.Gamma5) := by noncomm_ring
    _ = F.Pp * X * (-F.P0) + (-F.P0) * X * F.Pm := by
          rw [F.Gamma5_Pp, F.P0_Gamma5, F.Gamma5_P0, F.Pm_Gamma5]
    _ = -(F.Pp * X * F.P0 + F.P0 * X * F.Pm) := by noncomm_ring

theorem Gamma5_conj_grade0 (X : A) :
    F.Gamma5 * F.grade0 X * F.Gamma5 = F.grade0 X := by
  unfold grade0
  calc
    F.Gamma5 * (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) * F.Gamma5
      = (F.Gamma5 * F.Pp) * X * (F.Pp * F.Gamma5) +
          (F.Gamma5 * F.P0) * X * (F.P0 * F.Gamma5) +
          (F.Gamma5 * F.Pm) * X * (F.Pm * F.Gamma5) := by noncomm_ring
    _ = F.Pp * X * F.Pp + (-F.P0) * X * (-F.P0) + F.Pm * X * F.Pm := by
          rw [F.Gamma5_Pp, F.Pp_Gamma5, F.Gamma5_P0, F.P0_Gamma5, F.Gamma5_Pm, F.Pm_Gamma5]
    _ = F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm := by noncomm_ring

theorem Gamma5_conj_gradeM1 (X : A) :
    F.Gamma5 * F.gradeM1 X * F.Gamma5 = -F.gradeM1 X := by
  unfold gradeM1
  calc
    F.Gamma5 * (F.P0 * X * F.Pp + F.Pm * X * F.P0) * F.Gamma5
      = (F.Gamma5 * F.P0) * X * (F.Pp * F.Gamma5) +
          (F.Gamma5 * F.Pm) * X * (F.P0 * F.Gamma5) := by noncomm_ring
    _ = (-F.P0) * X * F.Pp + F.Pm * X * (-F.P0) := by
          rw [F.Gamma5_P0, F.Pp_Gamma5, F.Gamma5_Pm, F.P0_Gamma5]
    _ = -(F.P0 * X * F.Pp + F.Pm * X * F.P0) := by noncomm_ring

theorem Gamma5_conj_gradeM2 (X : A) :
    F.Gamma5 * F.gradeM2 X * F.Gamma5 = F.gradeM2 X := by
  unfold gradeM2
  calc
    F.Gamma5 * (F.Pm * X * F.Pp) * F.Gamma5
      = (F.Gamma5 * F.Pm) * X * (F.Pp * F.Gamma5) := by noncomm_ring
    _ = F.Pm * X * F.Pp := by rw [F.Gamma5_Pm, F.Pp_Gamma5]

theorem Gamma5_conj_eq_graded_sign (X : A) :
    F.Gamma5 * X * F.Gamma5 =
      F.gradeP2 X - F.gradeP1 X + F.grade0 X - F.gradeM1 X + F.gradeM2 X := by
  have hdecomp := F.grade_decomposition X
  conv_lhs => rw [hdecomp]
  simp only [add_mul, mul_add, F.Gamma5_conj_gradeP2, F.Gamma5_conj_gradeP1,
    F.Gamma5_conj_grade0, F.Gamma5_conj_gradeM1, F.Gamma5_conj_gradeM2]
  abel

theorem Z_grade_comm_eq_weighted_sum (X : A) :
    SupergradedBracket.commutator F.Z_grade X =
      (2 : ℤ) • F.gradeP2 X + F.gradeP1 X - F.gradeM1 X - (2 : ℤ) • F.gradeM2 X := by
  have hdecomp := F.grade_decomposition X
  have hadd : ∀ u v : A, SupergradedBracket.commutator F.Z_grade (u + v) =
      SupergradedBracket.commutator F.Z_grade u + SupergradedBracket.commutator F.Z_grade v := by
    intro u v
    unfold SupergradedBracket.commutator
    noncomm_ring
  conv_lhs => rw [hdecomp]
  rw [hadd, hadd, hadd, hadd, F.Z_grade_comm_gradeP2, F.Z_grade_comm_gradeP1,
    F.Z_grade_comm_grade0, F.Z_grade_comm_gradeM1, F.Z_grade_comm_gradeM2,
    one_zsmul, zero_zsmul, neg_one_zsmul]
  abel

theorem gradeP2_mul_eq_zero (X Y : A) : F.gradeP2 X * F.gradeP2 Y = 0 := by
  unfold gradeP2
  calc
    (F.Pp * X * F.Pm) * (F.Pp * Y * F.Pm)
      = F.Pp * X * (F.Pm * F.Pp) * Y * F.Pm := by noncomm_ring
    _ = F.Pp * X * 0 * Y * F.Pm := by rw [F.hmp]
    _ = 0 := by noncomm_ring

theorem gradeM2_mul_eq_zero (X Y : A) : F.gradeM2 X * F.gradeM2 Y = 0 := by
  unfold gradeM2
  calc
    (F.Pm * X * F.Pp) * (F.Pm * Y * F.Pp)
      = F.Pm * X * (F.Pp * F.Pm) * Y * F.Pp := by noncomm_ring
    _ = F.Pm * X * 0 * Y * F.Pp := by rw [F.hpm]
    _ = 0 := by noncomm_ring

/-! ### Idempotency & Mutual Orthogonality of the 5 Peirce Projections -/

@[simp]
theorem gradeP2_idem (X : A) : F.gradeP2 (F.gradeP2 X) = F.gradeP2 X := by
  unfold gradeP2
  calc
    F.Pp * (F.Pp * X * F.Pm) * F.Pm = (F.Pp * F.Pp) * X * (F.Pm * F.Pm) := by noncomm_ring
    _ = F.Pp * X * F.Pm := by rw [F.hpp, F.hmm]

@[simp]
theorem gradeP1_idem (X : A) : F.gradeP1 (F.gradeP1 X) = F.gradeP1 X := by
  unfold gradeP1
  calc
    F.Pp * (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.P0 +
        F.P0 * (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.Pm
      = (F.Pp * F.Pp) * X * (F.P0 * F.P0) + (F.Pp * F.P0) * X * (F.Pm * F.P0) +
          (F.P0 * F.Pp) * X * (F.P0 * F.Pm) + (F.P0 * F.P0) * X * (F.Pm * F.Pm) := by
          noncomm_ring
    _ = F.Pp * X * F.P0 + F.P0 * X * F.Pm := by
          rw [F.hpp, F.P0_idem, F.Pp_P0, F.P0_Pp, F.hmm]
          noncomm_ring

@[simp]
theorem grade0_idem (X : A) : F.grade0 (F.grade0 X) = F.grade0 X := by
  unfold grade0
  calc
    F.Pp * (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) * F.Pp +
        F.P0 * (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) * F.P0 +
        F.Pm * (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) * F.Pm
      = (F.Pp * F.Pp) * X * (F.Pp * F.Pp) + (F.Pp * F.P0) * X * (F.P0 * F.Pp) +
          (F.Pp * F.Pm) * X * (F.Pm * F.Pp) + (F.P0 * F.Pp) * X * (F.Pp * F.P0) +
          (F.P0 * F.P0) * X * (F.P0 * F.P0) + (F.P0 * F.Pm) * X * (F.Pm * F.P0) +
          (F.Pm * F.Pp) * X * (F.Pp * F.Pm) + (F.Pm * F.P0) * X * (F.P0 * F.Pm) +
          (F.Pm * F.Pm) * X * (F.Pm * F.Pm) := by noncomm_ring
    _ = F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm := by
          rw [F.hpp, F.hmm, F.P0_idem, F.Pp_P0, F.P0_Pp, F.Pm_P0, F.P0_Pm, F.hpm, F.hmp]
          noncomm_ring

@[simp]
theorem gradeM1_idem (X : A) : F.gradeM1 (F.gradeM1 X) = F.gradeM1 X := by
  unfold gradeM1
  calc
    F.P0 * (F.P0 * X * F.Pp + F.Pm * X * F.P0) * F.Pp +
        F.Pm * (F.P0 * X * F.Pp + F.Pm * X * F.P0) * F.P0
      = (F.P0 * F.P0) * X * (F.Pp * F.Pp) + (F.P0 * F.Pm) * X * (F.P0 * F.Pp) +
          (F.Pm * F.P0) * X * (F.Pp * F.P0) + (F.Pm * F.Pm) * X * (F.P0 * F.P0) := by
          noncomm_ring
    _ = F.P0 * X * F.Pp + F.Pm * X * F.P0 := by
          rw [F.P0_idem, F.hpp, F.P0_Pm, F.Pm_P0, F.hmm]
          noncomm_ring

@[simp]
theorem gradeM2_idem (X : A) : F.gradeM2 (F.gradeM2 X) = F.gradeM2 X := by
  unfold gradeM2
  calc
    F.Pm * (F.Pm * X * F.Pp) * F.Pp = (F.Pm * F.Pm) * X * (F.Pp * F.Pp) := by noncomm_ring
    _ = F.Pm * X * F.Pp := by rw [F.hmm, F.hpp]

@[simp] theorem gradeP2_gradeP1 (X : A) : F.gradeP2 (F.gradeP1 X) = 0 := by
  unfold gradeP2 gradeP1
  calc
    F.Pp * (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.Pm
      = F.Pp * (F.Pp * X * (F.P0 * F.Pm)) + (F.Pp * F.P0) * X * (F.Pm * F.Pm) := by noncomm_ring
    _ = 0 := by rw [F.P0_Pm, F.Pp_P0]; noncomm_ring

@[simp] theorem gradeP2_grade0 (X : A) : F.gradeP2 (F.grade0 X) = 0 := by
  unfold gradeP2 grade0
  calc
    F.Pp * (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) * F.Pm
      = F.Pp * (F.Pp * X * (F.Pp * F.Pm)) + (F.Pp * F.P0) * X * (F.P0 * F.Pm) +
          (F.Pp * F.Pm) * X * (F.Pm * F.Pm) := by noncomm_ring
    _ = 0 := by rw [F.hpm, F.Pp_P0]; noncomm_ring

@[simp] theorem gradeP2_gradeM1 (X : A) : F.gradeP2 (F.gradeM1 X) = 0 := by
  unfold gradeP2 gradeM1
  calc
    F.Pp * (F.P0 * X * F.Pp + F.Pm * X * F.P0) * F.Pm
      = (F.Pp * F.P0) * X * (F.Pp * F.Pm) + (F.Pp * F.Pm) * X * (F.P0 * F.Pm) := by noncomm_ring
    _ = 0 := by rw [F.Pp_P0, F.hpm]; noncomm_ring

@[simp] theorem gradeP2_gradeM2 (X : A) : F.gradeP2 (F.gradeM2 X) = 0 := by
  unfold gradeP2 gradeM2
  calc
    F.Pp * (F.Pm * X * F.Pp) * F.Pm = (F.Pp * F.Pm) * X * (F.Pp * F.Pm) := by noncomm_ring
    _ = 0 := by rw [F.hpm]; noncomm_ring

@[simp] theorem gradeP1_gradeP2 (X : A) : F.gradeP1 (F.gradeP2 X) = 0 := by
  unfold gradeP1 gradeP2
  calc
    F.Pp * (F.Pp * X * F.Pm) * F.P0 + F.P0 * (F.Pp * X * F.Pm) * F.Pm
      = F.Pp * (F.Pp * X * (F.Pm * F.P0)) + (F.P0 * F.Pp) * X * (F.Pm * F.Pm) := by noncomm_ring
    _ = 0 := by rw [F.Pm_P0, F.P0_Pp]; noncomm_ring

@[simp] theorem gradeP1_grade0 (X : A) : F.gradeP1 (F.grade0 X) = 0 := by
  unfold gradeP1 grade0
  calc
    F.Pp * (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) * F.P0 +
        F.P0 * (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) * F.Pm
      = F.Pp * (F.Pp * X * (F.Pp * F.P0)) + (F.Pp * F.P0) * X * (F.P0 * F.P0) +
          (F.Pp * F.Pm) * X * (F.Pm * F.P0) + (F.P0 * F.Pp) * X * (F.Pp * F.Pm) +
          F.P0 * (F.P0 * X * (F.P0 * F.Pm)) + (F.P0 * F.Pm) * X * (F.Pm * F.Pm) := by
          noncomm_ring
    _ = 0 := by rw [F.Pp_P0, F.hpm, F.P0_Pp, F.P0_Pm]; noncomm_ring

@[simp] theorem gradeP1_gradeM1 (X : A) : F.gradeP1 (F.gradeM1 X) = 0 := by
  unfold gradeP1 gradeM1
  calc
    F.Pp * (F.P0 * X * F.Pp + F.Pm * X * F.P0) * F.P0 +
        F.P0 * (F.P0 * X * F.Pp + F.Pm * X * F.P0) * F.Pm
      = (F.Pp * F.P0) * X * (F.Pp * F.P0) + (F.Pp * F.Pm) * X * (F.P0 * F.P0) +
          F.P0 * (F.P0 * X * (F.Pp * F.Pm)) + (F.P0 * F.Pm) * X * (F.P0 * F.Pm) := by
          noncomm_ring
    _ = 0 := by rw [F.Pp_P0, F.hpm, F.P0_Pm]; noncomm_ring

@[simp] theorem gradeP1_gradeM2 (X : A) : F.gradeP1 (F.gradeM2 X) = 0 := by
  unfold gradeP1 gradeM2
  calc
    F.Pp * (F.Pm * X * F.Pp) * F.P0 + F.P0 * (F.Pm * X * F.Pp) * F.Pm
      = (F.Pp * F.Pm) * X * (F.Pp * F.P0) + (F.P0 * F.Pm) * X * (F.Pp * F.Pm) := by noncomm_ring
    _ = 0 := by rw [F.hpm, F.P0_Pm]; noncomm_ring

@[simp] theorem grade0_gradeP2 (X : A) : F.grade0 (F.gradeP2 X) = 0 := by
  unfold grade0 gradeP2
  calc
    F.Pp * (F.Pp * X * F.Pm) * F.Pp + F.P0 * (F.Pp * X * F.Pm) * F.P0 +
        F.Pm * (F.Pp * X * F.Pm) * F.Pm
      = F.Pp * (F.Pp * X * (F.Pm * F.Pp)) + (F.P0 * F.Pp) * X * (F.Pm * F.P0) +
          (F.Pm * F.Pp) * X * (F.Pm * F.Pm) := by noncomm_ring
    _ = 0 := by rw [F.hmp, F.P0_Pp]; noncomm_ring

@[simp] theorem grade0_gradeP1 (X : A) : F.grade0 (F.gradeP1 X) = 0 := by
  unfold grade0 gradeP1
  calc
    F.Pp * (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.Pp +
        F.P0 * (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.P0 +
        F.Pm * (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.Pm
      = F.Pp * (F.Pp * X * (F.P0 * F.Pp)) + (F.Pp * F.P0) * X * (F.Pm * F.Pp) +
          (F.P0 * F.Pp) * X * (F.P0 * F.P0) + F.P0 * (F.P0 * X * (F.Pm * F.P0)) +
          (F.Pm * F.Pp) * X * (F.P0 * F.Pm) + (F.Pm * F.P0) * X * (F.Pm * F.Pm) := by
          noncomm_ring
    _ = 0 := by rw [F.P0_Pp, F.Pp_P0, F.Pm_P0, F.hmp]; noncomm_ring

@[simp] theorem grade0_gradeM1 (X : A) : F.grade0 (F.gradeM1 X) = 0 := by
  unfold grade0 gradeM1
  calc
    F.Pp * (F.P0 * X * F.Pp + F.Pm * X * F.P0) * F.Pp +
        F.P0 * (F.P0 * X * F.Pp + F.Pm * X * F.P0) * F.P0 +
        F.Pm * (F.P0 * X * F.Pp + F.Pm * X * F.P0) * F.Pm
      = (F.Pp * F.P0) * X * (F.Pp * F.Pp) + (F.Pp * F.Pm) * X * (F.P0 * F.Pp) +
          F.P0 * (F.P0 * X * (F.Pp * F.P0)) + (F.P0 * F.Pm) * X * (F.P0 * F.P0) +
          (F.Pm * F.P0) * X * (F.Pp * F.Pm) + F.Pm * (F.Pm * X * (F.P0 * F.Pm)) := by
          noncomm_ring
    _ = 0 := by rw [F.Pp_P0, F.hpm, F.P0_Pm, F.Pm_P0]; noncomm_ring

@[simp] theorem grade0_gradeM2 (X : A) : F.grade0 (F.gradeM2 X) = 0 := by
  unfold grade0 gradeM2
  calc
    F.Pp * (F.Pm * X * F.Pp) * F.Pp + F.P0 * (F.Pm * X * F.Pp) * F.P0 +
        F.Pm * (F.Pm * X * F.Pp) * F.Pm
      = (F.Pp * F.Pm) * X * (F.Pp * F.Pp) + (F.P0 * F.Pm) * X * (F.Pp * F.P0) +
          F.Pm * (F.Pm * X * (F.Pp * F.Pm)) := by noncomm_ring
    _ = 0 := by rw [F.hpm, F.P0_Pm]; noncomm_ring

@[simp] theorem gradeM1_gradeP2 (X : A) : F.gradeM1 (F.gradeP2 X) = 0 := by
  unfold gradeM1 gradeP2
  calc
    F.P0 * (F.Pp * X * F.Pm) * F.Pp + F.Pm * (F.Pp * X * F.Pm) * F.P0
      = (F.P0 * F.Pp) * X * (F.Pm * F.Pp) + (F.Pm * F.Pp) * X * (F.Pm * F.P0) := by noncomm_ring
    _ = 0 := by rw [F.P0_Pp, F.hmp]; noncomm_ring

@[simp] theorem gradeM1_gradeP1 (X : A) : F.gradeM1 (F.gradeP1 X) = 0 := by
  unfold gradeM1 gradeP1
  calc
    F.P0 * (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.Pp +
        F.Pm * (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.P0
      = (F.P0 * F.Pp) * X * (F.P0 * F.Pp) + F.P0 * (F.P0 * X * (F.Pm * F.Pp)) +
          (F.Pm * F.Pp) * X * (F.P0 * F.P0) + (F.Pm * F.P0) * X * (F.Pm * F.P0) := by
          noncomm_ring
    _ = 0 := by rw [F.P0_Pp, F.hmp, F.Pm_P0]; noncomm_ring

@[simp] theorem gradeM1_grade0 (X : A) : F.gradeM1 (F.grade0 X) = 0 := by
  unfold gradeM1 grade0
  calc
    F.P0 * (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) * F.Pp +
        F.Pm * (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) * F.P0
      = (F.P0 * F.Pp) * X * (F.Pp * F.Pp) + F.P0 * (F.P0 * X * (F.P0 * F.Pp)) +
          (F.P0 * F.Pm) * X * (F.Pm * F.Pp) + (F.Pm * F.Pp) * X * (F.Pp * F.P0) +
          (F.Pm * F.P0) * X * (F.P0 * F.P0) + F.Pm * (F.Pm * X * (F.Pm * F.P0)) := by
          noncomm_ring
    _ = 0 := by rw [F.P0_Pp, F.P0_Pm, F.hmp, F.Pm_P0]; noncomm_ring

@[simp] theorem gradeM1_gradeM2 (X : A) : F.gradeM1 (F.gradeM2 X) = 0 := by
  unfold gradeM1 gradeM2
  calc
    F.P0 * (F.Pm * X * F.Pp) * F.Pp + F.Pm * (F.Pm * X * F.Pp) * F.P0
      = (F.P0 * F.Pm) * X * (F.Pp * F.Pp) + F.Pm * (F.Pm * X * (F.Pp * F.P0)) := by noncomm_ring
    _ = 0 := by rw [F.P0_Pm, F.Pp_P0]; noncomm_ring

@[simp] theorem gradeM2_gradeP2 (X : A) : F.gradeM2 (F.gradeP2 X) = 0 := by
  unfold gradeM2 gradeP2
  calc
    F.Pm * (F.Pp * X * F.Pm) * F.Pp = (F.Pm * F.Pp) * X * (F.Pm * F.Pp) := by noncomm_ring
    _ = 0 := by rw [F.hmp]; noncomm_ring

@[simp] theorem gradeM2_gradeP1 (X : A) : F.gradeM2 (F.gradeP1 X) = 0 := by
  unfold gradeM2 gradeP1
  calc
    F.Pm * (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.Pp
      = (F.Pm * F.Pp) * X * (F.P0 * F.Pp) + (F.Pm * F.P0) * X * (F.Pm * F.Pp) := by noncomm_ring
    _ = 0 := by rw [F.hmp, F.Pm_P0]; noncomm_ring

@[simp] theorem gradeM2_grade0 (X : A) : F.gradeM2 (F.grade0 X) = 0 := by
  unfold gradeM2 grade0
  calc
    F.Pm * (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) * F.Pp
      = (F.Pm * F.Pp) * X * (F.Pp * F.Pp) + (F.Pm * F.P0) * X * (F.P0 * F.Pp) +
          F.Pm * (F.Pm * X * (F.Pm * F.Pp)) := by noncomm_ring
    _ = 0 := by rw [F.hmp, F.Pm_P0]; noncomm_ring

@[simp] theorem gradeM2_gradeM1 (X : A) : F.gradeM2 (F.gradeM1 X) = 0 := by
  unfold gradeM2 gradeM1
  calc
    F.Pm * (F.P0 * X * F.Pp + F.Pm * X * F.P0) * F.Pp
      = (F.Pm * F.P0) * X * (F.Pp * F.Pp) + F.Pm * (F.Pm * X * (F.P0 * F.Pp)) := by noncomm_ring
    _ = 0 := by rw [F.Pm_P0, F.P0_Pp]; noncomm_ring

@[simp] lemma gradeP2_zero : F.gradeP2 0 = 0 := by simp [gradeP2]
@[simp] lemma gradeP1_zero : F.gradeP1 0 = 0 := by simp [gradeP1]
@[simp] lemma grade0_zero  : F.grade0 0 = 0 := by simp [grade0]
@[simp] lemma gradeM1_zero : F.gradeM1 0 = 0 := by simp [gradeM1]
@[simp] lemma gradeM2_zero : F.gradeM2 0 = 0 := by simp [gradeM2]

lemma gradeP2_add (X Y : A) : F.gradeP2 (X + Y) = F.gradeP2 X + F.gradeP2 Y := by
  unfold gradeP2; noncomm_ring

lemma gradeP1_add (X Y : A) : F.gradeP1 (X + Y) = F.gradeP1 X + F.gradeP1 Y := by
  unfold gradeP1; noncomm_ring

lemma grade0_add (X Y : A) : F.grade0 (X + Y) = F.grade0 X + F.grade0 Y := by
  unfold grade0; noncomm_ring

lemma gradeM1_add (X Y : A) : F.gradeM1 (X + Y) = F.gradeM1 X + F.gradeM1 Y := by
  unfold gradeM1; noncomm_ring

lemma gradeM2_add (X Y : A) : F.gradeM2 (X + Y) = F.gradeM2 X + F.gradeM2 Y := by
  unfold gradeM2; noncomm_ring

lemma gradeP2_smul {R : Type uR} [CommRing R] [Algebra R A] (r : R) (X : A) :
    F.gradeP2 (r • X) = r • F.gradeP2 X := by
  simp [gradeP2, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

lemma gradeP1_smul {R : Type uR} [CommRing R] [Algebra R A] (r : R) (X : A) :
    F.gradeP1 (r • X) = r • F.gradeP1 X := by
  simp [gradeP1, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_add]

lemma grade0_smul {R : Type uR} [CommRing R] [Algebra R A] (r : R) (X : A) :
    F.grade0 (r • X) = r • F.grade0 X := by
  simp [grade0, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_add]

lemma gradeM1_smul {R : Type uR} [CommRing R] [Algebra R A] (r : R) (X : A) :
    F.gradeM1 (r • X) = r • F.gradeM1 X := by
  simp [gradeM1, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_add]

lemma gradeM2_smul {R : Type uR} [CommRing R] [Algebra R A] (r : R) (X : A) :
    F.gradeM2 (r • X) = r • F.gradeM2 X := by
  simp [gradeM2, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- Swapping `Pp ↔ Pm` reverses the 5-grading (`Z_grade ↦ -Z_grade`, `grade_k ↦ grade_{-k}`)
while preserving `P0` and `Gamma5`. -/
def dualSwap : SplitPeirceFrame A where
  Pp := F.Pm
  Pm := F.Pp
  hpp := F.hmm
  hmm := F.hpp
  hpm := F.hmp
  hmp := F.hpm

@[simp]
lemma dualSwap_P0 : F.dualSwap.P0 = F.P0 := by
  unfold dualSwap P0
  abel

@[simp]
lemma dualSwap_Z_grade : F.dualSwap.Z_grade = -F.Z_grade := by
  unfold dualSwap Z_grade
  abel

@[simp]
lemma dualSwap_Gamma5 : F.dualSwap.Gamma5 = F.Gamma5 := by
  unfold dualSwap Gamma5 SplitPeirceFrame.P0
  abel_nf

@[simp] lemma dualSwap_gradeP2 (X : A) : F.dualSwap.gradeP2 X = F.gradeM2 X := rfl
@[simp] lemma dualSwap_gradeP1 (X : A) : F.dualSwap.gradeP1 X = F.gradeM1 X := by
  unfold dualSwap gradeP1 gradeM1 SplitPeirceFrame.P0
  abel_nf
@[simp] lemma dualSwap_grade0 (X : A) : F.dualSwap.grade0 X = F.grade0 X := by
  unfold dualSwap grade0 SplitPeirceFrame.P0
  abel_nf
@[simp] lemma dualSwap_gradeM1 (X : A) : F.dualSwap.gradeM1 X = F.gradeP1 X := by
  unfold dualSwap gradeM1 gradeP1 SplitPeirceFrame.P0
  abel_nf
@[simp] lemma dualSwap_gradeM2 (X : A) : F.dualSwap.gradeM2 X = F.gradeP2 X := rfl

@[simp]
lemma dualSwap_dualSwap : F.dualSwap.dualSwap = F := by
  cases F
  rfl

end SplitPeirceFrame

/-! ## 2. Ambient Three-Sector Algebra `gl(p₊ | p₀ | p₋)` -/

/-- Three-sector index type `Fin p₊ ⊕ (Fin p₀ ⊕ Fin p₋)`. -/
abbrev ThreeSectorIdx (pPlus pZero pMinus : ℕ) : Type :=
  Fin pPlus ⊕ (Fin pZero ⊕ Fin pMinus)

/-- Ambient matrix algebra `gl(p₊ | p₀ | p₋)` over a commutative ring `R`. -/
abbrev GLThreeSector (pPlus pZero pMinus : ℕ) (R : Type uR) : Type uR :=
  Matrix (ThreeSectorIdx pPlus pZero pMinus) (ThreeSectorIdx pPlus pZero pMinus) R

/-- Positive-sector orthogonal projector `P₊` on `GLThreeSector pPlus pZero pMinus R`. -/
def sectorPp (pPlus pZero pMinus : ℕ) (R : Type uR) [Zero R] [One R] :
    GLThreeSector pPlus pZero pMinus R :=
  Matrix.diagonal fun i => match i with
    | Sum.inl _ => 1
    | Sum.inr _ => 0

/-- Central-sector orthogonal projector `P₀` on `GLThreeSector pPlus pZero pMinus R`. -/
def sectorP0 (pPlus pZero pMinus : ℕ) (R : Type uR) [Zero R] [One R] :
    GLThreeSector pPlus pZero pMinus R :=
  Matrix.diagonal fun i => match i with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr _) => 0

/-- Negative-sector orthogonal projector `P₋` on `GLThreeSector pPlus pZero pMinus R`. -/
def sectorPm (pPlus pZero pMinus : ℕ) (R : Type uR) [Zero R] [One R] :
    GLThreeSector pPlus pZero pMinus R :=
  Matrix.diagonal fun i => match i with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr _) => 1

lemma sectorPp_mul_sectorPp (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R] :
    sectorPp pPlus pZero pMinus R * sectorPp pPlus pZero pMinus R = sectorPp pPlus pZero pMinus R := by
  unfold sectorPp
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  rcases i with i | (i | i) <;> simp

lemma sectorPm_mul_sectorPm (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R] :
    sectorPm pPlus pZero pMinus R * sectorPm pPlus pZero pMinus R = sectorPm pPlus pZero pMinus R := by
  unfold sectorPm
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  rcases i with i | (i | i) <;> simp

lemma sectorPp_mul_sectorPm (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R] :
    sectorPp pPlus pZero pMinus R * sectorPm pPlus pZero pMinus R = 0 := by
  unfold sectorPp sectorPm
  rw [Matrix.diagonal_mul_diagonal]
  have hzero : (fun i : ThreeSectorIdx pPlus pZero pMinus =>
      (match i with | Sum.inl _ => (1 : R) | Sum.inr _ => 0) *
      (match i with | Sum.inl _ => (0 : R) | Sum.inr (Sum.inl _) => 0 | Sum.inr (Sum.inr _) => 1)) = 0 := by
    ext i
    rcases i with i | (i | i) <;> simp
  rw [hzero]
  simp

lemma sectorPm_mul_sectorPp (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R] :
    sectorPm pPlus pZero pMinus R * sectorPp pPlus pZero pMinus R = 0 := by
  unfold sectorPp sectorPm
  rw [Matrix.diagonal_mul_diagonal]
  have hzero : (fun i : ThreeSectorIdx pPlus pZero pMinus =>
      (match i with | Sum.inl _ => (0 : R) | Sum.inr (Sum.inl _) => 0 | Sum.inr (Sum.inr _) => (1 : R)) *
      (match i with | Sum.inl _ => (1 : R) | Sum.inr _ => 0)) = 0 := by
    ext i
    rcases i with i | (i | i) <;> simp
  rw [hzero]
  simp

/-- Canonical `SplitPeirceFrame` on `GLThreeSector pPlus pZero pMinus R`. -/
def threeSectorFrame (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R] :
    SplitPeirceFrame (GLThreeSector pPlus pZero pMinus R) where
  Pp := sectorPp pPlus pZero pMinus R
  Pm := sectorPm pPlus pZero pMinus R
  hpp := sectorPp_mul_sectorPp pPlus pZero pMinus R
  hmm := sectorPm_mul_sectorPm pPlus pZero pMinus R
  hpm := sectorPp_mul_sectorPm pPlus pZero pMinus R
  hmp := sectorPm_mul_sectorPp pPlus pZero pMinus R

@[simp]
lemma threeSectorFrame_P0 (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R] :
    (threeSectorFrame pPlus pZero pMinus R).P0 = sectorP0 pPlus pZero pMinus R := by
  unfold SplitPeirceFrame.P0 threeSectorFrame sectorPp sectorP0 sectorPm
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [Matrix.one_apply, Matrix.diagonal_apply]

/-- Canonical 5-grading Cartan operator `Z_grade = P₊ - P₋` on `GLThreeSector`. -/
def Z_grade (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R] :
    GLThreeSector pPlus pZero pMinus R :=
  (threeSectorFrame pPlus pZero pMinus R).Z_grade

/-- Canonical chiral `ℤ₂` parity involution `Γ₅ = P₊ - P₀ + P₋` on `GLThreeSector`. -/
def Gamma5 (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R] :
    GLThreeSector pPlus pZero pMinus R :=
  (threeSectorFrame pPlus pZero pMinus R).Gamma5

/-- Three-sector supertrace `STr(X) := Tr(Γ₅ X)`. -/
def supertraceThreeSector {pPlus pZero pMinus : ℕ} {R : Type uR} [CommRing R]
    (X : GLThreeSector pPlus pZero pMinus R) : R :=
  Matrix.trace ((threeSectorFrame pPlus pZero pMinus R).Gamma5 * X)

theorem supertraceThreeSector_eq_split {pPlus pZero pMinus : ℕ} {R : Type uR} [CommRing R]
    (X : GLThreeSector pPlus pZero pMinus R) :
    supertraceThreeSector X =
      Matrix.trace (sectorPp pPlus pZero pMinus R * X) -
      Matrix.trace (sectorP0 pPlus pZero pMinus R * X) +
      Matrix.trace (sectorPm pPlus pZero pMinus R * X) := by
  unfold supertraceThreeSector
  have hG : (threeSectorFrame pPlus pZero pMinus R).Gamma5 =
      sectorPp pPlus pZero pMinus R - sectorP0 pPlus pZero pMinus R +
        sectorPm pPlus pZero pMinus R := by
    unfold SplitPeirceFrame.Gamma5
    rw [threeSectorFrame_P0]
    rfl
  rw [hG, add_mul, sub_mul, Matrix.trace_add, Matrix.trace_sub]

theorem supertraceThreeSector_eq_sum {pPlus pZero pMinus : ℕ} {R : Type uR} [CommRing R]
    (X : GLThreeSector pPlus pZero pMinus R) :
    supertraceThreeSector X =
      (∑ i : Fin pPlus, X (Sum.inl i) (Sum.inl i)) -
      (∑ j : Fin pZero, X (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j))) +
      (∑ k : Fin pMinus, X (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inr k))) := by
  rw [supertraceThreeSector_eq_split]
  have hPp : Matrix.trace (sectorPp pPlus pZero pMinus R * X) =
      ∑ i : Fin pPlus, X (Sum.inl i) (Sum.inl i) := by
    simp only [Matrix.trace, Matrix.diag, sectorPp, Matrix.diagonal_mul]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp
  have hP0 : Matrix.trace (sectorP0 pPlus pZero pMinus R * X) =
      ∑ j : Fin pZero, X (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j)) := by
    simp only [Matrix.trace, Matrix.diag, sectorP0, Matrix.diagonal_mul]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp
  have hPm : Matrix.trace (sectorPm pPlus pZero pMinus R * X) =
      ∑ k : Fin pMinus, X (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inr k)) := by
    simp only [Matrix.trace, Matrix.diag, sectorPm, Matrix.diagonal_mul]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp
  rw [hPp, hP0, hPm]

@[simp]
lemma supertraceThreeSector_zero {pPlus pZero pMinus : ℕ} {R : Type uR} [CommRing R] :
    supertraceThreeSector (0 : GLThreeSector pPlus pZero pMinus R) = 0 := by
  simp [supertraceThreeSector]

lemma supertraceThreeSector_add {pPlus pZero pMinus : ℕ} {R : Type uR} [CommRing R]
    (X Y : GLThreeSector pPlus pZero pMinus R) :
    supertraceThreeSector (X + Y) = supertraceThreeSector X + supertraceThreeSector Y := by
  simp [supertraceThreeSector, mul_add, Matrix.trace_add]

lemma supertraceThreeSector_sub {pPlus pZero pMinus : ℕ} {R : Type uR} [CommRing R]
    (X Y : GLThreeSector pPlus pZero pMinus R) :
    supertraceThreeSector (X - Y) = supertraceThreeSector X - supertraceThreeSector Y := by
  simp [supertraceThreeSector, mul_sub, Matrix.trace_sub]

lemma supertraceThreeSector_neg {pPlus pZero pMinus : ℕ} {R : Type uR} [CommRing R]
    (X : GLThreeSector pPlus pZero pMinus R) :
    supertraceThreeSector (-X) = -supertraceThreeSector X := by
  simp [supertraceThreeSector]

lemma supertraceThreeSector_smul {pPlus pZero pMinus : ℕ} {R : Type uR} [CommRing R]
    (r : R) (X : GLThreeSector pPlus pZero pMinus R) :
    supertraceThreeSector (r • X) = r * supertraceThreeSector X := by
  simp [supertraceThreeSector, Matrix.trace_smul]

/-! ### Non-Commutativity Witnesses (Trap T16) -/

/-- Explicit non-commutativity witness on `GLThreeSector 1 1 1 R` for any nontrivial ring `R`. -/
theorem glThreeSector_noncommutative (R : Type uR) [CommRing R] [Nontrivial R] :
    ∃ A B : GLThreeSector 1 1 1 R, A * B ≠ B * A := by
  let A : GLThreeSector 1 1 1 R :=
    Matrix.of fun i j =>
      if i = Sum.inl 0 ∧ j = Sum.inr (Sum.inl 0) then 1 else 0
  let B : GLThreeSector 1 1 1 R :=
    Matrix.of fun i j =>
      if i = Sum.inr (Sum.inl 0) ∧ j = Sum.inl 0 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro hEq
  have hEntry := congrFun (congrFun hEq (Sum.inl 0)) (Sum.inl 0)
  have hAB : (A * B) (Sum.inl 0) (Sum.inl 0) = 1 := by
    simp [A, B, Matrix.mul_apply]
  have hBA : (B * A) (Sum.inl 0) (Sum.inl 0) = 0 := by
    simp [A, B, Matrix.mul_apply]
  rw [hAB, hBA] at hEntry
  exact one_ne_zero hEntry

/-- Explicit non-commutativity witness on `Matrix (Fin 2) (Fin 2) R`. -/
theorem matrix_fin2_noncommutative (R : Type uR) [CommRing R] [Nontrivial R] :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro hEq
  have hEntry := congrFun (congrFun hEq 0) 0
  have hAB : (A * B) 0 0 = 1 := by simp [A, B, Matrix.mul_apply]
  have hBA : (B * A) 0 0 = 0 := by simp [A, B, Matrix.mul_apply]
  rw [hAB, hBA] at hEntry
  exact one_ne_zero hEntry

/-! ## 3. Native Mathlib `CategoryTheory.Category` of 5-Graded Superalgebras -/

/-- `Γ₅`-parity homogeneity condition (`p = true` odd, `p = false` even). -/
def parityCond {A : Type uA} [Ring A] (frame : SplitPeirceFrame A) (p : Bool) (X : A) : Prop :=
  if p then frame.Gamma5 * X * frame.Gamma5 = -X else frame.Gamma5 * X * frame.Gamma5 = X

/-- Parity-controlled graded bracket: `superBracket` for Lie superalgebras (`isSuper = true`),
and ordinary `commutator` for 5-graded Lie algebras (`isSuper = false`). -/
def gradedBracket {A : Type uA} [Ring A] (isSuperalgebra : Bool) (p q : Bool) (X Y : A) : A :=
  if isSuperalgebra then SupergradedBracket.superBracket p q X Y
  else SupergradedBracket.commutator X Y

lemma parityCond_gradeP2 {A : Type uA} [Ring A] (F : SplitPeirceFrame A) (X : A) :
    parityCond F false (F.gradeP2 X) := F.Gamma5_conj_gradeP2 X

lemma parityCond_gradeP1 {A : Type uA} [Ring A] (F : SplitPeirceFrame A) (X : A) :
    parityCond F true (F.gradeP1 X) := F.Gamma5_conj_gradeP1 X

lemma parityCond_grade0 {A : Type uA} [Ring A] (F : SplitPeirceFrame A) (X : A) :
    parityCond F false (F.grade0 X) := F.Gamma5_conj_grade0 X

lemma parityCond_gradeM1 {A : Type uA} [Ring A] (F : SplitPeirceFrame A) (X : A) :
    parityCond F true (F.gradeM1 X) := F.Gamma5_conj_gradeM1 X

lemma parityCond_gradeM2 {A : Type uA} [Ring A] (F : SplitPeirceFrame A) (X : A) :
    parityCond F false (F.gradeM2 X) := F.Gamma5_conj_gradeM2 X

lemma map_gradedBracket_of_eq {R : Type uR} [CommRing R]
    {A B : Type uA} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    (φ : A →ₙₐ[R] B) {s₁ s₂ : Bool} (hs : s₁ = s₂) (p q : Bool) (X Y : A) :
    φ (gradedBracket s₁ p q X Y) = gradedBracket s₂ p q (φ X) (φ Y) := by
  subst hs
  unfold gradedBracket SupergradedBracket.superBracket
    SupergradedBracket.anticommutator SupergradedBracket.commutator
  cases s₁ <;> cases p <;> cases q <;>
    simp only [Bool.and_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true, map_add, map_mul,
      nua_map_sub]

/-- Object of the 5-graded superalgebra template category over `R`. -/
structure FiveGradedObj (R : Type uR) [CommRing R] where
  A : Type uA
  [ringInst : Ring A]
  [algInst : Algebra R A]
  frame : SplitPeirceFrame A
  sub : Submodule R A
  isSuperalgebra : Bool
  gradeP2_mem : ∀ {X : A}, X ∈ sub → frame.gradeP2 X ∈ sub
  gradeP1_mem : ∀ {X : A}, X ∈ sub → frame.gradeP1 X ∈ sub
  grade0_mem  : ∀ {X : A}, X ∈ sub → frame.grade0 X ∈ sub
  gradeM1_mem : ∀ {X : A}, X ∈ sub → frame.gradeM1 X ∈ sub
  gradeM2_mem : ∀ {X : A}, X ∈ sub → frame.gradeM2 X ∈ sub
  bracket_mem : ∀ (p q : Bool) {X Y : A},
    X ∈ sub → Y ∈ sub → parityCond frame p X → parityCond frame q Y →
    gradedBracket isSuperalgebra p q X Y ∈ sub

attribute [instance] FiveGradedObj.ringInst FiveGradedObj.algInst

/-- Morphism in `FiveGradedObj R`: a non-unital `R`-algebra homomorphism preserving
the carrier submodule, all 5 Peirce grade projections, and the graded bracket. -/
structure FiveGradedHom {R : Type uR} [CommRing R]
    (S₁ S₂ : FiveGradedObj.{uR, uA} R) where
  toNonUnitalAlgHom : S₁.A →ₙₐ[R] S₂.A
  map_sub : ∀ {X : S₁.A}, X ∈ S₁.sub → toNonUnitalAlgHom X ∈ S₂.sub
  map_gradeP2 : ∀ {X : S₁.A}, X ∈ S₁.sub →
    toNonUnitalAlgHom (S₁.frame.gradeP2 X) = S₂.frame.gradeP2 (toNonUnitalAlgHom X)
  map_gradeP1 : ∀ {X : S₁.A}, X ∈ S₁.sub →
    toNonUnitalAlgHom (S₁.frame.gradeP1 X) = S₂.frame.gradeP1 (toNonUnitalAlgHom X)
  map_grade0 : ∀ {X : S₁.A}, X ∈ S₁.sub →
    toNonUnitalAlgHom (S₁.frame.grade0 X) = S₂.frame.grade0 (toNonUnitalAlgHom X)
  map_gradeM1 : ∀ {X : S₁.A}, X ∈ S₁.sub →
    toNonUnitalAlgHom (S₁.frame.gradeM1 X) = S₂.frame.gradeM1 (toNonUnitalAlgHom X)
  map_gradeM2 : ∀ {X : S₁.A}, X ∈ S₁.sub →
    toNonUnitalAlgHom (S₁.frame.gradeM2 X) = S₂.frame.gradeM2 (toNonUnitalAlgHom X)
  compat_bracket : ∀ (p q : Bool) {X Y : S₁.A},
    X ∈ S₁.sub → Y ∈ S₁.sub →
    parityCond S₁.frame p X → parityCond S₁.frame q Y →
    toNonUnitalAlgHom (gradedBracket S₁.isSuperalgebra p q X Y) =
      gradedBracket S₂.isSuperalgebra p q (toNonUnitalAlgHom X) (toNonUnitalAlgHom Y)

namespace FiveGradedHom

variable {R : Type uR} [CommRing R]

@[ext]
theorem ext {S₁ S₂ : FiveGradedObj.{uR, uA} R} {f g : FiveGradedHom S₁ S₂}
    (h : f.toNonUnitalAlgHom = g.toNonUnitalAlgHom) : f = g := by
  cases f
  cases g
  simp only at h
  subst h
  rfl

/-- Every `FiveGradedHom` preserves `[Z_grade, -]` on `S₁.sub`. -/
theorem map_Z_grade_commutator {S₁ S₂ : FiveGradedObj.{uR, uA} R}
    (f : FiveGradedHom S₁ S₂) {X : S₁.A} (hX : X ∈ S₁.sub) :
    f.toNonUnitalAlgHom (SupergradedBracket.commutator S₁.frame.Z_grade X) =
      SupergradedBracket.commutator S₂.frame.Z_grade (f.toNonUnitalAlgHom X) := by
  rw [S₁.frame.Z_grade_comm_eq_weighted_sum X, S₂.frame.Z_grade_comm_eq_weighted_sum]
  simp only [nua_map_sub, map_add, nua_map_zsmul, f.map_gradeP2 hX, f.map_gradeP1 hX,
    f.map_gradeM1 hX, f.map_gradeM2 hX]

/-- Every `FiveGradedHom` preserves `Z_grade` eigenvalues on `S₁.sub`. -/
theorem map_Z_grade_eigenvalue {S₁ S₂ : FiveGradedObj.{uR, uA} R}
    (f : FiveGradedHom S₁ S₂) (k : ℤ) {X : S₁.A} (hX : X ∈ S₁.sub)
    (hk : SupergradedBracket.commutator S₁.frame.Z_grade X = k • X) :
    SupergradedBracket.commutator S₂.frame.Z_grade (f.toNonUnitalAlgHom X) =
      k • (f.toNonUnitalAlgHom X) := by
  rw [← f.map_Z_grade_commutator hX, hk, nua_map_zsmul]

/-- Every `FiveGradedHom` preserves `Γ₅`-conjugation on `S₁.sub`. -/
theorem map_Gamma5_conj {S₁ S₂ : FiveGradedObj.{uR, uA} R}
    (f : FiveGradedHom S₁ S₂) {X : S₁.A} (hX : X ∈ S₁.sub) :
    f.toNonUnitalAlgHom (S₁.frame.Gamma5 * X * S₁.frame.Gamma5) =
      S₂.frame.Gamma5 * f.toNonUnitalAlgHom X * S₂.frame.Gamma5 := by
  rw [S₁.frame.Gamma5_conj_eq_graded_sign X, S₂.frame.Gamma5_conj_eq_graded_sign]
  simp only [map_add, nua_map_sub, f.map_gradeP2 hX, f.map_gradeP1 hX,
    f.map_grade0 hX, f.map_gradeM1 hX, f.map_gradeM2 hX]

/-- Every `FiveGradedHom` preserves `Γ₅`-parity homogeneity on `S₁.sub`. -/
theorem map_parityCond {S₁ S₂ : FiveGradedObj.{uR, uA} R}
    (f : FiveGradedHom S₁ S₂) (p : Bool) {X : S₁.A} (hX : X ∈ S₁.sub)
    (hp : parityCond S₁.frame p X) :
    parityCond S₂.frame p (f.toNonUnitalAlgHom X) := by
  unfold parityCond at hp ⊢
  cases p
  · simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
    rw [← f.map_Gamma5_conj hX, hp]
  · simp only [↓reduceIte] at hp ⊢
    rw [← f.map_Gamma5_conj hX, hp, nua_map_neg]

/-- Identity morphism in `FiveGradedObj R`. -/
def id (S : FiveGradedObj.{uR, uA} R) : FiveGradedHom S S where
  toNonUnitalAlgHom := NonUnitalAlgHom.id R S.A
  map_sub := fun hX => hX
  map_gradeP2 := fun _ => rfl
  map_gradeP1 := fun _ => rfl
  map_grade0  := fun _ => rfl
  map_gradeM1 := fun _ => rfl
  map_gradeM2 := fun _ => rfl
  compat_bracket := fun _ _ {_ _} _ _ _ _ => rfl

/-- Composition of morphisms in `FiveGradedObj R`. -/
def comp {S₁ S₂ S₃ : FiveGradedObj.{uR, uA} R}
    (f : FiveGradedHom S₁ S₂) (g : FiveGradedHom S₂ S₃) : FiveGradedHom S₁ S₃ where
  toNonUnitalAlgHom := g.toNonUnitalAlgHom.comp f.toNonUnitalAlgHom
  map_sub := fun hX => g.map_sub (f.map_sub hX)
  map_gradeP2 := fun hX => by
    simp only [NonUnitalAlgHom.comp_apply]
    rw [f.map_gradeP2 hX, g.map_gradeP2 (f.map_sub hX)]
  map_gradeP1 := fun hX => by
    simp only [NonUnitalAlgHom.comp_apply]
    rw [f.map_gradeP1 hX, g.map_gradeP1 (f.map_sub hX)]
  map_grade0 := fun hX => by
    simp only [NonUnitalAlgHom.comp_apply]
    rw [f.map_grade0 hX, g.map_grade0 (f.map_sub hX)]
  map_gradeM1 := fun hX => by
    simp only [NonUnitalAlgHom.comp_apply]
    rw [f.map_gradeM1 hX, g.map_gradeM1 (f.map_sub hX)]
  map_gradeM2 := fun hX => by
    simp only [NonUnitalAlgHom.comp_apply]
    rw [f.map_gradeM2 hX, g.map_gradeM2 (f.map_sub hX)]
  compat_bracket := fun p q {X Y} hX hY hp hq => by
    simp only [NonUnitalAlgHom.comp_apply]
    rw [f.compat_bracket p q hX hY hp hq,
      g.compat_bracket p q (f.map_sub hX) (f.map_sub hY)
        (f.map_parityCond p hX hp) (f.map_parityCond q hY hq)]

end FiveGradedHom

/-- Native Mathlib `CategoryTheory.Category` instance on 5-graded superalgebras over `R`. -/
instance instCategoryFiveGradedObj (R : Type uR) [CommRing R] :
    CategoryTheory.Category.{uA, max uR (uA + 1)} (FiveGradedObj.{uR, uA} R) where
  Hom S₁ S₂ := FiveGradedHom S₁ S₂
  id S := FiveGradedHom.id S
  comp f g := FiveGradedHom.comp f g
  id_comp _ := by
    apply FiveGradedHom.ext
    ext x
    rfl
  comp_id _ := by
    apply FiveGradedHom.ext
    ext x
    rfl
  assoc _ _ _ := by
    apply FiveGradedHom.ext
    ext x
    rfl

/-! ## 4. Three-Sector Reduction and `ThreeSectorRealization` -/

/-- The full ambient 5-graded algebra `gl(p₊ | p₀ | p₋)` as an object of `FiveGradedObj R`. -/
@[reducible]
def glThreeSectorObj (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R]
    (isSuper : Bool := true) : FiveGradedObj.{uR, uR} R where
  A := GLThreeSector pPlus pZero pMinus R
  frame := threeSectorFrame pPlus pZero pMinus R
  sub := ⊤
  isSuperalgebra := isSuper
  gradeP2_mem := fun _ => Submodule.mem_top
  gradeP1_mem := fun _ => Submodule.mem_top
  grade0_mem  := fun _ => Submodule.mem_top
  gradeM1_mem := fun _ => Submodule.mem_top
  gradeM2_mem := fun _ => Submodule.mem_top
  bracket_mem := fun _ _ {_ _} _ _ _ _ => Submodule.mem_top

/-- Faithful realization of a 5-graded object `S` inside `gl(p₊ | p₀ | p₋)`. -/
structure ThreeSectorRealization {R : Type uR} [CommRing R]
    (S : FiveGradedObj.{uR, uR} R) (pPlus pZero pMinus : ℕ) where
  hom : S ⟶ glThreeSectorObj pPlus pZero pMinus R S.isSuperalgebra
  injective : Function.Injective hom.toNonUnitalAlgHom

instance (R : Type uR) [CommRing R] : Inhabited (FiveGradedObj.{uR, uR} R) where
  default := glThreeSectorObj 1 1 1 R true

/-- Concrete non-degenerate `FiveGradedObj` witness over `ℤ`. -/
def witnessFiveGradedObj : FiveGradedObj ℤ := glThreeSectorObj 1 1 1 ℤ true

/-- Concrete non-degenerate `FiveGradedHom` witness over `ℤ`. -/
def witnessFiveGradedHom : FiveGradedHom witnessFiveGradedObj witnessFiveGradedObj :=
  FiveGradedHom.id witnessFiveGradedObj

/-- Concrete non-degenerate `ThreeSectorRealization` witness over `ℤ`. -/
def witnessThreeSectorRealization :
    ThreeSectorRealization witnessFiveGradedObj 1 1 1 :=
  { hom := FiveGradedHom.id witnessFiveGradedObj
    injective := Function.injective_id }

/-- Canonical inclusion of a closed submodule of `GLThreeSector pPlus pZero pMinus R`
as a `FiveGradedObj R`. -/
@[reducible]
def subalgebraThreeSectorObj (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R]
    (isSuper : Bool) (sub : Submodule R (GLThreeSector pPlus pZero pMinus R))
    (hP2 : ∀ {X}, X ∈ sub → (threeSectorFrame pPlus pZero pMinus R).gradeP2 X ∈ sub)
    (hP1 : ∀ {X}, X ∈ sub → (threeSectorFrame pPlus pZero pMinus R).gradeP1 X ∈ sub)
    (h0  : ∀ {X}, X ∈ sub → (threeSectorFrame pPlus pZero pMinus R).grade0 X ∈ sub)
    (hM1 : ∀ {X}, X ∈ sub → (threeSectorFrame pPlus pZero pMinus R).gradeM1 X ∈ sub)
    (hM2 : ∀ {X}, X ∈ sub → (threeSectorFrame pPlus pZero pMinus R).gradeM2 X ∈ sub)
    (hBr : ∀ (p q : Bool) {X Y}, X ∈ sub → Y ∈ sub →
      parityCond (threeSectorFrame pPlus pZero pMinus R) p X →
      parityCond (threeSectorFrame pPlus pZero pMinus R) q Y →
      gradedBracket isSuper p q X Y ∈ sub) : FiveGradedObj.{uR, uR} R where
  A := GLThreeSector pPlus pZero pMinus R
  frame := threeSectorFrame pPlus pZero pMinus R
  sub := sub
  isSuperalgebra := isSuper
  gradeP2_mem := hP2
  gradeP1_mem := hP1
  grade0_mem  := h0
  gradeM1_mem := hM1
  gradeM2_mem := hM2
  bracket_mem := hBr

/-- Canonical `ThreeSectorRealization` for any subalgebra constructed over `GLThreeSector`. -/
def subalgebraThreeSectorRealization (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R]
    (isSuper : Bool) (sub : Submodule R (GLThreeSector pPlus pZero pMinus R))
    (hP2 : ∀ {X}, X ∈ sub → (threeSectorFrame pPlus pZero pMinus R).gradeP2 X ∈ sub)
    (hP1 : ∀ {X}, X ∈ sub → (threeSectorFrame pPlus pZero pMinus R).gradeP1 X ∈ sub)
    (h0  : ∀ {X}, X ∈ sub → (threeSectorFrame pPlus pZero pMinus R).grade0 X ∈ sub)
    (hM1 : ∀ {X}, X ∈ sub → (threeSectorFrame pPlus pZero pMinus R).gradeM1 X ∈ sub)
    (hM2 : ∀ {X}, X ∈ sub → (threeSectorFrame pPlus pZero pMinus R).gradeM2 X ∈ sub)
    (hBr : ∀ (p q : Bool) {X Y}, X ∈ sub → Y ∈ sub →
      parityCond (threeSectorFrame pPlus pZero pMinus R) p X →
      parityCond (threeSectorFrame pPlus pZero pMinus R) q Y →
      gradedBracket isSuper p q X Y ∈ sub) :
    ThreeSectorRealization
      (subalgebraThreeSectorObj pPlus pZero pMinus R isSuper sub hP2 hP1 h0 hM1 hM2 hBr)
      pPlus pZero pMinus where
  hom :=
    { toNonUnitalAlgHom := NonUnitalAlgHom.id R (GLThreeSector pPlus pZero pMinus R)
      map_sub := fun _ => Submodule.mem_top
      map_gradeP2 := fun _ => rfl
      map_gradeP1 := fun _ => rfl
      map_grade0  := fun _ => rfl
      map_gradeM1 := fun _ => rfl
      map_gradeM2 := fun _ => rfl
      compat_bracket := fun _ _ {_ _} _ _ _ _ => rfl }
  injective := Function.injective_id

/-! ## 5. Core Split Category, Complement Functor, Dual Swap, and Universal Factorization -/

/-- Object of `CoreSplitCat R`, representing a core matrix dimension `dim : ℕ`. -/
structure CoreSplitCat (R : Type uR) [CommRing R] where
  dim : ℕ

/-- Split matrix embedding `(u, v)` with left inverse `v * u = 1`. -/
structure CoreSplitHom {R : Type uR} [CommRing R] (n m : CoreSplitCat R) where
  u : Matrix (Fin m.dim) (Fin n.dim) R
  v : Matrix (Fin n.dim) (Fin m.dim) R
  split : v * u = 1

/-- Concrete `CoreSplitCat` witness over `ℤ`. -/
def witnessCoreSplitCat : CoreSplitCat ℤ := ⟨1⟩

/-- Concrete `CoreSplitHom` witness over `ℤ`. -/
def witnessCoreSplitHom : CoreSplitHom witnessCoreSplitCat witnessCoreSplitCat :=
  { u := 1
    v := 1
    split := Matrix.one_mul 1 }

namespace CoreSplitHom

variable {R : Type uR} [CommRing R]

@[ext]
theorem ext {n m : CoreSplitCat R} {f g : CoreSplitHom n m}
    (hu : f.u = g.u) (hv : f.v = g.v) : f = g := by
  cases f
  cases g
  simp only at hu hv
  subst hu hv
  rfl

/-- Non-unital algebra homomorphism `X ↦ u * X * v` on core matrix algebras. -/
def toCoreAlgHom {n m : CoreSplitCat R} (f : CoreSplitHom n m) :
    Matrix (Fin n.dim) (Fin n.dim) R →ₙₐ[R] Matrix (Fin m.dim) (Fin m.dim) R where
  toFun X := f.u * X * f.v
  map_zero' := by simp
  map_add' X Y := by
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by simp [Matrix.mul_smul, Matrix.smul_mul]
  map_mul' X Y := by
    calc
      f.u * (X * Y) * f.v = f.u * (X * (1 * Y)) * f.v := by rw [Matrix.one_mul]
      _ = f.u * (X * ((f.v * f.u) * Y)) * f.v := by rw [f.split]
      _ = (f.u * X * f.v) * (f.u * Y * f.v) := by simp only [Matrix.mul_assoc]

end CoreSplitHom

instance instCategoryCoreSplitCat (R : Type uR) [CommRing R] :
    CategoryTheory.Category.{uR, 0} (CoreSplitCat R) where
  Hom n m := CoreSplitHom n m
  id n :=
    { u := 1
      v := 1
      split := Matrix.one_mul 1 }
  comp f g :=
    { u := g.u * f.u
      v := f.v * g.v
      split := by
        rw [Matrix.mul_assoc f.v g.v (g.u * f.u), ← Matrix.mul_assoc g.v g.u f.u,
          g.split, Matrix.one_mul, f.split] }
  id_comp f := by
    apply CoreSplitHom.ext <;> simp
  comp_id f := by
    apply CoreSplitHom.ext <;> simp
  assoc f g h := by
    apply CoreSplitHom.ext <;> simp [Matrix.mul_assoc]

section ComplementLift

variable {R : Type uR} [CommRing R] (pPlus pMinus : ℕ)

/-- Block-diagonal lift `U = diag(I_{p₊}, u, I_{p₋})` from `ThreeSectorIdx pPlus n pMinus`
to `ThreeSectorIdx pPlus m pMinus`. -/
def liftU {n m : ℕ} (u : Matrix (Fin m) (Fin n) R) :
    Matrix (ThreeSectorIdx pPlus m pMinus) (ThreeSectorIdx pPlus n pMinus) R :=
  Matrix.of fun i j =>
    match i, j with
    | Sum.inl i₁, Sum.inl j₁ => if i₁ = j₁ then 1 else 0
    | Sum.inr (Sum.inl i₀), Sum.inr (Sum.inl j₀) => u i₀ j₀
    | Sum.inr (Sum.inr i₂), Sum.inr (Sum.inr j₂) => if i₂ = j₂ then 1 else 0
    | _, _ => 0

/-- Block-diagonal lift `V = diag(I_{p₊}, v, I_{p₋})` from `ThreeSectorIdx pPlus m pMinus`
to `ThreeSectorIdx pPlus n pMinus`. -/
def liftV {n m : ℕ} (v : Matrix (Fin n) (Fin m) R) :
    Matrix (ThreeSectorIdx pPlus n pMinus) (ThreeSectorIdx pPlus m pMinus) R :=
  Matrix.of fun i j =>
    match i, j with
    | Sum.inl i₁, Sum.inl j₁ => if i₁ = j₁ then 1 else 0
    | Sum.inr (Sum.inl i₀), Sum.inr (Sum.inl j₀) => v i₀ j₀
    | Sum.inr (Sum.inr i₂), Sum.inr (Sum.inr j₂) => if i₂ = j₂ then 1 else 0
    | _, _ => 0

lemma liftV_mul_liftU {n m : ℕ} (u : Matrix (Fin m) (Fin n) R)
    (v : Matrix (Fin n) (Fin m) R) (hsplit : v * u = 1) :
    liftV pPlus pMinus v * liftU pPlus pMinus u = 1 := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  · simp [liftV, liftU, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · simp [liftV, liftU, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [liftV, liftU, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [liftV, liftU, Matrix.mul_apply, Fintype.sum_sum_type]
  · have hij := congrFun (congrFun hsplit i) j
    simpa [liftV, liftU, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using hij
  · simp [liftV, liftU, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [liftV, liftU, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [liftV, liftU, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [liftV, liftU, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

lemma liftU_one (n : ℕ) :
    liftU pPlus pMinus (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [liftU, Matrix.one_apply]

lemma liftV_one (n : ℕ) :
    liftV pPlus pMinus (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [liftV, Matrix.one_apply]

lemma liftU_mul {n m k : ℕ} (u₂ : Matrix (Fin k) (Fin m) R) (u₁ : Matrix (Fin m) (Fin n) R) :
    liftU pPlus pMinus (u₂ * u₁) = liftU pPlus pMinus u₂ * liftU pPlus pMinus u₁ := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [liftU, Matrix.mul_apply, Fintype.sum_sum_type]

lemma liftV_mul {n m k : ℕ} (v₁ : Matrix (Fin n) (Fin m) R) (v₂ : Matrix (Fin m) (Fin k) R) :
    liftV pPlus pMinus (v₁ * v₂) = liftV pPlus pMinus v₁ * liftV pPlus pMinus v₂ := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [liftV, Matrix.mul_apply, Fintype.sum_sum_type]

lemma liftU_mul_sectorPp {n m : ℕ} (u : Matrix (Fin m) (Fin n) R) :
    liftU pPlus pMinus u * sectorPp pPlus n pMinus R =
      sectorPp pPlus m pMinus R * liftU pPlus pMinus u := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [liftU, sectorPp, Matrix.mul_diagonal, Matrix.diagonal_mul]

lemma sectorPp_mul_liftV {n m : ℕ} (v : Matrix (Fin n) (Fin m) R) :
    sectorPp pPlus n pMinus R * liftV pPlus pMinus v =
      liftV pPlus pMinus v * sectorPp pPlus m pMinus R := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [liftV, sectorPp, Matrix.mul_diagonal, Matrix.diagonal_mul]

lemma liftU_mul_sectorPm {n m : ℕ} (u : Matrix (Fin m) (Fin n) R) :
    liftU pPlus pMinus u * sectorPm pPlus n pMinus R =
      sectorPm pPlus m pMinus R * liftU pPlus pMinus u := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [liftU, sectorPm, Matrix.mul_diagonal, Matrix.diagonal_mul]

lemma sectorPm_mul_liftV {n m : ℕ} (v : Matrix (Fin n) (Fin m) R) :
    sectorPm pPlus n pMinus R * liftV pPlus pMinus v =
      liftV pPlus pMinus v * sectorPm pPlus m pMinus R := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [liftV, sectorPm, Matrix.mul_diagonal, Matrix.diagonal_mul]

lemma liftU_mul_sectorP0 {n m : ℕ} (u : Matrix (Fin m) (Fin n) R) :
    liftU pPlus pMinus u * sectorP0 pPlus n pMinus R =
      sectorP0 pPlus m pMinus R * liftU pPlus pMinus u := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [liftU, sectorP0, Matrix.mul_diagonal, Matrix.diagonal_mul]

lemma sectorP0_mul_liftV {n m : ℕ} (v : Matrix (Fin n) (Fin m) R) :
    sectorP0 pPlus n pMinus R * liftV pPlus pMinus v =
      liftV pPlus pMinus v * sectorP0 pPlus m pMinus R := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [liftV, sectorP0, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Non-unital algebra homomorphism `M ↦ liftU u * M * liftV v` induced by a split core map. -/
def complementLiftAlgHom {n m : CoreSplitCat R} (f : CoreSplitHom n m) :
    GLThreeSector pPlus n.dim pMinus R →ₙₐ[R] GLThreeSector pPlus m.dim pMinus R where
  toFun M := liftU pPlus pMinus f.u * M * liftV pPlus pMinus f.v
  map_zero' := by simp
  map_add' X Y := by
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by simp [Matrix.mul_smul, Matrix.smul_mul]
  map_mul' X Y := by
    have hVU : liftV pPlus pMinus f.v * liftU pPlus pMinus f.u = 1 :=
      liftV_mul_liftU pPlus pMinus f.u f.v f.split
    calc
      liftU pPlus pMinus f.u * (X * Y) * liftV pPlus pMinus f.v
        = liftU pPlus pMinus f.u * (X * (1 * Y)) * liftV pPlus pMinus f.v := by
            rw [Matrix.one_mul]
      _ = liftU pPlus pMinus f.u * (X * ((liftV pPlus pMinus f.v * liftU pPlus pMinus f.u) * Y)) *
            liftV pPlus pMinus f.v := by rw [hVU]
      _ = (liftU pPlus pMinus f.u * X * liftV pPlus pMinus f.v) *
            (liftU pPlus pMinus f.u * Y * liftV pPlus pMinus f.v) := by
            simp only [Matrix.mul_assoc]

/-- Lift of a `CoreSplitHom` to a `FiveGradedHom` between ambient three-sector objects. -/
def complementLiftHom (isSuper : Bool := true) {n m : CoreSplitCat R} (f : CoreSplitHom n m) :
    glThreeSectorObj pPlus n.dim pMinus R isSuper ⟶
      glThreeSectorObj pPlus m.dim pMinus R isSuper where
  toNonUnitalAlgHom := complementLiftAlgHom pPlus pMinus f
  map_sub := fun _ => Submodule.mem_top
  map_gradeP2 := fun {M} _ => by
    simp only [complementLiftAlgHom, SplitPeirceFrame.gradeP2, threeSectorFrame]
    calc
      liftU pPlus pMinus f.u * (sectorPp pPlus n.dim pMinus R * M * sectorPm pPlus n.dim pMinus R) *
          liftV pPlus pMinus f.v
        = (liftU pPlus pMinus f.u * sectorPp pPlus n.dim pMinus R) * M *
            (sectorPm pPlus n.dim pMinus R * liftV pPlus pMinus f.v) := by
            simp only [Matrix.mul_assoc]
      _ = (sectorPp pPlus m.dim pMinus R * liftU pPlus pMinus f.u) * M *
            (liftV pPlus pMinus f.v * sectorPm pPlus m.dim pMinus R) := by
            rw [liftU_mul_sectorPp, sectorPm_mul_liftV]
      _ = sectorPp pPlus m.dim pMinus R *
            (liftU pPlus pMinus f.u * M * liftV pPlus pMinus f.v) *
            sectorPm pPlus m.dim pMinus R := by
            simp only [Matrix.mul_assoc]
  map_gradeP1 := fun {M} _ => by
    simp only [complementLiftAlgHom, SplitPeirceFrame.gradeP1, threeSectorFrame_P0]
    change liftU pPlus pMinus f.u *
        (sectorPp pPlus n.dim pMinus R * M * sectorP0 pPlus n.dim pMinus R +
         sectorP0 pPlus n.dim pMinus R * M * sectorPm pPlus n.dim pMinus R) *
        liftV pPlus pMinus f.v =
      sectorPp pPlus m.dim pMinus R *
        (liftU pPlus pMinus f.u * M * liftV pPlus pMinus f.v) *
        sectorP0 pPlus m.dim pMinus R +
      sectorP0 pPlus m.dim pMinus R *
        (liftU pPlus pMinus f.u * M * liftV pPlus pMinus f.v) *
        sectorPm pPlus m.dim pMinus R
    rw [Matrix.mul_add, Matrix.add_mul]
    have h1 : liftU pPlus pMinus f.u *
        (sectorPp pPlus n.dim pMinus R * M * sectorP0 pPlus n.dim pMinus R) *
        liftV pPlus pMinus f.v =
        sectorPp pPlus m.dim pMinus R *
          (liftU pPlus pMinus f.u * M * liftV pPlus pMinus f.v) *
          sectorP0 pPlus m.dim pMinus R := by
      calc
        liftU pPlus pMinus f.u * (sectorPp pPlus n.dim pMinus R * M * sectorP0 pPlus n.dim pMinus R) *
            liftV pPlus pMinus f.v
          = (liftU pPlus pMinus f.u * sectorPp pPlus n.dim pMinus R) * M *
              (sectorP0 pPlus n.dim pMinus R * liftV pPlus pMinus f.v) := by
              simp only [Matrix.mul_assoc]
        _ = (sectorPp pPlus m.dim pMinus R * liftU pPlus pMinus f.u) * M *
              (liftV pPlus pMinus f.v * sectorP0 pPlus m.dim pMinus R) := by
              rw [liftU_mul_sectorPp, sectorP0_mul_liftV]
        _ = sectorPp pPlus m.dim pMinus R *
              (liftU pPlus pMinus f.u * M * liftV pPlus pMinus f.v) *
              sectorP0 pPlus m.dim pMinus R := by
              simp only [Matrix.mul_assoc]
    have h2 : liftU pPlus pMinus f.u *
        (sectorP0 pPlus n.dim pMinus R * M * sectorPm pPlus n.dim pMinus R) *
        liftV pPlus pMinus f.v =
        sectorP0 pPlus m.dim pMinus R *
          (liftU pPlus pMinus f.u * M * liftV pPlus pMinus f.v) *
          sectorPm pPlus m.dim pMinus R := by
      calc
        liftU pPlus pMinus f.u * (sectorP0 pPlus n.dim pMinus R * M * sectorPm pPlus n.dim pMinus R) *
            liftV pPlus pMinus f.v
          = (liftU pPlus pMinus f.u * sectorP0 pPlus n.dim pMinus R) * M *
              (sectorPm pPlus n.dim pMinus R * liftV pPlus pMinus f.v) := by
              simp only [Matrix.mul_assoc]
        _ = (sectorP0 pPlus m.dim pMinus R * liftU pPlus pMinus f.u) * M *
              (liftV pPlus pMinus f.v * sectorPm pPlus m.dim pMinus R) := by
              rw [liftU_mul_sectorP0, sectorPm_mul_liftV]
        _ = sectorP0 pPlus m.dim pMinus R *
              (liftU pPlus pMinus f.u * M * liftV pPlus pMinus f.v) *
              sectorPm pPlus m.dim pMinus R := by
              simp only [Matrix.mul_assoc]
    rw [h1, h2]
  map_grade0 := fun {M} _ => by
    simp only [complementLiftAlgHom, SplitPeirceFrame.grade0, threeSectorFrame_P0]
    change liftU pPlus pMinus f.u *
        (sectorPp pPlus n.dim pMinus R * M * sectorPp pPlus n.dim pMinus R +
         sectorP0 pPlus n.dim pMinus R * M * sectorP0 pPlus n.dim pMinus R +
         sectorPm pPlus n.dim pMinus R * M * sectorPm pPlus n.dim pMinus R) *
        liftV pPlus pMinus f.v =
      sectorPp pPlus m.dim pMinus R *
        (liftU pPlus pMinus f.u * M * liftV pPlus pMinus f.v) *
        sectorPp pPlus m.dim pMinus R +
      sectorP0 pPlus m.dim pMinus R *
        (liftU pPlus pMinus f.u * M * liftV pPlus pMinus f.v) *
        sectorP0 pPlus m.dim pMinus R +
      sectorPm pPlus m.dim pMinus R *
        (liftU pPlus pMinus f.u * M * liftV pPlus pMinus f.v) *
        sectorPm pPlus m.dim pMinus R
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    have h1 : liftU pPlus pMinus f.u *
        (sectorPp pPlus n.dim pMinus R * M * sectorPp pPlus n.dim pMinus R) *
        liftV pPlus pMinus f.v =
        sectorPp pPlus m.dim pMinus R *
          (liftU pPlus pMinus f.u * M * liftV pPlus pMinus f.v) *
          sectorPp pPlus m.dim pMinus R := by
      calc
        liftU pPlus pMinus f.u * (sectorPp pPlus n.dim pMinus R * M * sectorPp pPlus n.dim pMinus R) *
            liftV pPlus pMinus f.v
          = (liftU pPlus pMinus f.u * sectorPp pPlus n.dim pMinus R) * M *
              (sectorPp pPlus n.dim pMinus R * liftV pPlus pMinus f.v) := by
              simp only [Matrix.mul_assoc]
        _ = (sectorPp pPlus m.dim pMinus R * liftU pPlus pMinus f.u) * M *
              (liftV pPlus pMinus f.v * sectorPp pPlus m.dim pMinus R) := by
              rw [liftU_mul_sectorPp, sectorPp_mul_liftV]
        _ = sectorPp pPlus m.dim pMinus R *
              (liftU pPlus pMinus f.u * M * liftV pPlus pMinus f.v) *
              sectorPp pPlus m.dim pMinus R := by
              simp only [Matrix.mul_assoc]
    have h2 : liftU pPlus pMinus f.u *
        (sectorP0 pPlus n.dim pMinus R * M * sectorP0 pPlus n.dim pMinus R) *
        liftV pPlus pMinus f.v =
        sectorP0 pPlus m.dim pMinus R *
          (liftU pPlus pMinus f.u * M * liftV pPlus pMinus f.v) *
          sectorP0 pPlus m.dim pMinus R := by
      calc
        liftU pPlus pMinus f.u * (sectorP0 pPlus n.dim pMinus R * M * sectorP0 pPlus n.dim pMinus R) *
            liftV pPlus pMinus f.v
          = (liftU pPlus pMinus f.u * sectorP0 pPlus n.dim pMinus R) * M *
              (sectorP0 pPlus n.dim pMinus R * liftV pPlus pMinus f.v) := by
              simp only [Matrix.mul_assoc]
        _ = (sectorP0 pPlus m.dim pMinus R * liftU pPlus pMinus f.u) * M *
              (liftV pPlus pMinus f.v * sectorP0 pPlus m.dim pMinus R) := by
              rw [liftU_mul_sectorP0, sectorP0_mul_liftV]
        _ = sectorP0 pPlus m.dim pMinus R *
              (liftU pPlus pMinus f.u * M * liftV pPlus pMinus f.v) *
              sectorP0 pPlus m.dim pMinus R := by
              simp only [Matrix.mul_assoc]
    have h3 : liftU pPlus pMinus f.u *
        (sectorPm pPlus n.dim pMinus R * M * sectorPm pPlus n.dim pMinus R) *
        liftV pPlus pMinus f.v =
        sectorPm pPlus m.dim pMinus R *
          (liftU pPlus pMinus f.u * M * liftV pPlus pMinus f.v) *
          sectorPm pPlus m.dim pMinus R := by
      calc
        liftU pPlus pMinus f.u * (sectorPm pPlus n.dim pMinus R * M * sectorPm pPlus n.dim pMinus R) *
            liftV pPlus pMinus f.v
          = (liftU pPlus pMinus f.u * sectorPm pPlus n.dim pMinus R) * M *
              (sectorPm pPlus n.dim pMinus R * liftV pPlus pMinus f.v) := by
              simp only [Matrix.mul_assoc]
        _ = (sectorPm pPlus m.dim pMinus R * liftU pPlus pMinus f.u) * M *
              (liftV pPlus pMinus f.v * sectorPm pPlus m.dim pMinus R) := by
              rw [liftU_mul_sectorPm, sectorPm_mul_liftV]
        _ = sectorPm pPlus m.dim pMinus R *
              (liftU pPlus pMinus f.u * M * liftV pPlus pMinus f.v) *
              sectorPm pPlus m.dim pMinus R := by
              simp only [Matrix.mul_assoc]
    rw [h1, h2, h3]
  map_gradeM1 := fun {M} _ => by
    simp only [complementLiftAlgHom, SplitPeirceFrame.gradeM1, threeSectorFrame_P0]
    change liftU pPlus pMinus f.u *
        (sectorP0 pPlus n.dim pMinus R * M * sectorPp pPlus n.dim pMinus R +
         sectorPm pPlus n.dim pMinus R * M * sectorP0 pPlus n.dim pMinus R) *
        liftV pPlus pMinus f.v =
      sectorP0 pPlus m.dim pMinus R *
        (liftU pPlus pMinus f.u * M * liftV pPlus pMinus f.v) *
        sectorPp pPlus m.dim pMinus R +
      sectorPm pPlus m.dim pMinus R *
        (liftU pPlus pMinus f.u * M * liftV pPlus pMinus f.v) *
        sectorP0 pPlus m.dim pMinus R
    rw [Matrix.mul_add, Matrix.add_mul]
    have h1 : liftU pPlus pMinus f.u *
        (sectorP0 pPlus n.dim pMinus R * M * sectorPp pPlus n.dim pMinus R) *
        liftV pPlus pMinus f.v =
        sectorP0 pPlus m.dim pMinus R *
          (liftU pPlus pMinus f.u * M * liftV pPlus pMinus f.v) *
          sectorPp pPlus m.dim pMinus R := by
      calc
        liftU pPlus pMinus f.u * (sectorP0 pPlus n.dim pMinus R * M * sectorPp pPlus n.dim pMinus R) *
            liftV pPlus pMinus f.v
          = (liftU pPlus pMinus f.u * sectorP0 pPlus n.dim pMinus R) * M *
              (sectorPp pPlus n.dim pMinus R * liftV pPlus pMinus f.v) := by
              simp only [Matrix.mul_assoc]
        _ = (sectorP0 pPlus m.dim pMinus R * liftU pPlus pMinus f.u) * M *
              (liftV pPlus pMinus f.v * sectorPp pPlus m.dim pMinus R) := by
              rw [liftU_mul_sectorP0, sectorPp_mul_liftV]
        _ = sectorP0 pPlus m.dim pMinus R *
              (liftU pPlus pMinus f.u * M * liftV pPlus pMinus f.v) *
              sectorPp pPlus m.dim pMinus R := by
              simp only [Matrix.mul_assoc]
    have h2 : liftU pPlus pMinus f.u *
        (sectorPm pPlus n.dim pMinus R * M * sectorP0 pPlus n.dim pMinus R) *
        liftV pPlus pMinus f.v =
        sectorPm pPlus m.dim pMinus R *
          (liftU pPlus pMinus f.u * M * liftV pPlus pMinus f.v) *
          sectorP0 pPlus m.dim pMinus R := by
      calc
        liftU pPlus pMinus f.u * (sectorPm pPlus n.dim pMinus R * M * sectorP0 pPlus n.dim pMinus R) *
            liftV pPlus pMinus f.v
          = (liftU pPlus pMinus f.u * sectorPm pPlus n.dim pMinus R) * M *
              (sectorP0 pPlus n.dim pMinus R * liftV pPlus pMinus f.v) := by
              simp only [Matrix.mul_assoc]
        _ = (sectorPm pPlus m.dim pMinus R * liftU pPlus pMinus f.u) * M *
              (liftV pPlus pMinus f.v * sectorP0 pPlus m.dim pMinus R) := by
              rw [liftU_mul_sectorPm, sectorP0_mul_liftV]
        _ = sectorPm pPlus m.dim pMinus R *
              (liftU pPlus pMinus f.u * M * liftV pPlus pMinus f.v) *
              sectorP0 pPlus m.dim pMinus R := by
              simp only [Matrix.mul_assoc]
    rw [h1, h2]
  map_gradeM2 := fun {M} _ => by
    simp only [complementLiftAlgHom, SplitPeirceFrame.gradeM2, threeSectorFrame]
    calc
      liftU pPlus pMinus f.u * (sectorPm pPlus n.dim pMinus R * M * sectorPp pPlus n.dim pMinus R) *
          liftV pPlus pMinus f.v
        = (liftU pPlus pMinus f.u * sectorPm pPlus n.dim pMinus R) * M *
            (sectorPp pPlus n.dim pMinus R * liftV pPlus pMinus f.v) := by
            simp only [Matrix.mul_assoc]
      _ = (sectorPm pPlus m.dim pMinus R * liftU pPlus pMinus f.u) * M *
            (liftV pPlus pMinus f.v * sectorPp pPlus m.dim pMinus R) := by
            rw [liftU_mul_sectorPm, sectorPp_mul_liftV]
      _ = sectorPm pPlus m.dim pMinus R *
            (liftU pPlus pMinus f.u * M * liftV pPlus pMinus f.v) *
            sectorPp pPlus m.dim pMinus R := by
            simp only [Matrix.mul_assoc]
  compat_bracket := fun p q {_ _} _ _ _ _ =>
    map_gradedBracket_of_eq (complementLiftAlgHom pPlus pMinus f) rfl p q _ _

end ComplementLift

/-- Functorial complement map `CoreSplitCat R ⥤ FiveGradedObj R`, embedding core matrix
algebras and their split embeddings into the central `P₀` corner of `gl(p₊ | n | p₋)`. -/
def complementFunctor (R : Type uR) [CommRing R] (pPlus pMinus : ℕ)
    (isSuper : Bool := true) : CoreSplitCat R ⥤ FiveGradedObj.{uR, uR} R where
  obj n := glThreeSectorObj pPlus n.dim pMinus R isSuper
  map f := complementLiftHom pPlus pMinus isSuper f
  map_id n := by
    apply FiveGradedHom.ext
    ext M i j
    simp [complementLiftHom, complementLiftAlgHom, CategoryStruct.id,
      liftU_one, liftV_one, FiveGradedHom.id]
  map_comp f g := by
    apply FiveGradedHom.ext
    ext M i j
    simp only [CategoryStruct.comp, FiveGradedHom.comp, NonUnitalAlgHom.comp_apply,
      complementLiftHom, complementLiftAlgHom, NonUnitalAlgHom.coe_mk]
    rw [liftU_mul, liftV_mul]
    simp only [Matrix.mul_assoc]

/-- Canonical non-unital embedding `coreInclusion : M_{p₀}(R) →ₙₐ[R] gl(p₊ | p₀ | p₋)`
placing core operators into the `P₀ · P₀` corner of `grade0`. -/
def coreInclusion (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R] :
    Matrix (Fin pZero) (Fin pZero) R →ₙₐ[R] GLThreeSector pPlus pZero pMinus R where
  toFun X := Matrix.of fun i j =>
    match i, j with
    | Sum.inr (Sum.inl i₀), Sum.inr (Sum.inl j₀) => X i₀ j₀
    | _, _ => 0
  map_zero' := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;> simp
  map_add' X Y := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;> simp
  map_smul' r X := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;> simp
  map_mul' X Y := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- Linear extraction of the central `P₀`-corner block `X ↦ X_{00}`. -/
def extractCore (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R] :
    GLThreeSector pPlus pZero pMinus R →ₗ[R] Matrix (Fin pZero) (Fin pZero) R where
  toFun M := Matrix.of fun i j => M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma extractCore_apply (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R]
    (M : GLThreeSector pPlus pZero pMinus R) (i j : Fin pZero) :
    extractCore pPlus pZero pMinus R M i j = M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) := rfl

@[simp]
theorem extractCore_coreInclusion (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R]
    (X : Matrix (Fin pZero) (Fin pZero) R) :
    extractCore pPlus pZero pMinus R (coreInclusion pPlus pZero pMinus R X) = X := by
  ext i j
  rfl

theorem coreInclusion_P0_mul_P0 (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R]
    (X : Matrix (Fin pZero) (Fin pZero) R) :
    sectorP0 pPlus pZero pMinus R * coreInclusion pPlus pZero pMinus R X *
      sectorP0 pPlus pZero pMinus R = coreInclusion pPlus pZero pMinus R X := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [sectorP0, coreInclusion, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem coreInclusion_mem_grade0 (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R]
    (X : Matrix (Fin pZero) (Fin pZero) R) :
    (threeSectorFrame pPlus pZero pMinus R).grade0 (coreInclusion pPlus pZero pMinus R X) =
      coreInclusion pPlus pZero pMinus R X := by
  unfold SplitPeirceFrame.grade0
  rw [threeSectorFrame_P0]
  have hPp : sectorPp pPlus pZero pMinus R * coreInclusion pPlus pZero pMinus R X = 0 := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [sectorPp, coreInclusion, Matrix.diagonal_mul]
  have hPm : sectorPm pPlus pZero pMinus R * coreInclusion pPlus pZero pMinus R X = 0 := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [sectorPm, coreInclusion, Matrix.diagonal_mul]
  change sectorPp pPlus pZero pMinus R * coreInclusion pPlus pZero pMinus R X *
      sectorPp pPlus pZero pMinus R +
    sectorP0 pPlus pZero pMinus R * coreInclusion pPlus pZero pMinus R X *
      sectorP0 pPlus pZero pMinus R +
    sectorPm pPlus pZero pMinus R * coreInclusion pPlus pZero pMinus R X *
      sectorPm pPlus pZero pMinus R = coreInclusion pPlus pZero pMinus R X
  simp only [hPp, hPm, zero_mul, zero_add, add_zero, coreInclusion_P0_mul_P0]

theorem coreInclusion_annihilates_Pp_left (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R]
    (X : Matrix (Fin pZero) (Fin pZero) R) :
    sectorPp pPlus pZero pMinus R * coreInclusion pPlus pZero pMinus R X = 0 := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [sectorPp, coreInclusion, Matrix.diagonal_mul]

theorem coreInclusion_annihilates_Pp_right (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R]
    (X : Matrix (Fin pZero) (Fin pZero) R) :
    coreInclusion pPlus pZero pMinus R X * sectorPp pPlus pZero pMinus R = 0 := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [sectorPp, coreInclusion, Matrix.mul_diagonal]

theorem coreInclusion_annihilates_Pm_left (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R]
    (X : Matrix (Fin pZero) (Fin pZero) R) :
    sectorPm pPlus pZero pMinus R * coreInclusion pPlus pZero pMinus R X = 0 := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [sectorPm, coreInclusion, Matrix.diagonal_mul]

theorem coreInclusion_annihilates_Pm_right (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R]
    (X : Matrix (Fin pZero) (Fin pZero) R) :
    coreInclusion pPlus pZero pMinus R X * sectorPm pPlus pZero pMinus R = 0 := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [sectorPm, coreInclusion, Matrix.mul_diagonal]

theorem coreInclusion_comm_Z_grade (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R]
    (X : Matrix (Fin pZero) (Fin pZero) R) :
    Z_grade pPlus pZero pMinus R * coreInclusion pPlus pZero pMinus R X =
      coreInclusion pPlus pZero pMinus R X * Z_grade pPlus pZero pMinus R := by
  unfold Z_grade SplitPeirceFrame.Z_grade
  simp only [threeSectorFrame, sub_mul, mul_sub,
    coreInclusion_annihilates_Pp_left, coreInclusion_annihilates_Pm_left,
    coreInclusion_annihilates_Pp_right, coreInclusion_annihilates_Pm_right]

theorem coreInclusion_comm_Gamma5 (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R]
    (X : Matrix (Fin pZero) (Fin pZero) R) :
    Gamma5 pPlus pZero pMinus R * coreInclusion pPlus pZero pMinus R X =
      coreInclusion pPlus pZero pMinus R X * Gamma5 pPlus pZero pMinus R := by
  unfold Gamma5 SplitPeirceFrame.Gamma5
  rw [threeSectorFrame_P0]
  simp only [threeSectorFrame, add_mul, sub_mul, mul_add, mul_sub,
    coreInclusion_annihilates_Pp_left, coreInclusion_annihilates_Pm_left,
    coreInclusion_annihilates_Pp_right, coreInclusion_annihilates_Pm_right]
  have hL : sectorP0 pPlus pZero pMinus R * coreInclusion pPlus pZero pMinus R X =
      coreInclusion pPlus pZero pMinus R X := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [sectorP0, coreInclusion, Matrix.diagonal_mul]
  have hR : coreInclusion pPlus pZero pMinus R X * sectorP0 pPlus pZero pMinus R =
      coreInclusion pPlus pZero pMinus R X := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [sectorP0, coreInclusion, Matrix.mul_diagonal]
  rw [hL, hR]

theorem grade0_sector_decomposition (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R]
    (M : GLThreeSector pPlus pZero pMinus R)
    (hM : (threeSectorFrame pPlus pZero pMinus R).grade0 M = M) :
    M = sectorPp pPlus pZero pMinus R * M * sectorPp pPlus pZero pMinus R +
      coreInclusion pPlus pZero pMinus R (extractCore pPlus pZero pMinus R M) +
      sectorPm pPlus pZero pMinus R * M * sectorPm pPlus pZero pMinus R := by
  have hP0 : sectorP0 pPlus pZero pMinus R * M * sectorP0 pPlus pZero pMinus R =
      coreInclusion pPlus pZero pMinus R (extractCore pPlus pZero pMinus R M) := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [sectorP0, coreInclusion, Matrix.mul_diagonal, Matrix.diagonal_mul]
  conv_lhs => rw [← hM]
  unfold SplitPeirceFrame.grade0
  rw [threeSectorFrame_P0, hP0]
  rfl

/-- Uniqueness of the core block in a `grade0` three-sector decomposition. -/
theorem extractCore_of_grade0_split (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R]
    (M₁ M₂ : GLThreeSector pPlus pZero pMinus R) (Y : Matrix (Fin pZero) (Fin pZero) R) :
    extractCore pPlus pZero pMinus R
      (sectorPp pPlus pZero pMinus R * M₁ * sectorPp pPlus pZero pMinus R +
        coreInclusion pPlus pZero pMinus R Y +
        sectorPm pPlus pZero pMinus R * M₂ * sectorPm pPlus pZero pMinus R) = Y := by
  ext i j
  simp [sectorPp, sectorPm, coreInclusion, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Universal complement factorization theorem:
1. `extractCore ∘ coreInclusion = id`;
2. Every `M` in `grade0` splits uniquely as `P₊ M P₊ + coreInclusion (extractCore M) + P₋ M P₋`;
3. `coreInclusion X` commutes with `Z_grade` and `Γ₅`, and annihilates `P₊` and `P₋` on both sides;
4. Any `FiveGradedHom f : glThreeSectorObj pPlus pZero pMinus R isSuper ⟶ S'` uniquely transports
   `coreInclusion X` into `S'.sub ∩ grade0`, commuting with `S'.frame.Z_grade` and `S'.frame.Gamma5`. -/
theorem complement_universal_factorization (pPlus pZero pMinus : ℕ) (R : Type uR) [CommRing R]
    (isSuper : Bool) {S' : FiveGradedObj.{uR, uR} R}
    (f : glThreeSectorObj pPlus pZero pMinus R isSuper ⟶ S') :
    (∀ X : Matrix (Fin pZero) (Fin pZero) R,
      extractCore pPlus pZero pMinus R (coreInclusion pPlus pZero pMinus R X) = X) ∧
    (∀ M : GLThreeSector pPlus pZero pMinus R,
      (threeSectorFrame pPlus pZero pMinus R).grade0 M = M →
      M = sectorPp pPlus pZero pMinus R * M * sectorPp pPlus pZero pMinus R +
        coreInclusion pPlus pZero pMinus R (extractCore pPlus pZero pMinus R M) +
        sectorPm pPlus pZero pMinus R * M * sectorPm pPlus pZero pMinus R) ∧
    (∀ X : Matrix (Fin pZero) (Fin pZero) R,
      Z_grade pPlus pZero pMinus R * coreInclusion pPlus pZero pMinus R X =
        coreInclusion pPlus pZero pMinus R X * Z_grade pPlus pZero pMinus R ∧
      Gamma5 pPlus pZero pMinus R * coreInclusion pPlus pZero pMinus R X =
        coreInclusion pPlus pZero pMinus R X * Gamma5 pPlus pZero pMinus R ∧
      sectorPp pPlus pZero pMinus R * coreInclusion pPlus pZero pMinus R X = 0 ∧
      coreInclusion pPlus pZero pMinus R X * sectorPp pPlus pZero pMinus R = 0 ∧
      sectorPm pPlus pZero pMinus R * coreInclusion pPlus pZero pMinus R X = 0 ∧
      coreInclusion pPlus pZero pMinus R X * sectorPm pPlus pZero pMinus R = 0) ∧
    (∀ X : Matrix (Fin pZero) (Fin pZero) R,
      f.toNonUnitalAlgHom (coreInclusion pPlus pZero pMinus R X) ∈ S'.sub ∧
      S'.frame.grade0 (f.toNonUnitalAlgHom (coreInclusion pPlus pZero pMinus R X)) =
        f.toNonUnitalAlgHom (coreInclusion pPlus pZero pMinus R X) ∧
      SupergradedBracket.commutator S'.frame.Z_grade
        (f.toNonUnitalAlgHom (coreInclusion pPlus pZero pMinus R X)) = 0 ∧
      S'.frame.Gamma5 * f.toNonUnitalAlgHom (coreInclusion pPlus pZero pMinus R X) *
        S'.frame.Gamma5 = f.toNonUnitalAlgHom (coreInclusion pPlus pZero pMinus R X)) := by
  refine ⟨extractCore_coreInclusion pPlus pZero pMinus R,
    grade0_sector_decomposition pPlus pZero pMinus R, ?_, ?_⟩
  · intro X
    exact ⟨coreInclusion_comm_Z_grade pPlus pZero pMinus R X,
      coreInclusion_comm_Gamma5 pPlus pZero pMinus R X,
      coreInclusion_annihilates_Pp_left pPlus pZero pMinus R X,
      coreInclusion_annihilates_Pp_right pPlus pZero pMinus R X,
      coreInclusion_annihilates_Pm_left pPlus pZero pMinus R X,
      coreInclusion_annihilates_Pm_right pPlus pZero pMinus R X⟩
  · intro X
    have hmem : coreInclusion pPlus pZero pMinus R X ∈
        (glThreeSectorObj pPlus pZero pMinus R isSuper).sub := Submodule.mem_top
    have h0 := coreInclusion_mem_grade0 pPlus pZero pMinus R X
    refine ⟨f.map_sub hmem, ?_, ?_, ?_⟩
    · have hmg := f.map_grade0 hmem
      change f.toNonUnitalAlgHom ((threeSectorFrame pPlus pZero pMinus R).grade0
        (coreInclusion pPlus pZero pMinus R X)) =
        S'.frame.grade0 (f.toNonUnitalAlgHom (coreInclusion pPlus pZero pMinus R X)) at hmg
      rw [← hmg, h0]
    · have hZ := f.map_Z_grade_commutator hmem
      have hcomm : SupergradedBracket.commutator (threeSectorFrame pPlus pZero pMinus R).Z_grade
          (coreInclusion pPlus pZero pMinus R X) = 0 := by
        unfold SupergradedBracket.commutator
        rw [show (threeSectorFrame pPlus pZero pMinus R).Z_grade = Z_grade pPlus pZero pMinus R
          from rfl, coreInclusion_comm_Z_grade pPlus pZero pMinus R X, sub_self]
      change f.toNonUnitalAlgHom
        (SupergradedBracket.commutator (threeSectorFrame pPlus pZero pMinus R).Z_grade
          (coreInclusion pPlus pZero pMinus R X)) =
        SupergradedBracket.commutator S'.frame.Z_grade
          (f.toNonUnitalAlgHom (coreInclusion pPlus pZero pMinus R X)) at hZ
      rw [← hZ, hcomm, map_zero]
    · have hG := f.map_Gamma5_conj hmem
      have hconj : (threeSectorFrame pPlus pZero pMinus R).Gamma5 *
          coreInclusion pPlus pZero pMinus R X *
          (threeSectorFrame pPlus pZero pMinus R).Gamma5 =
          coreInclusion pPlus pZero pMinus R X := by
        change Gamma5 pPlus pZero pMinus R * coreInclusion pPlus pZero pMinus R X *
            Gamma5 pPlus pZero pMinus R = coreInclusion pPlus pZero pMinus R X
        rw [coreInclusion_comm_Gamma5, mul_assoc,
          show Gamma5 pPlus pZero pMinus R * Gamma5 pPlus pZero pMinus R = 1
            from (threeSectorFrame pPlus pZero pMinus R).Gamma5_sq, mul_one]
      change f.toNonUnitalAlgHom ((threeSectorFrame pPlus pZero pMinus R).Gamma5 *
          coreInclusion pPlus pZero pMinus R X * (threeSectorFrame pPlus pZero pMinus R).Gamma5) =
        S'.frame.Gamma5 * f.toNonUnitalAlgHom (coreInclusion pPlus pZero pMinus R X) *
          S'.frame.Gamma5 at hG
      rw [← hG, hconj]

/-- Dual-swap endofunctor `FiveGradedObj R ⥤ FiveGradedObj R` exchanging `P₊ ↔ P₋`
(`Z_grade ↦ -Z_grade`, `grade_k ↦ grade_{-k}`). -/
def dualSwapFunctor (R : Type uR) [CommRing R] :
    FiveGradedObj.{uR, uA} R ⥤ FiveGradedObj.{uR, uA} R where
  obj S :=
    { A := S.A
      ringInst := S.ringInst
      algInst := S.algInst
      frame := S.frame.dualSwap
      sub := S.sub
      isSuperalgebra := S.isSuperalgebra
      gradeP2_mem := fun hX => S.gradeM2_mem hX
      gradeP1_mem := fun hX => by
        rw [S.frame.dualSwap_gradeP1]
        exact S.gradeM1_mem hX
      grade0_mem := fun hX => by
        rw [S.frame.dualSwap_grade0]
        exact S.grade0_mem hX
      gradeM1_mem := fun hX => by
        rw [S.frame.dualSwap_gradeM1]
        exact S.gradeP1_mem hX
      gradeM2_mem := fun hX => S.gradeP2_mem hX
      bracket_mem := fun p q {X Y} hX hY hp hq => by
        have hp' : parityCond S.frame p X := by
          unfold parityCond at hp ⊢
          rwa [S.frame.dualSwap_Gamma5] at hp
        have hq' : parityCond S.frame q Y := by
          unfold parityCond at hq ⊢
          rwa [S.frame.dualSwap_Gamma5] at hq
        exact S.bracket_mem p q hX hY hp' hq' }
  map {S₁ S₂} f :=
    { toNonUnitalAlgHom := f.toNonUnitalAlgHom
      map_sub := f.map_sub
      map_gradeP2 := fun hX => f.map_gradeM2 hX
      map_gradeP1 := fun hX => by
        simp only [SplitPeirceFrame.dualSwap_gradeP1]
        exact f.map_gradeM1 hX
      map_grade0 := fun hX => by
        simp only [SplitPeirceFrame.dualSwap_grade0]
        exact f.map_grade0 hX
      map_gradeM1 := fun hX => by
        simp only [SplitPeirceFrame.dualSwap_gradeM1]
        exact f.map_gradeP1 hX
      map_gradeM2 := fun hX => f.map_gradeP2 hX
      compat_bracket := fun p q {X Y} hX hY hp hq => by
        change parityCond S₁.frame.dualSwap p X at hp
        change parityCond S₁.frame.dualSwap q Y at hq
        have hp' : parityCond S₁.frame p X := by
          unfold parityCond at hp ⊢
          rwa [S₁.frame.dualSwap_Gamma5] at hp
        have hq' : parityCond S₁.frame q Y := by
          unfold parityCond at hq ⊢
          rwa [S₁.frame.dualSwap_Gamma5] at hq
        exact f.compat_bracket p q hX hY hp' hq' }
  map_id _ := by
    apply FiveGradedHom.ext
    rfl
  map_comp _ _ := by
    apply FiveGradedHom.ext
    rfl

end InfoGeometry.Categorical.FiveGradedSuperalgebraCategory

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.KantorTripleFiveGrading
import InfoGeometry.Clifford.Pin55ReflectionGlide
import InfoGeometry.Canonical.UnifiedCausalPosetSynthesis
import InfoGeometry.Superalgebra.GLpqRootWeightLattices
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare

section FiveGradedTripotent

variable {A : Type*} [Ring A]

/-- Orthogonal idempotents `(Pp, Pm)` generating the tripotent `J = Pp - Pm` and `P0 = 1 - Pp - Pm`. -/
structure TripotentFrame (A : Type*) [Ring A] where
  Pp : A
  Pm : A
  hpp : Pp * Pp = Pp
  hmm : Pm * Pm = Pm
  hpm : Pp * Pm = 0
  hmp : Pm * Pp = 0

instance : Inhabited (TripotentFrame A) where
  default :=
    { Pp := 0
      Pm := 0
      hpp := zero_mul 0
      hmm := zero_mul 0
      hpm := zero_mul 0
      hmp := zero_mul 0 }

namespace TripotentFrame

variable (F : TripotentFrame A)

def P0 : A := 1 - F.Pp - F.Pm
def J  : A := F.Pp - F.Pm

def gradeP2 (X : A) : A := F.Pp * X * F.Pm
def gradeP1 (X : A) : A := F.Pp * X * F.P0 + F.P0 * X * F.Pm
def grade0  (X : A) : A := F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm
def gradeM1 (X : A) : A := F.P0 * X * F.Pp + F.Pm * X * F.P0
def gradeM2 (X : A) : A := F.Pm * X * F.Pp

lemma P0_idem : F.P0 * F.P0 = F.P0 := by
  unfold P0
  calc (1 - F.Pp - F.Pm) * (1 - F.Pp - F.Pm)
      = 1 - 2 * F.Pp - 2 * F.Pm + F.Pp * F.Pp + F.Pp * F.Pm + F.Pm * F.Pp + F.Pm * F.Pm := by
          noncomm_ring
    _ = 1 - F.Pp - F.Pm := by rw [F.hpp, F.hpm, F.hmp, F.hmm]; noncomm_ring

lemma Pp_P0 : F.Pp * F.P0 = 0 := by
  unfold P0
  calc F.Pp * (1 - F.Pp - F.Pm) = F.Pp - F.Pp * F.Pp - F.Pp * F.Pm := by noncomm_ring
    _ = 0 := by rw [F.hpp, F.hpm]; noncomm_ring

lemma P0_Pp : F.P0 * F.Pp = 0 := by
  unfold P0
  calc (1 - F.Pp - F.Pm) * F.Pp = F.Pp - F.Pp * F.Pp - F.Pm * F.Pp := by noncomm_ring
    _ = 0 := by rw [F.hpp, F.hmp]; noncomm_ring

lemma Pm_P0 : F.Pm * F.P0 = 0 := by
  unfold P0
  calc F.Pm * (1 - F.Pp - F.Pm) = F.Pm - F.Pm * F.Pp - F.Pm * F.Pm := by noncomm_ring
    _ = 0 := by rw [F.hmp, F.hmm]; noncomm_ring

lemma P0_Pm : F.P0 * F.Pm = 0 := by
  unfold P0
  calc (1 - F.Pp - F.Pm) * F.Pm = F.Pm - F.Pp * F.Pm - F.Pm * F.Pm := by noncomm_ring
    _ = 0 := by rw [F.hpm, F.hmm]; noncomm_ring

lemma J_Pp : F.J * F.Pp = F.Pp := by
  unfold J
  calc (F.Pp - F.Pm) * F.Pp = F.Pp * F.Pp - F.Pm * F.Pp := by noncomm_ring
    _ = F.Pp := by rw [F.hpp, F.hmp, sub_zero]

lemma Pp_J : F.Pp * F.J = F.Pp := by
  unfold J
  calc F.Pp * (F.Pp - F.Pm) = F.Pp * F.Pp - F.Pp * F.Pm := by noncomm_ring
    _ = F.Pp := by rw [F.hpp, F.hpm, sub_zero]

lemma J_Pm : F.J * F.Pm = -F.Pm := by
  unfold J
  calc (F.Pp - F.Pm) * F.Pm = F.Pp * F.Pm - F.Pm * F.Pm := by noncomm_ring
    _ = -F.Pm := by rw [F.hpm, F.hmm, zero_sub]

lemma Pm_J : F.Pm * F.J = -F.Pm := by
  unfold J
  calc F.Pm * (F.Pp - F.Pm) = F.Pm * F.Pp - F.Pm * F.Pm := by noncomm_ring
    _ = -F.Pm := by rw [F.hmp, F.hmm, zero_sub]

lemma J_P0 : F.J * F.P0 = 0 := by
  unfold J
  calc (F.Pp - F.Pm) * F.P0 = F.Pp * F.P0 - F.Pm * F.P0 := by noncomm_ring
    _ = 0 := by rw [F.Pp_P0, F.Pm_P0, sub_zero]

lemma P0_J : F.P0 * F.J = 0 := by
  unfold J
  calc F.P0 * (F.Pp - F.Pm) = F.P0 * F.Pp - F.P0 * F.Pm := by noncomm_ring
    _ = 0 := by rw [F.P0_Pp, F.P0_Pm, sub_zero]

theorem tripotent_cube : F.J * F.J * F.J = F.J := by
  unfold J
  calc (F.Pp - F.Pm) * (F.Pp - F.Pm) * (F.Pp - F.Pm)
      = (F.Pp * F.Pp - F.Pp * F.Pm - F.Pm * F.Pp + F.Pm * F.Pm) * (F.Pp - F.Pm) := by
          noncomm_ring
    _ = (F.Pp + F.Pm) * (F.Pp - F.Pm) := by rw [F.hpp, F.hpm, F.hmp, F.hmm]; noncomm_ring
    _ = F.Pp * F.Pp - F.Pp * F.Pm + F.Pm * F.Pp - F.Pm * F.Pm := by noncomm_ring
    _ = F.Pp - F.Pm := by rw [F.hpp, F.hpm, F.hmp, F.hmm]; noncomm_ring

theorem five_grade_resolution (X : A) :
    X = F.gradeP2 X + F.gradeP1 X + F.grade0 X + F.gradeM1 X + F.gradeM2 X := by
  unfold gradeP2 gradeP1 grade0 gradeM1 gradeM2 P0
  noncomm_ring

theorem adJ_eigenvalues (X : A) :
    (F.J * F.gradeP2 X - F.gradeP2 X * F.J = 2 * F.gradeP2 X) ∧
    (F.J * F.gradeP1 X - F.gradeP1 X * F.J = F.gradeP1 X) ∧
    (F.J * F.grade0  X - F.grade0  X * F.J = 0) ∧
    (F.J * F.gradeM1 X - F.gradeM1 X * F.J = -F.gradeM1 X) ∧
    (F.J * F.gradeM2 X - F.gradeM2 X * F.J = -(2 * F.gradeM2 X)) := by
  unfold gradeP2 gradeP1 grade0 gradeM1 gradeM2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc F.J * (F.Pp * X * F.Pm) - (F.Pp * X * F.Pm) * F.J
        = (F.J * F.Pp) * X * F.Pm - F.Pp * X * (F.Pm * F.J) := by noncomm_ring
      _ = F.Pp * X * F.Pm - F.Pp * X * (-F.Pm) := by rw [F.J_Pp, F.Pm_J]
      _ = 2 * (F.Pp * X * F.Pm) := by noncomm_ring
  · calc F.J * (F.Pp * X * F.P0 + F.P0 * X * F.Pm) -
          (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.J
        = (F.J * F.Pp) * X * F.P0 + (F.J * F.P0) * X * F.Pm -
          F.Pp * X * (F.P0 * F.J) - F.P0 * X * (F.Pm * F.J) := by noncomm_ring
      _ = F.Pp * X * F.P0 + 0 * X * F.Pm - F.Pp * X * 0 - F.P0 * X * (-F.Pm) := by
          rw [F.J_Pp, F.J_P0, F.P0_J, F.Pm_J]
      _ = F.Pp * X * F.P0 + F.P0 * X * F.Pm := by noncomm_ring
  · calc F.J * (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) -
          (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) * F.J
        = (F.J * F.Pp) * X * F.Pp + (F.J * F.P0) * X * F.P0 + (F.J * F.Pm) * X * F.Pm -
          F.Pp * X * (F.Pp * F.J) - F.P0 * X * (F.P0 * F.J) - F.Pm * X * (F.Pm * F.J) := by
          noncomm_ring
      _ = F.Pp * X * F.Pp + 0 * X * F.P0 + (-F.Pm) * X * F.Pm -
          F.Pp * X * F.Pp - F.P0 * X * 0 - F.Pm * X * (-F.Pm) := by
          rw [F.J_Pp, F.J_P0, F.J_Pm, F.Pp_J, F.P0_J, F.Pm_J]
      _ = 0 := by noncomm_ring
  · calc F.J * (F.P0 * X * F.Pp + F.Pm * X * F.P0) -
          (F.P0 * X * F.Pp + F.Pm * X * F.P0) * F.J
        = (F.J * F.P0) * X * F.Pp + (F.J * F.Pm) * X * F.P0 -
          F.P0 * X * (F.Pp * F.J) - F.Pm * X * (F.P0 * F.J) := by noncomm_ring
      _ = 0 * X * F.Pp + (-F.Pm) * X * F.P0 - F.P0 * X * F.Pp - F.Pm * X * 0 := by
          rw [F.J_P0, F.J_Pm, F.Pp_J, F.P0_J]
      _ = -(F.P0 * X * F.Pp + F.Pm * X * F.P0) := by noncomm_ring
  · calc F.J * (F.Pm * X * F.Pp) - (F.Pm * X * F.Pp) * F.J
        = (F.J * F.Pm) * X * F.Pp - F.Pm * X * (F.Pp * F.J) := by noncomm_ring
      _ = (-F.Pm) * X * F.Pp - F.Pm * X * F.Pp := by rw [F.J_Pm, F.Pp_J]
      _ = -(2 * (F.Pm * X * F.Pp)) := by noncomm_ring

theorem five_grade_multiplication_laws (X Y : A) :
    F.gradeP1 X * F.gradeP1 Y = F.gradeP2 (X * F.P0 * Y) ∧
    F.gradeM2 X * F.gradeP2 Y = F.Pm * (X * F.Pp * Y) * F.Pm ∧
    F.gradeP2 X * F.gradeP1 Y = 0 ∧
    F.gradeP2 X * F.gradeP2 Y = 0 := by
  unfold gradeP2 gradeP1 gradeM2
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * (F.Pp * Y * F.P0 + F.P0 * Y * F.Pm)
        = F.Pp * X * (F.P0 * F.Pp) * Y * F.P0 + F.Pp * X * (F.P0 * F.P0) * Y * F.Pm +
          F.P0 * X * (F.Pm * F.Pp) * Y * F.P0 + F.P0 * X * (F.Pm * F.P0) * Y * F.Pm := by
          noncomm_ring
      _ = F.Pp * (X * F.P0 * Y) * F.Pm := by
          rw [F.P0_Pp, F.P0_idem, F.hmp, F.Pm_P0]; noncomm_ring
  · calc (F.Pm * X * F.Pp) * (F.Pp * Y * F.Pm)
        = F.Pm * X * (F.Pp * F.Pp) * Y * F.Pm := by noncomm_ring
      _ = F.Pm * (X * F.Pp * Y) * F.Pm := by rw [F.hpp]; noncomm_ring
  · calc (F.Pp * X * F.Pm) * (F.Pp * Y * F.P0 + F.P0 * Y * F.Pm)
        = F.Pp * X * (F.Pm * F.Pp) * Y * F.P0 + F.Pp * X * (F.Pm * F.P0) * Y * F.Pm := by
          noncomm_ring
      _ = 0 := by rw [F.hmp, F.Pm_P0]; simp
  · calc (F.Pp * X * F.Pm) * (F.Pp * Y * F.Pm)
        = F.Pp * X * (F.Pm * F.Pp) * Y * F.Pm := by noncomm_ring
      _ = 0 := by rw [F.hmp]; simp

lemma gradeP1_mul_gradeP2 (X Y : A) : F.gradeP1 X * F.gradeP2 Y = 0 := by
  unfold gradeP1 gradeP2
  calc (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * (F.Pp * Y * F.Pm)
      = F.Pp * X * (F.P0 * F.Pp) * Y * F.Pm +
        F.P0 * X * (F.Pm * F.Pp) * Y * F.Pm := by noncomm_ring
    _ = 0 := by rw [F.P0_Pp, F.hmp]; simp

lemma gradeP1_add (X Y : A) : F.gradeP1 (X + Y) = F.gradeP1 X + F.gradeP1 Y := by
  unfold gradeP1; noncomm_ring

lemma gradeP2_add (X Y : A) : F.gradeP2 (X + Y) = F.gradeP2 X + F.gradeP2 Y := by
  unfold gradeP2; noncomm_ring

lemma gradeP2_sub (X Y : A) : F.gradeP2 (X - Y) = F.gradeP2 X - F.gradeP2 Y := by
  unfold gradeP2; noncomm_ring

/-- Open-Bruhat super-translation element `1 + Q + P + half * Q^2` in `G / P_-`. -/
def superPoincareTrans (half Θ X : A) : A :=
  1 + F.gradeP1 Θ + F.gradeP2 X + half * (F.gradeP1 Θ * F.gradeP1 Θ)

/-- Salam-Strathdee super-Poincare group law inside a 5-graded `TripotentFrame`. -/
theorem superPoincareTrans_mul (half Θ₁ X₁ Θ₂ X₂ : A)
    (h_two : half + half = 1)
    (h_comm : ∀ Z : A, half * Z = Z * half) :
    F.superPoincareTrans half Θ₁ X₁ * F.superPoincareTrans half Θ₂ X₂ =
    F.superPoincareTrans half (Θ₁ + Θ₂)
      (X₁ + X₂ + half * (Θ₁ * F.P0 * Θ₂ - Θ₂ * F.P0 * Θ₁)) := by
  unfold superPoincareTrans
  have hQ11 := (F.five_grade_multiplication_laws Θ₁ Θ₁).1
  have hQ22 := (F.five_grade_multiplication_laws Θ₂ Θ₂).1
  have hQ12 := (F.five_grade_multiplication_laws Θ₁ Θ₂).1
  have hQ21 := (F.five_grade_multiplication_laws Θ₂ Θ₁).1
  have z_Q1P2 := F.gradeP1_mul_gradeP2 Θ₁ X₂
  have z_P1Q2 := (F.five_grade_multiplication_laws X₁ Θ₂).2.2.1
  have z_P1P2 := (F.five_grade_multiplication_laws X₁ X₂).2.2.2
  have z_Q1C22 : F.gradeP1 Θ₁ * (half * F.gradeP2 (Θ₂ * F.P0 * Θ₂)) = 0 := by
    calc F.gradeP1 Θ₁ * (half * F.gradeP2 (Θ₂ * F.P0 * Θ₂))
        = (F.gradeP1 Θ₁ * half) * F.gradeP2 (Θ₂ * F.P0 * Θ₂) := by noncomm_ring
      _ = half * (F.gradeP1 Θ₁ * F.gradeP2 (Θ₂ * F.P0 * Θ₂)) := by
            rw [← h_comm (F.gradeP1 Θ₁)]; noncomm_ring
      _ = 0 := by rw [F.gradeP1_mul_gradeP2]; simp
  have z_P1C22 : F.gradeP2 X₁ * (half * F.gradeP2 (Θ₂ * F.P0 * Θ₂)) = 0 := by
    calc F.gradeP2 X₁ * (half * F.gradeP2 (Θ₂ * F.P0 * Θ₂))
        = (F.gradeP2 X₁ * half) * F.gradeP2 (Θ₂ * F.P0 * Θ₂) := by noncomm_ring
      _ = half * (F.gradeP2 X₁ * F.gradeP2 (Θ₂ * F.P0 * Θ₂)) := by
            rw [← h_comm (F.gradeP2 X₁)]; noncomm_ring
      _ = 0 := by rw [(F.five_grade_multiplication_laws X₁ _).2.2.2]; simp
  have z_C11Q2 : (half * F.gradeP2 (Θ₁ * F.P0 * Θ₁)) * F.gradeP1 Θ₂ = 0 := by
    calc (half * F.gradeP2 (Θ₁ * F.P0 * Θ₁)) * F.gradeP1 Θ₂
        = half * (F.gradeP2 (Θ₁ * F.P0 * Θ₁) * F.gradeP1 Θ₂) := by noncomm_ring
      _ = 0 := by rw [(F.five_grade_multiplication_laws _ Θ₂).2.2.1]; simp
  have z_C11P2 : (half * F.gradeP2 (Θ₁ * F.P0 * Θ₁)) * F.gradeP2 X₂ = 0 := by
    calc (half * F.gradeP2 (Θ₁ * F.P0 * Θ₁)) * F.gradeP2 X₂
        = half * (F.gradeP2 (Θ₁ * F.P0 * Θ₁) * F.gradeP2 X₂) := by noncomm_ring
      _ = 0 := by rw [(F.five_grade_multiplication_laws _ X₂).2.2.2]; simp
  have z_C11C22 :
      (half * F.gradeP2 (Θ₁ * F.P0 * Θ₁)) * (half * F.gradeP2 (Θ₂ * F.P0 * Θ₂)) = 0 := by
    calc (half * F.gradeP2 (Θ₁ * F.P0 * Θ₁)) * (half * F.gradeP2 (Θ₂ * F.P0 * Θ₂))
        = half * ((F.gradeP2 (Θ₁ * F.P0 * Θ₁) * half) * F.gradeP2 (Θ₂ * F.P0 * Θ₂)) := by
            noncomm_ring
      _ = half * (half * (F.gradeP2 (Θ₁ * F.P0 * Θ₁) * F.gradeP2 (Θ₂ * F.P0 * Θ₂))) := by
            rw [← h_comm (F.gradeP2 (Θ₁ * F.P0 * Θ₁))]; noncomm_ring
      _ = 0 := by rw [(F.five_grade_multiplication_laws _ _).2.2.2]; simp
  have h_half_P2 : ∀ U : A, F.gradeP2 (half * U) = half * F.gradeP2 U := by
    intro U; unfold gradeP2
    calc F.Pp * (half * U) * F.Pm = (F.Pp * half) * U * F.Pm := by noncomm_ring
      _ = half * (F.Pp * U * F.Pm) := by rw [← h_comm F.Pp]; noncomm_ring
  rw [hQ11, hQ22]
  calc (1 + F.gradeP1 Θ₁ + F.gradeP2 X₁ + half * F.gradeP2 (Θ₁ * F.P0 * Θ₁)) *
       (1 + F.gradeP1 Θ₂ + F.gradeP2 X₂ + half * F.gradeP2 (Θ₂ * F.P0 * Θ₂))
      = 1 + F.gradeP1 Θ₁ + F.gradeP1 Θ₂ + F.gradeP2 X₁ + F.gradeP2 X₂ +
        half * F.gradeP2 (Θ₁ * F.P0 * Θ₁) + half * F.gradeP2 (Θ₂ * F.P0 * Θ₂) +
        F.gradeP1 Θ₁ * F.gradeP1 Θ₂ +
        F.gradeP1 Θ₁ * F.gradeP2 X₂ + F.gradeP2 X₁ * F.gradeP1 Θ₂ +
        F.gradeP2 X₁ * F.gradeP2 X₂ +
        F.gradeP1 Θ₁ * (half * F.gradeP2 (Θ₂ * F.P0 * Θ₂)) +
        F.gradeP2 X₁ * (half * F.gradeP2 (Θ₂ * F.P0 * Θ₂)) +
        (half * F.gradeP2 (Θ₁ * F.P0 * Θ₁)) * F.gradeP1 Θ₂ +
        (half * F.gradeP2 (Θ₁ * F.P0 * Θ₁)) * F.gradeP2 X₂ +
        (half * F.gradeP2 (Θ₁ * F.P0 * Θ₁)) * (half * F.gradeP2 (Θ₂ * F.P0 * Θ₂)) := by
          noncomm_ring
    _ = 1 + (F.gradeP1 Θ₁ + F.gradeP1 Θ₂) +
        (F.gradeP2 X₁ + F.gradeP2 X₂ + (half + half) * F.gradeP2 (Θ₁ * F.P0 * Θ₂)) +
        half * F.gradeP2 (Θ₁ * F.P0 * Θ₁) + half * F.gradeP2 (Θ₂ * F.P0 * Θ₂) := by
          rw [hQ12, z_Q1P2, z_P1Q2, z_P1P2, z_Q1C22, z_P1C22, z_C11Q2, z_C11P2, z_C11C22, h_two]
          noncomm_ring
    _ = 1 + F.gradeP1 (Θ₁ + Θ₂) +
        F.gradeP2 (X₁ + X₂ + half * (Θ₁ * F.P0 * Θ₂ - Θ₂ * F.P0 * Θ₁)) +
        half * (F.gradeP1 (Θ₁ + Θ₂) * F.gradeP1 (Θ₁ + Θ₂)) := by
          rw [F.gradeP1_add, F.gradeP2_add, F.gradeP2_add, h_half_P2, F.gradeP2_sub]
          have h_expand :
              (F.gradeP1 Θ₁ + F.gradeP1 Θ₂) * (F.gradeP1 Θ₁ + F.gradeP1 Θ₂) =
              F.gradeP2 (Θ₁ * F.P0 * Θ₁) + F.gradeP2 (Θ₁ * F.P0 * Θ₂) +
              F.gradeP2 (Θ₂ * F.P0 * Θ₁) + F.gradeP2 (Θ₂ * F.P0 * Θ₂) := by
            calc (F.gradeP1 Θ₁ + F.gradeP1 Θ₂) * (F.gradeP1 Θ₁ + F.gradeP1 Θ₂)
                = F.gradeP1 Θ₁ * F.gradeP1 Θ₁ + F.gradeP1 Θ₁ * F.gradeP1 Θ₂ +
                  F.gradeP1 Θ₂ * F.gradeP1 Θ₁ + F.gradeP1 Θ₂ * F.gradeP1 Θ₂ := by
                    noncomm_ring
              _ = F.gradeP2 (Θ₁ * F.P0 * Θ₁) + F.gradeP2 (Θ₁ * F.P0 * Θ₂) +
                  F.gradeP2 (Θ₂ * F.P0 * Θ₁) + F.gradeP2 (Θ₂ * F.P0 * Θ₂) := by
                    rw [hQ11, hQ12, hQ21, hQ22]
          rw [h_expand]
          noncomm_ring

private lemma pos_grade_triple_zero (Θ₁ X₁ Θ₂ X₂ Θ₃ X₃ : A) :
    (F.gradeP1 Θ₁ + F.gradeP2 X₁) *
      (F.gradeP1 Θ₂ + F.gradeP2 X₂) *
      (F.gradeP1 Θ₃ + F.gradeP2 X₃) = 0 := by
  have h12 := (F.five_grade_multiplication_laws Θ₁ Θ₂).1
  have hq1p2 := F.gradeP1_mul_gradeP2 Θ₁ X₂
  have hp1q2 := (F.five_grade_multiplication_laws X₁ Θ₂).2.2.1
  have hp1p2 := (F.five_grade_multiplication_laws X₁ X₂).2.2.2
  have h23q := (F.five_grade_multiplication_laws (Θ₁ * F.P0 * Θ₂) Θ₃).2.2.1
  have h23p := (F.five_grade_multiplication_laws (Θ₁ * F.P0 * Θ₂) X₃).2.2.2
  calc (F.gradeP1 Θ₁ + F.gradeP2 X₁) *
        (F.gradeP1 Θ₂ + F.gradeP2 X₂) *
        (F.gradeP1 Θ₃ + F.gradeP2 X₃)
      = (F.gradeP1 Θ₁ * F.gradeP1 Θ₂ + F.gradeP1 Θ₁ * F.gradeP2 X₂ +
          F.gradeP2 X₁ * F.gradeP1 Θ₂ + F.gradeP2 X₁ * F.gradeP2 X₂) *
        (F.gradeP1 Θ₃ + F.gradeP2 X₃) := by noncomm_ring
    _ = F.gradeP2 (Θ₁ * F.P0 * Θ₂) * F.gradeP1 Θ₃ +
        F.gradeP2 (Θ₁ * F.P0 * Θ₂) * F.gradeP2 X₃ := by
          rw [h12, hq1p2, hp1q2, hp1p2]; noncomm_ring
    _ = 0 := by rw [h23q, h23p, add_zero]

/-- Connects `superPoincareTrans` and `superPoincareTrans_mul` to `exp3` and `exp3_bch_exact`. -/
theorem exp3_bch_bridge {R : Type*} [CommRing R] [Algebra R A]
    (inv2 : R) (h2 : (2 : R) * inv2 = 1) (Θ₁ X₁ Θ₂ X₂ : A) :
    InfoGeometry.Canonical.UnifiedCausalPosetSynthesis.exp3 inv2 (F.gradeP1 Θ₁ + F.gradeP2 X₁) =
      F.superPoincareTrans (algebraMap R A inv2) Θ₁ X₁ ∧
    InfoGeometry.Canonical.UnifiedCausalPosetSynthesis.exp3 inv2 (F.gradeP1 Θ₁ + F.gradeP2 X₁) *
      InfoGeometry.Canonical.UnifiedCausalPosetSynthesis.exp3 inv2 (F.gradeP1 Θ₂ + F.gradeP2 X₂) =
      InfoGeometry.Canonical.UnifiedCausalPosetSynthesis.exp3 inv2
        ((F.gradeP1 Θ₁ + F.gradeP2 X₁) + (F.gradeP1 Θ₂ + F.gradeP2 X₂) +
          inv2 • ((F.gradeP1 Θ₁ + F.gradeP2 X₁) * (F.gradeP1 Θ₂ + F.gradeP2 X₂) -
            (F.gradeP1 Θ₂ + F.gradeP2 X₂) * (F.gradeP1 Θ₁ + F.gradeP2 X₁))) ∧
    InfoGeometry.Canonical.UnifiedCausalPosetSynthesis.exp3 inv2
        ((F.gradeP1 Θ₁ + F.gradeP2 X₁) + (F.gradeP1 Θ₂ + F.gradeP2 X₂) +
          inv2 • ((F.gradeP1 Θ₁ + F.gradeP2 X₁) * (F.gradeP1 Θ₂ + F.gradeP2 X₂) -
            (F.gradeP1 Θ₂ + F.gradeP2 X₂) * (F.gradeP1 Θ₁ + F.gradeP2 X₁))) =
      F.superPoincareTrans (algebraMap R A inv2) (Θ₁ + Θ₂)
        (X₁ + X₂ + algebraMap R A inv2 * (Θ₁ * F.P0 * Θ₂ - Θ₂ * F.P0 * Θ₁)) := by
  have hexp_eq : ∀ Θ X : A,
      InfoGeometry.Canonical.UnifiedCausalPosetSynthesis.exp3 inv2 (F.gradeP1 Θ + F.gradeP2 X) =
        F.superPoincareTrans (algebraMap R A inv2) Θ X := by
    intro Θ X
    unfold InfoGeometry.Canonical.UnifiedCausalPosetSynthesis.exp3 superPoincareTrans
    have hsq : (F.gradeP1 Θ + F.gradeP2 X) * (F.gradeP1 Θ + F.gradeP2 X) =
        F.gradeP1 Θ * F.gradeP1 Θ := by
      calc (F.gradeP1 Θ + F.gradeP2 X) * (F.gradeP1 Θ + F.gradeP2 X)
          = F.gradeP1 Θ * F.gradeP1 Θ + F.gradeP1 Θ * F.gradeP2 X +
            F.gradeP2 X * F.gradeP1 Θ + F.gradeP2 X * F.gradeP2 X := by noncomm_ring
        _ = F.gradeP1 Θ * F.gradeP1 Θ := by
            rw [F.gradeP1_mul_gradeP2, (F.five_grade_multiplication_laws X Θ).2.2.1,
              (F.five_grade_multiplication_laws X X).2.2.2]
            abel
    rw [hsq, Algebra.smul_def]
    abel
  have hbch :=
    InfoGeometry.Canonical.UnifiedCausalPosetSynthesis.exp3_bch_exact
      (R := R) (A := A) h2
      (F.pos_grade_triple_zero Θ₁ X₁ Θ₂ X₂ Θ₂ X₂)
      (F.pos_grade_triple_zero Θ₁ X₁ Θ₁ X₁ Θ₂ X₂)
      (F.pos_grade_triple_zero Θ₁ X₁ Θ₂ X₂ Θ₁ X₁)
      (F.pos_grade_triple_zero Θ₂ X₂ Θ₁ X₁ Θ₂ X₂)
      (F.pos_grade_triple_zero Θ₂ X₂ Θ₁ X₁ Θ₁ X₁)
      (F.pos_grade_triple_zero Θ₂ X₂ Θ₂ X₂ Θ₁ X₁)
  have hhalf_two : algebraMap R A inv2 + algebraMap R A inv2 = (1 : A) := by
    have hsum : inv2 + inv2 = (1 : R) := by
      calc inv2 + inv2 = (2 : R) * inv2 := by ring
        _ = 1 := h2
    calc algebraMap R A inv2 + algebraMap R A inv2
        = algebraMap R A (inv2 + inv2) := (map_add (algebraMap R A) inv2 inv2).symm
      _ = algebraMap R A 1 := by rw [hsum]
      _ = 1 := RingHom.map_one (algebraMap R A)
  have hhalf_comm : ∀ Z : A, algebraMap R A inv2 * Z = Z * algebraMap R A inv2 :=
    fun Z => Algebra.commutes inv2 Z
  refine ⟨hexp_eq Θ₁ X₁, hbch, ?_⟩
  rw [← hbch, hexp_eq Θ₁ X₁, hexp_eq Θ₂ X₂]
  exact F.superPoincareTrans_mul (algebraMap R A inv2) Θ₁ X₁ Θ₂ X₂ hhalf_two hhalf_comm

/-- Associative Jordan triple system on any `R`-algebra `A`, connecting `TripotentFrame` to `KantorTripleSystem`. -/
def assocJordanTriple (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    InfoGeometry.Algebra.KantorTripleFiveGrading.KantorTripleSystem R A where
  triple x y z := x * y * z + z * y * x
  triple_add_left x₁ x₂ y z := by noncomm_ring
  triple_smul_left a x y z := by
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add]
  triple_add_middle x y₁ y₂ z := by noncomm_ring
  triple_smul_middle a x y z := by
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_add]
  triple_add_right x y z₁ z₂ := by noncomm_ring
  triple_smul_right a x y z := by
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_add]
  first_identity u v x y z := by noncomm_ring
  second_identity u v x y z := by noncomm_ring

theorem tripotent_kantor_D_sq_on_grades {R : Type*} [CommRing R] [Algebra R A] (X : A) :
    let T := assocJordanTriple R A
    T.D F.J F.J (F.gradeP2 X) = 2 * F.gradeP2 X ∧
    T.D F.J F.J (F.gradeP1 X) = F.gradeP1 X ∧
    T.D F.J F.J (F.gradeM1 X) = F.gradeM1 X ∧
    T.D F.J F.J (F.gradeM2 X) = 2 * F.gradeM2 X ∧
    T.IsJordan := by
  intro T
  have hJ2P2 : F.J * F.J * F.gradeP2 X = F.gradeP2 X := by
    unfold gradeP2
    calc F.J * F.J * (F.Pp * X * F.Pm)
        = F.J * (F.J * F.Pp) * X * F.Pm := by noncomm_ring
      _ = F.Pp * X * F.Pm := by rw [F.J_Pp, F.J_Pp]
  have hP2J2 : F.gradeP2 X * F.J * F.J = F.gradeP2 X := by
    unfold gradeP2
    calc (F.Pp * X * F.Pm) * F.J * F.J
        = F.Pp * X * (F.Pm * F.J) * F.J := by noncomm_ring
      _ = F.Pp * X * (-F.Pm) * F.J := by rw [F.Pm_J]
      _ = -(F.Pp * X * (F.Pm * F.J)) := by rw [mul_neg, neg_mul, mul_assoc]
      _ = -(F.Pp * X * (-F.Pm)) := by rw [F.Pm_J]
      _ = F.Pp * X * F.Pm := by rw [mul_neg, neg_neg]
  have hJ2P1 : F.J * F.J * F.gradeP1 X = F.Pp * X * F.P0 := by
    unfold gradeP1
    calc F.J * F.J * (F.Pp * X * F.P0 + F.P0 * X * F.Pm)
        = F.J * (F.J * F.Pp) * X * F.P0 + F.J * (F.J * F.P0) * X * F.Pm := by noncomm_ring
      _ = F.Pp * X * F.P0 := by rw [F.J_Pp, F.J_Pp, F.J_P0]; noncomm_ring
  have hP1J2 : F.gradeP1 X * F.J * F.J = F.P0 * X * F.Pm := by
    unfold gradeP1
    calc (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * F.J * F.J
        = F.Pp * X * (F.P0 * F.J) * F.J + F.P0 * X * (F.Pm * F.J) * F.J := by noncomm_ring
      _ = F.P0 * X * (-F.Pm) * F.J := by rw [F.P0_J, F.Pm_J]; noncomm_ring
      _ = -(F.P0 * X * (F.Pm * F.J)) := by rw [mul_neg, neg_mul, mul_assoc]
      _ = -(F.P0 * X * (-F.Pm)) := by rw [F.Pm_J]
      _ = F.P0 * X * F.Pm := by rw [mul_neg, neg_neg]
  have hJ2M1 : F.J * F.J * F.gradeM1 X = F.Pm * X * F.P0 := by
    unfold gradeM1
    calc F.J * F.J * (F.P0 * X * F.Pp + F.Pm * X * F.P0)
        = F.J * (F.J * F.P0) * X * F.Pp + F.J * (F.J * F.Pm) * X * F.P0 := by noncomm_ring
      _ = F.J * (-F.Pm) * X * F.P0 := by rw [F.J_P0, F.J_Pm]; noncomm_ring
      _ = -(F.J * F.Pm) * X * F.P0 := by rw [mul_neg, neg_mul]
      _ = -(-F.Pm) * X * F.P0 := by rw [F.J_Pm]
      _ = F.Pm * X * F.P0 := by rw [neg_neg]
  have hM1J2 : F.gradeM1 X * F.J * F.J = F.P0 * X * F.Pp := by
    unfold gradeM1
    calc (F.P0 * X * F.Pp + F.Pm * X * F.P0) * F.J * F.J
        = F.P0 * X * (F.Pp * F.J) * F.J + F.Pm * X * (F.P0 * F.J) * F.J := by noncomm_ring
      _ = F.P0 * X * F.Pp * F.J := by rw [F.Pp_J, F.P0_J]; noncomm_ring
      _ = F.P0 * X * (F.Pp * F.J) := by rw [mul_assoc]
      _ = F.P0 * X * F.Pp := by rw [F.Pp_J]
  have hJ2M2 : F.J * F.J * F.gradeM2 X = F.gradeM2 X := by
    unfold gradeM2
    calc F.J * F.J * (F.Pm * X * F.Pp)
        = F.J * (F.J * F.Pm) * X * F.Pp := by noncomm_ring
      _ = F.J * (-F.Pm) * X * F.Pp := by rw [F.J_Pm]
      _ = -(F.J * F.Pm) * X * F.Pp := by rw [mul_neg, neg_mul]
      _ = -(-F.Pm) * X * F.Pp := by rw [F.J_Pm]
      _ = F.Pm * X * F.Pp := by rw [neg_neg]
  have hM2J2 : F.gradeM2 X * F.J * F.J = F.gradeM2 X := by
    unfold gradeM2
    calc (F.Pm * X * F.Pp) * F.J * F.J
        = F.Pm * X * (F.Pp * F.J) * F.J := by noncomm_ring
      _ = F.Pm * X * F.Pp * F.J := by rw [F.Pp_J]
      _ = F.Pm * X * (F.Pp * F.J) := by rw [mul_assoc]
      _ = F.Pm * X * F.Pp := by rw [F.Pp_J]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change F.J * F.J * F.gradeP2 X + F.gradeP2 X * F.J * F.J = 2 * F.gradeP2 X
    rw [hJ2P2, hP2J2]; noncomm_ring
  · change F.J * F.J * F.gradeP1 X + F.gradeP1 X * F.J * F.J = F.gradeP1 X
    rw [hJ2P1, hP1J2]; rfl
  · change F.J * F.J * F.gradeM1 X + F.gradeM1 X * F.J * F.J = F.gradeM1 X
    rw [hJ2M1, hM1J2]; unfold gradeM1; noncomm_ring
  · change F.J * F.J * F.gradeM2 X + F.gradeM2 X * F.J * F.J = 2 * F.gradeM2 X
    rw [hJ2M2, hM2J2]; noncomm_ring
  · exact InfoGeometry.Algebra.KantorTripleFiveGrading.KantorTripleSystem.isJordan_of_outerSymm
      T (fun x z y => by change x * z * y + y * z * x = y * z * x + x * z * y; noncomm_ring)

end TripotentFrame

end FiveGradedTripotent

section Split55AnomalyCancellation

/-- Superconformal worldsheet anomaly (cleared by 2): `3 * (p + q) - 30`. -/
def superstringCentralChargeDoubled (p q : ℕ) : ℤ := 3 * ((p : ℤ) + (q : ℤ)) - 30

/-- Signature / Atiyah `U(p, q)` central anomaly: `p - q`. -/
def kreinSignatureAnomaly (p q : ℕ) : ℤ := (p : ℤ) - (q : ℤ)

theorem split55_unique_of_anomaly_cancellation (p q : ℕ) :
    (superstringCentralChargeDoubled p q = 0 ∧ kreinSignatureAnomaly p q = 0) ↔
      (p = 5 ∧ q = 5) := by
  unfold superstringCentralChargeDoubled kreinSignatureAnomaly
  constructor
  · rintro ⟨hc, hs⟩
    omega
  · rintro ⟨rfl, rfl⟩
    constructor <;> norm_num

theorem split55_narain_even_selfdual_signature :
    ((5 : ℤ) - 5) % 8 = 0 := by
  norm_num

/-- Connects `(5, 5)` anomaly cancellation to pure-spinor `c = 0` and `Pin(5,5)` reflection invariance. -/
theorem split55_unified_anomaly_and_pin_bridge (n : ℕ) (hn : 1 ≤ n)
    (x y : InfoGeometry.Clifford.Pin55ReflectionGlide.Split55) :
    ((superstringCentralChargeDoubled n n = 0 ∧ kreinSignatureAnomaly n n = 0) ↔
      (2 * (n : ℤ) - (2 : ℤ) ^ n + 2 + (n : ℤ) * ((n : ℤ) - 1) = 0)) ∧
    InfoGeometry.Clifford.Pin55ReflectionGlide.splitPair
      (InfoGeometry.Clifford.Pin55ReflectionGlide.pinReflection x)
      (InfoGeometry.Clifford.Pin55ReflectionGlide.pinReflection y) =
      InfoGeometry.Clifford.Pin55ReflectionGlide.splitPair x y := by
  refine ⟨?_, InfoGeometry.Clifford.Pin55ReflectionGlide.pinReflection_preserves_splitPair x y⟩
  have h1 := split55_unique_of_anomaly_cancellation n n
  have h2 := InfoGeometry.Canonical.UnifiedCausalPosetSynthesis.pureSpinor_centralCharge_zero_iff_five n hn
  constructor
  · intro ha
    have hn5 : n = 5 := (h1.mp ha).1
    exact h2.mpr hn5
  · intro hp
    have hn5 : n = 5 := h2.mp hp
    exact h1.mpr ⟨hn5, hn5⟩

end Split55AnomalyCancellation

section Spin55Lightcone

variable {A : Type*} [Ring A]

/-- Indefinite-signature 5-mode isotropic lightcone CAR algebra over `[Ring A]`. -/
structure LightconeCAR5 (A : Type*) [Ring A] (sign : Fin 5 → ℤ) where
  plusGen : Fin 5 → A
  minusGen : Fin 5 → A
  sign_sq : ∀ μ, sign μ * sign μ = 1
  plus_sq_zero : ∀ μ, plusGen μ * plusGen μ = 0
  minus_sq_zero : ∀ μ, minusGen μ * minusGen μ = 0
  plus_anticomm : ∀ μ ν, plusGen μ * plusGen ν + plusGen ν * plusGen μ = 0
  minus_anticomm : ∀ μ ν, minusGen μ * minusGen ν + minusGen ν * minusGen μ = 0
  plus_minus_anticomm : ∀ μ ν,
    plusGen μ * minusGen ν + minusGen ν * plusGen μ = if μ = ν then (sign μ : A) else 0

namespace LightconeCAR5

variable {sign : Fin 5 → ℤ} (L : LightconeCAR5 A sign)

def numProj (μ : Fin 5) : A := (sign μ : A) * (L.plusGen μ * L.minusGen μ)
def modeZ (μ : Fin 5) : A := 2 * L.numProj μ - 1
def spin55Chirality : A := L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4

private lemma swap_anti {x y : A} (h : x * y + y * x = 0) : y * x = -(x * y) := by
  calc y * x = (x * y + y * x) - x * y := by abel
    _ = -(x * y) := by rw [h, zero_sub]

private lemma cast_sign_sq (L : LightconeCAR5 A sign) (μ : Fin 5) :
    (sign μ : A) * (sign μ : A) = 1 := by
  rw [← Int.cast_mul, L.sign_sq μ, Int.cast_one]

private lemma mul_sign_comm (sign : Fin 5 → ℤ) (μ : Fin 5) (x : A) :
    x * (sign μ : A) = (sign μ : A) * x :=
  (Int.cast_comm (sign μ) x).symm

private lemma minus_mul_plus_same (μ : Fin 5) :
    L.minusGen μ * L.plusGen μ = (sign μ : A) - L.plusGen μ * L.minusGen μ := by
  have h := L.plus_minus_anticomm μ μ
  simp only [↓reduceIte] at h
  calc L.minusGen μ * L.plusGen μ
      = (L.plusGen μ * L.minusGen μ + L.minusGen μ * L.plusGen μ) -
        L.plusGen μ * L.minusGen μ := by abel
    _ = (sign μ : A) - L.plusGen μ * L.minusGen μ := by rw [h]

lemma numProj_idem (μ : Fin 5) : L.numProj μ * L.numProj μ = L.numProj μ := by
  unfold numProj
  calc ((sign μ : A) * (L.plusGen μ * L.minusGen μ)) *
       ((sign μ : A) * (L.plusGen μ * L.minusGen μ))
      = (sign μ : A) * ((L.plusGen μ * L.minusGen μ) * (sign μ : A)) *
        (L.plusGen μ * L.minusGen μ) := by noncomm_ring
    _ = ((sign μ : A) * (sign μ : A)) *
        (L.plusGen μ * (L.minusGen μ * L.plusGen μ) * L.minusGen μ) := by
          rw [mul_sign_comm sign μ]; noncomm_ring
    _ = 1 * (L.plusGen μ * ((sign μ : A) - L.plusGen μ * L.minusGen μ) * L.minusGen μ) := by
          rw [L.cast_sign_sq μ, L.minus_mul_plus_same μ]
    _ = (L.plusGen μ * (sign μ : A)) * L.minusGen μ -
        (L.plusGen μ * L.plusGen μ) * (L.minusGen μ * L.minusGen μ) := by noncomm_ring
    _ = ((sign μ : A) * L.plusGen μ) * L.minusGen μ := by
          rw [mul_sign_comm sign μ, L.plus_sq_zero μ, L.minus_sq_zero μ]; noncomm_ring
    _ = (sign μ : A) * (L.plusGen μ * L.minusGen μ) := by noncomm_ring

lemma numProj_comm_plus_diff {μ ν : Fin 5} (h : μ ≠ ν) :
    L.numProj μ * L.plusGen ν = L.plusGen ν * L.numProj μ := by
  have hmp : L.minusGen μ * L.plusGen ν = -(L.plusGen ν * L.minusGen μ) := by
    have h0 := L.plus_minus_anticomm ν μ
    simp only [h.symm, ↓reduceIte] at h0
    exact swap_anti h0
  have hpp : L.plusGen μ * L.plusGen ν = -(L.plusGen ν * L.plusGen μ) :=
    swap_anti (L.plus_anticomm ν μ)
  unfold numProj
  calc (sign μ : A) * (L.plusGen μ * L.minusGen μ) * L.plusGen ν
      = (sign μ : A) * (L.plusGen μ * (L.minusGen μ * L.plusGen ν)) := by noncomm_ring
    _ = -(sign μ : A) * ((L.plusGen μ * L.plusGen ν) * L.minusGen μ) := by
          rw [hmp]; noncomm_ring
    _ = ((sign μ : A) * L.plusGen ν) * (L.plusGen μ * L.minusGen μ) := by
          rw [hpp]; noncomm_ring
    _ = L.plusGen ν * ((sign μ : A) * (L.plusGen μ * L.minusGen μ)) := by
          rw [← mul_sign_comm sign μ]; noncomm_ring

lemma numProj_comm_minus_diff {μ ν : Fin 5} (h : μ ≠ ν) :
    L.numProj μ * L.minusGen ν = L.minusGen ν * L.numProj μ := by
  have hmm : L.minusGen μ * L.minusGen ν = -(L.minusGen ν * L.minusGen μ) :=
    swap_anti (L.minus_anticomm ν μ)
  have hpm : L.plusGen μ * L.minusGen ν = -(L.minusGen ν * L.plusGen μ) := by
    have h0 := L.plus_minus_anticomm μ ν
    simp only [h, ↓reduceIte] at h0
    have h0' : L.minusGen ν * L.plusGen μ + L.plusGen μ * L.minusGen ν = 0 := by
      rw [add_comm]; exact h0
    exact swap_anti h0'
  unfold numProj
  calc (sign μ : A) * (L.plusGen μ * L.minusGen μ) * L.minusGen ν
      = (sign μ : A) * (L.plusGen μ * (L.minusGen μ * L.minusGen ν)) := by noncomm_ring
    _ = -(sign μ : A) * ((L.plusGen μ * L.minusGen ν) * L.minusGen μ) := by
          rw [hmm]; noncomm_ring
    _ = ((sign μ : A) * L.minusGen ν) * (L.plusGen μ * L.minusGen μ) := by
          rw [hpm]; noncomm_ring
    _ = L.minusGen ν * ((sign μ : A) * (L.plusGen μ * L.minusGen μ)) := by
          rw [← mul_sign_comm sign μ]; noncomm_ring

lemma numProj_comm (μ ν : Fin 5) : L.numProj μ * L.numProj ν = L.numProj ν * L.numProj μ := by
  by_cases h : μ = ν
  · subst h; rfl
  · calc L.numProj μ * L.numProj ν
        = (L.numProj μ * (sign ν : A)) * (L.plusGen ν * L.minusGen ν) := by
            unfold numProj; noncomm_ring
      _ = (sign ν : A) * ((L.numProj μ * L.plusGen ν) * L.minusGen ν) := by
            rw [mul_sign_comm sign ν]; noncomm_ring
      _ = (sign ν : A) * (L.plusGen ν * (L.numProj μ * L.minusGen ν)) := by
            rw [L.numProj_comm_plus_diff h]; noncomm_ring
      _ = (sign ν : A) * (L.plusGen ν * (L.minusGen ν * L.numProj μ)) := by
            rw [L.numProj_comm_minus_diff h]
      _ = L.numProj ν * L.numProj μ := by unfold numProj; noncomm_ring

lemma modeZ_sq (μ : Fin 5) : L.modeZ μ * L.modeZ μ = 1 := by
  unfold modeZ
  calc (2 * L.numProj μ - 1) * (2 * L.numProj μ - 1)
      = 4 * (L.numProj μ * L.numProj μ) - 4 * L.numProj μ + 1 := by noncomm_ring
    _ = 1 := by rw [L.numProj_idem μ]; noncomm_ring

lemma modeZ_comm (μ ν : Fin 5) : L.modeZ μ * L.modeZ ν = L.modeZ ν * L.modeZ μ := by
  unfold modeZ
  calc (2 * L.numProj μ - 1) * (2 * L.numProj ν - 1)
      = 4 * (L.numProj μ * L.numProj ν) - 2 * L.numProj μ - 2 * L.numProj ν + 1 := by noncomm_ring
    _ = 4 * (L.numProj ν * L.numProj μ) - 2 * L.numProj μ - 2 * L.numProj ν + 1 := by
          rw [L.numProj_comm μ ν]
    _ = (2 * L.numProj ν - 1) * (2 * L.numProj μ - 1) := by noncomm_ring

lemma modeZ_anticomm_plus_same (μ : Fin 5) :
    L.modeZ μ * L.plusGen μ + L.plusGen μ * L.modeZ μ = 0 := by
  have h1 : L.numProj μ * L.plusGen μ = L.plusGen μ := by
    unfold numProj
    calc (sign μ : A) * (L.plusGen μ * L.minusGen μ) * L.plusGen μ
        = (sign μ : A) * (L.plusGen μ * (L.minusGen μ * L.plusGen μ)) := by noncomm_ring
      _ = (sign μ : A) * (L.plusGen μ * ((sign μ : A) - L.plusGen μ * L.minusGen μ)) := by
            rw [L.minus_mul_plus_same μ]
      _ = (sign μ : A) * (L.plusGen μ * (sign μ : A)) -
          (sign μ : A) * ((L.plusGen μ * L.plusGen μ) * L.minusGen μ) := by noncomm_ring
      _ = ((sign μ : A) * (sign μ : A)) * L.plusGen μ -
          (sign μ : A) * ((L.plusGen μ * L.plusGen μ) * L.minusGen μ) := by
            rw [mul_sign_comm sign μ]; noncomm_ring
      _ = L.plusGen μ := by rw [L.cast_sign_sq μ, L.plus_sq_zero μ]; simp
  have h2 : L.plusGen μ * L.numProj μ = 0 := by
    unfold numProj
    calc L.plusGen μ * ((sign μ : A) * (L.plusGen μ * L.minusGen μ))
        = (L.plusGen μ * (sign μ : A)) * (L.plusGen μ * L.minusGen μ) := by noncomm_ring
      _ = (sign μ : A) * ((L.plusGen μ * L.plusGen μ) * L.minusGen μ) := by
            rw [mul_sign_comm sign μ]; noncomm_ring
      _ = 0 := by rw [L.plus_sq_zero μ]; simp
  unfold modeZ
  calc (2 * L.numProj μ - 1) * L.plusGen μ + L.plusGen μ * (2 * L.numProj μ - 1)
      = 2 * (L.numProj μ * L.plusGen μ) + 2 * (L.plusGen μ * L.numProj μ) - 2 * L.plusGen μ := by
          noncomm_ring
    _ = 0 := by rw [h1, h2]; noncomm_ring

lemma modeZ_anticomm_minus_same (μ : Fin 5) :
    L.modeZ μ * L.minusGen μ + L.minusGen μ * L.modeZ μ = 0 := by
  have h1 : L.numProj μ * L.minusGen μ = 0 := by
    unfold numProj
    calc (sign μ : A) * (L.plusGen μ * L.minusGen μ) * L.minusGen μ
        = (sign μ : A) * (L.plusGen μ * (L.minusGen μ * L.minusGen μ)) := by noncomm_ring
      _ = 0 := by rw [L.minus_sq_zero μ]; simp
  have h2 : L.minusGen μ * L.numProj μ = L.minusGen μ := by
    unfold numProj
    calc L.minusGen μ * ((sign μ : A) * (L.plusGen μ * L.minusGen μ))
        = (L.minusGen μ * (sign μ : A)) * (L.plusGen μ * L.minusGen μ) := by noncomm_ring
      _ = (sign μ : A) * ((L.minusGen μ * L.plusGen μ) * L.minusGen μ) := by
            rw [mul_sign_comm sign μ]; noncomm_ring
      _ = (sign μ : A) * (((sign μ : A) - L.plusGen μ * L.minusGen μ) * L.minusGen μ) := by
            rw [L.minus_mul_plus_same μ]
      _ = ((sign μ : A) * (sign μ : A)) * L.minusGen μ -
          (sign μ : A) * (L.plusGen μ * (L.minusGen μ * L.minusGen μ)) := by noncomm_ring
      _ = L.minusGen μ := by rw [L.cast_sign_sq μ, L.minus_sq_zero μ]; simp
  unfold modeZ
  calc (2 * L.numProj μ - 1) * L.minusGen μ + L.minusGen μ * (2 * L.numProj μ - 1)
      = 2 * (L.numProj μ * L.minusGen μ) + 2 * (L.minusGen μ * L.numProj μ) - 2 * L.minusGen μ := by
          noncomm_ring
    _ = 0 := by rw [h1, h2]; noncomm_ring

lemma modeZ_comm_plus_diff {μ ν : Fin 5} (h : μ ≠ ν) :
    L.modeZ μ * L.plusGen ν = L.plusGen ν * L.modeZ μ := by
  unfold modeZ
  calc (2 * L.numProj μ - 1) * L.plusGen ν = 2 * (L.numProj μ * L.plusGen ν) - L.plusGen ν := by
        noncomm_ring
    _ = 2 * (L.plusGen ν * L.numProj μ) - L.plusGen ν := by rw [L.numProj_comm_plus_diff h]
    _ = L.plusGen ν * (2 * L.numProj μ - 1) := by noncomm_ring

lemma modeZ_comm_minus_diff {μ ν : Fin 5} (h : μ ≠ ν) :
    L.modeZ μ * L.minusGen ν = L.minusGen ν * L.modeZ μ := by
  unfold modeZ
  calc (2 * L.numProj μ - 1) * L.minusGen ν = 2 * (L.numProj μ * L.minusGen ν) - L.minusGen ν := by
        noncomm_ring
    _ = 2 * (L.minusGen ν * L.numProj μ) - L.minusGen ν := by rw [L.numProj_comm_minus_diff h]
    _ = L.minusGen ν * (2 * L.numProj μ - 1) := by noncomm_ring

theorem spin55Chirality_sq : L.spin55Chirality * L.spin55Chirality = 1 := by
  unfold spin55Chirality
  have c01 := L.modeZ_comm 0 1
  have c02 := L.modeZ_comm 0 2
  have c03 := L.modeZ_comm 0 3
  have c04 := L.modeZ_comm 0 4
  have c12 := L.modeZ_comm 1 2
  have c13 := L.modeZ_comm 1 3
  have c14 := L.modeZ_comm 1 4
  have c23 := L.modeZ_comm 2 3
  have c24 := L.modeZ_comm 2 4
  have c34 := L.modeZ_comm 3 4
  calc (L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4) *
       (L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4)
      = L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * (L.modeZ 4 * L.modeZ 0) *
        L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4 := by noncomm_ring
    _ = L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * (L.modeZ 3 * L.modeZ 0) * L.modeZ 4 *
        L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4 := by rw [← c04]; noncomm_ring
    _ = L.modeZ 0 * L.modeZ 1 * (L.modeZ 2 * L.modeZ 0) * L.modeZ 3 * L.modeZ 4 *
        L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4 := by rw [← c03]; noncomm_ring
    _ = L.modeZ 0 * (L.modeZ 1 * L.modeZ 0) * L.modeZ 2 * L.modeZ 3 * L.modeZ 4 *
        L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4 := by rw [← c02]; noncomm_ring
    _ = (L.modeZ 0 * L.modeZ 0) * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * (L.modeZ 4 * L.modeZ 1) *
        L.modeZ 2 * L.modeZ 3 * L.modeZ 4 := by rw [← c01]; noncomm_ring
    _ = L.modeZ 1 * L.modeZ 2 * (L.modeZ 3 * L.modeZ 1) * L.modeZ 4 *
        L.modeZ 2 * L.modeZ 3 * L.modeZ 4 := by rw [L.modeZ_sq 0, one_mul, ← c14]; noncomm_ring
    _ = L.modeZ 1 * (L.modeZ 2 * L.modeZ 1) * L.modeZ 3 * L.modeZ 4 *
        L.modeZ 2 * L.modeZ 3 * L.modeZ 4 := by rw [← c13]; noncomm_ring
    _ = (L.modeZ 1 * L.modeZ 1) * L.modeZ 2 * L.modeZ 3 * (L.modeZ 4 * L.modeZ 2) *
        L.modeZ 3 * L.modeZ 4 := by rw [← c12]; noncomm_ring
    _ = L.modeZ 2 * (L.modeZ 3 * L.modeZ 2) * L.modeZ 4 * L.modeZ 3 * L.modeZ 4 := by
          rw [L.modeZ_sq 1, one_mul, ← c24]; noncomm_ring
    _ = (L.modeZ 2 * L.modeZ 2) * L.modeZ 3 * (L.modeZ 4 * L.modeZ 3) * L.modeZ 4 := by
          rw [← c23]; noncomm_ring
    _ = (L.modeZ 3 * L.modeZ 3) * (L.modeZ 4 * L.modeZ 4) := by
          rw [L.modeZ_sq 2, one_mul, ← c34]; noncomm_ring
    _ = 1 := by rw [L.modeZ_sq 3, L.modeZ_sq 4, one_mul]

lemma spin55Chirality_anticomm_of (x : A) (k : Fin 5)
    (hsame : L.modeZ k * x + x * L.modeZ k = 0)
    (hdiff : ∀ {μ : Fin 5}, μ ≠ k → L.modeZ μ * x = x * L.modeZ μ) :
    L.spin55Chirality * x + x * L.spin55Chirality = 0 := by
  have hk : x * L.modeZ k = -(L.modeZ k * x) := swap_anti hsame
  unfold spin55Chirality
  rcases (by omega : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 ∨ k.1 = 4) with
    hk0 | hk1 | hk2 | hk3 | hk4
  · have hk' : k = 0 := Fin.ext hk0
    subst hk'
    have h4 := hdiff (by decide : (4 : Fin 5) ≠ 0)
    have h3 := hdiff (by decide : (3 : Fin 5) ≠ 0)
    have h2 := hdiff (by decide : (2 : Fin 5) ≠ 0)
    have h1 := hdiff (by decide : (1 : Fin 5) ≠ 0)
    calc (L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4) * x +
         x * (L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4)
        = L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * (L.modeZ 4 * x) +
          (x * L.modeZ 0) * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4 := by noncomm_ring
      _ = L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * (L.modeZ 3 * x) * L.modeZ 4 -
          (L.modeZ 0 * x) * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4 := by
            rw [h4, hk]; noncomm_ring
      _ = L.modeZ 0 * L.modeZ 1 * (L.modeZ 2 * x) * L.modeZ 3 * L.modeZ 4 -
          (L.modeZ 0 * x) * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4 := by
            rw [h3]; noncomm_ring
      _ = L.modeZ 0 * (L.modeZ 1 * x) * L.modeZ 2 * L.modeZ 3 * L.modeZ 4 -
          (L.modeZ 0 * x) * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4 := by
            rw [h2]; noncomm_ring
      _ = 0 := by rw [h1]; noncomm_ring
  · have hk' : k = 1 := Fin.ext hk1
    subst hk'
    have h4 := hdiff (by decide : (4 : Fin 5) ≠ 1)
    have h3 := hdiff (by decide : (3 : Fin 5) ≠ 1)
    have h2 := hdiff (by decide : (2 : Fin 5) ≠ 1)
    have h0 := hdiff (by decide : (0 : Fin 5) ≠ 1)
    calc (L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4) * x +
         x * (L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4)
        = L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * (L.modeZ 4 * x) +
          (x * L.modeZ 0) * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4 := by noncomm_ring
      _ = L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * (L.modeZ 3 * x) * L.modeZ 4 +
          L.modeZ 0 * (x * L.modeZ 1) * L.modeZ 2 * L.modeZ 3 * L.modeZ 4 := by
            rw [h4, ← h0]; noncomm_ring
      _ = L.modeZ 0 * L.modeZ 1 * (L.modeZ 2 * x) * L.modeZ 3 * L.modeZ 4 -
          L.modeZ 0 * (L.modeZ 1 * x) * L.modeZ 2 * L.modeZ 3 * L.modeZ 4 := by
            rw [h3, hk]; noncomm_ring
      _ = 0 := by rw [h2]; noncomm_ring
  · have hk' : k = 2 := Fin.ext hk2
    subst hk'
    have h4 := hdiff (by decide : (4 : Fin 5) ≠ 2)
    have h3 := hdiff (by decide : (3 : Fin 5) ≠ 2)
    have h1 := hdiff (by decide : (1 : Fin 5) ≠ 2)
    have h0 := hdiff (by decide : (0 : Fin 5) ≠ 2)
    calc (L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4) * x +
         x * (L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4)
        = L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * (L.modeZ 4 * x) +
          (x * L.modeZ 0) * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4 := by noncomm_ring
      _ = L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * (L.modeZ 3 * x) * L.modeZ 4 +
          L.modeZ 0 * (x * L.modeZ 1) * L.modeZ 2 * L.modeZ 3 * L.modeZ 4 := by
            rw [h4, ← h0]; noncomm_ring
      _ = L.modeZ 0 * L.modeZ 1 * (L.modeZ 2 * x) * L.modeZ 3 * L.modeZ 4 +
          L.modeZ 0 * L.modeZ 1 * (x * L.modeZ 2) * L.modeZ 3 * L.modeZ 4 := by
            rw [h3, ← h1]; noncomm_ring
      _ = 0 := by rw [hk]; noncomm_ring
  · have hk' : k = 3 := Fin.ext hk3
    subst hk'
    have h4 := hdiff (by decide : (4 : Fin 5) ≠ 3)
    have h2 := hdiff (by decide : (2 : Fin 5) ≠ 3)
    have h1 := hdiff (by decide : (1 : Fin 5) ≠ 3)
    have h0 := hdiff (by decide : (0 : Fin 5) ≠ 3)
    calc (L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4) * x +
         x * (L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4)
        = L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * (L.modeZ 4 * x) +
          (x * L.modeZ 0) * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4 := by noncomm_ring
      _ = L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * (L.modeZ 3 * x) * L.modeZ 4 +
          L.modeZ 0 * (x * L.modeZ 1) * L.modeZ 2 * L.modeZ 3 * L.modeZ 4 := by
            rw [h4, ← h0]; noncomm_ring
      _ = L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * (L.modeZ 3 * x) * L.modeZ 4 +
          L.modeZ 0 * L.modeZ 1 * (x * L.modeZ 2) * L.modeZ 3 * L.modeZ 4 := by
            rw [← h1]; noncomm_ring
      _ = L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * (L.modeZ 3 * x) * L.modeZ 4 +
          L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * (x * L.modeZ 3) * L.modeZ 4 := by
            rw [← h2]; noncomm_ring
      _ = 0 := by rw [hk]; noncomm_ring
  · have hk' : k = 4 := Fin.ext hk4
    subst hk'
    have h3 := hdiff (by decide : (3 : Fin 5) ≠ 4)
    have h2 := hdiff (by decide : (2 : Fin 5) ≠ 4)
    have h1 := hdiff (by decide : (1 : Fin 5) ≠ 4)
    have h0 := hdiff (by decide : (0 : Fin 5) ≠ 4)
    calc (L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4) * x +
         x * (L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4)
        = L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * (L.modeZ 4 * x) +
          (x * L.modeZ 0) * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * L.modeZ 4 := by noncomm_ring
      _ = L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * (L.modeZ 4 * x) +
          L.modeZ 0 * (x * L.modeZ 1) * L.modeZ 2 * L.modeZ 3 * L.modeZ 4 := by
            rw [← h0]; noncomm_ring
      _ = L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * (L.modeZ 4 * x) +
          L.modeZ 0 * L.modeZ 1 * (x * L.modeZ 2) * L.modeZ 3 * L.modeZ 4 := by
            rw [← h1]; noncomm_ring
      _ = L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * (L.modeZ 4 * x) +
          L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * (x * L.modeZ 3) * L.modeZ 4 := by
            rw [← h2]; noncomm_ring
      _ = L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * (L.modeZ 4 * x) +
          L.modeZ 0 * L.modeZ 1 * L.modeZ 2 * L.modeZ 3 * (x * L.modeZ 4) := by
            rw [← h3]; noncomm_ring
      _ = 0 := by rw [hk]; noncomm_ring

theorem spin55Chirality_anticomm_plus (μ : Fin 5) :
    L.spin55Chirality * L.plusGen μ + L.plusGen μ * L.spin55Chirality = 0 :=
  L.spin55Chirality_anticomm_of (L.plusGen μ) μ
    (L.modeZ_anticomm_plus_same μ) (fun h => L.modeZ_comm_plus_diff h)

theorem spin55Chirality_anticomm_minus (μ : Fin 5) :
    L.spin55Chirality * L.minusGen μ + L.minusGen μ * L.spin55Chirality = 0 :=
  L.spin55Chirality_anticomm_of (L.minusGen μ) μ
    (L.modeZ_anticomm_minus_same μ) (fun h => L.modeZ_comm_minus_diff h)

/-- Two-mode orthogonal idempotent realization of `TripotentFrame A` inside `LightconeCAR5`. -/
def toModeTripotentFrame (μ ν : Fin 5) : TripotentFrame A where
  Pp := L.numProj μ * (1 - L.numProj ν)
  Pm := (1 - L.numProj μ) * L.numProj ν
  hpp := by
    have c := L.numProj_comm μ ν
    have h1 : (1 - L.numProj ν) * L.numProj μ = L.numProj μ * (1 - L.numProj ν) := by
      calc (1 - L.numProj ν) * L.numProj μ = L.numProj μ - L.numProj ν * L.numProj μ := by noncomm_ring
        _ = L.numProj μ - L.numProj μ * L.numProj ν := by rw [c]
        _ = L.numProj μ * (1 - L.numProj ν) := by noncomm_ring
    have h2 : (1 - L.numProj ν) * (1 - L.numProj ν) = 1 - L.numProj ν := by
      calc (1 - L.numProj ν) * (1 - L.numProj ν)
          = 1 - 2 * L.numProj ν + L.numProj ν * L.numProj ν := by noncomm_ring
        _ = 1 - L.numProj ν := by rw [L.numProj_idem ν]; noncomm_ring
    calc (L.numProj μ * (1 - L.numProj ν)) * (L.numProj μ * (1 - L.numProj ν))
        = L.numProj μ * ((1 - L.numProj ν) * L.numProj μ) * (1 - L.numProj ν) := by noncomm_ring
      _ = (L.numProj μ * L.numProj μ) * ((1 - L.numProj ν) * (1 - L.numProj ν)) := by
            rw [h1]; noncomm_ring
      _ = L.numProj μ * (1 - L.numProj ν) := by rw [L.numProj_idem μ, h2]
  hmm := by
    have c := L.numProj_comm μ ν
    have h1 : (1 - L.numProj μ) * (1 - L.numProj μ) = 1 - L.numProj μ := by
      calc (1 - L.numProj μ) * (1 - L.numProj μ)
          = 1 - 2 * L.numProj μ + L.numProj μ * L.numProj μ := by noncomm_ring
        _ = 1 - L.numProj μ := by rw [L.numProj_idem μ]; noncomm_ring
    have h2 : L.numProj ν * (1 - L.numProj μ) = (1 - L.numProj μ) * L.numProj ν := by
      calc L.numProj ν * (1 - L.numProj μ) = L.numProj ν - L.numProj ν * L.numProj μ := by noncomm_ring
        _ = L.numProj ν - L.numProj μ * L.numProj ν := by rw [c]
        _ = (1 - L.numProj μ) * L.numProj ν := by noncomm_ring
    calc ((1 - L.numProj μ) * L.numProj ν) * ((1 - L.numProj μ) * L.numProj ν)
        = (1 - L.numProj μ) * (L.numProj ν * (1 - L.numProj μ)) * L.numProj ν := by noncomm_ring
      _ = ((1 - L.numProj μ) * (1 - L.numProj μ)) * (L.numProj ν * L.numProj ν) := by
            rw [h2]; noncomm_ring
      _ = (1 - L.numProj μ) * L.numProj ν := by rw [h1, L.numProj_idem ν]
  hpm := by
    have c := L.numProj_comm μ ν
    have h1 : (1 - L.numProj ν) * (1 - L.numProj μ) = (1 - L.numProj μ) * (1 - L.numProj ν) := by
      calc (1 - L.numProj ν) * (1 - L.numProj μ)
          = 1 - L.numProj ν - L.numProj μ + L.numProj ν * L.numProj μ := by noncomm_ring
        _ = 1 - L.numProj ν - L.numProj μ + L.numProj μ * L.numProj ν := by rw [c]
        _ = (1 - L.numProj μ) * (1 - L.numProj ν) := by noncomm_ring
    calc (L.numProj μ * (1 - L.numProj ν)) * ((1 - L.numProj μ) * L.numProj ν)
        = L.numProj μ * ((1 - L.numProj ν) * (1 - L.numProj μ)) * L.numProj ν := by noncomm_ring
      _ = (L.numProj μ * (1 - L.numProj μ)) * ((1 - L.numProj ν) * L.numProj ν) := by
            rw [h1]; noncomm_ring
      _ = (L.numProj μ - L.numProj μ * L.numProj μ) * (L.numProj ν - L.numProj ν * L.numProj ν) := by
            noncomm_ring
      _ = 0 := by rw [L.numProj_idem μ, L.numProj_idem ν]; noncomm_ring
  hmp := by
    have c := L.numProj_comm μ ν
    have h1 : L.numProj ν * L.numProj μ = L.numProj μ * L.numProj ν := c.symm
    calc ((1 - L.numProj μ) * L.numProj ν) * (L.numProj μ * (1 - L.numProj ν))
        = (1 - L.numProj μ) * (L.numProj ν * L.numProj μ) * (1 - L.numProj ν) := by noncomm_ring
      _ = ((1 - L.numProj μ) * L.numProj μ) * (L.numProj ν * (1 - L.numProj ν)) := by
            rw [h1]; noncomm_ring
      _ = (L.numProj μ - L.numProj μ * L.numProj μ) * (L.numProj ν - L.numProj ν * L.numProj ν) := by
            noncomm_ring
      _ = 0 := by rw [L.numProj_idem μ, L.numProj_idem ν]; noncomm_ring

/-- Chiral idempotent `TripotentFrame A` from `spin55Chirality` when `2` is invertible. -/
def toChiralityTripotentFrame [Invertible (2 : A)] : TripotentFrame A where
  Pp := ⅟(2 : A) * (1 + L.spin55Chirality)
  Pm := ⅟(2 : A) * (1 - L.spin55Chirality)
  hpp := by
    have h2 : (2 : A) * ⅟(2 : A) = 1 := mul_invOf_self 2
    have hc : ∀ Z : A, ⅟(2 : A) * Z = Z * ⅟(2 : A) := by
      intro Z
      calc ⅟(2 : A) * Z = ⅟(2 : A) * Z * (2 * ⅟(2 : A)) := by rw [h2, mul_one]
        _ = (⅟(2 : A) * 2) * Z * ⅟(2 : A) := by noncomm_ring
        _ = Z * ⅟(2 : A) := by rw [invOf_mul_self, one_mul]
    calc (⅟(2 : A) * (1 + L.spin55Chirality)) * (⅟(2 : A) * (1 + L.spin55Chirality))
        = ⅟(2 : A) * ((1 + L.spin55Chirality) * ⅟(2 : A)) * (1 + L.spin55Chirality) := by noncomm_ring
      _ = (⅟(2 : A) * ⅟(2 : A)) * ((1 + L.spin55Chirality) * (1 + L.spin55Chirality)) := by
            rw [← hc]; noncomm_ring
      _ = (⅟(2 : A) * ⅟(2 : A)) * (2 * (1 + L.spin55Chirality)) := by
            have hs : (1 + L.spin55Chirality) * (1 + L.spin55Chirality) = 2 * (1 + L.spin55Chirality) := by
              calc (1 + L.spin55Chirality) * (1 + L.spin55Chirality)
                  = 1 + 2 * L.spin55Chirality + L.spin55Chirality * L.spin55Chirality := by noncomm_ring
                _ = 2 * (1 + L.spin55Chirality) := by rw [L.spin55Chirality_sq]; noncomm_ring
            rw [hs]
      _ = ⅟(2 : A) * (⅟(2 : A) * 2) * (1 + L.spin55Chirality) := by noncomm_ring
      _ = ⅟(2 : A) * (1 + L.spin55Chirality) := by rw [invOf_mul_self, mul_one]
  hmm := by
    have h2 : (2 : A) * ⅟(2 : A) = 1 := mul_invOf_self 2
    have hc : ∀ Z : A, ⅟(2 : A) * Z = Z * ⅟(2 : A) := by
      intro Z
      calc ⅟(2 : A) * Z = ⅟(2 : A) * Z * (2 * ⅟(2 : A)) := by rw [h2, mul_one]
        _ = (⅟(2 : A) * 2) * Z * ⅟(2 : A) := by noncomm_ring
        _ = Z * ⅟(2 : A) := by rw [invOf_mul_self, one_mul]
    calc (⅟(2 : A) * (1 - L.spin55Chirality)) * (⅟(2 : A) * (1 - L.spin55Chirality))
        = ⅟(2 : A) * ((1 - L.spin55Chirality) * ⅟(2 : A)) * (1 - L.spin55Chirality) := by noncomm_ring
      _ = (⅟(2 : A) * ⅟(2 : A)) * ((1 - L.spin55Chirality) * (1 - L.spin55Chirality)) := by
            rw [← hc]; noncomm_ring
      _ = (⅟(2 : A) * ⅟(2 : A)) * (2 * (1 - L.spin55Chirality)) := by
            have hs : (1 - L.spin55Chirality) * (1 - L.spin55Chirality) = 2 * (1 - L.spin55Chirality) := by
              calc (1 - L.spin55Chirality) * (1 - L.spin55Chirality)
                  = 1 - 2 * L.spin55Chirality + L.spin55Chirality * L.spin55Chirality := by noncomm_ring
                _ = 2 * (1 - L.spin55Chirality) := by rw [L.spin55Chirality_sq]; noncomm_ring
            rw [hs]
      _ = ⅟(2 : A) * (⅟(2 : A) * 2) * (1 - L.spin55Chirality) := by noncomm_ring
      _ = ⅟(2 : A) * (1 - L.spin55Chirality) := by rw [invOf_mul_self, mul_one]
  hpm := by
    have h2 : (2 : A) * ⅟(2 : A) = 1 := mul_invOf_self 2
    have hc : ∀ Z : A, ⅟(2 : A) * Z = Z * ⅟(2 : A) := by
      intro Z
      calc ⅟(2 : A) * Z = ⅟(2 : A) * Z * (2 * ⅟(2 : A)) := by rw [h2, mul_one]
        _ = (⅟(2 : A) * 2) * Z * ⅟(2 : A) := by noncomm_ring
        _ = Z * ⅟(2 : A) := by rw [invOf_mul_self, one_mul]
    calc (⅟(2 : A) * (1 + L.spin55Chirality)) * (⅟(2 : A) * (1 - L.spin55Chirality))
        = ⅟(2 : A) * ((1 + L.spin55Chirality) * ⅟(2 : A)) * (1 - L.spin55Chirality) := by noncomm_ring
      _ = (⅟(2 : A) * ⅟(2 : A)) * ((1 + L.spin55Chirality) * (1 - L.spin55Chirality)) := by
            rw [← hc]; noncomm_ring
      _ = (⅟(2 : A) * ⅟(2 : A)) * (1 - L.spin55Chirality * L.spin55Chirality) := by noncomm_ring
      _ = 0 := by rw [L.spin55Chirality_sq, sub_self, mul_zero]
  hmp := by
    have h2 : (2 : A) * ⅟(2 : A) = 1 := mul_invOf_self 2
    have hc : ∀ Z : A, ⅟(2 : A) * Z = Z * ⅟(2 : A) := by
      intro Z
      calc ⅟(2 : A) * Z = ⅟(2 : A) * Z * (2 * ⅟(2 : A)) := by rw [h2, mul_one]
        _ = (⅟(2 : A) * 2) * Z * ⅟(2 : A) := by noncomm_ring
        _ = Z * ⅟(2 : A) := by rw [invOf_mul_self, one_mul]
    calc (⅟(2 : A) * (1 - L.spin55Chirality)) * (⅟(2 : A) * (1 + L.spin55Chirality))
        = ⅟(2 : A) * ((1 - L.spin55Chirality) * ⅟(2 : A)) * (1 + L.spin55Chirality) := by noncomm_ring
      _ = (⅟(2 : A) * ⅟(2 : A)) * ((1 - L.spin55Chirality) * (1 + L.spin55Chirality)) := by
            rw [← hc]; noncomm_ring
      _ = (⅟(2 : A) * ⅟(2 : A)) * (1 - L.spin55Chirality * L.spin55Chirality) := by noncomm_ring
      _ = 0 := by rw [L.spin55Chirality_sq, sub_self, mul_zero]

theorem toChiralityTripotentFrame_J_eq [Invertible (2 : A)] :
    (L.toChiralityTripotentFrame).J = L.spin55Chirality := by
  unfold TripotentFrame.J toChiralityTripotentFrame
  calc ⅟(2 : A) * (1 + L.spin55Chirality) - ⅟(2 : A) * (1 - L.spin55Chirality)
      = (⅟(2 : A) * 2) * L.spin55Chirality := by noncomm_ring
    _ = L.spin55Chirality := by rw [invOf_mul_self, one_mul]

end LightconeCAR5

end Spin55Lightcone

section ConcreteInhabitants

/-- Concrete `3 × 3` matrix realization of a non-trivial 5-graded `TripotentFrame`. -/
def mat3Pp : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]

def mat3Pm : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 0; 0, 0, 1]

def mat3TripotentFrame : TripotentFrame (Matrix (Fin 3) (Fin 3) ℝ) where
  Pp := mat3Pp
  Pm := mat3Pm
  hpp := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat3Pp, Matrix.mul_apply, Fin.sum_univ_three]
  hmm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat3Pm, Matrix.mul_apply, Fin.sum_univ_three]
  hpm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat3Pp, mat3Pm, Matrix.mul_apply, Fin.sum_univ_three]
  hmp := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat3Pp, mat3Pm, Matrix.mul_apply, Fin.sum_univ_three]

/-- Non-triviality across `J`, `P0`, all 5 Peirce grades, and non-commutativity in `M₃(ℝ)`. -/
theorem mat3TripotentFrame_nontrivial :
    let X : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 1; 1, 1, 1; 1, 1, 1]
    let S : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
    mat3TripotentFrame.J ≠ 0 ∧
    mat3TripotentFrame.P0 ≠ 0 ∧
    mat3TripotentFrame.gradeP2 X ≠ 0 ∧
    mat3TripotentFrame.gradeP1 X ≠ 0 ∧
    mat3TripotentFrame.grade0 X ≠ 0 ∧
    mat3TripotentFrame.gradeM1 X ≠ 0 ∧
    mat3TripotentFrame.gradeM2 X ≠ 0 ∧
    mat3TripotentFrame.J * S ≠ S * mat3TripotentFrame.J := by
  intro X S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
    norm_num [TripotentFrame.J, mat3TripotentFrame, mat3Pp, mat3Pm] at h00
  · intro h
    have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) h
    norm_num [TripotentFrame.P0, mat3TripotentFrame, mat3Pp, mat3Pm] at h11
  · intro h
    have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) h
    norm_num [TripotentFrame.gradeP2, mat3TripotentFrame, mat3Pp, mat3Pm, X,
      Matrix.mul_apply, Fin.sum_univ_three] at h02
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h
    simp only [TripotentFrame.gradeP1, TripotentFrame.P0, mat3TripotentFrame, mat3Pp, mat3Pm, X,
      Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      Fin.sum_univ_three] at h01
    norm_num at h01
  · intro h
    have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) h
    simp only [TripotentFrame.grade0, TripotentFrame.P0, mat3TripotentFrame, mat3Pp, mat3Pm, X,
      Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      Fin.sum_univ_three] at h11
    norm_num at h11
  · intro h
    have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 0) h
    simp only [TripotentFrame.gradeM1, TripotentFrame.P0, mat3TripotentFrame, mat3Pp, mat3Pm, X,
      Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      Fin.sum_univ_three] at h10
    norm_num at h10
  · intro h
    have h20 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 0) h
    norm_num [TripotentFrame.gradeM2, mat3TripotentFrame, mat3Pp, mat3Pm, X,
      Matrix.mul_apply, Fin.sum_univ_three] at h20
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h
    simp only [TripotentFrame.J, mat3TripotentFrame, mat3Pp, mat3Pm, S,
      Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_three] at h01
    norm_num at h01

/-- 5-mode Jordan-Wigner Fock space `ℤ^(2^5)` realizing `LightconeCAR5`. -/
abbrev Fock32 := (Fin 5 → Bool) → ℤ

def splitLightconeSign : Fin 5 → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => -1
  | 3 => -1
  | 4 => 1

lemma splitLightconeSign_sq (μ : Fin 5) :
    splitLightconeSign μ * splitLightconeSign μ = 1 := by
  fin_cases μ <;> norm_num [splitLightconeSign]

private def flipBit (μ : Fin 5) (b : Fin 5 → Bool) : Fin 5 → Bool :=
  fun k => if k = μ then !b k else b k

private lemma flipBit_self (μ : Fin 5) (b : Fin 5 → Bool) : flipBit μ (flipBit μ b) = b := by
  funext k
  by_cases h : k = μ <;> simp [flipBit, h]

private lemma flipBit_comm (μ ν : Fin 5) (b : Fin 5 → Bool) :
    flipBit μ (flipBit ν b) = flipBit ν (flipBit μ b) := by
  by_cases hμν : μ = ν
  · subst hμν; rfl
  · funext k
    by_cases h1 : k = μ
    · subst h1
      simp [flipBit, hμν]
    · by_cases h2 : k = ν
      · subst h2
        simp [flipBit, Ne.symm hμν]
      · simp [flipBit, h1, h2]

private lemma flipBit_apply_self (μ : Fin 5) (b : Fin 5 → Bool) : flipBit μ b μ = !b μ := by
  unfold flipBit
  simp only [↓reduceIte]

private lemma flipBit_apply_ne {μ ν : Fin 5} (h : ν ≠ μ) (b : Fin 5 → Bool) :
    flipBit μ b ν = b ν := by
  simp [flipBit, h]

private def jwSign (μ : Fin 5) (b : Fin 5 → Bool) : ℤ :=
  ∏ k : Fin 5, if k < μ ∧ b k = true then -1 else 1

private lemma jwSign_sq (μ : Fin 5) (b : Fin 5 → Bool) : jwSign μ b * jwSign μ b = 1 := by
  unfold jwSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun k _ => ?_
  by_cases hk : k < μ ∧ b k = true <;> simp [hk]

private lemma jwSign_flipBit_self (μ : Fin 5) (b : Fin 5 → Bool) :
    jwSign μ (flipBit μ b) = jwSign μ b := by
  unfold jwSign
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : k < μ
  · have hne : k ≠ μ := ne_of_lt hk
    simp [hk, flipBit_apply_ne hne]
  · simp [hk]

private lemma jwSign_flipBit_gt {μ ν : Fin 5} (h : μ < ν) (b : Fin 5 → Bool) :
    jwSign μ (flipBit ν b) = jwSign μ b := by
  unfold jwSign
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : k < μ
  · have hne : k ≠ ν := ne_of_lt (lt_trans hk h)
    simp [hk, flipBit_apply_ne hne]
  · simp [hk]

private lemma jwSign_flipBit_lt {μ ν : Fin 5} (h : ν < μ) (b : Fin 5 → Bool) :
    jwSign μ (flipBit ν b) = -(jwSign μ b) := by
  unfold jwSign
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ν)]
  conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ν)]
  have hrest :
      (∏ k ∈ Finset.univ.erase ν, if k < μ ∧ flipBit ν b k = true then (-1 : ℤ) else 1) =
        ∏ k ∈ Finset.univ.erase ν, if k < μ ∧ b k = true then (-1 : ℤ) else 1 := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hne : k ≠ ν := (Finset.mem_erase.mp hk).1
    simp [flipBit_apply_ne hne]
  rw [hrest, flipBit_apply_self]
  cases hb : b ν <;> simp [h]

private lemma jwSign_anticomm_pair {μ ν : Fin 5} (h : μ ≠ ν) (b : Fin 5 → Bool) :
    jwSign μ b * jwSign ν (flipBit μ b) + jwSign ν b * jwSign μ (flipBit ν b) = 0 := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [jwSign_flipBit_lt hlt, jwSign_flipBit_gt hlt]
    ring
  · rw [jwSign_flipBit_gt hgt, jwSign_flipBit_lt hgt]
    ring

def jwPlus (sign : Fin 5 → ℤ) (μ : Fin 5) : Module.End ℤ Fock32 where
  toFun ψ b := if b μ = true then (sign μ * jwSign μ b) * ψ (flipBit μ b) else 0
  map_add' ψ₁ ψ₂ := by
    funext b
    by_cases h : b μ = true <;> simp [h]; ring
  map_smul' c ψ := by
    funext b
    by_cases h : b μ = true <;> simp [h]; ring

def jwMinus (μ : Fin 5) : Module.End ℤ Fock32 where
  toFun ψ b := if b μ = false then jwSign μ b * ψ (flipBit μ b) else 0
  map_add' ψ₁ ψ₂ := by
    funext b
    by_cases h : b μ = false <;> simp [h]; ring
  map_smul' c ψ := by
    funext b
    by_cases h : b μ = false <;> simp [h]; ring

private lemma jwPlus_sq_zero (sign : Fin 5 → ℤ) (μ : Fin 5) :
    jwPlus sign μ * jwPlus sign μ = 0 := by
  refine LinearMap.ext fun ψ => funext fun b => ?_
  change (jwPlus sign μ (jwPlus sign μ ψ)) b = 0
  dsimp [jwPlus]
  by_cases h : b μ = true
  · simp [h, flipBit_apply_self]
  · simp [h]

private lemma jwMinus_sq_zero (μ : Fin 5) : jwMinus μ * jwMinus μ = 0 := by
  refine LinearMap.ext fun ψ => funext fun b => ?_
  change (jwMinus μ (jwMinus μ ψ)) b = 0
  dsimp [jwMinus]
  by_cases h : b μ = false
  · simp [h, flipBit_apply_self]
  · simp [h]

private lemma jwPlus_anticomm (sign : Fin 5 → ℤ) (μ ν : Fin 5) :
    jwPlus sign μ * jwPlus sign ν + jwPlus sign ν * jwPlus sign μ = 0 := by
  by_cases h : μ = ν
  · subst h
    rw [jwPlus_sq_zero, add_zero]
  · refine LinearMap.ext fun ψ => funext fun b => ?_
    change (jwPlus sign μ (jwPlus sign ν ψ)) b + (jwPlus sign ν (jwPlus sign μ ψ)) b = 0
    dsimp [jwPlus]
    by_cases hμ : b μ = true <;> by_cases hν : b ν = true
    · have hf1 : flipBit μ b ν = true := by rw [flipBit_apply_ne (Ne.symm h)]; exact hν
      have hf2 : flipBit ν b μ = true := by rw [flipBit_apply_ne h]; exact hμ
      simp only [hμ, hν, hf1, hf2, ↓reduceIte]
      rw [flipBit_comm ν μ b]
      calc sign μ * jwSign μ b * (sign ν * jwSign ν (flipBit μ b) * ψ (flipBit μ (flipBit ν b))) +
            sign ν * jwSign ν b * (sign μ * jwSign μ (flipBit ν b) * ψ (flipBit μ (flipBit ν b)))
          = sign μ * sign ν * ψ (flipBit μ (flipBit ν b)) *
              (jwSign μ b * jwSign ν (flipBit μ b) + jwSign ν b * jwSign μ (flipBit ν b)) := by
              ring
        _ = 0 := by rw [jwSign_anticomm_pair h b, mul_zero]
    · have hf1 : flipBit μ b ν ≠ true := by rw [flipBit_apply_ne (Ne.symm h)]; exact hν
      simp [hμ, hν, hf1]
    · have hf2 : flipBit ν b μ ≠ true := by rw [flipBit_apply_ne h]; exact hμ
      simp [hμ, hν, hf2]
    · simp [hμ, hν]

private lemma jwMinus_anticomm (μ ν : Fin 5) :
    jwMinus μ * jwMinus ν + jwMinus ν * jwMinus μ = 0 := by
  by_cases h : μ = ν
  · subst h
    rw [jwMinus_sq_zero, add_zero]
  · refine LinearMap.ext fun ψ => funext fun b => ?_
    change (jwMinus μ (jwMinus ν ψ)) b + (jwMinus ν (jwMinus μ ψ)) b = 0
    dsimp [jwMinus]
    by_cases hμ : b μ = false <;> by_cases hν : b ν = false
    · have hf1 : flipBit μ b ν = false := by rw [flipBit_apply_ne (Ne.symm h)]; exact hν
      have hf2 : flipBit ν b μ = false := by rw [flipBit_apply_ne h]; exact hμ
      simp only [hμ, hν, hf1, hf2, ↓reduceIte]
      rw [flipBit_comm ν μ b]
      calc jwSign μ b * (jwSign ν (flipBit μ b) * ψ (flipBit μ (flipBit ν b))) +
            jwSign ν b * (jwSign μ (flipBit ν b) * ψ (flipBit μ (flipBit ν b)))
          = ψ (flipBit μ (flipBit ν b)) *
              (jwSign μ b * jwSign ν (flipBit μ b) + jwSign ν b * jwSign μ (flipBit ν b)) := by
              ring
        _ = 0 := by rw [jwSign_anticomm_pair h b, mul_zero]
    · have hf1 : flipBit μ b ν ≠ false := by rw [flipBit_apply_ne (Ne.symm h)]; exact hν
      simp [hμ, hν, hf1]
    · have hf2 : flipBit ν b μ ≠ false := by rw [flipBit_apply_ne h]; exact hμ
      simp [hμ, hν, hf2]
    · simp [hμ, hν]

private lemma jwPlus_minus_anticomm (sign : Fin 5 → ℤ) (μ ν : Fin 5) :
    jwPlus sign μ * jwMinus ν + jwMinus ν * jwPlus sign μ =
      if μ = ν then (sign μ : Module.End ℤ Fock32) else 0 := by
  by_cases h : μ = ν
  · subst h
    simp only [↓reduceIte]
    refine LinearMap.ext fun ψ => funext fun b => ?_
    change (jwPlus sign μ (jwMinus μ ψ)) b + (jwMinus μ (jwPlus sign μ ψ)) b =
      ((sign μ : Module.End ℤ Fock32) ψ) b
    dsimp [jwPlus, jwMinus]
    cases hb : b μ
    · have hf : flipBit μ b μ = true := by simp [flipBit_apply_self, hb]
      simp [hf, flipBit_self, jwSign_flipBit_self]
      calc jwSign μ b * (sign μ * jwSign μ b * ψ b)
          = sign μ * (jwSign μ b * jwSign μ b) * ψ b := by ring
        _ = sign μ * ψ b := by rw [jwSign_sq, mul_one]
    · have hf : flipBit μ b μ = false := by simp [flipBit_apply_self, hb]
      simp [hf, flipBit_self, jwSign_flipBit_self]
      calc sign μ * jwSign μ b * (jwSign μ b * ψ b)
          = sign μ * (jwSign μ b * jwSign μ b) * ψ b := by ring
        _ = sign μ * ψ b := by rw [jwSign_sq, mul_one]
  · simp only [h, ↓reduceIte]
    refine LinearMap.ext fun ψ => funext fun b => ?_
    change (jwPlus sign μ (jwMinus ν ψ)) b + (jwMinus ν (jwPlus sign μ ψ)) b = 0
    dsimp [jwPlus, jwMinus]
    by_cases hμ : b μ = true <;> by_cases hν : b ν = false
    · have hf1 : flipBit μ b ν = false := by rw [flipBit_apply_ne (Ne.symm h)]; exact hν
      have hf2 : flipBit ν b μ = true := by rw [flipBit_apply_ne h]; exact hμ
      simp only [hμ, hν, hf1, hf2, ↓reduceIte]
      rw [flipBit_comm ν μ b]
      calc sign μ * jwSign μ b * (jwSign ν (flipBit μ b) * ψ (flipBit μ (flipBit ν b))) +
            jwSign ν b * (sign μ * jwSign μ (flipBit ν b) * ψ (flipBit μ (flipBit ν b)))
          = sign μ * ψ (flipBit μ (flipBit ν b)) *
              (jwSign μ b * jwSign ν (flipBit μ b) + jwSign ν b * jwSign μ (flipBit ν b)) := by
              ring
        _ = 0 := by rw [jwSign_anticomm_pair h b, mul_zero]
    · have hf1 : flipBit μ b ν ≠ false := by rw [flipBit_apply_ne (Ne.symm h)]; exact hν
      simp [hμ, hν, hf1]
    · have hf2 : flipBit ν b μ ≠ true := by rw [flipBit_apply_ne h]; exact hμ
      simp [hμ, hν, hf2]
    · simp [hμ, hν]

/-- Concrete 5-mode indefinite-signature `LightconeCAR5` over `Module.End ℤ Fock32`. -/
def concreteLightconeCAR5 : LightconeCAR5 (Module.End ℤ Fock32) splitLightconeSign where
  plusGen := jwPlus splitLightconeSign
  minusGen := jwMinus
  sign_sq := splitLightconeSign_sq
  plus_sq_zero := jwPlus_sq_zero splitLightconeSign
  minus_sq_zero := jwMinus_sq_zero
  plus_anticomm := jwPlus_anticomm splitLightconeSign
  minus_anticomm := jwMinus_anticomm
  plus_minus_anticomm := jwPlus_minus_anticomm splitLightconeSign

/-- Non-triviality and non-commutativity of `concreteLightconeCAR5` in `Module.End ℤ Fock32`. -/
theorem concreteLightconeCAR5_nontrivial :
    concreteLightconeCAR5.plusGen 0 ≠ 0 ∧
    concreteLightconeCAR5.minusGen 0 ≠ 0 ∧
    concreteLightconeCAR5.spin55Chirality ≠ 0 ∧
    concreteLightconeCAR5.plusGen 0 * concreteLightconeCAR5.minusGen 0 ≠
      concreteLightconeCAR5.minusGen 0 * concreteLightconeCAR5.plusGen 0 := by
  let ψ1 : Fock32 := fun _ => 1
  let bT : Fin 5 → Bool := fun _ => true
  let bF : Fin 5 → Bool := fun _ => false
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hval := congrArg (fun f : Module.End ℤ Fock32 => f ψ1 bT) h
    have hjw : jwSign 0 bT = 1 := by simp [jwSign]
    simp [concreteLightconeCAR5, jwPlus, splitLightconeSign, ψ1, bT, hjw] at hval
  · intro h
    have hval := congrArg (fun f : Module.End ℤ Fock32 => f ψ1 bF) h
    have hjw : jwSign 0 bF = 1 := by simp [jwSign]
    simp [concreteLightconeCAR5, jwMinus, ψ1, bF, hjw] at hval
  · intro h
    have hsq := concreteLightconeCAR5.spin55Chirality_sq
    rw [h, zero_mul] at hsq
    have hval := congrArg (fun f : Module.End ℤ Fock32 => f ψ1 bT) hsq
    simp [ψ1] at hval
  · intro h
    have hval := congrArg (fun f : Module.End ℤ Fock32 => f ψ1 bT) h
    have hjw : jwSign 0 bT = 1 := by simp [jwSign]
    have hjwF : jwSign 0 (flipBit 0 bT) = 1 := by rw [jwSign_flipBit_self]; exact hjw
    have hL : (concreteLightconeCAR5.plusGen 0 * concreteLightconeCAR5.minusGen 0) ψ1 bT = 1 := by
      change (jwPlus splitLightconeSign 0 (jwMinus 0 ψ1)) bT = 1
      simp [jwPlus, jwMinus, splitLightconeSign, ψ1, bT, flipBit_apply_self, hjw, hjwF]
    have hR : (concreteLightconeCAR5.minusGen 0 * concreteLightconeCAR5.plusGen 0) ψ1 bT = 0 := by
      change (jwMinus 0 (jwPlus splitLightconeSign 0 ψ1)) bT = 0
      simp [jwMinus, bT]
    rw [hL, hR] at hval
    omega

/-- Concrete off-diagonal `3 × 3` real matrices witnessing non-commutativity of `mat3Pp` in `M₃(ℝ)`. -/
def mat3A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
def mat3B : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 1, 0, 0; 0, 0, 0]

/-- Direct T16 non-commutativity witness for `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem mat3_mul_noncomm : mat3A * mat3B ≠ mat3B * mat3A := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
  simp [mat3A, mat3B, Matrix.mul_apply, Fin.sum_univ_three] at h00

/-- Direct non-commutativity witness involving `mat3Pp` in `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem mat3Pp_mul_noncomm : mat3Pp * mat3A ≠ mat3A * mat3Pp := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h
  simp [mat3Pp, mat3A, Matrix.mul_apply, Fin.sum_univ_three] at h01

end ConcreteInhabitants

section GLpqSupermatrixTripotent

open InfoGeometry.Superalgebra.GLpqRootWeightLattices

/-- Bosonic block projector `Pp = diag(I_p, 0)` on `GLpqSuperalgebra p q R`. -/
def glpqParityPp (p q : ℕ) (R : Type*) [Zero R] [One R] : GLpqSuperalgebra p q R :=
  Matrix.fromBlocks 1 0 0 0

/-- Fermionic block projector `Pm = diag(0, I_q)` on `GLpqSuperalgebra p q R`. -/
def glpqParityPm (p q : ℕ) (R : Type*) [Zero R] [One R] : GLpqSuperalgebra p q R :=
  Matrix.fromBlocks 0 0 0 1

/-- Two-projector `gl(p|q)` supermatrix parity decomposition (`Pp = diag(I_p, 0)`,
    `Pm = diag(0, I_q)`, `P0 = 0`, `J = diag(I_p, -I_q)`) as a `TripotentFrame`. -/
def glpqParityTripotentFrame (p q : ℕ) (R : Type*) [Ring R] :
    TripotentFrame (GLpqSuperalgebra p q R) where
  Pp := glpqParityPp p q R
  Pm := glpqParityPm p q R
  hpp := by
    unfold glpqParityPp
    rw [Matrix.fromBlocks_multiply]
    simp
  hmm := by
    unfold glpqParityPm
    rw [Matrix.fromBlocks_multiply]
    simp
  hpm := by
    unfold glpqParityPp glpqParityPm
    rw [Matrix.fromBlocks_multiply]
    simp
  hmp := by
    unfold glpqParityPp glpqParityPm
    rw [Matrix.fromBlocks_multiply]
    simp

theorem glpqParityTripotentFrame_P0_eq_zero (p q : ℕ) (R : Type*) [Ring R] :
    (glpqParityTripotentFrame p q R).P0 = 0 := by
  unfold TripotentFrame.P0 glpqParityTripotentFrame glpqParityPp glpqParityPm
  ext u v
  rcases u with i | a <;> rcases v with j | b
  · by_cases hij : i = j <;> simp [hij]
  · simp
  · simp
  · by_cases hab : a = b <;> simp [hab]

theorem glpqParityTripotentFrame_J_eq (p q : ℕ) (R : Type*) [Ring R] :
    (glpqParityTripotentFrame p q R).J =
      Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) R) 0 0 (-1) := by
  unfold TripotentFrame.J glpqParityTripotentFrame glpqParityPp glpqParityPm
  ext u v
  rcases u with i | a <;> rcases v with j | b <;> simp

theorem glpqParityTripotentFrame_grade0_eq_evenPart {p q : ℕ} {R : Type*} [Ring R]
    (X : GLpqSuperalgebra p q R) :
    (glpqParityTripotentFrame p q R).grade0 X = glpqEvenPart X := by
  unfold TripotentFrame.grade0
  rw [glpqParityTripotentFrame_P0_eq_zero]
  simp only [glpqParityTripotentFrame, glpqParityPp, glpqParityPm,
    Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have hX : X = Matrix.fromBlocks
      (Matrix.of fun i j => X (Sum.inl i) (Sum.inl j))
      (Matrix.of fun i b => X (Sum.inl i) (Sum.inr b))
      (Matrix.of fun a j => X (Sum.inr a) (Sum.inl j))
      (Matrix.of fun a b => X (Sum.inr a) (Sum.inr b)) := by
    ext u v
    rcases u with i | a <;> rcases v with j | b <;> simp
  conv_lhs => rw [hX]
  simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  ext u v
  rcases u with i | a <;> rcases v with j | b <;> simp [glpqEvenPart]

theorem glpqParityTripotentFrame_gradeP2_add_gradeM2_eq_oddPart {p q : ℕ} {R : Type*} [Ring R]
    (X : GLpqSuperalgebra p q R) :
    (glpqParityTripotentFrame p q R).gradeP2 X +
      (glpqParityTripotentFrame p q R).gradeM2 X = glpqOddPart X := by
  unfold TripotentFrame.gradeP2 TripotentFrame.gradeM2
  simp only [glpqParityTripotentFrame, glpqParityPp, glpqParityPm]
  have hX : X = Matrix.fromBlocks
      (Matrix.of fun i j => X (Sum.inl i) (Sum.inl j))
      (Matrix.of fun i b => X (Sum.inl i) (Sum.inr b))
      (Matrix.of fun a j => X (Sum.inr a) (Sum.inl j))
      (Matrix.of fun a b => X (Sum.inr a) (Sum.inr b)) := by
    ext u v
    rcases u with i | a <;> rcases v with j | b <;> simp
  conv_lhs => rw [hX]
  simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  ext u v
  rcases u with i | a <;> rcases v with j | b <;> simp [glpqOddPart]

theorem glpqParityTripotentFrame_gradeP1_eq_zero {p q : ℕ} {R : Type*} [Ring R]
    (X : GLpqSuperalgebra p q R) :
    (glpqParityTripotentFrame p q R).gradeP1 X = 0 := by
  unfold TripotentFrame.gradeP1
  rw [glpqParityTripotentFrame_P0_eq_zero]
  simp

theorem glpqParityTripotentFrame_gradeM1_eq_zero {p q : ℕ} {R : Type*} [Ring R]
    (X : GLpqSuperalgebra p q R) :
    (glpqParityTripotentFrame p q R).gradeM1 X = 0 := by
  unfold TripotentFrame.gradeM1
  rw [glpqParityTripotentFrame_P0_eq_zero]
  simp

/-- Asymmetric 3-grading `TripotentFrame` on `gl(p|q)` (`Pp = diag(I_p, 0)`, `Pm = 0`,
    `P0 = diag(0, I_q)`), placing `(p, q̄)` in `gradeP1`, `(p̄, q)` in `gradeM1`, and
    `gl(p) ⊕ gl(q)` in `grade0`. -/
def glpqHalfGradeTripotentFrame (p q : ℕ) (R : Type*) [Ring R] :
    TripotentFrame (GLpqSuperalgebra p q R) where
  Pp := glpqParityPp p q R
  Pm := 0
  hpp := by
    unfold glpqParityPp
    rw [Matrix.fromBlocks_multiply]
    simp
  hmm := zero_mul 0
  hpm := mul_zero _
  hmp := zero_mul _

theorem glpqHalfGradeTripotentFrame_P0_eq (p q : ℕ) (R : Type*) [Ring R] :
    (glpqHalfGradeTripotentFrame p q R).P0 = glpqParityPm p q R := by
  unfold TripotentFrame.P0 glpqHalfGradeTripotentFrame glpqParityPp glpqParityPm
  ext u v
  rcases u with i | a <;> rcases v with j | b
  · by_cases hij : i = j <;> simp [hij]
  · simp
  · simp
  · by_cases hab : a = b <;> simp [hab]

theorem glpqHalfGradeTripotentFrame_grade0_eq_evenPart {p q : ℕ} {R : Type*} [Ring R]
    (X : GLpqSuperalgebra p q R) :
    (glpqHalfGradeTripotentFrame p q R).grade0 X = glpqEvenPart X := by
  unfold TripotentFrame.grade0
  rw [glpqHalfGradeTripotentFrame_P0_eq]
  change glpqParityPp p q R * X * glpqParityPp p q R +
      glpqParityPm p q R * X * glpqParityPm p q R + 0 * X * 0 = glpqEvenPart X
  rw [Matrix.zero_mul, Matrix.zero_mul, add_zero]
  have hX : X = Matrix.fromBlocks
      (Matrix.of fun i j => X (Sum.inl i) (Sum.inl j))
      (Matrix.of fun i b => X (Sum.inl i) (Sum.inr b))
      (Matrix.of fun a j => X (Sum.inr a) (Sum.inl j))
      (Matrix.of fun a b => X (Sum.inr a) (Sum.inr b)) := by
    ext u v
    rcases u with i | a <;> rcases v with j | b <;> simp
  conv_lhs => rw [hX]
  unfold glpqParityPp glpqParityPm
  simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  ext u v
  rcases u with i | a <;> rcases v with j | b <;> simp [glpqEvenPart]

theorem glpqHalfGradeTripotentFrame_gradeP1_add_gradeM1_eq_oddPart {p q : ℕ} {R : Type*} [Ring R]
    (X : GLpqSuperalgebra p q R) :
    (glpqHalfGradeTripotentFrame p q R).gradeP1 X +
      (glpqHalfGradeTripotentFrame p q R).gradeM1 X = glpqOddPart X := by
  unfold TripotentFrame.gradeP1 TripotentFrame.gradeM1
  rw [glpqHalfGradeTripotentFrame_P0_eq]
  change (glpqParityPp p q R * X * glpqParityPm p q R + glpqParityPm p q R * X * 0) +
      (glpqParityPm p q R * X * glpqParityPp p q R + 0 * X * glpqParityPm p q R) =
      glpqOddPart X
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
  exact glpqParityTripotentFrame_gradeP2_add_gradeM2_eq_oddPart X

/-- Left-sector projector `Pp = diag(I_r, 0_r, 0_ν)` for the `(r | r | ν)` refinement. -/
def glpqRefinedPp (r ν : ℕ) (R : Type*) [Zero R] [One R] : GLpqSuperalgebra (r + r) ν R :=
  Matrix.fromBlocks (Matrix.diagonal fun k : Fin (r + r) => if k.val < r then (1 : R) else 0) 0 0 0

/-- Right-sector projector `Pm = diag(0_r, I_r, 0_ν)` for the `(r | r | ν)` refinement. -/
def glpqRefinedPm (r ν : ℕ) (R : Type*) [Zero R] [One R] : GLpqSuperalgebra (r + r) ν R :=
  Matrix.fromBlocks (Matrix.diagonal fun k : Fin (r + r) => if r ≤ k.val then (1 : R) else 0) 0 0 0

/-- Three-projector `(r | r | ν)` refinement `TripotentFrame` inside `GLpqSuperalgebra (r + r) ν R`,
    splitting the balanced `(r, r)` core (`Pp = diag(I_r, 0, 0)`, `Pm = diag(0, I_r, 0)`)
    from the unbalanced `ν = |p - q|` sector (`P0 = diag(0, 0, I_ν)`). -/
def glpqRefinedTripotentFrame (r ν : ℕ) (R : Type*) [Ring R] :
    TripotentFrame (GLpqSuperalgebra (r + r) ν R) where
  Pp := glpqRefinedPp r ν R
  Pm := glpqRefinedPm r ν R
  hpp := by
    unfold glpqRefinedPp
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i.val < r <;> simp [hi]
    · simp [hij]
  hmm := by
    unfold glpqRefinedPm
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : r ≤ i.val <;> simp [hi]
    · simp [hij]
  hpm := by
    unfold glpqRefinedPp glpqRefinedPm
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    have hdiag :
        (Matrix.diagonal fun k : Fin (r + r) => if k.val < r then (1 : R) else 0) *
          (Matrix.diagonal fun k : Fin (r + r) => if r ≤ k.val then (1 : R) else 0) = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hi : i.val < r
        · have hnot : ¬ (r ≤ i.val) := by omega
          simp [hi, hnot]
        · simp [hi]
      · simp [hij]
    rw [hdiag, Matrix.fromBlocks_zero]
  hmp := by
    unfold glpqRefinedPp glpqRefinedPm
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    have hdiag :
        (Matrix.diagonal fun k : Fin (r + r) => if r ≤ k.val then (1 : R) else 0) *
          (Matrix.diagonal fun k : Fin (r + r) => if k.val < r then (1 : R) else 0) = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hi : i.val < r
        · have hnot : ¬ (r ≤ i.val) := by omega
          simp [hi, hnot]
        · simp [hi]
      · simp [hij]
    rw [hdiag, Matrix.fromBlocks_zero]

theorem glpqRefinedTripotentFrame_P0_eq (r ν : ℕ) (R : Type*) [Ring R] :
    (glpqRefinedTripotentFrame r ν R).P0 =
      Matrix.fromBlocks 0 0 0 (1 : Matrix (Fin ν) (Fin ν) R) := by
  unfold TripotentFrame.P0 glpqRefinedTripotentFrame glpqRefinedPp glpqRefinedPm
  ext u v
  rcases u with i | a <;> rcases v with j | b
  · by_cases hij : i = j
    · subst hij
      by_cases hi : i.val < r
      · have hnot : ¬ (r ≤ i.val) := by omega
        simp [hi, hnot]
      · have hge : r ≤ i.val := by omega
        simp [hi, hge]
    · simp [hij]
  · simp
  · simp
  · by_cases hab : a = b <;> simp [hab]

theorem glpqRefinedTripotentFrame_gradeP1_add_gradeM1_eq_oddPart
    {r ν : ℕ} {R : Type*} [Ring R] (X : GLpqSuperalgebra (r + r) ν R) :
    (glpqRefinedTripotentFrame r ν R).gradeP1 X +
      (glpqRefinedTripotentFrame r ν R).gradeM1 X = glpqOddPart X := by
  have hsum :
      (glpqRefinedTripotentFrame r ν R).Pp + (glpqRefinedTripotentFrame r ν R).Pm =
        glpqParityPp (r + r) ν R := by
    change glpqRefinedPp r ν R + glpqRefinedPm r ν R = glpqParityPp (r + r) ν R
    unfold glpqRefinedPp glpqRefinedPm glpqParityPp
    ext u v
    rcases u with i | a <;> rcases v with j | b
    · by_cases hij : i = j
      · subst hij
        by_cases hi : i.val < r
        · have hnot : ¬ (r ≤ i.val) := by omega
          simp [hi, hnot]
        · have hge : r ≤ i.val := by omega
          simp [hi, hge]
      · simp [hij]
    · simp
    · simp
    · simp
  have hP0 : (glpqRefinedTripotentFrame r ν R).P0 = glpqParityPm (r + r) ν R :=
    glpqRefinedTripotentFrame_P0_eq r ν R
  unfold TripotentFrame.gradeP1 TripotentFrame.gradeM1
  rw [hP0]
  calc
    ((glpqRefinedTripotentFrame r ν R).Pp * X * glpqParityPm (r + r) ν R +
        glpqParityPm (r + r) ν R * X * (glpqRefinedTripotentFrame r ν R).Pm) +
      (glpqParityPm (r + r) ν R * X * (glpqRefinedTripotentFrame r ν R).Pp +
        (glpqRefinedTripotentFrame r ν R).Pm * X * glpqParityPm (r + r) ν R)
        = ((glpqRefinedTripotentFrame r ν R).Pp + (glpqRefinedTripotentFrame r ν R).Pm) *
            X * glpqParityPm (r + r) ν R +
          glpqParityPm (r + r) ν R * X *
            ((glpqRefinedTripotentFrame r ν R).Pp + (glpqRefinedTripotentFrame r ν R).Pm) := by
          noncomm_ring
    _ = glpqParityPp (r + r) ν R * X * glpqParityPm (r + r) ν R +
          glpqParityPm (r + r) ν R * X * glpqParityPp (r + r) ν R := by
          rw [hsum]
    _ = glpqOddPart X := glpqParityTripotentFrame_gradeP2_add_gradeM2_eq_oddPart X

theorem glpqRefinedTripotentFrame_even_decomposition
    {r ν : ℕ} {R : Type*} [Ring R] (X : GLpqSuperalgebra (r + r) ν R) :
    (glpqRefinedTripotentFrame r ν R).gradeP2 X +
      (glpqRefinedTripotentFrame r ν R).grade0 X +
      (glpqRefinedTripotentFrame r ν R).gradeM2 X = glpqEvenPart X := by
  have hfive := (glpqRefinedTripotentFrame r ν R).five_grade_resolution X
  have hodd := glpqRefinedTripotentFrame_gradeP1_add_gradeM1_eq_oddPart X
  have hsplit := glpqEvenPart_add_oddPart X
  have h1 :
      (glpqRefinedTripotentFrame r ν R).gradeP2 X +
        (glpqRefinedTripotentFrame r ν R).grade0 X +
        (glpqRefinedTripotentFrame r ν R).gradeM2 X +
        glpqOddPart X =
        glpqEvenPart X + glpqOddPart X := by
    calc
      (glpqRefinedTripotentFrame r ν R).gradeP2 X +
          (glpqRefinedTripotentFrame r ν R).grade0 X +
          (glpqRefinedTripotentFrame r ν R).gradeM2 X +
          glpqOddPart X
          = (glpqRefinedTripotentFrame r ν R).gradeP2 X +
              (glpqRefinedTripotentFrame r ν R).grade0 X +
              (glpqRefinedTripotentFrame r ν R).gradeM2 X +
              ((glpqRefinedTripotentFrame r ν R).gradeP1 X +
                (glpqRefinedTripotentFrame r ν R).gradeM1 X) := by
            rw [hodd]
      _ = (glpqRefinedTripotentFrame r ν R).gradeP2 X +
              (glpqRefinedTripotentFrame r ν R).gradeP1 X +
              (glpqRefinedTripotentFrame r ν R).grade0 X +
              (glpqRefinedTripotentFrame r ν R).gradeM1 X +
              (glpqRefinedTripotentFrame r ν R).gradeM2 X := by abel
      _ = X := hfive.symm
      _ = glpqEvenPart X + glpqOddPart X := hsplit.symm
  exact add_right_cancel h1

end GLpqSupermatrixTripotent

end InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare

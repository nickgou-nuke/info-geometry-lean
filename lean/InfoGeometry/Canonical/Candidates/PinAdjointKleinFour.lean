/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

/-!
# Pin spinor relations and commuting adjoint actions

The matrix identities hold over any unital ring. They concern conjugation on the
ambient matrix algebra; they do not assert formulas for a Grassmann projector.
-/

namespace PinAdjointKleinFour

variable {A : Type*} [Ring A]

abbrev Block2 (A : Type*) := Matrix (Fin 2) (Fin 2) A

def gradeEps {A : Type*} [Ring A] : Block2 A := !![(1 : A), 0; 0, -1]
def sheetSwap {A : Type*} [Ring A] : Block2 A := !![(0 : A), 1; 1, 0]
def bivectorK {A : Type*} [Ring A] : Block2 A := !![(0 : A), 1; -1, 0]

/-- Conjugation by the positive-square reflection. -/
def pinPlusAdjoint (X : Block2 A) : Block2 A := gradeEps * X * gradeEps

/-- Conjugation by the negative-square bivector, whose inverse is `-bivectorK`. -/
def pinMinusAdjoint (X : Block2 A) : Block2 A := bivectorK * X * (-bivectorK)

theorem spinor_relations (A : Type*) [Ring A] :
    (gradeEps : Block2 A) * gradeEps = 1 ∧
    (bivectorK : Block2 A) * bivectorK = -1 ∧
    (gradeEps : Block2 A) * bivectorK = sheetSwap ∧
    (bivectorK : Block2 A) * gradeEps = -sheetSwap := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [gradeEps, bivectorK, sheetSwap, Matrix.mul_apply, Fin.sum_univ_two])

theorem pinPlusAdjoint_involutive (X : Block2 A) :
    pinPlusAdjoint (pinPlusAdjoint X) = X := by
  obtain ⟨hε, _, _, _⟩ := spinor_relations A
  unfold pinPlusAdjoint
  calc
    gradeEps * (gradeEps * X * gradeEps) * gradeEps =
        (gradeEps * gradeEps) * X * (gradeEps * gradeEps) := by noncomm_ring
    _ = X := by rw [hε]; simp

theorem pinMinusAdjoint_involutive (X : Block2 A) :
    pinMinusAdjoint (pinMinusAdjoint X) = X := by
  obtain ⟨_, hK, _, _⟩ := spinor_relations A
  unfold pinMinusAdjoint
  calc
    bivectorK * (bivectorK * X * (-bivectorK)) * (-bivectorK) =
        (bivectorK * bivectorK) * X * ((-bivectorK) * (-bivectorK)) := by
          noncomm_ring
    _ = (-1 : Block2 A) * X * ((-bivectorK) * (-bivectorK)) := by rw [hK]
    _ = (-1 : Block2 A) * X * (bivectorK * bivectorK) := by simp
    _ = (-1 : Block2 A) * X * (-1) := by rw [hK]
    _ = X := by simp

theorem pinAdjoints_commute (X : Block2 A) :
    pinPlusAdjoint (pinMinusAdjoint X) = pinMinusAdjoint (pinPlusAdjoint X) := by
  obtain ⟨_, _, hεK, hKε⟩ := spinor_relations A
  have hnegKε : (-bivectorK : Block2 A) * gradeEps = sheetSwap := by
    rw [neg_mul, hKε, neg_neg]
  have hεnegK : (gradeEps : Block2 A) * (-bivectorK) = -sheetSwap := by
    rw [mul_neg, hεK]
  unfold pinPlusAdjoint pinMinusAdjoint
  calc
    gradeEps * (bivectorK * X * (-bivectorK)) * gradeEps =
        (gradeEps * bivectorK) * X * ((-bivectorK) * gradeEps) := by
          noncomm_ring
    _ = sheetSwap * X * sheetSwap := by rw [hεK, hnegKε]
    _ = (bivectorK * gradeEps) * X * (gradeEps * (-bivectorK)) := by
          rw [hKε, hεnegK]
          noncomm_ring
    _ = bivectorK * (gradeEps * X * gradeEps) * (-bivectorK) := by
          noncomm_ring

theorem pinAdjoints_square_to_identity (X : Block2 A) :
    pinPlusAdjoint (pinPlusAdjoint X) = X ∧
    pinMinusAdjoint (pinMinusAdjoint X) = X :=
  ⟨pinPlusAdjoint_involutive X, pinMinusAdjoint_involutive X⟩

theorem pinMat_noncomm [Nontrivial A] :
    ∃ a b : Matrix (Fin 2) (Fin 2) A, a * b ≠ b * a := by
  refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0,
    Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0, ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two] at h01
  simp at h01

end PinAdjointKleinFour

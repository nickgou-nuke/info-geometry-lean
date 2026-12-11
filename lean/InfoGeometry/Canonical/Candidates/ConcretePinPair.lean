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
# Concrete noncommuting involutions in integer 2-by-2 matrices

This file constructs the operators themselves in `Matrix (Fin 2) (Fin 2) ℤ`.
No structure datum or algebraic law is supplied as a theorem hypothesis.
-/

namespace ConcretePinPair

local notation "M2Z" => Matrix (Fin 2) (Fin 2) ℤ

def gradeEps : M2Z := !![(1 : ℤ), 0; 0, -1]
def complexStructure : M2Z := !![(0 : ℤ), -1; 1, 0]

def nilpotentPlus : M2Z := gradeEps + complexStructure
def nilpotentMinus : M2Z := gradeEps - complexStructure

def sheetProduct : M2Z := gradeEps * complexStructure

theorem gradeEps_sq : gradeEps * gradeEps = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gradeEps, Matrix.mul_apply, Fin.sum_univ_two]

theorem complexStructure_sq : complexStructure * complexStructure = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [complexStructure, Matrix.mul_apply, Fin.sum_univ_two]

theorem gradeEps_complexStructure_anticommute :
    gradeEps * complexStructure = -(complexStructure * gradeEps) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gradeEps, complexStructure, Matrix.mul_apply, Fin.sum_univ_two]

theorem concrete_nilpotent_and_corner_identities :
    nilpotentPlus * nilpotentPlus = 0 ∧
    nilpotentMinus * nilpotentMinus = 0 ∧
    nilpotentPlus * nilpotentMinus = 2 * (1 - sheetProduct) ∧
    nilpotentMinus * nilpotentPlus = 2 * (1 + sheetProduct) ∧
    nilpotentPlus * nilpotentMinus + nilpotentMinus * nilpotentPlus = 4 ∧
    nilpotentMinus * nilpotentPlus - nilpotentPlus * nilpotentMinus = 4 * sheetProduct := by
  have hE := gradeEps_sq
  have hI := complexStructure_sq
  have hEI := gradeEps_complexStructure_anticommute
  have hIE : complexStructure * gradeEps = -(gradeEps * complexStructure) := by
    rw [hEI]
    simp
  have hS : sheetProduct = gradeEps * complexStructure := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (gradeEps + complexStructure) * (gradeEps + complexStructure) = 0
    simp only [add_mul, mul_add]
    rw [hE, hI, hIE]
    abel
  · change (gradeEps - complexStructure) * (gradeEps - complexStructure) = 0
    simp only [sub_mul, mul_sub]
    rw [hE, hI, hIE]
    abel
  · change (gradeEps + complexStructure) * (gradeEps - complexStructure) =
        2 * (1 - gradeEps * complexStructure)
    simp only [add_mul, mul_add, sub_mul, mul_sub]
    rw [hE, hI, hIE]
    noncomm_ring
  · change (gradeEps - complexStructure) * (gradeEps + complexStructure) =
        2 * (1 + gradeEps * complexStructure)
    simp only [add_mul, mul_add, sub_mul, mul_sub]
    rw [hE, hI, hIE]
    noncomm_ring
  · change (gradeEps + complexStructure) * (gradeEps - complexStructure) +
        (gradeEps - complexStructure) * (gradeEps + complexStructure) = 4
    simp only [add_mul, mul_add, sub_mul, mul_sub]
    rw [hE, hI, hIE]
    noncomm_ring
    simp
  · change (gradeEps - complexStructure) * (gradeEps + complexStructure) -
        (gradeEps + complexStructure) * (gradeEps - complexStructure) =
          4 * (gradeEps * complexStructure)
    simp only [add_mul, mul_add, sub_mul, mul_sub]
    rw [hE, hI, hIE]
    noncomm_ring

theorem gradeEps_mul_complexStructure_ne :
    gradeEps * complexStructure ≠ complexStructure * gradeEps := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [gradeEps, complexStructure, Matrix.mul_apply, Fin.sum_univ_two] at h01

end ConcretePinPair

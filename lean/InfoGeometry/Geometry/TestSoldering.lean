/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

set_option autoImplicit false

namespace TestSoldering

open Matrix

def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

def weylRightJ (χ : Fin 2 → ℂ) (μ : Fin 4) : ℝ :=
  (star χ ⬝ᵥ (pauli μ).mulVec χ).re

def solderMatrix (v : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ μ : Fin 4, (v μ : ℂ) • pauli μ

theorem test_weylRightJ (χ : Fin 2 → ℂ) :
    solderMatrix (fun μ => weylRightJ χ μ) = (2 : ℂ) • Matrix.vecMulVec χ (star χ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [solderMatrix, weylRightJ, pauli, Matrix.vecMulVec_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring

end TestSoldering

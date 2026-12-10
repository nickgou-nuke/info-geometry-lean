/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import InfoGeometry.OperatorAlgebra.FiniteMatrixNoncommutativeWitness

set_option autoImplicit false

/-!
# Position-ordered sectors and roots of zero

This file formalizes algebraic statements that need no cyclotomic field or
analytic structure: two involutions can differ by a square-zero shear, and
orthogonal idempotent corners give a position-ordered matrix grid. Products of
the square-zero generators below are scaled Peirce idempotents; they are not
themselves asserted to be idempotent.
-/

namespace InfoGeometry.Algebra.NoncommutativePositionOrder

open Matrix

variable {A : Type*} [Ring A]

/-- Matrix multiplication is genuinely noncommutative over any nontrivial coefficient ring.
The nontriviality condition excludes the zero ring, where no such witness can exist. -/
def matrixUnit01 : Matrix (Fin 2) (Fin 2) A := !![0, 1; 0, 0]
def matrixUnit10 : Matrix (Fin 2) (Fin 2) A := !![0, 0; 1, 0]

theorem matrix_units_noncommute [Nontrivial A] :
    (matrixUnit01 : Matrix (Fin 2) (Fin 2) A) * matrixUnit10 ≠
      matrixUnit10 * matrixUnit01 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M 0 0) h
  simp [matrixUnit01, matrixUnit10, Matrix.mul_apply, Fin.sum_univ_two] at h00

def invEps : Matrix (Fin 2) (Fin 2) A := !![(1 : A), 0; 0, -1]
def invShear (b : A) : Matrix (Fin 2) (Fin 2) A := !![(1 : A), b; 0, -1]
def nilpUpper (b : A) : Matrix (Fin 2) (Fin 2) A := !![(0 : A), b; 0, 0]
def projPlus : Matrix (Fin 2) (Fin 2) A := !![(1 : A), 0; 0, 0]

/-- The two displayed matrices square to one, and their difference is square-zero. -/
theorem involutions_gap_square_zero (b : A) :
    (invEps : Matrix (Fin 2) (Fin 2) A) * invEps = 1 ∧ invShear b * invShear b = 1 ∧
      invShear b - invEps = nilpUpper b ∧ nilpUpper b * nilpUpper b = 0 := by
  have hE : (invEps : Matrix (Fin 2) (Fin 2) A) * invEps = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [invEps, Matrix.mul_apply, Fin.sum_univ_two]
  have hS : invShear b * invShear b = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [invShear, Matrix.mul_apply, Fin.sum_univ_two]
  have hgap : invShear b - invEps = nilpUpper b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [invShear, invEps, nilpUpper]
  have hnil : nilpUpper b * nilpUpper b = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nilpUpper, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hE, hS, hgap, hnil⟩

/-- Product order distinguishes opposite unipotent shears. -/
theorem involution_products (b : A) :
    invEps * invShear b = !![(1 : A), b; 0, 1] ∧
      invShear b * invEps = !![(1 : A), -b; 0, 1] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [invEps, invShear, Matrix.mul_apply, Fin.sum_univ_two]

/-- Every element in a strictly off-diagonal corner `e A f` is square-zero when
the reverse corner product `f * e` vanishes. -/
theorem sector_element_sq_zero {e f x : A} (hfe : f * e = 0)
    (hx : x = e * x * f) : x * x = 0 := by
  rw [hx]
  calc
    (e * x * f) * (e * x * f) = e * x * (f * e) * x * f := by noncomm_ring
    _ = 0 := by rw [hfe]; noncomm_ring

/-- Orthogonal idempotent corners obey strict matrix-order selection. -/
theorem sector_mul_zero_of_orthogonal {e f g x y : A}
    (hfg : f * g = 0)
    (hx : x = e * x * f) (hy : y = g * y * e) : x * y = 0 := by
  rw [hx, hy]
  calc
    (e * x * f) * (g * y * e) = e * x * (f * g) * y * e := by noncomm_ring
    _ = 0 := by rw [hfg]; noncomm_ring

/-- Matching middle corners compose into the outer corner. -/
theorem sector_mul_mem_corner {e f g x y : A}
    (he : e * e = e) (hg : g * g = g)
    (hx : x = e * x * f) (hy : y = f * y * g) :
    x * y = e * (x * y) * g := by
  rw [hx, hy]
  calc
    (e * x * f) * (f * y * g) = e * x * f * f * y * g := by noncomm_ring
    _ = (e * e) * x * f * f * y * (g * g) := by rw [he, hg]
    _ = e * ((e * x * f) * (f * y * g)) * g := by noncomm_ring

end InfoGeometry.Algebra.NoncommutativePositionOrder

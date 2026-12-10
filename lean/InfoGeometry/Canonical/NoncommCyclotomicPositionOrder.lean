/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
set_option autoImplicit false

/-!
# Noncommutative root gaps and cyclotomic factor order

This owner proves finite ring identities for square-zero gaps between
involutions and the degree-three factor-order defect. It does not assert an
infinite-order result or construct general cyclotomic projectors.
-/

namespace InfoGeometry.Canonical.NoncommCyclotomicPositionOrder

open Matrix

variable {A : Type*} [Ring A]

/-- The diagonal involution `diag(1,-1)`. -/
def diagonalInvolution : Matrix (Fin 2) (Fin 2) A := !![(1 : A), 0; 0, -1]

/-- An upper triangular involution with off-diagonal entry `b`. -/
def shearedInvolution (b : A) : Matrix (Fin 2) (Fin 2) A := !![(1 : A), b; 0, -1]

/-- The gap between the two displayed involutions. -/
def nilpotentGap (b : A) : Matrix (Fin 2) (Fin 2) A := !![(0 : A), b; 0, 0]

/-- Two involutions can differ by a square-zero matrix; their ordered product
is the corresponding unipotent shear. -/
theorem involution_gap_is_square_zero (b : A) :
    (diagonalInvolution : Matrix (Fin 2) (Fin 2) A) * diagonalInvolution = 1 ∧
    shearedInvolution b * shearedInvolution b = 1 ∧
    shearedInvolution b - diagonalInvolution = nilpotentGap b ∧
    nilpotentGap b * nilpotentGap b = 0 ∧
    diagonalInvolution * shearedInvolution b = !![(1 : A), b; 0, 1] ∧
    shearedInvolution b * diagonalInvolution = !![(1 : A), -b; 0, 1] := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagonalInvolution, Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [shearedInvolution, Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [shearedInvolution, diagonalInvolution, nilpotentGap]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [nilpotentGap, Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagonalInvolution, shearedInvolution, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagonalInvolution, shearedInvolution, Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact powers of the unipotent shear. A claim of infinite order additionally
needs additive torsion-freeness and a nonzero parameter; characteristic zero
alone does not suffice for arbitrary rings with additive torsion. -/
theorem diagonal_shear_pow (b : A) (n : ℕ) :
    (diagonalInvolution * shearedInvolution b) ^ n =
      !![(1 : A), (n : A) * b; 0, 1] := by
  induction n with
  | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [diagonalInvolution, shearedInvolution, Matrix.mul_apply,
          Fin.sum_univ_two, Nat.cast_succ, add_mul, add_comm]
/-- If `E²=1`, `I²=-1`, and `E` anticommutes with `I`, then `E+I` and
`E-I` are square-zero and their ordered products are `2(1∓EI)`. -/
theorem anticommuting_roots_give_dual_nilpotents {E I : A}
    (hE : E * E = 1) (hI : I * I = -1) (hanti : E * I = -(I * E)) :
    (E + I) * (E + I) = 0 ∧
    (E - I) * (E - I) = 0 ∧
    (E + I) * (E - I) = (2 : A) * (1 - E * I) ∧
    (E - I) * (E + I) = (2 : A) * (1 + E * I) := by
  have hIE : I * E = -(E * I) := by rw [hanti, neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      (E + I) * (E + I) = E * E + E * I + I * E + I * I := by noncomm_ring
      _ = 1 + E * I + -(E * I) + -1 := by rw [hE, hI, hIE]
      _ = 0 := by abel
  · calc
      (E - I) * (E - I) = E * E - E * I - I * E + I * I := by noncomm_ring
      _ = 1 - E * I - -(E * I) + -1 := by rw [hE, hI, hIE]
      _ = 0 := by abel
  · calc
      (E + I) * (E - I) = E * E - E * I + I * E - I * I := by noncomm_ring
      _ = 1 - E * I + -(E * I) - -1 := by rw [hE, hI, hIE]
      _ = (2 : A) * (1 - E * I) := by noncomm_ring
  · calc
      (E - I) * (E + I) = E * E + E * I - I * E - I * I := by noncomm_ring
      _ = 1 + E * I - -(E * I) - -1 := by rw [hE, hI, hIE]
      _ = (2 : A) * (1 + E * I) := by noncomm_ring

/-- Degree-three cyclotomic factorization depends on factor order in an
arbitrary associative ring. The hypotheses on `ω` are stated explicitly. -/
theorem cyclotomic_three_factor_order_defect {ω x : A}
    (hω3 : ω ^ 3 = 1) (hωsum : 1 + ω + ω ^ 2 = 0) :
    (x - 1) * (x - ω) * (x - ω ^ 2) =
        (x ^ 3 - 1) - (x - 1) * (ω * x - x * ω) ∧
    (x - 1) * (x - ω ^ 2) * (x - ω) =
        (x ^ 3 - 1) - (x - 1) * (ω ^ 2 * x - x * ω ^ 2) ∧
    (x - 1) * (x - ω) * (x - ω ^ 2) -
        (x - 1) * (x - ω ^ 2) * (x - ω) =
        (x - 1) * ((ω ^ 2 - ω) * x - x * (ω ^ 2 - ω)) := by
  have hsum : ω + ω ^ 2 = -1 := by
    calc
      ω + ω ^ 2 = (1 + ω + ω ^ 2) - 1 := by noncomm_ring
      _ = -1 := by rw [hωsum]; noncomm_ring
  have hωω2 : ω * ω ^ 2 = 1 := by
    calc
      ω * ω ^ 2 = ω ^ 3 := by simp [pow_succ, mul_assoc]
      _ = 1 := hω3
  have hω2ω : ω ^ 2 * ω = 1 := by
    calc
      ω ^ 2 * ω = ω ^ 3 := by simp [pow_succ, mul_assoc]
      _ = 1 := hω3
  have hfirst : (x - ω) * (x - ω ^ 2) =
      x ^ 2 + x + 1 - (ω * x - x * ω) := by
    calc
      (x - ω) * (x - ω ^ 2) =
          x ^ 2 - x * (ω + ω ^ 2) + ω * ω ^ 2 - (ω * x - x * ω) := by
            simp only [pow_two]; noncomm_ring
      _ = x ^ 2 - x * (-1) + 1 - (ω * x - x * ω) := by rw [hsum, hωω2]
      _ = x ^ 2 + x + 1 - (ω * x - x * ω) := by noncomm_ring
  have hsecond : (x - ω ^ 2) * (x - ω) =
      x ^ 2 + x + 1 - (ω ^ 2 * x - x * ω ^ 2) := by
    calc
      (x - ω ^ 2) * (x - ω) =
          x ^ 2 - x * (ω + ω ^ 2) + ω ^ 2 * ω - (ω ^ 2 * x - x * ω ^ 2) := by
            simp only [pow_two]; noncomm_ring
      _ = x ^ 2 - x * (-1) + 1 - (ω ^ 2 * x - x * ω ^ 2) := by rw [hsum, hω2ω]
      _ = x ^ 2 + x + 1 - (ω ^ 2 * x - x * ω ^ 2) := by noncomm_ring
  have hcube : (x - 1) * (x ^ 2 + x + 1) = x ^ 3 - 1 := by
    simp only [pow_succ, pow_zero, one_mul]; noncomm_ring
  have hleft : (x - 1) * (x - ω) * (x - ω ^ 2) =
      (x ^ 3 - 1) - (x - 1) * (ω * x - x * ω) := by
    rw [mul_assoc, hfirst, mul_sub, hcube]
  have hright : (x - 1) * (x - ω ^ 2) * (x - ω) =
      (x ^ 3 - 1) - (x - 1) * (ω ^ 2 * x - x * ω ^ 2) := by
    rw [mul_assoc, hsecond, mul_sub, hcube]
  refine ⟨hleft, hright, ?_⟩
  rw [hleft, hright]
  noncomm_ring

private def ncpoMatA : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

private def ncpoMatB : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

theorem ncpoMat_noncomm : ncpoMatA * ncpoMatB ≠ ncpoMatB * ncpoMatA := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [ncpoMatA, ncpoMatB, Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem ncpoMatA_noncomm {A : Type*} [Ring A] [Nontrivial A] :
    ∃ a b : Matrix (Fin 2) (Fin 2) A, a * b ≠ b * a := by
  refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0,
    Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0, ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

end InfoGeometry.Canonical.NoncommCyclotomicPositionOrder

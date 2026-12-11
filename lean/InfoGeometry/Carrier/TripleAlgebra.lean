/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Real.Basic
import InfoGeometry.Algebra.FiniteSpinAlgebra

set_option autoImplicit false

namespace InfoGeometry.Carrier

/-- The local Triple Algebra operating on a tree node. -/
structure TripleAlgebra (A : Type*) [Ring A] where
  -- 1. Idempotents: Projectors onto occupation sectors (cylinder sets)
  P : A
  is_idempotent : P * P = P
  
  -- 2. Nilpotents: Root vectors / transition operators
  N : A
  is_nilpotent : N * N = 0
  
  -- 3. Null Channels: Lightlike transitions (often aligning with N in Clifford representations)
  L : A
  is_null : L * L = 0 

  /-- The local metric pairing. -/
  pairing : A → A → ℝ

  /-- The null channel is lightlike with respect to the pairing. -/
  pairing_null_L : pairing L L = 0

/-- The trace pairing on real square matrices of a fixed finite dimension. -/
def matrixTracePairing {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace (X * Y)

/-- Cyclic symmetry of the real matrix trace pairing. -/
theorem matrixTracePairing_comm {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    matrixTracePairing X Y = matrixTracePairing Y X := by
  exact Matrix.trace_mul_comm X Y

/-- Nondegeneracy in the first variable: a matrix pairing to zero with every
matrix on the right is itself zero. The test matrices are the matrix units. -/
theorem matrixTracePairing_nondegenerate_left {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : ∀ Y, matrixTracePairing X Y = 0) :
    X = 0 := by
  ext i j
  have hentry := hX (Matrix.single j i (1 : ℝ))
  simpa [matrixTracePairing, Matrix.trace_mul_single] using hentry

/-- A square-zero matrix is isotropic for the trace pairing because its paired
square is the trace of the zero product. -/
theorem matrixTracePairing_squareZero_isotropic {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (hL : L * L = 0) :
    matrixTracePairing L L = 0 := by
  unfold matrixTracePairing
  rw [hL]
  simp

/-- Concrete matrix inhabitant witnessing non-vacuity of `TripleAlgebra`. -/
instance : Inhabited (TripleAlgebra (Matrix (Fin 2) (Fin 2) ℝ)) where
  default :=
    let p : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
    let nil : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1
    have hnil : nil * nil = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [nil]
    { P := p
      is_idempotent := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [p]
      N := nil
      is_nilpotent := hnil
      L := nil
      is_null := hnil
      pairing := matrixTracePairing
      pairing_null_L := matrixTracePairing_squareZero_isotropic nil hnil }

end InfoGeometry.Carrier

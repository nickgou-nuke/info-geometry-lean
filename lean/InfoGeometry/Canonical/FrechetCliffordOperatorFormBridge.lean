/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring

/-!
# Finite matrix anticommutator trace identities

This owner records finite-dimensional identities in `Mₙ(ℂ)`. It does not
define Fréchet differential forms: those live in the derivation-form owners,
where a form has its direction arguments and its alternation/linearity laws.
-/

set_option autoImplicit false

namespace FrechetCliffordOperatorFormBridge

noncomputable section

variable {n : ℕ}

/-- The matrix anticommutator of two operators. -/
def matrixAnticommutator
    (X Y : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  X * Y + Y * X

/-- For any matrix, its self-anticommutator is twice its square. -/
theorem matrix_anticommutator_self
    (X : Matrix (Fin n) (Fin n) ℂ) :
    matrixAnticommutator X X = (2 : ℂ) • (X * X) := by
  unfold matrixAnticommutator
  rw [← two_smul ℂ (X * X)]

/-- If `X² = c I`, the self-anticommutator is `2 c I`. -/
theorem matrix_anticommutator_square_identity
    (X : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (hX : X * X = c • (1 : Matrix (Fin n) (Fin n) ℂ)) :
    matrixAnticommutator X X = (2 * c) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [matrix_anticommutator_self, hX, smul_smul]

/-- Cyclicity of finite matrix trace gives the anticommutator trace identity. -/
theorem matrix_trace_anticommutator
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (matrixAnticommutator X Y) =
      2 * Matrix.trace (X * Y) := by
  unfold matrixAnticommutator
  rw [Matrix.trace_add, Matrix.trace_mul_comm Y X]
  ring

/-- If an anticommutator equals a scalar matrix, its trace is dimension times
that scalar. -/
theorem matrix_trace_anticommutator_scalar
    (X Y : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (hXY : matrixAnticommutator X Y = c • (1 : Matrix (Fin n) (Fin n) ℂ)) :
    Matrix.trace (matrixAnticommutator X Y) = c * (n : ℂ) := by
  rw [hXY, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  simp [smul_eq_mul]

#print axioms matrix_anticommutator_self
#print axioms matrix_anticommutator_square_identity
#print axioms matrix_trace_anticommutator
#print axioms matrix_trace_anticommutator_scalar

end

end FrechetCliffordOperatorFormBridge

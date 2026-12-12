/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-!
# Category boundary of the Peirce/Schur binary cut

Positive, kernel-checked statements delimiting where the ring-theoretic
Peirce–Schur binary cut `Q = 1 - P`, `P X² P - (P X P)² = (P X Q)(Q X P)`
can and cannot act:

1. `char_one_collapses_ring`: an idempotent additive law `a + a = a` in any
   ring forces `a = 0`; hence a characteristic-1 / idempotent semiring
   cannot embed into any nonzero ring.
2. `markov_compression_zero_aporia_nonzero_dissipation`: on `Fin 3` with the
   one-way shift, the compression has zero Peirce aporia `C * B = 0` (exact
   Markovian semigroup law) yet strict dissipation `Bᵀ * B = P ≠ 0`, because
   `C ≠ Bᵀ`.
-/

namespace InfoGeometry.OperatorAlgebra.PeirceCutBoundary

/-- Characteristic-1 idempotence (`a + a = a`) is incompatible with any
nonzero ring: additive inverses force `a = 0`. -/
theorem char_one_collapses_ring {R : Type*} [Ring R]
    (hidem : ∀ a : R, a + a = a) (a : R) : a = 0 := by
  have h : a + a = a + 0 := by rw [hidem a, add_zero]
  exact add_left_cancel h

/-- Projection onto the middle coordinate of `Fin 3`. -/
def P3 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 0; 0, 1, 0; 0, 0, 0]

/-- Complementary projection. -/
def Q3 : Matrix (Fin 3) (Fin 3) ℤ := 1 - P3

/-- One-way shift on `Fin 3`. -/
def X3 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 0; 1, 0, 0; 0, 1, 0]

/-- Off-diagonal Peirce blocks of the shift. -/
def B3 : Matrix (Fin 3) (Fin 3) ℤ := Q3 * X3 * P3
def C3 : Matrix (Fin 3) (Fin 3) ℤ := P3 * X3 * Q3

/-- Explicit non-commutativity witness for the finite Peirce blocks. -/
theorem peirce_blocks_noncommute : B3 * C3 ≠ C3 * B3 := by
  decide

/-- The Markovian compression has zero Peirce aporia yet strict dissipation:
`C * B = 0` (exact semigroup) while `Bᵀ * B = P ≠ 0`, because `C ≠ Bᵀ`. -/
theorem markov_compression_zero_aporia_nonzero_dissipation :
    P3 * P3 = P3 ∧
    C3 * B3 = 0 ∧
    B3.transpose * B3 = P3 ∧
    B3.transpose * B3 ≠ 0 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Positive reformulation: `C3 ≠ B3.transpose`, i.e. the compression is not
self-adjoint, which is why `C B = 0` can coexist with `Bᵀ B ≠ 0`. -/
theorem compression_not_selfadjoint : C3 ≠ B3.transpose := by
  decide

end InfoGeometry.OperatorAlgebra.PeirceCutBoundary

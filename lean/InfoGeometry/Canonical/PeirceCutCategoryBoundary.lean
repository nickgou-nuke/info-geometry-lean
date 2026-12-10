/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
set_option autoImplicit false

/-!
# Category boundary of the Peirce/Schur binary cut

Positive, kernel-checked statements delimiting where the ring-theoretic
Peirce–Schur binary cut `Q = 1 - P`, `P X² P - (P X P)² = (P X Q)(Q X P)`
can and cannot act:

1. `one_way_shift_zero_transfer_nonzero_adjoint_defect`: on `Fin 3` with an
   explicit one-way shift, the off-diagonal blocks satisfy `C * B = 0` while
   `Bᵀ * B = P ≠ 0` and `C ≠ Bᵀ`. This finite matrix witness shows that zero
   `C B` alone does not imply zero `Bᵀ B`; it does not assert a semigroup law
   or model a full Lax–Phillips dilation.
-/

namespace InfoGeometry.Canonical.PeirceCutBoundary

/-- Projection onto the middle coordinate of `Fin 3`. -/
def P3 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 0; 0, 1, 0; 0, 0, 0]

/-- Complementary projection. -/
def Q3 : Matrix (Fin 3) (Fin 3) ℤ := 1 - P3

/-- One-way shift on `Fin 3`. -/
def X3 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 0; 1, 0, 0; 0, 1, 0]

/-- Off-diagonal Peirce blocks of the shift. -/
def B3 : Matrix (Fin 3) (Fin 3) ℤ := Q3 * X3 * P3
def C3 : Matrix (Fin 3) (Fin 3) ℤ := P3 * X3 * Q3

/-- A finite block-algebra counterexample: `C * B = 0` while `Bᵀ * B = P ≠ 0`.
The theorem makes no claim about a semigroup or a scattering dilation. -/
theorem one_way_shift_zero_transfer_nonzero_adjoint_defect :
    P3 * P3 = P3 ∧
    C3 * B3 = 0 ∧
    B3.transpose * B3 = P3 ∧
    B3.transpose * B3 ≠ 0 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- The same finite example, stated at the level of the compression variance:
`P X² P - (P X P)² = C B = 0`, whereas the transpose-Gram term is the
nonzero projection `P`. The distinct products are possible because this
one-way shift compression is not self-adjoint. -/
theorem one_way_shift_zero_aporia_nonzero_transpose_gram :
    P3 * P3 = P3 ∧
    P3 * (X3 * X3) * P3 - (P3 * X3 * P3) * (P3 * X3 * P3) = C3 * B3 ∧
    C3 * B3 = 0 ∧
    B3.transpose * B3 = P3 ∧
    B3.transpose * B3 ≠ 0 := by
  decide

/-- Positive reformulation: `C3 ≠ B3.transpose`, i.e. the compression is not
self-adjoint, which is exactly why `C B = 0` can coexist with `Bᵀ B ≠ 0`. -/
theorem compression_not_selfadjoint : C3 ≠ B3.transpose := by
  decide

/-- The finite shift witness is not a unitary (orthogonal) dilation:
its transpose-composition is not the identity. -/
theorem shift_not_orthogonal : X3.transpose * X3 ≠ (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
  decide

private def pcbMatA : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

private def pcbMatB : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

theorem pcbMat_noncomm : pcbMatA * pcbMatB ≠ pcbMatB * pcbMatA := by
  decide

end InfoGeometry.Canonical.PeirceCutBoundary

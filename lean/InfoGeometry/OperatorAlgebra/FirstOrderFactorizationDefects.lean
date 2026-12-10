/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases
set_option autoImplicit false

/-!
# First-order block and mass factorization defects

These are identities in an arbitrary associative ring. In an operator application,
the carrier and its multiplication must already encode an appropriate common domain.
The statements themselves concern ring operations and finite matrices.

The block `LL S E μ` retains both orderings of every product. Its square has equal
diagonal blocks and zero off-diagonal blocks precisely when `E` commutes with `S`,
provided the mass parameter `μ` commutes with both entries. The off-diagonal
entries record the commutator defects explicitly.

For the same-sign mass square, the defect from a difference of squares is
`2 * μ * (μ - D)` when `D` commutes with `μ`. A central scalar mass supplies this
commutation hypothesis. The opposite-sign factorization is already owned by
Mathlib's `Commute.sq_sub_sq`; the comparison theorem below uses that result.
-/

namespace InfoGeometry.OperatorAlgebra.FirstOrderFactorizationDefects

variable {R : Type*} [Ring R]

/-- A two-by-two first-order block over an arbitrary, possibly noncommutative ring. -/
def LL (S E μ : R) : Matrix (Fin 2) (Fin 2) R :=
  !![S, -μ; E, -S]

/-- The full square, including the two off-diagonal commutator defects. -/
theorem LL_sq (S E μ : R) :
    LL S E μ ^ 2 =
      !![S * S - μ * E, μ * S - S * μ;
         E * S - S * E, S * S - E * μ] := by
  rw [pow_two]
  simp only [LL, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> noncomm_ring

/-- Under centrality of the mass parameter for the two entries, the remaining
obstruction to equal diagonal blocks and zero off-diagonal blocks is exactly `Commute E S`. -/
theorem LL_sq_eq_diagonal_iff (S E μ : R)
    (hμS : Commute μ S) (hμE : Commute μ E) :
    LL S E μ ^ 2 = Matrix.diagonal (fun _ : Fin 2 => S * S - μ * E) ↔
      Commute E S := by
  rw [LL_sq]
  constructor
  · intro h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 1 0) h
    change E * S = S * E
    apply sub_eq_zero.mp
    simpa [Matrix.diagonal] using h10
  · intro hES
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal, hμS.eq, hμE.eq, hES.eq]

/-- The same-sign mass-square defect without any commutation hypothesis. -/
theorem mass_square_defect (D μ : R) :
    (D - μ) ^ 2 - (D ^ 2 - μ ^ 2) =
      2 * μ * μ - D * μ - μ * D := by
  noncomm_ring

/-- A commuting mass parameter makes the same-sign square defect factor explicitly. -/
theorem mass_square_defect_of_commute (D μ : R) (h : Commute D μ) :
    (D - μ) ^ 2 - (D ^ 2 - μ ^ 2) = 2 * μ * (μ - D) := by
  rw [mass_square_defect, h.eq]
  noncomm_ring

/-- The same-sign square agrees with the difference of squares exactly when
its defect vanishes. This statement remains valid in rings with zero divisors
and in arbitrary characteristic. -/
theorem mass_square_eq_iff (D μ : R) (h : Commute D μ) :
    (D - μ) ^ 2 = D ^ 2 - μ ^ 2 ↔ 2 * μ * (μ - D) = 0 := by
  rw [← sub_eq_zero, mass_square_defect_of_commute D μ h]

/-- Comparison with the opposite-mass product. The replacement of that product
by a difference of squares uses the existing Mathlib factorization theorem. -/
theorem same_mass_square_sub_opposite_mass_product (D μ : R) (h : Commute D μ) :
    (D - μ) ^ 2 - (D + μ) * (D - μ) = 2 * μ * (μ - D) := by
  rw [← h.sq_sub_sq]
  exact mass_square_defect_of_commute D μ h

end InfoGeometry.OperatorAlgebra.FirstOrderFactorizationDefects

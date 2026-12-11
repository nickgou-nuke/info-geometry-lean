/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.RealDiracLinearLift
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option autoImplicit false

/-!
# Noncommutative factorization and energy-variance contracts

The block square below retains the mass--space and time--space commutator
defects. Its explicitly commuting, scalar-mass specialization has two
equal diagonal blocks and zero off-diagonal blocks.

The opposite-mass factorization reuses `RealDiracLinearLift.diracLift`.
That owner's real Clifford square is the NEGATIVE of the timelike-positive
interval: `diracLift v * diracLift v = -intervalSq v • 1`. Consequently its
opposite-mass product is `(-intervalSq v - mass ^ 2) • 1`. No new gamma
representation or change of signature is introduced here.

The variance theorem is an identity for an actual symmetric linear operator
on a real inner product space. The final real two-dimensional matrix example
uses the nonzero vector `(1, 1)` and normalized quadratic quotients, yielding
mean energy `2` and second moment `5`.

These are algebraic and inner-product statements. They do not assert a PDE,
Lorentz covariance, positive-energy decoupling, or many-body stability.
-/

noncomputable section

namespace InfoGeometry.Canonical.DiracFactorizationContracts

open scoped Matrix InnerProductSpace

section LevyLeblond

variable {R : Type*} [Ring R]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The first-order two-by-two block expression over a possibly
noncommutative coefficient ring. `M` is an operator-valued mass block. -/
def levyLeblondBlock (S M T : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks S (-(2 * M)) T (-S)

/-- Exact block square, with both off-diagonal commutator defects retained.
The two diagonal entries also preserve the distinct orders `M * T` and
`T * M`. -/
theorem levyLeblondBlock_square (S M T : Matrix n n R) :
    levyLeblondBlock S M T * levyLeblondBlock S M T =
      Matrix.fromBlocks
        (S * S - 2 * (M * T))
        (-2 * (S * M - M * S))
        (T * S - S * T)
        (S * S - 2 * (T * M)) := by
  unfold levyLeblondBlock
  rw [Matrix.fromBlocks_multiply]
  congr 1 <;> noncomm_ring

end LevyLeblond

section ScalarMass

variable {𝕜 : Type*} [CommRing 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A central scalar mass and commuting space/time blocks remove precisely
the defects in `levyLeblondBlock_square`. The matrix algebra itself remains
noncommutative. -/
theorem levyLeblondBlock_scalar_square
    (S T : Matrix n n 𝕜) (mass : 𝕜) (hST : Commute S T) :
    levyLeblondBlock S (mass • (1 : Matrix n n 𝕜)) T *
        levyLeblondBlock S (mass • (1 : Matrix n n 𝕜)) T =
      Matrix.fromBlocks
        (S * S - (2 * mass) • T) 0 0
        (S * S - (2 * mass) • T) := by
  rw [levyLeblondBlock_square]
  simp only [two_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    add_smul, smul_add, hST.eq, sub_self, mul_zero]

end ScalarMass

section RealScalarFactorization

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Opposite central mass signs give a difference of squares in the full
real matrix algebra; no commutativity of arbitrary matrices is assumed. -/
theorem opposite_scalar_mass_product (A : Matrix n n ℝ) (mass : ℝ) :
    (A - mass • (1 : Matrix n n ℝ)) *
        (A + mass • (1 : Matrix n n ℝ)) =
      A * A - mass ^ 2 • (1 : Matrix n n ℝ) := by
  simp only [sub_mul, mul_add, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul, smul_sub, smul_smul, pow_two]
  abel

/-- Squaring a single massive factor retains a term linear in the original
matrix. It is not the opposite-mass product. -/
theorem scalar_mass_shift_square (A : Matrix n n ℝ) (mass : ℝ) :
    (A - mass • (1 : Matrix n n ℝ)) *
        (A - mass • (1 : Matrix n n ℝ)) =
      A * A - (2 * mass) • A + mass ^ 2 • (1 : Matrix n n ℝ) := by
  simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul, smul_sub, smul_smul, pow_two, two_mul, add_smul]
  abel

end RealScalarFactorization

section ExistingRealDiracLift

open InfoGeometry.Canonical.RealPauliPfaffianKernel
open InfoGeometry.Canonical.RealDiracLinearLift

/-- The existing real Dirac owner uses the negative Minkowski interval.
Its opposite-mass factorization therefore has the explicitly displayed
negative interval, without a hidden signature change. -/
theorem diracLift_opposite_mass_product (v : Fin 4 → ℝ) (mass : ℝ) :
    (diracLift v - mass • (1 : Matrix4)) *
        (diracLift v + mass • (1 : Matrix4)) =
      (-intervalSq (v 0) (v 1) (v 2) (v 3) - mass ^ 2) • (1 : Matrix4) := by
  rw [opposite_scalar_mass_product, diracLift_sq, sub_smul]

/-- The square of one massive factor on the same real Dirac carrier has
the non-scalar linear defect unless additional data make it vanish. -/
theorem diracLift_mass_shift_square (v : Fin 4 → ℝ) (mass : ℝ) :
    (diracLift v - mass • (1 : Matrix4)) *
        (diracLift v - mass • (1 : Matrix4)) =
      (-intervalSq (v 0) (v 1) (v 2) (v 3) + mass ^ 2) • (1 : Matrix4) -
        (2 * mass) • diracLift v := by
  rw [scalar_mass_shift_square, diracLift_sq, add_smul]
  abel

end ExistingRealDiracLift

section EnergyVariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact second-moment/mean-square defect for a normalized state and an
actual symmetric linear operator. The defect is the squared norm of the
centered operator applied to the state. -/
theorem energy_variance_identity
    (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric)
    (x : E) (hx : ⟪x, x⟫_ℝ = 1) :
    ⟪x, H (H x)⟫_ℝ - ⟪x, H x⟫_ℝ ^ 2 =
      ‖H x - ⟪x, H x⟫_ℝ • x‖ ^ 2 := by
  calc
    ⟪x, H (H x)⟫_ℝ - ⟪x, H x⟫_ℝ ^ 2 =
        ⟪H x - ⟪x, H x⟫_ℝ • x, H x - ⟪x, H x⟫_ℝ • x⟫_ℝ := by
      rw [inner_sub_sub_self]
      simp only [real_inner_smul_left, real_inner_smul_right, hx, mul_one]
      rw [real_inner_comm x (H x), hH x (H x)]
      ring
    _ = ‖H x - ⟪x, H x⟫_ℝ • x‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- The second moment dominates the square of the mean without any
assumption that the operator is positive. -/
theorem mean_square_le_second_moment
    (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric)
    (x : E) (hx : ⟪x, x⟫_ℝ = 1) :
    ⟪x, H x⟫_ℝ ^ 2 ≤ ⟪x, H (H x)⟫_ℝ := by
  apply sub_nonneg.mp
  rw [energy_variance_identity H hH x hx]
  exact sq_nonneg _

/-- Equality of second moment and mean square is exactly the eigenvector
condition at the state's mean. -/
theorem second_moment_eq_mean_square_iff
    (H : E →ₗ[ℝ] E) (hH : H.IsSymmetric)
    (x : E) (hx : ⟪x, x⟫_ℝ = 1) :
    ⟪x, H (H x)⟫_ℝ = ⟪x, H x⟫_ℝ ^ 2 ↔
      H x = ⟪x, H x⟫_ℝ • x := by
  rw [← sub_eq_zero, energy_variance_identity H hH x hx,
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

end EnergyVariance

section TwoDimensionalCounterexample

/-- A concrete positive real Hamiltonian with two distinct energies. -/
def twoLevelHamiltonian : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 3]

/-- Exchanges the two energy coordinates in the concrete two-level example. -/
def twoLevelSwap : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Exchanging the two distinct energy levels does not commute with the
Hamiltonian, giving a concrete witness in the full real matrix algebra. -/
theorem twoLevelHamiltonian_swap_noncommute :
    twoLevelHamiltonian * twoLevelSwap ≠ twoLevelSwap * twoLevelHamiltonian := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  norm_num [twoLevelHamiltonian, twoLevelSwap, Matrix.mul_apply,
    Fin.sum_univ_two] at h01

/-- Equal components, normalized by the denominator in each quadratic
quotient. Its squared Euclidean norm is `2`. -/
def equalComponentVector : Fin 2 → ℝ := ![1, 1]

theorem twoLevelHamiltonian_transpose :
    twoLevelHamiltonian.transpose = twoLevelHamiltonian := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [twoLevelHamiltonian]

/-- Its quadratic form is bounded below by the identity's quadratic form,
so the counterexample does not depend on negative energy. -/
theorem twoLevelHamiltonian_lower_bound (x : Fin 2 → ℝ) :
    dotProduct x x ≤ dotProduct x (twoLevelHamiltonian *ᵥ x) := by
  simp [twoLevelHamiltonian, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  nlinarith only [sq_nonneg (x 1)]

theorem equalComponentVector_dot_self :
    dotProduct equalComponentVector equalComponentVector = 2 := by
  norm_num [equalComponentVector, dotProduct, Fin.sum_univ_two]

theorem twoLevel_mean_energy :
    dotProduct equalComponentVector (twoLevelHamiltonian *ᵥ equalComponentVector) /
        dotProduct equalComponentVector equalComponentVector = 2 := by
  norm_num [twoLevelHamiltonian, equalComponentVector, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

theorem twoLevel_second_moment :
    dotProduct equalComponentVector
          ((twoLevelHamiltonian * twoLevelHamiltonian) *ᵥ equalComponentVector) /
        dotProduct equalComponentVector equalComponentVector = 5 := by
  norm_num [twoLevelHamiltonian, equalComponentVector, Matrix.mulVec,
    Matrix.mul_apply, dotProduct, Fin.sum_univ_two]

/-- The normalized RMS energy is strictly different from the normalized
mean energy, even for this positive symmetric two-dimensional matrix. -/
theorem twoLevel_rms_ne_mean :
    Real.sqrt
        (dotProduct equalComponentVector
              ((twoLevelHamiltonian * twoLevelHamiltonian) *ᵥ equalComponentVector) /
            dotProduct equalComponentVector equalComponentVector) ≠
      dotProduct equalComponentVector (twoLevelHamiltonian *ᵥ equalComponentVector) /
        dotProduct equalComponentVector equalComponentVector := by
  rw [twoLevel_second_moment, twoLevel_mean_energy]
  intro h
  have hs : (Real.sqrt (5 : ℝ)) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [h] at hs
  norm_num at hs

end TwoDimensionalCounterexample

end InfoGeometry.Canonical.DiracFactorizationContracts

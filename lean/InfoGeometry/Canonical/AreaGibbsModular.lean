/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Thermo.RealMatrixGibbs
import InfoGeometry.Canonical.MatrixRelativeModular

/-!
# Real area Gibbs states and their actual modular logarithm

The area observable is an arbitrary self-adjoint real matrix. Its state is the
existing full-matrix Gibbs density `exp (-β A) / Tr (exp (-β A))`, and its
logarithm is the native continuous-functional-calculus logarithm. The relative
modular operator is the existing positive matrix on the vectorized full matrix
algebra, acting by left multiplication and right inverse multiplication.

This bridge identifies that actual modular logarithm with the area commutator.
For one state, the two central partition corrections cancel. For two possibly
noncommuting area observables, the relative logarithm retains the ordered left
and right actions and the difference of their log partitions. No diagonal
carrier or common eigenbasis is introduced.

These are finite-dimensional operator identities. The file does not construct
a gravitational area observable, a clock spectral projection, a continuum
local algebra, or a type III limit.
-/

noncomputable section

namespace InfoGeometry.Canonical.AreaGibbsModular

open MatrixRelativeModular
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℝ

local instance : NormedAlgebra ℚ Mat := NormedAlgebra.restrictScalars ℚ ℝ Mat

/-- The full real Gibbs state of an area observable at inverse temperature `β`. -/
def areaDensity (A : Mat) (β : ℝ) : Mat :=
  InfoGeometry.Thermo.RealMatrixGibbs.density ((-β) • A)

/-- The trace partition of the area Gibbs weight. -/
def areaPartition (A : Mat) (β : ℝ) : ℝ :=
  InfoGeometry.Thermo.RealMatrixGibbs.partition ((-β) • A)

/-- This state uses the actual matrix exponential on the original carrier. -/
theorem areaDensity_eq_normalized_exp (A : Mat) (β : ℝ) :
    areaDensity A β = (areaPartition A β)⁻¹ • NormedSpace.exp ((-β) • A) := rfl

variable [Nonempty n]

theorem areaPartition_pos (A : Mat) (hA : IsSelfAdjoint A) (β : ℝ) :
    0 < areaPartition A β :=
  InfoGeometry.Thermo.RealMatrixGibbs.partition_pos _
    ((IsSelfAdjoint.all (-β)).smul hA)

theorem areaDensity_strictlyPositive (A : Mat) (hA : IsSelfAdjoint A) (β : ℝ) :
    IsStrictlyPositive (areaDensity A β) :=
  InfoGeometry.Thermo.RealMatrixGibbs.density_strictlyPositive _
    ((IsSelfAdjoint.all (-β)).smul hA)

theorem trace_areaDensity (A : Mat) (hA : IsSelfAdjoint A) (β : ℝ) :
    Matrix.trace (areaDensity A β) = 1 :=
  InfoGeometry.Thermo.RealMatrixGibbs.trace_density _ (areaPartition_pos A hA β).ne'

/-- Trace normalization contributes the actual central log-partition term. -/
theorem log_areaDensity (A : Mat) (hA : IsSelfAdjoint A) (β : ℝ) :
    CFC.log (areaDensity A β) =
      (-β) • A - Real.log (areaPartition A β) • (1 : Mat) :=
  InfoGeometry.Thermo.RealMatrixGibbs.log_density _
    ((IsSelfAdjoint.all (-β)).smul hA)

/-- The actual density entropy equals beta times expected area plus log partition. -/
theorem area_entropy_eq (A : Mat) (hA : IsSelfAdjoint A) (β : ℝ) :
    InfoGeometry.Thermo.RealMatrixGibbs.entropy ((-β) • A) =
      β * Matrix.trace (areaDensity A β * A) + Real.log (areaPartition A β) := by
  rw [InfoGeometry.Thermo.RealMatrixGibbs.entropy_eq_massieu_sub_expectation _
    ((IsSelfAdjoint.all (-β)).smul hA)]
  simp only [InfoGeometry.Thermo.RealMatrixGibbs.expectation,
    InfoGeometry.Thermo.RealMatrixGibbs.massieu, areaDensity, areaPartition,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- The log-partition correction cancels between left and right actions
on every matrix, without assuming that matrix commutes with area. -/
theorem log_areaDensity_commutator
    (A X : Mat) (hA : IsSelfAdjoint A) (β : ℝ) :
    CFC.log (areaDensity A β) * X - X * CFC.log (areaDensity A β) =
      (-β) • (A * X - X * A) := by
  rw [log_areaDensity A hA β]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, smul_sub]
  abel

/-- The actual relative modular logarithm for two arbitrary area Gibbs states.
The area matrices need not commute with one another or with the inserted matrix. -/
theorem log_relative_areaDensity_mulVec
    (A B X : Mat) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (β γ : ℝ) :
    CFC.log (relativeModularMatrix (areaDensity A β) (areaDensity B γ)) *ᵥ X.vec =
      ((-γ) • (B * X) + β • (X * A) +
        (Real.log (areaPartition A β) - Real.log (areaPartition B γ)) • X).vec := by
  rw [log_relativeModularMatrix_mulVec _ _ X
    (areaDensity_strictlyPositive A hA β) (areaDensity_strictlyPositive B hB γ),
    log_areaDensity A hA β, log_areaDensity B hB γ]
  congr 1
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, neg_smul, sub_smul, neg_mul, mul_neg]
  abel

/-- The full modular logarithm is the area left-minus-right multiplication
matrix. The partition scalar cancels on the entire vectorized matrix carrier. -/
theorem log_modular_areaDensity
    (A : Mat) (hA : IsSelfAdjoint A) (β : ℝ) :
    CFC.log (relativeModularMatrix (areaDensity A β) (areaDensity A β)) =
      (-β) • ((1 : Mat) ⊗ₖ A - Aᵀ ⊗ₖ (1 : Mat)) := by
  rw [log_relativeModularMatrix _ _
    (areaDensity_strictlyPositive A hA β) (areaDensity_strictlyPositive A hA β),
    modularLogGenerator, log_areaDensity A hA β]
  ext ⟨i, j⟩ ⟨k, l⟩
  simp
  ring

/-- The actual modular logarithm acts by the area commutator on arbitrary
matrices, including matrices that do not commute with area. -/
theorem log_modular_areaDensity_mulVec
    (A X : Mat) (hA : IsSelfAdjoint A) (β : ℝ) :
    CFC.log (relativeModularMatrix (areaDensity A β) (areaDensity A β)) *ᵥ X.vec =
      ((-β) • (A * X - X * A)).vec := by
  rw [log_relativeModularMatrix_mulVec _ _ X
    (areaDensity_strictlyPositive A hA β) (areaDensity_strictlyPositive A hA β),
    log_areaDensity_commutator A X hA β]

/-- Exponentiating the area commutator matrix gives the actual modular
operator of the normalized state; no normalization factor remains. -/
theorem modular_areaDensity_eq_exp
    (A : Mat) (hA : IsSelfAdjoint A) (β : ℝ) :
    relativeModularMatrix (areaDensity A β) (areaDensity A β) =
      NormedSpace.exp ((-β) • ((1 : Mat) ⊗ₖ A - Aᵀ ⊗ₖ (1 : Mat))) := by
  rw [← log_modular_areaDensity A hA β]
  exact (CFC.exp_log _
    (relativeModularMatrix_isStrictlyPositive _ _
      (areaDensity_strictlyPositive A hA β)
      (areaDensity_strictlyPositive A hA β))).symm

end InfoGeometry.Canonical.AreaGibbsModular

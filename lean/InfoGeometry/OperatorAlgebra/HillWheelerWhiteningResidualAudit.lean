/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Hill–Wheeler Whitening-Residual Contract Over Real and Complex Hilbert Spaces

Formalizes the exact relationship between the retained Hill–Wheeler reduced eigenproblem
`H_tilde y = E y`, the full coordinate residual `r(y) = H_c X y - E G X y`, and the
whitening defect `d(y) = X† G X y - y` in native Mathlib `v4.36.0` (zero `sorry`, `admit`,
or custom axioms):

1. **Universal Real/Complex Hilbert-Space Residual Identity (`[RCLike 𝕜]`)**:
   - `projected_residual_eq_whitened_residual_sub_defect`:
     `X.adjoint (fullRes y) = (Htilde y - E • y) - E • whitenDefect y`,
     holding identically over both `ℝ` and `ℂ` with **zero exact-whitening assumption**.
   - `projected_residual_eq_whitened_residual` and
     `whitened_eigenproblem_iff_projected_residual_zero`: under exact whitening
     `X.adjoint.comp (G.comp X) = id`, `Htilde y = E • y ↔ X.adjoint (fullRes y) = 0`.
   - `norm_projected_residual_le`:
     `‖X.adjoint (fullRes y)‖ ≤ ‖Htilde y - E • y‖ + ‖E‖ * ‖whitenDefect y‖`.
2. **Exact `2 × 2` Symmetric Counterexample (`Matrix (Fin 2) (Fin 2) ℝ`)**:
   - Shows that `Xᵀ r = 0` (`dotProduct x (H *ᵥ x) = 0`) can hold strictly while the full
     coordinate residual `r = H *ᵥ x` is nonzero (`H *ᵥ x ≠ 0`) when `X` does not span `M`.
-/

set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.HillWheelerWhiteningResidualAudit

/-! ## Part 1: Universal `[RCLike 𝕜]` Hill–Wheeler Whitening–Residual Identity -/

section HilbertWhiteningResidual

variable {𝕜 : Type*} [RCLike 𝕜]
variable {M ℋ R : Type*}
variable [NormedAddCommGroup M] [InnerProductSpace 𝕜 M] [CompleteSpace M]
variable [NormedAddCommGroup ℋ] [InnerProductSpace 𝕜 ℋ] [CompleteSpace ℋ]
variable [NormedAddCommGroup R] [InnerProductSpace 𝕜 R] [CompleteSpace R]

/-- Overlap Gram operator `G = B† B` on the generator-coordinate space `M`. -/
noncomputable def overlapGram (B : M →L[𝕜] ℋ) : M →L[𝕜] M :=
  B.adjoint.comp B

/-- Projected Hamiltonian kernel `H_c = B† H B` on `M`. -/
noncomputable def hamiltonianKernel (B : M →L[𝕜] ℋ) (H : ℋ →L[𝕜] ℋ) : M →L[𝕜] M :=
  B.adjoint.comp (H.comp B)

/-- Whitened reduced Hamiltonian `H_tilde = X† H_c X` on the retained space `R`. -/
noncomputable def whitenedHamiltonian (B : M →L[𝕜] ℋ) (X : R →L[𝕜] M) (H : ℋ →L[𝕜] ℋ) :
    R →L[𝕜] R :=
  X.adjoint.comp ((hamiltonianKernel B H).comp X)

/-- Full coordinate Hill–Wheeler residual `r(y) = H_c (X y) - E • G (X y)` in `M`. -/
noncomputable def fullCoordResidual (B : M →L[𝕜] ℋ) (X : R →L[𝕜] M) (H : ℋ →L[𝕜] ℋ)
    (E : 𝕜) (y : R) : M :=
  hamiltonianKernel B H (X y) - E • overlapGram B (X y)

/-- Whitening defect `d(y) = X† G (X y) - y` in `R`. -/
noncomputable def whiteningDefect (B : M →L[𝕜] ℋ) (X : R →L[𝕜] M) (y : R) : R :=
  X.adjoint (overlapGram B (X y)) - y

/-- **Exact Pulled-Back Residual Identity (Without Exact Whitening)**:
For any `B : M →L[𝕜] ℋ`, `X : R →L[𝕜] M`, `H : ℋ →L[𝕜] ℋ`, `E : 𝕜`, and `y : R` over
either `ℝ` or `ℂ`, `X† r(y) = (H_tilde y - E • y) - E • d(y)`. -/
theorem projected_residual_eq_whitened_residual_sub_defect
    (B : M →L[𝕜] ℋ) (X : R →L[𝕜] M) (H : ℋ →L[𝕜] ℋ) (E : 𝕜) (y : R) :
    X.adjoint (fullCoordResidual B X H E y) =
      (whitenedHamiltonian B X H y - E • y) - E • whiteningDefect B X y := by
  dsimp only [fullCoordResidual, whitenedHamiltonian, whiteningDefect]
  rw [map_sub, map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [smul_sub]
  abel

/-- Under exact whitening `X† G X = id`, the pulled-back residual equals the reduced
eigenproblem residual `H_tilde y - E • y`. -/
theorem projected_residual_eq_whitened_residual
    (B : M →L[𝕜] ℋ) (X : R →L[𝕜] M) (H : ℋ →L[𝕜] ℋ)
    (hwhite : X.adjoint.comp ((overlapGram B).comp X) = ContinuousLinearMap.id 𝕜 R)
    (E : 𝕜) (y : R) :
    X.adjoint (fullCoordResidual B X H E y) = whitenedHamiltonian B X H y - E • y := by
  have hdef : whiteningDefect B X y = 0 := by
    dsimp only [whiteningDefect]
    have hy : X.adjoint (overlapGram B (X y)) = y := by
      have h := congrArg (fun f : R →L[𝕜] R => f y) hwhite
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h
    rw [hy, sub_self]
  rw [projected_residual_eq_whitened_residual_sub_defect, hdef, smul_zero, sub_zero]

/-- Under exact whitening `X† G X = id`, solving `H_tilde y = E • y` is equivalent to
vanishing of the pulled-back coordinate residual `X† r(y) = 0`. -/
theorem whitened_eigenproblem_iff_projected_residual_zero
    (B : M →L[𝕜] ℋ) (X : R →L[𝕜] M) (H : ℋ →L[𝕜] ℋ)
    (hwhite : X.adjoint.comp ((overlapGram B).comp X) = ContinuousLinearMap.id 𝕜 R)
    (E : 𝕜) (y : R) :
    whitenedHamiltonian B X H y = E • y ↔ X.adjoint (fullCoordResidual B X H E y) = 0 := by
  rw [projected_residual_eq_whitened_residual B X H hwhite E y, sub_eq_zero]

/-- **Quantitative Residual–Whitening Norm Bound**:
`‖X† r(y)‖ ≤ ‖H_tilde y - E • y‖ + ‖E‖ * ‖d(y)‖`. -/
theorem norm_projected_residual_le
    (B : M →L[𝕜] ℋ) (X : R →L[𝕜] M) (H : ℋ →L[𝕜] ℋ) (E : 𝕜) (y : R) :
    ‖X.adjoint (fullCoordResidual B X H E y)‖ ≤
      ‖whitenedHamiltonian B X H y - E • y‖ + ‖E‖ * ‖whiteningDefect B X y‖ := by
  rw [projected_residual_eq_whitened_residual_sub_defect]
  calc
    ‖(whitenedHamiltonian B X H y - E • y) - E • whiteningDefect B X y‖
        ≤ ‖whitenedHamiltonian B X H y - E • y‖ + ‖E • whiteningDefect B X y‖ :=
          norm_sub_le _ _
    _ = ‖whitenedHamiltonian B X H y - E • y‖ + ‖E‖ * ‖whiteningDefect B X y‖ := by
          rw [norm_smul]

end HilbertWhiteningResidual

/-! ## Part 2: Exact `2 × 2` Symmetric Retained-Space Counterexample -/

section SymmetricCounterexample

/-- Explicit `2 × 2` Pauli-X Hamiltonian `!![0, 1; 1, 0]` over `ℝ`. -/
def pauliXReal : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Retained 1D basis vector `x = ![1, 0]` over `ℝ`. -/
def retainedVec0 : Fin 2 → ℝ := ![1, 0]

/-- Exact witness that `Xᵀ (H x) = 0` (`H_tilde = 0`, `E = 0`) does NOT imply `H x = 0`:
truncating onto a subspace leaves a unit transverse coordinate residual `![0, 1] ≠ 0`. -/
theorem retained_residual_zero_but_full_residual_nonzero :
    dotProduct retainedVec0 (pauliXReal.mulVec retainedVec0) = 0 ∧
      pauliXReal.mulVec retainedVec0 ≠ 0 := by
  constructor
  · simp [dotProduct, Matrix.mulVec, pauliXReal, retainedVec0, Fin.sum_univ_two]
  · intro h
    have h1 := congrFun h 1
    simp [Matrix.mulVec, dotProduct, pauliXReal, retainedVec0, Fin.sum_univ_two] at h1

end SymmetricCounterexample

end InfoGeometry.OperatorAlgebra.HillWheelerWhiteningResidualAudit

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.RealPhaseObservableBracket
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Noncommuting real phase observables in dimension four

The phase is the real block matrix `[0, -I₂; I₂, 0]`. The two observables are
the repeated real Pauli blocks `diag(σ_z, σ_z)` and `diag(σ_x, σ_x)`. Both
observables are self-adjoint and preserve the phase, but their phase bracket
is nonzero. All products use native matrix multiplication.
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.RealPhaseObservableExample

open InfoGeometry.OperatorAlgebra.RealPhaseObservableBracket

local notation "Mat" => Matrix (Fin 4) (Fin 4) ℝ

/-- A real internal phase with two-dimensional blocks. -/
def J : Mat :=
  !![0, 0, -1, 0;
     0, 0, 0, -1;
     1, 0, 0, 0;
     0, 1, 0, 0]

/-- Two repeated copies of the real diagonal Pauli observable. -/
def H : Mat :=
  !![1, 0, 0, 0;
     0, -1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, -1]

/-- Two repeated copies of the real exchange Pauli observable. -/
def A : Mat :=
  !![0, 1, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, 1, 0]

theorem J_star : star J = -J := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [J, Matrix.star_apply]

theorem J_sq : J * J = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [J, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem H_star : star H = H := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [H, Matrix.star_apply]

theorem A_star : star A = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.star_apply]

theorem J_commutes_H : Commute J H := by
  change J * H = H * J
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [J, H, Matrix.mul_apply, Fin.sum_univ_succ]

theorem J_commutes_A : Commute J A := by
  change J * A = A * J
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [J, A, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The two ordered products have entries `1` and `-1` at position `(0,1)`. -/
theorem H_A_not_commute : ¬ Commute H A := by
  intro h
  have h01 := congrArg (fun M : Mat => M 0 1) h.eq
  norm_num [H, A, Matrix.mul_apply, Fin.sum_univ_succ] at h01

/-- The exact nonzero, symmetric matrix produced by the phase bracket. -/
theorem phaseBracket_eq :
    phaseBracket J H A =
      !![0, 0, 0, 2;
         0, 0, -2, 0;
         0, -2, 0, 0;
         2, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseBracket, J, H, A, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Invertibility of the phase transfers the concrete noncommutation witness. -/
theorem phaseBracket_ne_zero : phaseBracket J H A ≠ 0 := by
  intro h
  exact H_A_not_commute ((phaseBracket_eq_zero_iff J H A J_sq).mp h)

/-- The native self-adjoint centralizer submodule has a nonzero Lie bracket. -/
theorem observableBracket_nonabelian :
    ∃ x y : observables J, observableBracket J J_star x y ≠ 0 := by
  refine ⟨⟨H, (mem_observables_iff J H).mpr ⟨H_star, J_commutes_H⟩⟩,
    ⟨A, (mem_observables_iff J A).mpr ⟨A_star, J_commutes_A⟩⟩, ?_⟩
  intro h
  apply phaseBracket_ne_zero
  exact congrArg (fun z : observables J => (z : Mat)) h

end InfoGeometry.OperatorAlgebra.RealPhaseObservableExample

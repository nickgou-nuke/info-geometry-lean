/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.MixedPeirceProjectors
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Basic.Real.Star
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# Real finite witnesses for mixed projections

These are identities in actual real 2-by-2 matrices. The examples distinguish
the two orders of an oblique projection and the weighted static charge
symmetry. They do not assert positivity or admissibility in a Krein space.
-/

namespace InfoGeometry.Algebraic.MixedPeirceProjectors.Examples

abbrev Matrix2 := Matrix (Fin 2) (Fin 2) ℝ

def firstProjection : Matrix2 := !![1, 0; 0, 0]
noncomputable def secondProjection : Matrix2 := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
noncomputable def transitionWitness : Matrix2 := !![1 / 2, 0; 0, 1 / 2]
def inverseWitness : Matrix2 := !![2, 0; 0, 2]

theorem firstProjection_idempotent : firstProjection * firstProjection = firstProjection := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [firstProjection, Matrix.mul_apply, Fin.sum_univ_two]

theorem secondProjection_idempotent : secondProjection * secondProjection = secondProjection := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [secondProjection, Matrix.mul_apply, Fin.sum_univ_two]

theorem firstProjection_star : star firstProjection = firstProjection := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [firstProjection, Matrix.star_apply]

theorem secondProjection_star : star secondProjection = secondProjection := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [secondProjection, Matrix.star_apply]

theorem transitionWitness_eq :
    transitionWitness = 1 - (firstProjection - secondProjection) *
      (firstProjection - secondProjection) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [transitionWitness, firstProjection, secondProjection,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem inverseWitness_mul_transition : inverseWitness * transitionWitness = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [inverseWitness, transitionWitness, Matrix.mul_apply, Fin.sum_univ_two]

theorem transition_mul_inverseWitness : transitionWitness * inverseWitness = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [inverseWitness, transitionWitness, Matrix.mul_apply, Fin.sum_univ_two]

theorem projections_noncommute :
    firstProjection * secondProjection ≠ secondProjection * firstProjection := by
  intro h
  have h' := congrArg (fun M : Matrix2 => M 0 1) h
  norm_num [firstProjection, secondProjection, Matrix.mul_apply, Fin.sum_univ_two] at h'

theorem exists_noncommuting_real_matrices :
    ∃ P Q D H : Matrix2, P * P = P ∧ Q * Q = Q ∧
      D = 1 - (P - Q) * (P - Q) ∧ H * D = 1 ∧ D * H = 1 ∧ P * Q ≠ Q * P :=
  ⟨firstProjection, secondProjection, transitionWitness, inverseWitness,
    firstProjection_idempotent, secondProjection_idempotent, transitionWitness_eq,
    inverseWitness_mul_transition, transition_mul_inverseWitness, projections_noncommute⟩

/-- A self-adjoint noncommuting idempotent pair in the native real `2 × 2` matrix algebra. -/
theorem exists_noncommuting_selfAdjoint_idempotents :
    ∃ P Q : Matrix2, P * P = P ∧ Q * Q = Q ∧
      star P = P ∧ star Q = Q ∧ P * Q ≠ Q * P :=
  ⟨firstProjection, secondProjection, firstProjection_idempotent,
    secondProjection_idempotent, firstProjection_star, secondProjection_star,
    projections_noncommute⟩

theorem mixedProjector_value :
    mixedProjector firstProjection secondProjection inverseWitness = !![1, 1; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mixedProjector, firstProjection, secondProjection, inverseWitness,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem mixedComplement_value :
    mixedComplement firstProjection secondProjection inverseWitness = !![0, -1; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mixedComplement, firstProjection, secondProjection, inverseWitness,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem reversed_mixedProjector_value :
    mixedProjector secondProjection firstProjection inverseWitness = !![1, 0; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mixedProjector, firstProjection, secondProjection, inverseWitness,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem example_mixedProjector_idempotent :
    mixedProjector firstProjection secondProjection inverseWitness *
      mixedProjector firstProjection secondProjection inverseWitness =
        mixedProjector firstProjection secondProjection inverseWitness :=
  mixedProjector_idempotent firstProjection_idempotent secondProjection_idempotent
    transitionWitness_eq inverseWitness_mul_transition transition_mul_inverseWitness

theorem mixedProjector_not_selfAdjoint :
    star (mixedProjector firstProjection secondProjection inverseWitness) ≠
      mixedProjector firstProjection secondProjection inverseWitness := by
  intro h
  have h' := congrArg (fun M : Matrix2 => M 0 1) h
  rw [mixedProjector_value] at h'
  norm_num [Matrix.star_apply] at h'

theorem reverse_is_transpose :
    mixedProjector secondProjection firstProjection inverseWitness =
      (mixedProjector firstProjection secondProjection inverseWitness).transpose := by
  rw [mixedProjector_value, reversed_mixedProjector_value]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem example_mixed_grading_sq :
    HomogeneousQuasiPeirce.homogeneousGrading (1 : ℝ)
      (mixedProjector firstProjection secondProjection inverseWitness) *
    HomogeneousQuasiPeirce.homogeneousGrading (1 : ℝ)
      (mixedProjector firstProjection secondProjection inverseWitness) = 1 :=
  mixedProjector_grading_sq firstProjection_idempotent secondProjection_idempotent
    transitionWitness_eq inverseWitness_mul_transition transition_mul_inverseWitness

/-- Weighted static Hilbert metric at spatial scalar 4. -/
noncomputable def weightedMetric : Matrix2 := !![2, 0; 0, 1 / 2]

/-- The raw charge swap. -/
def chargeSwap : Matrix2 := !![0, 1; 1, 0]

/-- The symmetry compatible with the weighted metric in this finite example. -/
noncomputable def staticSymmetry : Matrix2 := !![0, 1 / 2; 2, 0]

theorem weightedMetric_mul_staticSymmetry : weightedMetric * staticSymmetry = chargeSwap := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [weightedMetric, staticSymmetry, chargeSwap, Matrix.mul_apply, Fin.sum_univ_two]

theorem staticSymmetry_sq : staticSymmetry * staticSymmetry = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [staticSymmetry, Matrix.mul_apply, Fin.sum_univ_two]

theorem chargeSwap_mul_staticSymmetry : chargeSwap * staticSymmetry = weightedMetric := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [weightedMetric, staticSymmetry, chargeSwap, Matrix.mul_apply, Fin.sum_univ_two]

theorem weightedMetric_mul_chargeSwap_ne : weightedMetric * chargeSwap ≠ chargeSwap := by
  intro h
  have h' := congrArg (fun M : Matrix2 => M 0 1) h
  norm_num [weightedMetric, chargeSwap, Matrix.mul_apply, Fin.sum_univ_two] at h'

end InfoGeometry.Algebraic.MixedPeirceProjectors.Examples

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.MixedPeirceProjectors
import Mathlib.Basic.Real.Star
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
# Noncommuting mixed projections and a weighted-charge normalization witness

All witnesses use the native carrier `Matrix (Fin 2) (Fin 2) ℝ`. Two
self-adjoint idempotents yield an oblique mixed projection; reversing their
order gives its transpose. The static witness distinguishes a charge swap
from the symmetry representing that charge in a weighted scalar product.
-/

namespace InfoGeometry.Algebraic.MixedPeirceProjectors.Examples

open InfoGeometry.Algebraic.MixedPeirceProjectors

noncomputable section

abbrev Matrix2 := Matrix (Fin 2) (Fin 2) ℝ

def firstProjection : Matrix2 := !![1, 0; 0, 0]

def secondProjection : Matrix2 := !![(1 / 2 : ℝ), 1 / 2; 1 / 2, 1 / 2]

def transitionWitness : Matrix2 := !![(1 / 2 : ℝ), 0; 0, 1 / 2]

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
  fin_cases i <;> fin_cases j <;>
    norm_num [firstProjection, Matrix.star_apply]

theorem secondProjection_star : star secondProjection = secondProjection := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [secondProjection, Matrix.star_apply]

theorem transitionWitness_eq :
    transitionWitness =
      1 - (firstProjection - secondProjection) * (firstProjection - secondProjection) := by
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
    norm_num [transitionWitness, inverseWitness, Matrix.mul_apply, Fin.sum_univ_two]

theorem projections_noncommute :
    firstProjection * secondProjection ≠ secondProjection * firstProjection := by
  intro h
  have h01 := congrArg (fun M : Matrix2 => M 0 1) h
  norm_num [firstProjection, secondProjection, Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem exists_noncommuting_real_matrices :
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

theorem reverse_is_transpose :
    mixedProjector secondProjection firstProjection inverseWitness =
      (mixedProjector firstProjection secondProjection inverseWitness).transpose := by
  rw [reversed_mixedProjector_value, mixedProjector_value]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.transpose_apply]

/-- Self-adjoint input projections can produce a mixed projection that is not self-adjoint. -/
theorem mixedProjector_not_selfAdjoint :
    star (mixedProjector firstProjection secondProjection inverseWitness) ≠
      mixedProjector firstProjection secondProjection inverseWitness := by
  intro h
  have h01 := congrArg (fun M : Matrix2 => M 0 1) h
  rw [mixedProjector_value] at h01
  norm_num [Matrix.star_apply] at h01

theorem example_mixedProjector_idempotent :
    mixedProjector firstProjection secondProjection inverseWitness *
        mixedProjector firstProjection secondProjection inverseWitness =
      mixedProjector firstProjection secondProjection inverseWitness :=
  mixedProjector_idempotent firstProjection_idempotent secondProjection_idempotent
    transitionWitness_eq inverseWitness_mul_transition transition_mul_inverseWitness

theorem example_mixed_grading_sq :
    HomogeneousQuasiPeirce.homogeneousGrading
        (mixedProjector firstProjection secondProjection inverseWitness) (1 : ℝ) *
      HomogeneousQuasiPeirce.homogeneousGrading
        (mixedProjector firstProjection secondProjection inverseWitness) (1 : ℝ) = 1 :=
  mixedProjector_grading_sq (R := ℝ)
    firstProjection_idempotent secondProjection_idempotent
    transitionWitness_eq inverseWitness_mul_transition transition_mul_inverseWitness

/-- The metric matrix in the static spatial-parameter-four example. -/
def weightedMetric : Matrix2 := !![2, 0; 0, (1 / 2 : ℝ)]

/-- The represented charge form in the same example. -/
def chargeSwap : Matrix2 := !![0, 1; 1, 0]

/-- The charge symmetry relative to the weighted metric. -/
def staticSymmetry : Matrix2 := !![0, (1 / 2 : ℝ); 2, 0]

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
    norm_num [chargeSwap, staticSymmetry, weightedMetric, Matrix.mul_apply, Fin.sum_univ_two]

theorem weightedMetric_mul_chargeSwap_ne : weightedMetric * chargeSwap ≠ chargeSwap := by
  intro h
  have h01 := congrArg (fun M : Matrix2 => M 0 1) h
  norm_num [weightedMetric, chargeSwap, Matrix.mul_apply, Fin.sum_univ_two] at h01

end

end InfoGeometry.Algebraic.MixedPeirceProjectors.Examples

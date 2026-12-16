/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.HomogeneousQuasiPeirce
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real matrix witnesses for homogeneous quasi-Peirce algebra

The carrier is the native associative algebra of real two-by-two matrices.
Population readouts need not be cyclic. The exceptional-point example supplies
a nonzero square-zero horizon operator and disproves an unscaled homogeneous
fundamental-form identity. The final Lax calculation isolates an independent
energy-conservation hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Algebraic.HomogeneousQuasiPeirce.Examples

/-- The native real matrix algebra used in all witnesses below. -/
abbrev Matrix2 := Matrix (Fin 2) (Fin 2) ℝ

def projection : Matrix2 := !![1, 0; 0, 0]

def splitGrading : Matrix2 := !![1, 0; 0, -1]

def offDiagonal (a b : ℝ) : Matrix2 := !![0, a; b, 0]

def nilpotentGenerator : Matrix2 := offDiagonal 1 0

/-- A polynomial quasi-idempotent family with nonzero square-zero member at zero. -/
def quasiIdempotentFamily (lam : ℝ) : Matrix2 := !![lam, 1; 0, 0]

/-- An arbitrary population-weighted additive readout; no normalization is imposed. -/
def populationReadout (p q : ℝ) : Matrix2 →+ ℝ where
  toFun X := p * X 0 0 + q * X 1 1
  map_zero' := by simp
  map_add' X Y := by
    change p * (X 0 0 + Y 0 0) + q * (X 1 1 + Y 1 1) =
      (p * X 0 0 + q * X 1 1) + (p * Y 0 0 + q * Y 1 1)
    rw [mul_add, mul_add]
    abel

@[simp] theorem populationReadout_apply (p q : ℝ) (X : Matrix2) :
    populationReadout p q X = p * X 0 0 + q * X 1 1 := rfl

/-- The upper off-diagonal entry is an additive observable. -/
def upperEntryReadout : Matrix2 →+ ℝ where
  toFun X := X 0 1
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem upperEntryReadout_apply (X : Matrix2) : upperEntryReadout X = X 0 1 := rfl

theorem projection_quasiIdempotent : QuasiIdempotent projection (1 : ℝ) := by
  unfold QuasiIdempotent
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [projection, Matrix.mul_apply, Fin.sum_univ_two]

theorem projection_grading : homogeneousGrading projection (1 : ℝ) = splitGrading := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [homogeneousGrading, projection, splitGrading, Matrix.one_apply]

theorem offDiagonal_mem_horizon (a b : ℝ) :
    offDiagonal a b ∈ horizon projection (1 : ℝ) := by
  rw [mem_horizon_iff, projection_grading]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [offDiagonal, splitGrading, Matrix.mul_apply, Fin.sum_univ_two]

theorem population_jordanPair (p q a b c d : ℝ) :
    jordanPair (populationReadout p q) (offDiagonal a b) (offDiagonal c d) =
      (p + q) * (a * d + b * c) := by
  norm_num [jordanPair_apply, populationReadout_apply, offDiagonal,
    Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem population_twistedCommutatorPair (p q a b c d : ℝ) :
    twistedCommutatorPair (populationReadout p q) splitGrading
        (offDiagonal a b) (offDiagonal c d) = (p + q) * (a * d - b * c) := by
  norm_num [twistedCommutatorPair_apply, populationReadout_apply, offDiagonal,
    splitGrading, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem population_twistedJordanPair (p q a b c d : ℝ) :
    twistedJordanPair (populationReadout p q) splitGrading
        (offDiagonal a b) (offDiagonal c d) = (p - q) * (a * d + b * c) := by
  norm_num [twistedJordanPair_apply, populationReadout_apply, offDiagonal,
    splitGrading, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem population_commutatorPair (p q a b c d : ℝ) :
    commutatorPair (populationReadout p q) (offDiagonal a b) (offDiagonal c d) =
      (p - q) * (a * d - b * c) := by
  norm_num [commutatorPair_apply, populationReadout_apply, offDiagonal,
    Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem populationReadout_not_cyclic {p q : ℝ} (hpq : p ≠ q) :
    ¬∀ X Y : Matrix2, populationReadout p q (X * Y) = populationReadout p q (Y * X) := by
  intro hcyclic
  apply hpq
  simpa [populationReadout_apply, offDiagonal, Matrix.mul_apply, Fin.sum_univ_two]
    using hcyclic (offDiagonal 1 0) (offDiagonal 0 1)

theorem population_odd_pair_nonzero {p q : ℝ} (hpq : p ≠ q) :
    twistedJordanPair (populationReadout p q) splitGrading
        (offDiagonal 1 0) (offDiagonal 0 1) ≠ 0 ∧
      commutatorPair (populationReadout p q) (offDiagonal 1 0) (offDiagonal 0 1) ≠ 0 := by
  constructor
  · rw [population_twistedJordanPair]
    simpa using sub_ne_zero.mpr hpq
  · rw [population_commutatorPair]
    simpa using sub_ne_zero.mpr hpq

theorem offDiagonal_matrix_units_noncommute :
    offDiagonal 1 0 * offDiagonal 0 1 ≠ offDiagonal 0 1 * offDiagonal 1 0 := by
  intro h
  have h00 := congrArg (fun X : Matrix2 => X 0 0) h
  norm_num [offDiagonal, Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem matrix2_noncommutative :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ, X * Y ≠ Y * X :=
  ⟨offDiagonal 1 0, offDiagonal 0 1, offDiagonal_matrix_units_noncommute⟩

theorem quasiIdempotentFamily_quasiIdempotent (lam : ℝ) :
    QuasiIdempotent (quasiIdempotentFamily lam) lam := by
  unfold QuasiIdempotent
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quasiIdempotentFamily, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem quasiIdempotentFamily_zero : quasiIdempotentFamily 0 = nilpotentGenerator := rfl

theorem nilpotent_quasiIdempotent : QuasiIdempotent nilpotentGenerator (0 : ℝ) := by
  simpa using quasiIdempotentFamily_quasiIdempotent 0

theorem exceptional_grading :
    homogeneousGrading nilpotentGenerator (0 : ℝ) = (2 : ℝ) • nilpotentGenerator := by
  simp [homogeneousGrading, two_smul]

theorem nilpotentGenerator_mem_horizon :
    nilpotentGenerator ∈ horizon nilpotentGenerator (0 : ℝ) := by
  rw [mem_horizon_iff, exceptional_grading]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nilpotentGenerator, offDiagonal, Matrix.mul_apply, Fin.sum_univ_two]

theorem exceptional_mem_horizon : splitGrading ∈ horizon nilpotentGenerator (0 : ℝ) := by
  rw [mem_horizon_iff, exceptional_grading]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nilpotentGenerator, offDiagonal, splitGrading, Matrix.mul_apply, Fin.sum_univ_two]

theorem exceptional_operator_on_diagonal :
    homogeneousOperator nilpotentGenerator (0 : ℝ) splitGrading =
      (-2 : ℝ) • nilpotentGenerator := by
  rw [homogeneousOperator_apply, exceptional_grading]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nilpotentGenerator, offDiagonal, splitGrading, Matrix.mul_apply, Fin.sum_univ_two]

theorem exceptional_operator_on_diagonal_ne_zero :
    homogeneousOperator nilpotentGenerator (0 : ℝ) splitGrading ≠ 0 := by
  rw [exceptional_operator_on_diagonal]
  intro h
  have h01 := congrArg (fun X : Matrix2 => X 0 1) h
  norm_num [nilpotentGenerator, offDiagonal] at h01

theorem exceptional_operator_ne_zero :
    homogeneousOperator nilpotentGenerator (0 : ℝ) ≠ 0 := by
  intro h
  apply exceptional_operator_on_diagonal_ne_zero
  have hh := congrArg (fun f : Matrix2 →ₗ[ℝ] Matrix2 => f splitGrading) h
  simpa using hh

theorem exceptional_operator_square_zero :
    (homogeneousOperator nilpotentGenerator (0 : ℝ)).comp
      (homogeneousOperator nilpotentGenerator (0 : ℝ)) = 0 := by
  apply LinearMap.ext
  intro X
  exact homogeneousOperator_sq_zero nilpotent_quasiIdempotent X

theorem exceptional_horizonOperator_nonzero :
    horizonOperator nilpotentGenerator (0 : ℝ) ≠ 0 := by
  intro h
  apply exceptional_operator_on_diagonal_ne_zero
  have hh := congrArg
    (fun f : horizon nilpotentGenerator (0 : ℝ) →ₗ[ℝ] horizon nilpotentGenerator (0 : ℝ) =>
      (f ⟨splitGrading, exceptional_mem_horizon⟩ : Matrix2)) h
  simpa using hh

theorem exceptional_horizonOperator_square_zero :
    (horizonOperator nilpotentGenerator (0 : ℝ)).comp
      (horizonOperator nilpotentGenerator (0 : ℝ)) = 0 := by
  simpa using horizonOperator_sq nilpotent_quasiIdempotent

theorem exceptional_diagonal_not_sandwich (S : Matrix2) :
    splitGrading ≠ nilpotentGenerator * S * nilpotentGenerator := by
  intro h
  have h00 := congrArg (fun X : Matrix2 => X 0 0) h
  norm_num [nilpotentGenerator, offDiagonal, splitGrading, Matrix.mul_apply,
    Fin.sum_univ_two] at h00

theorem exceptional_sandwich_mem_horizon (S : Matrix2) :
    nilpotentGenerator * S * nilpotentGenerator ∈ horizon nilpotentGenerator (0 : ℝ) := by
  have h := (horizon nilpotentGenerator (0 : ℝ)).neg_mem
    (upper_corner_mem_horizon nilpotent_quasiIdempotent S)
  simpa [homogeneousComplement] using h

/-- The exceptional horizon strictly contains the sandwich image. -/
theorem exceptional_horizon_strictness :
    Set.range (fun S : Matrix2 => nilpotentGenerator * S * nilpotentGenerator) ⊂
      (horizon nilpotentGenerator (0 : ℝ) : Set Matrix2) := by
  rw [Set.ssubset_def]
  constructor
  · rintro X ⟨S, rfl⟩
    exact exceptional_sandwich_mem_horizon S
  · intro h
    rcases h exceptional_mem_horizon with ⟨S, hS⟩
    exact exceptional_diagonal_not_sandwich S hS.symm

theorem exceptional_upperEntry_commutator :
    commutatorPair upperEntryReadout splitGrading nilpotentGenerator = 2 := by
  norm_num [commutatorPair_apply, upperEntryReadout_apply, splitGrading,
    nilpotentGenerator, offDiagonal, Matrix.mul_apply, Fin.sum_univ_two]

theorem exceptional_upperEntry_second_fundamental_zero :
    twistedJordanPair upperEntryReadout (homogeneousGrading nilpotentGenerator (0 : ℝ))
      (homogeneousOperator nilpotentGenerator (0 : ℝ) splitGrading) nilpotentGenerator = 0 := by
  simpa using homogeneous_twistedJordanPair_left upperEntryReadout
    nilpotent_quasiIdempotent (X := splitGrading) nilpotentGenerator_mem_horizon

/-- The missing `lam²` factor cannot be dropped even on actual horizon elements. -/
theorem exceptional_unscaled_second_compatibility_fails :
    twistedJordanPair upperEntryReadout (homogeneousGrading nilpotentGenerator (0 : ℝ))
        (homogeneousOperator nilpotentGenerator (0 : ℝ) splitGrading) nilpotentGenerator ≠
      commutatorPair upperEntryReadout splitGrading nilpotentGenerator := by
  rw [exceptional_upperEntry_second_fundamental_zero, exceptional_upperEntry_commutator]
  norm_num

/-- A noncyclic observable does not supply energy conservation for Lax transport. -/
theorem population_lax_energy_counterexample (p q : ℝ) :
    populationReadout p q
      (offDiagonal 1 1 * (offDiagonal 1 1 * projection - projection * offDiagonal 1 1)) =
      p - q := by
  norm_num [populationReadout_apply, offDiagonal, projection, Matrix.mul_apply,
    Fin.sum_univ_two]
  ring

theorem population_lax_energy_rate_nonzero {p q : ℝ} (hpq : p ≠ q) :
    populationReadout p q
      (offDiagonal 1 1 * (offDiagonal 1 1 * projection - projection * offDiagonal 1 1)) ≠ 0 := by
  rw [population_lax_energy_counterexample]
  exact sub_ne_zero.mpr hpq

end InfoGeometry.Algebraic.HomogeneousQuasiPeirce.Examples

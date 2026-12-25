/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.HomogeneousQuasiPeirce
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Real two-by-two witnesses for homogeneous Peirce geometry

These are computations in the full native matrix algebra `Matrix (Fin 2) (Fin 2) ℝ`.
The examples distinguish arbitrary additive readouts from cyclic traces, exhibit
the nonzero square-zero horizon operator at the exceptional parameter, and show
why the homogeneous scaling and reversible energy hypotheses are required.

This file is newly reconstructed source; it requires fresh native validation.
-/

noncomputable section

namespace InfoGeometry.Algebraic.HomogeneousQuasiPeirce.Examples

open InfoGeometry.OperatorAlgebra.PeirceSpine

abbrev Matrix2 := Matrix (Fin 2) (Fin 2) ℝ

def projection : Matrix2 := !![1, 0; 0, 0]

def splitGrading : Matrix2 := !![1, 0; 0, -1]

def offDiagonal (a b : ℝ) : Matrix2 := !![0, a; b, 0]

def nilpotentGenerator : Matrix2 := offDiagonal 1 0

/-- A polynomial quasi-idempotent family, regular also at the zero parameter. -/
def quasiIdempotentFamily (lam : ℝ) : Matrix2 := !![lam, 1; 0, 0]

/-- An additive diagonal population readout; it need not be cyclic. -/
def populationReadout (p q : ℝ) : Matrix2 →+ ℝ where
  toFun X := p * X 0 0 + q * X 1 1
  map_zero' := by simp
  map_add' := by
    intro X Y
    change p * (X 0 0 + Y 0 0) + q * (X 1 1 + Y 1 1) =
      (p * X 0 0 + q * X 1 1) + (p * Y 0 0 + q * Y 1 1)
    simp only [mul_add]
    abel

def upperEntryReadout : Matrix2 →+ ℝ where
  toFun X := X 0 1
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem populationReadout_apply (p q : ℝ) (X : Matrix2) :
    populationReadout p q X = p * X 0 0 + q * X 1 1 := rfl

@[simp] theorem upperEntryReadout_apply (X : Matrix2) : upperEntryReadout X = X 0 1 := rfl

theorem projection_quasiIdempotent : QuasiIdempotent (1 : ℝ) projection := by
  change projection * projection = (1 : ℝ) • projection
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [projection, Matrix.mul_apply, Fin.sum_univ_two]

theorem projection_grading : homogeneousGrading (1 : ℝ) projection = splitGrading := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [homogeneousGrading, projection, splitGrading]

theorem offDiagonal_mem_horizon (a b : ℝ) :
    offDiagonal a b ∈ horizon (1 : ℝ) projection := by
  rw [mem_horizon_iff, projection_grading]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [anticomm, splitGrading, offDiagonal]

theorem population_jordanPair (p q a b c d : ℝ) :
    jordanPair (populationReadout p q) (offDiagonal a b) (offDiagonal c d) =
      (p + q) * (a * d + b * c) := by
  simp [jordanPair_apply, anticomm, populationReadout, offDiagonal]
  ring

theorem population_twistedCommutatorPair (p q a b c d : ℝ) :
    twistedCommutatorPair (populationReadout p q) splitGrading
      (offDiagonal a b) (offDiagonal c d) = (p + q) * (a * d - b * c) := by
  simp [twistedCommutatorPair_apply, InfoGeometry.OperatorAlgebra.PeirceSpine.comm,
    populationReadout, offDiagonal, splitGrading]
  ring

theorem population_twistedJordanPair (p q a b c d : ℝ) :
    twistedJordanPair (populationReadout p q) splitGrading
      (offDiagonal a b) (offDiagonal c d) = (p - q) * (a * d + b * c) := by
  simp [twistedJordanPair_apply, anticomm, populationReadout, offDiagonal, splitGrading]
  ring

theorem population_commutatorPair (p q a b c d : ℝ) :
    commutatorPair (populationReadout p q) (offDiagonal a b) (offDiagonal c d) =
      (p - q) * (a * d - b * c) := by
  simp [commutatorPair_apply, InfoGeometry.OperatorAlgebra.PeirceSpine.comm,
    populationReadout, offDiagonal]
  ring

theorem offDiagonal_matrix_units_noncommute :
    offDiagonal 1 0 * offDiagonal 0 1 ≠ offDiagonal 0 1 * offDiagonal 1 0 := by
  intro h
  have h00 := congrArg (fun X : Matrix2 => X 0 0) h
  norm_num [offDiagonal, Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem matrix2_noncommutative :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ, X * Y ≠ Y * X :=
  ⟨offDiagonal 1 0, offDiagonal 0 1, offDiagonal_matrix_units_noncommute⟩

theorem populationReadout_not_cyclic {p q : ℝ} (hpq : p ≠ q) :
    ¬∀ X Y : Matrix2, populationReadout p q (X * Y) = populationReadout p q (Y * X) := by
  intro h
  have hunit := h (offDiagonal 1 0) (offDiagonal 0 1)
  apply hpq
  simpa [populationReadout, offDiagonal, Matrix.mul_apply, Fin.sum_univ_two] using hunit

/-- A single pair of opposite matrix units detects both odd observable readouts. -/
theorem population_odd_pair_nonzero {p q : ℝ} (hpq : p ≠ q) :
    twistedJordanPair (populationReadout p q) splitGrading
      (offDiagonal 1 0) (offDiagonal 0 1) ≠ 0 ∧
    commutatorPair (populationReadout p q) (offDiagonal 1 0) (offDiagonal 0 1) ≠ 0 := by
  constructor
  · simpa only [population_twistedJordanPair, mul_one, zero_mul, add_zero] using
      (sub_ne_zero.mpr hpq)
  · simpa only [population_commutatorPair, mul_one, zero_mul, sub_zero] using
      (sub_ne_zero.mpr hpq)

theorem quasiIdempotentFamily_quasiIdempotent (lam : ℝ) :
    QuasiIdempotent lam (quasiIdempotentFamily lam) := by
  change quasiIdempotentFamily lam * quasiIdempotentFamily lam = lam • quasiIdempotentFamily lam
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quasiIdempotentFamily, Matrix.mul_apply, Fin.sum_univ_two]

theorem quasiIdempotentFamily_zero : quasiIdempotentFamily 0 = nilpotentGenerator := rfl

theorem nilpotent_quasiIdempotent : QuasiIdempotent (0 : ℝ) nilpotentGenerator := by
  simpa only [quasiIdempotentFamily_zero] using quasiIdempotentFamily_quasiIdempotent 0

theorem exceptional_grading :
    homogeneousGrading (0 : ℝ) nilpotentGenerator = (2 : ℝ) • nilpotentGenerator := by
  simp [homogeneousGrading, two_smul]

theorem exceptional_mem_horizon :
    splitGrading ∈ horizon (0 : ℝ) nilpotentGenerator := by
  rw [mem_horizon_iff, exceptional_grading]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [anticomm, splitGrading, nilpotentGenerator, offDiagonal,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem nilpotentGenerator_mem_horizon :
    nilpotentGenerator ∈ horizon (0 : ℝ) nilpotentGenerator := by
  rw [mem_horizon_iff, exceptional_grading]
  have hE : nilpotentGenerator * nilpotentGenerator = 0 := by
    simpa only [QuasiIdempotent, zero_smul] using nilpotent_quasiIdempotent
  simp only [anticomm, smul_mul_assoc, mul_smul_comm, hE, smul_zero, add_zero]

theorem exceptional_operator_on_diagonal :
    homogeneousOperator (0 : ℝ) nilpotentGenerator splitGrading =
      (-2 : ℝ) • nilpotentGenerator := by
  rw [homogeneousOperator_apply, exceptional_grading]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nilpotentGenerator, offDiagonal, splitGrading,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem exceptional_operator_on_diagonal_ne_zero :
    homogeneousOperator (0 : ℝ) nilpotentGenerator splitGrading ≠ 0 := by
  rw [exceptional_operator_on_diagonal]
  intro h
  have h01 := congrArg (fun X : Matrix2 => X 0 1) h
  norm_num [nilpotentGenerator, offDiagonal] at h01

theorem exceptional_operator_ne_zero :
    homogeneousOperator (0 : ℝ) nilpotentGenerator ≠ 0 := by
  intro h
  apply exceptional_operator_on_diagonal_ne_zero
  have hx := congrArg (fun F : Matrix2 →ₗ[ℝ] Matrix2 => F splitGrading) h
  simpa using hx

theorem exceptional_operator_square_zero :
    homogeneousOperator (0 : ℝ) nilpotentGenerator ∘ₗ
      homogeneousOperator (0 : ℝ) nilpotentGenerator = 0 :=
  homogeneousOperator_sq_zero nilpotent_quasiIdempotent

theorem exceptional_horizonOperator_nonzero :
    horizonOperator (0 : ℝ) nilpotentGenerator ≠ 0 := by
  intro h
  let d : horizon (0 : ℝ) nilpotentGenerator := ⟨splitGrading, exceptional_mem_horizon⟩
  have hx := congrArg
    (fun F : horizon (0 : ℝ) nilpotentGenerator →ₗ[ℝ] horizon (0 : ℝ) nilpotentGenerator =>
      ((F d : horizon (0 : ℝ) nilpotentGenerator) : Matrix2)) h
  apply exceptional_operator_on_diagonal_ne_zero
  change homogeneousOperator (0 : ℝ) nilpotentGenerator splitGrading = 0 at hx
  exact hx

theorem exceptional_horizonOperator_square_zero :
    horizonOperator (0 : ℝ) nilpotentGenerator ∘ₗ
      horizonOperator (0 : ℝ) nilpotentGenerator = 0 := by
  simpa using horizonOperator_sq nilpotent_quasiIdempotent

theorem exceptional_sandwich_mem_horizon (S : Matrix2) :
    nilpotentGenerator * S * nilpotentGenerator ∈ horizon (0 : ℝ) nilpotentGenerator := by
  simpa only [homogeneousComplement, zero_smul, zero_sub, mul_neg, neg_neg] using
    (horizon (0 : ℝ) nilpotentGenerator).neg_mem
      (upper_corner_mem_horizon nilpotent_quasiIdempotent S)

theorem exceptional_diagonal_not_sandwich (S : Matrix2) :
    splitGrading ≠ nilpotentGenerator * S * nilpotentGenerator := by
  intro h
  have h00 := congrArg (fun X : Matrix2 => X 0 0) h
  norm_num [splitGrading, nilpotentGenerator, offDiagonal, Matrix.mul_apply,
    Fin.sum_univ_two] at h00

/-- At the zero parameter the sandwich image does not exhaust the horizon. -/
theorem exceptional_horizon_strictness :
    (∀ S : Matrix2, nilpotentGenerator * S * nilpotentGenerator ∈
      horizon (0 : ℝ) nilpotentGenerator) ∧
    splitGrading ∈ horizon (0 : ℝ) nilpotentGenerator ∧
    ¬∃ S : Matrix2, splitGrading = nilpotentGenerator * S * nilpotentGenerator := by
  refine ⟨exceptional_sandwich_mem_horizon, exceptional_mem_horizon, ?_⟩
  rintro ⟨S, hS⟩
  exact exceptional_diagonal_not_sandwich S hS

/-- The sandwich range is a strict subset of the exceptional horizon. -/
theorem exceptional_horizon_range_strictSubset :
    Set.range (fun S : Matrix2 => nilpotentGenerator * S * nilpotentGenerator) ⊂
      (horizon (0 : ℝ) nilpotentGenerator : Set Matrix2) := by
  rw [Set.ssubset_def]
  constructor
  · rintro X ⟨S, rfl⟩
    exact exceptional_sandwich_mem_horizon S
  · intro h
    obtain ⟨S, hS⟩ := h exceptional_mem_horizon
    exact exceptional_diagonal_not_sandwich S hS.symm

theorem exceptional_upperEntry_commutator :
    commutatorPair upperEntryReadout splitGrading nilpotentGenerator = 2 := by
  rw [commutatorPair_apply, upperEntryReadout_apply]
  norm_num [InfoGeometry.OperatorAlgebra.PeirceSpine.comm, splitGrading,
    nilpotentGenerator, offDiagonal, Matrix.mul_apply, Fin.sum_univ_two]

theorem exceptional_upperEntry_second_fundamental_zero :
    twistedJordanPair upperEntryReadout (homogeneousGrading (0 : ℝ) nilpotentGenerator)
      (homogeneousOperator (0 : ℝ) nilpotentGenerator splitGrading) nilpotentGenerator = 0 := by
  have h := homogeneous_twistedJordanPair_left upperEntryReadout nilpotent_quasiIdempotent
    (X := splitGrading) nilpotentGenerator_mem_horizon
  simpa using h

/-- The unscaled second compatibility law fails on actual horizon elements. -/
theorem exceptional_unscaled_second_compatibility_fails :
    twistedJordanPair upperEntryReadout (homogeneousGrading (0 : ℝ) nilpotentGenerator)
      (homogeneousOperator (0 : ℝ) nilpotentGenerator splitGrading) nilpotentGenerator ≠
      commutatorPair upperEntryReadout splitGrading nilpotentGenerator := by
  rw [exceptional_upperEntry_second_fundamental_zero, exceptional_upperEntry_commutator]
  norm_num

/-- A general additive readout need not annihilate the candidate Lax energy rate. -/
theorem population_lax_energy_counterexample (p q : ℝ) :
    populationReadout p q
      (offDiagonal 1 1 * InfoGeometry.OperatorAlgebra.PeirceSpine.comm (offDiagonal 1 1) projection) = p - q := by
  norm_num [populationReadout, offDiagonal, InfoGeometry.OperatorAlgebra.PeirceSpine.comm, projection, Matrix.mul_apply,
    Fin.sum_univ_two]
  ring

theorem population_lax_energy_rate_nonzero {p q : ℝ} (hpq : p ≠ q) :
    populationReadout p q
      (offDiagonal 1 1 * InfoGeometry.OperatorAlgebra.PeirceSpine.comm (offDiagonal 1 1) projection) ≠ 0 := by
  rw [population_lax_energy_counterexample]
  exact sub_ne_zero.mpr hpq

end InfoGeometry.Algebraic.HomogeneousQuasiPeirce.Examples

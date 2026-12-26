/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil
import InfoGeometry.Canonical.ProjectorChernWeilBianchi
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

noncomputable section
namespace InfoGeometry.Physics.SpectralJetRankWallExample

open InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil
open InfoGeometry.Canonical.ProjectorChernWeilBianchi
open Matrix

abbrev M := Matrix (Fin 5) (Fin 5) ℝ

def N : M := !![0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]
def N2 : M := !![0, 0, 1, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]
def E20 : M := !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]
def E21 : M := !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]
def E22 : M := !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]

/-- Correct parameterization: at zero this is `E22`, not `E20`. -/
def W (t : ℝ) : M := t • E20 + E22

theorem N_sq : N ^ 2 = N2 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [N, N2, Matrix.mul_apply, Fin.sum_univ_succ]

theorem N_cube : N ^ 3 = 0 := by
  rw [pow_succ, N_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [N, N2, Matrix.mul_apply, Fin.sum_univ_succ]

theorem W_mul_N (t : ℝ) : W t * N = t • E21 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [W, N, E20, E21, E22, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
      Fin.sum_univ_succ]

theorem W_mul_N_sq (t : ℝ) : W t * N ^ 2 = t • E22 := by
  rw [N_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [W, N2, E20, E22, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
      Fin.sum_univ_succ]

theorem seed_nonzero (t : ℝ) : W t ≠ 0 := by
  intro h
  have he := congrArg (fun X : M => X 2 2) h
  norm_num [W, E20, E22, Matrix.add_apply, Matrix.smul_apply] at he

theorem second_nonzero (t : ℝ) (ht : t ≠ 0) : W t * N ^ 2 ≠ 0 := by
  intro h
  rw [W_mul_N_sq] at h
  have he := congrArg (fun X : M => X 2 2) h
  exact ht (by simpa [E22, Matrix.smul_apply] using he)

theorem exact_at_zero : ExactOrder (W 0) N 1 := by
  constructor
  · rw [pow_one, W_mul_N, zero_smul]
  · intro j hj
    have h : j = 0 := by omega
    subst j
    rw [pow_zero, mul_one]
    exact seed_nonzero 0

theorem exact_away (t : ℝ) (ht : t ≠ 0) : ExactOrder (W t) N 3 := by
  constructor
  · rw [N_cube, mul_zero]
  · intro j hj hz
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show j ≤ 2 by omega)
    apply second_nonzero t ht
    rw [hd, pow_add, ← mul_assoc, hz, zero_mul]

def wallFamily : SpectralJetFamily ℝ M where
  W := W
  N := fun _ => N
  k := 3
  nilpotent := fun _ => N_cube

theorem wall_length_zero : wallFamily.length 0 = 1 :=
  exactOrder_unique _ _ (wallFamily.length_exact 0) exact_at_zero

theorem wall_length_nonzero (t : ℝ) (ht : t ≠ 0) : wallFamily.length t = 3 :=
  exactOrder_unique _ _ (wallFamily.length_exact t) (exact_away t ht)

theorem wall_length (t : ℝ) : wallFamily.length t = if t = 0 then 1 else 3 := by
  by_cases h : t = 0
  · subst t
    simp [wall_length_zero]
  · simp [h, wall_length_nonzero t h]

theorem wall_rank (t : ℝ) :
    Module.finrank ℝ (LinearMap.range (synthesis (K := ℝ) (W t) N)) =
      if t = 0 then 1 else 3 := by
  rw [← wall_length]
  exact cyclicRange_finrank _ _ _ (wallFamily.length_exact t)

/-- The jump by two preserves the binary anomaly factor. -/
theorem parity_does_not_jump (t : ℝ) : wallFamily.length t % 2 = 1 := by
  rw [wall_length]
  split <;> norm_num

/-- On either fixed-rank component a constant projector has identically
zero curvature. Rank alone is not a characteristic-number jump theorem. -/
theorem constant_projector_curvature_zero (P : M) :
    curvature P 0 0 = 0 := by
  simp [curvature, InfoGeometry.Canonical.ProjectorChernWeilBianchi.comm]

/-- Closed `5 × 5` real matrix non-commutativity witness (`N * E20 ≠ E20 * N`). -/
theorem matrix_noncomm_witness : N * E20 ≠ E20 * N := by
  intro h
  have h10 := congr_fun (congr_fun h 1) 0
  norm_num [N, E20, Matrix.mul_apply, Fin.sum_univ_succ] at h10

end InfoGeometry.Physics.SpectralJetRankWallExample

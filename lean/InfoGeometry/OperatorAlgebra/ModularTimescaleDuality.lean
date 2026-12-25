/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

namespace InfoGeometry.OperatorAlgebra.ModularTimescaleDuality

/-!
# Modular Timescale T-Duality (`exp(-τ K) ↔ exp(+τ K)` & Rational Cayley Inversion)

Formalizes the Tomita–Takesaki modular timescale inversion `τ ↔ -τ`:
1. `modular_exp_neg_mul_pos` / `modular_exp_pos_mul_neg`: two-sided operator inverses
   `exp((-τ) • K) * exp(τ • K) = 1` over `[NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]`.
2. `modular_conj_inverts_flow`: Tomita–Krein conjugation `J * exp((-τ) • K) * J = exp(τ • K)`
   whenever `J * J = 1` and `J * K * J = -K`.
3. `cayley_rational_neg_inv`: pure ring-theoretic rational Cayley round-trip
   `C(G) * C(-G) = 1 ∧ C(-G) * C(G) = 1` over `[Ring B]`.
4. `dikin_gap_flip_invariant`: Dikin entropy gap `1 - B^2` is invariant under `B ↦ -B`.
5. Non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℤ`.
-/

section ExponentialModularInversion

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- **Modular Timescale Inversion (`exp(-τ K) * exp(+τ K) = 1`):**
Forward modular evolution `exp(-τ • K)` and T-dual backward modular evolution
`exp(τ • K)` are exact two-sided operator inverses. -/
theorem modular_exp_neg_mul_pos (K : A) (τ : ℝ) :
    NormedSpace.exp ((-τ) • K) * NormedSpace.exp (τ • K) = 1 := by
  have hcomm : Commute ((-τ) • K) (τ • K) := (Commute.refl K).smul_left (-τ) |>.smul_right τ
  rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero]

/-- Right-to-left modular timescale inversion `exp(+τ K) * exp(-τ K) = 1`. -/
theorem modular_exp_pos_mul_neg (K : A) (τ : ℝ) :
    NormedSpace.exp (τ • K) * NormedSpace.exp ((-τ) • K) = 1 := by
  have hcomm : Commute (τ • K) ((-τ) • K) := (Commute.refl K).smul_left τ |>.smul_right (-τ)
  rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]

/-- **Tomita–Krein Modular Conjugation Intertwining (`J * exp(-τ K) * J = exp(+τ K)`):**
If an involution `J` (`J * J = 1`) anti-commutes with the modular Hamiltonian
(`J * K * J = -K`), then conjugation by `J` inverts `exp(-τ • K)` into `exp(τ • K)`. -/
theorem modular_conj_inverts_flow (J K : A) (τ : ℝ)
    (hJ_sq : J * J = 1) (hJK : J * K * J = -K) :
    J * NormedSpace.exp ((-τ) • K) * J = NormedSpace.exp (τ • K) := by
  let u : Aˣ := ⟨J, J, hJ_sq, hJ_sq⟩
  have hu : (u : A) = J := rfl
  have hu_inv : (↑u⁻¹ : A) = J := rfl
  have hconj := NormedSpace.exp_units_conj u ((-τ) • K)
  rw [hu, hu_inv] at hconj
  rw [← hconj]
  congr 1
  rw [Algebra.smul_def, Algebra.smul_def]
  calc
    J * (algebraMap ℝ A (-τ) * K) * J
        = (J * algebraMap ℝ A (-τ)) * K * J := by noncomm_ring
    _ = (algebraMap ℝ A (-τ) * J) * K * J := by rw [Algebra.commutes (-τ) J]
    _ = algebraMap ℝ A (-τ) * (J * K * J) := by noncomm_ring
    _ = algebraMap ℝ A (-τ) * (-K) := by rw [hJK]
    _ = algebraMap ℝ A τ * K := by rw [map_neg]; noncomm_ring

end ExponentialModularInversion

section RationalCayleyInversion

variable {B : Type*} [Ring B]

/-- **Rational Cayley T-Duality Inverse:**
The rational Cayley step `C(G) = (1 - G) * (1 + G)⁻¹` has exact two-sided inverse
`C(-G) = (1 + G) * (1 - G)⁻¹` in any associative ring `[Ring B]`. -/
theorem cayley_rational_neg_inv (G P_inv M_inv : B)
    (hP_L : P_inv * (1 + G) = 1) (hP_R : (1 + G) * P_inv = 1)
    (hM_L : M_inv * (1 - G) = 1) (hM_R : (1 - G) * M_inv = 1) :
    let C_pos := (1 - G) * P_inv
    let C_neg := (1 + G) * M_inv
    C_pos * C_neg = 1 ∧ C_neg * C_pos = 1 := by
  intro C_pos C_neg
  have h_comm_PM : (1 - G) * P_inv = P_inv * (1 - G) := by
    calc (1 - G) * P_inv = (P_inv * (1 + G)) * ((1 - G) * P_inv) := by rw [hP_L, one_mul]
      _ = P_inv * ((1 - G) * ((1 + G) * P_inv)) := by noncomm_ring
      _ = P_inv * (1 - G) := by rw [hP_R, mul_one]
  have h_comm_MP : (1 + G) * M_inv = M_inv * (1 + G) := by
    calc (1 + G) * M_inv = (M_inv * (1 - G)) * ((1 + G) * M_inv) := by rw [hM_L, one_mul]
      _ = M_inv * ((1 + G) * ((1 - G) * M_inv)) := by noncomm_ring
      _ = M_inv * (1 + G) := by rw [hM_R, mul_one]
  refine ⟨?_, ?_⟩
  · dsimp [C_pos, C_neg]
    rw [h_comm_PM]
    calc P_inv * (1 - G) * ((1 + G) * M_inv)
        = P_inv * ((1 - G) * (1 + G)) * M_inv := by noncomm_ring
      _ = P_inv * ((1 + G) * (1 - G)) * M_inv := by
          have : (1 - G) * (1 + G) = (1 + G) * (1 - G) := by noncomm_ring
          rw [this]
      _ = (P_inv * (1 + G)) * ((1 - G) * M_inv) := by noncomm_ring
      _ = 1 * 1 := by rw [hP_L, hM_R]
      _ = 1 := mul_one 1
  · dsimp [C_pos, C_neg]
    rw [h_comm_MP]
    calc M_inv * (1 + G) * ((1 - G) * P_inv)
        = M_inv * ((1 + G) * (1 - G)) * P_inv := by noncomm_ring
      _ = M_inv * ((1 - G) * (1 + G)) * P_inv := by
          have : (1 + G) * (1 - G) = (1 - G) * (1 + G) := by noncomm_ring
          rw [this]
      _ = (M_inv * (1 - G)) * ((1 + G) * P_inv) := by noncomm_ring
      _ = 1 * 1 := by rw [hM_L, hP_R]
      _ = 1 := mul_one 1

/-- Dikin entropy gap `1 - B^2` is invariant under Tomita–Krein sign flip `B ↦ -B`. -/
theorem dikin_gap_flip_invariant (B_obs : B) :
    1 - (-B_obs) * (-B_obs) = 1 - B_obs * B_obs := by
  noncomm_ring

end RationalCayleyInversion

section NonCommutativityWitness

def matZ_tomita : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]
def matX_tomita : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

/-- Non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℤ`: `σ_z * σ_x ≠ σ_x * σ_z`. -/
theorem mat2_tomita_noncomm_witness :
    matZ_tomita * matX_tomita ≠ matX_tomita * matZ_tomita := by
  intro h
  have h01 := congrArg (fun m => m 0 1) h
  norm_num [matZ_tomita, matX_tomita, Matrix.mul_apply, Fin.sum_univ_two] at h01

end NonCommutativityWitness

end InfoGeometry.OperatorAlgebra.ModularTimescaleDuality

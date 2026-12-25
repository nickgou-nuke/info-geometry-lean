/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

namespace InfoGeometry.Nuclear.FeshbachSchurBruhatHorizon

open scoped BigOperators Matrix

/-!
# Exact Formalization: Feshbach `P + Q = 1` Effective Hamiltonian = Schur Complement / Bruhat Horizon
1. **Feshbach Effective Hamiltonian (`feshbachHeff`)**:
   `H_eff(E) = H_QQ - H_QP * (H_PP - E • 1)⁻¹ * H_PQ`.
2. **Exact Bruhat-Horizon Determinant Factorization (`feshbach_bruhat_det_factorization`)**:
   `det(H_full - E • 1) = det(H_PP - E • 1) * det(H_eff(E) - E • 1)`,
   showing that scattering thresholds `det(H_PP - E • 1) = 0` are literal Bruhat horizons.
3. **Weinstein–Aronszajn Bound–Continuum Duality (`feshbach_weinstein_aronszajn_duality`)**:
   `det(1 + (H_QP * G_PP) * H_PQ) = det(1 + H_PQ * (H_QP * G_PP))`.
4. **Hermitian Shift + Dicke Superradiance Width Splitting (`feshbach_hermitian_splitting`)**:
   Decomposing `G_PP = G_re - i • G_im` yields `H_eff = H_shift - i • H_width` with both
   `H_shift` and `H_width` Hermitian, and `Γ = Vᵀ * D * V` positive semidefinite for `D ≥ 0`.
-/

section FeshbachSchurAlgebra

variable {q p α : Type*} [Fintype q] [Fintype p] [DecidableEq q] [DecidableEq p]

/-- Feshbach `Q`-space effective Hamiltonian `H_eff = H_QQ - H_QP * G_PP * H_PQ`. -/
def feshbachHeff [CommRing α]
    (H_QQ : Matrix q q α) (H_QP : Matrix q p α) (H_PQ : Matrix p q α)
    (G_PP : Matrix p p α) : Matrix q q α :=
  H_QQ - H_QP * G_PP * H_PQ

/-- **Bruhat-Horizon Determinant Factorization**:
`det(H_full - E • 1) = det(H_PP - E • 1) * det(H_eff(E) - E • 1)`. -/
theorem feshbach_bruhat_det_factorization [CommRing α]
    (H_QQ : Matrix q q α) (H_QP : Matrix q p α) (H_PQ : Matrix p q α)
    (H_PP : Matrix p p α) (E : α)
    [Invertible (H_PP - E • (1 : Matrix p p α))] :
    (Matrix.fromBlocks (H_QQ - E • (1 : Matrix q q α)) H_QP H_PQ
      (H_PP - E • (1 : Matrix p p α))).det =
      (H_PP - E • (1 : Matrix p p α)).det *
        (feshbachHeff H_QQ H_QP H_PQ ⅟(H_PP - E • (1 : Matrix p p α)) -
          E • (1 : Matrix q q α)).det := by
  rw [Matrix.det_fromBlocks₂₂]
  unfold feshbachHeff
  rw [sub_right_comm]

/-- **Weinstein–Aronszajn Bound–Continuum Duality**:
Determinant of the `Q`-space doorway resolvent equals the `P`-space channel determinant. -/
theorem feshbach_weinstein_aronszajn_duality [CommRing α]
    (H_QP : Matrix q p α) (H_PQ : Matrix p q α) (G_PP : Matrix p p α) :
    (1 + (H_QP * G_PP) * H_PQ).det = (1 + H_PQ * (H_QP * G_PP)).det :=
  Matrix.det_one_add_mul_comm (H_QP * G_PP) H_PQ

end FeshbachSchurAlgebra

section HermitianSplittingAndDickePSD

variable {q p : Type*} [Fintype q] [Fintype p] [DecidableEq q] [DecidableEq p]

/-- **Hermitian Shift + Anti-Hermitian Width Splitting**:
If `H_QQ`, `G_re`, `G_im` are Hermitian and `H_PQ = H_QPᴴ`, then both
`H_shift = H_QQ - H_QP * G_re * H_QPᴴ` and `H_width = H_QP * G_im * H_QPᴴ` are Hermitian. -/
theorem feshbach_hermitian_splitting
    (H_QQ : Matrix q q ℂ) (H_QP : Matrix q p ℂ)
    (G_re G_im : Matrix p p ℂ)
    (hQQ : H_QQᴴ = H_QQ) (hGre : G_reᴴ = G_re) (hGim : G_imᴴ = G_im) :
    (H_QQ - H_QP * G_re * H_QPᴴ)ᴴ = H_QQ - H_QP * G_re * H_QPᴴ ∧
    (H_QP * G_im * H_QPᴴ)ᴴ = H_QP * G_im * H_QPᴴ := by
  refine ⟨?_, ?_⟩
  · simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hQQ, hGre, Matrix.mul_assoc]
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hGim, Matrix.mul_assoc]

/-- **Dicke Superradiance Width Positivity**:
Any continuum width matrix `Γ = Vᵀ * D * V` built from `gradeP1`/`gradeP2` spectroscopic
couplings `V` and non-negative channel penetrabilities `D k ≥ 0` is positive semidefinite. -/
theorem feshbach_dicke_width_psd
    (V : Matrix p q ℝ) (D : p → ℝ) (hD : ∀ k, 0 ≤ D k) (x : q → ℝ) :
    0 ≤ dotProduct x ((Vᵀ * Matrix.diagonal D * V).mulVec x) := by
  have h1 : dotProduct x ((Vᵀ * Matrix.diagonal D * V).mulVec x) =
      ∑ k : p, D k * (V.mulVec x k) ^ 2 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
    unfold dotProduct
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_diagonal, sq, mul_left_comm]
  rw [h1]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hD k) (sq_nonneg _)

end HermitianSplittingAndDickePSD

section MatrixWitness

theorem feshbach_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

end MatrixWitness

end InfoGeometry.Nuclear.FeshbachSchurBruhatHorizon

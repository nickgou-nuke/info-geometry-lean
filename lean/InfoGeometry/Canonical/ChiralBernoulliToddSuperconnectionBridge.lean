/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.ChiralHodgeDiracDrazinBridge
import InfoGeometry.Canonical.LivsicWignerSmithGramBridge
import InfoGeometry.Modular.ModularBernoulliTodd
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace InfoGeometry.Canonical.ChiralBernoulliToddSuperconnectionBridge

open scoped BigOperators Matrix
open InfoGeometry.Canonical.ChiralHodgeDiracDrazinBridge
open InfoGeometry.Canonical.LivsicWignerSmithGramBridge
open InfoGeometry.Modular

noncomputable section

/-! ## 1. Chiral Parity Selection & Todd–Bernoulli Coincidence on Curvature Jets -/

/-- Any matrix `M` satisfying `Γ M = -M Γ` with `Γ² = 1` has vanishing trace `Tr(M) = 0`. -/
lemma trace_eq_zero_of_gamma_anticomm {n : Type*} [Fintype n] [DecidableEq n]
    {Γ M : Matrix n n ℝ} (hΓ : Γ * Γ = 1) (hanti : Γ * M = -(M * Γ)) :
    Matrix.trace M = 0 := by
  have htr : Matrix.trace M = -Matrix.trace M := by
    calc
      Matrix.trace M = Matrix.trace ((Γ * Γ) * M) := by rw [hΓ, one_mul]
      _ = Matrix.trace (Γ * (Γ * M)) := by rw [mul_assoc]
      _ = Matrix.trace (Γ * (-(M * Γ))) := by rw [hanti]
      _ = -Matrix.trace ((Γ * M) * Γ) := by rw [mul_neg, Matrix.trace_neg, mul_assoc]
      _ = -Matrix.trace (Γ * (Γ * M)) := by rw [Matrix.trace_mul_comm (Γ * M) Γ]
      _ = -Matrix.trace M := by rw [← mul_assoc, hΓ, one_mul]
  exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp htr)

lemma gamma_anticomm_pow_odd {R : Type*} [Ring R] {Γ N : R}
    (hanti : Γ * N = -(N * Γ)) (m : ℕ) :
    Γ * N ^ (2 * m + 1) = -(N ^ (2 * m + 1) * Γ) := by
  induction m with
  | zero => simpa using hanti
  | succ m ih =>
    have hexp : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    rw [hexp, pow_succ, pow_succ]
    calc
      Γ * ((N ^ (2 * m + 1) * N) * N)
          = ((Γ * N ^ (2 * m + 1)) * N) * N := by simp only [mul_assoc]
      _ = ((-(N ^ (2 * m + 1) * Γ)) * N) * N := by rw [ih]
      _ = -(N ^ (2 * m + 1) * (Γ * N) * N) := by simp only [neg_mul, mul_assoc]
      _ = -(N ^ (2 * m + 1) * (-(N * Γ)) * N) := by rw [hanti]
      _ = (N ^ (2 * m + 1) * N) * (Γ * N) := by
            simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = (N ^ (2 * m + 1) * N) * (-(N * Γ)) := by rw [hanti]
      _ = -(((N ^ (2 * m + 1) * N) * N) * Γ) := by
            simp only [mul_neg, mul_assoc]

/-- Odd-Jet Vanishing: for any chirally even curvature `Ω` (`Γ Ω = Ω Γ`), chirally even
    projector `Q` (`Γ Q = Q Γ`), and chirally odd radical `N` (`Γ N = -N Γ`),
    every odd chiral curvature moment vanishes: `Tr(Γ Ω N^{2m+1} Q) = 0`. -/
theorem odd_chiral_curvature_jet_zero {n : Type*} [Fintype n] [DecidableEq n]
    {Γ Ω N Q : Matrix n n ℝ} (hΓ : Γ * Γ = 1)
    (hΩ : Γ * Ω = Ω * Γ) (hN : Γ * N = -(N * Γ)) (hQ : Γ * Q = Q * Γ) (m : ℕ) :
    Matrix.trace (Γ * Ω * (N ^ (2 * m + 1) * Q)) = 0 := by
  refine trace_eq_zero_of_gamma_anticomm hΓ ?_
  have hpow := gamma_anticomm_pow_odd hN m
  calc
    Γ * (Γ * Ω * (N ^ (2 * m + 1) * Q))
        = (Γ * Γ) * (Ω * (N ^ (2 * m + 1) * Q)) := by simp only [mul_assoc]
    _ = Ω * (N ^ (2 * m + 1) * Q) := by rw [hΓ, one_mul]
    _ = Ω * ((N ^ (2 * m + 1) * Q) * 1) := by rw [mul_one]
    _ = Ω * ((N ^ (2 * m + 1) * Q) * (Γ * Γ)) := by rw [hΓ]
    _ = Ω * (N ^ (2 * m + 1) * (Q * Γ) * Γ) := by simp only [mul_assoc]
    _ = Ω * (N ^ (2 * m + 1) * (Γ * Q) * Γ) := by rw [hQ]
    _ = Ω * ((N ^ (2 * m + 1) * Γ) * (Q * Γ)) := by simp only [mul_assoc]
    _ = Ω * ((-(Γ * N ^ (2 * m + 1))) * (Q * Γ)) := by rw [hpow, neg_neg]
    _ = -(Ω * Γ * (N ^ (2 * m + 1) * Q) * Γ) := by
          simp only [mul_neg, neg_mul, mul_assoc]
    _ = -((Γ * Ω) * (N ^ (2 * m + 1) * Q) * Γ) := by rw [hΩ]
    _ = -((Γ * Ω * (N ^ (2 * m + 1) * Q)) * Γ) := by simp only [mul_assoc]

/-- Exact Todd–Bernoulli Chiral Curvature Coincidence:
    because `Td_{<k}(N) - dexp⁻¹_{<k}(N) = N` (`k ≥ 2`) and `Tr(Γ Ω N Q) = 0` by chiral parity,
    the chiral Todd and Bernoulli curvature supertraces coincide identically! -/
theorem chiral_todd_eq_bernoulli_curvature_jet {n : Type*} [Fintype n] [DecidableEq n]
    {Γ Ω N Q : Matrix n n ℝ} {k : ℕ} (hk : 2 ≤ k) (hΓ : Γ * Γ = 1)
    (hΩ : Γ * Ω = Ω * Γ) (hN : Γ * N = -(N * Γ)) (hQ : Γ * Q = Q * Γ) :
    Matrix.trace (Γ * Ω * (nilpotentTodd N k * Q)) =
      Matrix.trace (Γ * Ω * (nilpotentBernoulli N k * Q)) := by
  apply sub_eq_zero.mp
  have hdiff : nilpotentTodd N k - nilpotentBernoulli N k = N :=
    nilpotentTodd_sub_bernoulli N hk
  calc
    Matrix.trace (Γ * Ω * (nilpotentTodd N k * Q)) -
        Matrix.trace (Γ * Ω * (nilpotentBernoulli N k * Q))
        = Matrix.trace (Γ * Ω * ((nilpotentTodd N k - nilpotentBernoulli N k) * Q)) := by
            rw [← Matrix.trace_sub, ← mul_sub, ← sub_mul]
    _ = Matrix.trace (Γ * Ω * (N ^ (2 * 0 + 1) * Q)) := by
          rw [hdiff]; simp
    _ = 0 := odd_chiral_curvature_jet_zero hΓ hΩ hN hQ 0

/-! ## 2. Concrete `3 × 3` Nonsemisimple `k = 3` Chiral Witness (`Δ = E₃₁ ≠ 0`) -/

/-- Concrete `3 × 3` nonsemisimple chiral Hodge–Dirac triple of Drazin index `k = 3`:
    `d = E₂₁`, `δ = E₃₂`, `Γ = diag(1, -1, 1)`, `Δ = D² = E₃₁ ≠ 0`, `D³ = 0`. -/
def k3ChiralHodge : ChiralHodgeDiracDatum (Matrix (Fin 3) (Fin 3) ℝ) where
  d := !![0, 0, 0; 1, 0, 0; 0, 0, 0]
  δ := !![0, 0, 0; 0, 0, 0; 0, 1, 0]
  Γ := !![1, 0, 0; 0, -1, 0; 0, 0, 1]
  d_sq := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]
  delta_sq := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]
  gamma_sq := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]
  gamma_anticomm_d := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]
  gamma_anticomm_delta := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]

/-- Non-vacuity witness for `k = 3`: `D³ = 0`, `Δ = D² ≠ 0`, `Tr(Γ) = 1`,
    chirally even `Ω = E₁₃` kills `j = 1` (`Tr(Γ Ω D) = 0`) and preserves `j = 2` (`Tr(Γ Ω Δ) = 1`). -/
theorem k3_chiral_curvature_witness :
    let Ω : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 0; 0, 0, 0]
    k3ChiralHodge.dirac ^ 3 = 0 ∧
      k3ChiralHodge.laplacian ≠ 0 ∧
      Matrix.trace k3ChiralHodge.Γ = 1 ∧
      k3ChiralHodge.Γ * Ω = Ω * k3ChiralHodge.Γ ∧
      Matrix.trace (k3ChiralHodge.Γ * Ω * k3ChiralHodge.dirac) = 0 ∧
      Matrix.trace (k3ChiralHodge.Γ * Ω * k3ChiralHodge.laplacian) = 1 := by
  intro Ω
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [k3ChiralHodge, ChiralHodgeDiracDatum.dirac, pow_succ, Matrix.mul_apply,
        Fin.sum_univ_three]
  · intro h
    have hh := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 0) h
    norm_num [k3ChiralHodge, ChiralHodgeDiracDatum.laplacian, Matrix.mul_apply,
      Fin.sum_univ_three] at hh
  · norm_num [k3ChiralHodge, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [k3ChiralHodge, Ω, Matrix.mul_apply, Fin.sum_univ_three]
  · norm_num [k3ChiralHodge, Ω, ChiralHodgeDiracDatum.dirac, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_three]
  · norm_num [k3ChiralHodge, Ω, ChiralHodgeDiracDatum.laplacian, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_three]

theorem k3_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨k3ChiralHodge.d, k3ChiralHodge.δ, ?_⟩
  intro h
  have hh := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 0) h
  norm_num [k3ChiralHodge, Matrix.mul_apply, Fin.sum_univ_three] at hh

/-! ## 3. Supersymmetric Berezinian Scaling Law `Ber(zI - Δ) = z^{dim V⁺ - dim V⁻}` -/

/-- Supersymmetric Berezinian Scaling Law via Sylvester `P ↔ Q` reciprocity:
    for any off-diagonal chiral coupling `(δpm, dmp)` and `z ≠ 0`,
    `det(z I_+ - δpm dmp) * z^{dim V⁻} = det(z I_- - dmp δpm) * z^{dim V⁺}`. -/
theorem susy_berezinian_laplacian_scaling
    {𝕜 nP nQ : Type*} [Field 𝕜]
    [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    (δpm : Matrix nP nQ 𝕜) (dmp : Matrix nQ nP 𝕜) {z : 𝕜} (hz : z ≠ 0) :
    Matrix.det (z • (1 : Matrix nP nP 𝕜) - δpm * dmp) * z ^ Fintype.card nQ =
      Matrix.det (z • (1 : Matrix nQ nQ 𝕜) - dmp * δpm) * z ^ Fintype.card nP := by
  have hP :
      z • (1 : Matrix nP nP 𝕜) - δpm * dmp =
        (z • (1 : Matrix nP nP 𝕜)) * (1 - (z⁻¹ • δpm) * dmp) := by
    rw [mul_sub, mul_one, Matrix.smul_mul, one_mul, Matrix.smul_mul, smul_smul,
        mul_inv_cancel₀ hz, one_smul]
  have hQ :
      z • (1 : Matrix nQ nQ 𝕜) - dmp * δpm =
        (z • (1 : Matrix nQ nQ 𝕜)) * (1 - dmp * (z⁻¹ • δpm)) := by
    rw [mul_sub, mul_one, Matrix.smul_mul, one_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ hz, one_smul]
  have hsyl := sylvester_det_one_sub_mul_comm (z⁻¹ • δpm) dmp
  rw [hP, hQ, Matrix.det_mul, Matrix.det_mul, Matrix.det_smul, Matrix.det_smul,
      Matrix.det_one, mul_one, Matrix.det_one, mul_one, hsyl]
  ring

end

end InfoGeometry.Canonical.ChiralBernoulliToddSuperconnectionBridge

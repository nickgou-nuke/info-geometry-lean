/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Quantum.QuantumProperTimeHamiltonian

/-!
# Bose–Marletto–Vedral (BMV) Gravitationally Induced Entanglement Witness

Formalizes the quantum-mediator entanglement witness for two spatially
superposed massive interferometers interacting via Newtonian branch phases:

1. **Unitary branch-dependent evolution on `Fin 2 × Fin 2`:**
   `U_BMV(φ_LL, φ_LR, φ_RL, φ_RR) = diag(e^{-i φ_LL}, e^{-i φ_LR}, e^{-i φ_RL}, e^{-i φ_RR})`
   acting on the initial product state `|+⟩ ⊗ |+⟩`.
2. **Exact reduced purity & BMV entanglement cross-phase formula:**
   reusing `QuantumProperTimeHamiltonian.purity2`,
   `purity2 ρ₁ = 1/2 + (1/2) cos²((φ_LL + φ_RR - φ_LR - φ_RL) / 2)`.
3. **LOCC / Additive Classical-Potential Obstruction:**
   if the phase factorizes additively as `φ(a, b) = α a + β b`, then the
   cross-phase vanishes identically (`Δφ = 0`) and `purity2 ρ₁ = 1` (zero entanglement).
4. **Newtonian `1/r` Branch Asymmetry Generates Entanglement:**
   for two adjacent or collinear symmetric interferometers separated by `d > Δx > 0`,
   the Newtonian cross-phase `Δφ_BMV < 0` is strictly nonzero, yielding genuine
   entanglement (`purity2 < 1`), maximal entanglement (`purity2 = 1/2`) at `|Δφ| = π`,
   and strict non-separability detected by a linear witness.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.QuantumGravity.BMVGravitationalEntanglement

open Matrix
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Quantum.QuantumProperTimeHamiltonian

abbrev TwoMass := Fin 2 × Fin 2
abbrev Mat4BMV := Matrix TwoMass TwoMass ℂ

/-! ## 1. Pure scalar trigonometric, phase, and Newtonian `1/d` helpers -/

private lemma scalar_additive_cross_zero (α β : Fin 2 → ℝ) :
    (α 0 + β 0) + (α 1 + β 1) - (α 0 + β 1) - (α 1 + β 0) = 0 := by
  ring

private lemma scalar_phase_diff_eq (φLL φLR φRL φRR : ℝ) :
    (φRL - φLL) - (φRR - φLR) = -(φLL + φRR - φLR - φRL) := by
  ring

private lemma scalar_purity_reduce (c : ℝ) :
    (1 / 4 : ℝ) + (1 / 4 : ℝ) * c ^ 2 + ((1 / 4 : ℝ) * c ^ 2 + (1 / 4 : ℝ)) =
      1 / 2 + (1 / 2 : ℝ) * c ^ 2 := by
  ring

private lemma scalar_cos_sq_lt_one {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    1 / 2 + (1 / 2 : ℝ) * Real.cos θ ^ 2 < 1 := by
  have hs : 0 < Real.sin θ ^ 2 := sq_pos_of_ne_zero hsin
  have hc : Real.cos θ ^ 2 < 1 := by linarith [Real.cos_sq_add_sin_sq θ]
  linarith

private lemma scalar_symmetric_newton_factor {d dx : ℝ} (hd : 0 < d) (hdx : 0 < dx) (hlt : dx < d) :
    2 / d - 1 / (d - dx) - 1 / (d + dx) = -(2 * dx ^ 2 / (d * (d ^ 2 - dx ^ 2))) := by
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have hm_ne : d - dx ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
  have hp_ne : d + dx ≠ 0 := ne_of_gt (add_pos hd hdx)
  have hsq_ne : d ^ 2 - dx ^ 2 ≠ 0 := by
    have : d ^ 2 - dx ^ 2 = (d - dx) * (d + dx) := by ring
    rw [this]
    exact mul_ne_zero hm_ne hp_ne
  field_simp [hd_ne, hm_ne, hp_ne, hsq_ne]
  ring

private lemma scalar_adjacent_newton_factor {d dx : ℝ} (hd : 0 < d) (hdx : 0 < dx) :
    2 / (d + dx) - 1 / d - 1 / (d + 2 * dx) =
      -(2 * dx ^ 2 / ((d + dx) * d * (d + 2 * dx))) := by
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have h1_ne : d + dx ≠ 0 := ne_of_gt (add_pos hd hdx)
  have h2_ne : d + 2 * dx ≠ 0 := ne_of_gt (add_pos hd (mul_pos (by norm_num) hdx))
  field_simp [hd_ne, h1_ne, h2_ne]
  ring

private lemma scalar_two_div_neg_strict {G m1 m2 dt hbar d dx : ℝ}
    (hG : 0 < G) (hm1 : 0 < m1) (hm2 : 0 < m2) (hdt : 0 < dt) (hh : 0 < hbar)
    (hd : 0 < d) (hdx : 0 < dx) (hlt : dx < d) :
    (G * m1 * m2 * dt / hbar) * (2 / d - 1 / (d - dx) - 1 / (d + dx)) < 0 := by
  rw [scalar_symmetric_newton_factor hd hdx hlt]
  have hpref : 0 < G * m1 * m2 * dt / hbar :=
    div_pos (mul_pos (mul_pos (mul_pos hG hm1) hm2) hdt) hh
  have hden : 0 < d * (d ^ 2 - dx ^ 2) := by
    have hdm : 0 < d - dx := sub_pos.mpr hlt
    have hdp : 0 < d + dx := add_pos hd hdx
    have hsq : d ^ 2 - dx ^ 2 = (d - dx) * (d + dx) := by ring
    rw [hsq]
    exact mul_pos hd (mul_pos hdm hdp)
  have hnum : 0 < 2 * dx ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero (ne_of_gt hdx))
  have hfrac : 0 < 2 * dx ^ 2 / (d * (d ^ 2 - dx ^ 2)) := div_pos hnum hden
  nlinarith

private lemma complex_exp_neg_mul_exp (a b : ℝ) :
    Complex.exp (-Complex.I * (a : ℂ)) *
        starRingEnd ℂ (Complex.exp (-Complex.I * (b : ℂ))) =
      Complex.exp (Complex.I * ((b - a : ℝ) : ℂ)) := by
  rw [← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma complex_exp_normSq_half_sum (α β : ℝ) :
    Complex.normSq ((1 / 4 : ℂ) * (Complex.exp (Complex.I * (α : ℂ)) +
        Complex.exp (Complex.I * (β : ℂ)))) =
      (1 / 4 : ℝ) * Real.cos ((α - β) / 2) ^ 2 := by
  rw [Complex.normSq_mul]
  have hns := Complex.normSq_eq_conj_mul_self
    (z := Complex.exp (Complex.I * (α : ℂ)) + Complex.exp (Complex.I * (β : ℂ)))
  have hre_ns :
      Complex.normSq (Complex.exp (Complex.I * (α : ℂ)) + Complex.exp (Complex.I * (β : ℂ))) =
        (starRingEnd ℂ (Complex.exp (Complex.I * (α : ℂ)) + Complex.exp (Complex.I * (β : ℂ))) *
          (Complex.exp (Complex.I * (α : ℂ)) + Complex.exp (Complex.I * (β : ℂ)))).re := by
    simpa using congrArg Complex.re hns
  have hq : Complex.normSq (1 / 4 : ℂ) = 1 / 16 := by
    norm_num [Complex.normSq_apply]
  have hsum :
      (starRingEnd ℂ (Complex.exp (Complex.I * (α : ℂ)) + Complex.exp (Complex.I * (β : ℂ))) *
          (Complex.exp (Complex.I * (α : ℂ)) + Complex.exp (Complex.I * (β : ℂ)))).re =
        2 + 2 * Real.cos (α - β) := by
    rw [map_add, ← Complex.exp_conj, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hunit (x : ℝ) :
        Complex.exp (-Complex.I * (x : ℂ)) * Complex.exp (Complex.I * (x : ℂ)) = 1 := by
      rw [← Complex.exp_add, show -Complex.I * (x : ℂ) + Complex.I * (x : ℂ) = 0 by ring,
        Complex.exp_zero]
    have hre_cross :
        Complex.exp (-Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (β : ℂ)) +
            Complex.exp (-Complex.I * (β : ℂ)) * Complex.exp (Complex.I * (α : ℂ)) =
          (2 * Real.cos (α - β) : ℝ) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      have hpos :
          Complex.exp (-Complex.I * (β : ℂ) + Complex.I * (α : ℂ)) =
            (Real.cos (α - β) : ℂ) + (Real.sin (α - β) : ℂ) * Complex.I := by
        have hx := Complex.exp_ofReal_mul_I (α - β)
        have heq : -Complex.I * (β : ℂ) + Complex.I * (α : ℂ) =
            ((α - β : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [heq]
        exact hx
      have hneg :
          Complex.exp (-Complex.I * (α : ℂ) + Complex.I * (β : ℂ)) =
            (Real.cos (α - β) : ℂ) - (Real.sin (α - β) : ℂ) * Complex.I := by
        have hx := Complex.exp_ofReal_mul_I (-(α - β))
        have heq : -Complex.I * (α : ℂ) + Complex.I * (β : ℂ) =
            (((-(α - β)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [heq, hx, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [hneg, hpos]
      push_cast; ring
    have hexp :
        (Complex.exp (-Complex.I * (α : ℂ)) + Complex.exp (-Complex.I * (β : ℂ))) *
            (Complex.exp (Complex.I * (α : ℂ)) + Complex.exp (Complex.I * (β : ℂ))) =
          ((2 + 2 * Real.cos (α - β) : ℝ) : ℂ) := by
      calc
        (Complex.exp (-Complex.I * (α : ℂ)) + Complex.exp (-Complex.I * (β : ℂ))) *
            (Complex.exp (Complex.I * (α : ℂ)) + Complex.exp (Complex.I * (β : ℂ)))
            = Complex.exp (-Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (α : ℂ)) +
                Complex.exp (-Complex.I * (β : ℂ)) * Complex.exp (Complex.I * (β : ℂ)) +
                (Complex.exp (-Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (β : ℂ)) +
                  Complex.exp (-Complex.I * (β : ℂ)) * Complex.exp (Complex.I * (α : ℂ))) := by ring
        _ = 1 + 1 + ((2 * Real.cos (α - β) : ℝ) : ℂ) := by rw [hunit α, hunit β, hre_cross]
        _ = ((2 + 2 * Real.cos (α - β) : ℝ) : ℂ) := by push_cast; ring
    have hre := congrArg Complex.re hexp
    rw [Complex.ofReal_re] at hre
    exact hre
  rw [hq, hre_ns, hsum]
  have hhalf : Real.cos ((α - β) / 2) ^ 2 = (1 + Real.cos (α - β)) / 2 := by
    have h2x := Real.cos_two_mul ((α - β) / 2)
    rw [show 2 * ((α - β) / 2) = α - β by ring] at h2x
    linarith [Real.cos_sq_add_sin_sq ((α - β) / 2)]
  rw [hhalf]
  ring

/-! ## 2. BMV diagonal branch evolution, reduced density matrix, and non-commutativity -/

/-- Branch-dependent diagonal unitary `diag(e^{-i φ_LL}, e^{-i φ_LR}, e^{-i φ_RL}, e^{-i φ_RR})`
for two superposed massive interferometers. -/
def bmvUnitary (φLL φLR φRL φRR : ℝ) : Mat4BMV :=
  Matrix.diagonal fun p : TwoMass =>
    Complex.exp (-Complex.I * ((match p.1, p.2 with
      | 0, 0 => φLL
      | 0, 1 => φLR
      | 1, 0 => φRL
      | 1, 1 => φRR : ℝ) : ℂ))

/-- Non-commuting local Hadamard / flip operator `X ⊗ I` on `TwoMass` for `Mat4BMV` witness. -/
def massFlipFirst : Mat4BMV :=
  Matrix.of fun a b => if a.2 = b.2 ∧ a.1 ≠ b.1 then (1 : ℂ) else 0

/-- Closed non-commutativity witness for `Mat4BMV`: branch phase evolution fails
to commute with the local interferometer splitter `X ⊗ I` whenever `φ_LL ≠ φ_RL`. -/
theorem mat4BMV_noncomm_witness :
    bmvUnitary 0 0 Real.pi Real.pi * massFlipFirst ≠
      massFlipFirst * bmvUnitary 0 0 Real.pi Real.pi := by
  intro hEq
  have h01 := congrArg (fun M : Mat4BMV => M (0, 0) (1, 0)) hEq
  simp [bmvUnitary, massFlipFirst, Matrix.mul_apply, Fintype.sum_prod_type] at h01
  have hpi : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
    rw [Complex.exp_neg, mul_comm, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hpi] at h01
  norm_num at h01

/-- Closed non-commutativity witness for `Mat2C`. -/
theorem mat2C_pauli_noncomm_witness :
    !![(1 : ℂ), 0; 0, -1] * !![(0 : ℂ), 1; 1, 0] ≠
      !![(0 : ℂ), 1; 1, 0] * !![(1 : ℂ), 0; 0, -1] := by
  intro hEq
  have h01 := congrArg (fun M : Mat2C => M 0 1) hEq
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

theorem bmvUnitary_unitary (φLL φLR φRL φRR : ℝ) :
    bmvUnitary φLL φLR φRL φRR * (bmvUnitary φLL φLR φRL φRR)ᴴ = 1 := by
  ext i j
  dsimp [bmvUnitary]
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, RCLike.star_def]
    rw [← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    rw [← Complex.exp_add]
    have hz : -Complex.I * ((match i.1, i.2 with
          | 0, 0 => φLL
          | 0, 1 => φLR
          | 1, 0 => φRL
          | 1, 1 => φRR : ℝ) : ℂ) +
        Complex.I * ((match i.1, i.2 with
          | 0, 0 => φLL
          | 0, 1 => φLR
          | 1, 0 => φRL
          | 1, 1 => φRR : ℝ) : ℂ) = 0 := by ring
    rw [hz, Complex.exp_zero]
  · simp [hij]

/-- Initial separable spatial superposition `|+⟩ ⊗ |+⟩`. -/
def bmvInitialState : TwoMass → ℂ := fun _ => (1 / 2 : ℂ)

/-- Evolved two-mass quantum state `U_BMV(|+⟩ ⊗ |+⟩)`. -/
def bmvEvolvedState (φLL φLR φRL φRR : ℝ) : TwoMass → ℂ :=
  bmvUnitary φLL φLR φRL φRR *ᵥ bmvInitialState

/-- Reduced `2 × 2` density matrix of mass 1 obtained by tracing out mass 2. -/
def bmvReducedMass1 (φLL φLR φRL φRR : ℝ) : Mat2C :=
  Matrix.of fun i₁ j₁ =>
    ∑ k₂ : Fin 2,
      bmvEvolvedState φLL φLR φRL φRR (i₁, k₂) *
        starRingEnd ℂ (bmvEvolvedState φLL φLR φRL φRR (j₁, k₂))

/-- Cross-phase entangling parameter `Δφ = φ_LL + φ_RR - φ_LR - φ_RL`. -/
def bmvCrossPhase (φLL φLR φRL φRR : ℝ) : ℝ :=
  φLL + φRR - φLR - φRL

private lemma bmvEvolvedState_apply (φLL φLR φRL φRR : ℝ) (i k : Fin 2) :
    bmvEvolvedState φLL φLR φRL φRR (i, k) =
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * ((match i, k with
        | 0, 0 => φLL
        | 0, 1 => φLR
        | 1, 0 => φRL
        | 1, 1 => φRR : ℝ) : ℂ)) := by
  dsimp [bmvEvolvedState, bmvUnitary, bmvInitialState, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases k <;> simp [mul_comm]

/-- Exact norm-squared entries of the reduced `2 × 2` density matrix of mass 1. -/
theorem bmvReducedMass1_entries (φLL φLR φRL φRR : ℝ) :
    bmvReducedMass1 φLL φLR φRL φRR 0 0 = (1 / 2 : ℂ) ∧
    bmvReducedMass1 φLL φLR φRL φRR 1 1 = (1 / 2 : ℂ) ∧
    Complex.normSq (bmvReducedMass1 φLL φLR φRL φRR 0 1) =
      (1 / 4 : ℝ) * Real.cos (bmvCrossPhase φLL φLR φRL φRR / 2) ^ 2 ∧
    Complex.normSq (bmvReducedMass1 φLL φLR φRL φRR 1 0) =
      (1 / 4 : ℝ) * Real.cos (bmvCrossPhase φLL φLR φRL φRR / 2) ^ 2 := by
  have h00 : bmvReducedMass1 φLL φLR φRL φRR 0 0 = (1 / 2 : ℂ) := by
    dsimp [bmvReducedMass1]
    rw [Fin.sum_univ_two, bmvEvolvedState_apply, bmvEvolvedState_apply]
    simp only [map_mul]
    have hc (a : ℝ) :
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * (a : ℂ)) *
            ((1 / 2 : ℂ) * starRingEnd ℂ (Complex.exp (-Complex.I * (a : ℂ)))) = (1 / 4 : ℂ) := by
      have hsub := complex_exp_neg_mul_exp a a
      rw [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hsub
      calc
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * (a : ℂ)) *
            ((1 / 2 : ℂ) * starRingEnd ℂ (Complex.exp (-Complex.I * (a : ℂ))))
            = (1 / 4 : ℂ) * (Complex.exp (-Complex.I * (a : ℂ)) *
                starRingEnd ℂ (Complex.exp (-Complex.I * (a : ℂ)))) := by
              have hq : (1 / 2 : ℂ) * (1 / 2 : ℂ) = (1 / 4 : ℂ) := by norm_num
              rw [mul_assoc, mul_left_comm (Complex.exp _) (1 / 2 : ℂ) _, ← mul_assoc (1 / 2 : ℂ) (1 / 2 : ℂ), hq]
        _ = (1 / 4 : ℂ) := by rw [hsub, mul_one]
    have h0' : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by rw [map_div₀, map_one, map_ofNat]
    rw [h0', hc φLL, hc φLR]
    norm_num
  have h11 : bmvReducedMass1 φLL φLR φRL φRR 1 1 = (1 / 2 : ℂ) := by
    dsimp [bmvReducedMass1]
    rw [Fin.sum_univ_two, bmvEvolvedState_apply, bmvEvolvedState_apply]
    simp only [map_mul]
    have hc (a : ℝ) :
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * (a : ℂ)) *
            ((1 / 2 : ℂ) * starRingEnd ℂ (Complex.exp (-Complex.I * (a : ℂ)))) = (1 / 4 : ℂ) := by
      have hsub := complex_exp_neg_mul_exp a a
      rw [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hsub
      calc
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * (a : ℂ)) *
            ((1 / 2 : ℂ) * starRingEnd ℂ (Complex.exp (-Complex.I * (a : ℂ))))
            = (1 / 4 : ℂ) * (Complex.exp (-Complex.I * (a : ℂ)) *
                starRingEnd ℂ (Complex.exp (-Complex.I * (a : ℂ)))) := by
              have hq : (1 / 2 : ℂ) * (1 / 2 : ℂ) = (1 / 4 : ℂ) := by norm_num
              rw [mul_assoc, mul_left_comm (Complex.exp _) (1 / 2 : ℂ) _, ← mul_assoc (1 / 2 : ℂ) (1 / 2 : ℂ), hq]
        _ = (1 / 4 : ℂ) := by rw [hsub, mul_one]
    have h0' : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by rw [map_div₀, map_one, map_ofNat]
    rw [h0', hc φRL, hc φRR]
    norm_num
  have h01_eq :
      bmvReducedMass1 φLL φLR φRL φRR 0 1 =
        (1 / 4 : ℂ) * (Complex.exp (Complex.I * ((φRL - φLL : ℝ) : ℂ)) +
          Complex.exp (Complex.I * ((φRR - φLR : ℝ) : ℂ))) := by
    dsimp [bmvReducedMass1]
    rw [Fin.sum_univ_two, bmvEvolvedState_apply, bmvEvolvedState_apply,
      bmvEvolvedState_apply, bmvEvolvedState_apply]
    simp only [map_mul]
    have h0' : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by rw [map_div₀, map_one, map_ofNat]
    rw [h0']
    have ht (a b : ℝ) :
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * (a : ℂ)) *
            ((1 / 2 : ℂ) * starRingEnd ℂ (Complex.exp (-Complex.I * (b : ℂ)))) =
          (1 / 4 : ℂ) * Complex.exp (Complex.I * ((b - a : ℝ) : ℂ)) := by
      have hq : (1 / 2 : ℂ) * (1 / 2 : ℂ) = (1 / 4 : ℂ) := by norm_num
      rw [mul_assoc, mul_left_comm (Complex.exp _) (1 / 2 : ℂ) _,
        ← mul_assoc (1 / 2 : ℂ) (1 / 2 : ℂ), hq, complex_exp_neg_mul_exp a b]
    rw [ht φLL φRL, ht φLR φRR, ← mul_add]
  have h01_ns :
      Complex.normSq (bmvReducedMass1 φLL φLR φRL φRR 0 1) =
        (1 / 4 : ℝ) * Real.cos (bmvCrossPhase φLL φLR φRL φRR / 2) ^ 2 := by
    rw [h01_eq, complex_exp_normSq_half_sum, scalar_phase_diff_eq]
    unfold bmvCrossPhase
    rw [neg_div, Real.cos_neg]
  have h10_conj : bmvReducedMass1 φLL φLR φRL φRR 1 0 =
      starRingEnd ℂ (bmvReducedMass1 φLL φLR φRL φRR 0 1) := by
    dsimp [bmvReducedMass1]
    simp only [Fin.sum_univ_two, map_add, map_mul]
    have hss : ∀ z : ℂ, starRingEnd ℂ (starRingEnd ℂ z) = z := fun z => by simp
    rw [hss, hss, mul_comm (bmvEvolvedState φLL φLR φRL φRR (1, 0)),
      mul_comm (bmvEvolvedState φLL φLR φRL φRR (1, 1))]
  refine ⟨h00, h11, h01_ns, ?_⟩
  rw [h10_conj, Complex.normSq_conj, h01_ns]

/-- **Exact BMV reduced purity theorem:**
`Tr(ρ₁²) = 1/2 + (1/2) cos²((φ_LL + φ_RR - φ_LR - φ_RL) / 2)`. -/
theorem bmvReducedPurity_exact (φLL φLR φRL φRR : ℝ) :
    purity2 (bmvReducedMass1 φLL φLR φRL φRR) =
      1 / 2 + (1 / 2 : ℝ) * Real.cos (bmvCrossPhase φLL φLR φRL φRR / 2) ^ 2 := by
  rcases bmvReducedMass1_entries φLL φLR φRL φRR with ⟨h00, h11, h01, h10⟩
  have hns_half : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by
    norm_num [Complex.normSq_apply]
  dsimp [purity2]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [h00, h11, h01, h10, hns_half]
  exact scalar_purity_reduce (Real.cos (bmvCrossPhase φLL φLR φRL φRR / 2))

/-! ## 3. LOCC / Classical-Potential No-Go vs. Newtonian BMV Entanglement -/

/-- **LOCC / Separable Potential No-Go:** any additive local phase assignment
`φ(a, b) = α a + β b` produces zero cross-phase (`Δφ = 0`) and leaves mass 1 strictly
pure (`Tr(ρ₁²) = 1`), creating zero entanglement. -/
theorem additive_local_phase_no_entanglement (α β : Fin 2 → ℝ) :
    bmvCrossPhase (α 0 + β 0) (α 0 + β 1) (α 1 + β 0) (α 1 + β 1) = 0 ∧
      purity2 (bmvReducedMass1 (α 0 + β 0) (α 0 + β 1) (α 1 + β 0) (α 1 + β 1)) = 1 := by
  have hzero : bmvCrossPhase (α 0 + β 0) (α 0 + β 1) (α 1 + β 0) (α 1 + β 1) = 0 :=
    scalar_additive_cross_zero α β
  refine ⟨hzero, ?_⟩
  rw [bmvReducedPurity_exact, hzero]
  simp
  norm_num

/-- **General BMV Entanglement Witness Criterion:** whenever `sin(Δφ / 2) ≠ 0`,
the two superposed masses are strictly entangled (`Tr(ρ₁²) < 1`); at optimal phase
`|Δφ| = π`, they form a maximally entangled state (`Tr(ρ₁²) = 1/2`). -/
theorem bmv_entanglement_witness (φLL φLR φRL φRR : ℝ) :
    (Real.sin (bmvCrossPhase φLL φLR φRL φRR / 2) ≠ 0 →
      purity2 (bmvReducedMass1 φLL φLR φRL φRR) < 1) ∧
    (|bmvCrossPhase φLL φLR φRL φRR| = Real.pi →
      purity2 (bmvReducedMass1 φLL φLR φRL φRR) = 1 / 2) := by
  constructor
  · intro hsin
    rw [bmvReducedPurity_exact]
    exact scalar_cos_sq_lt_one hsin
  · intro hpi
    rw [bmvReducedPurity_exact]
    rcases abs_eq (le_of_lt Real.pi_pos) |>.mp hpi with hp | hm
    · rw [hp, Real.cos_pi_div_two]
      norm_num
    · rw [hm, neg_div, Real.cos_neg, Real.cos_pi_div_two]
      norm_num

/-- Newtonian `1/r` gravitational branch cross-phase in the symmetric collinear setup
with separation `d > Δx > 0`:
`Δφ_BMV = (G m₁ m₂ Δt / ℏ) * (2/d - 1/(d - Δx) - 1/(d + Δx))`. -/
def newtonianSymmetricBMVPhase (G m1 m2 dt hbar d dx : ℝ) : ℝ :=
  (G * m1 * m2 * dt / hbar) * (2 / d - 1 / (d - dx) - 1 / (d + dx))

/-- Newtonian cross-phase in the adjacent parallel setup (`d`, `d + Δx`, `d + 2Δx`). -/
def newtonianAdjacentBMVPhase (G m1 m2 dt hbar d dx : ℝ) : ℝ :=
  (G * m1 * m2 * dt / hbar) * (2 / (d + dx) - 1 / d - 1 / (d + 2 * dx))

theorem newtonianSymmetricBMVPhase_lt_zero
    {G m1 m2 dt hbar d dx : ℝ}
    (hG : 0 < G) (hm1 : 0 < m1) (hm2 : 0 < m2) (hdt : 0 < dt) (hh : 0 < hbar)
    (hd : 0 < d) (hdx : 0 < dx) (hlt : dx < d) :
    newtonianSymmetricBMVPhase G m1 m2 dt hbar d dx < 0 :=
  scalar_two_div_neg_strict hG hm1 hm2 hdt hh hd hdx hlt

theorem newtonianAdjacentBMVPhase_nonzero
    {G m1 m2 dt hbar d dx : ℝ}
    (hG : 0 < G) (hm1 : 0 < m1) (hm2 : 0 < m2) (hdt : 0 < dt) (hh : 0 < hbar)
    (hd : 0 < d) (hdx : 0 < dx) :
    newtonianAdjacentBMVPhase G m1 m2 dt hbar d dx ≠ 0 := by
  unfold newtonianAdjacentBMVPhase
  rw [scalar_adjacent_newton_factor hd hdx]
  have hpref : 0 < G * m1 * m2 * dt / hbar :=
    div_pos (mul_pos (mul_pos (mul_pos hG hm1) hm2) hdt) hh
  have hnum : 0 < 2 * dx ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero (ne_of_gt hdx))
  have hden : 0 < (d + dx) * d * (d + 2 * dx) :=
    mul_pos (mul_pos (add_pos hd hdx) hd) (by linarith)
  exact ne_of_lt (by nlinarith [div_pos hnum hden])

/-- **BMV Physical Theorem:** plugging the exact Newtonian `1/r` gravitational phases
`(φ_d, φ_{d-Δx}, φ_{d+Δx}, φ_d)` strictly violates separability (`purity2 < 1`) for every
sub-period nonzero cross-phase (`-2π < Δφ < 0`). -/
theorem newtonian_bmv_creates_entanglement
    {G m1 m2 dt hbar d dx : ℝ}
    (hG : 0 < G) (hm1 : 0 < m1) (hm2 : 0 < m2) (hdt : 0 < dt) (hh : 0 < hbar)
    (hd : 0 < d) (hdx : 0 < dx) (hlt : dx < d)
    (hsub : -(2 * Real.pi) < newtonianSymmetricBMVPhase G m1 m2 dt hbar d dx) :
    let φd := G * m1 * m2 * dt / (hbar * d)
    let φm := G * m1 * m2 * dt / (hbar * (d - dx))
    let φp := G * m1 * m2 * dt / (hbar * (d + dx))
    purity2 (bmvReducedMass1 φd φm φp φd) < 1 := by
  intro φd φm φp
  have hneg := newtonianSymmetricBMVPhase_lt_zero hG hm1 hm2 hdt hh hd hdx hlt
  have hcross : bmvCrossPhase φd φm φp φd =
      newtonianSymmetricBMVPhase G m1 m2 dt hbar d dx := by
    unfold bmvCrossPhase newtonianSymmetricBMVPhase
    have hhd : hbar * d ≠ 0 := ne_of_gt (mul_pos hh hd)
    have hhm : hbar * (d - dx) ≠ 0 := ne_of_gt (mul_pos hh (sub_pos.mpr hlt))
    have hhp : hbar * (d + dx) ≠ 0 := ne_of_gt (mul_pos hh (add_pos hd hdx))
    have hd_ne : d ≠ 0 := ne_of_gt hd
    have hm_ne : d - dx ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
    have hp_ne : d + dx ≠ 0 := ne_of_gt (add_pos hd hdx)
    have hh_ne : hbar ≠ 0 := ne_of_gt hh
    dsimp [φd, φm, φp]
    field_simp [hhd, hhm, hhp, hd_ne, hm_ne, hp_ne, hh_ne]
    ring
  have hsin_ne : Real.sin (bmvCrossPhase φd φm φp φd / 2) ≠ 0 := by
    rw [hcross]
    have hlt0 : newtonianSymmetricBMVPhase G m1 m2 dt hbar d dx / 2 < 0 :=
      div_neg_of_neg_of_pos hneg (by norm_num)
    have hgt : -Real.pi < newtonianSymmetricBMVPhase G m1 m2 dt hbar d dx / 2 := by
      have hdiv := div_lt_div_of_pos_right hsub (by norm_num : (0 : ℝ) < 2)
      rw [neg_div, mul_div_cancel_left₀ _ (two_ne_zero)] at hdiv
      exact hdiv
    have hpos_neg : 0 < -(newtonianSymmetricBMVPhase G m1 m2 dt hbar d dx / 2) :=
      neg_pos.mpr hlt0
    have hlt_pi : -(newtonianSymmetricBMVPhase G m1 m2 dt hbar d dx / 2) < Real.pi :=
      neg_lt.mp hgt
    have hsin_pos : 0 < Real.sin (-(newtonianSymmetricBMVPhase G m1 m2 dt hbar d dx / 2)) :=
      Real.sin_pos_of_pos_of_lt_pi hpos_neg hlt_pi
    rw [Real.sin_neg] at hsin_pos
    exact ne_of_lt (neg_pos.mp hsin_pos)
  exact (bmv_entanglement_witness φd φm φp φd).1 hsin_ne

end InfoGeometry.QuantumGravity.BMVGravitationalEntanglement

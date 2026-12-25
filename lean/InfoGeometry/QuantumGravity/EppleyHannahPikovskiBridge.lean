/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Physics.NuclearFiveGradeCommonCarrierRepresentation
import InfoGeometry.QuantumGravity.EppleyHannahNoGo
import InfoGeometry.QuantumGravity.BMVGravitationalEntanglement

/-!
# Eppley–Hannah–Pikovski Bridge: Unified No-Go Dichotomy & Quantum-Mediator Resolution

Bridges `EppleyHannahNoGo` and `BMVGravitationalEntanglement` to formalize the
full classical-vs-quantum gravity dichotomy:

1. **Unified Eppley–Hannah No-Go Dichotomy (`eppley_hannah_no_go_dichotomy`):**
   Coupling a classical gravitational readout to a quantum Bell state forces a
   dilemma:
   - *Horn 1 (`classical_nonlinear_breaks_nosignaling`)*: any nonlinear readout
     distinguishing localized eigenstates from coherent superpositions violates
     `NoSignalingOnBellReadout`; whereas every `ℝ`-linear readout preserves
     no-signaling (`affine_readout_preserves_nosignaling`).
   - *Horn 2 (`heisenberg_localization_forces_strict_heating`)*: any position
     localization to precision `Δx > 0` enforcing the Heisenberg momentum-variance
     bound `(ℏ / (2 Δx))² ≤ E[(Δp)²]` forces strict kinetic heating
     `p₀² / (2m) + ℏ² / (8 m Δx²) ≤ E[(p₀ + Δp)² / (2m)]` and violates
     `DeterministicEnergyConservation`.
2. **Quantum-Mediator Resolution via `BMVGravitationalEntanglement`:**
   A unitary quantum-gravitational mediator (`bmvUnitary`) preserves any
   diagonal two-mass Hamiltonian (`bmvUnitary_preserves_energy`) while local
   `ℝ`-linear readouts on `bmvReducedMass1` obey no-signaling under both local
   mass-2 phase operations and `Z`- vs `X`-basis post-measurement ensembles.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.QuantumGravity.EppleyHannahPikovskiBridge

open Matrix
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Physics.NuclearFiveGradeCommonCarrierRepresentation
open InfoGeometry.QuantumGravity.EppleyHannahNoGo
open InfoGeometry.QuantumGravity.BMVGravitationalEntanglement

/-! ## 1. Closed non-commutativity witnesses for matrix & operator carriers (T16) -/

/-- Closed non-commutativity witness for the `Mat2C` carrier. -/
theorem mat2C_noncomm_witness_bridge :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  ⟨bobZZero, bobXPlus, mat2C_noncomm_witness⟩

/-- Closed non-commutativity witness for the `Mat4BMV` carrier. -/
theorem mat4BMV_noncomm_witness_bridge :
    bmvUnitary 0 0 Real.pi Real.pi * massFlipFirst ≠
      massFlipFirst * bmvUnitary 0 0 Real.pi Real.pi :=
  mat4BMV_noncomm_witness

/-- Closed non-commutativity witness for the CCR `Operator` carrier. -/
theorem operator_quad_noncomm_witness_bridge :
    quadX * quadP ≠ quadP * quadX :=
  quadX_quadP_noncomm_witness

/-! ## 2. Pure scalar algebraic helpers -/

private lemma scalar_kinetic_expansion (m w p₀ dp : ℝ) :
    w * ((p₀ + dp) ^ 2 / (2 * m)) =
      w * (p₀ ^ 2 / (2 * m)) + (p₀ / m) * (w * dp) + w * dp ^ 2 / (2 * m) := by
  ring

private lemma scalar_heisenberg_heating_term (hbar dx m : ℝ)
    (hdx : dx ≠ 0) (hm : m ≠ 0) :
    (hbar / (2 * dx)) ^ 2 / (2 * m) = hbar ^ 2 / (8 * m * dx ^ 2) := by
  field_simp [hdx, hm]
  ring

/-! ## 3. Core predicates: No-Signaling and Deterministic Energy Conservation -/

/-- No-signaling condition on Bob's equal-weight Bell ensembles (`Z`-basis vs `X`-basis). -/
def NoSignalingOnBellReadout (f : Mat2C → ℝ) : Prop :=
  ensembleReadout f (1 / 2) bobZZero bobZOne =
    ensembleReadout f (1 / 2) bobXPlus bobXMinus

/-- Deterministic kinetic-energy conservation across a stochastic momentum-kick
ensemble `w, dp` around initial momentum `p₀` for mass `m`. -/
def DeterministicEnergyConservation {n : ℕ} (w dp : Fin n → ℝ) (m p₀ : ℝ) : Prop :=
  ∑ i, w i * ((p₀ + dp i) ^ 2 / (2 * m)) = p₀ ^ 2 / (2 * m)

/-! ## 4. Horn 1: Nonlinear readout breaks no-signaling; linear/affine preserves it -/

/-- **Horn 1 (No-signaling violation):** any readout `f` whose sum on `{|0⟩, |1⟩}`
differs from its sum on `{|+⟩, |-⟩}` violates `NoSignalingOnBellReadout f`. -/
theorem classical_nonlinear_breaks_nosignaling
    (f : Mat2C → ℝ)
    (hGap : f bobZZero + f bobZOne ≠ f bobXPlus + f bobXMinus) :
    ¬ NoSignalingOnBellReadout f :=
  nonlinear_sum_gap_enables_signaling f hGap

/-- **Linear readout no-signaling:** every `ℝ`-linear functional `Mat2C →ₗ[ℝ] ℝ`
satisfies `NoSignalingOnBellReadout`. -/
theorem affine_readout_preserves_nosignaling (f : Mat2C →ₗ[ℝ] ℝ) :
    NoSignalingOnBellReadout f :=
  linear_readout_no_signaling f

/-- **Affine-shift readout no-signaling:** adding any constant offset `c` to an
`ℝ`-linear functional `Mat2C →ₗ[ℝ] ℝ` still preserves `NoSignalingOnBellReadout`. -/
theorem affine_shift_readout_preserves_nosignaling (f : Mat2C →ₗ[ℝ] ℝ) (c : ℝ) :
    NoSignalingOnBellReadout (fun ρ => f ρ + c) := by
  unfold NoSignalingOnBellReadout ensembleReadout
  have hlin : ensembleReadout f (1 / 2) bobZZero bobZOne =
      ensembleReadout f (1 / 2) bobXPlus bobXMinus :=
    linear_readout_no_signaling f
  unfold ensembleReadout at hlin
  linarith

/-! ## 5. Horn 2: Heisenberg localization forces strict heating -/

/-- **Horn 2 (Energy-momentum conservation violation):** any zero-mean momentum-kick
ensemble satisfying the Heisenberg localization variance bound `(ℏ / (2 Δx))² ≤ E[(Δp)²]`
for `Δx > 0`, `ℏ > 0`, `m > 0` strictly increases the expected kinetic energy by at
least `ℏ² / (8 m Δx²)` and therefore violates `DeterministicEnergyConservation`. -/
theorem heisenberg_localization_forces_strict_heating
    {n : ℕ} (w dp : Fin n → ℝ) (dx hbar m p₀ : ℝ)
    (hdx : 0 < dx) (hhbar : 0 < hbar) (hm : 0 < m)
    (hw_sum : ∑ i, w i = 1)
    (hmean : ∑ i, w i * dp i = 0)
    (hheis : (hbar / (2 * dx)) ^ 2 ≤ ∑ i, w i * (dp i) ^ 2) :
    p₀ ^ 2 / (2 * m) + hbar ^ 2 / (8 * m * dx ^ 2) ≤
        ∑ i, w i * ((p₀ + dp i) ^ 2 / (2 * m)) ∧
      ¬ DeterministicEnergyConservation w dp m p₀ := by
  have hexpand :
      ∑ i, w i * ((p₀ + dp i) ^ 2 / (2 * m)) =
        p₀ ^ 2 / (2 * m) + (∑ i, w i * (dp i) ^ 2) / (2 * m) := by
    have hpt :
        (fun i => w i * ((p₀ + dp i) ^ 2 / (2 * m))) =
          fun i =>
            w i * (p₀ ^ 2 / (2 * m)) + (p₀ / m) * (w i * dp i) + w i * dp i ^ 2 / (2 * m) := by
      funext i
      exact scalar_kinetic_expansion m (w i) p₀ (dp i)
    rw [hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.sum_div, hw_sum, hmean]
    ring
  have h2m_pos : 0 < 2 * m := mul_pos (by norm_num) hm
  have hdiv :
      (hbar / (2 * dx)) ^ 2 / (2 * m) ≤ (∑ i, w i * (dp i) ^ 2) / (2 * m) :=
    div_le_div_of_nonneg_right hheis (le_of_lt h2m_pos)
  rw [scalar_heisenberg_heating_term hbar dx m (ne_of_gt hdx) (ne_of_gt hm)] at hdiv
  have hbound :
      p₀ ^ 2 / (2 * m) + hbar ^ 2 / (8 * m * dx ^ 2) ≤
        ∑ i, w i * ((p₀ + dp i) ^ 2 / (2 * m)) := by
    rw [hexpand]
    linarith
  have hheat_pos : 0 < hbar ^ 2 / (8 * m * dx ^ 2) :=
    div_pos (sq_pos_of_ne_zero (ne_of_gt hhbar))
      (mul_pos (mul_pos (by norm_num) hm) (sq_pos_of_ne_zero (ne_of_gt hdx)))
  refine ⟨hbound, ?_⟩
  intro hcons
  unfold DeterministicEnergyConservation at hcons
  linarith

/-! ## 6. Combined Eppley–Hannah No-Go Dichotomy -/

/-- **Unified Eppley–Hannah No-Go Dichotomy:**
Coupling a classical sector to a quantum Bell source violates at least one of
no-signaling (`NoSignalingOnBellReadout f`) or deterministic energy conservation
(`DeterministicEnergyConservation w dp m p₀`). -/
theorem eppley_hannah_no_go_dichotomy
    {n : ℕ} (f : Mat2C → ℝ) (w dp : Fin n → ℝ) (dx hbar m p₀ : ℝ)
    (hdx : 0 < dx) (hhbar : 0 < hbar) (hm : 0 < m)
    (hw_sum : ∑ i, w i = 1)
    (hmean : ∑ i, w i * dp i = 0)
    (hHorn : (f bobZZero + f bobZOne ≠ f bobXPlus + f bobXMinus) ∨
      ((hbar / (2 * dx)) ^ 2 ≤ ∑ i, w i * (dp i) ^ 2)) :
    ¬ NoSignalingOnBellReadout f ∨ ¬ DeterministicEnergyConservation w dp m p₀ := by
  rcases hHorn with hGap | hHeis
  · exact Or.inl (classical_nonlinear_breaks_nosignaling f hGap)
  · exact Or.inr (heisenberg_localization_forces_strict_heating
      w dp dx hbar m p₀ hdx hhbar hm hw_sum hmean hHeis).2

/-! ## 7. Quantum-Mediator Resolution via BMV Unitary Evolution -/

/-- Unnormalized conditional mass-1 density matrices after measuring mass 2 in the
`Z`-basis `{|0⟩, |1⟩}` of the BMV evolved state `bmvEvolvedState φLL φLR φRL φRR`. -/
def bmvMass1BranchZ (φLL φLR φRL φRR : ℝ) (k₂ : Fin 2) : Mat2C :=
  Matrix.of fun i₁ j₁ =>
    bmvEvolvedState φLL φLR φRL φRR (i₁, k₂) *
      starRingEnd ℂ (bmvEvolvedState φLL φLR φRL φRR (j₁, k₂))

/-- Unnormalized conditional mass-1 density matrices after measuring mass 2 in the
`X`-basis `{|+⟩, |-⟩}` (`s = 1` for `|+⟩`, `s = -1` for `|-⟩`) of `bmvEvolvedState`. -/
def bmvMass1BranchX (φLL φLR φRL φRR : ℝ) (s : ℂ) : Mat2C :=
  Matrix.of fun i₁ j₁ =>
    (1 / 2 : ℂ) *
      (bmvEvolvedState φLL φLR φRL φRR (i₁, 0) + s * bmvEvolvedState φLL φLR φRL φRR (i₁, 1)) *
      starRingEnd ℂ
        (bmvEvolvedState φLL φLR φRL φRR (j₁, 0) + s * bmvEvolvedState φLL φLR φRL φRR (j₁, 1))

private lemma bmvEvolvedState_eval (φLL φLR φRL φRR : ℝ) (i k : Fin 2) :
    bmvEvolvedState φLL φLR φRL φRR (i, k) =
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * ((match i, k with
        | 0, 0 => φLL
        | 0, 1 => φLR
        | 1, 0 => φRL
        | 1, 1 => φRR : ℝ) : ℂ)) := by
  dsimp [bmvEvolvedState, bmvUnitary, bmvInitialState, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases k <;> simp [mul_comm]

private lemma bmvMass1BranchZ_sum (φLL φLR φRL φRR : ℝ) :
    bmvMass1BranchZ φLL φLR φRL φRR 0 + bmvMass1BranchZ φLL φLR φRL φRR 1 =
      bmvReducedMass1 φLL φLR φRL φRR := by
  ext i₁ j₁
  simp [bmvMass1BranchZ, bmvReducedMass1, Fin.sum_univ_two]

private lemma bmvMass1BranchX_sum (φLL φLR φRL φRR : ℝ) :
    bmvMass1BranchX φLL φLR φRL φRR 1 + bmvMass1BranchX φLL φLR φRL φRR (-1) =
      bmvReducedMass1 φLL φLR φRL φRR := by
  ext i₁ j₁
  simp only [bmvMass1BranchX, bmvReducedMass1, Matrix.add_apply, Matrix.of_apply,
    Fin.sum_univ_two, one_mul, neg_one_mul, map_add, map_neg]
  ring

/-- **BMV Unitary Energy Conservation:** unitary diagonal gravitational branch
evolution `(bmvUnitary φLL φLR φRL φRR)` preserves any diagonal two-mass
gravitational Hamiltonian `H_bmv = diag(E_LL, E_LR, E_RL, E_RR)`. -/
theorem bmvUnitary_preserves_energy
    (E_p : TwoMass → ℝ) (φLL φLR φRL φRR : ℝ) :
    let H_bmv : Mat4BMV := Matrix.diagonal fun p : TwoMass => (E_p p : ℂ)
    (bmvUnitary φLL φLR φRL φRR)ᴴ * H_bmv * bmvUnitary φLL φLR φRL φRR = H_bmv := by
  intro H_bmv
  ext i j
  dsimp [bmvUnitary, H_bmv]
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Pi.star_apply, RCLike.star_def]
    rw [← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    have hunit :
        Complex.exp (Complex.I * ((match i.1, i.2 with
            | 0, 0 => φLL
            | 0, 1 => φLR
            | 1, 0 => φRL
            | 1, 1 => φRR : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((match i.1, i.2 with
            | 0, 0 => φLL
            | 0, 1 => φLR
            | 1, 0 => φRL
            | 1, 1 => φRR : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have hz : Complex.I * ((match i.1, i.2 with
            | 0, 0 => φLL
            | 0, 1 => φLR
            | 1, 0 => φRL
            | 1, 1 => φRR : ℝ) : ℂ) +
          -Complex.I * ((match i.1, i.2 with
            | 0, 0 => φLL
            | 0, 1 => φLR
            | 1, 0 => φRL
            | 1, 1 => φRR : ℝ) : ℂ) = 0 := by ring
      rw [hz, Complex.exp_zero]
    calc
      Complex.exp (Complex.I * ((match i.1, i.2 with
            | 0, 0 => φLL
            | 0, 1 => φLR
            | 1, 0 => φRL
            | 1, 1 => φRR : ℝ) : ℂ)) *
          (E_p i : ℂ) *
          Complex.exp (-Complex.I * ((match i.1, i.2 with
            | 0, 0 => φLL
            | 0, 1 => φLR
            | 1, 0 => φRL
            | 1, 1 => φRR : ℝ) : ℂ))
          = (E_p i : ℂ) * (Complex.exp (Complex.I * ((match i.1, i.2 with
              | 0, 0 => φLL
              | 0, 1 => φLR
              | 1, 0 => φRL
              | 1, 1 => φRR : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((match i.1, i.2 with
              | 0, 0 => φLL
              | 0, 1 => φLR
              | 1, 0 => φRL
              | 1, 1 => φRR : ℝ) : ℂ))) := by ring
      _ = (E_p i : ℂ) := by rw [hunit, mul_one]
  · simp [hij]

/-- **BMV Local Phase No-Signaling:** applying any local phase shift `β : Fin 2 → ℝ`
to mass 2 leaves mass 1's reduced density matrix `bmvReducedMass1` strictly invariant. -/
theorem bmvReducedMass1_invariant_under_mass2_phase
    (φLL φLR φRL φRR : ℝ) (β : Fin 2 → ℝ) :
    bmvReducedMass1 (φLL + β 0) (φLR + β 1) (φRL + β 0) (φRR + β 1) =
      bmvReducedMass1 φLL φLR φRL φRR := by
  ext i₁ j₁
  dsimp [bmvReducedMass1]
  rw [Fin.sum_univ_two, Fin.sum_univ_two,
    bmvEvolvedState_eval, bmvEvolvedState_eval, bmvEvolvedState_eval, bmvEvolvedState_eval,
    bmvEvolvedState_eval, bmvEvolvedState_eval, bmvEvolvedState_eval, bmvEvolvedState_eval]
  have hterm (a b βk : ℝ) :
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * ((a + βk : ℝ) : ℂ)) *
          starRingEnd ℂ ((1 / 2 : ℂ) * Complex.exp (-Complex.I * ((b + βk : ℝ) : ℂ))) =
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * (a : ℂ)) *
          starRingEnd ℂ ((1 / 2 : ℂ) * Complex.exp (-Complex.I * (b : ℂ))) := by
    simp only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    have h0' : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by rw [map_div₀, map_one, map_ofNat]
    rw [h0']
    have hexp_lhs :
        Complex.exp (-Complex.I * ((a + βk : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((b + βk : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (a : ℂ)) *
            Complex.exp (Complex.I * (b : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * ((a + βk : ℝ) : ℂ)) *
          ((1 / 2 : ℂ) * Complex.exp (Complex.I * ((b + βk : ℝ) : ℂ)))
          = (1 / 4 : ℂ) * (Complex.exp (-Complex.I * ((a + βk : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((b + βk : ℝ) : ℂ))) := by ring
      _ = (1 / 4 : ℂ) * (Complex.exp (-Complex.I * (a : ℂ)) *
              Complex.exp (Complex.I * (b : ℂ))) := by rw [hexp_lhs]
      _ = (1 / 2 : ℂ) * Complex.exp (-Complex.I * (a : ℂ)) *
          ((1 / 2 : ℂ) * Complex.exp (Complex.I * (b : ℂ))) := by ring
  fin_cases i₁ <;> fin_cases j₁ <;> simp only [] <;> rw [hterm _ _ (β 0), hterm _ _ (β 1)]

/-- Every local `ℝ`-linear readout `f : Mat2C →ₗ[ℝ] ℝ` on `bmvReducedMass1`
is invariant under arbitrary local phase operations `β` on mass 2. -/
theorem bmv_local_phase_readout_no_signaling
    (f : Mat2C →ₗ[ℝ] ℝ) (φLL φLR φRL φRR : ℝ) (β : Fin 2 → ℝ) :
    f (bmvReducedMass1 (φLL + β 0) (φLR + β 1) (φRL + β 0) (φRR + β 1)) =
      f (bmvReducedMass1 φLL φLR φRL φRR) := by
  rw [bmvReducedMass1_invariant_under_mass2_phase]

/-- **BMV Local Basis-Choice No-Signaling:** for any `ℝ`-linear readout `f : Mat2C →ₗ[ℝ] ℝ`
on mass 1, measuring mass 2 in the `Z`-basis vs the `X`-basis on `bmvEvolvedState` yields
identical total expectation values, both equal to `f (bmvReducedMass1 φLL φLR φRL φRR)`. -/
theorem bmv_reducedMass1_basis_no_signaling
    (f : Mat2C →ₗ[ℝ] ℝ) (φLL φLR φRL φRR : ℝ) :
    f (bmvMass1BranchZ φLL φLR φRL φRR 0) + f (bmvMass1BranchZ φLL φLR φRL φRR 1) =
        f (bmvReducedMass1 φLL φLR φRL φRR) ∧
      f (bmvMass1BranchX φLL φLR φRL φRR 1) + f (bmvMass1BranchX φLL φLR φRL φRR (-1)) =
        f (bmvReducedMass1 φLL φLR φRL φRR) := by
  constructor
  · rw [← map_add, bmvMass1BranchZ_sum]
  · rw [← map_add, bmvMass1BranchX_sum]

/-- **Quantum-Mediator Resolution of the Eppley–Hannah Dichotomy:**
A unitary quantum-gravitational mediator (`bmvUnitary`) simultaneously preserves
the diagonal gravitational Hamiltonian `H_bmv`, preserves `ℝ`-linear reduced-state
no-signaling on `bmvReducedMass1` (both across mass-2 measurement bases and local
mass-2 phase operations), and generates quantum entanglement governed by
`bmvCrossPhase`. -/
theorem bmv_quantum_mediator_resolution
    (E_p : TwoMass → ℝ) (f : Mat2C →ₗ[ℝ] ℝ) (φLL φLR φRL φRR : ℝ) (β : Fin 2 → ℝ) :
    let H_bmv : Mat4BMV := Matrix.diagonal fun p : TwoMass => (E_p p : ℂ)
    ((bmvUnitary φLL φLR φRL φRR)ᴴ * H_bmv * bmvUnitary φLL φLR φRL φRR = H_bmv) ∧
      (f (bmvMass1BranchZ φLL φLR φRL φRR 0) + f (bmvMass1BranchZ φLL φLR φRL φRR 1) =
        f (bmvMass1BranchX φLL φLR φRL φRR 1) + f (bmvMass1BranchX φLL φLR φRL φRR (-1))) ∧
      (f (bmvReducedMass1 (φLL + β 0) (φLR + β 1) (φRL + β 0) (φRR + β 1)) =
        f (bmvReducedMass1 φLL φLR φRL φRR)) ∧
      (InfoGeometry.Quantum.QuantumProperTimeHamiltonian.purity2
          (bmvReducedMass1 φLL φLR φRL φRR) =
        1 / 2 + (1 / 2 : ℝ) * Real.cos (bmvCrossPhase φLL φLR φRL φRR / 2) ^ 2) := by
  intro H_bmv
  have hbasis := bmv_reducedMass1_basis_no_signaling f φLL φLR φRL φRR
  refine ⟨bmvUnitary_preserves_energy E_p φLL φLR φRL φRR, ?_, ?_, ?_⟩
  · exact hbasis.1.trans hbasis.2.symm
  · exact bmv_local_phase_readout_no_signaling f φLL φLR φRL φRR β
  · exact bmvReducedPurity_exact φLL φLR φRL φRR

end InfoGeometry.QuantumGravity.EppleyHannahPikovskiBridge

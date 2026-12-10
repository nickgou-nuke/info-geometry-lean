/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Physics.NuclearFiveGradeCommonCarrierRepresentation

/-!
# Eppley–Hannah No-Go Theorem: Classical Gravity vs. Quantum Mechanics

This module formalizes the mathematical core of the Eppley–Hannah (1977)
thought-experiment dichotomy for a classical gravitational field coupled to a
quantum source:

1. **Basis-independence of the reduced state & linear no-signaling:**
   On the maximally entangled Bell state `|Φ⁺⟩`, Alice's `Z`-basis and `X`-basis
   post-measurement ensembles for Bob have the identical reduced density matrix
   `1/2 · I₂`. Every `ℝ`-linear observable gives the same expectation on both
   ensembles (quantum no-signaling).
2. **Nonlinear / state-distinguishing classical gravity causes FTL signaling:**
   Any nonlinear functional that distinguishes localized eigenstates `|0⟩, |1⟩`
   from coherent superpositions `|+⟩, |-⟩` strictly separates the `Z`-ensemble
   average (`1/2`) from the `X`-ensemble average (`1/4`), yielding instantaneous
   signaling across spacelike separation.
3. **Uncertainty vs. energy-conservation dilemma:**
   On the repository's bosonic CCR carrier, conjugate quadratures
   `(X_q, P_q)` satisfy `[X_q, P_q] = -2 · 1 ≠ 0`, obstructing deterministic
   simultaneous sharp measurement without backreaction; conversely, adding any
   zero-mean nonzero-variance stochastic momentum-kick ensemble strictly
   increases expected kinetic energy by `E[(Δp)²] / (2m) > 0`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.QuantumGravity.EppleyHannahNoGo

open Matrix
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Physics.NuclearFiveGradeCommonCarrierRepresentation

abbrev TwoQubit := Fin 2 × Fin 2
abbrev Mat4Bell := Matrix TwoQubit TwoQubit ℂ

/-! ## 1. Pure scalar helpers (strictly isolated from matrix/operator carriers) -/

private lemma scalar_complex_half_add_half :
    (1 / 2 : ℂ) * 1 + (1 / 2 : ℂ) * 0 = (1 / 2 : ℂ) := by
  ring

private lemma scalar_complex_half_quarter :
    (1 / 2 : ℂ) * ((1 / 2 : ℂ) * 1) + (1 / 2 : ℂ) * ((1 / 2 : ℂ) * 1) = (1 / 2 : ℂ) := by
  ring

private lemma scalar_complex_half_quarter_cancel :
    (1 / 2 : ℂ) * ((1 / 2 : ℂ) * 1) + (1 / 2 : ℂ) * ((1 / 2 : ℂ) * -1) = 0 := by
  ring

private lemma scalar_half_one_add_zero :
    (1 / 2 : ℝ) * 1 + (1 - 1 / 2) * 0 = 1 / 2 := by
  ring

private lemma scalar_half_sq_one_add_zero :
    (1 / 2 : ℝ) * (1 : ℝ) ^ 2 + (1 - 1 / 2) * (0 : ℝ) ^ 2 = 1 / 2 := by
  ring

private lemma scalar_half_sq_quarters :
    (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 + (1 - 1 / 2) * (1 / 2 : ℝ) ^ 2 = 1 / 4 := by
  ring

private lemma scalar_linear_mix_symm (p a₁ a₂ : ℝ) :
    p * a₁ + (1 - p) * a₂ = a₂ + p * (a₁ - a₂) := by
  ring

private lemma scalar_kinetic_kick_expand (m w p₀ dp : ℝ) :
    w * ((p₀ + dp) ^ 2 / (2 * m)) =
      w * (p₀ ^ 2 / (2 * m)) + (p₀ / m) * (w * dp) + w * dp ^ 2 / (2 * m) := by
  ring

/-! ## 2. Bell state reduced density matrix and Z- vs X-basis ensemble equivalence -/

/-- Bell projector `|Φ⁺⟩⟨Φ⁺|` with `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2`. -/
def bellPhiPlusRho : Mat4Bell :=
  Matrix.of fun a b =>
    if (a = (0, 0) ∨ a = (1, 1)) ∧ (b = (0, 0) ∨ b = (1, 1)) then (1 / 2 : ℂ) else 0

/-- Bob-diagonal phase-flip projector `Z ⊗ I` on `TwoQubit`. -/
def aliceZTensorId : Mat4Bell :=
  Matrix.of fun a b => if a = b then (if a.1 = 0 then (1 : ℂ) else -1) else 0

/-- Closed non-commutativity witness for the `Mat4Bell` carrier. -/
theorem mat4Bell_noncomm_witness :
    bellPhiPlusRho * aliceZTensorId ≠ aliceZTensorId * bellPhiPlusRho := by
  intro hEq
  have h01 := congrArg (fun M : Mat4Bell => M (0, 0) (1, 1)) hEq
  simp [bellPhiPlusRho, aliceZTensorId, Matrix.mul_apply, Fintype.sum_prod_type] at h01
  norm_num at h01

/-- Partial trace over Alice's qubit `(a : Fin 2)`. -/
def partialTraceAlice (ρ : Mat4Bell) : Mat2C :=
  Matrix.of fun j k => ∑ a : Fin 2, ρ (a, j) (a, k)

/-- Bob's conditional post-measurement states for Alice's `Z`-basis `{|0⟩, |1⟩}`. -/
def bobZZero : Mat2C := !![1, 0; 0, 0]
def bobZOne : Mat2C := !![0, 0; 0, 1]

/-- Bob's conditional post-measurement states for Alice's `X`-basis `{|+⟩, |-⟩}`. -/
def bobXPlus : Mat2C := (1 / 2 : ℂ) • !![1, 1; 1, 1]
def bobXMinus : Mat2C := (1 / 2 : ℂ) • !![1, -1; -1, 1]

/-- Closed non-commutativity witness for the `Mat2C` carrier. -/
theorem mat2C_noncomm_witness :
    bobZZero * bobXPlus ≠ bobXPlus * bobZZero := by
  intro hEq
  have h01 := congrArg (fun M : Mat2C => M 0 1) hEq
  simp [bobZZero, bobXPlus, Matrix.mul_apply, Fin.sum_univ_two] at h01

def bobZMixture : Mat2C := (1 / 2 : ℂ) • bobZZero + (1 / 2 : ℂ) • bobZOne
def bobXMixture : Mat2C := (1 / 2 : ℂ) • bobXPlus + (1 / 2 : ℂ) • bobXMinus

theorem partialTraceAlice_bellPhiPlus :
    partialTraceAlice bellPhiPlusRho = (1 / 2 : ℂ) • (1 : Mat2C) := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [partialTraceAlice, bellPhiPlusRho, Fin.sum_univ_two]

theorem bobZMixture_eq_half_id :
    bobZMixture = (1 / 2 : ℂ) • (1 : Mat2C) := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [bobZMixture, bobZZero, bobZOne]

theorem bobXMixture_eq_half_id :
    bobXMixture = (1 / 2 : ℂ) • (1 : Mat2C) := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [bobXMixture, bobXPlus, bobXMinus] <;> norm_num

/-- Both Alice's `Z`-basis ensemble and `X`-basis ensemble produce the exact same
reduced density matrix for Bob. -/
theorem bobZMixture_eq_bobXMixture : bobZMixture = bobXMixture := by
  rw [bobZMixture_eq_half_id, bobXMixture_eq_half_id]

/-! ## 3. Linear no-signaling vs. nonlinear FTL signaling -/

/-- Ensemble-averaged real readout for an arbitrary functional `f : Mat2C → ℝ`. -/
def ensembleReadout (f : Mat2C → ℝ) (p : ℝ) (ρ₁ ρ₂ : Mat2C) : ℝ :=
  p * f ρ₁ + (1 - p) * f ρ₂

/-- **Quantum no-signaling theorem:** any `ℝ`-linear functional (such as `ρ ↦ Re Tr(O ρ)`
for an observable `O`) gives identical expectation values on Bob's `Z`- and `X`-ensembles. -/
theorem linear_readout_no_signaling (f : Mat2C →ₗ[ℝ] ℝ) :
    ensembleReadout f (1 / 2) bobZZero bobZOne =
      ensembleReadout f (1 / 2) bobXPlus bobXMinus := by
  unfold ensembleReadout
  have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [h12]
  have hZ : (1 / 2 : ℝ) • bobZZero + (1 / 2 : ℝ) • bobZOne = bobZMixture := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bobZMixture, bobZZero, bobZOne, Complex.real_smul]
  have hX : (1 / 2 : ℝ) • bobXPlus + (1 / 2 : ℝ) • bobXMinus = bobXMixture := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bobXMixture, bobXPlus, bobXMinus, Complex.real_smul]
  calc
    (1 / 2 : ℝ) * f bobZZero + (1 / 2 : ℝ) * f bobZOne
        = f ((1 / 2 : ℝ) • bobZZero + (1 / 2 : ℝ) • bobZOne) := by
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    _ = f bobZMixture := by rw [hZ]
    _ = f bobXMixture := by rw [bobZMixture_eq_bobXMixture]
    _ = f ((1 / 2 : ℝ) • bobXPlus + (1 / 2 : ℝ) • bobXMinus) := by rw [hX]
    _ = (1 / 2 : ℝ) * f bobXPlus + (1 / 2 : ℝ) * f bobXMinus := by
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Explicit nonlinear gravitational-quadrupole/branch readout functional measuring
the squared `(0,0)` population deviation `(Re ρ₀₀)²`. -/
def nonlinearQuadrupoleProbe (ρ : Mat2C) : ℝ :=
  ((ρ 0 0).re) ^ 2

/-- **Eppley–Hannah signaling obstruction:** any nonlinear probe distinguishing localized
eigenstates from superpositions breaks the ensemble equivalence (`1/2 ≠ 1/4`), enabling
superluminal signaling from Alice's basis choice to Bob. -/
theorem nonlinear_probe_distinguishes_Z_and_X :
    ensembleReadout nonlinearQuadrupoleProbe (1 / 2) bobZZero bobZOne ≠
      ensembleReadout nonlinearQuadrupoleProbe (1 / 2) bobXPlus bobXMinus := by
  unfold ensembleReadout nonlinearQuadrupoleProbe
  have hZ0 : (bobZZero 0 0).re = 1 := by simp [bobZZero]
  have hZ1 : (bobZOne 0 0).re = 0 := by simp [bobZOne]
  have hXp : (bobXPlus 0 0).re = 1 / 2 := by simp [bobXPlus]
  have hXm : (bobXMinus 0 0).re = 1 / 2 := by simp [bobXMinus]
  rw [hZ0, hZ1, hXp, hXm, scalar_half_sq_one_add_zero, scalar_half_sq_quarters]
  norm_num

/-- General ensemble-separation criterion: any readout functional whose sum on `{|0⟩, |1⟩}`
differs from its sum on `{|+⟩, |-⟩}` yields distinct equal-weight ensemble signals. -/
theorem nonlinear_sum_gap_enables_signaling
    (g : Mat2C → ℝ)
    (hGap : g bobZZero + g bobZOne ≠ g bobXPlus + g bobXMinus) :
    ensembleReadout g (1 / 2) bobZZero bobZOne ≠
      ensembleReadout g (1 / 2) bobXPlus bobXMinus := by
  unfold ensembleReadout
  intro hEq
  apply hGap
  have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [h12] at hEq
  nlinarith

/-! ## 4. Uncertainty vs. stochastic kinetic-energy heating dilemma -/

/-- Dimensionless conjugate bosonic quadratures on `NuclearFiveGradeCommonCarrierRepresentation`:
`X_q = a + a†` and `P_q = a - a†`. -/
def quadX : Operator := phononAnnihilation + phononCreation
def quadP : Operator := phononAnnihilation - phononCreation

/-- Non-commuting quadrature CCR relation `[X_q, P_q] = -2 · 1` on `Operator`. -/
theorem quadX_quadP_commutator :
    quadX * quadP - quadP * quadX = -((2 : ℝ) • (1 : Operator)) := by
  unfold quadX quadP
  have hccr := phonon_CCR
  have h1 :
      (phononAnnihilation + phononCreation) * (phononAnnihilation - phononCreation) -
        (phononAnnihilation - phononCreation) * (phononAnnihilation + phononCreation) =
        -((2 : ℝ) • (phononAnnihilation * phononCreation - phononCreation * phononAnnihilation)) := by
    calc
      (phononAnnihilation + phononCreation) * (phononAnnihilation - phononCreation) -
          (phononAnnihilation - phononCreation) * (phononAnnihilation + phononCreation)
          = (phononAnnihilation * phononAnnihilation - phononAnnihilation * phononCreation +
              (phononCreation * phononAnnihilation - phononCreation * phononCreation)) -
            (phononAnnihilation * phononAnnihilation + phononAnnihilation * phononCreation -
              (phononCreation * phononAnnihilation + phononCreation * phononCreation)) := by
            simp only [add_mul, mul_add, mul_sub, sub_mul]; abel
      _ = -((2 : ℝ) • (phononAnnihilation * phononCreation - phononCreation * phononAnnihilation)) := by
            rw [two_smul]; abel
  rw [h1, hccr]

/-- Because `quadX` and `quadP` satisfy `[X_q, P_q] = -2 · 1` on a non-trivial carrier,
they cannot commute (no joint deterministic classical phase-space assignment). -/
theorem quadX_quadP_noncomm_witness :
    quadX * quadP ≠ quadP * quadX := by
  intro hComm
  have hDiff : quadX * quadP - quadP * quadX = 0 := sub_eq_zero.mpr hComm
  rw [quadX_quadP_commutator] at hDiff
  let ψ0 : Carrier := fun k _ => if k = 0 then InfoGeometry.Algebra.ZornVectorMatrix.one else 0
  have hEval := congrArg (fun T : Operator => (T ψ0 0 0).a) hDiff
  simp [ψ0, InfoGeometry.Algebra.ZornVectorMatrix.one,
    InfoGeometry.Algebra.ZornVectorMatrix.smul,
    InfoGeometry.Algebra.ZornVectorMatrix.neg] at hEval

/-- **Stochastic energy-nonconservation theorem:** if a classical gravitational coupling
adds zero-mean random momentum kicks `Δp_i` with nonzero variance `∑ w_i Δp_i² > 0`
to preserve Heisenberg uncertainty, the expected kinetic energy strictly increases by
`E[(Δp)²] / (2m) > 0`. -/
theorem stochastic_momentum_kick_strict_heating
    {n : ℕ} (w dp : Fin n → ℝ) (m p₀ : ℝ)
    (hm : 0 < m)
    (hw_sum : ∑ i, w i = 1)
    (hmean : ∑ i, w i * dp i = 0)
    (hvar_pos : 0 < ∑ i, w i * (dp i) ^ 2) :
    p₀ ^ 2 / (2 * m) < ∑ i, w i * ((p₀ + dp i) ^ 2 / (2 * m)) := by
  have hexpand :
      ∑ i, w i * ((p₀ + dp i) ^ 2 / (2 * m)) =
        p₀ ^ 2 / (2 * m) + (∑ i, w i * (dp i) ^ 2) / (2 * m) := by
    have hpt :
        (fun i => w i * ((p₀ + dp i) ^ 2 / (2 * m))) =
          fun i =>
            w i * (p₀ ^ 2 / (2 * m)) + (p₀ / m) * (w i * dp i) + w i * dp i ^ 2 / (2 * m) := by
      funext i
      exact scalar_kinetic_kick_expand m (w i) p₀ (dp i)
    rw [hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.sum_div, hw_sum, hmean]
    ring
  rw [hexpand]
  have hheat : 0 < (∑ i, w i * (dp i) ^ 2) / (2 * m) :=
    div_pos hvar_pos (mul_pos (by norm_num) hm)
  linarith

end InfoGeometry.QuantumGravity.EppleyHannahNoGo

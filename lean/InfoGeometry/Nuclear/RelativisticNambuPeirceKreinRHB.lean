/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Relativistic Nambu–Gor'kov `(++, -+, +-, --)` Peirce Decomposition & Doubled-Real Krein RHB

Formalizes the three algebraic layers connecting Dirac–Walecka nuclear matter to Relativistic
Hartree–Bogoliubov (RHB) Nambu space and doubled-real Krein geometry:

1. **Four Complete Orthogonal `(++, -+, +-, --)` Peirce Projectors (`NambuDiracPeirce`)**:
   - Commuting involutions `beta4 = diag(1, -1, 1, -1)` and `tauZ4 = diag(1, 1, -1, -1)` in
     `Matrix (Fin 4) (Fin 4) A` produce four idempotents `pPP, pMP, pPM, pMM` that are mutually
     orthogonal and sum to `1`.
2. **`C`-Parity RHB Block Operator & `π = ±1` Pairing Selection Rules (`RHBPairingSelection`)**:
   - Spatial parity invariance `beta2 * Δ * beta2 = Δ` forces `Δ_{+-} = Δ_{-+} = 0` (`0⁺` pairing),
     whereas parity-breaking octupole/chiral pairing `beta2 * Δ * beta2 = -Δ` forces
     `Δ_{++} = Δ_{--} = 0`.
   - `rhbBlock4` encodes universal scalar mass `M + S` and opposite-sign vector potential
     `±(V - λ)` with exact Nambu diagonal trace cancellation.
3. **Doubled-Real Krein Embedding `(J, η, K)` & Para-Kähler Polarization (`DoubledRealKreinRHB`)**:
   - On `Matrix (Fin 2) (Fin 2) A`, `J_doubled^2 = -1`, `[J_doubled, Φ(a, b)] = 0`, and
     `K_parakahler η = J_doubled * eta_doubled η * eta_conj` satisfies `K^2 = +1` whenever
     `η^2 = 1`, alongside the standard (`2 * a`) and Krein-twisted (`2 * η * a`) trace identities.
-/

set_option autoImplicit false

namespace InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB

/-! ## Section 1: Four Orthogonal `(++, -+, +-, --)` Nambu–Dirac Peirce Idempotents -/

section NambuDiracPeirce

variable {A : Type*} [Ring A]

/-- Dirac `β = diag(I, -I) ⊗ I_2` involution on 4-block Nambu–Dirac space. -/
def beta4 : Matrix (Fin 4) (Fin 4) A :=
  !![1, 0, 0, 0;
     0, -1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, -1]

/-- Nambu `τ_z = I_2 ⊗ diag(I, -I)` particle/hole involution on 4-block Nambu–Dirac space. -/
def tauZ4 : Matrix (Fin 4) (Fin 4) A :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, -1, 0;
     0, 0, 0, -1]

def pPP : Matrix (Fin 4) (Fin 4) A :=
  !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

def pMP : Matrix (Fin 4) (Fin 4) A :=
  !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

def pPM : Matrix (Fin 4) (Fin 4) A :=
  !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]

def pMM : Matrix (Fin 4) (Fin 4) A :=
  !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]

@[simp] theorem beta4_sq : (beta4 : Matrix (Fin 4) (Fin 4) A) * beta4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [beta4, Matrix.mul_apply, Fin.sum_univ_four]

@[simp] theorem tauZ4_sq : (tauZ4 : Matrix (Fin 4) (Fin 4) A) * tauZ4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tauZ4, Matrix.mul_apply, Fin.sum_univ_four]

theorem beta4_comm_tauZ4 :
    (beta4 : Matrix (Fin 4) (Fin 4) A) * tauZ4 = tauZ4 * beta4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [beta4, tauZ4, Matrix.mul_apply, Fin.sum_univ_four]

@[simp] theorem pPP_sq : (pPP : Matrix (Fin 4) (Fin 4) A) * pPP = pPP := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pPP, Matrix.mul_apply, Fin.sum_univ_four]

@[simp] theorem pMP_sq : (pMP : Matrix (Fin 4) (Fin 4) A) * pMP = pMP := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pMP, Matrix.mul_apply, Fin.sum_univ_four]

@[simp] theorem pPM_sq : (pPM : Matrix (Fin 4) (Fin 4) A) * pPM = pPM := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pPM, Matrix.mul_apply, Fin.sum_univ_four]

@[simp] theorem pMM_sq : (pMM : Matrix (Fin 4) (Fin 4) A) * pMM = pMM := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pMM, Matrix.mul_apply, Fin.sum_univ_four]

theorem peirce4_ortho :
    (pPP : Matrix (Fin 4) (Fin 4) A) * pMP = 0 ∧
    (pPP : Matrix (Fin 4) (Fin 4) A) * pPM = 0 ∧
    (pPP : Matrix (Fin 4) (Fin 4) A) * pMM = 0 ∧
    (pMP : Matrix (Fin 4) (Fin 4) A) * pPM = 0 ∧
    (pMP : Matrix (Fin 4) (Fin 4) A) * pMM = 0 ∧
    (pPM : Matrix (Fin 4) (Fin 4) A) * pMM = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pPP, pMP, pPM, pMM, Matrix.mul_apply, Fin.sum_univ_four])

theorem peirce4_complete :
    (pPP : Matrix (Fin 4) (Fin 4) A) + pMP + pPM + pMM = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pPP, pMP, pPM, pMM]

/-- Explicit `4 × 4` matrix noncommutativity witness confirming noncommutative carrier semantics. -/
theorem nambu4_matrix_noncomm_witness {A : Type*} [Ring A] [Nontrivial A] :
    ∃ X Y : Matrix (Fin 4) (Fin 4) A, X * Y ≠ Y * X := by
  refine ⟨!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
          !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) A => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_four] at h01

end NambuDiracPeirce

/-! ## Section 2: `C`-Parity RHB Operator & `π = ±1` Pairing Selection Rules -/

section RHBPairingSelection

def beta2 {A : Type*} [Ring A] : Matrix (Fin 2) (Fin 2) A :=
  !![1, 0; 0, -1]

def pairingBlock {A : Type*} [Ring A] (dpp dpm dmp dmm : A) : Matrix (Fin 2) (Fin 2) A :=
  !![dpp, dpm; dmp, dmm]

private lemma eq_zero_of_two_smul_eq_zero {A : Type*} [Ring A] [Algebra ℝ A] {x : A}
    (h : x + x = 0) : x = 0 := by
  have h2 : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    exact h
  have h1 := congrArg (fun z : A => (1 / 2 : ℝ) • z) h2
  rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, smul_zero] at h1
  exact h1

/-- Parity-conserving `0⁺` pairing (`β Δ β = Δ`) annihilates off-diagonal Dirac blocks
`Δ_{+-}` and `Δ_{-+}`. -/
theorem pairing_even_parity_offdiag_zero {A : Type*} [Ring A] [Algebra ℝ A]
    {dpp dpm dmp dmm : A}
    (heven : beta2 * pairingBlock dpp dpm dmp dmm * beta2 = pairingBlock dpp dpm dmp dmm) :
    dpm = 0 ∧ dmp = 0 := by
  have h01 := congrArg (fun M => M 0 1) heven
  have h10 := congrArg (fun M => M 1 0) heven
  simp [beta2, pairingBlock, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
  have hdpm : dpm + dpm = 0 :=
    ((neg_add_cancel dpm).symm.trans (congrArg (· + dpm) h01)).symm
  have hdmp : dmp + dmp = 0 :=
    ((neg_add_cancel dmp).symm.trans (congrArg (· + dmp) h10)).symm
  exact ⟨eq_zero_of_two_smul_eq_zero hdpm, eq_zero_of_two_smul_eq_zero hdmp⟩

/-- Parity-breaking octupole / chiral pairing (`β Δ β = -Δ`) annihilates diagonal Dirac blocks
`Δ_{++}` and `Δ_{--}`. -/
theorem pairing_odd_parity_diag_zero {A : Type*} [Ring A] [Algebra ℝ A]
    {dpp dpm dmp dmm : A}
    (hodd : beta2 * pairingBlock dpp dpm dmp dmm * beta2 = -pairingBlock dpp dpm dmp dmm) :
    dpp = 0 ∧ dmm = 0 := by
  have h00 := congrArg (fun M => M 0 0) hodd
  have h11 := congrArg (fun M => M 1 1) hodd
  simp [beta2, pairingBlock, Matrix.mul_apply, Fin.sum_univ_two] at h00 h11
  have hdpp : dpp + dpp = 0 := by
    calc
      dpp + dpp = dpp - (-dpp) := by abel
      _ = 0 := sub_eq_zero.mpr h00
  have hdmm : dmm + dmm = 0 := by
    calc
      dmm + dmm = dmm - (-dmm) := by abel
      _ = 0 := sub_eq_zero.mpr h11
  exact ⟨eq_zero_of_two_smul_eq_zero hdpp, eq_zero_of_two_smul_eq_zero hdmm⟩

/-- 4-block Nambu–Dirac RHB operator with universal scalar attraction `S` (`Sᶜ = +S`) and
`C`-odd vector potential `V - λ` (`(V - λ)ᶜ = -(V - λ)`). -/
def rhbBlock4 {A : Type*} [Ring A] [StarRing A] (M S V lam sp dpp dpm dmp dmm : A) :
    Matrix (Fin 4) (Fin 4) A :=
  !![M + S + (V - lam), sp,                dpp,           dpm;
     sp,                -(M + S) + (V - lam), dmp,          dmm;
     star dpp,          star dmp,          -(M + S) - (V - lam), -sp;
     star dpm,          star dmm,          -sp,           M + S - (V - lam)]

/-- Exact Nambu diagonal trace cancellation across `(++, -+, +-, --)`:
particle and hole `M + S` and `V - λ` shifts sum identically to zero. -/
theorem rhbBlock4_diag_sum_zero {A : Type*} [Ring A] [StarRing A]
    (M S V lam sp dpp dpm dmp dmm : A) :
    let H := rhbBlock4 M S V lam sp dpp dpm dmp dmm
    H 0 0 + H 1 1 + H 2 2 + H 3 3 = 0 := by
  intro H
  simp [H, rhbBlock4]
  noncomm_ring

end RHBPairingSelection

/-! ## Section 3: Doubled-Real Krein Embedding `(J, η, K)` & Para-Kähler Polarization -/

section DoubledRealKreinRHB

variable {A : Type*} [Ring A]

def doubledReal (a b : A) : Matrix (Fin 2) (Fin 2) A :=
  !![a, -b; b, a]

def J_doubled : Matrix (Fin 2) (Fin 2) A :=
  !![0, -1; 1, 0]

def eta_doubled (η : A) : Matrix (Fin 2) (Fin 2) A :=
  !![η, 0; 0, η]

def eta_conj : Matrix (Fin 2) (Fin 2) A :=
  !![1, 0; 0, -1]

def K_parakahler (η : A) : Matrix (Fin 2) (Fin 2) A :=
  J_doubled * eta_doubled η * eta_conj

theorem J_doubled_sq : (J_doubled : Matrix (Fin 2) (Fin 2) A) * J_doubled = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J_doubled, Matrix.mul_apply, Fin.sum_univ_two]

theorem J_doubled_comm_doubledReal (a b : A) :
    J_doubled * doubledReal a b = doubledReal a b * J_doubled := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J_doubled, doubledReal, Matrix.mul_apply, Fin.sum_univ_two]

theorem eta_doubled_sq {η : A} (hη : η * η = 1) :
    eta_doubled η * eta_doubled η = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eta_doubled, Matrix.mul_apply, Fin.sum_univ_two, hη]

theorem eta_doubled_comm_J (η : A) :
    eta_doubled η * J_doubled = J_doubled * eta_doubled η := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eta_doubled, J_doubled, Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact para-Kähler split-quaternion polarization `K = J * η_doubled * η_conj` satisfies
`K² = +I` whenever `η² = 1`. -/
theorem K_parakahler_sq {η : A} (hη : η * η = 1) :
    K_parakahler η * K_parakahler η = 1 := by
  have hK : K_parakahler η = !![0, η; η, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K_parakahler, J_doubled, eta_doubled, eta_conj, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hK]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hη]

/-- Standard doubled-real block trace recovers `2 * a` (baryon number / vector charge). -/
theorem doubledReal_diag_trace (a b : A) :
    doubledReal a b 0 0 + doubledReal a b 1 1 = 2 * a := by
  simp [doubledReal]
  noncomm_ring

/-- Krein-twisted doubled-real block trace recovers `2 * (η * a)` (scalar mass condensate). -/
theorem doubledReal_krein_diag_trace (η a b : A) :
    (eta_doubled η * doubledReal a b) 0 0 + (eta_doubled η * doubledReal a b) 1 1 =
      2 * (η * a) := by
  simp [eta_doubled, doubledReal, Matrix.mul_apply, Fin.sum_univ_two]
  noncomm_ring

/-- Explicit `2 × 2` matrix noncommutativity witness confirming noncommutative carrier semantics. -/
theorem doubledReal_matrix_noncomm_witness {A : Type*} [Ring A] [Nontrivial A] :
    ∃ X Y : Matrix (Fin 2) (Fin 2) A, X * Y ≠ Y * X := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

end DoubledRealKreinRHB

section HugenholtzVanHoveSaturation

/-- Exact thermodynamic pressure identity `ρ² d/dρ (ε(ρ) / ρ) = ρ dε/dρ - ε(ρ)`
for any differentiable energy density `ε(ρ)` at nonzero baryon density `ρ ≠ 0`. -/
theorem hvh_pressure_eq_euler {ε : ℝ → ℝ} {ρ : ℝ}
    (hdiff : DifferentiableAt ℝ ε ρ) (hρ : ρ ≠ 0) :
    ρ ^ 2 * deriv (fun r => ε r / r) ρ = ρ * deriv ε ρ - ε ρ := by
  have hd : HasDerivAt (fun r => ε r / r) ((deriv ε ρ * ρ - ε ρ * 1) / ρ ^ 2) ρ :=
    hdiff.hasDerivAt.div (hasDerivAt_id ρ) hρ
  rw [hd.deriv]
  field_simp [hρ]

/-- **Hugenholtz–Van Hove Zero-Pressure Saturation Identity**:
at nonzero density `ρ ≠ 0` where `ε` is differentiable, nuclear matter pressure vanishes
(`d/dρ (ε(ρ)/ρ) = 0`) if and only if the Fermi energy equals the energy per nucleon
(`dε/dρ = ε(ρ)/ρ`). -/
theorem hvh_zero_pressure_saturation_iff {ε : ℝ → ℝ} {ρ : ℝ}
    (hdiff : DifferentiableAt ℝ ε ρ) (hρ : ρ ≠ 0) :
    deriv (fun r => ε r / r) ρ = 0 ↔ deriv ε ρ = ε ρ / ρ := by
  have hp := hvh_pressure_eq_euler hdiff hρ
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  constructor
  · intro hsat
    rw [hsat, mul_zero] at hp
    have hmul : ρ * deriv ε ρ = ε ρ := by linarith
    calc deriv ε ρ = (ρ * deriv ε ρ) / ρ := by field_simp [hρ]
      _ = ε ρ / ρ := by rw [hmul]
  · intro hfermi
    have hmul : ρ * deriv ε ρ - ε ρ = 0 := by
      rw [hfermi, mul_div_cancel₀ _ hρ, sub_self]
    rw [hmul] at hp
    exact (mul_eq_zero.mp hp).resolve_left hρ2

/-- At Dirac–Walecka saturation (`d/dρ (ε(ρ)/ρ) = 0`), the binding energy per nucleon
identically equals the relativistic Fermi energy `eFermi = dε/dρ`. -/
theorem hvh_dirac_walecka_fermi_saturation {ε : ℝ → ℝ} {ρ eFermi : ℝ}
    (hdiff : DifferentiableAt ℝ ε ρ) (hρ : ρ ≠ 0)
    (hsat : deriv (fun r => ε r / r) ρ = 0) (hfermi : deriv ε ρ = eFermi) :
    ε ρ / ρ = eFermi := by
  rw [← hfermi]
  exact ((hvh_zero_pressure_saturation_iff hdiff hρ).mp hsat).symm

/-- **Walecka Scalar-Meson Rearrangement Cancellation:**
when the scalar field satisfies the stationary Klein–Gordon equation `dε_dσ = 0`,
the chain-rule derivative of the total RMF energy density collapses directly to the
Dirac Fermi energy `E_F_kin + Σ₀`. -/
theorem walecka_scalar_rearrangement_hvh
    (ε : ℝ → ℝ) (E_F_kin dε_dσ σ_prime Sigma0 ρ₀ : ℝ)
    (h_chain : HasDerivAt ε (E_F_kin + dε_dσ * σ_prime + Sigma0) ρ₀)
    (h_meson_eom : dε_dσ = 0) :
    HasDerivAt ε (E_F_kin + Sigma0) ρ₀ := by
  refine h_chain.congr_deriv ?_
  rw [h_meson_eom]
  ring

end HugenholtzVanHoveSaturation

end InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB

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
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Complex.Module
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

/-! ## Section 4: Explicit $M_{4N}(\mathbb{R})$ Krein–Majorana Block Packing & Cayley Coset Preservation -/

section KreinMajorana4NPacking

open Matrix

/-- Explicit Krein–Majorana realification packing
`Φ(A + i B) = [[A, -B], [B, A]]` from `M_d(ℂ)` into `M_{2d}(ℝ)` (for `d = 2N`, this is `M_{4N}(ℝ)`). -/
def kreinMajoranaPack {ι : Type*} (X : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (X.map Complex.re) (-(X.map Complex.im)) (X.map Complex.im) (X.map Complex.re)

/-- Explicit `M_{2N}(ℂ) → M_{4N}(ℝ)` Krein–Majorana block packing on Nambu space `Fin (2 * N)`. -/
def phi4N (N : ℕ) (X : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ) :
    Matrix (Fin (2 * N) ⊕ Fin (2 * N)) (Fin (2 * N) ⊕ Fin (2 * N)) ℝ :=
  kreinMajoranaPack X

/-- Real complex structure `J = [[0, -I], [I, 0]]` on doubled space `ι ⊕ ι`. -/
def J_pack {ι : Type*} [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks 0 (-1) 1 0

/-- Real complex structure `J_{4N}` on `M_{4N}(ℝ)` (`Fin (2 * N) ⊕ Fin (2 * N)`). -/
def J_4N (N : ℕ) : Matrix (Fin (2 * N) ⊕ Fin (2 * N)) (Fin (2 * N) ⊕ Fin (2 * N)) ℝ :=
  J_pack

@[simp]
theorem kreinMajoranaPack_zero {ι : Type*} :
    kreinMajoranaPack (0 : Matrix ι ι ℂ) = 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [kreinMajoranaPack]

@[simp]
theorem kreinMajoranaPack_one {ι : Type*} [DecidableEq ι] :
    kreinMajoranaPack (1 : Matrix ι ι ℂ) = 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [kreinMajoranaPack, Matrix.one_apply]
  all_goals split_ifs <;> simp

theorem kreinMajoranaPack_add {ι : Type*} (X Y : Matrix ι ι ℂ) :
    kreinMajoranaPack (X + Y) = kreinMajoranaPack X + kreinMajoranaPack Y := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [kreinMajoranaPack, add_comm]

theorem kreinMajoranaPack_sub {ι : Type*} (X Y : Matrix ι ι ℂ) :
    kreinMajoranaPack (X - Y) = kreinMajoranaPack X - kreinMajoranaPack Y := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [kreinMajoranaPack, sub_eq_add_neg, add_comm]

theorem kreinMajoranaPack_neg {ι : Type*} (X : Matrix ι ι ℂ) :
    kreinMajoranaPack (-X) = -kreinMajoranaPack X := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [kreinMajoranaPack]

theorem kreinMajoranaPack_smul_real {ι : Type*} (c : ℝ) (X : Matrix ι ι ℂ) :
    kreinMajoranaPack (c • X) = c • kreinMajoranaPack X := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [kreinMajoranaPack]

private lemma complex_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ k ∈ s, f k).re = ∑ k ∈ s, (f k).re := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

private lemma complex_im_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ k ∈ s, f k).im = ∑ k ∈ s, (f k).im := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

theorem kreinMajoranaPack_mul {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℂ) :
    kreinMajoranaPack (X * Y) = kreinMajoranaPack X * kreinMajoranaPack Y := by
  rw [kreinMajoranaPack, kreinMajoranaPack, kreinMajoranaPack, Matrix.fromBlocks_multiply]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp only [fromBlocks_apply₁₁, Matrix.map_apply, Matrix.mul_apply, complex_re_sum,
      Complex.mul_re, Finset.sum_sub_distrib, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_neg,
      Matrix.neg_mul]
    ring
  · simp only [fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.map_apply, Matrix.mul_apply,
      complex_im_sum, Complex.mul_im, Finset.sum_add_distrib, Matrix.add_apply, Matrix.mul_neg,
      Matrix.neg_mul]
    ring
  · simp only [fromBlocks_apply₂₁, Matrix.map_apply, Matrix.mul_apply, complex_im_sum,
      Complex.mul_im, Finset.sum_add_distrib, Matrix.add_apply]
    ring
  · simp only [fromBlocks_apply₂₂, Matrix.map_apply, Matrix.mul_apply, complex_re_sum,
      Complex.mul_re, Finset.sum_sub_distrib, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_neg,
      Matrix.neg_mul]
    ring

theorem kreinMajoranaPack_injective {ι : Type*} :
    Function.Injective (kreinMajoranaPack (ι := ι)) := by
  intro X Y hXY
  ext i j
  have hre := congrFun (congrFun hXY (Sum.inl i)) (Sum.inl j)
  have him := congrFun (congrFun hXY (Sum.inr i)) (Sum.inl j)
  simp only [kreinMajoranaPack, fromBlocks_apply₁₁, fromBlocks_apply₂₁, Matrix.map_apply] at hre him
  exact Complex.ext hre him

/-- `kreinMajoranaPack` as an injective unital `ℝ`-algebra homomorphism
`M_d(ℂ) →ₐ[ℝ] M_{2d}(ℝ)`. -/
def kreinMajoranaPackHom {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ →ₐ[ℝ] Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ where
  toFun := kreinMajoranaPack
  map_one' := kreinMajoranaPack_one
  map_mul' := kreinMajoranaPack_mul
  map_zero' := kreinMajoranaPack_zero
  map_add' := kreinMajoranaPack_add
  commutes' r := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [kreinMajoranaPack, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
    all_goals split_ifs <;> simp

/-- Explicit `ℝ`-algebra monomorphism `Φ_{4N} : M_{2N}(ℂ) →ₐ[ℝ] M_{4N}(ℝ)`. -/
def phi4NHom (N : ℕ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ →ₐ[ℝ]
      Matrix (Fin (2 * N) ⊕ Fin (2 * N)) (Fin (2 * N) ⊕ Fin (2 * N)) ℝ :=
  kreinMajoranaPackHom

theorem phi4NHom_apply (N : ℕ) (X : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ) :
    phi4NHom N X = phi4N N X := rfl

theorem phi4NHom_injective (N : ℕ) : Function.Injective (phi4NHom N) :=
  kreinMajoranaPack_injective

/-- Star-to-transpose preservation `Φ(X†) = Φ(X)ᵀ`. -/
theorem kreinMajoranaPack_conjTranspose {ι : Type*} (X : Matrix ι ι ℂ) :
    kreinMajoranaPack Xᴴ = (kreinMajoranaPack X)ᵀ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [kreinMajoranaPack, Matrix.conjTranspose_apply, Matrix.transpose_apply]

theorem kreinMajoranaPack_star {ι : Type*} (X : Matrix ι ι ℂ) :
    kreinMajoranaPack (star X) = (kreinMajoranaPack X)ᵀ := by
  rw [Matrix.star_eq_conjTranspose]
  exact kreinMajoranaPack_conjTranspose X

/-- Exact agreement of `kreinMajoranaPack` on `A + i B` with the `doubledReal A B` block entries. -/
theorem kreinMajoranaPack_eq_doubledReal_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) :
    let X : Matrix ι ι ℂ := A.map Complex.ofReal + Complex.I • B.map Complex.ofReal
    (kreinMajoranaPack X).toBlocks₁₁ = doubledReal A B 0 0 ∧
    (kreinMajoranaPack X).toBlocks₁₂ = doubledReal A B 0 1 ∧
    (kreinMajoranaPack X).toBlocks₂₁ = doubledReal A B 1 0 ∧
    (kreinMajoranaPack X).toBlocks₂₂ = doubledReal A B 1 1 := by
  intro X
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
    simp [X, kreinMajoranaPack, doubledReal]

@[simp]
theorem J_pack_sq {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (J_pack : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) * J_pack = -1 := by
  rw [J_pack, Matrix.fromBlocks_multiply]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.one_apply]

@[simp]
theorem J_4N_sq (N : ℕ) : (J_4N N) * (J_4N N) = -1 :=
  J_pack_sq

@[simp]
theorem J_pack_transpose {ι : Type*} [DecidableEq ι] :
    (J_pack : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)ᵀ = -J_pack := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [J_pack, Matrix.transpose_apply, Matrix.one_apply, eq_comm]

@[simp]
theorem J_4N_transpose (N : ℕ) : (J_4N N)ᵀ = -J_4N N :=
  J_pack_transpose

/-- Complex structure `J` commutes with every packed matrix `Φ(X)`. -/
theorem J_pack_comm_kreinMajoranaPack {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) :
    J_pack * kreinMajoranaPack X = kreinMajoranaPack X * J_pack := by
  simp only [J_pack, kreinMajoranaPack, Matrix.fromBlocks_multiply, Matrix.neg_mul,
    Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one, zero_mul, mul_zero, zero_add, add_zero]

/-- Complex scalar `i` acts via left multiplication by `J` under `Φ`. -/
theorem kreinMajoranaPack_smul_I {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) :
    kreinMajoranaPack (Complex.I • X) = J_pack * kreinMajoranaPack X := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [kreinMajoranaPack, J_pack, Matrix.fromBlocks_multiply]

/-- Hermitian matrices (`X† = X`) pack to real symmetric matrices (`Φ(X)ᵀ = Φ(X)`). -/
theorem kreinMajoranaPack_hermitian_symm {ι : Type*}
    {X : Matrix ι ι ℂ} (hX : Xᴴ = X) :
    (kreinMajoranaPack X)ᵀ = kreinMajoranaPack X := by
  rw [← kreinMajoranaPack_conjTranspose, hX]

/-- Skew-Hermitian matrices (`X† = -X`) pack to real skew-symmetric matrices (`Φ(X)ᵀ = -Φ(X)`). -/
theorem kreinMajoranaPack_skewHermitian_skew {ι : Type*}
    {X : Matrix ι ι ℂ} (hX : Xᴴ = -X) :
    (kreinMajoranaPack X)ᵀ = -kreinMajoranaPack X := by
  rw [← kreinMajoranaPack_conjTranspose, hX, kreinMajoranaPack_neg]

/-- **Parity & $D_2$ Signature Coset Preservation under Cayley Retraction in $M_{4N}(\mathbb{R})$:**
for any skew-symmetric generator `K` (`Kᵀ = -K`) commuting with `J_{4N}`, a parity/`D₂` involution
`S` (`S² = 1, Sᵀ = S`), and particle-hole involution `Σₓ` (`Σₓ² = 1, Σₓᵀ = Σₓ`), the rational Cayley
retraction `C = (1 - K) (1 + K)⁻¹` is orthogonal, `J_{4N}`-commuting, `S`-commuting, and
`Σₓ`-commuting, so `R' = C R Cᵀ` preserves idempotency, symmetry, complex structure, the
`O(4N)/U(2N)` Bogoliubov coset `Σₓ R Σₓ = 1 - R`, and the parity/`D₂` sector `[S, R] = 0`. -/
theorem phi4N_cayley_preserves_parity_and_d2_coset (N : ℕ)
    {K inv1pK S Sigma_x R : Matrix (Fin (2 * N) ⊕ Fin (2 * N)) (Fin (2 * N) ⊕ Fin (2 * N)) ℝ}
    (hK_skew : Kᵀ = -K)
    (hL : inv1pK * (1 + K) = 1) (hR_inv : (1 + K) * inv1pK = 1)
    (hJK : J_4N N * K = K * J_4N N)
    (hS_symm : Sᵀ = S) (hSK : S * K = K * S)
    (hSig_symm : Sigma_xᵀ = Sigma_x)
    (hSigK : Sigma_x * K = K * Sigma_x)
    (hR_idem : R * R = R) (hR_symm : Rᵀ = R)
    (hJR : J_4N N * R = R * J_4N N)
    (hSR : S * R = R * S)
    (hBog : Sigma_x * R * Sigma_x = 1 - R) :
    let C := (1 - K) * inv1pK
    let R' := C * R * Cᵀ
    C * Cᵀ = 1 ∧ Cᵀ * C = 1 ∧
    S * C = C * S ∧
    J_4N N * C = C * J_4N N ∧
    R' * R' = R' ∧ R'ᵀ = R' ∧
    J_4N N * R' = R' * J_4N N ∧
    S * R' = R' * S ∧
    Sigma_x * R' * Sigma_x = 1 - R' := by
  intro C R'
  have hcomm_inv : (1 - K) * inv1pK = inv1pK * (1 - K) := by
    have h1 : (1 + K) * (1 - K) = (1 - K) * (1 + K) := by noncomm_ring
    calc (1 - K) * inv1pK = (inv1pK * (1 + K)) * ((1 - K) * inv1pK) := by rw [hL, one_mul]
      _ = inv1pK * ((1 + K) * (1 - K)) * inv1pK := by simp only [mul_assoc]
      _ = inv1pK * ((1 - K) * (1 + K)) * inv1pK := by rw [h1]
      _ = inv1pK * (1 - K) * ((1 + K) * inv1pK) := by simp only [mul_assoc]
      _ = inv1pK * (1 - K) := by rw [hR_inv, mul_one]
  have hinv_T_L : (1 - K) * inv1pKᵀ = 1 := by
    have h := congrArg Matrix.transpose hL
    simpa [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one, hK_skew,
      sub_eq_add_neg] using h
  have hinv_T_R : inv1pKᵀ * (1 - K) = 1 := by
    have h := congrArg Matrix.transpose hR_inv
    simpa [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one, hK_skew,
      sub_eq_add_neg] using h
  have hC_alt : C = inv1pK * (1 - K) := hcomm_inv
  have hCT : Cᵀ = inv1pKᵀ * (1 + K) := by
    calc Cᵀ = ((1 - K) * inv1pK)ᵀ := rfl
      _ = inv1pKᵀ * (1 - K)ᵀ := Matrix.transpose_mul (1 - K) inv1pK
      _ = inv1pKᵀ * (1 + K) := by rw [Matrix.transpose_sub, Matrix.transpose_one, hK_skew,
            sub_neg_eq_add]
  have hCCt : C * Cᵀ = 1 := by
    calc C * Cᵀ = (inv1pK * (1 - K)) * (inv1pKᵀ * (1 + K)) :=
          congrArg₂ (· * ·) hC_alt hCT
      _ = inv1pK * ((1 - K) * inv1pKᵀ) * (1 + K) := by noncomm_ring
      _ = inv1pK * (1 + K) := by rw [hinv_T_L, mul_one]
      _ = 1 := hL
  have hCtC : Cᵀ * C = 1 := by
    calc Cᵀ * C = (inv1pKᵀ * (1 + K)) * (inv1pK * (1 - K)) :=
          congrArg₂ (· * ·) hCT hC_alt
      _ = inv1pKᵀ * ((1 + K) * inv1pK) * (1 - K) := by noncomm_ring
      _ = inv1pKᵀ * (1 - K) := by rw [hR_inv, mul_one]
      _ = 1 := hinv_T_R
  have hcomm_C : ∀ {A : Matrix (Fin (2 * N) ⊕ Fin (2 * N)) (Fin (2 * N) ⊕ Fin (2 * N)) ℝ},
      A * K = K * A → A * C = C * A := by
    intro A hAK
    have hA_1pK : (1 + K) * A = A * (1 + K) := by
      calc (1 + K) * A = A + K * A := by noncomm_ring
        _ = A + A * K := by rw [← hAK]
        _ = A * (1 + K) := by noncomm_ring
    have hA_inv : A * inv1pK = inv1pK * A := by
      calc A * inv1pK = (inv1pK * (1 + K)) * A * inv1pK := by rw [hL, one_mul]
        _ = inv1pK * ((1 + K) * A) * inv1pK := by simp only [mul_assoc]
        _ = inv1pK * (A * (1 + K)) * inv1pK := by rw [hA_1pK]
        _ = inv1pK * A * ((1 + K) * inv1pK) := by simp only [mul_assoc]
        _ = inv1pK * A := by rw [hR_inv, mul_one]
    have hA_1mK : A * (1 - K) = (1 - K) * A := by
      calc A * (1 - K) = A - A * K := by noncomm_ring
        _ = A - K * A := by rw [hAK]
        _ = (1 - K) * A := by noncomm_ring
    dsimp [C]
    calc A * ((1 - K) * inv1pK) = (A * (1 - K)) * inv1pK := by simp only [mul_assoc]
      _ = ((1 - K) * A) * inv1pK := by rw [hA_1mK]
      _ = (1 - K) * (A * inv1pK) := by simp only [mul_assoc]
      _ = (1 - K) * (inv1pK * A) := by rw [hA_inv]
      _ = ((1 - K) * inv1pK) * A := by simp only [mul_assoc]
  have hSC : S * C = C * S := hcomm_C hSK
  have hJC : J_4N N * C = C * J_4N N := hcomm_C hJK
  have hSigC : Sigma_x * C = C * Sigma_x := hcomm_C hSigK
  have hCtS : Cᵀ * S = S * Cᵀ := by
    calc Cᵀ * S = Cᵀ * Sᵀ := by rw [hS_symm]
      _ = (S * C)ᵀ := (Matrix.transpose_mul S C).symm
      _ = (C * S)ᵀ := by rw [hSC]
      _ = Sᵀ * Cᵀ := Matrix.transpose_mul C S
      _ = S * Cᵀ := by rw [hS_symm]
  have hCtSig : Cᵀ * Sigma_x = Sigma_x * Cᵀ := by
    calc Cᵀ * Sigma_x = Cᵀ * Sigma_xᵀ := by rw [hSig_symm]
      _ = (Sigma_x * C)ᵀ := (Matrix.transpose_mul Sigma_x C).symm
      _ = (C * Sigma_x)ᵀ := by rw [hSigC]
      _ = Sigma_xᵀ * Cᵀ := Matrix.transpose_mul C Sigma_x
      _ = Sigma_x * Cᵀ := by rw [hSig_symm]
  have hCtJ : Cᵀ * J_4N N = J_4N N * Cᵀ := by
    have h : Cᵀ * (-J_4N N) = (-J_4N N) * Cᵀ := by
      have hT := congrArg Matrix.transpose hJC
      simpa [Matrix.transpose_mul, J_4N_transpose] using hT
    calc Cᵀ * J_4N N = -(Cᵀ * (-J_4N N)) := by noncomm_ring
      _ = -((-J_4N N) * Cᵀ) := by rw [h]
      _ = J_4N N * Cᵀ := by noncomm_ring
  refine ⟨hCCt, hCtC, hSC, hJC, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [R']
    calc (C * R * Cᵀ) * (C * R * Cᵀ)
        = C * R * (Cᵀ * C) * R * Cᵀ := by noncomm_ring
      _ = C * (R * R) * Cᵀ := by rw [hCtC]; noncomm_ring
      _ = C * R * Cᵀ := by rw [hR_idem]
  · calc R'ᵀ = (C * R * Cᵀ)ᵀ := rfl
      _ = Cᵀᵀ * (C * R)ᵀ := Matrix.transpose_mul (C * R) Cᵀ
      _ = C * (Rᵀ * Cᵀ) := by rw [Matrix.transpose_transpose C, Matrix.transpose_mul C R]
      _ = C * R * Cᵀ := by rw [hR_symm, ← mul_assoc]
  · dsimp [R']
    calc J_4N N * (C * R * Cᵀ) = (J_4N N * C) * R * Cᵀ := by simp only [mul_assoc]
      _ = C * (J_4N N * R) * Cᵀ := by rw [hJC]; simp only [mul_assoc]
      _ = C * R * (J_4N N * Cᵀ) := by rw [hJR]; simp only [mul_assoc]
      _ = (C * R * Cᵀ) * J_4N N := by rw [← hCtJ]; simp only [mul_assoc]
  · dsimp [R']
    calc S * (C * R * Cᵀ) = (S * C) * R * Cᵀ := by simp only [mul_assoc]
      _ = C * (S * R) * Cᵀ := by rw [hSC]; simp only [mul_assoc]
      _ = C * R * (S * Cᵀ) := by rw [hSR]; simp only [mul_assoc]
      _ = (C * R * Cᵀ) * S := by rw [← hCtS]; simp only [mul_assoc]
  · dsimp [R']
    calc Sigma_x * (C * R * Cᵀ) * Sigma_x
        = (Sigma_x * C) * R * (Cᵀ * Sigma_x) := by simp only [mul_assoc]
      _ = C * (Sigma_x * R * Sigma_x) * Cᵀ := by rw [hSigC, hCtSig]; simp only [mul_assoc]
      _ = C * (1 - R) * Cᵀ := by rw [hBog]
      _ = C * Cᵀ - C * R * Cᵀ := by noncomm_ring
      _ = 1 - C * R * Cᵀ := by rw [hCCt]

/-- Complex-packed lift of parity and `D₂` signature involutions into `M_{4N}(ℝ)`:
any Hermitian complex involution `S_C` (`S_Cᴴ = S_C`, `S_C² = 1`) commuting with a skew-Hermitian
generator `K_C` (`K_Cᴴ = -K_C`) packs via `Φ_{4N}` to a real symmetric involution commuting with
`Φ_{4N}(K_C)` and `J_{4N}`. -/
theorem phi4N_complex_involution_to_real_coset (N : ℕ)
    {S_C K_C : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ}
    (hS_herm : S_Cᴴ = S_C) (hS_sq : S_C * S_C = 1)
    (hK_skew : K_Cᴴ = -K_C) (hSK : S_C * K_C = K_C * S_C) :
    let S := phi4NHom N S_C
    let K := phi4NHom N K_C
    S * S = 1 ∧ Sᵀ = S ∧ Kᵀ = -K ∧ S * K = K * S ∧ J_4N N * K = K * J_4N N := by
  intro S K
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [S]; rw [← map_mul, hS_sq, map_one]
  · exact kreinMajoranaPack_hermitian_symm hS_herm
  · exact kreinMajoranaPack_skewHermitian_skew hK_skew
  · dsimp [S, K]; rw [← map_mul, hSK, map_mul]
  · exact J_pack_comm_kreinMajoranaPack K_C

end KreinMajorana4NPacking

end InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.DiracNuclearMatterOperatorZornLightcone
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Relativistic Nambu–RHB 4-Sector Peirce Partition, Parity Selection, Para-Kähler `K`, and Hugenholtz–van Hove

This module closes the remaining algebraic and thermodynamic gaps in the relativistic nuclear
matter / RHB spine:

1. **Chiral Weyl–Walecka Standard Trace vs. Krein-Twisted Trace (`[Ring A]`)**:
   - Standard `2×2` trace of `chiralWaleckaH π v0 mStar` isolates `2 * v0` (vector density).
   - Krein-twisted trace `Tr(ηWeyl * chiralWaleckaH π v0 mStar)` isolates `2 * mStar` (scalar mass).
2. **4-Sector Commuting `ℤ₂ × ℤ₂` Nambu–Dirac Peirce Projectors & RHB Parity Selection (`Matrix (Fin 4) (Fin 4) A`)**:
   - Commuting involutions `βDirac = diag(1, -1, 1, -1)` (upper/lower Dirac) and
     `τNambu = diag(1, 1, -1, -1)` (particle/hole Nambu) refine into four orthogonal Peirce
     projectors `peircePP, peirceMP, peircePM, peirceMM` summing to `1`.
   - RHB pairing parity selection: conjugation `β₂ * Δ * β₂` keeps `(Δ_++, Δ_--)` for even-parity
     (`0⁺`) pairing (`Δ_+- = Δ_-+ = 0`) and isolates `(Δ_+-, Δ_-+)` for odd-parity octupole/chiral
     pairing (`Δ_++ = Δ_-- = 0`).
   - Exact BdG dynamical generator identity: for self-adjoint `H` and self-adjoint involution `τ`,
     `τ * H` is `τ`-Krein-self-adjoint (`τ * star (τ * H) * τ = τ * H`).
3. **Doubled-Real Para-Kähler Polarization `K = J η_conj` (`K² = 1`)**:
   - Factorizes `paraKahlerK η = !![0, η; η, 0]` as `!![0, -η; η, 0] * !![1, 0; 0, -1]` with
     `(paraKahlerK η)² = 1` whenever `η² = 1`.
4. **Exact Hugenholtz–van Hove Saturation Theorem (`hugenholtz_van_hove_iff`)**:
   - For any differentiable energy density `ε(ρ)` at `ρ ≠ 0`, `pressure ε ρ = ρ² d/dρ (ε(ρ)/ρ) = 0`
     if and only if the Fermi energy `deriv ε ρ` equals the energy per nucleon `ε ρ / ρ`.
-/

set_option autoImplicit false

namespace InfoGeometry.Nuclear.RelativisticNambuRHBPeirceHvH

open InfoGeometry.Nuclear.DiracNuclearMatterOperatorZornLightcone

noncomputable section

section ChiralWaleckaTraces

variable {A : Type*} [Ring A]

/-- Chiral-basis Krein metric `η_W = γ⁰_W = [[0, 1], [1, 0]]`. -/
def ηWeyl : Matrix (Fin 2) (Fin 2) A :=
  !![0, 1; 1, 0]

theorem ηWeyl_sq : (ηWeyl : Matrix (Fin 2) (Fin 2) A) * ηWeyl = 1 := by
  ext i j
  match i, j with
  | 0, 0 => simp [ηWeyl, Matrix.mul_apply, Fin.sum_univ_two]
  | 0, 1 => simp [ηWeyl, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 0 => simp [ηWeyl, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 1 => simp [ηWeyl, Matrix.mul_apply, Fin.sum_univ_two]

/-- Standard block trace of the chiral Walecka Hamiltonian isolates the vector potential `2 v₀`. -/
theorem chiralWalecka_trace_eq_two_vector (π v0 mStar : A) :
    Matrix.trace (chiralWaleckaH π v0 mStar) = (2 : A) * v0 := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, chiralWaleckaH,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [two_mul]
  abel

/-- Krein-twisted block trace isolates the chiral-breaking scalar effective mass `2 M*`. -/
theorem chiralWalecka_kreinTrace_eq_two_mass (π v0 mStar : A) :
    Matrix.trace (ηWeyl * chiralWaleckaH π v0 mStar) = (2 : A) * mStar := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, ηWeyl,
    chiralWaleckaH, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add, add_zero]
  rw [two_mul]

end ChiralWaleckaTraces

section FourSectorNambuPeirce

variable {A : Type*} [Ring A]

/-- Upper/lower Dirac grading involution `β = diag(1, -1, 1, -1)` in 4-sector Nambu space. -/
def βDirac : Matrix (Fin 4) (Fin 4) A :=
  Matrix.diagonal ![1, -1, 1, -1]

/-- Particle/hole Nambu grading involution `τ_z = diag(1, 1, -1, -1)`. -/
def τNambu : Matrix (Fin 4) (Fin 4) A :=
  Matrix.diagonal ![1, 1, -1, -1]

/-- `(+, +)` Particle–Upper Peirce projector. -/
def peircePP : Matrix (Fin 4) (Fin 4) A := Matrix.diagonal ![1, 0, 0, 0]

/-- `(-, +)` Particle–Lower Peirce projector. -/
def peirceMP : Matrix (Fin 4) (Fin 4) A := Matrix.diagonal ![0, 1, 0, 0]

/-- `(+, -)` Hole–Upper Peirce projector. -/
def peircePM : Matrix (Fin 4) (Fin 4) A := Matrix.diagonal ![0, 0, 1, 0]

/-- `(-, -)` Hole–Lower Peirce projector. -/
def peirceMM : Matrix (Fin 4) (Fin 4) A := Matrix.diagonal ![0, 0, 0, 1]

theorem βDirac_sq : (βDirac : Matrix (Fin 4) (Fin 4) A) * βDirac = 1 := by
  unfold βDirac
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  match i with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp

theorem τNambu_sq : (τNambu : Matrix (Fin 4) (Fin 4) A) * τNambu = 1 := by
  unfold τNambu
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  match i with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp

theorem βDirac_comm_τNambu :
    (βDirac : Matrix (Fin 4) (Fin 4) A) * τNambu = τNambu * βDirac := by
  unfold βDirac τNambu
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  match i with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp

theorem peirce4_sum_one :
    (peircePP : Matrix (Fin 4) (Fin 4) A) + peirceMP + peircePM + peirceMM = 1 := by
  unfold peircePP peirceMP peircePM peirceMM
  rw [Matrix.diagonal_add, Matrix.diagonal_add, Matrix.diagonal_add, ← Matrix.diagonal_one]
  congr 1
  funext i
  match i with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp

theorem peircePP_sq : (peircePP : Matrix (Fin 4) (Fin 4) A) * peircePP = peircePP := by
  unfold peircePP
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i; match i with | 0 => simp | 1 => simp | 2 => simp | 3 => simp

theorem peirceMP_sq : (peirceMP : Matrix (Fin 4) (Fin 4) A) * peirceMP = peirceMP := by
  unfold peirceMP
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i; match i with | 0 => simp | 1 => simp | 2 => simp | 3 => simp

theorem peircePM_sq : (peircePM : Matrix (Fin 4) (Fin 4) A) * peircePM = peircePM := by
  unfold peircePM
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i; match i with | 0 => simp | 1 => simp | 2 => simp | 3 => simp

theorem peirceMM_sq : (peirceMM : Matrix (Fin 4) (Fin 4) A) * peirceMM = peirceMM := by
  unfold peirceMM
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i; match i with | 0 => simp | 1 => simp | 2 => simp | 3 => simp

theorem peircePP_mul_MP : (peircePP : Matrix (Fin 4) (Fin 4) A) * peirceMP = 0 := by
  unfold peircePP peirceMP
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
  congr 1
  funext i
  match i with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp

/-- `2×2` upper/lower Dirac block of the RHB pairing tensor `Δ`. -/
def ΔBlock (Δpp Δpm Δmp Δmm : A) : Matrix (Fin 2) (Fin 2) A :=
  !![Δpp, Δpm; Δmp, Δmm]

/-- `2×2` Dirac parity involution `β₂ = diag(1, -1)`. -/
def β2 : Matrix (Fin 2) (Fin 2) A :=
  !![1, 0; 0, -1]

theorem rhb_pairing_parity_conj (Δpp Δpm Δmp Δmm : A) :
    β2 * ΔBlock Δpp Δpm Δmp Δmm * β2 = ΔBlock Δpp (-Δpm) (-Δmp) Δmm := by
  ext i j
  match i, j with
  | 0, 0 => simp [β2, ΔBlock, Matrix.mul_apply, Fin.sum_univ_two]
  | 0, 1 => simp [β2, ΔBlock, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 0 => simp [β2, ΔBlock, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 1 => simp [β2, ΔBlock, Matrix.mul_apply, Fin.sum_univ_two]

private lemma neg_eq_self_eq_zero [Invertible (2 : A)] {x : A} (h : -x = x) : x = 0 := by
  have h2x : (2 : A) * x = 0 := by
    rw [two_mul]
    calc
      x + x = (-x) + x := by rw [h]
      _ = 0 := neg_add_cancel x
  calc
    x = (⅟(2 : A) * (2 : A)) * x := by rw [invOf_mul_self, one_mul]
    _ = ⅟(2 : A) * ((2 : A) * x) := mul_assoc _ _ _
    _ = 0 := by rw [h2x, mul_zero]

/-- Spatial parity invariance (`β₂ Δ β₂ = Δ`) forces `0⁺` pairing to be block-diagonal
    (`Δ_+- = Δ_-+ = 0`). -/
theorem rhb_pairing_even_parity_iff [Invertible (2 : A)] (Δpp Δpm Δmp Δmm : A) :
    β2 * ΔBlock Δpp Δpm Δmp Δmm * β2 = ΔBlock Δpp Δpm Δmp Δmm ↔
      Δpm = 0 ∧ Δmp = 0 := by
  rw [rhb_pairing_parity_conj]
  constructor
  · intro h
    have h01 : -Δpm = Δpm := by
      simpa [ΔBlock] using congr_fun (congr_fun h 0) 1
    have h10 : -Δmp = Δmp := by
      simpa [ΔBlock] using congr_fun (congr_fun h 1) 0
    exact ⟨neg_eq_self_eq_zero h01, neg_eq_self_eq_zero h10⟩
  · rintro ⟨rfl, rfl⟩
    simp [ΔBlock]

/-- Odd spatial parity (`β₂ Δ β₂ = -Δ`) forces octupole / chiral pairing to live strictly
    in the off-diagonal cross-parity blocks (`Δ_++ = Δ_-- = 0`). -/
theorem rhb_pairing_odd_parity_iff [Invertible (2 : A)] (Δpp Δpm Δmp Δmm : A) :
    β2 * ΔBlock Δpp Δpm Δmp Δmm * β2 = -(ΔBlock Δpp Δpm Δmp Δmm) ↔
      Δpp = 0 ∧ Δmm = 0 := by
  rw [rhb_pairing_parity_conj]
  constructor
  · intro h
    have h00 : Δpp = -Δpp := by
      simpa [ΔBlock] using congr_fun (congr_fun h 0) 0
    have h11 : Δmm = -Δmm := by
      simpa [ΔBlock] using congr_fun (congr_fun h 1) 1
    exact ⟨neg_eq_self_eq_zero h00.symm, neg_eq_self_eq_zero h11.symm⟩
  · rintro ⟨rfl, rfl⟩
    ext i j
    match i, j with
    | 0, 0 => simp [ΔBlock]
    | 0, 1 => simp [ΔBlock]
    | 1, 0 => simp [ΔBlock]
    | 1, 1 => simp [ΔBlock]

/-- BdG / RHB dynamical time-evolution generator `L = τ * H` is strictly `τ`-Krein-self-adjoint
    (`τ * star L * τ = L`) whenever `H` and the Nambu involution `τ` are self-adjoint. -/
theorem bdg_dynamical_generator_krein_selfAdjoint [StarRing A] (τ H : A)
    (hτ_sq : τ * τ = 1) (hτ_sa : star τ = τ) (hH_sa : star H = H) :
    τ * star (τ * H) * τ = τ * H := by
  rw [star_mul, hH_sa, hτ_sa]
  calc
    τ * (H * τ) * τ = τ * H * (τ * τ) := by noncomm_ring
    _ = τ * H := by rw [hτ_sq, mul_one]

end FourSectorNambuPeirce

section ParaKahlerPolarization

variable {A : Type*} [Ring A]

/-- Doubled-real para-Kähler split involution `K = [[0, η], [η, 0]]`. -/
def paraKahlerK (η : A) : Matrix (Fin 2) (Fin 2) A :=
  !![0, η; η, 0]

/-- Exact factorization `K = J η_conj` as `[[0, -η], [η, 0]] * diag(1, -1)`. -/
theorem paraKahlerK_eq_mul (η : A) :
    paraKahlerK η = !![0, -η; η, 0] * !![1, 0; 0, -1] := by
  ext i j
  match i, j with
  | 0, 0 => simp [paraKahlerK, Matrix.mul_apply, Fin.sum_univ_two]
  | 0, 1 => simp [paraKahlerK, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 0 => simp [paraKahlerK, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 1 => simp [paraKahlerK, Matrix.mul_apply, Fin.sum_univ_two]

theorem paraKahlerK_sq (η : A) (hη : η * η = 1) :
    paraKahlerK η * paraKahlerK η = 1 := by
  ext i j
  match i, j with
  | 0, 0 => simp [paraKahlerK, Matrix.mul_apply, Fin.sum_univ_two, hη]
  | 0, 1 => simp [paraKahlerK, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 0 => simp [paraKahlerK, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 1 => simp [paraKahlerK, Matrix.mul_apply, Fin.sum_univ_two, hη]

end ParaKahlerPolarization

section HugenholtzVanHove

/-- Energy per nucleon `E/A(ρ) = ε(ρ) / ρ`. -/
def energyPerNucleon (ε : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ε ρ / ρ

/-- Thermodynamic nuclear matter pressure `P(ρ) = ρ² d/dρ (ε(ρ) / ρ)`. -/
def pressure (ε : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ρ ^ 2 * deriv (energyPerNucleon ε) ρ

theorem pressure_eq_mul_sub {ε : ℝ → ℝ} {ρ : ℝ}
    (hdiff : DifferentiableAt ℝ ε ρ) (hρ : ρ ≠ 0) :
    pressure ε ρ = ρ * (deriv ε ρ - energyPerNucleon ε ρ) := by
  have hd : HasDerivAt (energyPerNucleon ε)
      ((deriv ε ρ * ρ - ε ρ * 1) / ρ ^ 2) ρ := by
    exact hdiff.hasDerivAt.div (hasDerivAt_id ρ) hρ
  unfold pressure
  rw [hd.deriv]
  unfold energyPerNucleon
  field_simp [hρ]

/-- **Exact Hugenholtz–van Hove Theorem**: at any nuclear density `ρ ≠ 0` where `ε` is
    differentiable, zero pressure `P = 0` holds if and only if the Fermi energy `dε/dρ`
    equals the energy per nucleon `ε(ρ) / ρ`. -/
theorem hugenholtz_van_hove_iff {ε : ℝ → ℝ} {ρ : ℝ}
    (hdiff : DifferentiableAt ℝ ε ρ) (hρ : ρ ≠ 0) :
    pressure ε ρ = 0 ↔ deriv ε ρ = energyPerNucleon ε ρ := by
  rw [pressure_eq_mul_sub hdiff hρ, mul_eq_zero, or_iff_right hρ, sub_eq_zero]

end HugenholtzVanHove

end

end InfoGeometry.Nuclear.RelativisticNambuRHBPeirceHvH

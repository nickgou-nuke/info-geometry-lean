/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.TwinWavesLoxodromicBridge
import InfoGeometry.Nuclear.WaleckaZornBdG
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Operator-Valued Dirac–Walecka Nuclear Matter, Zorn Lifting, and Circular Chiral Lightcone Algebra

This module connects the noncommutative twin-wave Dirac–Walecka nuclear matter operator
with Zorn left-regular mass operators (`WaleckaZornBdG`) and the `SL(2, ℂ)`-equivariant
circularly polarized chiral lightcone algebra:

1. **Operator-Valued Chiral vs. Dirac–Walecka Equation (`[Ring A]` / `[StarRing A]`)**:
   - `chiralWaleckaH π v0 mStar = !![v0 - π, mStar; mStar, v0 + π]` transforms via the
     Cayley–Dirac involution `cayleyTwo = !![1, 1; 1, -1]` into
     `2 • diracWaleckaH` = `!![2(v0 + mStar), -2π; -2π, 2(v0 - mStar)]`, isolating the
     nucleon scalar+vector binding cancellation `v0 + mStar` from the lower-component
     spin-orbit denominator `v0 - mStar` for operator-valued `π, v0, mStar`.
   - Squaring the kinetic-mass operator `K = chiralWaleckaH π 0 mStar` yields exact diagonal
     `π² + (mStar)²` and noncommutative spin-orbit / surface commutator off-diagonals
     `∓ [π, mStar]` (`chiralWalecka_kinetic_sq`), which vanish identically in uniform nuclear
     matter (`chiralWalecka_kinetic_sq_uniform`).
2. **Zorn Left-Regular Mass Operator Instantiation (`zorn_operator_walecka_sq`)**:
   - Over `A := Module.End ℝ (ZornVectorMatrix ℝ)` with `mStar := regularHamiltonian state`,
     the diagonal dispersion slot resolves via `WaleckaZornBdG.regularHamiltonian_square` to
     `π_op² + (bogoliubovEnergy state)² • 1` while retaining noncommutative `[π_op, m_op]`.
3. **Chiral Lightcone Algebra & Circular-Polarized Wave-Packet Equivariance**:
   - Concrete `2×2` CAR lightcone basis `pUp, pDown, σPlus, σMinus` (`σPlus² = 0`,
     `σMinus² = 0`, `σPlus * σMinus + σMinus * σPlus = 1`), decomposing every `Herm(2, ℂ)`
     lightcone vector into longitudinal (`pUp, pDown`) and circular-polarized (`σPlus, σMinus`)
     channels.
   - Reuses `TwinWavesLoxodromicBridge.loxCartan` to prove exact `SL(2, ℂ)` equivariance
     `lightconeVec_loxodromic_equivariant` and pure helicity rotation of null circular waves
     (`lightconeVec_null_circular_wave`).
-/

set_option autoImplicit false

namespace InfoGeometry.Nuclear.DiracNuclearMatterOperatorZornLightcone

open InfoGeometry.OperatorAlgebra.TwinWavesLoxodromicBridge
open InfoGeometry.Algebra
open InfoGeometry.Nuclear.NambuGorkov
open InfoGeometry.Nuclear.WaleckaZornBdG

noncomputable section

section DiracWaleckaOperator

variable {A : Type*} [Ring A]

/-- Chiral-basis operator-valued Dirac–Walecka matrix `!![v0 - π, mStar; mStar, v0 + π]`. -/
def chiralWaleckaH (π v0 mStar : A) : Matrix (Fin 2) (Fin 2) A :=
  !![v0 - π, mStar; mStar, v0 + π]

/-- Standard Dirac-basis operator-valued Walecka matrix `!![v0 + mStar, -π; -π, v0 - mStar]`. -/
def diracWaleckaH (π v0 mStar : A) : Matrix (Fin 2) (Fin 2) A :=
  !![v0 + mStar, -π; -π, v0 - mStar]

/-- Unnormalized chiral-to-Dirac involution `[[1, 1], [1, -1]]`. -/
def cayleyTwo : Matrix (Fin 2) (Fin 2) A :=
  !![1, 1; 1, -1]

theorem cayleyTwo_sq :
    (cayleyTwo : Matrix (Fin 2) (Fin 2) A) * cayleyTwo = !![(2 : A), 0; 0, (2 : A)] := by
  ext i j
  match i, j with
  | 0, 0 =>
      simp [cayleyTwo, Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]
  | 0, 1 =>
      simp [cayleyTwo, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 0 =>
      simp [cayleyTwo, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 1 =>
      simp [cayleyTwo, Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]

/-- Exact chiral-to-Dirac Walecka similarity transformation over any `[Ring A]`:
    reveals `v0 + mStar` (binding cancellation) on the upper sheet and `v0 - mStar`
    (spin-orbit enhancement) on the lower sheet. -/
theorem chiral_to_dirac_walecka (π v0 mStar : A) :
    cayleyTwo * chiralWaleckaH π v0 mStar * cayleyTwo =
      !![(2 : A) * (v0 + mStar), -((2 : A) * π);
         -((2 : A) * π), (2 : A) * (v0 - mStar)] := by
  ext i j
  match i, j with
  | 0, 0 =>
      simp [cayleyTwo, chiralWaleckaH, Matrix.mul_apply, Fin.sum_univ_two]
      noncomm_ring
  | 0, 1 =>
      simp [cayleyTwo, chiralWaleckaH, Matrix.mul_apply, Fin.sum_univ_two]
      noncomm_ring
  | 1, 0 =>
      simp [cayleyTwo, chiralWaleckaH, Matrix.mul_apply, Fin.sum_univ_two]
      noncomm_ring
  | 1, 1 =>
      simp [cayleyTwo, chiralWaleckaH, Matrix.mul_apply, Fin.sum_univ_two]
      noncomm_ring

/-- Self-adjointness of `chiralWaleckaH` when `π`, `v0`, and `mStar` are self-adjoint. -/
theorem chiralWaleckaH_selfAdjoint [StarRing A] {π v0 mStar : A}
    (hπ : star π = π) (hv0 : star v0 = v0) (hm : star mStar = mStar) :
    (chiralWaleckaH π v0 mStar).conjTranspose = chiralWaleckaH π v0 mStar := by
  ext i j
  match i, j with
  | 0, 0 => simp [chiralWaleckaH, Matrix.conjTranspose_apply, hv0, hπ]
  | 0, 1 => simp [chiralWaleckaH, Matrix.conjTranspose_apply, hm]
  | 1, 0 => simp [chiralWaleckaH, Matrix.conjTranspose_apply, hm]
  | 1, 1 => simp [chiralWaleckaH, Matrix.conjTranspose_apply, hv0, hπ]

/-- Exact squared chiral Dirac–Walecka kinetic-mass operator over arbitrary `[Ring A]`:
    off-diagonals isolate the noncommutative spin-orbit / surface commutator `[π, mStar]`. -/
theorem chiralWalecka_kinetic_sq (π mStar : A) :
    chiralWaleckaH π 0 mStar * chiralWaleckaH π 0 mStar =
      !![π * π + mStar * mStar, -(π * mStar - mStar * π);
         π * mStar - mStar * π, π * π + mStar * mStar] := by
  ext i j
  match i, j with
  | 0, 0 =>
      simp [chiralWaleckaH, Matrix.mul_apply, Fin.sum_univ_two]
  | 0, 1 =>
      simp [chiralWaleckaH, Matrix.mul_apply, Fin.sum_univ_two]
      noncomm_ring
  | 1, 0 =>
      simp [chiralWaleckaH, Matrix.mul_apply, Fin.sum_univ_two]
      noncomm_ring
  | 1, 1 =>
      simp [chiralWaleckaH, Matrix.mul_apply, Fin.sum_univ_two]
      abel

/-- Uniform nuclear matter specialization (`π * mStar = mStar * π`): exact Klein–Gordon
    diagonal form `diag(π² + (mStar)², π² + (mStar)²)`. -/
theorem chiralWalecka_kinetic_sq_uniform (π mStar : A) (hcomm : π * mStar = mStar * π) :
    chiralWaleckaH π 0 mStar * chiralWaleckaH π 0 mStar =
      !![π * π + mStar * mStar, 0; 0, π * π + mStar * mStar] := by
  rw [chiralWalecka_kinetic_sq, hcomm, sub_self, neg_zero]

/-- Universal operator Schur commutator identity over any `[Ring A]`:
    `π D⁻¹ π = D⁻¹ π² - D⁻¹ [π, D] D⁻¹ π`. -/
theorem schur_walecka_commutator_identity (π D Dinv : A)
    (hR : D * Dinv = 1) (hL : Dinv * D = 1) :
    π * Dinv * π = Dinv * (π * π) - Dinv * (π * D - D * π) * Dinv * π := by
  calc
    π * Dinv * π
      = (Dinv * D) * π * Dinv * π := by rw [hL, one_mul]
    _ = Dinv * (π * π) - Dinv * π * (D * Dinv) * π + (Dinv * D) * π * Dinv * π := by
          rw [hR, hL]
          noncomm_ring
    _ = Dinv * (π * π) - Dinv * (π * D - D * π) * Dinv * π := by
          noncomm_ring

/-- Operator commutator of `π` with the Walecka lower-component denominator `D = E + M + S - V`
    isolates `-[π, V - S]` whenever `[π, E] = [π, M] = 0`. -/
theorem walecka_denom_commutator (π E M S V : A)
    (hE : π * E = E * π) (hM : π * M = M * π) :
    π * (E + M + S - V) - (E + M + S - V) * π = -(π * (V - S) - (V - S) * π) := by
  calc
    π * (E + M + S - V) - (E + M + S - V) * π
      = (π * E - E * π) + (π * M - M * π) - (π * (V - S) - (V - S) * π) := by
          noncomm_ring
    _ = -(π * (V - S) - (V - S) * π) := by
          rw [hE, hM, sub_self, sub_self]
          noncomm_ring

/-- **Exact Operator-Valued Walecka Spin–Orbit Schur Identity**:
    With `D = E + M + S - V` and `Dinv = D⁻¹`,
    `π D⁻¹ π = D⁻¹ π² + D⁻¹ [π, V - S] D⁻¹ π`. -/
theorem walecka_exact_spinOrbit_schur (π E M S V Dinv : A)
    (hE : π * E = E * π) (hM : π * M = M * π)
    (hR : (E + M + S - V) * Dinv = 1) (hL : Dinv * (E + M + S - V) = 1) :
    π * Dinv * π =
      Dinv * (π * π) + Dinv * (π * (V - S) - (V - S) * π) * Dinv * π := by
  rw [schur_walecka_commutator_identity π (E + M + S - V) Dinv hR hL,
    walecka_denom_commutator π E M S V hE hM]
  noncomm_ring

theorem walecka_spinOrbit_vanishes_of_V_eq_S (π E M S Dinv : A)
    (hE : π * E = E * π) (hM : π * M = M * π)
    (hR : (E + M + S - S) * Dinv = 1) (hL : Dinv * (E + M + S - S) = 1) :
    π * Dinv * π = Dinv * (π * π) := by
  rw [walecka_exact_spinOrbit_schur π E M S S Dinv hE hM hR hL, sub_self, mul_zero,
    zero_mul, sub_self, mul_zero, zero_mul, zero_mul, add_zero]

/-- Exact effective-mass denominator identity: on the binding shell `E - M = V + S`,
    the lower-component denominator `E + M + S - V` equals `2 * M* = 2 * (M + S)`,
    producing the `D⁻² = 1 / (4 (M*)²)` Walecka spin–orbit enhancement. -/
theorem walecka_denom_effectiveMass_split (E M S V : A) :
    E + M + S - V = 2 * (M + S) + (E - M) - (V + S) := by
  noncomm_ring

end DiracWaleckaOperator

section ZornOperatorWalecka

/-- Zorn-operator instantiation of the Dirac–Walecka kinetic-mass operator on
    `Module.End ℝ (ZornVectorMatrix ℝ)` using `WaleckaZornBdG.regularHamiltonian`. -/
theorem zorn_operator_walecka_sq
    (π_op : Module.End ℝ (ZornVectorMatrix ℝ)) (state : NambuGorkovCarrier ℝ) :
    let m_op := regularHamiltonian state
    chiralWaleckaH π_op 0 m_op * chiralWaleckaH π_op 0 m_op =
      !![π_op * π_op + (bogoliubovEnergy state) ^ 2 • (1 : Module.End ℝ (ZornVectorMatrix ℝ)),
         -(π_op * m_op - m_op * π_op);
         π_op * m_op - m_op * π_op,
         π_op * π_op + (bogoliubovEnergy state) ^ 2 • (1 : Module.End ℝ (ZornVectorMatrix ℝ))] := by
  intro m_op
  rw [chiralWalecka_kinetic_sq π_op m_op, regularHamiltonian_square state]

end ZornOperatorWalecka

section CircularLightconeAlgebra

/-- Longitudinal future lightcone Peirce projector `P↑ = E₀₀`. -/
def pUp : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- Longitudinal past lightcone Peirce projector `P↓ = E₁₁`. -/
def pDown : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

/-- Right-circular null polarization ladder operator `σ₊ = E₀₁`. -/
def σPlus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Left-circular null polarization ladder operator `σ₋ = E₁₀`. -/
def σMinus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

theorem pUp_add_pDown : pUp + pDown = 1 := by
  ext i j
  match i, j with
  | 0, 0 => simp [pUp, pDown]
  | 0, 1 => simp [pUp, pDown]
  | 1, 0 => simp [pUp, pDown]
  | 1, 1 => simp [pUp, pDown]

theorem pUp_mul_pDown : pUp * pDown = 0 := by
  ext i j
  match i, j with
  | 0, 0 => simp [pUp, pDown, Matrix.mul_apply, Fin.sum_univ_two]
  | 0, 1 => simp [pUp, pDown, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 0 => simp [pUp, pDown, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 1 => simp [pUp, pDown, Matrix.mul_apply, Fin.sum_univ_two]

theorem σPlus_sq : σPlus * σPlus = 0 := by
  ext i j
  match i, j with
  | 0, 0 => simp [σPlus, Matrix.mul_apply, Fin.sum_univ_two]
  | 0, 1 => simp [σPlus, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 0 => simp [σPlus, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 1 => simp [σPlus, Matrix.mul_apply, Fin.sum_univ_two]

theorem σMinus_sq : σMinus * σMinus = 0 := by
  ext i j
  match i, j with
  | 0, 0 => simp [σMinus, Matrix.mul_apply, Fin.sum_univ_two]
  | 0, 1 => simp [σMinus, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 0 => simp [σMinus, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 1 => simp [σMinus, Matrix.mul_apply, Fin.sum_univ_two]

theorem σPlus_mul_σMinus : σPlus * σMinus = pUp := by
  ext i j
  match i, j with
  | 0, 0 => simp [σPlus, σMinus, pUp, Matrix.mul_apply, Fin.sum_univ_two]
  | 0, 1 => simp [σPlus, σMinus, pUp, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 0 => simp [σPlus, σMinus, pUp, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 1 => simp [σPlus, σMinus, pUp, Matrix.mul_apply, Fin.sum_univ_two]

theorem σMinus_mul_σPlus : σMinus * σPlus = pDown := by
  ext i j
  match i, j with
  | 0, 0 => simp [σPlus, σMinus, pDown, Matrix.mul_apply, Fin.sum_univ_two]
  | 0, 1 => simp [σPlus, σMinus, pDown, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 0 => simp [σPlus, σMinus, pDown, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 1 => simp [σPlus, σMinus, pDown, Matrix.mul_apply, Fin.sum_univ_two]

theorem circular_car_anticomm : σPlus * σMinus + σMinus * σPlus = 1 := by
  rw [σPlus_mul_σMinus, σMinus_mul_σPlus, pUp_add_pDown]

/-- Circular-polarized chiral lightcone Hermitian matrix
    `v⁺ P↑ + v⁻ P↓ + v_∘ σ₊ + star(v_∘) σ₋`. -/
def lightconeVec (vPlus vMinus : ℝ) (vCirc : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (vPlus : ℂ) • pUp + (vMinus : ℂ) • pDown + vCirc • σPlus + star vCirc • σMinus

theorem lightconeVec_eq_matrix (vPlus vMinus : ℝ) (vCirc : ℂ) :
    lightconeVec vPlus vMinus vCirc = !![(vPlus : ℂ), vCirc; star vCirc, (vMinus : ℂ)] := by
  ext i j
  match i, j with
  | 0, 0 => simp [lightconeVec, pUp, pDown, σPlus, σMinus]
  | 0, 1 => simp [lightconeVec, pUp, pDown, σPlus, σMinus]
  | 1, 0 => simp [lightconeVec, pUp, pDown, σPlus, σMinus]
  | 1, 1 => simp [lightconeVec, pUp, pDown, σPlus, σMinus]

theorem lightconeVec_det (vPlus vMinus : ℝ) (vCirc : ℂ) :
    (lightconeVec vPlus vMinus vCirc).det = (vPlus : ℂ) * (vMinus : ℂ) - vCirc * star vCirc := by
  rw [lightconeVec_eq_matrix, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Exact `SL(2, ℂ)` loxodromic Cartan equivariance of circular-polarized lightcone vectors:
    boost rapidity `χ` scales `(v⁺, v⁻)` by `(e^χ, e^{-χ})` while helicity angle `θ` rotates
    the transverse circular polarization `v_∘ ↦ e^{iθ} v_∘`. -/
theorem lightconeVec_loxodromic_equivariant (χ θ vPlus vMinus : ℝ) (vCirc : ℂ) :
    loxCartan χ θ * lightconeVec vPlus vMinus vCirc * (loxCartan χ θ).conjTranspose =
      lightconeVec (Real.exp χ * vPlus) (Real.exp (-χ) * vMinus)
        (Complex.exp (Complex.I * (θ : ℂ)) * vCirc) := by
  rw [lightconeVec_eq_matrix, lightconeVec_eq_matrix, loxCartan_conj_action]
  have hstar : star (Complex.exp (Complex.I * (θ : ℂ)) * vCirc) =
      Complex.exp (-Complex.I * (θ : ℂ)) * star vCirc := by
    rw [star_mul, mul_comm]
    congr 1
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hExpPos : ((Real.exp χ * vPlus : ℝ) : ℂ) = Complex.exp (χ : ℂ) * (vPlus : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
  have hExpNeg : ((Real.exp (-χ) * vMinus : ℝ) : ℂ) = Complex.exp (-(χ : ℂ)) * (vMinus : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
  rw [hstar, hExpPos, hExpNeg]

/-- A pure transverse circular wave (`v⁺ = v⁻ = 0`) is boost-invariant in rapidity and rotates
    strictly by the helicity U(1) phase `e^{iθ}`. -/
theorem lightconeVec_null_circular_wave (χ θ : ℝ) (vCirc : ℂ) :
    loxCartan χ θ * lightconeVec 0 0 vCirc * (loxCartan χ θ).conjTranspose =
      lightconeVec 0 0 (Complex.exp (Complex.I * (θ : ℂ)) * vCirc) := by
  simpa using lightconeVec_loxodromic_equivariant χ θ 0 0 vCirc

end CircularLightconeAlgebra

end

end InfoGeometry.Nuclear.DiracNuclearMatterOperatorZornLightcone

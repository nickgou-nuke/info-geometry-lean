/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-!
# Relativistic Dirac Pseudospin SU(2), RMF Limits, & Exact Schur Reflection Transitions

This module formalizes:

1. **4 × 4 Dirac–Pauli Algebra & RMF Scalar–Vector Splitting:**
   - Standard Dirac matrices `diracBeta`, `diracAlpha k`, `diracSigma k` (`k : Fin 3`) over `ℂ`.
   - Exact RMF potential block decomposition into upper scalar+vector `m + V_S + V_V` and lower
     antinucleon `V_V - V_S - m` sectors, plus cancellation vs. spin-orbit enhancement.
2. **Ginocchio Relativistic Pseudospin `SU(2)` & Antinucleon Spin `SU(2)`:**
   - Helicity intertwiner `sigmaDot u` (`u ∈ S^2`) and involution `U_pseudo u = E00 ⊗ₖ sigmaDot u + E11 ⊗ₖ 1`.
   - Exact `su(2)` Lie brackets, quadratic Casimir `(3/4) • 1`, and exact commutation with the
     Dirac kinetic Hamiltonian `p • (pauli 0 ⊗ₖ sigmaDot u)`.
3. **Exact Bidirectional Spatially-Varying 2-Mode (`8 × 8`) RMF Symmetry Theorems:**
   - `diracRMF2Mode_pseudospin_comm_iff`: all 3 pseudospin generators commute with the spatially
     varying 2-mode Dirac-RMF Hamiltonian if and only if `V_S + V_V = 0`.
   - `diracRMF2Mode_antinucleonSpin_comm_iff`: all 3 antinucleon spin generators commute with the
     2-mode Dirac-RMF Hamiltonian if and only if `V_V - V_S = 0`.
4. **Exact Schur-Complement Mode-by-Mode `Pin^-(5,5)` Reflection Sign Placement:**
   - Over an arbitrary field `K`, proves `X' * (PiPerp + SigmaW s * X) = tSigmaW + PiPerp * X`
     and verifies that the reflection signature `s⁻¹` lands on blocks `(0, 0)` and `(1, 0)`
     (not `(0, 1)`).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Nuclear.DiracPseudospinRMFSymmetryBridge

open scoped Matrix Kronecker

local notation "Mat2C" => Matrix (Fin 2) (Fin 2) ℂ
local notation "DiracIdx" => (Fin 2 × Fin 2)
local notation "Mat4C" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
local notation "TwoModeIdx" => (Fin 2 × (Fin 2 × Fin 2))
local notation "Mat8C" => Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ

/-! ## 1. Dirac–Pauli `4 × 4` Algebra & RMF Scalar–Vector Splitting -/

def pauli : Fin 3 → Mat2C
  | ⟨0, _⟩ => !![0, 1; 1, 0]
  | ⟨1, _⟩ => !![0, -Complex.I; Complex.I, 0]
  | ⟨2, _⟩ => !![1, 0; 0, -1]

def E00 : Mat2C := !![1, 0; 0, 0]
def E11 : Mat2C := !![0, 0; 0, 1]
def E01 : Mat2C := !![0, 1; 0, 0]
def E10 : Mat2C := !![0, 0; 1, 0]

lemma E00_mul_E00 : E00 * E00 = E00 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [E00]

lemma E11_mul_E11 : E11 * E11 = E11 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [E11]

lemma E00_mul_E11 : E00 * E11 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [E00, E11]

lemma E11_mul_E00 : E11 * E00 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [E00, E11]

lemma E00_add_E11 : E00 + E11 = (1 : Mat2C) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [E00, E11]

lemma E00_sub_E11 : E00 - E11 = pauli 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [E00, E11, pauli]

lemma pauli0_mul_E00 : pauli 0 * E00 = E10 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [pauli, E00, E10]

lemma pauli0_mul_E11 : pauli 0 * E11 = E01 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [pauli, E11, E01]

lemma E00_mul_pauli0 : E00 * pauli 0 = E01 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [pauli, E00, E01]

lemma E11_mul_pauli0 : E11 * pauli 0 = E10 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [pauli, E11, E10]

lemma pauli_sq (k : Fin 3) : pauli k * pauli k = 1 := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli]

lemma pauli_0_1 : pauli 0 * pauli 1 = Complex.I • pauli 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli]

lemma pauli_1_0 : pauli 1 * pauli 0 = -Complex.I • pauli 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli]

theorem pauli0_pauli1_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨pauli 0, pauli 1, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  have him := congrArg Complex.im h00
  simp [pauli, Matrix.mul_apply, Fin.sum_univ_two] at him
  norm_num at him

lemma pauli_1_2 : pauli 1 * pauli 2 = Complex.I • pauli 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli]

lemma pauli_2_1 : pauli 2 * pauli 1 = -Complex.I • pauli 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli]

lemma pauli_2_0 : pauli 2 * pauli 0 = Complex.I • pauli 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli]

lemma pauli_0_2 : pauli 0 * pauli 2 = -Complex.I • pauli 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli]

private lemma kronecker_neg_2x2 (A B : Mat2C) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext i j; simp [Matrix.kroneckerMap_apply]

def diracBeta : Mat4C := pauli 2 ⊗ₖ (1 : Mat2C)
def diracAlpha (k : Fin 3) : Mat4C := pauli 0 ⊗ₖ pauli k
def diracSigma (k : Fin 3) : Mat4C := (1 : Mat2C) ⊗ₖ pauli k

theorem diracBeta_sq : diracBeta * diracBeta = 1 := by
  simp [diracBeta, ← Matrix.mul_kronecker_mul, pauli_sq 2]

theorem diracAlpha_anticomm (j k : Fin 3) :
    diracAlpha j * diracAlpha k + diracAlpha k * diracAlpha j =
      if j = k then (2 : ℂ) • (1 : Mat4C) else 0 := by
  fin_cases j <;> fin_cases k <;>
    simp [diracAlpha, ← Matrix.mul_kronecker_mul, pauli_sq, pauli_0_1, pauli_1_0,
      pauli_1_2, pauli_2_1, pauli_2_0, pauli_0_2, Matrix.kronecker_smul, kronecker_neg_2x2,
      two_smul]

theorem diracAlpha_anticomm_beta (k : Fin 3) :
    diracAlpha k * diracBeta + diracBeta * diracAlpha k = 0 := by
  simp only [diracAlpha, diracBeta, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    pauli_0_2, pauli_2_0, Matrix.smul_kronecker]
  ext i j; simp

theorem diracSigma_su2 :
    diracSigma 0 * diracSigma 1 - diracSigma 1 * diracSigma 0 = (2 * Complex.I) • diracSigma 2 ∧
      diracSigma 1 * diracSigma 2 - diracSigma 2 * diracSigma 1 = (2 * Complex.I) • diracSigma 0 ∧
      diracSigma 2 * diracSigma 0 - diracSigma 0 * diracSigma 2 = (2 * Complex.I) • diracSigma 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [diracSigma, ← Matrix.mul_kronecker_mul, Matrix.one_mul, pauli_0_1, pauli_1_0,
      pauli_1_2, pauli_2_1, pauli_2_0, pauli_0_2, Matrix.kronecker_smul] <;>
    ext i j <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.kroneckerMap_apply] <;>
    ring

def rmfPotential (m VS VV : ℝ) : Mat4C :=
  ((m + VS : ℝ) : ℂ) • diracBeta + (VV : ℂ) • (1 : Mat4C)

theorem rmfPotential_block_split (m VS VV : ℝ) :
    rmfPotential m VS VV =
      E00 ⊗ₖ (((m + VS + VV : ℝ) : ℂ) • (1 : Mat2C)) +
        E11 ⊗ₖ (((VV - VS - m : ℝ) : ℂ) • (1 : Mat2C)) := by
  unfold rmfPotential diracBeta
  rw [← E00_sub_E11, ← E00_add_E11, ← Matrix.one_kronecker_one]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp [Matrix.kroneckerMap_apply, E00, E11] <;>
    ring

theorem rmf_cancellation_vs_spinOrbit_enhancement {VS VV : ℝ} (hS : VS < 0) (hV : 0 < VV) :
    |VS + VV| < VV - VS := by
  rw [abs_lt]
  constructor <;> linarith [hS, hV]

theorem rmf_qhd_numerical_witness :
    ((-400 : ℝ) + 350 = -50) ∧ ((350 : ℝ) - (-400) = 750) ∧ (|(-50 : ℝ)| < 750) := by
  norm_num

/-! ## 2. Ginocchio Pseudospin `SU(2)` & Antinucleon Spin `SU(2)` -/

def sigmaDot (u : Fin 3 → ℝ) : Mat2C :=
  (u 0 : ℂ) • pauli 0 + (u 1 : ℂ) • pauli 1 + (u 2 : ℂ) • pauli 2

lemma sigmaDot_sq {u : Fin 3 → ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    sigmaDot u * sigmaDot u = 1 := by
  have huC : (u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2 + (u 2 : ℂ) ^ 2 = 1 := by
    exact_mod_cast hu
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaDot, pauli, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;>
    simp only [Complex.I_sq] <;>
    ring_nf <;>
    linear_combination huC

/-- Ginocchio unitary helicity involution `U_pseudo = E00 ⊗ₖ (σ·u) + E11 ⊗ₖ 1`. -/
def UPseudo (u : Fin 3 → ℝ) : Mat4C := E00 ⊗ₖ sigmaDot u + E11 ⊗ₖ 1

/-- Opposite helicity involution `U_spin = E00 ⊗ₖ 1 + E11 ⊗ₖ (σ·u)` for antinucleons. -/
def USpin (u : Fin 3 → ℝ) : Mat4C := E00 ⊗ₖ 1 + E11 ⊗ₖ sigmaDot u

lemma UPseudo_sq {u : Fin 3 → ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    UPseudo u * UPseudo u = 1 := by
  unfold UPseudo
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
    E00_mul_E00, E11_mul_E11, E00_mul_E11, E11_mul_E00,
    Matrix.zero_kronecker, zero_add, add_zero, Matrix.mul_one, sigmaDot_sq hu,
    ← Matrix.add_kronecker, E00_add_E11, Matrix.one_kronecker_one]

lemma USpin_sq {u : Fin 3 → ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    USpin u * USpin u = 1 := by
  unfold USpin
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
    E00_mul_E00, E11_mul_E11, E00_mul_E11, E11_mul_E00,
    Matrix.zero_kronecker, zero_add, add_zero, Matrix.mul_one, sigmaDot_sq hu,
    ← Matrix.add_kronecker, E00_add_E11, Matrix.one_kronecker_one]

def pseudospinGen (u : Fin 3 → ℝ) (k : Fin 3) : Mat4C :=
  (1 / 2 : ℂ) • (E00 ⊗ₖ (sigmaDot u * pauli k * sigmaDot u) + E11 ⊗ₖ pauli k)

def antinucleonSpinGen (u : Fin 3 → ℝ) (k : Fin 3) : Mat4C :=
  (1 / 2 : ℂ) • (E00 ⊗ₖ pauli k + E11 ⊗ₖ (sigmaDot u * pauli k * sigmaDot u))

def diracKinetic (p : ℝ) (u : Fin 3 → ℝ) : Mat4C :=
  (p : ℂ) • (pauli 0 ⊗ₖ sigmaDot u)

lemma pseudospinGen_eq_conj (u : Fin 3 → ℝ) (k : Fin 3) :
    pseudospinGen u k = UPseudo u * ((1 / 2 : ℂ) • diracSigma k) * UPseudo u := by
  unfold pseudospinGen UPseudo diracSigma
  have hsig : (1 : Mat2C) ⊗ₖ pauli k = E00 ⊗ₖ pauli k + E11 ⊗ₖ pauli k := by
    rw [← E00_add_E11, Matrix.add_kronecker]
  rw [hsig]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add, smul_add, smul_zero,
    ← Matrix.mul_kronecker_mul, E00_mul_E00, E11_mul_E11, E00_mul_E11, E11_mul_E00,
    Matrix.zero_kronecker, zero_add, add_zero, Matrix.one_mul, Matrix.mul_one]

lemma antinucleonSpinGen_eq_conj (u : Fin 3 → ℝ) (k : Fin 3) :
    antinucleonSpinGen u k = USpin u * ((1 / 2 : ℂ) • diracSigma k) * USpin u := by
  unfold antinucleonSpinGen USpin diracSigma
  have hsig : (1 : Mat2C) ⊗ₖ pauli k = E00 ⊗ₖ pauli k + E11 ⊗ₖ pauli k := by
    rw [← E00_add_E11, Matrix.add_kronecker]
  rw [hsig]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add, smul_add, smul_zero,
    ← Matrix.mul_kronecker_mul, E00_mul_E00, E11_mul_E11, E00_mul_E11, E11_mul_E00,
    Matrix.zero_kronecker, zero_add, add_zero, Matrix.one_mul, Matrix.mul_one]

private lemma conj_involution_comm_bracket (U A B C : Mat4C) (hU : U * U = 1)
    (hbr : A * B - B * A = C) :
    (U * A * U) * (U * B * U) - (U * B * U) * (U * A * U) = U * C * U := by
  calc
    (U * A * U) * (U * B * U) - (U * B * U) * (U * A * U)
        = U * A * (U * U) * B * U - U * B * (U * U) * A * U := by noncomm_ring
    _ = U * (A * B - B * A) * U := by rw [hU]; noncomm_ring
    _ = U * C * U := by rw [hbr]

theorem pseudospinGen_su2 {u : Fin 3 → ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    pseudospinGen u 0 * pseudospinGen u 1 - pseudospinGen u 1 * pseudospinGen u 0 =
        Complex.I • pseudospinGen u 2 ∧
      pseudospinGen u 1 * pseudospinGen u 2 - pseudospinGen u 2 * pseudospinGen u 1 =
        Complex.I • pseudospinGen u 0 ∧
      pseudospinGen u 2 * pseudospinGen u 0 - pseudospinGen u 0 * pseudospinGen u 2 =
        Complex.I • pseudospinGen u 1 := by
  have hU := UPseudo_sq hu
  obtain ⟨h01, h12, h20⟩ := diracSigma_su2
  have hs : ∀ i j k, diracSigma i * diracSigma j - diracSigma j * diracSigma i =
      (2 * Complex.I) • diracSigma k →
      ((1 / 2 : ℂ) • diracSigma i) * ((1 / 2 : ℂ) • diracSigma j) -
        ((1 / 2 : ℂ) • diracSigma j) * ((1 / 2 : ℂ) • diracSigma i) =
      Complex.I • ((1 / 2 : ℂ) • diracSigma k) := by
    intro i j k h
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← smul_sub, h, smul_smul]
    congr 1
    ring
  simp only [pseudospinGen_eq_conj]
  refine ⟨?_, ?_, ?_⟩
  · simpa [Matrix.mul_smul, Matrix.smul_mul] using
      conj_involution_comm_bracket (UPseudo u) _ _ _ hU (hs 0 1 2 h01)
  · simpa [Matrix.mul_smul, Matrix.smul_mul] using
      conj_involution_comm_bracket (UPseudo u) _ _ _ hU (hs 1 2 0 h12)
  · simpa [Matrix.mul_smul, Matrix.smul_mul] using
      conj_involution_comm_bracket (UPseudo u) _ _ _ hU (hs 2 0 1 h20)

theorem pseudospinGen_casimir {u : Fin 3 → ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    pseudospinGen u 0 * pseudospinGen u 0 + pseudospinGen u 1 * pseudospinGen u 1 +
        pseudospinGen u 2 * pseudospinGen u 2 = (3 / 4 : ℂ) • (1 : Mat4C) := by
  have hU := UPseudo_sq hu
  have hsq : ∀ k : Fin 3,
      (UPseudo u * ((1 / 2 : ℂ) • diracSigma k) * UPseudo u) *
        (UPseudo u * ((1 / 2 : ℂ) • diracSigma k) * UPseudo u) =
      (1 / 4 : ℂ) • (1 : Mat4C) := by
    intro k
    calc
      (UPseudo u * ((1 / 2 : ℂ) • diracSigma k) * UPseudo u) *
          (UPseudo u * ((1 / 2 : ℂ) • diracSigma k) * UPseudo u)
          = (1 / 4 : ℂ) • (UPseudo u * (diracSigma k * (UPseudo u * UPseudo u) * diracSigma k) *
              UPseudo u) := by
                simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
                ring_nf
                noncomm_ring
      _ = (1 / 4 : ℂ) • (1 : Mat4C) := by
            have hd : diracSigma k * diracSigma k = 1 := by
              simp [diracSigma, ← Matrix.mul_kronecker_mul, pauli_sq]
            rw [hU, Matrix.mul_one, hd, Matrix.mul_one, hU]
  simp only [pseudospinGen_eq_conj, hsq]
  ext i j; simp; ring

theorem antinucleonSpinGen_su2 {u : Fin 3 → ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    antinucleonSpinGen u 0 * antinucleonSpinGen u 1 -
        antinucleonSpinGen u 1 * antinucleonSpinGen u 0 = Complex.I • antinucleonSpinGen u 2 ∧
      antinucleonSpinGen u 1 * antinucleonSpinGen u 2 -
        antinucleonSpinGen u 2 * antinucleonSpinGen u 1 = Complex.I • antinucleonSpinGen u 0 ∧
      antinucleonSpinGen u 2 * antinucleonSpinGen u 0 -
        antinucleonSpinGen u 0 * antinucleonSpinGen u 2 = Complex.I • antinucleonSpinGen u 1 := by
  have hU := USpin_sq hu
  obtain ⟨h01, h12, h20⟩ := diracSigma_su2
  have hs : ∀ i j k, diracSigma i * diracSigma j - diracSigma j * diracSigma i =
      (2 * Complex.I) • diracSigma k →
      ((1 / 2 : ℂ) • diracSigma i) * ((1 / 2 : ℂ) • diracSigma j) -
        ((1 / 2 : ℂ) • diracSigma j) * ((1 / 2 : ℂ) • diracSigma i) =
      Complex.I • ((1 / 2 : ℂ) • diracSigma k) := by
    intro i j k h
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← smul_sub, h, smul_smul]
    congr 1
    ring
  simp only [antinucleonSpinGen_eq_conj]
  refine ⟨?_, ?_, ?_⟩
  · simpa [Matrix.mul_smul, Matrix.smul_mul] using
      conj_involution_comm_bracket (USpin u) _ _ _ hU (hs 0 1 2 h01)
  · simpa [Matrix.mul_smul, Matrix.smul_mul] using
      conj_involution_comm_bracket (USpin u) _ _ _ hU (hs 1 2 0 h12)
  · simpa [Matrix.mul_smul, Matrix.smul_mul] using
      conj_involution_comm_bracket (USpin u) _ _ _ hU (hs 2 0 1 h20)

theorem antinucleonSpinGen_casimir {u : Fin 3 → ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    antinucleonSpinGen u 0 * antinucleonSpinGen u 0 +
        antinucleonSpinGen u 1 * antinucleonSpinGen u 1 +
        antinucleonSpinGen u 2 * antinucleonSpinGen u 2 = (3 / 4 : ℂ) • (1 : Mat4C) := by
  have hU := USpin_sq hu
  have hsq : ∀ k : Fin 3,
      (USpin u * ((1 / 2 : ℂ) • diracSigma k) * USpin u) *
        (USpin u * ((1 / 2 : ℂ) • diracSigma k) * USpin u) =
      (1 / 4 : ℂ) • (1 : Mat4C) := by
    intro k
    calc
      (USpin u * ((1 / 2 : ℂ) • diracSigma k) * USpin u) *
          (USpin u * ((1 / 2 : ℂ) • diracSigma k) * USpin u)
          = (1 / 4 : ℂ) • (USpin u * (diracSigma k * (USpin u * USpin u) * diracSigma k) *
              USpin u) := by
                simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
                ring_nf
                noncomm_ring
      _ = (1 / 4 : ℂ) • (1 : Mat4C) := by
            have hd : diracSigma k * diracSigma k = 1 := by
              simp [diracSigma, ← Matrix.mul_kronecker_mul, pauli_sq]
            rw [hU, Matrix.mul_one, hd, Matrix.mul_one, hU]
  simp only [antinucleonSpinGen_eq_conj, hsq]
  ext i j; simp; ring

lemma UPseudo_diracKinetic {u : Fin 3 → ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (p : ℝ) :
    UPseudo u * diracKinetic p u * UPseudo u = (p : ℂ) • (pauli 0 ⊗ₖ (1 : Mat2C)) := by
  unfold UPseudo diracKinetic
  have hpauli0 : pauli 0 = E01 + E10 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [pauli, E01, E10]
  have h001 : E00 * E01 = E01 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E00, E01]
  have h010 : E00 * E10 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E00, E10]
  have h101 : E11 * E01 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E11, E01]
  have h110 : E11 * E10 = E10 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E11, E10]
  have he01_00 : E01 * E00 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E01, E00]
  have he01_11 : E01 * E11 = E01 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E01, E11]
  have he10_00 : E10 * E00 = E10 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E10, E00]
  have he10_11 : E10 * E11 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E10, E11]
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [hpauli0, Matrix.add_kronecker]
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
    h001, h010, h101, h110, he01_00, he01_11, he10_00, he10_11,
    Matrix.zero_kronecker, zero_add, add_zero, Matrix.one_mul, Matrix.mul_one,
    sigmaDot_sq hu, ← Matrix.add_kronecker]
  rw [add_comm E10 E01]

lemma USpin_diracKinetic {u : Fin 3 → ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (p : ℝ) :
    USpin u * diracKinetic p u * USpin u = (p : ℂ) • (pauli 0 ⊗ₖ (1 : Mat2C)) := by
  unfold USpin diracKinetic
  have hpauli0 : pauli 0 = E01 + E10 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [pauli, E01, E10]
  have h001 : E00 * E01 = E01 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E00, E01]
  have h010 : E00 * E10 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E00, E10]
  have h101 : E11 * E01 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E11, E01]
  have h110 : E11 * E10 = E10 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E11, E10]
  have he01_00 : E01 * E00 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E01, E00]
  have he01_11 : E01 * E11 = E01 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E01, E11]
  have he10_00 : E10 * E00 = E10 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E10, E00]
  have he10_11 : E10 * E11 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E10, E11]
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [hpauli0, Matrix.add_kronecker]
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
    h001, h010, h101, h110, he01_00, he01_11, he10_00, he10_11,
    Matrix.zero_kronecker, zero_add, add_zero, Matrix.one_mul, Matrix.mul_one,
    sigmaDot_sq hu, ← Matrix.add_kronecker]
  rw [add_comm E10 E01]

theorem pseudospinGen_comm_diracKinetic {u : Fin 3 → ℝ}
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (p : ℝ) (k : Fin 3) :
    diracKinetic p u * pseudospinGen u k = pseudospinGen u k * diracKinetic p u := by
  have hU := UPseudo_sq hu
  have hc : ((p : ℂ) • (pauli 0 ⊗ₖ (1 : Mat2C))) * ((1 / 2 : ℂ) • diracSigma k) =
      ((1 / 2 : ℂ) • diracSigma k) * ((p : ℂ) • (pauli 0 ⊗ₖ (1 : Mat2C))) := by
    simp only [diracSigma, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, smul_smul, mul_comm (p : ℂ) (1 / 2 : ℂ)]
  have hc' := congrArg (fun M : Mat4C => UPseudo u * M * UPseudo u) hc
  simp only [← Matrix.mul_assoc] at hc'
  have hK : UPseudo u * ((p : ℂ) • (pauli 0 ⊗ₖ (1 : Mat2C))) * UPseudo u = diracKinetic p u := by
    rw [← UPseudo_diracKinetic hu p]
    calc
      UPseudo u * (UPseudo u * diracKinetic p u * UPseudo u) * UPseudo u
          = (UPseudo u * UPseudo u) * diracKinetic p u * (UPseudo u * UPseudo u) := by noncomm_ring
      _ = diracKinetic p u := by rw [hU]; simp
  calc
    diracKinetic p u * pseudospinGen u k
        = (UPseudo u * ((p : ℂ) • (pauli 0 ⊗ₖ (1 : Mat2C))) * UPseudo u) *
            (UPseudo u * ((1 / 2 : ℂ) • diracSigma k) * UPseudo u) := by
              rw [hK, pseudospinGen_eq_conj]
    _ = UPseudo u * (((p : ℂ) • (pauli 0 ⊗ₖ (1 : Mat2C))) * ((1 / 2 : ℂ) • diracSigma k)) *
          UPseudo u := by
            calc
              _ = UPseudo u * ((p : ℂ) • (pauli 0 ⊗ₖ (1 : Mat2C))) * (UPseudo u * UPseudo u) *
                    ((1 / 2 : ℂ) • diracSigma k) * UPseudo u := by noncomm_ring
              _ = _ := by rw [hU]; noncomm_ring
    _ = UPseudo u * (((1 / 2 : ℂ) • diracSigma k) * ((p : ℂ) • (pauli 0 ⊗ₖ (1 : Mat2C)))) *
          UPseudo u := by rw [hc]
    _ = (UPseudo u * ((1 / 2 : ℂ) • diracSigma k) * UPseudo u) *
          (UPseudo u * ((p : ℂ) • (pauli 0 ⊗ₖ (1 : Mat2C))) * UPseudo u) := by
            calc
              _ = UPseudo u * ((1 / 2 : ℂ) • diracSigma k) * (UPseudo u * UPseudo u) *
                    ((p : ℂ) • (pauli 0 ⊗ₖ (1 : Mat2C))) * UPseudo u := by
                      rw [hU]; noncomm_ring
              _ = _ := by noncomm_ring
    _ = pseudospinGen u k * diracKinetic p u := by
          rw [hK, pseudospinGen_eq_conj]

theorem antinucleonSpinGen_comm_diracKinetic {u : Fin 3 → ℝ}
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (p : ℝ) (k : Fin 3) :
    diracKinetic p u * antinucleonSpinGen u k = antinucleonSpinGen u k * diracKinetic p u := by
  have hU := USpin_sq hu
  have hc : ((p : ℂ) • (pauli 0 ⊗ₖ (1 : Mat2C))) * ((1 / 2 : ℂ) • diracSigma k) =
      ((1 / 2 : ℂ) • diracSigma k) * ((p : ℂ) • (pauli 0 ⊗ₖ (1 : Mat2C))) := by
    simp only [diracSigma, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, smul_smul, mul_comm (p : ℂ) (1 / 2 : ℂ)]
  have hK : USpin u * ((p : ℂ) • (pauli 0 ⊗ₖ (1 : Mat2C))) * USpin u = diracKinetic p u := by
    rw [← USpin_diracKinetic hu p]
    calc
      USpin u * (USpin u * diracKinetic p u * USpin u) * USpin u
          = (USpin u * USpin u) * diracKinetic p u * (USpin u * USpin u) := by noncomm_ring
      _ = diracKinetic p u := by rw [hU]; simp
  calc
    diracKinetic p u * antinucleonSpinGen u k
        = (USpin u * ((p : ℂ) • (pauli 0 ⊗ₖ (1 : Mat2C))) * USpin u) *
            (USpin u * ((1 / 2 : ℂ) • diracSigma k) * USpin u) := by
              rw [hK, antinucleonSpinGen_eq_conj]
    _ = USpin u * (((p : ℂ) • (pauli 0 ⊗ₖ (1 : Mat2C))) * ((1 / 2 : ℂ) • diracSigma k)) *
          USpin u := by
            calc
              _ = USpin u * ((p : ℂ) • (pauli 0 ⊗ₖ (1 : Mat2C))) * (USpin u * USpin u) *
                    ((1 / 2 : ℂ) • diracSigma k) * USpin u := by noncomm_ring
              _ = _ := by rw [hU]; noncomm_ring
    _ = USpin u * (((1 / 2 : ℂ) • diracSigma k) * ((p : ℂ) • (pauli 0 ⊗ₖ (1 : Mat2C)))) *
          USpin u := by rw [hc]
    _ = (USpin u * ((1 / 2 : ℂ) • diracSigma k) * USpin u) *
          (USpin u * ((p : ℂ) • (pauli 0 ⊗ₖ (1 : Mat2C))) * USpin u) := by
            calc
              _ = USpin u * ((1 / 2 : ℂ) • diracSigma k) * (USpin u * USpin u) *
                    ((p : ℂ) • (pauli 0 ⊗ₖ (1 : Mat2C))) * USpin u := by
                      rw [hU]; noncomm_ring
              _ = _ := by noncomm_ring
    _ = antinucleonSpinGen u k * diracKinetic p u := by
          rw [hK, antinucleonSpinGen_eq_conj]

/-! ## 3. Exact Bidirectional Spatially-Varying 2-Mode (`8 × 8`) RMF Symmetry Theorems -/

def uZ : Fin 3 → ℝ := ![0, 0, 1]
def uX : Fin 3 → ℝ := ![1, 0, 0]

lemma uZ_unit : uZ 0 ^ 2 + uZ 1 ^ 2 + uZ 2 ^ 2 = 1 := by norm_num [uZ]
lemma uX_unit : uX 0 ^ 2 + uX 1 ^ 2 + uX 2 ^ 2 = 1 := by norm_num [uX]

def diracRMF2Mode (m VS VV : ℝ) : Mat8C :=
  E00 ⊗ₖ diracKinetic 1 uZ + E11 ⊗ₖ diracKinetic 1 uX +
    (1 : Mat2C) ⊗ₖ ((m : ℂ) • diracBeta) +
    pauli 0 ⊗ₖ (((VS + VV : ℝ) : ℂ) • (E00 ⊗ₖ (1 : Mat2C)) +
      ((VV - VS : ℝ) : ℂ) • (E11 ⊗ₖ (1 : Mat2C)))

def pseudospin2Mode (k : Fin 3) : Mat8C :=
  E00 ⊗ₖ pseudospinGen uZ k + E11 ⊗ₖ pseudospinGen uX k

def antinucleonSpin2Mode (k : Fin 3) : Mat8C :=
  E00 ⊗ₖ antinucleonSpinGen uZ k + E11 ⊗ₖ antinucleonSpinGen uX k

private lemma e11_mul_pseudospin (u : Fin 3 → ℝ) (k : Fin 3) :
    (E11 ⊗ₖ (1 : Mat2C)) * pseudospinGen u k = (1 / 2 : ℂ) • (E11 ⊗ₖ pauli k) := by
  unfold pseudospinGen
  rw [Matrix.mul_smul]
  congr 1
  simp only [Matrix.mul_add, ← Matrix.mul_kronecker_mul, E11_mul_E00, E11_mul_E11,
    Matrix.zero_kronecker, zero_add, Matrix.one_mul]

private lemma pseudospin_mul_e11 (u : Fin 3 → ℝ) (k : Fin 3) :
    pseudospinGen u k * (E11 ⊗ₖ (1 : Mat2C)) = (1 / 2 : ℂ) • (E11 ⊗ₖ pauli k) := by
  unfold pseudospinGen
  rw [Matrix.smul_mul]
  congr 1
  simp only [Matrix.add_mul, ← Matrix.mul_kronecker_mul, E00_mul_E11, E11_mul_E11,
    Matrix.zero_kronecker, zero_add, Matrix.mul_one]

private lemma e00_mul_antinucleonSpin (u : Fin 3 → ℝ) (k : Fin 3) :
    (E00 ⊗ₖ (1 : Mat2C)) * antinucleonSpinGen u k = (1 / 2 : ℂ) • (E00 ⊗ₖ pauli k) := by
  unfold antinucleonSpinGen
  rw [Matrix.mul_smul]
  congr 1
  simp only [Matrix.mul_add, ← Matrix.mul_kronecker_mul, E00_mul_E00, E00_mul_E11,
    Matrix.zero_kronecker, add_zero, Matrix.one_mul]

private lemma antinucleonSpin_mul_e00 (u : Fin 3 → ℝ) (k : Fin 3) :
    antinucleonSpinGen u k * (E00 ⊗ₖ (1 : Mat2C)) = (1 / 2 : ℂ) • (E00 ⊗ₖ pauli k) := by
  unfold antinucleonSpinGen
  rw [Matrix.smul_mul]
  congr 1
  simp only [Matrix.add_mul, ← Matrix.mul_kronecker_mul, E00_mul_E00, E11_mul_E00,
    Matrix.zero_kronecker, add_zero, Matrix.mul_one]

private lemma rmf_mass_comm_pseudospin (u : Fin 3 → ℝ) (m : ℝ) (k : Fin 3) :
    ((m : ℂ) • diracBeta) * pseudospinGen u k = pseudospinGen u k * ((m : ℂ) • diracBeta) := by
  unfold diracBeta pseudospinGen
  rw [← E00_sub_E11, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, smul_smul, mul_comm (m : ℂ) (1 / 2 : ℂ)]
  apply congrArg (((1 / 2 : ℂ) * (m : ℂ)) • ·)
  simp only [sub_eq_add_neg, Matrix.add_kronecker, Matrix.add_mul, Matrix.mul_add,
    ← Matrix.mul_kronecker_mul, Matrix.neg_mul, Matrix.mul_neg,
    E00_mul_E00, E11_mul_E11, E00_mul_E11, E11_mul_E00,
    neg_zero, Matrix.zero_kronecker, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]

private lemma rmf_mass_comm_antinucleonSpin (u : Fin 3 → ℝ) (m : ℝ) (k : Fin 3) :
    ((m : ℂ) • diracBeta) * antinucleonSpinGen u k =
      antinucleonSpinGen u k * ((m : ℂ) • diracBeta) := by
  unfold diracBeta antinucleonSpinGen
  rw [← E00_sub_E11, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, smul_smul, mul_comm (m : ℂ) (1 / 2 : ℂ)]
  apply congrArg (((1 / 2 : ℂ) * (m : ℂ)) • ·)
  simp only [sub_eq_add_neg, Matrix.add_kronecker, Matrix.add_mul, Matrix.mul_add,
    ← Matrix.mul_kronecker_mul, Matrix.neg_mul, Matrix.mul_neg,
    E00_mul_E00, E11_mul_E11, E00_mul_E11, E11_mul_E00,
    neg_zero, Matrix.zero_kronecker, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]

theorem diracRMF2Mode_pseudospin_comm_iff (m VS VV : ℝ) :
    (∀ k : Fin 3, diracRMF2Mode m VS VV * pseudospin2Mode k =
      pseudospin2Mode k * diracRMF2Mode m VS VV) ↔ VS + VV = 0 := by
  have hkinZ : ∀ k, diracKinetic 1 uZ * pseudospinGen uZ k =
      pseudospinGen uZ k * diracKinetic 1 uZ :=
    fun k => pseudospinGen_comm_diracKinetic uZ_unit 1 k
  have hkinX : ∀ k, diracKinetic 1 uX * pseudospinGen uX k =
      pseudospinGen uX k * diracKinetic 1 uX :=
    fun k => pseudospinGen_comm_diracKinetic uX_unit 1 k
  have hmZ : ∀ k, ((m : ℂ) • diracBeta) * pseudospinGen uZ k =
      pseudospinGen uZ k * ((m : ℂ) • diracBeta) :=
    fun k => rmf_mass_comm_pseudospin uZ m k
  have hmX : ∀ k, ((m : ℂ) • diracBeta) * pseudospinGen uX k =
      pseudospinGen uX k * ((m : ℂ) • diracBeta) :=
    fun k => rmf_mass_comm_pseudospin uX m k
  constructor
  · intro hall
    have h0 := hall 0
    -- Evaluate top-left off-diagonal mode entry ((0, (0, 0)), (1, (0, 1)))!
    let idxL : TwoModeIdx := (0, (0, 0))
    let idxR : TwoModeIdx := (1, (0, 1))
    have hent := congrArg (fun M : Mat8C => M idxL idxR) h0
    simp only [diracRMF2Mode, pseudospin2Mode, pseudospinGen, sigmaDot, uZ, uX,
      diracKinetic, diracBeta, pauli, E00, E11,
      Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, idxL, idxR] at hent
    norm_num [Complex.I_sq] at hent
    have hre := congrArg Complex.re hent
    norm_num at hre
    linarith
  · intro hsum k
    have h0 : ((VS + VV : ℝ) : ℂ) = 0 := by exact_mod_cast hsum
    -- At VS + VV = 0, upper block of potential vanishes cleanly and lower E11 block commutes!
    unfold diracRMF2Mode pseudospin2Mode
    rw [h0, zero_smul, zero_add]
    have hkin_comm :
        (E00 ⊗ₖ diracKinetic 1 uZ + E11 ⊗ₖ diracKinetic 1 uX) *
          (E00 ⊗ₖ pseudospinGen uZ k + E11 ⊗ₖ pseudospinGen uX k) =
        (E00 ⊗ₖ pseudospinGen uZ k + E11 ⊗ₖ pseudospinGen uX k) *
          (E00 ⊗ₖ diracKinetic 1 uZ + E11 ⊗ₖ diracKinetic 1 uX) := by
      simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
        E00_mul_E00, E11_mul_E11, E00_mul_E11, E11_mul_E00,
        Matrix.zero_kronecker, zero_add, add_zero, hkinZ k, hkinX k]
    have hmass_comm :
        ((1 : Mat2C) ⊗ₖ ((m : ℂ) • diracBeta)) *
          (E00 ⊗ₖ pseudospinGen uZ k + E11 ⊗ₖ pseudospinGen uX k) =
        (E00 ⊗ₖ pseudospinGen uZ k + E11 ⊗ₖ pseudospinGen uX k) *
          ((1 : Mat2C) ⊗ₖ ((m : ℂ) • diracBeta)) := by
      simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, hmZ k, hmX k]
    have hpot_comm :
        (pauli 0 ⊗ₖ (((VV - VS : ℝ) : ℂ) • (E11 ⊗ₖ (1 : Mat2C)))) *
          (E00 ⊗ₖ pseudospinGen uZ k + E11 ⊗ₖ pseudospinGen uX k) =
        (E00 ⊗ₖ pseudospinGen uZ k + E11 ⊗ₖ pseudospinGen uX k) *
          (pauli 0 ⊗ₖ (((VV - VS : ℝ) : ℂ) • (E11 ⊗ₖ (1 : Mat2C)))) := by
      simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
        pauli0_mul_E00, pauli0_mul_E11, E00_mul_pauli0, E11_mul_pauli0,
        Matrix.smul_mul, Matrix.mul_smul, e11_mul_pseudospin, pseudospin_mul_e11]
      rw [add_comm]
    calc
      (E00 ⊗ₖ diracKinetic 1 uZ + E11 ⊗ₖ diracKinetic 1 uX +
          (1 : Mat2C) ⊗ₖ ((m : ℂ) • diracBeta) +
          pauli 0 ⊗ₖ (((VV - VS : ℝ) : ℂ) • (E11 ⊗ₖ (1 : Mat2C)))) *
          (E00 ⊗ₖ pseudospinGen uZ k + E11 ⊗ₖ pseudospinGen uX k)
          = (E00 ⊗ₖ diracKinetic 1 uZ + E11 ⊗ₖ diracKinetic 1 uX) *
              (E00 ⊗ₖ pseudospinGen uZ k + E11 ⊗ₖ pseudospinGen uX k) +
            ((1 : Mat2C) ⊗ₖ ((m : ℂ) • diracBeta)) *
              (E00 ⊗ₖ pseudospinGen uZ k + E11 ⊗ₖ pseudospinGen uX k) +
            (pauli 0 ⊗ₖ (((VV - VS : ℝ) : ℂ) • (E11 ⊗ₖ (1 : Mat2C)))) *
              (E00 ⊗ₖ pseudospinGen uZ k + E11 ⊗ₖ pseudospinGen uX k) := by noncomm_ring
      _ = _ := by rw [hkin_comm, hmass_comm, hpot_comm]; noncomm_ring

theorem diracRMF2Mode_antinucleonSpin_comm_iff (m VS VV : ℝ) :
    (∀ k : Fin 3, diracRMF2Mode m VS VV * antinucleonSpin2Mode k =
      antinucleonSpin2Mode k * diracRMF2Mode m VS VV) ↔ VV - VS = 0 := by
  have hkinZ : ∀ k, diracKinetic 1 uZ * antinucleonSpinGen uZ k =
      antinucleonSpinGen uZ k * diracKinetic 1 uZ :=
    fun k => antinucleonSpinGen_comm_diracKinetic uZ_unit 1 k
  have hkinX : ∀ k, diracKinetic 1 uX * antinucleonSpinGen uX k =
      antinucleonSpinGen uX k * diracKinetic 1 uX :=
    fun k => antinucleonSpinGen_comm_diracKinetic uX_unit 1 k
  have hmZ : ∀ k, ((m : ℂ) • diracBeta) * antinucleonSpinGen uZ k =
      antinucleonSpinGen uZ k * ((m : ℂ) • diracBeta) :=
    fun k => rmf_mass_comm_antinucleonSpin uZ m k
  have hmX : ∀ k, ((m : ℂ) • diracBeta) * antinucleonSpinGen uX k =
      antinucleonSpinGen uX k * ((m : ℂ) • diracBeta) :=
    fun k => rmf_mass_comm_antinucleonSpin uX m k
  constructor
  · intro hall
    have h0 := hall 0
    -- Evaluate lower-block off-diagonal mode entry ((0, (1, 0)), (1, (1, 1)))!
    let idxL : TwoModeIdx := (0, (1, 0))
    let idxR : TwoModeIdx := (1, (1, 1))
    have hent := congrArg (fun M : Mat8C => M idxL idxR) h0
    simp only [diracRMF2Mode, antinucleonSpin2Mode, antinucleonSpinGen, sigmaDot, uZ, uX,
      diracKinetic, diracBeta, pauli, E00, E11,
      Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, idxL, idxR] at hent
    norm_num [Complex.I_sq] at hent
    have hre := congrArg Complex.re hent
    norm_num at hre
    linarith
  · intro hdiff k
    have h0 : ((VV - VS : ℝ) : ℂ) = 0 := by exact_mod_cast hdiff
    unfold diracRMF2Mode antinucleonSpin2Mode
    rw [h0, zero_smul, add_zero]
    have hkin_comm :
        (E00 ⊗ₖ diracKinetic 1 uZ + E11 ⊗ₖ diracKinetic 1 uX) *
          (E00 ⊗ₖ antinucleonSpinGen uZ k + E11 ⊗ₖ antinucleonSpinGen uX k) =
        (E00 ⊗ₖ antinucleonSpinGen uZ k + E11 ⊗ₖ antinucleonSpinGen uX k) *
          (E00 ⊗ₖ diracKinetic 1 uZ + E11 ⊗ₖ diracKinetic 1 uX) := by
      simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
        E00_mul_E00, E11_mul_E11, E00_mul_E11, E11_mul_E00,
        Matrix.zero_kronecker, zero_add, add_zero, hkinZ k, hkinX k]
    have hmass_comm :
        ((1 : Mat2C) ⊗ₖ ((m : ℂ) • diracBeta)) *
          (E00 ⊗ₖ antinucleonSpinGen uZ k + E11 ⊗ₖ antinucleonSpinGen uX k) =
        (E00 ⊗ₖ antinucleonSpinGen uZ k + E11 ⊗ₖ antinucleonSpinGen uX k) *
          ((1 : Mat2C) ⊗ₖ ((m : ℂ) • diracBeta)) := by
      simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, hmZ k, hmX k]
    have hpot_comm :
        (pauli 0 ⊗ₖ (((VS + VV : ℝ) : ℂ) • (E00 ⊗ₖ (1 : Mat2C)))) *
          (E00 ⊗ₖ antinucleonSpinGen uZ k + E11 ⊗ₖ antinucleonSpinGen uX k) =
        (E00 ⊗ₖ antinucleonSpinGen uZ k + E11 ⊗ₖ antinucleonSpinGen uX k) *
          (pauli 0 ⊗ₖ (((VS + VV : ℝ) : ℂ) • (E00 ⊗ₖ (1 : Mat2C)))) := by
      simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
        pauli0_mul_E00, pauli0_mul_E11, E00_mul_pauli0, E11_mul_pauli0,
        Matrix.smul_mul, Matrix.mul_smul, e00_mul_antinucleonSpin, antinucleonSpin_mul_e00]
      rw [add_comm]
    calc
      (E00 ⊗ₖ diracKinetic 1 uZ + E11 ⊗ₖ diracKinetic 1 uX +
          (1 : Mat2C) ⊗ₖ ((m : ℂ) • diracBeta) +
          pauli 0 ⊗ₖ (((VS + VV : ℝ) : ℂ) • (E00 ⊗ₖ (1 : Mat2C)))) *
          (E00 ⊗ₖ antinucleonSpinGen uZ k + E11 ⊗ₖ antinucleonSpinGen uX k)
          = (E00 ⊗ₖ diracKinetic 1 uZ + E11 ⊗ₖ diracKinetic 1 uX) *
              (E00 ⊗ₖ antinucleonSpinGen uZ k + E11 ⊗ₖ antinucleonSpinGen uX k) +
            ((1 : Mat2C) ⊗ₖ ((m : ℂ) • diracBeta)) *
              (E00 ⊗ₖ antinucleonSpinGen uZ k + E11 ⊗ₖ antinucleonSpinGen uX k) +
            (pauli 0 ⊗ₖ (((VS + VV : ℝ) : ℂ) • (E00 ⊗ₖ (1 : Mat2C)))) *
              (E00 ⊗ₖ antinucleonSpinGen uZ k + E11 ⊗ₖ antinucleonSpinGen uX k) := by noncomm_ring
      _ = _ := by rw [hkin_comm, hmass_comm, hpot_comm]; noncomm_ring

/-! ## 4. Exact Schur-Complement Mode Reflection Sign Placement (`Field K`) -/

/-- Exact fractional-linear Schur-complement transition for a single-mode `Pin^-(5,5)` reflection
with signature `s ≠ 0` (`X' * (Pi_⊥ + Σ_w X) = Σ̃_w + Pi_⊥ X`), placing `s⁻¹` on `(0,0)` and `(1,0)`. -/
theorem schur_reflection_transition_exact {K : Type*} [Field K]
    (s x11 x12 x21 x22 : K) (hs : s ≠ 0) (hx : x11 ≠ 0) :
    let PiPerp : Matrix (Fin 2) (Fin 2) K := !![0, 0; 0, 1]
    let SigmaW : Matrix (Fin 2) (Fin 2) K := !![s, 0; 0, 0]
    let tSigmaW : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, 0]
    let X : Matrix (Fin 2) (Fin 2) K := !![x11, x12; x21, x22]
    let X' : Matrix (Fin 2) (Fin 2) K :=
      !![s⁻¹ * x11⁻¹, -x11⁻¹ * x12; s⁻¹ * x21 * x11⁻¹, x22 - x21 * x11⁻¹ * x12]
    X' * (PiPerp + SigmaW * X) = tSigmaW + PiPerp * X := by
  intro PiPerp SigmaW tSigmaW X X'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [PiPerp, SigmaW, tSigmaW, X, X', Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    field_simp [hs, hx] <;>
    ring

theorem mat2K_noncomm_witness {K : Type*} [Field K] :
    ∃ A B : Matrix (Fin 2) (Fin 2) K, A * B ≠ B * A := by
  refine ⟨!![(1 : K), 0; 0, 0], !![0, 1; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Concrete witness separating the true Schur reflection signs `(s⁻¹ x11⁻¹, -x11⁻¹ x12, s⁻¹ x21 x11⁻¹)`
when `s = -1`: sign flip occurs on `(0, 0)` and `(1, 0)`, leaving `(0, 1)` positive when `x11=1, x12=-1`. -/
theorem schur_reflection_sign_placement_witness :
    let X' : Matrix (Fin 2) (Fin 2) ℝ :=
      !![(-1 : ℝ)⁻¹ * (1 : ℝ)⁻¹, -(1 : ℝ)⁻¹ * (-1 : ℝ);
         (-1 : ℝ)⁻¹ * (1 : ℝ) * (1 : ℝ)⁻¹, (2 : ℝ) - (1 : ℝ) * (1 : ℝ)⁻¹ * (-1 : ℝ)]
    X' 0 0 = -1 ∧ X' 0 1 = 1 ∧ X' 1 0 = -1 ∧ X' 1 1 = 3 := by
  norm_num [Matrix.of_apply]

end InfoGeometry.Nuclear.DiracPseudospinRMFSymmetryBridge

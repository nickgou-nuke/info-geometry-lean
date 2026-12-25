/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.RelativisticPeirceCausalConeKeldysh
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Plane-Wave Spinor Dyads, Boosts, Circular Polarization, and Isospin Doublet Tensor Product

Connects the relativistic Pauli soldering / circular-polarization Peirce decomposition in
`RelativisticPeirceCausalConeKeldysh.lean` directly to nucleon plane waves, Lorentz boosts,
wavevector / polarization factorization, and spinor `⊗` isospin doublets (zero `sorry`,
`admit`, or custom axioms):

1. **Null Plane-Wave Spinor Dyad (`spinorWavevector u := u uᴴ`)**:
   - Every Weyl 2-spinor `u : Fin 2 → ℂ` generates a Hermitian, positive-energy (`0 ≤ trace.re`),
     exact null (`det = 0`), rank-1 wavevector matrix invariant under local plane-wave
     `U(1)` phase (`α • u`, `α * star α = 1`).
   - Boosting the 4-wavevector (`K ↦ B K Bᴴ`) is identically equivalent to boosting the
     Weyl spinor (`u ↦ B *ᵥ u`).
2. **Massive Plane Wave (`p_μ p^μ = m²`), Spin Basis Sum, & Circular Polarization Screen**:
   - `massiveWavevector m B = (m : ℂ) • (B * Bᴴ)` decomposes as the incoherent sum of its
     boosted spin-up and spin-down null spinor dyads, satisfies exact Lorentz mass-shell
     invariance `det (massiveWavevector m B) = (m : ℂ)^2` for `B ∈ SL(2, ℂ)`, and bridges
     directly to the circular / Newman–Penrose Peirce projectors `P_up, P_down, sigmaPlus,
     sigmaMinus`.
3. **Nucleon Spinor `⊗` Isospin Doublet (`Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ`)**:
   - Spin Lorentz boosts `B ⊗ₖ 1` commute identically with `SU(2)_T` isospin rotations
     `1 ⊗ₖ U_T`.
   - Complete 4-part `(p↑, p↓, n↑, n↓)` commuting Peirce partition summing to `1`.
   - Factorized transport of wavevector/polarization `⊗` isospin density under `SL(2,ℂ) × SU(2)_T`.
-/

namespace InfoGeometry.OperatorAlgebra.PlaneWaveSpinorBoostIsospinPolarization

open scoped Matrix Kronecker
open RelativisticPeirceCausalConeKeldysh

/-! ## Part 1: Null Plane-Wave Spinor Dyad & Lorentz Boost Covariance -/

section SpinorWavevector

/-- Null plane-wave Hermitian wavevector matrix `K(u) = u uᴴ` built from a 2-spinor `u`. -/
def spinorWavevector (u : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (fun i j => u i * star (u j))

@[simp]
theorem spinorWavevector_apply (u : Fin 2 → ℂ) (i j : Fin 2) :
    spinorWavevector u i j = u i * star (u j) := rfl

/-- Explicit non-commutativity witness for the `2 × 2` spinor/Pauli algebra. -/
theorem pauli_peirce_noncomm_witness : P_up * sigmaPlus ≠ sigmaPlus * P_up :=
  RelativisticPeirceCausalConeKeldysh.peirce_noncomm_witness

/-- Any spinor wavevector dyad `u uᴴ` is Hermitian (`Kᴴ = K`). -/
theorem spinorWavevector_conjTranspose (u : Fin 2 → ℂ) :
    (spinorWavevector u)ᴴ = spinorWavevector u := by
  ext i j
  simp only [Matrix.conjTranspose_apply, spinorWavevector_apply, star_mul', star_star, mul_comm]

/-- **Exact Null / Lightlike Condition (`k_μ k^μ = det(u uᴴ) = 0`)**. -/
theorem spinorWavevector_det_zero (u : Fin 2 → ℂ) :
    (spinorWavevector u).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [spinorWavevector_apply]
  ring

/-- Non-negative energy component `2 k⁰ = Tr(u uᴴ) ≥ 0`. -/
theorem spinorWavevector_trace_re_nonneg (u : Fin 2 → ℂ) :
    0 ≤ ((spinorWavevector u).trace).re := by
  rw [Matrix.trace_fin_two]
  simp only [spinorWavevector_apply, Complex.star_def, Complex.add_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
  have h0 : 0 ≤ (u 0).re * (u 0).re + (u 0).im * (u 0).im :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have h1 : 0 ≤ (u 1).re * (u 1).re + (u 1).im * (u 1).im :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  exact add_nonneg h0 h1

theorem spinorWavevector_trace_im_zero (u : Fin 2 → ℂ) :
    ((spinorWavevector u).trace).im = 0 := by
  rw [Matrix.trace_fin_two]
  simp only [spinorWavevector_apply, Complex.star_def, Complex.add_im, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, mul_neg]
  ring

/-- **Plane-Wave Phase / Helicity `U(1)` Invariance**:
Multiplying the plane-wave spinor by any unit phase `α` (`α * star α = 1`, e.g. `exp(i k·x)`)
leaves the null wavevector `K(u) = u uᴴ` identically invariant. -/
theorem spinorWavevector_phase_invariant (α : ℂ) (hα : α * star α = 1) (u : Fin 2 → ℂ) :
    spinorWavevector (fun i => α * u i) = spinorWavevector u := by
  ext i j
  simp only [spinorWavevector_apply, star_mul]
  calc
    (α * u i) * (star (u j) * star α) = (α * star α) * (u i * star (u j)) := by ring
    _ = 1 * (u i * star (u j)) := by rw [hα]
    _ = u i * star (u j) := one_mul _

/-- **Boost Covariance (`B (u uᴴ) Bᴴ = (B u)(B u)ᴴ`)**:
Boosting the 4-wavevector by `B ∈ SL(2, ℂ)` acts directly by boosting the plane-wave spinor. -/
theorem spinorWavevector_boost_covariant (B : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) :
    B * spinorWavevector u * Bᴴ = spinorWavevector (B *ᵥ u) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, spinorWavevector_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul']
  ring

/-- Rank-1 nilpotent/projector law `(u uᴴ)² = Tr(u uᴴ) • (u uᴴ)`. -/
theorem spinorWavevector_mul_self (u : Fin 2 → ℂ) :
    spinorWavevector u * spinorWavevector u = (spinorWavevector u).trace • spinorWavevector u := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace_fin_two,
    spinorWavevector_apply, Fin.sum_univ_two]
  ring

end SpinorWavevector

/-! ## Part 2: Massive Plane Wave, Mass-Shell Invariant, & Circular Polarization Bridge -/

section MassivePlaneWaveAndPolarization

/-- Massive nucleon momentum Hermitian matrix `P = m (B Bᴴ)` from rest mass `m` and boost `B`. -/
def massiveWavevector (m : ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (m : ℂ) • (B * Bᴴ)

/-- Every massive plane-wave 4-momentum splits as the sum of its boosted spin-up and
spin-down null spinor dyads. -/
theorem massiveWavevector_eq_sum_dyads (m : ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    massiveWavevector m B =
      (m : ℂ) • (spinorWavevector (fun i => B i 0) + spinorWavevector (fun i => B i 1)) := by
  dsimp only [massiveWavevector]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
    spinorWavevector_apply, Fin.sum_univ_two]

theorem massiveWavevector_conjTranspose (m : ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (massiveWavevector m B)ᴴ = massiveWavevector m B := by
  dsimp only [massiveWavevector]
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
    Complex.star_def, Complex.conj_ofReal, Matrix.mul_apply, star_add, Complex.conj_conj,
    Fin.sum_univ_two]
  ring

theorem massiveWavevector_det (m : ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (massiveWavevector m B).det = (m : ℂ) ^ 2 * B.det * star B.det := by
  dsimp only [massiveWavevector]
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_conjTranspose]
  ring

/-- **Exact Lorentz Mass-Shell Invariant (`p_μ p^μ = det P = m²`)** for any boost `B ∈ SL(2, ℂ)`. -/
theorem massiveWavevector_det_sl2 (m : ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ) (hdet : B.det = 1) :
    (massiveWavevector m B).det = (m : ℂ) ^ 2 := by
  rw [massiveWavevector_det, hdet]
  simp

theorem massiveWavevector_boost_compose (m : ℝ) (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    B₂ * massiveWavevector m B₁ * B₂ᴴ = massiveWavevector m (B₂ * B₁) := by
  dsimp only [massiveWavevector]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul]
  congr 1
  noncomm_ring

/-- Reference rest-frame spin-up dyad equals the longitudinal circular Peirce ray `P_up`. -/
theorem spinorWavevector_basis0_eq_P_up :
    spinorWavevector ![1, 0] = P_up := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinorWavevector, P_up]

/-- Reference rest-frame spin-down dyad equals the conjugate longitudinal Peirce ray `P_down`. -/
theorem spinorWavevector_basis1_eq_P_down :
    spinorWavevector ![0, 1] = P_down := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinorWavevector, P_down]

/-- Circular raising/lowering operators `σ₊, σ₋` intertwine the two null spinor rays
`P_up` and `P_down` along the transverse circular-polarization screen. -/
theorem sigmaPlus_intertwine_spinorRays :
    P_up * sigmaPlus * P_down = sigmaPlus ∧
      P_down * sigmaMinus * P_up = sigmaMinus := by
  rw [sigmaPlus_eq, sigmaMinus_eq]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P_up, P_down]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P_up, P_down]

/-- Transverse helicity-`±1` circular-polarization amplitude extracted from any wavevector `K`. -/
theorem transverse_circular_projection (K : Matrix (Fin 2) (Fin 2) ℂ) :
    P_up * K * P_down = K 0 1 • sigmaPlus ∧
      P_down * K * P_up = K 1 0 • sigmaMinus := by
  rw [sigmaPlus_eq, sigmaMinus_eq]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P_up, P_down, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul,
        Matrix.vecHead, Matrix.vecTail]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P_up, P_down, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul,
        Matrix.vecHead, Matrix.vecTail]

end MassivePlaneWaveAndPolarization

/-! ## Part 3: Nucleon Spinor `⊗` Isospin Doublet & 4-Sector Peirce Partition -/

section SpinorIsospinDoublet

/-- **Spin Boost × Isospin Commutativity**:
Any Lorentz spinor boost `B ⊗ₖ 1` commutes identically with any `SU(2)_T` isospin rotation
`1 ⊗ₖ U_T` on the 4-component nucleon spinor-isospin space `(p↑, p↓, n↑, n↓)`. -/
theorem spinBoost_comm_isospin (B U_T : Matrix (Fin 2) (Fin 2) ℂ) :
    (B ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U_T) =
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U_T) * (B ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    mul_one, one_mul, one_mul, mul_one]

/-- Proton spin-up Peirce projector `P_↑ ⊗ₖ P_↑`. -/
def P_pUp : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := P_up ⊗ₖ P_up

/-- Proton spin-down Peirce projector `P_↓ ⊗ₖ P_↑`. -/
def P_pDown : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := P_down ⊗ₖ P_up

/-- Neutron spin-up Peirce projector `P_↑ ⊗ₖ P_↓`. -/
def P_nUp : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := P_up ⊗ₖ P_down

/-- Neutron spin-down Peirce projector `P_↓ ⊗ₖ P_↓`. -/
def P_nDown : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := P_down ⊗ₖ P_down

private lemma P_up_add_P_down : P_up + P_down = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P_up, P_down]

private lemma P_up_sq : P_up * P_up = P_up := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P_up, Matrix.mul_apply, Fin.sum_univ_two]

private lemma P_down_sq : P_down * P_down = P_down := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P_down, Matrix.mul_apply, Fin.sum_univ_two]

private lemma P_up_mul_P_down : P_up * P_down = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P_up, P_down, Matrix.mul_apply, Fin.sum_univ_two]

private lemma P_down_mul_P_up : P_down * P_up = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P_up, P_down, Matrix.mul_apply, Fin.sum_univ_two]

theorem nucleon_peirce_idem :
    P_pUp * P_pUp = P_pUp ∧ P_pDown * P_pDown = P_pDown ∧
      P_nUp * P_nUp = P_nUp ∧ P_nDown * P_nDown = P_nDown := by
  dsimp only [P_pUp, P_pDown, P_nUp, P_nDown]
  simp only [← Matrix.mul_kronecker_mul, P_up_sq, P_down_sq, and_self]

theorem nucleon_peirce_orthog :
    P_pUp * P_pDown = 0 ∧ P_pUp * P_nUp = 0 ∧ P_pUp * P_nDown = 0 ∧
      P_pDown * P_nUp = 0 ∧ P_pDown * P_nDown = 0 ∧ P_nUp * P_nDown = 0 := by
  dsimp only [P_pUp, P_pDown, P_nUp, P_nDown]
  simp only [← Matrix.mul_kronecker_mul, P_up_mul_P_down, P_down_mul_P_up,
    Matrix.zero_kronecker, Matrix.kronecker_zero, and_self]

/-- Complete 4-sector nucleon spinor `⊗` isospin Peirce resolution of identity. -/
theorem nucleon_peirce_complete :
    P_pUp + P_pDown + P_nUp + P_nDown = 1 := by
  dsimp only [P_pUp, P_pDown, P_nUp, P_nDown]
  calc
    P_up ⊗ₖ P_up + P_down ⊗ₖ P_up + P_up ⊗ₖ P_down + P_down ⊗ₖ P_down
        = (P_up ⊗ₖ P_up + P_down ⊗ₖ P_up) + (P_up ⊗ₖ P_down + P_down ⊗ₖ P_down) := by abel
    _ = (P_up + P_down) ⊗ₖ P_up + (P_up + P_down) ⊗ₖ P_down := by
          rw [Matrix.add_kronecker, Matrix.add_kronecker]
    _ = (P_up + P_down) ⊗ₖ (P_up + P_down) := by rw [Matrix.kronecker_add]
    _ = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [P_up_add_P_down]
    _ = 1 := Matrix.one_kronecker_one

/-- **Factorized Spin-Wavevector `⊗` Isospin-Density Transport** under `SL(2, ℂ) × SU(2)_T`. -/
theorem nucleon_planeWave_factorized (B U_T K_spin ρ_iso : Matrix (Fin 2) (Fin 2) ℂ) :
    (B ⊗ₖ U_T) * (K_spin ⊗ₖ ρ_iso) * (B ⊗ₖ U_T)ᴴ =
      (B * K_spin * Bᴴ) ⊗ₖ (U_T * ρ_iso * U_Tᴴ) := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

/-- Factorized Lorentz mass-shell & isospin purity determinant of a nucleon plane-wave tensor:
`det(K_spin ⊗ₖ ρ_iso) = (det K_spin)² * (det ρ_iso)²`. -/
theorem nucleon_planeWave_det (K_spin ρ_iso : Matrix (Fin 2) (Fin 2) ℂ) :
    (K_spin ⊗ₖ ρ_iso).det = K_spin.det ^ 2 * ρ_iso.det ^ 2 := by
  rw [Matrix.det_kronecker, Fintype.card_fin]

end SpinorIsospinDoublet

end InfoGeometry.OperatorAlgebra.PlaneWaveSpinorBoostIsospinPolarization

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Physics.NuclearFiveGradeCommonCarrierRepresentation

/-!
# Linearized spin-2 TT quadrupole coupling, acoustic enhancement, and CCR `g⁽²⁾`

This module complements `NuclearFiveGradeCommonCarrierRepresentation` and
`proofs/PikovskiClockAndGravitonG2.lean` by formalizing:

1. **Spin-2 transverse-traceless (TT) gravitational perturbations** `(h₊, h_×)`
   on `Mat3R`: symmetry, zero trace, propagation orthogonality, helicity-2
   double-angle rotation `R_z(θ) h₊ R_z(θ)ᵀ = cos(2θ) h₊ + sin(2θ) h_×`, and
   the contrast with a spin-1 dipole vector under a `π` rotation.
2. **Quadrupole selection rule & macroscopic acoustic amplification**: zero overlap
   with isotropic monopole perturbations `c • 1`, nonzero quadrupole norm, and
   the resonant acoustic cross-section scaling `8π M v_s² / (ℏ ω)` relative to
   the Planck area `ℓ_P²`, with an explicit quartz-resonator lower bound (`> 10³³`).
3. **CCR normally ordered factorial identity** directly on the repo's
   `NuclearFiveGradeCommonCarrierRepresentation.Operator`:
   `a† a† a a = N (N - 1)`, exact annihilating action on a single-phonon Fock
   state `phononFockState 1`, and two-phonon energy step `2 ℏ ω`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.LinearizedGravitonPhononQuadrupole

open Matrix
open InfoGeometry.Algebra
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Physics.NuclearFiveGradeCommonCarrierRepresentation

/-! ## 1. Pure scalar trigonometric & scaling helpers (no matrix carriers) -/

private lemma scalar_cos_sq_add_sin_sq (θ : ℝ) :
    Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
  have h := Real.cos_sq_add_sin_sq θ
  nlinarith

private lemma scalar_sin_sq_add_cos_sq (θ : ℝ) :
    Real.sin θ * Real.sin θ + Real.cos θ * Real.cos θ = 1 := by
  have h := Real.cos_sq_add_sin_sq θ
  nlinarith

private lemma scalar_comm_sub_zero (a b : ℝ) :
    a * b + -(b * a) = 0 := by
  ring

private lemma scalar_cos_two_mul_h (h θ : ℝ) :
    Real.cos θ * h * Real.cos θ + -(Real.sin θ * h * Real.sin θ) =
      Real.cos (2 * θ) * h := by
  have hcos : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 :=
    Real.cos_two_mul' θ
  rw [hcos]
  ring

private lemma scalar_sin_two_mul_h (h θ : ℝ) :
    Real.cos θ * h * Real.sin θ + Real.sin θ * h * Real.cos θ =
      Real.sin (2 * θ) * h := by
  have hsin : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ :=
    Real.sin_two_mul θ
  rw [hsin]
  ring

private lemma scalar_sin_two_mul_h_comm (h θ : ℝ) :
    Real.sin θ * h * Real.cos θ + Real.cos θ * h * Real.sin θ =
      Real.sin (2 * θ) * h := by
  have hsin : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ :=
    Real.sin_two_mul θ
  rw [hsin]
  ring

private lemma scalar_neg_cos_two_mul_h (h θ : ℝ) :
    Real.sin θ * h * Real.sin θ + -(Real.cos θ * h * Real.cos θ) =
      -(Real.cos (2 * θ) * h) := by
  have hcos : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 :=
    Real.cos_two_mul' θ
  rw [hcos]
  ring

private lemma scalar_neg_sin_two_mul_h (h θ : ℝ) :
    -(Real.sin θ * h * Real.cos θ) + -(Real.cos θ * h * Real.sin θ) =
      -(Real.sin (2 * θ) * h) := by
  have hsin : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ :=
    Real.sin_two_mul θ
  rw [hsin]
  ring

private lemma scalar_cos_two_mul_cross (h θ : ℝ) :
    -(Real.sin θ * h * Real.sin θ) + Real.cos θ * h * Real.cos θ =
      Real.cos (2 * θ) * h := by
  have hcos : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 :=
    Real.cos_two_mul' θ
  rw [hcos]
  ring

private lemma scalar_two_mul_pi_div_two :
    2 * (Real.pi / 2) = Real.pi := by
  ring

private lemma scalar_two_h_sq (h : ℝ) : h * h + h * h = 2 * h ^ 2 := by
  ring

private lemma scalar_two_hbar_omega (hbar ω : ℝ) :
    hbar * ω + hbar * ω = 2 * (hbar * ω) := by
  ring

private lemma scalar_cross_section_cancel_pi
    (M vs hbar f : ℝ) (hpi : Real.pi ≠ 0) :
    8 * Real.pi * M * vs ^ 2 / (hbar * (2 * Real.pi * f)) =
      4 * M * vs ^ 2 / (hbar * f) := by
  field_simp [hpi]
  ring

private lemma scalar_kHz_bound {hbar : ℝ} (hpos : 0 < hbar) (hle : hbar ≤ 11e-35) :
    (10 : ℝ) ^ 38 < 4 * (1 : ℝ) * (5000 : ℝ) ^ 2 / (hbar * 1000) := by
  have hden_pos : 0 < hbar * 1000 := mul_pos hpos (by norm_num)
  have hden_le : hbar * 1000 ≤ 11e-35 * 1000 := mul_le_mul_of_nonneg_right hle (by norm_num)
  rw [lt_div_iff₀ hden_pos]
  nlinarith

private lemma scalar_MHz_bound {hbar : ℝ} (hpos : 0 < hbar) (hle : hbar ≤ 11e-35) :
    (10 : ℝ) ^ 33 < 4 * (1 : ℝ) * (5000 : ℝ) ^ 2 / (hbar * (10 : ℝ) ^ 8) := by
  have hden_pos : 0 < hbar * (10 : ℝ) ^ 8 := mul_pos hpos (by norm_num)
  have hden_le : hbar * (10 : ℝ) ^ 8 ≤ 11e-35 * (10 : ℝ) ^ 8 :=
    mul_le_mul_of_nonneg_right hle (by norm_num)
  rw [lt_div_iff₀ hden_pos]
  nlinarith

/-! ## 2. Transverse-traceless spin-2 perturbations and helicity-2 rotation -/

/-- Plus-polarization TT gravitational wave tensor propagating along the `z`-axis. -/
def hPlus (h : ℝ) : Mat3R :=
  !![h, 0, 0; 0, -h, 0; 0, 0, 0]

/-- Cross-polarization TT gravitational wave tensor propagating along the `z`-axis. -/
def hCross (h : ℝ) : Mat3R :=
  !![0, h, 0; h, 0, 0; 0, 0, 0]

/-- Spatial rotation about the propagation `z`-axis by angle `θ`. -/
def rotZ (θ : ℝ) : Mat3R :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

/-- Unit propagation vector along the `z`-axis. -/
def propagationAxisZ : Fin 3 → ℝ := ![0, 0, 1]

/-- Unit spin-1 dipole vector along the `x`-axis. -/
def spin1DipoleX : Fin 3 → ℝ := ![1, 0, 0]

theorem hPlus_transpose (h : ℝ) : (hPlus h)ᵀ = hPlus h := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hPlus]

theorem hCross_transpose (h : ℝ) : (hCross h)ᵀ = hCross h := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hCross]

theorem hPlus_trace (h : ℝ) : Matrix.trace (hPlus h) = 0 := by
  simp [Matrix.trace, Fin.sum_univ_three, hPlus]

theorem hCross_trace (h : ℝ) : Matrix.trace (hCross h) = 0 := by
  simp [Matrix.trace, Fin.sum_univ_three, hCross]

theorem hPlus_transverse_z (h : ℝ) : hPlus h *ᵥ propagationAxisZ = 0 := by
  ext i
  fin_cases i <;> simp [hPlus, propagationAxisZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem hCross_transverse_z (h : ℝ) : hCross h *ᵥ propagationAxisZ = 0 := by
  ext i
  fin_cases i <;> simp [hCross, propagationAxisZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Closed non-commutativity witness for the `Mat3R` spin-2 matrix carrier:
`(hPlus 1 * hCross 1) 0 1 = 1 ≠ -1 = (hCross 1 * hPlus 1) 0 1`. -/
theorem hPlus_hCross_noncomm_witness :
    hPlus 1 * hCross 1 ≠ hCross 1 * hPlus 1 := by
  intro hEq
  have h01 := congrArg (fun M : Mat3R => M 0 1) hEq
  simp [hPlus, hCross, Matrix.mul_apply, Fin.sum_univ_three] at h01
  norm_num at h01

theorem rotZ_mul_transpose (θ : ℝ) : rotZ θ * (rotZ θ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three,
      scalar_cos_sq_add_sin_sq, scalar_sin_sq_add_cos_sq, scalar_comm_sub_zero]

/-- Spin-2 double-angle law for the `h₊` mode under a spatial `z`-rotation. -/
theorem spin2_hPlus_rotZ (h θ : ℝ) :
    rotZ θ * hPlus h * (rotZ θ)ᵀ =
      Real.cos (2 * θ) • hPlus h + Real.sin (2 * θ) • hCross h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, hPlus, hCross, Matrix.mul_apply, Fin.sum_univ_three,
      scalar_cos_two_mul_h, scalar_sin_two_mul_h, scalar_sin_two_mul_h_comm,
      scalar_neg_cos_two_mul_h]

/-- Spin-2 double-angle law for the `h_×` mode under a spatial `z`-rotation. -/
theorem spin2_hCross_rotZ (h θ : ℝ) :
    rotZ θ * hCross h * (rotZ θ)ᵀ =
      (-Real.sin (2 * θ)) • hPlus h + Real.cos (2 * θ) • hCross h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, hPlus, hCross, Matrix.mul_apply, Fin.sum_univ_three,
      scalar_neg_sin_two_mul_h, scalar_cos_two_mul_cross,
      scalar_cos_two_mul_h, scalar_sin_two_mul_h]

/-- Rotating a spin-2 `h₊` tensor by `π / 2` flips its sign, whereas rotating by `π`
leaves it invariant. -/
theorem spin2_pi_half_flip (h : ℝ) :
    rotZ (Real.pi / 2) * hPlus h * (rotZ (Real.pi / 2))ᵀ = -(hPlus h) := by
  rw [spin2_hPlus_rotZ, scalar_two_mul_pi_div_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hPlus, hCross]

theorem spin2_pi_invariant (h : ℝ) :
    rotZ Real.pi * hPlus h * (rotZ Real.pi)ᵀ = hPlus h := by
  rw [spin2_hPlus_rotZ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hPlus, hCross]

/-- By contrast, a spin-1 dipole vector reverses sign under a `π` rotation. -/
theorem spin1_pi_sign_flip :
    rotZ Real.pi *ᵥ spin1DipoleX = -spin1DipoleX := by
  ext i
  fin_cases i <;> simp [rotZ, spin1DipoleX, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-! ## 3. Quadrupole trace selection rule and acoustic cross-section enhancement -/

/-- Frobenius / trace quadrupole overlap on `Mat3R`. -/
def quadrupoleOverlap (A B : Mat3R) : ℝ :=
  Matrix.trace (A * B)

/-- Any trace-free TT perturbation has identically zero coupling to an isotropic
scalar/monopole mode `c • (1 : Mat3R)`. -/
theorem tt_monopole_selection_zero
    (H : Mat3R) (hTr : Matrix.trace H = 0) (c : ℝ) :
    quadrupoleOverlap H (c • (1 : Mat3R)) = 0 := by
  simp [quadrupoleOverlap, Matrix.trace_smul, hTr]

theorem hPlus_hCross_orthogonal (h : ℝ) :
    quadrupoleOverlap (hPlus h) (hCross h) = 0 := by
  simp [quadrupoleOverlap, Matrix.trace, Fin.sum_univ_three, hPlus, hCross]

theorem hPlus_self_overlap (h : ℝ) :
    quadrupoleOverlap (hPlus h) (hPlus h) = 2 * h ^ 2 := by
  simp [quadrupoleOverlap, Matrix.trace, Fin.sum_univ_three, hPlus, scalar_two_h_sq]

/-- Dimensionless resonant acoustic-quadrupole enhancement factor `8π M v_s² / (ℏ ω)`
over the single-atom Planck area `ℓ_P²`. -/
def acousticCrossSectionRatio (M vs hbar ω : ℝ) : ℝ :=
  8 * Real.pi * M * vs ^ 2 / (hbar * ω)

/-- Resonant graviton-to-phonon absorption cross section `σ = ratio * ℓ_P²`. -/
def acousticCrossSection (M vs hbar ω lP : ℝ) : ℝ :=
  acousticCrossSectionRatio M vs hbar ω * lP ^ 2

theorem acousticCrossSectionRatio_pos
    {M vs hbar ω : ℝ} (hM : 0 < M) (hvs : vs ≠ 0) (hh : 0 < hbar) (hω : 0 < ω) :
    0 < acousticCrossSectionRatio M vs hbar ω := by
  unfold acousticCrossSectionRatio
  have hpi : 0 < Real.pi := Real.pi_pos
  have hvs2 : 0 < vs ^ 2 := sq_pos_of_ne_zero hvs
  have hnum : 0 < 8 * Real.pi * M * vs ^ 2 :=
    mul_pos (mul_pos (mul_pos (by norm_num) hpi) hM) hvs2
  have hden : 0 < hbar * ω := mul_pos hh hω
  exact div_pos hnum hden

theorem acousticCrossSectionRatio_at_freq (M vs hbar f : ℝ) :
    acousticCrossSectionRatio M vs hbar (2 * Real.pi * f) =
      4 * M * vs ^ 2 / (hbar * f) := by
  unfold acousticCrossSectionRatio
  exact scalar_cross_section_cancel_pi M vs hbar f Real.pi_ne_zero

/-- For a `1 kg` crystalline bar (`v_s = 5000 m/s`) at `1 kHz`, the acoustic cross section
exceeds `10³⁸` times the single-atom Planck area `ℓ_P²`. -/
theorem kilogram_quartz_kHz_amplification
    {hbar : ℝ} (hh : 0 < hbar) (hle : hbar ≤ 11e-35) :
    (10 : ℝ) ^ 38 < acousticCrossSectionRatio 1 5000 hbar (2 * Real.pi * 1000) := by
  rw [acousticCrossSectionRatio_at_freq]
  exact scalar_kHz_bound hh hle

/-- At `100 MHz` (`10⁸ Hz`), a `1 kg` quartz resonator still retains `> 10³³` enhancement over `ℓ_P²`. -/
theorem kilogram_quartz_MHz_amplification
    {hbar : ℝ} (hh : 0 < hbar) (hle : hbar ≤ 11e-35) :
    (10 : ℝ) ^ 33 < acousticCrossSectionRatio 1 5000 hbar (2 * Real.pi * (10 : ℝ) ^ 8) := by
  rw [acousticCrossSectionRatio_at_freq]
  exact scalar_MHz_bound hh hle

/-! ## 4. Exact CCR `g⁽²⁾` operator algebra on `NuclearFiveGradeCommonCarrierRepresentation` -/

/-- Normally ordered second-factorial operator `a† a† a a` on the repo's bosonic CCR carrier. -/
def phononSecondFactorial : Operator :=
  phononCreation * phononCreation * phononAnnihilation * phononAnnihilation

/-- Exact algebraic CCR identity `a† a† a a = N (N - 1)` on the infinite-dimensional
carrier `Operator = Module.End ℝ (ℕ → Fin 4 → NativeZorn)`. -/
theorem phononSecondFactorial_eq_number_mul_pred :
    phononSecondFactorial = phononNumber * (phononNumber - 1) := by
  have hmove : phononAnnihilation * phononCreation =
      phononCreation * phononAnnihilation + 1 := by
    have h := sub_eq_iff_eq_add.mp phonon_CCR
    simpa [add_comm] using h
  unfold phononSecondFactorial phononNumber
  symm
  rw [mul_sub, mul_one]
  calc
    (phononCreation * phononAnnihilation) * (phononCreation * phononAnnihilation) -
        phononCreation * phononAnnihilation
        = phononCreation * ((phononAnnihilation * phononCreation) * phononAnnihilation) -
            phononCreation * phononAnnihilation := by
          simp only [mul_assoc]
    _ = phononCreation * ((phononCreation * phononAnnihilation + 1) * phononAnnihilation) -
          phononCreation * phononAnnihilation := by
          rw [hmove]
    _ = phononCreation * ((phononCreation * phononAnnihilation) * phononAnnihilation) +
          phononCreation * phononAnnihilation -
          phononCreation * phononAnnihilation := by
          rw [add_mul, one_mul, mul_add]
    _ = phononCreation * phononCreation * phononAnnihilation * phononAnnihilation := by
          rw [add_sub_cancel_right]
          simp only [← mul_assoc]

/-- Two-phonon creation energy commutator `[H_ph, (a†)²] = 2 ℏ ω (a†)²`. -/
theorem phononPairCreation_hamiltonian_commutator (hbar ω : ℝ) :
    phononHamiltonian hbar ω * (phononCreation * phononCreation) -
      (phononCreation * phononCreation) * phononHamiltonian hbar ω =
        (2 * (hbar * ω)) • (phononCreation * phononCreation) := by
  have h1 := phononHamiltonian_creation_commutator hbar ω
  have hmove : phononHamiltonian hbar ω * phononCreation =
      phononCreation * phononHamiltonian hbar ω + (hbar * ω) • phononCreation := by
    have h := sub_eq_iff_eq_add.mp h1
    simpa [add_comm] using h
  calc
    phononHamiltonian hbar ω * (phononCreation * phononCreation) -
        (phononCreation * phononCreation) * phononHamiltonian hbar ω
        = (phononHamiltonian hbar ω * phononCreation) * phononCreation -
            phononCreation * (phononCreation * phononHamiltonian hbar ω) := by
          simp only [mul_assoc]
    _ = (phononCreation * phononHamiltonian hbar ω + (hbar * ω) • phononCreation) * phononCreation -
          phononCreation * (phononCreation * phononHamiltonian hbar ω) := by
          rw [hmove]
    _ = phononCreation * (phononHamiltonian hbar ω * phononCreation) +
          (hbar * ω) • (phononCreation * phononCreation) -
          phononCreation * (phononCreation * phononHamiltonian hbar ω) := by
          rw [add_mul, smul_mul_assoc, mul_assoc]
    _ = phononCreation * (phononCreation * phononHamiltonian hbar ω + (hbar * ω) • phononCreation) +
          (hbar * ω) • (phononCreation * phononCreation) -
          phononCreation * (phononCreation * phononHamiltonian hbar ω) := by
          rw [hmove]
    _ = (hbar * ω) • (phononCreation * phononCreation) +
          (hbar * ω) • (phononCreation * phononCreation) := by
          rw [mul_add, mul_smul_comm]
          abel
    _ = (2 * (hbar * ω)) • (phononCreation * phononCreation) := by
          rw [← add_smul, scalar_two_hbar_omega]

/-- Canonical occupation basis vector supported strictly at phonon level `n`. -/
def phononFockState (n : ℕ) : Carrier :=
  fun k _ => if k = n then ZornVectorMatrix.one else 0

theorem phononFockState_zero_ne_zero : phononFockState 0 ≠ 0 := by
  intro hZero
  have h00 := congrArg (fun ψ : Carrier => (ψ 0 0).a) hZero
  simp [phononFockState, ZornVectorMatrix.one] at h00

/-- Non-commutativity witness for the `Operator` carrier:
`a a† ≠ a† a` because `[a, a†] = 1` acts non-trivially on `phononFockState 0`. -/
theorem phononOperators_noncomm_witness :
    phononAnnihilation * phononCreation ≠ phononCreation * phononAnnihilation := by
  intro hComm
  have hDiff : phononAnnihilation * phononCreation - phononCreation * phononAnnihilation = 0 :=
    sub_eq_zero.mpr hComm
  rw [phonon_CCR] at hDiff
  have hOneZero : (1 : Operator) (phononFockState 0) = 0 := by
    rw [hDiff]
    simp
  apply phononFockState_zero_ne_zero
  simpa using hOneZero

theorem phononNumber_fockState (n : ℕ) :
    phononNumber (phononFockState n) = (n : ℝ) • phononFockState n := by
  funext k i
  unfold phononNumber
  change phononCreation (phononAnnihilation (phononFockState n)) k i =
    (n : ℝ) • phononFockState n k i
  cases k with
  | zero =>
      simp only [phononCreation, phononAnnihilation, LinearMap.coe_mk, AddHom.coe_mk, phononFockState]
      by_cases h0 : (0 : ℕ) = n
      · subst h0
        simp [zero_smul]
      · simp [h0]
  | succ m =>
      simp only [phononCreation, phononAnnihilation, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.smul_apply, phononFockState]
      by_cases hm : m + 1 = n
      · subst hm
        simp [Nat.cast_succ]
      · simp [hm]

/-- On every Fock level `n`, `a† a† a a |n⟩ = n (n - 1) |n⟩`. -/
theorem phononSecondFactorial_fockState (n : ℕ) :
    phononSecondFactorial (phononFockState n) =
      ((n : ℝ) * ((n : ℝ) - 1)) • phononFockState n := by
  rw [phononSecondFactorial_eq_number_mul_pred]
  change phononNumber ((phononNumber - 1) (phononFockState n)) = _
  have hsub : (phononNumber - 1) (phononFockState n) =
      (((n : ℝ) - 1) • phononFockState n) := by
    simp [phononNumber_fockState, sub_smul]
  rw [hsub, map_smul, phononNumber_fockState, smul_smul,
    mul_comm ((n : ℝ) - 1) (n : ℝ)]

/-- Exact operator-level zero second-factorial expectation on a single-phonon state
`|1⟩`, certifying `g⁽²⁾(0) = 0` antibunching directly on the carrier. -/
theorem phononSecondFactorial_singlePhonon_zero :
    phononSecondFactorial (phononFockState 1) = 0 := by
  rw [phononSecondFactorial_fockState]
  simp

end InfoGeometry.Physics.LinearizedGravitonPhononQuadrupole

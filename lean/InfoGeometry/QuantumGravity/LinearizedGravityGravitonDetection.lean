/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Physics.SolderingSpinConnectionBogoliubov
import InfoGeometry.Physics.MaxwellSourceReduction
import InfoGeometry.Physics.NuclearPhononRPAAlgebra

/-!
# Linearized Gravity, Spin-2 TT Gravitons, GEM Wave Equations, and Dyson's Bound

Formalizes the classical-to-quantum linearized gravity and graviton-detection
architecture:

1. **Linearized metric perturbation, trace reversal, Lorenz gauge, and graviton energy:**
   `g = η + ε h`, `g⁻¹ ≈ η - ε η h η`, residual `O(ε²)`, trace-reversed perturbation
   `h̄ = h - (tr(η h)/2) η` (involution), Lorenz divergence `∂^μ h̄_{μν} = 0`,
   scalar d'Alembertian `□ f = 0`, explicit TT plane-wave solution, null dispersion
   via `MaxwellSourceReduction.eta4_toBilin'_apply`, and `E = ℏ ω = h f`.
2. **Gravito-electromagnetic (GEM) Maxwell-like equations:**
   `div3`, `curl3`, `dt3`, and `laplacian3` via Mathlib `deriv`, general vacuum wave
   theorems for `E_g` and `B_g` under `C²` mixed-partial symmetry, and an explicit
   nontrivial vacuum GEM plane-wave solution `(egPlaneWave, bgPlaneWave)`.
3. **Transverse-traceless (TT) spin-2 polarization space (`finrank = 2`):**
   `h_+` and `h_×` basis equivalence `(Fin 2 → ℝ) ≃ₗ[ℝ] ttPolarizationSpace` and
   `Module.finrank ℝ ttPolarizationSpace = 2`, matching the 2-DOF Maxwell quotient.
4. **Traceless mass quadrupole coupling and spin-0 / spin-1 / dipole exclusion:**
   TT strain couples exclusively to the traceless quadrupole `Q - (tr Q / 3) I`,
   excludes spin-0 scalar traces and spin-1 antisymmetric tensors, and vanishes
   on odd-parity `l = 1` electronic dipole transitions and symmetric-bar mass dipoles,
   while preserving even-parity `l = 2` quadrupole modes.
5. **Dyson's bound, macroscopic acoustic cross-section boost, SI separation, and `|0⟩ → |1⟩` phonon excitation:**
   `σ_atom = α_q ℓ_P²`, bandwidth-normalized `σ_macro = κ_res G M v_s² / (c³ Δω)`,
   explicit SI numerical separation (~40 orders of magnitude and LIGO-flux coincidence
   rate), and single-phonon excitation `|0⟩ → |1⟩` on `PhononRPA`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.QuantumGravity.LinearizedGravityGravitonDetection

open Matrix
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Physics.SolderingSpinConnectionBogoliubov
open InfoGeometry.Physics.MaxwellSourceReduction
open InfoGeometry.Physics.NuclearPhononRPA

/-! ## 0. Pure Scalar Helpers & Closed Non-Commutativity Witnesses (Trap T16) -/

private lemma scalar_trace_rev (r : ℝ) : r - (r / 2) * 4 = -r := by
  ring

private lemma scalar_eq_neg_self (a : ℝ) (h : a = -a) : a = 0 := by
  linarith [h]

/-- Upper-triangular shift witness in `Matrix (Fin 4) (Fin 4) ℝ`. -/
def m4rWitnessA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- Diagonal weight witness in `Matrix (Fin 4) (Fin 4) ℝ`. -/
def m4rWitnessB : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, 0, 0, 0]

/-- Closed non-commutativity witness for `Matrix (Fin 4) (Fin 4) ℝ` (`M4R`). -/
theorem m4r_noncomm_witness : m4rWitnessA * m4rWitnessB ≠ m4rWitnessB * m4rWitnessA := by
  intro hEq
  have h01 := congrFun (congrFun hEq 0) 1
  simp [m4rWitnessA, m4rWitnessB, Matrix.mul_apply] at h01

/-- Elementary `e₀₁` matrix in `Matrix (Fin 3) (Fin 3) ℝ`. -/
def mat3rWitnessA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- Elementary `e₁₀` matrix in `Matrix (Fin 3) (Fin 3) ℝ`. -/
def mat3rWitnessB : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0

/-- Closed non-commutativity witness for `Matrix (Fin 3) (Fin 3) ℝ` (`Mat3R`). -/
theorem mat3r_noncomm_witness : mat3rWitnessA * mat3rWitnessB ≠ mat3rWitnessB * mat3rWitnessA := by
  intro hEq
  have h00 := congrFun (congrFun hEq 0) 0
  simp [mat3rWitnessA, mat3rWitnessB, Matrix.mul_apply] at h00

/-! ## 1. Linearized Metric, Trace-Reversed Perturbation, Lorenz Gauge, and Wave Equation -/

/-- Linearized metric `g = η + ε h`. -/
def linearizedMetric (eps : ℝ) (h : M4R) : M4R :=
  eta4 + eps • h

/-- First-order inverse metric `g⁻¹ = η - ε (η h η)`. -/
def linearizedInvMetric (eps : ℝ) (h : M4R) : M4R :=
  eta4 - eps • (eta4 * h * eta4)

/-- Minkowski metric squares to the identity: `η² = I`. -/
theorem eta4_sq : eta4 * eta4 = (1 : M4R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eta4, Matrix.mul_apply, diagonal]

/-- First-order inverse metric residual is strictly `O(ε²)`. -/
theorem linearized_metric_inverse_residual (eps : ℝ) (h : M4R) :
    linearizedMetric eps h * linearizedInvMetric eps h =
      (1 : M4R) - (eps ^ 2) • ((h * eta4) * (h * eta4)) := by
  unfold linearizedMetric linearizedInvMetric
  rw [add_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    smul_mul_assoc, smul_smul]
  have h1 : eta4 * (eta4 * h * eta4) = h * eta4 := by
    calc
      eta4 * (eta4 * h * eta4) = (eta4 * eta4) * h * eta4 := by simp only [mul_assoc]
      _ = (1 : M4R) * h * eta4 := by rw [eta4_sq]
      _ = h * eta4 := by simp
  have h2 : h * (eta4 * h * eta4) = (h * eta4) * (h * eta4) := by
    simp only [mul_assoc]
  rw [eta4_sq, h1, h2]
  have heps : eps * eps = eps ^ 2 := (sq eps).symm
  rw [heps]
  abel

/-- Minkowski trace `h^μ_μ = tr(η h)`. -/
def minkowskiTrace (h : M4R) : ℝ :=
  Matrix.trace (eta4 * h)

/-- Trace-reversed metric perturbation `h̄ = h - (tr(η h) / 2) η`. -/
def traceReversed (h : M4R) : M4R :=
  h - (minkowskiTrace h / 2) • eta4

/-- Minkowski trace of `η` itself is `4`. -/
theorem minkowskiTrace_eta4 : minkowskiTrace eta4 = 4 := by
  unfold minkowskiTrace
  rw [eta4_sq]
  simp [Matrix.trace_one, Fintype.card_fin]

/-- Trace of the trace-reversed perturbation flips sign: `tr(η h̄) = -tr(η h)`. -/
theorem traceReversed_trace (h : M4R) :
    minkowskiTrace (traceReversed h) = -minkowskiTrace h := by
  unfold minkowskiTrace traceReversed
  rw [mul_sub, mul_smul_comm, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  change minkowskiTrace h - (minkowskiTrace h / 2) * minkowskiTrace eta4 = -minkowskiTrace h
  rw [minkowskiTrace_eta4]
  exact scalar_trace_rev (minkowskiTrace h)

/-- Trace reversal is an involution: `h̄̄ = h`. -/
theorem traceReversed_traceReversed (h : M4R) :
    traceReversed (traceReversed h) = h := by
  nth_rw 1 [traceReversed]
  rw [traceReversed_trace, traceReversed]
  have hsmul : -minkowskiTrace h / 2 = -(minkowskiTrace h / 2) := by
    rw [neg_div]
  rw [hsmul, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- For traceless perturbations (`tr(η h) = 0`), trace reversal acts as the identity. -/
theorem traceReversed_eq_self_of_trace_zero (h : M4R) (htr : minkowskiTrace h = 0) :
    traceReversed h = h := by
  simp [traceReversed, htr]

/-- Coordinate partial derivative of a scalar field on `Fin 4 → ℝ`. -/
def partialDerivScalar4 (f : (Fin 4 → ℝ) → ℝ) (α : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  deriv (fun u : ℝ => f (Function.update x α u)) (x α)

/-- Coordinate partial derivative of a spacetime tensor field `(Fin 4 → ℝ) → M4R`. -/
def partialDeriv4 (hField : (Fin 4 → ℝ) → M4R) (α : Fin 4) (x : Fin 4 → ℝ) : M4R :=
  Matrix.of fun μ ν => partialDerivScalar4 (fun y => hField y μ ν) α x

/-- Lorenz-gauge divergence `∂^μ h̄_{μν} = ∑ μ, η_{μμ} ∂_μ h̄_{μν}`. -/
def lorenzDiv (hField : (Fin 4 → ℝ) → M4R) (x : Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  ∑ μ : Fin 4, eta4 μ μ * partialDeriv4 hField μ x μ ν

/-- Lorenz gauge condition `∂^μ h̄_{μν} = 0` everywhere on spacetime. -/
def InLorenzGauge (hField : (Fin 4 → ℝ) → M4R) : Prop :=
  ∀ x ν, lorenzDiv hField x ν = 0

/-- Minkowski scalar d'Alembertian `□ f = ∑ μ, η_{μμ} ∂_μ² f`. -/
def boxScalar (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, eta4 μ μ * deriv (fun s : ℝ => deriv (fun u : ℝ => f (Function.update x μ u)) s) (x μ)

/-- Transverse-traceless (TT) spatial polarization subspace of `M4R` for propagation along `z`. -/
def ttPolarizationSpace : Submodule ℝ M4R where
  carrier := { h : M4R |
    hᵀ = h ∧
    (∀ μ : Fin 4, h 0 μ = 0 ∧ h μ 0 = 0) ∧
    (∀ μ : Fin 4, h 3 μ = 0 ∧ h μ 3 = 0) ∧
    Matrix.trace h = 0 }
  zero_mem' := by
    refine ⟨transpose_zero, fun μ => ⟨rfl, rfl⟩, fun μ => ⟨rfl, rfl⟩, Matrix.trace_zero _ _⟩
  add_mem' {a b} ha hb := by
    rcases ha with ⟨haT, ha0, ha3, haTr⟩
    rcases hb with ⟨hbT, hb0, hb3, hbTr⟩
    refine ⟨by rw [transpose_add, haT, hbT], ?_, ?_, ?_⟩
    · intro μ
      exact ⟨by simp [(ha0 μ).1, (hb0 μ).1], by simp [(ha0 μ).2, (hb0 μ).2]⟩
    · intro μ
      exact ⟨by simp [(ha3 μ).1, (hb3 μ).1], by simp [(ha3 μ).2, (hb3 μ).2]⟩
    · rw [Matrix.trace_add, haTr, hbTr, add_zero]
  smul_mem' c {a} ha := by
    rcases ha with ⟨haT, ha0, ha3, haTr⟩
    refine ⟨by rw [transpose_smul, haT], ?_, ?_, ?_⟩
    · intro μ
      exact ⟨by simp [(ha0 μ).1], by simp [(ha0 μ).2]⟩
    · intro μ
      exact ⟨by simp [(ha3 μ).1], by simp [(ha3 μ).2]⟩
    · rw [Matrix.trace_smul, smul_eq_mul, haTr, mul_zero]

/-- Explicit TT plane wave propagating along `+z` with phase `ω (t/c - z/c)`. -/
def ttPlaneWave (A : M4R) (ω c : ℝ) (x : Fin 4 → ℝ) : M4R :=
  Real.cos (ω * (x 0 / c - x 3 / c)) • A

private lemma hasDerivAt_cos_phase_t (ω c z0 a : ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.cos (ω * (u / c - z0 / c)) * a)
      (-(ω / c) * Real.sin (ω * (t / c - z0 / c)) * a) t := by
  have hlin : HasDerivAt (fun u : ℝ => ω * (u / c - z0 / c)) (ω / c) t := by
    refine ((((hasDerivAt_id t).div_const c).sub_const (z0 / c)).const_mul ω).congr_deriv ?_
    ring
  refine (((Real.hasDerivAt_cos (ω * (t / c - z0 / c))).comp t hlin).mul_const a).congr_deriv ?_
  ring

private lemma hasDerivAt_sin_phase_t (ω c z0 a : ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => -(ω / c) * Real.sin (ω * (u / c - z0 / c)) * a)
      (-((ω / c) ^ 2) * Real.cos (ω * (t / c - z0 / c)) * a) t := by
  have hlin : HasDerivAt (fun u : ℝ => ω * (u / c - z0 / c)) (ω / c) t := by
    refine ((((hasDerivAt_id t).div_const c).sub_const (z0 / c)).const_mul ω).congr_deriv ?_
    ring
  refine ((((Real.hasDerivAt_sin (ω * (t / c - z0 / c))).comp t hlin).const_mul
    (-(ω / c))).mul_const a).congr_deriv ?_
  ring

private lemma hasDerivAt_cos_phase_z (ω c t0 a : ℝ) (z : ℝ) :
    HasDerivAt (fun u : ℝ => Real.cos (ω * (t0 / c - u / c)) * a)
      ((ω / c) * Real.sin (ω * (t0 / c - z / c)) * a) z := by
  have hlin : HasDerivAt (fun u : ℝ => ω * (t0 / c - u / c)) (-(ω / c)) z := by
    refine ((((hasDerivAt_id z).div_const c).const_sub (t0 / c)).const_mul ω).congr_deriv ?_
    ring
  refine (((Real.hasDerivAt_cos (ω * (t0 / c - z / c))).comp z hlin).mul_const a).congr_deriv ?_
  ring

private lemma hasDerivAt_sin_phase_z (ω c t0 a : ℝ) (z : ℝ) :
    HasDerivAt (fun u : ℝ => (ω / c) * Real.sin (ω * (t0 / c - u / c)) * a)
      (-((ω / c) ^ 2) * Real.cos (ω * (t0 / c - z / c)) * a) z := by
  have hlin : HasDerivAt (fun u : ℝ => ω * (t0 / c - u / c)) (-(ω / c)) z := by
    refine ((((hasDerivAt_id z).div_const c).const_sub (t0 / c)).const_mul ω).congr_deriv ?_
    ring
  refine ((((Real.hasDerivAt_sin (ω * (t0 / c - z / c))).comp z hlin).const_mul
    (ω / c)).mul_const a).congr_deriv ?_
  ring

/-- Every TT plane wave satisfies the Lorenz gauge condition `∂^μ h_{μν} = 0`. -/
theorem ttPlaneWave_inLorenzGauge (A : M4R) (hA : A ∈ ttPolarizationSpace) (ω c : ℝ) :
    InLorenzGauge (ttPlaneWave A ω c) := by
  intro x ν
  rcases hA with ⟨_, hA0, hA3, _⟩
  have h00 : A 0 ν = 0 := (hA0 ν).1
  have h30 : A 3 ν = 0 := (hA3 ν).1
  have h_pd0 : partialDeriv4 (ttPlaneWave A ω c) 0 x 0 ν = 0 := by
    simp [partialDeriv4, partialDerivScalar4, ttPlaneWave, h00]
  have h_pd1 : partialDeriv4 (ttPlaneWave A ω c) 1 x 1 ν = 0 := by
    have hc : (fun u : ℝ => ttPlaneWave A ω c (Function.update x 1 u) 1 ν) =
        fun _ => Real.cos (ω * (x 0 / c - x 3 / c)) * A 1 ν := by
      funext u
      simp [ttPlaneWave, Function.update_of_ne]
    simp only [partialDeriv4, Matrix.of_apply, partialDerivScalar4, hc, deriv_const']
  have h_pd2 : partialDeriv4 (ttPlaneWave A ω c) 2 x 2 ν = 0 := by
    have hc : (fun u : ℝ => ttPlaneWave A ω c (Function.update x 2 u) 2 ν) =
        fun _ => Real.cos (ω * (x 0 / c - x 3 / c)) * A 2 ν := by
      funext u
      simp [ttPlaneWave, Function.update_of_ne]
    simp only [partialDeriv4, Matrix.of_apply, partialDerivScalar4, hc, deriv_const']
  have h_pd3 : partialDeriv4 (ttPlaneWave A ω c) 3 x 3 ν = 0 := by
    simp [partialDeriv4, partialDerivScalar4, ttPlaneWave, h30]
  simp [lorenzDiv, Fin.sum_univ_four, h_pd0, h_pd1, h_pd2, h_pd3]

/-- Every component of `ttPlaneWave A ω c` solves the vacuum wave equation `□ h_{μν} = 0`. -/
theorem ttPlaneWave_vacuum_wave (A : M4R) (ω c : ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    boxScalar (fun y => ttPlaneWave A ω c y μ ν) x = 0 := by
  have h0_inner : (fun s : ℝ => deriv (fun u : ℝ => ttPlaneWave A ω c (Function.update x 0 u) μ ν) s) =
      fun s => -(ω / c) * Real.sin (ω * (s / c - x 3 / c)) * A μ ν := by
    funext s
    have hfun : (fun u : ℝ => ttPlaneWave A ω c (Function.update x 0 u) μ ν) =
        fun u => Real.cos (ω * (u / c - x 3 / c)) * A μ ν := by
      funext u
      simp [ttPlaneWave, Function.update_of_ne]
    rw [hfun]
    exact (hasDerivAt_cos_phase_t ω c (x 3) (A μ ν) s).deriv
  have h0_dd : deriv (fun s : ℝ => deriv (fun u : ℝ => ttPlaneWave A ω c (Function.update x 0 u) μ ν) s) (x 0) =
      -((ω / c) ^ 2) * Real.cos (ω * (x 0 / c - x 3 / c)) * A μ ν := by
    rw [h0_inner]
    exact (hasDerivAt_sin_phase_t ω c (x 3) (A μ ν) (x 0)).deriv
  have h1_dd : deriv (fun s : ℝ => deriv (fun u : ℝ => ttPlaneWave A ω c (Function.update x 1 u) μ ν) s) (x 1) = 0 := by
    have hfun : (fun u : ℝ => ttPlaneWave A ω c (Function.update x 1 u) μ ν) =
        fun _ => Real.cos (ω * (x 0 / c - x 3 / c)) * A μ ν := by
      funext u
      simp [ttPlaneWave, Function.update_of_ne]
    simp [hfun]
  have h2_dd : deriv (fun s : ℝ => deriv (fun u : ℝ => ttPlaneWave A ω c (Function.update x 2 u) μ ν) s) (x 2) = 0 := by
    have hfun : (fun u : ℝ => ttPlaneWave A ω c (Function.update x 2 u) μ ν) =
        fun _ => Real.cos (ω * (x 0 / c - x 3 / c)) * A μ ν := by
      funext u
      simp [ttPlaneWave, Function.update_of_ne]
    simp [hfun]
  have h3_inner : (fun s : ℝ => deriv (fun u : ℝ => ttPlaneWave A ω c (Function.update x 3 u) μ ν) s) =
      fun s => (ω / c) * Real.sin (ω * (x 0 / c - s / c)) * A μ ν := by
    funext s
    have hfun : (fun u : ℝ => ttPlaneWave A ω c (Function.update x 3 u) μ ν) =
        fun u => Real.cos (ω * (x 0 / c - u / c)) * A μ ν := by
      funext u
      simp [ttPlaneWave, Function.update_of_ne]
    rw [hfun]
    exact (hasDerivAt_cos_phase_z ω c (x 0) (A μ ν) s).deriv
  have h3_dd : deriv (fun s : ℝ => deriv (fun u : ℝ => ttPlaneWave A ω c (Function.update x 3 u) μ ν) s) (x 3) =
      -((ω / c) ^ 2) * Real.cos (ω * (x 0 / c - x 3 / c)) * A μ ν := by
    rw [h3_inner]
    exact (hasDerivAt_sin_phase_z ω c (x 0) (A μ ν) (x 3)).deriv
  simp [boxScalar, Fin.sum_univ_four, eta4, h0_dd, h1_dd, h2_dd, h3_dd]

/-- Null graviton 4-wavevector dispersion via `MaxwellSourceReduction.eta4_toBilin'_apply`. -/
theorem null_graviton_dispersion (ω c kx ky kz : ℝ) (hc : c ≠ 0) :
    eta4.toBilin' ![ω / c, kx, ky, kz] ![ω / c, kx, ky, kz] = 0 ↔
      ω ^ 2 = c ^ 2 * (kx ^ 2 + ky ^ 2 + kz ^ 2) := by
  rw [eta4_toBilin'_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  constructor
  · intro h
    have h1 : (ω / c) ^ 2 = kx ^ 2 + ky ^ 2 + kz ^ 2 := by linarith
    calc
      ω ^ 2 = c ^ 2 * (ω / c) ^ 2 := by field_simp [hc2]
      _ = c ^ 2 * (kx ^ 2 + ky ^ 2 + kz ^ 2) := by rw [h1]
  · intro h
    have h1 : (ω / c) ^ 2 = kx ^ 2 + ky ^ 2 + kz ^ 2 := by
      field_simp [hc2]
      linarith
    linarith

/-- On-shell `z`-propagating graviton wavevector `(ω/c, 0, 0, ω/c)` is null. -/
theorem ttPlaneWave_wavevector_null (ω c : ℝ) :
    eta4.toBilin' ![ω / c, 0, 0, ω / c] ![ω / c, 0, 0, ω / c] = 0 := by
  rw [eta4_toBilin'_apply]
  simp

/-- Single-graviton energy `E = ℏ ω`. -/
def gravitonEnergy (hbar ω : ℝ) : ℝ :=
  hbar * ω

/-- Graviton energy-frequency relation `E = ℏ ω = h f` with `h = 2 π ℏ` and `ω = 2 π f`. -/
theorem gravitonEnergy_eq_planck_freq (hbar f : ℝ) :
    gravitonEnergy hbar (2 * Real.pi * f) = (2 * Real.pi * hbar) * f := by
  unfold gravitonEnergy
  ring

/-! ## 2. Gravito-Electromagnetic (GEM) Maxwell-Like Equations -/

/-- Time-dependent 3D vector field `E_g(t, x)` or `B_g(t, x)`. -/
abbrev VecField3 := ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)

/-- Spatial coordinate partial derivative on `Fin 3 → ℝ`. -/
def pd3 (f : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  deriv (fun u : ℝ => f (Function.update x i u)) (x i)

/-- Spatial divergence `∇ · F`. -/
def div3 (F : VecField3) (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, pd3 (fun y => F t y i) i x

/-- Spatial curl `∇ × F`. -/
def curl3 (F : VecField3) (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![pd3 (fun y => F t y 2) 1 x - pd3 (fun y => F t y 1) 2 x,
    pd3 (fun y => F t y 0) 2 x - pd3 (fun y => F t y 2) 0 x,
    pd3 (fun y => F t y 1) 0 x - pd3 (fun y => F t y 0) 1 x]

/-- Time derivative `∂_t F`. -/
def dt3 (F : VecField3) (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  deriv (fun s : ℝ => F s x i) t

/-- Spatial Laplacian `∇² F` componentwise. -/
def laplacian3 (F : VecField3) (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ k : Fin 3, deriv (fun s : ℝ => deriv (fun u : ℝ => F t (Function.update x k u) i) s) (x k)

/-- GEM Maxwell-like equations with mass density `ρ`, mass current `J`, `G`, and `c`. -/
def GEMEquations (Eg Bg : VecField3) (ρ : ℝ → (Fin 3 → ℝ) → ℝ) (J : VecField3)
    (G c : ℝ) : Prop :=
  (∀ t x, div3 Eg t x = -4 * Real.pi * G * ρ t x) ∧
  (∀ t x, div3 Bg t x = 0) ∧
  (∀ t x, curl3 Eg t x = -(dt3 Bg t x)) ∧
  (∀ t x, curl3 Bg t x = (-4 * Real.pi * G / c ^ 2) • J t x + (c ^ 2)⁻¹ • dt3 Eg t x)

/-- `C²` spacetime regularity and Schwarz mixed-partial symmetry for a `VecField3`. -/
def IsC2VecField3 (F : VecField3) : Prop :=
  (∀ t x i j k, DifferentiableAt ℝ (fun u => pd3 (fun y => F t y i) j (Function.update x k u)) (x k)) ∧
  (∀ t x i j, DifferentiableAt ℝ (fun s => pd3 (fun y => F s y i) j x) t) ∧
  (∀ t x i j k,
    pd3 (fun y => pd3 (fun z => F t z i) j y) k x =
      pd3 (fun y => pd3 (fun z => F t z i) k y) j x) ∧
  (∀ t x i j,
    pd3 (fun y => dt3 F t y i) j x = deriv (fun s => pd3 (fun y => F s y i) j x) t)

private lemma pd3_sub (f g : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (x : Fin 3 → ℝ)
    (hf : DifferentiableAt ℝ (fun u => f (Function.update x i u)) (x i))
    (hg : DifferentiableAt ℝ (fun u => g (Function.update x i u)) (x i)) :
    pd3 (fun y => f y - g y) i x = pd3 f i x - pd3 g i x :=
  (hf.hasDerivAt.sub hg.hasDerivAt).deriv

private lemma pd3_add3 (f0 f1 f2 : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (x : Fin 3 → ℝ)
    (h0 : DifferentiableAt ℝ (fun u => f0 (Function.update x i u)) (x i))
    (h1 : DifferentiableAt ℝ (fun u => f1 (Function.update x i u)) (x i))
    (h2 : DifferentiableAt ℝ (fun u => f2 (Function.update x i u)) (x i)) :
    pd3 (fun y => f0 y + f1 y + f2 y) i x = pd3 f0 i x + pd3 f1 i x + pd3 f2 i x :=
  ((h0.hasDerivAt.add h1.hasDerivAt).add h2.hasDerivAt).deriv

private lemma pd3_self_eq_second_deriv (F : VecField3) (t : ℝ) (x : Fin 3 → ℝ) (i k : Fin 3) :
    pd3 (fun y => pd3 (fun z => F t z i) k y) k x =
      deriv (fun s : ℝ => deriv (fun u : ℝ => F t (Function.update x k u) i) s) (x k) := by
  unfold pd3
  refine congrArg (fun g => deriv g (x k)) ?_
  funext s
  dsimp only
  rw [show (fun u : ℝ => F t (Function.update (Function.update x k s) k u) i) =
      fun u => F t (Function.update x k u) i from funext fun u => by simp [Function.update_idem],
    Function.update_self]

private lemma curl_curl_eq_grad_div_sub_laplacian (F : VecField3) (hF : IsC2VecField3 F)
    (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    curl3 (curl3 F) t x i = pd3 (div3 F t) i x - laplacian3 F t x i := by
  rcases hF with ⟨hSpa, _, hSchwarz, _⟩
  have hdiv_eq : div3 F t = fun y =>
      pd3 (fun z => F t z 0) 0 y + pd3 (fun z => F t z 1) 1 y + pd3 (fun z => F t z 2) 2 y := by
    funext y
    simp [div3, Fin.sum_univ_three, add_assoc]
  rw [hdiv_eq, pd3_add3 _ _ _ i x (hSpa t x 0 0 i) (hSpa t x 1 1 i) (hSpa t x 2 2 i)]
  have hlap : laplacian3 F t x i =
      pd3 (fun y => pd3 (fun z => F t z i) 0 y) 0 x +
      pd3 (fun y => pd3 (fun z => F t z i) 1 y) 1 x +
      pd3 (fun y => pd3 (fun z => F t z i) 2 y) 2 x := by
    simp only [laplacian3, Fin.sum_univ_three, pd3_self_eq_second_deriv]
  rw [hlap]
  fin_cases i <;> dsimp only [Fin.isValue]
  · change pd3 (fun y => pd3 (fun z => F t z 1) 0 y - pd3 (fun z => F t z 0) 1 y) 1 x -
      pd3 (fun y => pd3 (fun z => F t z 0) 2 y - pd3 (fun z => F t z 2) 0 y) 2 x =
      pd3 (fun y => pd3 (fun z => F t z 0) 0 y) 0 x +
        pd3 (fun y => pd3 (fun z => F t z 1) 1 y) 0 x +
        pd3 (fun y => pd3 (fun z => F t z 2) 2 y) 0 x -
      (pd3 (fun y => pd3 (fun z => F t z 0) 0 y) 0 x +
        pd3 (fun y => pd3 (fun z => F t z 0) 1 y) 1 x +
        pd3 (fun y => pd3 (fun z => F t z 0) 2 y) 2 x)
    rw [pd3_sub _ _ 1 x (hSpa t x 1 0 1) (hSpa t x 0 1 1),
      pd3_sub _ _ 2 x (hSpa t x 0 2 2) (hSpa t x 2 0 2),
      hSchwarz t x 1 0 1, hSchwarz t x 2 0 2]
    ring
  · change pd3 (fun y => pd3 (fun z => F t z 2) 1 y - pd3 (fun z => F t z 1) 2 y) 2 x -
      pd3 (fun y => pd3 (fun z => F t z 1) 0 y - pd3 (fun z => F t z 0) 1 y) 0 x =
      pd3 (fun y => pd3 (fun z => F t z 0) 0 y) 1 x +
        pd3 (fun y => pd3 (fun z => F t z 1) 1 y) 1 x +
        pd3 (fun y => pd3 (fun z => F t z 2) 2 y) 1 x -
      (pd3 (fun y => pd3 (fun z => F t z 1) 0 y) 0 x +
        pd3 (fun y => pd3 (fun z => F t z 1) 1 y) 1 x +
        pd3 (fun y => pd3 (fun z => F t z 1) 2 y) 2 x)
    rw [pd3_sub _ _ 2 x (hSpa t x 2 1 2) (hSpa t x 1 2 2),
      pd3_sub _ _ 0 x (hSpa t x 1 0 0) (hSpa t x 0 1 0),
      hSchwarz t x 2 1 2, hSchwarz t x 0 1 0]
    ring
  · change pd3 (fun y => pd3 (fun z => F t z 0) 2 y - pd3 (fun z => F t z 2) 0 y) 0 x -
      pd3 (fun y => pd3 (fun z => F t z 2) 1 y - pd3 (fun z => F t z 1) 2 y) 1 x =
      pd3 (fun y => pd3 (fun z => F t z 0) 0 y) 2 x +
        pd3 (fun y => pd3 (fun z => F t z 1) 1 y) 2 x +
        pd3 (fun y => pd3 (fun z => F t z 2) 2 y) 2 x -
      (pd3 (fun y => pd3 (fun z => F t z 2) 0 y) 0 x +
        pd3 (fun y => pd3 (fun z => F t z 2) 1 y) 1 x +
        pd3 (fun y => pd3 (fun z => F t z 2) 2 y) 2 x)
    rw [pd3_sub _ _ 0 x (hSpa t x 0 2 0) (hSpa t x 2 0 0),
      pd3_sub _ _ 1 x (hSpa t x 2 1 1) (hSpa t x 1 2 1),
      hSchwarz t x 0 2 0, hSchwarz t x 1 2 1]
    ring

private lemma curl3_dt3_eq_dt3_curl3 (F : VecField3) (hF : IsC2VecField3 F)
    (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    curl3 (dt3 F) t x i = dt3 (curl3 F) t x i := by
  rcases hF with ⟨_, hMixDiff, _, hMixSym⟩
  fin_cases i <;> dsimp only [Fin.isValue]
  · change pd3 (fun y => dt3 F t y 2) 1 x - pd3 (fun y => dt3 F t y 1) 2 x =
      deriv (fun s => pd3 (fun y => F s y 2) 1 x - pd3 (fun y => F s y 1) 2 x) t
    rw [hMixSym t x 2 1, hMixSym t x 1 2]
    exact ((hMixDiff t x 2 1).hasDerivAt.sub (hMixDiff t x 1 2).hasDerivAt).deriv.symm
  · change pd3 (fun y => dt3 F t y 0) 2 x - pd3 (fun y => dt3 F t y 2) 0 x =
      deriv (fun s => pd3 (fun y => F s y 0) 2 x - pd3 (fun y => F s y 2) 0 x) t
    rw [hMixSym t x 0 2, hMixSym t x 2 0]
    exact ((hMixDiff t x 0 2).hasDerivAt.sub (hMixDiff t x 2 0).hasDerivAt).deriv.symm
  · change pd3 (fun y => dt3 F t y 1) 0 x - pd3 (fun y => dt3 F t y 0) 1 x =
      deriv (fun s => pd3 (fun y => F s y 1) 0 x - pd3 (fun y => F s y 0) 1 x) t
    rw [hMixSym t x 1 0, hMixSym t x 0 1]
    exact ((hMixDiff t x 1 0).hasDerivAt.sub (hMixDiff t x 0 1).hasDerivAt).deriv.symm

private lemma deriv_neg_fun (f : ℝ → ℝ) (a : ℝ) :
    deriv (fun u : ℝ => -f u) a = -deriv f a := by
  by_cases hf : DifferentiableAt ℝ f a
  · exact hf.hasDerivAt.neg.deriv
  · have hnf : ¬DifferentiableAt ℝ (fun u : ℝ => -f u) a := by
      intro h
      apply hf
      simpa using h.neg
    rw [deriv_zero_of_not_differentiableAt hnf, deriv_zero_of_not_differentiableAt hf, neg_zero]

private lemma curl3_neg (F : VecField3) (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    curl3 (fun s y => -(F s y)) t x i = -(curl3 F t x i) := by
  fin_cases i <;> dsimp only [Fin.isValue]
  · change pd3 (fun y => -(F t y 2)) 1 x - pd3 (fun y => -(F t y 1)) 2 x =
      -(pd3 (fun y => F t y 2) 1 x - pd3 (fun y => F t y 1) 2 x)
    simp only [pd3, deriv_neg_fun]
    ring
  · change pd3 (fun y => -(F t y 0)) 2 x - pd3 (fun y => -(F t y 2)) 0 x =
      -(pd3 (fun y => F t y 0) 2 x - pd3 (fun y => F t y 2) 0 x)
    simp only [pd3, deriv_neg_fun]
    ring
  · change pd3 (fun y => -(F t y 1)) 0 x - pd3 (fun y => -(F t y 0)) 1 x =
      -(pd3 (fun y => F t y 1) 0 x - pd3 (fun y => F t y 0) 1 x)
    simp only [pd3, deriv_neg_fun]
    ring

private lemma curl3_smul_const (k : ℝ) (F : VecField3)
    (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    curl3 (fun s y => k • F s y) t x i = k * curl3 F t x i := by
  fin_cases i <;> dsimp only [Fin.isValue]
  · change pd3 (fun y => k * F t y 2) 1 x - pd3 (fun y => k * F t y 1) 2 x =
      k * (pd3 (fun y => F t y 2) 1 x - pd3 (fun y => F t y 1) 2 x)
    simp only [pd3, deriv_const_mul_field]
    ring
  · change pd3 (fun y => k * F t y 0) 2 x - pd3 (fun y => k * F t y 2) 0 x =
      k * (pd3 (fun y => F t y 0) 2 x - pd3 (fun y => F t y 2) 0 x)
    simp only [pd3, deriv_const_mul_field]
    ring
  · change pd3 (fun y => k * F t y 1) 0 x - pd3 (fun y => k * F t y 0) 1 x =
      k * (pd3 (fun y => F t y 1) 0 x - pd3 (fun y => F t y 0) 1 x)
    simp only [pd3, deriv_const_mul_field]
    ring

/-- **General Vacuum GEM Wave Equation for `E_g`**:
    `(c^2)⁻¹ ∂_t² E_g - ∇² E_g = 0` when `ρ = 0` and `J = 0`. -/
theorem gem_vacuum_wave_E (Eg Bg : VecField3) (G c : ℝ)
    (hGEM : GEMEquations Eg Bg (fun _ _ => 0) (fun _ _ _ => 0) G c)
    (hEg : IsC2VecField3 Eg) (hBg : IsC2VecField3 Bg) (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    (c ^ 2)⁻¹ * dt3 (dt3 Eg) t x i - laplacian3 Eg t x i = 0 := by
  rcases hGEM with ⟨hDivE, _, hCurlE, hCurlB⟩
  have hdiv0 : pd3 (div3 Eg t) i x = 0 := by
    have hfun : div3 Eg t = fun _ => 0 := by
      funext y
      rw [hDivE t y]
      ring
    simp [pd3, hfun]
  have hccE : curl3 (curl3 Eg) t x i = -laplacian3 Eg t x i := by
    rw [curl_curl_eq_grad_div_sub_laplacian Eg hEg t x i, hdiv0, zero_sub]
  have hcurlE_fun : curl3 Eg = fun s y => -(dt3 Bg s y) :=
    funext fun s => funext (hCurlE s)
  have hcurl_neg_dtB : curl3 (curl3 Eg) t x i = -(curl3 (dt3 Bg) t x i) := by
    rw [hcurlE_fun]
    exact curl3_neg (dt3 Bg) t x i
  have hcurlB_fun : curl3 Bg = fun s y => (c ^ 2)⁻¹ • dt3 Eg s y := by
    funext s y k
    simpa using congrFun (hCurlB s y) k
  have hdt_curlB : dt3 (curl3 Bg) t x i = (c ^ 2)⁻¹ * dt3 (dt3 Eg) t x i := by
    rw [hcurlB_fun]
    simp [dt3, Pi.smul_apply, smul_eq_mul, deriv_const_mul_field]
  have hwave_neg : -laplacian3 Eg t x i = -((c ^ 2)⁻¹ * dt3 (dt3 Eg) t x i) := by
    calc
      -laplacian3 Eg t x i = curl3 (curl3 Eg) t x i := hccE.symm
      _ = -(curl3 (dt3 Bg) t x i) := hcurl_neg_dtB
      _ = -(dt3 (curl3 Bg) t x i) := by rw [curl3_dt3_eq_dt3_curl3 Bg hBg t x i]
      _ = -((c ^ 2)⁻¹ * dt3 (dt3 Eg) t x i) := by rw [hdt_curlB]
  linarith

/-- **General Vacuum GEM Wave Equation for `B_g`**:
    `(c^2)⁻¹ ∂_t² B_g - ∇² B_g = 0` when `ρ = 0` and `J = 0`. -/
theorem gem_vacuum_wave_B (Eg Bg : VecField3) (G c : ℝ)
    (hGEM : GEMEquations Eg Bg (fun _ _ => 0) (fun _ _ _ => 0) G c)
    (hEg : IsC2VecField3 Eg) (hBg : IsC2VecField3 Bg) (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    (c ^ 2)⁻¹ * dt3 (dt3 Bg) t x i - laplacian3 Bg t x i = 0 := by
  rcases hGEM with ⟨_, hDivB, hCurlE, hCurlB⟩
  have hdiv0 : pd3 (div3 Bg t) i x = 0 := by
    have hfun : div3 Bg t = fun _ => 0 := funext (hDivB t)
    simp [pd3, hfun]
  have hccB : curl3 (curl3 Bg) t x i = -laplacian3 Bg t x i := by
    rw [curl_curl_eq_grad_div_sub_laplacian Bg hBg t x i, hdiv0, zero_sub]
  have hcurlB_fun : curl3 Bg = fun s y => (c ^ 2)⁻¹ • dt3 Eg s y := by
    funext s y k
    simpa using congrFun (hCurlB s y) k
  have hcurl_smul_dtE : curl3 (curl3 Bg) t x i = (c ^ 2)⁻¹ * curl3 (dt3 Eg) t x i := by
    rw [hcurlB_fun]
    exact curl3_smul_const (c ^ 2)⁻¹ (dt3 Eg) t x i
  have hcurlE_fun : curl3 Eg = fun s y => -(dt3 Bg s y) :=
    funext fun s => funext (hCurlE s)
  have hdt_curlE : dt3 (curl3 Eg) t x i = -(dt3 (dt3 Bg) t x i) := by
    rw [hcurlE_fun]
    simp only [dt3, Pi.neg_apply, deriv_neg_fun]
  have hwave_neg : -laplacian3 Bg t x i = -((c ^ 2)⁻¹ * dt3 (dt3 Bg) t x i) := by
    calc
      -laplacian3 Bg t x i = curl3 (curl3 Bg) t x i := hccB.symm
      _ = (c ^ 2)⁻¹ * curl3 (dt3 Eg) t x i := hcurl_smul_dtE
      _ = (c ^ 2)⁻¹ * dt3 (curl3 Eg) t x i := by rw [curl3_dt3_eq_dt3_curl3 Eg hEg t x i]
      _ = -((c ^ 2)⁻¹ * dt3 (dt3 Bg) t x i) := by rw [hdt_curlE]; ring
  linarith

/-- Explicit vacuum GEM plane wave electric-like gravito-field `E_g` along `x`, propagating in `z`. -/
def egPlaneWave (E0 ω c : ℝ) : VecField3 :=
  fun t x => ![E0 * Real.cos (ω * (t - x 2 / c)), 0, 0]

/-- Explicit vacuum GEM plane wave magnetic-like gravito-field `B_g` along `y`, propagating in `z`. -/
def bgPlaneWave (E0 ω c : ℝ) : VecField3 :=
  fun t x => ![0, (E0 / c) * Real.cos (ω * (t - x 2 / c)), 0]

private lemma hasDerivAt_gem_cos_t (A ω c z : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => A * Real.cos (ω * (s - z / c)))
      (-(A * ω) * Real.sin (ω * (t - z / c))) t := by
  have hlin : HasDerivAt (fun s : ℝ => ω * (s - z / c)) ω t := by
    refine (((hasDerivAt_id t).sub_const (z / c)).const_mul ω).congr_deriv ?_
    ring
  refine (((Real.hasDerivAt_cos (ω * (t - z / c))).comp t hlin).const_mul A).congr_deriv ?_
  ring

private lemma hasDerivAt_gem_sin_t (A ω c z : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => A * Real.sin (ω * (s - z / c)))
      (A * ω * Real.cos (ω * (t - z / c))) t := by
  have hlin : HasDerivAt (fun s : ℝ => ω * (s - z / c)) ω t := by
    refine (((hasDerivAt_id t).sub_const (z / c)).const_mul ω).congr_deriv ?_
    ring
  refine (((Real.hasDerivAt_sin (ω * (t - z / c))).comp t hlin).const_mul A).congr_deriv ?_
  ring

private lemma hasDerivAt_gem_cos_z (A ω c t : ℝ) (z : ℝ) :
    HasDerivAt (fun u : ℝ => A * Real.cos (ω * (t - u / c)))
      ((A * ω / c) * Real.sin (ω * (t - z / c))) z := by
  have hlin : HasDerivAt (fun u : ℝ => ω * (t - u / c)) (-(ω / c)) z := by
    refine ((((hasDerivAt_id z).div_const c).const_sub t).const_mul ω).congr_deriv ?_
    ring
  refine (((Real.hasDerivAt_cos (ω * (t - z / c))).comp z hlin).const_mul A).congr_deriv ?_
  ring

private lemma hasDerivAt_gem_sin_z (A ω c t : ℝ) (z : ℝ) :
    HasDerivAt (fun u : ℝ => A * Real.sin (ω * (t - u / c)))
      (-(A * ω / c) * Real.cos (ω * (t - z / c))) z := by
  have hlin : HasDerivAt (fun u : ℝ => ω * (t - u / c)) (-(ω / c)) z := by
    refine ((((hasDerivAt_id z).div_const c).const_sub t).const_mul ω).congr_deriv ?_
    ring
  refine (((Real.hasDerivAt_sin (ω * (t - z / c))).comp z hlin).const_mul A).congr_deriv ?_
  ring

/-- The plane-wave pair `(egPlaneWave, bgPlaneWave)` is an exact solution of all four
    vacuum GEM Maxwell-like equations (`ρ = 0`, `J = 0`). -/
theorem gem_planeWave_solves_equations (E0 ω c G : ℝ) :
    GEMEquations (egPlaneWave E0 ω c) (bgPlaneWave E0 ω c)
      (fun _ _ => 0) (fun _ _ _ => 0) G c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t x
    have h0 : pd3 (fun y => egPlaneWave E0 ω c t y 0) 0 x = 0 := by
      have hfun : (fun u : ℝ => egPlaneWave E0 ω c t (Function.update x 0 u) 0) =
          fun _ => E0 * Real.cos (ω * (t - x 2 / c)) := by
        funext u
        simp [egPlaneWave, Function.update_of_ne]
      simp [pd3, hfun]
    have h1 : pd3 (fun y => egPlaneWave E0 ω c t y 1) 1 x = 0 := by
      simp [pd3, egPlaneWave]
    have h2 : pd3 (fun y => egPlaneWave E0 ω c t y 2) 2 x = 0 := by
      simp [pd3, egPlaneWave]
    simp [div3, Fin.sum_univ_three, h0, h1, h2]
  · intro t x
    have h0 : pd3 (fun y => bgPlaneWave E0 ω c t y 0) 0 x = 0 := by
      simp [pd3, bgPlaneWave]
    have h1 : pd3 (fun y => bgPlaneWave E0 ω c t y 1) 1 x = 0 := by
      have hfun : (fun u : ℝ => bgPlaneWave E0 ω c t (Function.update x 1 u) 1) =
          fun _ => (E0 / c) * Real.cos (ω * (t - x 2 / c)) := by
        funext u
        simp [bgPlaneWave, Function.update_of_ne]
      simp [pd3, hfun]
    have h2 : pd3 (fun y => bgPlaneWave E0 ω c t y 2) 2 x = 0 := by
      simp [pd3, bgPlaneWave]
    simp [div3, Fin.sum_univ_three, h0, h1, h2]
  · intro t x
    ext i
    fin_cases i <;> dsimp only [Fin.isValue]
    · simp [curl3, dt3, pd3, egPlaneWave, bgPlaneWave]
    · have hE0_z : pd3 (fun y => egPlaneWave E0 ω c t y 0) 2 x =
          (E0 * ω / c) * Real.sin (ω * (t - x 2 / c)) := by
        have hfun : (fun u : ℝ => egPlaneWave E0 ω c t (Function.update x 2 u) 0) =
            fun u => E0 * Real.cos (ω * (t - u / c)) := by
          funext u
          simp [egPlaneWave]
        rw [pd3, hfun]
        exact (hasDerivAt_gem_cos_z E0 ω c t (x 2)).deriv
      have hE2_x : pd3 (fun y => egPlaneWave E0 ω c t y 2) 0 x = 0 := by
        simp [pd3, egPlaneWave]
      have hB1_t : dt3 (bgPlaneWave E0 ω c) t x 1 =
          -((E0 / c) * ω) * Real.sin (ω * (t - x 2 / c)) := by
        have hfun : (fun s : ℝ => bgPlaneWave E0 ω c s x 1) =
            fun s => (E0 / c) * Real.cos (ω * (s - x 2 / c)) := by
          funext s
          simp [bgPlaneWave]
        rw [dt3, hfun]
        exact (hasDerivAt_gem_cos_t (E0 / c) ω c (x 2) t).deriv
      change pd3 (fun y => egPlaneWave E0 ω c t y 0) 2 x -
          pd3 (fun y => egPlaneWave E0 ω c t y 2) 0 x = -(dt3 (bgPlaneWave E0 ω c) t x 1)
      rw [hE0_z, hE2_x, hB1_t]
      ring
    · have hE1_x : pd3 (fun y => egPlaneWave E0 ω c t y 1) 0 x = 0 := by
        simp [pd3, egPlaneWave]
      have hE0_y : pd3 (fun y => egPlaneWave E0 ω c t y 0) 1 x = 0 := by
        have hfun : (fun u : ℝ => egPlaneWave E0 ω c t (Function.update x 1 u) 0) =
            fun _ => E0 * Real.cos (ω * (t - x 2 / c)) := by
          funext u
          simp [egPlaneWave, Function.update_of_ne]
        simp [pd3, hfun]
      have hB2_t : dt3 (bgPlaneWave E0 ω c) t x 2 = 0 := by
        simp [dt3, bgPlaneWave]
      change pd3 (fun y => egPlaneWave E0 ω c t y 1) 0 x -
          pd3 (fun y => egPlaneWave E0 ω c t y 0) 1 x = -(dt3 (bgPlaneWave E0 ω c) t x 2)
      rw [hE1_x, hE0_y, hB2_t]
      ring
  · intro t x
    ext i
    fin_cases i <;> dsimp only [Fin.isValue]
    · have hB2_y : pd3 (fun y => bgPlaneWave E0 ω c t y 2) 1 x = 0 := by
        simp [pd3, bgPlaneWave]
      have hB1_z : pd3 (fun y => bgPlaneWave E0 ω c t y 1) 2 x =
          ((E0 / c) * ω / c) * Real.sin (ω * (t - x 2 / c)) := by
        have hfun : (fun u : ℝ => bgPlaneWave E0 ω c t (Function.update x 2 u) 1) =
            fun u => (E0 / c) * Real.cos (ω * (t - u / c)) := by
          funext u
          simp [bgPlaneWave]
        rw [pd3, hfun]
        exact (hasDerivAt_gem_cos_z (E0 / c) ω c t (x 2)).deriv
      have hE0_t : dt3 (egPlaneWave E0 ω c) t x 0 =
          -(E0 * ω) * Real.sin (ω * (t - x 2 / c)) := by
        have hfun : (fun s : ℝ => egPlaneWave E0 ω c s x 0) =
            fun s => E0 * Real.cos (ω * (s - x 2 / c)) := by
          funext s
          simp [egPlaneWave]
        rw [dt3, hfun]
        exact (hasDerivAt_gem_cos_t E0 ω c (x 2) t).deriv
      change pd3 (fun y => bgPlaneWave E0 ω c t y 2) 1 x -
          pd3 (fun y => bgPlaneWave E0 ω c t y 1) 2 x =
          (-4 * Real.pi * G / c ^ 2) * 0 + (c ^ 2)⁻¹ * dt3 (egPlaneWave E0 ω c) t x 0
      rw [hB2_y, hB1_z, hE0_t]
      ring
    · simp [curl3, dt3, pd3, egPlaneWave, bgPlaneWave]
    · have hB1_x : pd3 (fun y => bgPlaneWave E0 ω c t y 1) 0 x = 0 := by
        have hfun : (fun u : ℝ => bgPlaneWave E0 ω c t (Function.update x 0 u) 1) =
            fun _ => (E0 / c) * Real.cos (ω * (t - x 2 / c)) := by
          funext u
          simp [bgPlaneWave, Function.update_of_ne]
        simp [pd3, hfun]
      have hB0_y : pd3 (fun y => bgPlaneWave E0 ω c t y 0) 1 x = 0 := by
        simp [pd3, bgPlaneWave]
      have hE2_t : dt3 (egPlaneWave E0 ω c) t x 2 = 0 := by
        simp [dt3, egPlaneWave]
      change pd3 (fun y => bgPlaneWave E0 ω c t y 1) 0 x -
          pd3 (fun y => bgPlaneWave E0 ω c t y 0) 1 x =
          (-4 * Real.pi * G / c ^ 2) * 0 + (c ^ 2)⁻¹ * dt3 (egPlaneWave E0 ω c) t x 2
      rw [hB1_x, hB0_y, hE2_t]
      ring

private lemma isC2_planeWave_component (A ω c : ℝ) (i₀ : Fin 3) :
    IsC2VecField3 (fun t x i => if i = i₀ then A * Real.cos (ω * (t - x 2 / c)) else 0) := by
  let F : VecField3 := fun t x i => if i = i₀ then A * Real.cos (ω * (t - x 2 / c)) else 0
  have hpd : ∀ t x i j,
      pd3 (fun y => F t y i) j x =
        if i = i₀ ∧ j = 2 then (A * ω / c) * Real.sin (ω * (t - x 2 / c)) else 0 := by
    intro t x i j
    by_cases hi : i = i₀
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · have hfun : (fun u : ℝ => F t (Function.update x 0 u) i) =
            fun _ => A * Real.cos (ω * (t - x 2 / c)) := by
          funext u
          simp [F, hi, Function.update_of_ne]
        change deriv (fun u : ℝ => F t (Function.update x 0 u) i) (x 0) = _
        rw [hfun]
        simp [hi]
      · have hfun : (fun u : ℝ => F t (Function.update x 1 u) i) =
            fun _ => A * Real.cos (ω * (t - x 2 / c)) := by
          funext u
          simp [F, hi, Function.update_of_ne]
        change deriv (fun u : ℝ => F t (Function.update x 1 u) i) (x 1) = _
        rw [hfun]
        simp [hi]
      · have hfun : (fun u : ℝ => F t (Function.update x 2 u) i) =
            fun u => A * Real.cos (ω * (t - u / c)) := by
          funext u
          simp [F, hi]
        change deriv (fun u : ℝ => F t (Function.update x 2 u) i) (x 2) = _
        rw [hfun]
        simp only [hi, true_and, ↓reduceIte]
        exact (hasDerivAt_gem_cos_z A ω c t (x 2)).deriv
    · have hfun : (fun u : ℝ => F t (Function.update x j u) i) = fun _ => 0 := by
        funext u
        simp [F, hi]
      change deriv (fun u : ℝ => F t (Function.update x j u) i) (x j) = _
      rw [hfun]
      simp [hi]
  have hdt : ∀ t x i,
      dt3 F t x i = if i = i₀ then -(A * ω) * Real.sin (ω * (t - x 2 / c)) else 0 := by
    intro t x i
    by_cases hi : i = i₀
    · have hfun : (fun s : ℝ => F s x i) = fun s => A * Real.cos (ω * (s - x 2 / c)) := by
        funext s
        simp [F, hi]
      unfold dt3
      rw [hfun]
      simp only [hi, ↓reduceIte]
      exact (hasDerivAt_gem_cos_t A ω c (x 2) t).deriv
    · have hfun : (fun s : ℝ => F s x i) = fun _ => 0 := by
        funext s
        simp [F, hi]
      unfold dt3
      rw [hfun]
      simp [hi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t x i j k
    have hfun : (fun u => pd3 (fun y => F t y i) j (Function.update x k u)) =
        fun u => if i = i₀ ∧ j = 2 then
          (A * ω / c) * Real.sin (ω * (t - (Function.update x k u) 2 / c)) else 0 := by
      funext u
      exact hpd t (Function.update x k u) i j
    rw [hfun]
    by_cases hij : i = i₀ ∧ j = 2
    · simp only [hij]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · simp [Function.update_of_ne, differentiableAt_const]
      · simp [Function.update_of_ne, differentiableAt_const]
      · simp only [Function.update_self]
        exact (hasDerivAt_gem_sin_z (A * ω / c) ω c t (x 2)).differentiableAt
    · simp [hij, differentiableAt_const]
  · intro t x i j
    have hfun : (fun s => pd3 (fun y => F s y i) j x) =
        fun s => if i = i₀ ∧ j = 2 then (A * ω / c) * Real.sin (ω * (s - x 2 / c)) else 0 := by
      funext s
      exact hpd s x i j
    rw [hfun]
    by_cases hij : i = i₀ ∧ j = 2
    · simp only [hij]
      exact (hasDerivAt_gem_sin_t (A * ω / c) ω c (x 2) t).differentiableAt
    · simp [hij, differentiableAt_const]
  · intro t x i j k
    have h1 : (fun u => pd3 (fun z => F t z i) j (Function.update x k u)) =
        fun u => if i = i₀ ∧ j = 2 then
          (A * ω / c) * Real.sin (ω * (t - (Function.update x k u) 2 / c)) else 0 := by
      funext u
      exact hpd t (Function.update x k u) i j
    have h2 : (fun u => pd3 (fun z => F t z i) k (Function.update x j u)) =
        fun u => if i = i₀ ∧ k = 2 then
          (A * ω / c) * Real.sin (ω * (t - (Function.update x j u) 2 / c)) else 0 := by
      funext u
      exact hpd t (Function.update x j u) i k
    change deriv (fun u => pd3 (fun z => F t z i) j (Function.update x k u)) (x k) =
      deriv (fun u => pd3 (fun z => F t z i) k (Function.update x j u)) (x j)
    rw [h1, h2]
    by_cases hi : i = i₀
    · fin_cases j <;> fin_cases k <;> simp [hi, Function.update_of_ne]
    · simp [hi]
  · intro t x i j
    have hl : (fun u => dt3 F t (Function.update x j u) i) =
        fun u => if i = i₀ then -(A * ω) * Real.sin (ω * (t - (Function.update x j u) 2 / c)) else 0 := by
      funext u
      exact hdt t (Function.update x j u) i
    have hr : (fun s => pd3 (fun y => F s y i) j x) =
        fun s => if i = i₀ ∧ j = 2 then (A * ω / c) * Real.sin (ω * (s - x 2 / c)) else 0 := by
      funext s
      exact hpd s x i j
    change deriv (fun u => dt3 F t (Function.update x j u) i) (x j) =
      deriv (fun s => pd3 (fun y => F s y i) j x) t
    rw [hl, hr]
    by_cases hi : i = i₀
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · simp [hi, Function.update_of_ne]
      · simp [hi, Function.update_of_ne]
      · simp only [hi, Function.update_self, ↓reduceIte, true_and]
        rw [(hasDerivAt_gem_sin_z (-(A * ω)) ω c t (x 2)).deriv,
          (hasDerivAt_gem_sin_t (A * ω / c) ω c (x 2) t).deriv]
        ring
    · simp [hi]

/-- `egPlaneWave` is a `C²` vector field. -/
theorem egPlaneWave_isC2 (E0 ω c : ℝ) : IsC2VecField3 (egPlaneWave E0 ω c) := by
  have heq : egPlaneWave E0 ω c =
      fun t x i => if i = (0 : Fin 3) then E0 * Real.cos (ω * (t - x 2 / c)) else 0 := by
    funext t x i
    fin_cases i <;> simp [egPlaneWave]
  rw [heq]
  exact isC2_planeWave_component E0 ω c 0

/-- `bgPlaneWave` is a `C²` vector field. -/
theorem bgPlaneWave_isC2 (E0 ω c : ℝ) : IsC2VecField3 (bgPlaneWave E0 ω c) := by
  have heq : bgPlaneWave E0 ω c =
      fun t x i => if i = (1 : Fin 3) then (E0 / c) * Real.cos (ω * (t - x 2 / c)) else 0 := by
    funext t x i
    fin_cases i <;> simp [bgPlaneWave]
  rw [heq]
  exact isC2_planeWave_component (E0 / c) ω c 1

/-- The vacuum GEM plane wave `(egPlaneWave, bgPlaneWave)` satisfies both wave equations
    and is nontrivial whenever `E0 ≠ 0` and `c ≠ 0`. -/
theorem gem_planeWave_vacuum_waves_and_nontrivial (E0 ω c G : ℝ) (hE0 : E0 ≠ 0) (hc : c ≠ 0) :
    (∀ t x i, (c ^ 2)⁻¹ * dt3 (dt3 (egPlaneWave E0 ω c)) t x i -
        laplacian3 (egPlaneWave E0 ω c) t x i = 0) ∧
    (∀ t x i, (c ^ 2)⁻¹ * dt3 (dt3 (bgPlaneWave E0 ω c)) t x i -
        laplacian3 (bgPlaneWave E0 ω c) t x i = 0) ∧
    egPlaneWave E0 ω c 0 0 0 ≠ 0 ∧
    bgPlaneWave E0 ω c 0 0 1 ≠ 0 := by
  have hGEM := gem_planeWave_solves_equations E0 ω c G
  have hEg := egPlaneWave_isC2 E0 ω c
  have hBg := bgPlaneWave_isC2 E0 ω c
  refine ⟨fun t x i => gem_vacuum_wave_E _ _ G c hGEM hEg hBg t x i,
    fun t x i => gem_vacuum_wave_B _ _ G c hGEM hEg hBg t x i, ?_, ?_⟩
  · simp [egPlaneWave, hE0]
  · simp [bgPlaneWave, div_ne_zero hE0 hc]

/-! ## 3. Transverse-Traceless (TT) Spin-2 Polarization Space (`finrank = 2`) -/

/-- Plus polarization `h_+` in `M4R`. -/
def hPlus4 : M4R :=
  Matrix.diagonal ![0, 1, -1, 0]

/-- Cross polarization `h_×` in `M4R`. -/
def hCross4 : M4R :=
  Matrix.of fun i j => if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0

/-- `h_+` belongs to `ttPolarizationSpace`. -/
theorem hPlus4_mem_ttPolarizationSpace : hPlus4 ∈ ttPolarizationSpace := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hPlus4, diagonal]
  · intro μ
    fin_cases μ <;> simp [hPlus4, diagonal]
  · intro μ
    fin_cases μ <;> simp [hPlus4, diagonal]
  · simp [hPlus4, Matrix.trace_diagonal, Fin.sum_univ_four]

/-- `h_×` belongs to `ttPolarizationSpace`. -/
theorem hCross4_mem_ttPolarizationSpace : hCross4 ∈ ttPolarizationSpace := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hCross4]
  · intro μ
    fin_cases μ <;> simp [hCross4]
  · intro μ
    fin_cases μ <;> simp [hCross4]
  · rw [Matrix.trace, Fin.sum_univ_four]
    simp [hCross4]

/-- Linear equivalence `(Fin 2 → ℝ) ≃ₗ[ℝ] ttPolarizationSpace` via `(h_+, h_×)`. -/
def ttPolarizationEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] ttPolarizationSpace where
  toFun u := ⟨u 0 • hPlus4 + u 1 • hCross4,
    ttPolarizationSpace.add_mem
      (ttPolarizationSpace.smul_mem (u 0) hPlus4_mem_ttPolarizationSpace)
      (ttPolarizationSpace.smul_mem (u 1) hCross4_mem_ttPolarizationSpace)⟩
  invFun h := ![(h : M4R) 1 1, (h : M4R) 1 2]
  left_inv u := by
    funext i
    fin_cases i <;> simp [hPlus4, hCross4, diagonal]
  right_inv h := by
    rcases h with ⟨H, hHT, hH0, hH3, hHtr⟩
    apply Subtype.ext
    ext i j
    have h21 : H 2 1 = H 1 2 := by
      have h := congrFun (congrFun hHT 1) 2
      simpa using h
    have h22 : H 2 2 = -H 1 1 := by
      have hsum : H 0 0 + H 1 1 + H 2 2 + H 3 3 = 0 := by
        simpa [Matrix.trace, Fin.sum_univ_four, add_assoc] using hHtr
      rw [(hH0 0).1, (hH3 3).1] at hsum
      linarith
    fin_cases i <;> fin_cases j
    · simp [(hH0 0).1, hPlus4, hCross4, diagonal]
    · simp [(hH0 1).1, hPlus4, hCross4, diagonal]
    · simp [(hH0 2).1, hPlus4, hCross4, diagonal]
    · simp [(hH0 3).1, hPlus4, hCross4, diagonal]
    · simp [(hH0 1).2, hPlus4, hCross4, diagonal]
    · simp [hPlus4, hCross4, diagonal]
    · simp [hPlus4, hCross4, diagonal]
    · simp [(hH3 1).2, hPlus4, hCross4, diagonal]
    · simp [(hH0 2).2, hPlus4, hCross4, diagonal]
    · simp [h21, hPlus4, hCross4, diagonal]
    · simp [h22, hPlus4, hCross4, diagonal]
    · simp [(hH3 2).2, hPlus4, hCross4, diagonal]
    · simp [(hH3 0).1, hPlus4, hCross4, diagonal]
    · simp [(hH3 1).1, hPlus4, hCross4, diagonal]
    · simp [(hH3 2).1, hPlus4, hCross4, diagonal]
    · simp [(hH3 3).1, hPlus4, hCross4, diagonal]
  map_add' u v := by
    apply Subtype.ext
    ext i j
    simp [add_smul]
    ring
  map_smul' r u := by
    apply Subtype.ext
    ext i j
    simp [smul_smul]

/-- Spin-2 TT gravitational wave polarizations have exactly `2` degrees of freedom. -/
theorem ttPolarizationSpace_finrank : Module.finrank ℝ ttPolarizationSpace = 2 := by
  simpa using ttPolarizationEquiv.symm.finrank_eq

/-- Spin-2 TT polarization dimension matches the 2-DOF Maxwell quotient in `MaxwellSourceReduction`. -/
theorem ttPolarizationSpace_finrank_eq_maxwell_quotient :
    Module.finrank ℝ ttPolarizationSpace =
      Module.finrank ℝ (sourceSpace ⧸ LinearMap.ker sourceForm) := by
  rw [ttPolarizationSpace_finrank, quotient_finrank]

/-! ## 4. Traceless Mass Quadrupole Coupling & Spin-0 / Spin-1 / Dipole Exclusion -/

/-- Frobenius tensor contraction `h_{ij} Q_{ij}` on `Mat3R`. -/
def tensorContract3 (h Q : Mat3R) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, h i j * Q i j

/-- Reduced (traceless) mass quadrupole tensor `Q - (tr Q / 3) I₃`. -/
def tracelessQuadrupole (Q : Mat3R) : Mat3R :=
  Q - (Matrix.trace Q / 3) • (1 : Mat3R)

/-- The traceless quadrupole has identically zero trace. -/
theorem tracelessQuadrupole_trace (Q : Mat3R) :
    Matrix.trace (tracelessQuadrupole Q) = 0 := by
  unfold tracelessQuadrupole
  rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin]
  norm_num

/-- Spin-0 scalar/monopole trace terms decouple from any traceless strain `h`. -/
theorem tt_strain_excludes_spin0_scalar (h : Mat3R) (htr : Matrix.trace h = 0) (c : ℝ) :
    tensorContract3 h (c • (1 : Mat3R)) = 0 := by
  have htr' : ∑ i : Fin 3, h i i = 0 := by
    simpa [Matrix.trace] using htr
  simp only [tensorContract3, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hfac : (∑ i : Fin 3, h i i * c) = (∑ i : Fin 3, h i i) * c := by
    rw [Finset.sum_mul]
  rw [hfac, htr', zero_mul]

/-- TT strain couples exclusively to the traceless quadrupole and excludes spin-0 scalar traces. -/
theorem tt_strain_couples_only_to_traceless_quadrupole (h Q : Mat3R) (htr : Matrix.trace h = 0) :
    tensorContract3 h Q = tensorContract3 h (tracelessQuadrupole Q) ∧
      ∀ c : ℝ, tensorContract3 h (c • (1 : Mat3R)) = 0 := by
  refine ⟨?_, tt_strain_excludes_spin0_scalar h htr⟩
  have hdiff : tensorContract3 h Q - tensorContract3 h (tracelessQuadrupole Q) =
      tensorContract3 h ((Matrix.trace Q / 3) • (1 : Mat3R)) := by
    simp only [tensorContract3, tracelessQuadrupole, Matrix.sub_apply, Matrix.smul_apply,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_sub, sub_sub_cancel]
  rw [tt_strain_excludes_spin0_scalar h htr (Matrix.trace Q / 3)] at hdiff
  exact sub_eq_zero.mp hdiff

/-- Symmetric TT strain excludes any spin-1 antisymmetric tensor (`Aᵀ = -A`). -/
theorem tt_strain_excludes_spin1_antisymmetric (h A : Mat3R)
    (hsym : hᵀ = h) (hanti : Aᵀ = -A) :
    tensorContract3 h A = 0 := by
  have hswap : tensorContract3 h A = -tensorContract3 h A := by
    calc
      tensorContract3 h A = ∑ i : Fin 3, ∑ j : Fin 3, h i j * A i j := rfl
      _ = ∑ i : Fin 3, ∑ j : Fin 3, -(h j i * A j i) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hij : h i j = h j i := by
          have h1 := congrFun (congrFun hsym j) i
          simpa using h1
        have hAij : A i j = -A j i := by
          have h1 := congrFun (congrFun hanti j) i
          simpa using h1
        rw [hij, hAij, mul_neg]
      _ = -(∑ i : Fin 3, ∑ j : Fin 3, h j i * A j i) := by
        simp only [Finset.sum_neg_distrib]
      _ = -(∑ j : Fin 3, ∑ i : Fin 3, h j i * A j i) := by
        rw [Finset.sum_comm]
      _ = -tensorContract3 h A := rfl
  exact scalar_eq_neg_self (tensorContract3 h A) hswap

/-- Odd-parity dipole integrand `ψ_f(x) (d · x) ψ_i(x)`. -/
def dipoleIntegrand (ψ_f ψ_i : (Fin 3 → ℝ) → ℝ) (d : Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ψ_f x * (∑ k : Fin 3, d k * x k) * ψ_i x

/-- Dipole transition overlap summed over an inversion-symmetric spatial grid `s`. -/
def dipoleTransitionOverlap (ψ_f ψ_i : (Fin 3 → ℝ) → ℝ) (d : Fin 3 → ℝ)
    (s : Finset (Fin 3 → ℝ)) : ℝ :=
  ∑ x ∈ s, dipoleIntegrand ψ_f ψ_i d x

/-- Any odd-parity function (`f (-x) = -f x`) sums to zero over any inversion-symmetric domain. -/
theorem odd_parity_sum_eq_zero (f : (Fin 3 → ℝ) → ℝ) (s : Finset (Fin 3 → ℝ))
    (hs : ∀ x ∈ s, -x ∈ s) (hf : ∀ x, f (-x) = -f x) :
    ∑ x ∈ s, f x = 0 := by
  have hneg : ∑ x ∈ s, f x = ∑ x ∈ s, f (-x) := by
    refine Finset.sum_bij (fun x _ => -x) hs ?_ ?_ ?_
    · intro x _ y _ hxy
      exact neg_inj.mp hxy
    · intro y hy
      exact ⟨-y, hs y hy, neg_neg y⟩
    · intro x _
      simp [neg_neg]
  have hneg2 : ∑ x ∈ s, f x = -(∑ x ∈ s, f x) := by
    calc
      ∑ x ∈ s, f x = ∑ x ∈ s, f (-x) := hneg
      _ = ∑ x ∈ s, (-f x) := Finset.sum_congr rfl fun x _ => hf x
      _ = -(∑ x ∈ s, f x) := by rw [Finset.sum_neg_distrib]
  linarith

/-- **Electronic $l = 1$ Dipole Selection Rule**:
    equal-parity atomic orbital transitions have zero dipole overlap (`dipoleTransitionOverlap = 0`),
    forcing spin-2 ($l = 2$) electronic quadrupole transitions in Dyson's bound. -/
theorem dipoleTransitionOverlap_eq_zero_of_same_parity
    (ψ_f ψ_i : (Fin 3 → ℝ) → ℝ) (d : Fin 3 → ℝ) (s : Finset (Fin 3 → ℝ))
    (hs : ∀ x ∈ s, -x ∈ s)
    (hpar : ∀ x, ψ_f (-x) * ψ_i (-x) = ψ_f x * ψ_i x) :
    dipoleTransitionOverlap ψ_f ψ_i d s = 0 := by
  apply odd_parity_sum_eq_zero (dipoleIntegrand ψ_f ψ_i d) s hs
  intro x
  have hdot : (∑ k : Fin 3, d k * (-x) k) = -(∑ k : Fin 3, d k * x k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => by
      simp [Pi.neg_apply]
  calc
    dipoleIntegrand ψ_f ψ_i d (-x) = (ψ_f (-x) * ψ_i (-x)) * (∑ k : Fin 3, d k * (-x) k) := by
      unfold dipoleIntegrand
      ring
    _ = (ψ_f x * ψ_i x) * (-(∑ k : Fin 3, d k * x k)) := by rw [hpar x, hdot]
    _ = -dipoleIntegrand ψ_f ψ_i d x := by
      unfold dipoleIntegrand
      ring

/-- **Acoustic Spin-1 Mass-Dipole Exclusion**:
    a parity-symmetric resonator mass density `ρ(-x) = ρ(x)` has zero spin-1 dipole moment. -/
theorem acoustic_spin1_dipole_excluded (ρ : (Fin 3 → ℝ) → ℝ) (d : Fin 3 → ℝ)
    (s : Finset (Fin 3 → ℝ)) (hs : ∀ x ∈ s, -x ∈ s) (hρ : ∀ x, ρ (-x) = ρ x) :
    ∑ x ∈ s, ρ x * (∑ k : Fin 3, d k * x k) = 0 := by
  apply odd_parity_sum_eq_zero (fun x => ρ x * (∑ k : Fin 3, d k * x k)) s hs
  intro x
  have hdot : (∑ k : Fin 3, d k * (-x) k) = -(∑ k : Fin 3, d k * x k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => by
      simp [Pi.neg_apply]
  rw [hρ x, hdot]
  ring

/-- **$l = 2$ Quadrupole Even-Parity Invariance**:
    quadrupole coupling `ρ(x) x_i x_j` is strictly invariant under spatial inversion `x ↦ -x`. -/
theorem quadrupole_l2_even_parity (ρ : (Fin 3 → ℝ) → ℝ) (hρ : ∀ x, ρ (-x) = ρ x)
    (x : Fin 3 → ℝ) (i j : Fin 3) :
    ρ (-x) * (-x) i * (-x) j = ρ x * x i * x j := by
  rw [hρ x]
  simp [Pi.neg_apply]

/-! ## 5. Dyson's Bound, Macroscopic Cross-Section Boost, SI Separation, & `|0⟩ → |1⟩` Phonon Excitation -/

/-- Squared Planck length `ℓ_P² = ℏ G / c³` (units `m²`). -/
def planckLengthSq (hbar G c : ℝ) : ℝ :=
  hbar * G / c ^ 3

/-- Single-atom electronic quadrupole graviton absorption cross-section `σ_atom = α_q ℓ_P²`. -/
def singleAtomCrossSection (hbar G c α_q : ℝ) : ℝ :=
  α_q * planckLengthSq hbar G c

/-- Bandwidth-normalized macroscopic resonant acoustic quadrupole cross-section
    `σ_macro = κ_res (G M v_s²) / (c³ Δω)` (units `m²`). -/
def macroAcousticCrossSection (G M v_s c Δω κ_res : ℝ) : ℝ :=
  κ_res * (G * M * v_s ^ 2) / (c ^ 3 * Δω)

/-- Dimensionless ratio `σ_macro / σ_atom = (κ_res / α_q) · (M v_s² / (ℏ Δω))`. -/
theorem macro_over_atom_crossSection_ratio
    (hbar G c α_q M v_s Δω κ_res : ℝ)
    (hhbar : hbar ≠ 0) (hG : G ≠ 0) (hc : c ≠ 0) (hΔω : Δω ≠ 0) (hα : α_q ≠ 0) :
    macroAcousticCrossSection G M v_s c Δω κ_res / singleAtomCrossSection hbar G c α_q =
      (κ_res / α_q) * (M * v_s ^ 2 / (hbar * Δω)) := by
  unfold macroAcousticCrossSection singleAtomCrossSection planckLengthSq
  have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
  field_simp [hhbar, hG, hc3, hΔω, hα]

/-- Positivity of `macroAcousticCrossSection` for positive resonator parameters. -/
theorem macroAcousticCrossSection_pos {G M v_s c Δω κ_res : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hv : v_s ≠ 0) (hc : 0 < c) (hΔω : 0 < Δω) (hκ : 0 < κ_res) :
    0 < macroAcousticCrossSection G M v_s c Δω κ_res := by
  unfold macroAcousticCrossSection
  have hnum : 0 < κ_res * (G * M * v_s ^ 2) :=
    mul_pos hκ (mul_pos (mul_pos hG hM) (sq_pos_of_ne_zero hv))
  have hden : 0 < c ^ 3 * Δω := mul_pos (pow_pos hc 3) hΔω
  exact div_pos hnum hden

/-- Monotonicity of `macroAcousticCrossSection` in resonator mass `M` and sound speed `v_s`. -/
theorem macroAcousticCrossSection_mono_mass_velocity
    {G M₁ M₂ v₁ v₂ c Δω κ_res : ℝ}
    (hG : 0 ≤ G) (hc : 0 < c) (hΔω : 0 < Δω) (hκ : 0 ≤ κ_res)
    (hM0 : 0 ≤ M₁) (hM : M₁ ≤ M₂) (hv0 : 0 ≤ v₁) (hv : v₁ ≤ v₂) :
    macroAcousticCrossSection G M₁ v₁ c Δω κ_res ≤
      macroAcousticCrossSection G M₂ v₂ c Δω κ_res := by
  unfold macroAcousticCrossSection
  have hden : 0 ≤ c ^ 3 * Δω := mul_nonneg (pow_nonneg hc.le 3) hΔω.le
  refine div_le_div_of_nonneg_right ?_ hden
  have hvsq : v₁ ^ 2 ≤ v₂ ^ 2 := by
    simpa only [sq] using mul_le_mul hv hv hv0 (le_trans hv0 hv)
  have hMv : M₁ * v₁ ^ 2 ≤ M₂ * v₂ ^ 2 :=
    mul_le_mul hM hvsq (sq_nonneg v₁) (le_trans hM0 hM)
  have hGMv : G * M₁ * v₁ ^ 2 ≤ G * M₂ * v₂ ^ 2 := by
    rw [mul_assoc G M₁ (v₁ ^ 2), mul_assoc G M₂ (v₂ ^ 2)]
    exact mul_le_mul_of_nonneg_left hMv hG
  exact mul_le_mul_of_nonneg_left hGMv hκ

/-- **Concrete SI Numerical Separation Theorem (Dyson's Bound vs. Macroscopic Resonator)**:
    evaluated directly at SI constants (`ℏ = 1.054571817×10⁻³⁴`, `G = 6.67430×10⁻¹¹`,
    `c = 2.99792458×10⁸`), resonator parameters (`M = 1 kg`, `v_s = 5000 m/s`,
    `Δω = 10 s⁻¹`, `κ_res = 8/15`), and LIGO flux (`Φ = 10²⁸ m⁻² s⁻¹`, `Δt = 1 s`),
    the macroscopic acoustic cross-section exceeds the single-atom Dyson bound by more than
    40 orders of magnitude (`> 10⁴⁰`) and boosts the coincidence count from `< 3×10⁻⁴²`
    to `> 10⁻²`. -/
theorem si_dyson_bound_separation :
    let hbar : ℝ := 1.054571817e-34
    let G : ℝ := 6.67430e-11
    let c : ℝ := 2.99792458e8
    let σ_atom := singleAtomCrossSection hbar G c 1
    let σ_macro := macroAcousticCrossSection G 1 5000 c 10 (8 / 15)
    let Φ : ℝ := 1e28
    let Δt : ℝ := 1
    σ_atom < 3e-70 ∧
      1e-30 < σ_macro ∧
      1e40 < σ_macro / σ_atom ∧
      1e-2 < Φ * σ_macro * Δt ∧
      Φ * σ_atom * Δt < 3e-42 := by
  intro hbar G c σ_atom σ_macro Φ Δt
  dsimp [σ_atom, σ_macro, singleAtomCrossSection, macroAcousticCrossSection, planckLengthSq,
    hbar, G, c, Φ, Δt]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

section PhononExcitation

variable {ι A V : Type*} [DecidableEq ι] [Ring A] [Algebra ℝ A]
variable [AddCommGroup V] [Module ℝ V] [Module A V] [IsScalarTower ℝ A V]

omit [Algebra ℝ A] [Module ℝ V] [IsScalarTower ℝ A V] in
/-- A Fock ground state `v` annihilated by `Q_q` has zero phonons (`M_q • v = 0`). -/
theorem groundState_zero_phonons (rpa : PhononRPA ι A) (q : ι) (v : V)
    (hv : rpa.Q q • v = 0) :
    rpa.numberOp q • v = 0 := by
  rw [PhononRPA.numberOp, mul_smul, hv, smul_zero]

omit [Algebra ℝ A] [Module ℝ V] [IsScalarTower ℝ A V] in
/-- Exciting the ground state with `Q_q†` yields a single-phonon eigenstate (`M_q • (Q_q† • v) = Q_q† • v`). -/
theorem excitedState_one_phonon (rpa : PhononRPA ι A) (q : ι) (v : V)
    (hv : rpa.Q q • v = 0) :
    rpa.numberOp q • (rpa.Qdag q • v) = rpa.Qdag q • v := by
  have hcomm := rpa.comm_numberOp_Qdag_same q
  dsimp [InfoGeometry.Physics.NuclearPhononRPA.comm] at hcomm
  have hmul : rpa.numberOp q * rpa.Qdag q = rpa.Qdag q * rpa.numberOp q + rpa.Qdag q := by
    rw [sub_eq_iff_eq_add.mp hcomm, add_comm]
  calc
    rpa.numberOp q • (rpa.Qdag q • v) = (rpa.numberOp q * rpa.Qdag q) • v := (mul_smul _ _ _).symm
    _ = (rpa.Qdag q * rpa.numberOp q + rpa.Qdag q) • v := by rw [hmul]
    _ = rpa.Qdag q • (rpa.numberOp q • v) + rpa.Qdag q • v := by
      rw [add_smul, mul_smul]
    _ = rpa.Qdag q • v := by
      rw [groundState_zero_phonons rpa q v hv, smul_zero, zero_add]

/-- Single-phonon excitation `|0⟩ → |1⟩` under `H_q = (ℏ ω) • M_q` steps the energy by
    `ΔE = gravitonEnergy ℏ ω = ℏ ω`. -/
theorem single_phonon_energy_step (rpa : PhononRPA ι A) (q : ι) (v : V)
    (hv : rpa.Q q • v = 0) (hbar ω : ℝ) :
    let H_q : A := (hbar * ω) • rpa.numberOp q
    H_q • v = 0 ∧ H_q • (rpa.Qdag q • v) = gravitonEnergy hbar ω • (rpa.Qdag q • v) := by
  intro H_q
  refine ⟨?_, ?_⟩
  · dsimp [H_q]
    rw [smul_assoc, groundState_zero_phonons rpa q v hv, smul_zero]
  · dsimp [H_q, gravitonEnergy]
    rw [smul_assoc, excitedState_one_phonon rpa q v hv]

end PhononExcitation

end InfoGeometry.QuantumGravity.LinearizedGravityGravitonDetection

end noncomputable section

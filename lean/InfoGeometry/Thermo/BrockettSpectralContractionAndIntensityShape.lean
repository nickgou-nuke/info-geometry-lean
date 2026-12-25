/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Thermo.RealDensityRadialFlow
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# Brockett double-bracket dynamics, spectral contraction, and intensity–shape decomposition

This owner complements `RealDensityRadialFlow` and `RealMatrixGibbs` with three bridges:

1. **Brockett / commutator–double-bracket dynamics:**
   * Structural identity `⟦Ω, ρ⟧ + ⟦ρ, ⟦ρ, H⟧⟧ = ⟦Ω - ⟦ρ, H⟧, ρ⟧`, with skew-symmetric
     effective generator `Ω - ⟦ρ, H⟧` when `Ωᵀ = -Ω` and `ρᵀ = ρ, Hᵀ = H`.
   * Along any differentiable solution `ρ : ℝ → Mat`, every trace power `tr(ρ(t)^k)` is
     conserved (`deriv (fun t => tr(ρ(t)^k)) t = 0`).
   * Under `⟦Ω, H⟧ = 0`, the alignment functional `L(ρ) = tr(ρ H)` satisfies
     `dL/dt = ‖⟦ρ, H⟧‖_F² ≥ 0`. Hence any periodic orbit forces `⟦ρ, H⟧ = 0` identically.
   * The damped variant `ρ̇ = ⟦Ω, ρ⟧ - γ ⟦ρ, ⟦ρ, H⟧⟧` has
     `d tr(ρ H)/dt = -γ * matFrobSq(⟦ρ, H⟧) ≤ 0` for `γ ≥ 0`, under the same
     commutation and symmetry hypotheses. Its trace-power derivatives also vanish.
2. **Spectral contraction law vs isospectral motion:**
   * Along `dρ/dt = ⟦Ω(t), ρ(t)⟧ - γ • (ρ(t) - (1/n) • 1)` (`Ω(t)ᵀ = -Ω(t)`, `tr(ρ) = 1`),
     the excess purity decays exponentially: `tr(ρ(t)²) - 1/n = exp(-2γt) (tr(ρ(0)²) - 1/n)`.
3. **Intensity–shape Fisher and noncommutative BKM decomposition:**
   * On the positive count cone `μ_a = Z p_a` (`∑ p_a = 1`, `∑ dp_a = 0`), the square-root
     map `y_a = 2 √μ_a` satisfies `∑ y_a² = 4 Z` and
     `∑ dμ_a² / μ_a = dZ² / Z + Z ∑ dp_a² / p_a`.
   * On the positive definite matrix cone `W = Z • ρ` (`Z > 0`, `ρ.PosDef`, `tr ρ = 1`,
     `tr dρ = 0`), using the resolvent operator
     `Dlog_W[V] = ∫_{0}^{∞} (W + s • 1)⁻¹ V (W + s • 1)⁻¹ ds`,
     we prove `Dlog_W[W] = 1`, scaling `Dlog_{Zρ}[Z V] = Dlog_ρ[V]`, symmetry of `g_W`,
     and the exact orthogonal decomposition `g_W(dZ • ρ + Z • dρ, dZ • ρ + Z • dρ) = dZ² / Z + Z * g_ρ(dρ, dρ)`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Thermo.BrockettSpectralContractionAndIntensityShape

open Matrix MeasureTheory Filter Topology
open InfoGeometry.Thermo.RealDensityRadialFlow
open scoped BigOperators Matrix Matrix.Norms.Frobenius Interval

attribute [local instance 10000] Matrix.frobeniusSeminormedAddCommGroup
  Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
  Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra
  Matrix.frobeniusIsBoundedSMul Matrix.frobeniusNormSMulClass

local instance (priority := 10000) instTopMat {m : Type*} [Fintype m] [DecidableEq m] :
    TopologicalSpace (Matrix m m ℝ) :=
  Matrix.frobeniusSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

section BrockettAndContraction

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

private def traceCLM : Mat →L[ℝ] ℝ :=
  { toLinearMap := Matrix.traceLinearMap (Fin n) ℝ ℝ
    cont := LinearMap.continuous_of_finiteDimensional _ }

/-- Matrix commutator `⟦A, B⟧ = A * B - B * A`. -/
def comm (A B : Mat) : Mat := A * B - B * A

/-- Effective generator `B(ρ) = Ω - ⟦ρ, H⟧`. -/
def effectiveSkew (Ω ρ H : Mat) : Mat := Ω - comm ρ H

/-- Brockett commutator + double-bracket right-hand side `⟦Ω, ρ⟧ + ⟦ρ, ⟦ρ, H⟧⟧`. -/
def brockettRHS (Ω ρ H : Mat) : Mat := comm Ω ρ + comm ρ (comm ρ H)

/-- Finite real-matrix Brockett flow with a dissipative double-bracket term. -/
def dampedBrockettRHS (Ω ρ H : Mat) (γ : ℝ) : Mat :=
  comm Ω ρ - γ • comm ρ (comm ρ H)

/-- The damped equation is the existing Lax-form Brockett equation with Hamiltonian
parameter `-γ • H`. -/
theorem dampedBrockettRHS_eq_scaled_brockettRHS (Ω ρ H : Mat) (γ : ℝ) :
    dampedBrockettRHS Ω ρ H γ = brockettRHS Ω ρ ((-γ) • H) := by
  have h₁ : comm ρ ((-γ) • H) = (-γ) • comm ρ H := by
    unfold comm
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
  have h₂ : comm ρ ((-γ) • comm ρ H) = (-γ) • comm ρ (comm ρ H) := by
    unfold comm
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
  unfold dampedBrockettRHS brockettRHS
  rw [h₁, h₂, neg_smul]
  abel

/-- Squared Frobenius norm `∑ i j, (A i j)^2 = tr(Aᵀ * A)`. -/
def matFrobSq (A : Mat) : ℝ := ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2

theorem matFrobSq_nonneg (A : Mat) : 0 ≤ matFrobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem matFrobSq_eq_trace (A : Mat) : matFrobSq A = Matrix.trace (Aᵀ * A) := by
  simp only [matFrobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

theorem matFrobSq_eq_zero_iff (A : Mat) : matFrobSq A = 0 ↔ A = 0 := by
  rw [matFrobSq_eq_trace]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := A))

theorem comm_skew_of_symm {A B : Mat} (hA : Aᵀ = A) (hB : Bᵀ = B) :
    (comm A B)ᵀ = -comm A B := by
  simp [comm, Matrix.transpose_sub, Matrix.transpose_mul, hA, hB]

theorem effectiveSkew_skew {Ω ρ H : Mat}
    (hΩ : Ωᵀ = -Ω) (hρ : ρᵀ = ρ) (hH : Hᵀ = H) :
    (effectiveSkew Ω ρ H)ᵀ = -effectiveSkew Ω ρ H := by
  rw [effectiveSkew, Matrix.transpose_sub, hΩ, comm_skew_of_symm hρ hH]
  abel

/-- Structural Lax identity `⟦Ω, ρ⟧ + ⟦ρ, ⟦ρ, H⟧⟧ = ⟦Ω - ⟦ρ, H⟧, ρ⟧`. -/
theorem brockettRHS_eq_comm_effectiveSkew (Ω ρ H : Mat) :
    brockettRHS Ω ρ H = comm (effectiveSkew Ω ρ H) ρ := by
  simp only [brockettRHS, effectiveSkew, comm]
  noncomm_ring

private lemma trace_comm_mul_pow (B ρ : Mat) (k : ℕ) :
    Matrix.trace (comm B ρ * ρ ^ k) = 0 := by
  rw [comm, sub_mul, Matrix.trace_sub]
  have h1 : Matrix.trace ((B * ρ) * ρ ^ k) = Matrix.trace (B * ρ ^ (k + 1)) := by
    rw [Matrix.mul_assoc, ← pow_succ']
  have h2 : Matrix.trace ((ρ * B) * ρ ^ k) = Matrix.trace (B * ρ ^ (k + 1)) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_succ]
  rw [h1, h2, sub_self]

private def powDeriv (A dA : Mat) : ℕ → Mat
  | 0 => 0
  | k + 1 => dA * A ^ k + A * powDeriv A dA k

private def mulLeftCLM (A : Mat) : Mat →L[ℝ] Mat :=
  { toLinearMap := LinearMap.mul ℝ Mat A
    cont := LinearMap.continuous_of_finiteDimensional (LinearMap.mul ℝ Mat A) }

private def matMulLM : Mat →ₗ[ℝ] Mat →L[ℝ] Mat :=
  { toFun := mulLeftCLM
    map_add' := fun A B => ContinuousLinearMap.ext fun X => by
      change (A + B) * X = A * X + B * X
      exact add_mul A B X
    map_smul' := fun c A => ContinuousLinearMap.ext fun X => by
      change (c • A) * X = c • (A * X)
      exact smul_mul_assoc c A X }

private def matMulCLM : Mat →L[ℝ] Mat →L[ℝ] Mat :=
  { toLinearMap := matMulLM
    cont := LinearMap.continuous_of_finiteDimensional matMulLM }

private lemma hasDerivAt_matMul {A B : ℝ → Mat} {dA dB : Mat} {t : ℝ}
    (hA : HasDerivAt A dA t) (hB : HasDerivAt B dB t) :
    HasDerivAt (fun s => A s * B s) (dA * B t + A t * dB) t := by
  have hpair : HasDerivAt (fun s => (A s, B s)) (dA, dB) t := hA.prodMk hB
  have hcomp := (matMulCLM.isBoundedBilinearMap.hasFDerivAt (A t, B t)).comp_hasDerivAt t hpair
  refine hcomp.congr_deriv ?_
  simpa [IsBoundedBilinearMap.deriv_apply, matMulCLM, matMulLM, mulLeftCLM] using
    add_comm ((A t) * dB) (dA * (B t))

private lemma hasDerivAt_pow {ρ : ℝ → Mat} {dρ : Mat} {t : ℝ}
    (hρ : HasDerivAt ρ dρ t) :
    ∀ k : ℕ, HasDerivAt (fun s => ρ s ^ k) (powDeriv (ρ t) dρ k) t
  | 0 => by simpa [powDeriv] using hasDerivAt_const t (1 : Mat)
  | k + 1 => by
      have hk := hasDerivAt_pow hρ k
      rw [show (fun s => ρ s ^ (k + 1)) = (fun s => ρ s * ρ s ^ k) from funext fun s => pow_succ' _ _]
      exact hasDerivAt_matMul hρ hk

private lemma trace_mul_powDeriv (A dA : Mat) :
    ∀ k j : ℕ, Matrix.trace (A ^ j * powDeriv A dA k) =
      (k : ℝ) * Matrix.trace (dA * A ^ (j + k - 1))
  | 0, j => by simp [powDeriv]
  | k + 1, j => by
      have hk := trace_mul_powDeriv A dA k (j + 1)
      rw [powDeriv, Matrix.mul_add, Matrix.trace_add]
      have hfirst : Matrix.trace (A ^ j * (dA * A ^ k)) =
          Matrix.trace (dA * A ^ (j + k)) := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_add,
          Matrix.trace_mul_comm, add_comm k j]
      have hsecond : Matrix.trace (A ^ j * (A * powDeriv A dA k)) =
          (k : ℝ) * Matrix.trace (dA * A ^ (j + k)) := by
        have hassoc : A ^ j * (A * powDeriv A dA k) = A ^ (j + 1) * powDeriv A dA k := by
          rw [← Matrix.mul_assoc, ← pow_succ]
        rw [hassoc, hk]
        cases k with
        | zero => simp
        | succ m =>
            rw [show j + 1 + (m + 1) - 1 = j + (m + 1) by omega]
      rw [hfirst, hsecond]
      have hidx : j + (k + 1) - 1 = j + k := by omega
      rw [hidx]
      push_cast
      ring

/-- Every trace power `tr(ρ(t)^k)` is conserved along `dρ/dt = ⟦Ω, ρ⟧ + ⟦ρ, ⟦ρ, H⟧⟧`. -/
theorem trace_pow_deriv_eq_zero_along_brockett
    {ρ : ℝ → Mat} {Ω H : Mat} {t : ℝ}
    (hflow : HasDerivAt ρ (brockettRHS Ω (ρ t) H) t) (k : ℕ) :
    HasDerivAt (fun s => Matrix.trace (ρ s ^ k)) 0 t := by
  have hpow := traceCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pow hflow k)
  refine hpow.congr_deriv ?_
  change Matrix.trace (powDeriv (ρ t) (brockettRHS Ω (ρ t) H) k) = 0
  have h0 := trace_mul_powDeriv (ρ t) (brockettRHS Ω (ρ t) H) k 0
  rw [pow_zero, Matrix.one_mul, zero_add] at h0
  rw [h0, brockettRHS_eq_comm_effectiveSkew]
  cases k with
  | zero => simp
  | succ m =>
      simp only [Nat.add_one_sub_one, trace_comm_mul_pow, mul_zero]

private lemma trace_comm_mul_H_of_comm {Ω ρ H : Mat} (hΩH : Commute Ω H) :
    Matrix.trace (comm Ω ρ * H) = 0 := by
  rw [comm, sub_mul, Matrix.trace_sub, Matrix.mul_assoc,
    Matrix.trace_mul_comm Ω (ρ * H), Matrix.mul_assoc ρ H Ω,
    ← hΩH.eq, ← Matrix.mul_assoc ρ Ω H, sub_self]

/-- Double-bracket alignment production: `tr(⟦ρ, ⟦ρ, H⟧⟧ * H) = ‖⟦ρ, H⟧‖_F²`. -/
theorem trace_doubleBracket_mul_eq_frobSq {ρ H : Mat} (hρ : ρᵀ = ρ) (hH : Hᵀ = H) :
    Matrix.trace (comm ρ (comm ρ H) * H) = matFrobSq (comm ρ H) := by
  set C := comm ρ H
  have hC : Cᵀ = -C := comm_skew_of_symm hρ hH
  have h1 : Matrix.trace ((ρ * C) * H) = Matrix.trace (H * (ρ * C)) :=
    Matrix.trace_mul_comm _ _
  have h2 : Matrix.trace ((C * ρ) * H) = Matrix.trace (C * (ρ * H)) := by
    rw [Matrix.mul_assoc]
  have h3 : Matrix.trace (H * (ρ * C)) = Matrix.trace ((H * ρ) * C) := by
    rw [Matrix.mul_assoc]
  have h4 : Matrix.trace (C * (ρ * H)) = Matrix.trace ((ρ * H) * C) :=
    Matrix.trace_mul_comm _ _
  calc
    Matrix.trace (comm ρ C * H)
        = Matrix.trace ((ρ * C - C * ρ) * H) := rfl
    _ = Matrix.trace ((ρ * C) * H) - Matrix.trace ((C * ρ) * H) := by
          rw [sub_mul, Matrix.trace_sub]
    _ = Matrix.trace ((H * ρ) * C) - Matrix.trace ((ρ * H) * C) := by
          rw [h1, h3, h2, h4]
    _ = Matrix.trace ((H * ρ - ρ * H) * C) := by
          rw [← Matrix.trace_sub, ← sub_mul]
    _ = Matrix.trace ((-C) * C) := by
          have hneg : H * ρ - ρ * H = -C := by simp [C, comm]
          rw [hneg]
    _ = Matrix.trace (Cᵀ * C) := by rw [hC]
    _ = matFrobSq C := (matFrobSq_eq_trace C).symm

/-- Monotone alignment law: under `[Ω, H] = 0`, `d/dt tr(ρ H) = ‖⟦ρ, H⟧‖_F² ≥ 0`. -/
theorem alignment_hasDerivAt_along_brockett
    {ρ : ℝ → Mat} {Ω H : Mat} {t : ℝ}
    (hflow : HasDerivAt ρ (brockettRHS Ω (ρ t) H) t)
    (hΩH : Commute Ω H) (hρ : (ρ t)ᵀ = ρ t) (hH : Hᵀ = H) :
    HasDerivAt (fun s => Matrix.trace (ρ s * H)) (matFrobSq (comm (ρ t) H)) t := by
  have hlin : (fun s => Matrix.trace (ρ s * H)) =
      fun s => (Matrix.traceLinearMap (Fin n) ℝ ℝ) (ρ s * H) := rfl
  rw [hlin]
  have hprod := hflow.mul_const H
  have hd := traceCLM.hasFDerivAt.comp_hasDerivAt t hprod
  refine hd.congr_deriv ?_
  change Matrix.trace (brockettRHS Ω (ρ t) H * H) = matFrobSq (comm (ρ t) H)
  rw [brockettRHS, add_mul, Matrix.trace_add, trace_comm_mul_H_of_comm hΩH, zero_add,
    trace_doubleBracket_mul_eq_frobSq hρ hH]

/-- Damping decreases the alignment `tr(ρ H)` at the squared Frobenius rate.

This is a finite-dimensional real-matrix theorem. The assumptions that `Ω` commutes
with `H`, and that `ρ` and `H` are symmetric at the evaluation time, are explicit.
-/
theorem damped_alignment_hasDerivAt
    {ρ : ℝ → Mat} {Ω H : Mat} {γ t : ℝ}
    (hflow : HasDerivAt ρ (dampedBrockettRHS Ω (ρ t) H γ) t)
    (hΩH : Commute Ω H) (hρ : (ρ t)ᵀ = ρ t) (hH : Hᵀ = H) :
    HasDerivAt (fun s => Matrix.trace (ρ s * H))
      (-γ * matFrobSq (comm (ρ t) H)) t := by
  have hlin : (fun s => Matrix.trace (ρ s * H)) =
      fun s => (Matrix.traceLinearMap (Fin n) ℝ ℝ) (ρ s * H) := rfl
  rw [hlin]
  have hprod := hflow.mul_const H
  have hd := traceCLM.hasFDerivAt.comp_hasDerivAt t hprod
  refine hd.congr_deriv ?_
  change Matrix.trace (dampedBrockettRHS Ω (ρ t) H γ * H) =
    -γ * matFrobSq (comm (ρ t) H)
  rw [dampedBrockettRHS, sub_mul, Matrix.trace_sub,
    trace_comm_mul_H_of_comm hΩH, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul,
    trace_doubleBracket_mul_eq_frobSq hρ hH]
  ring

/-- For nonnegative damping, the alignment derivative along the damped equation is
nonpositive. -/
theorem damped_alignment_deriv_nonpos
    {ρ : ℝ → Mat} {Ω H : Mat} {γ t : ℝ}
    (hflow : HasDerivAt ρ (dampedBrockettRHS Ω (ρ t) H γ) t)
    (hΩH : Commute Ω H) (hρ : (ρ t)ᵀ = ρ t) (hH : Hᵀ = H)
    (hγ : 0 ≤ γ) :
    HasDerivAt (fun s => Matrix.trace (ρ s * H))
      (-γ * matFrobSq (comm (ρ t) H)) t ∧
    -γ * matFrobSq (comm (ρ t) H) ≤ 0 := by
  have hderiv := damped_alignment_hasDerivAt hflow hΩH hρ hH
  have hnorm : 0 ≤ matFrobSq (comm (ρ t) H) := matFrobSq_nonneg _
  have hprod : 0 ≤ γ * matFrobSq (comm (ρ t) H) := mul_nonneg hγ hnorm
  exact ⟨hderiv, by linarith⟩

/-- Every trace power has derivative zero along the damped flow. This supplies the
finite-matrix trace-power invariants of its Lax form; no global spectral-orbit
construction is part of this declaration. -/
theorem trace_pow_deriv_eq_zero_along_damped_brockett
    {ρ : ℝ → Mat} {Ω H : Mat} {γ t : ℝ}
    (hflow : HasDerivAt ρ (dampedBrockettRHS Ω (ρ t) H γ) t) (k : ℕ) :
    HasDerivAt (fun s => Matrix.trace (ρ s ^ k)) 0 t := by
  have hflow' : HasDerivAt ρ (brockettRHS Ω (ρ t) ((-γ) • H)) t :=
    hflow.congr_deriv (dampedBrockettRHS_eq_scaled_brockettRHS Ω (ρ t) H γ)
  exact trace_pow_deriv_eq_zero_along_brockett hflow' k

/-- Periodic-rigidity theorem: a periodic Brockett orbit forces `⟦ρ(t), H⟧ = 0` everywhere. -/
theorem periodic_brockett_forces_comm_zero
    {ρ : ℝ → Mat} {Ω H : Mat} {t₀ T : ℝ}
    (hT : 0 < T)
    (hper : ρ (t₀ + T) = ρ t₀)
    (hflow : ∀ t, HasDerivAt ρ (brockettRHS Ω (ρ t) H) t)
    (hΩH : Commute Ω H) (hρ : ∀ t, (ρ t)ᵀ = ρ t) (hH : Hᵀ = H) :
    ∀ t ∈ Set.Icc t₀ (t₀ + T), comm (ρ t) H = 0 := by
  let L : ℝ → ℝ := fun s => Matrix.trace (ρ s * H)
  let F : ℝ → ℝ := fun s => matFrobSq (comm (ρ s) H)
  have hderiv : ∀ s ∈ Set.uIcc t₀ (t₀ + T), HasDerivAt L (F s) s :=
    fun s _ => alignment_hasDerivAt_along_brockett (hflow s) hΩH (hρ s) hH
  have hcont_rho : Continuous ρ := continuous_iff_continuousAt.mpr
    fun s => (hflow s).continuousAt
  have hcont_F : Continuous F := by
    dsimp [F, matFrobSq, comm]
    fun_prop
  have hint_eq : ∫ s in t₀..(t₀ + T), F s = L (t₀ + T) - L t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_F.intervalIntegrable t₀ (t₀ + T))
  have hzero : ∫ s in t₀..(t₀ + T), F s = 0 := by
    rw [hint_eq]
    simp [L, hper]
  have hnonneg : ∀ s, 0 ≤ F s := fun s => matFrobSq_nonneg _
  have hF0 : ∀ t ∈ Set.Icc t₀ (t₀ + T), F t = 0 := by
    by_contra hne
    push Not at hne
    rcases hne with ⟨t, ht, hFt⟩
    have hpos : 0 < F t := lt_of_le_of_ne (hnonneg t) (Ne.symm hFt)
    let U : Set ℝ := {x : ℝ | 0 < F x}
    have hU : IsOpen U := isOpen_lt continuous_const hcont_F
    have hcl : t ∈ closure (Set.Ioo t₀ (t₀ + T)) := by
      rw [closure_Ioo (ne_of_lt (lt_add_of_pos_right t₀ hT))]
      exact ht
    have hne_inter : (U ∩ Set.Ioo t₀ (t₀ + T)).Nonempty := by
      rcases mem_closure_iff_nhds.mp hcl U (hU.mem_nhds hpos) with ⟨x, hxU, hxIoo⟩
      exact ⟨x, hxU, hxIoo⟩
    have hmeas_pos : 0 < volume (U ∩ Set.Ioo t₀ (t₀ + T)) :=
      (hU.inter isOpen_Ioo).measure_pos volume hne_inter
    have hsub : U ∩ Set.Ioo t₀ (t₀ + T) ⊆ Function.support F ∩ Set.Ioc t₀ (t₀ + T) := by
      rintro x ⟨hxU, hxIoo⟩
      exact ⟨Function.mem_support.mpr (ne_of_gt hxU), Set.Ioo_subset_Ioc_self hxIoo⟩
    have hsupp_pos : 0 < volume (Function.support F ∩ Set.Ioc t₀ (t₀ + T)) :=
      hmeas_pos.trans_le (measure_mono hsub)
    have hae : 0 ≤ᵐ[volume.restrict (Set.uIoc t₀ (t₀ + T))] F :=
      ae_of_all _ hnonneg
    have hpos_int : 0 < ∫ s in t₀..(t₀ + T), F s :=
      (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hae
        (hcont_F.intervalIntegrable t₀ (t₀ + T))).mpr ⟨lt_add_of_pos_right t₀ hT, hsupp_pos⟩
    linarith
  intro t ht
  exact (matFrobSq_eq_zero_iff _).mp (hF0 t ht)

/-- Under spectral-contraction flow `dρ/dt = ⟦Ω(t), ρ⟧ - γ (ρ - I/n)`, excess purity
decays exponentially: `tr(ρ(t)²) - 1/n = exp(-2γt) (tr(ρ(0)²) - 1/n)`. -/
theorem purity_excess_decay_along_contraction
    {ρ Ω : ℝ → Mat} {γ : ℝ}
    (htr : ∀ t, Matrix.trace (ρ t) = 1)
    (hflow : ∀ t, HasDerivAt ρ (comm (Ω t) (ρ t) - γ • radialDirection (ρ t)) t)
    (t : ℝ) :
    Matrix.trace (ρ t * ρ t) - (n : ℝ)⁻¹ =
      Real.exp (-2 * γ * t) * (Matrix.trace (ρ 0 * ρ 0) - (n : ℝ)⁻¹) := by
  let p : ℝ → ℝ := fun s => Matrix.trace (ρ s * ρ s) - (n : ℝ)⁻¹
  have hp_deriv : ∀ s : ℝ, HasDerivAt p (-2 * γ * p s) s := by
    intro s
    have hmul := (hflow s).mul (hflow s)
    have htr_d := (traceCLM.hasFDerivAt.comp_hasDerivAt s hmul).sub_const
      ((n : ℝ)⁻¹)
    refine htr_d.congr_deriv ?_
    change Matrix.trace ((comm (Ω s) (ρ s) - γ • radialDirection (ρ s)) * ρ s +
        ρ s * (comm (Ω s) (ρ s) - γ • radialDirection (ρ s))) = -2 * γ * p s
    rw [Matrix.trace_add, Matrix.trace_mul_comm (ρ s), ← two_mul,
      sub_mul, Matrix.trace_sub,
      show comm (Ω s) (ρ s) * ρ s = comm (Ω s) (ρ s) * ρ s ^ 1 by rw [pow_one],
      trace_comm_mul_pow, zero_sub, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    have hrad : Matrix.trace (radialDirection (ρ s) * ρ s) = p s := by
      rw [radialDirection, sub_mul, Matrix.trace_sub,
        trace_uniformDensity_mul (ρ s) (htr s)]
    rw [hrad]
    ring
  have hprod : ∀ s : ℝ, HasDerivAt (fun u => Real.exp (2 * γ * u) * p u) 0 s := by
    intro s
    have hexp : HasDerivAt (fun u => Real.exp (2 * γ * u)) (2 * γ * Real.exp (2 * γ * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (2 * γ)).exp
    have h := hexp.mul (hp_deriv s)
    refine h.congr_deriv ?_
    ring
  have hconst : Real.exp (2 * γ * t) * p t = Real.exp (2 * γ * 0) * p 0 :=
    is_const_of_deriv_eq_zero (fun s => (hprod s).differentiableAt)
      (fun s => (hprod s).deriv) t 0
  rw [mul_zero, Real.exp_zero, one_mul] at hconst
  calc
    p t = Real.exp (-(2 * γ * t)) * (Real.exp (2 * γ * t) * p t) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (-2 * γ * t) * p 0 := by
          rw [hconst, show -(2 * γ * t) = -2 * γ * t by ring]

end BrockettAndContraction

section IntensityShapeCountCone

variable {ι : Type*} [Fintype ι]

/-- On the Poisson count cone `μ_a = Z p_a` (`∑ p_a = 1`, `∑ dp_a = 0`), the square-root
map `y_a = 2 √μ_a` gives `∑ y_a² = 4 Z` and Fisher metric split `dZ²/Z + Z ∑ dp_a²/p_a`. -/
theorem countCone_intensity_shape_fisher_split
    {Z dZ : ℝ} (hZ : 0 < Z) (p dp : ι → ℝ)
    (hp_pos : ∀ a, 0 < p a) (hp_sum : ∑ a : ι, p a = 1) (hdp_sum : ∑ a : ι, dp a = 0) :
    let μ := fun a => Z * p a
    let dμ := fun a => dZ * p a + Z * dp a
    let y := fun a => 2 * Real.sqrt (μ a)
    let dy := fun a => dμ a / Real.sqrt (μ a)
    (∑ a : ι, y a ^ 2 = 4 * Z) ∧
      (∑ a : ι, dy a ^ 2 = ∑ a : ι, dμ a ^ 2 / μ a) ∧
      (∑ a : ι, dμ a ^ 2 / μ a = dZ ^ 2 / Z + Z * ∑ a : ι, dp a ^ 2 / p a) := by
  intro μ dμ y dy
  have hμ_pos : ∀ a, 0 < μ a := fun a => mul_pos hZ (hp_pos a)
  have hy : ∑ a : ι, y a ^ 2 = 4 * Z := by
    calc
      ∑ a : ι, (2 * Real.sqrt (μ a)) ^ 2
          = ∑ a : ι, 4 * μ a := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [mul_pow, Real.sq_sqrt (hμ_pos a).le]
            norm_num
      _ = 4 * ∑ a : ι, Z * p a := by rw [Finset.mul_sum]
      _ = 4 * (Z * ∑ a : ι, p a) := by congr 1; rw [Finset.mul_sum]
      _ = 4 * Z := by rw [hp_sum, mul_one]
  have hdy : ∑ a : ι, dy a ^ 2 = ∑ a : ι, dμ a ^ 2 / μ a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp [dy]
    rw [div_pow, Real.sq_sqrt (hμ_pos a).le]
  have hsplit : ∑ a : ι, dμ a ^ 2 / μ a =
      dZ ^ 2 / Z + Z * ∑ a : ι, dp a ^ 2 / p a := by
    have hterm : ∀ a : ι, dμ a ^ 2 / μ a =
        (dZ ^ 2 / Z) * p a + (2 * dZ) * dp a + Z * (dp a ^ 2 / p a) := by
      intro a
      have hpa : p a ≠ 0 := (hp_pos a).ne'
      have hZa : Z ≠ 0 := hZ.ne'
      dsimp [dμ, μ]
      field_simp [hpa, hZa]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hp_sum, hdp_sum]
    ring
  exact ⟨hy, hdy, hsplit⟩

end IntensityShapeCountCone

section NoncommutativeBKMIntensityShape

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

local instance : ContinuousENorm Mat :=
  SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm

/-- Resolvent integral representation of `Dlog_W[V] = ∫_{0}^{∞} (W + s•1)⁻¹ V (W + s•1)⁻¹ ds`. -/
def dlogMatrix (W V : Mat) : Mat :=
  ∫ s in Set.Ioi (0 : ℝ), (W + s • (1 : Mat))⁻¹ * V * (W + s • (1 : Mat))⁻¹

/-- Bogoliubov–Kubo–Mori metric pairing `g_W(U, V) = tr(U * Dlog_W[V])`. -/
def bkmMetric (W U V : Mat) : ℝ :=
  Matrix.trace (U * dlogMatrix W V)

private lemma posDef_add_smul_one_inv {W : Mat} (hW : W.PosDef) {s : ℝ} (hs : 0 ≤ s) :
    let U : Mat := (hW.1.eigenvectorUnitary : Mat)
    let evals := hW.1.eigenvalues
    (W + s • (1 : Mat))⁻¹ = U * diagonal (fun i => (evals i + s)⁻¹) * star U := by
  intro U evals
  have hspec : W = U * diagonal evals * star U := by
    exact hW.1.spectral_theorem
  have hU_mul : U * star U = 1 := by
    simpa [U] using (Unitary.coe_mul_star_self hW.1.eigenvectorUnitary)
  have hU_mul' : star U * U = 1 := by
    simpa [U] using (Unitary.coe_star_mul_self hW.1.eigenvectorUnitary)
  have hsum : W + s • (1 : Mat) = U * diagonal (fun i => evals i + s) * star U := by
    rw [hspec]
    have hs1 : s • (1 : Mat) = U * diagonal (fun _ => s) * star U := by
      have hd : diagonal (fun _ : Fin n => s) = s • (1 : Mat) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_mul]
    rw [hs1, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hne : ∀ i : Fin n, evals i + s ≠ 0 := fun i => (add_pos_of_pos_of_nonneg (hW.eigenvalues_pos i) hs).ne'
  have hinv_diag : diagonal (fun i => evals i + s) * diagonal (fun i => (evals i + s)⁻¹) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hne i]
    · simp [hij]
  have hright : (W + s • (1 : Mat)) * (U * diagonal (fun i => (evals i + s)⁻¹) * star U) = 1 := by
    rw [hsum]
    calc
      (U * diagonal (fun i => evals i + s) * star U) * (U * diagonal (fun i => (evals i + s)⁻¹) * star U)
          = U * diagonal (fun i => evals i + s) * (star U * U) * diagonal (fun i => (evals i + s)⁻¹) * star U := by
            simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun i => evals i + s) * diagonal (fun i => (evals i + s)⁻¹)) * star U := by
            rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hinv_diag, Matrix.mul_one, hU_mul]
  exact Matrix.inv_eq_right_inv hright

private lemma integrableOn_inv_pair (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun s : ℝ => (a + s)⁻¹ * (b + s)⁻¹) (Set.Ioi (0 : ℝ)) := by
  let c := min a b
  have hc : 0 < c := lt_min ha hb
  have hcont_c : ContinuousOn (fun s : ℝ => (c + s)⁻¹ * (c + s)⁻¹) (Set.Ici (0 : ℝ)) := by
    have hpos : ∀ s ∈ Set.Ici (0 : ℝ), c + s ≠ 0 :=
      fun s hs => (add_pos_of_pos_of_nonneg hc (Set.mem_Ici.mp hs)).ne'
    exact ((continuousOn_const.add continuousOn_id).inv₀ hpos).mul
      ((continuousOn_const.add continuousOn_id).inv₀ hpos)
  have hshift : IntegrableOn (fun s : ℝ => (c + s)⁻¹ * (c + s)⁻¹) (Set.Ioi (0 : ℝ)) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded c⁻¹ 0
      (b := fun R : ℝ => R) (l := atTop) ?_ tendsto_id ?_
    · intro R
      by_cases hR : 0 ≤ R
      · exact (hcont_c.mono (Set.Icc_subset_Ici_self)).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      · rw [Set.Ioc_eq_empty (by linarith)]
        exact integrableOn_empty
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt (fun x : ℝ => -(c + x)⁻¹) ((c + s)⁻¹ * (c + s)⁻¹) s := by
        intro s hs
        rw [Set.uIcc_of_le hR] at hs
        have hcs : c + s ≠ 0 := (add_pos_of_pos_of_nonneg hc hs.1).ne'
        have h1 := ((hasDerivAt_id' s).const_add c).inv hcs
        refine h1.neg.congr_deriv ?_
        field_simp [hcs]
      have hint : IntervalIntegrable (fun s : ℝ => (c + s)⁻¹ * (c + s)⁻¹) volume 0 R :=
        (hcont_c.mono (by simpa [Set.uIcc_of_le hR] using
          (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) R ⊆ Set.Ici 0))).intervalIntegrable
      have heq_norm : (∫ s in (0 : ℝ)..R, ‖(c + s)⁻¹ * (c + s)⁻¹‖) =
          ∫ s in (0 : ℝ)..R, (c + s)⁻¹ * (c + s)⁻¹ := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le hR] at hs
        have hnonneg : 0 ≤ (c + s)⁻¹ := inv_nonneg.mpr (add_pos_of_pos_of_nonneg hc hs.1).le
        exact Real.norm_of_nonneg (mul_nonneg hnonneg hnonneg)
      rw [heq_norm, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, add_zero]
      have hcR_pos : 0 < (c + R)⁻¹ := inv_pos.mpr (add_pos_of_pos_of_nonneg hc hR)
      linarith
  have hcont : ContinuousOn (fun s : ℝ => (a + s)⁻¹ * (b + s)⁻¹) (Set.Ioi (0 : ℝ)) := by
    refine ContinuousOn.mul ?_ ?_
    · exact (continuousOn_const.add continuousOn_id).inv₀ fun s hs =>
        (add_pos ha (Set.mem_Ioi.mp hs)).ne'
    · exact (continuousOn_const.add continuousOn_id).inv₀ fun s hs =>
        (add_pos hb (Set.mem_Ioi.mp hs)).ne'
  refine hshift.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
  filter_upwards with s hs
  have hs0 : 0 < s := Set.mem_Ioi.mp hs
  have hcs : 0 < c + s := add_pos hc hs0
  have has : c + s ≤ a + s := by gcongr; exact min_le_left a b
  have hbs : c + s ≤ b + s := by gcongr; exact min_le_right a b
  have hia : (a + s)⁻¹ ≤ (c + s)⁻¹ := inv_anti₀ hcs has
  have hib : (b + s)⁻¹ ≤ (c + s)⁻¹ := inv_anti₀ hcs hbs
  have hia0 : 0 ≤ (a + s)⁻¹ := inv_nonneg.mpr (add_pos ha hs0).le
  have hib0 : 0 ≤ (b + s)⁻¹ := inv_nonneg.mpr (add_pos hb hs0).le
  rw [Real.norm_of_nonneg (mul_nonneg hia0 hib0)]
  exact mul_le_mul hia hib hib0 (inv_nonneg.mpr hcs.le)

private def basisMat (i j : Fin n) : Mat :=
  Matrix.of fun r c => if r = i ∧ c = j then 1 else 0

private lemma diag_mul_mat_mul_diag (f g : Fin n → ℝ) (M : Mat) :
    diagonal f * M * diagonal g =
      ∑ i : Fin n, ∑ j : Fin n, (f i * g j) • (M i j • basisMat i j) := by
  ext r c
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, basisMat, Matrix.of_apply]
  have hsum : ∀ i : Fin n,
      (∑ j : Fin n, (f i * g j) * (M i j * if r = i ∧ c = j then (1 : ℝ) else 0)) =
        if r = i then f i * M i c * g c else 0 := by
    intro i
    by_cases hri : r = i
    · subst hri
      simp only [true_and, ↓reduceIte, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ]
      ring
    · simp [hri]
  simp_rw [hsum]
  simp

theorem dlogMatrix_integrableOn {W : Mat} (hW : W.PosDef) (V : Mat) :
    IntegrableOn (fun s : ℝ => (W + s • (1 : Mat))⁻¹ * V * (W + s • (1 : Mat))⁻¹)
      (Set.Ioi (0 : ℝ)) := by
  let U : Mat := (hW.1.eigenvectorUnitary : Mat)
  let evals := hW.1.eigenvalues
  let V' := star U * V * U
  have hsum_int : IntegrableOn (fun s : ℝ =>
      ∑ i : Fin n, ∑ j : Fin n,
        ((evals i + s)⁻¹ * (evals j + s)⁻¹) • (U * (V' i j • basisMat i j) * star U))
      (Set.Ioi (0 : ℝ)) := by
    have hterm : ∀ i j : Fin n, IntegrableOn
        (fun s : ℝ => ((evals i + s)⁻¹ * (evals j + s)⁻¹) • (U * (V' i j • basisMat i j) * star U))
        (Set.Ioi (0 : ℝ)) :=
      fun i j => (integrableOn_inv_pair (evals i) (evals j) (hW.eigenvalues_pos i) (hW.eigenvalues_pos j)).smul_const _
    have hinner : ∀ i : Fin n, IntegrableOn
        (fun s : ℝ => ∑ j : Fin n, ((evals i + s)⁻¹ * (evals j + s)⁻¹) • (U * (V' i j • basisMat i j) * star U))
        (Set.Ioi (0 : ℝ)) :=
      fun i => integrable_finsetSum Finset.univ fun j _ => hterm i j
    exact integrable_finsetSum Finset.univ fun i _ => hinner i
  refine hsum_int.congr_fun (fun s hs => Eq.symm (by
    rw [posDef_add_smul_one_inv hW (Set.mem_Ioi.mp hs).le]
    calc
      (U * diagonal (fun i => (evals i + s)⁻¹) * star U) * V *
          (U * diagonal (fun i => (evals i + s)⁻¹) * star U)
          = U * (diagonal (fun i => (evals i + s)⁻¹) * V' * diagonal (fun i => (evals i + s)⁻¹)) * star U := by
            dsimp [V']
            simp only [Matrix.mul_assoc]
      _ = U * (∑ i : Fin n, ∑ j : Fin n,
            ((evals i + s)⁻¹ * (evals j + s)⁻¹) • (V' i j • basisMat i j)) * star U := by
            rw [diag_mul_mat_mul_diag]
      _ = ∑ i : Fin n, ∑ j : Fin n,
            ((evals i + s)⁻¹ * (evals j + s)⁻¹) • (U * (V' i j • basisMat i j) * star U) := by
            simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul])) measurableSet_Ioi

theorem dlogMatrix_add {W : Mat} (hW : W.PosDef) (V₁ V₂ : Mat) :
    dlogMatrix W (V₁ + V₂) = dlogMatrix W V₁ + dlogMatrix W V₂ := by
  unfold dlogMatrix
  have hcongr : (fun s : ℝ => (W + s • (1 : Mat))⁻¹ * (V₁ + V₂) * (W + s • (1 : Mat))⁻¹) =
      fun s : ℝ => (W + s • (1 : Mat))⁻¹ * V₁ * (W + s • (1 : Mat))⁻¹ +
        (W + s • (1 : Mat))⁻¹ * V₂ * (W + s • (1 : Mat))⁻¹ := by
    funext s
    rw [Matrix.mul_add, Matrix.add_mul]
  rw [hcongr]
  exact integral_add (dlogMatrix_integrableOn hW V₁) (dlogMatrix_integrableOn hW V₂)

theorem dlogMatrix_smul (W : Mat) (c : ℝ) (V : Mat) :
    dlogMatrix W (c • V) = c • dlogMatrix W V := by
  unfold dlogMatrix
  have hcongr : (fun s : ℝ => (W + s • (1 : Mat))⁻¹ * (c • V) * (W + s • (1 : Mat))⁻¹) =
      fun s : ℝ => c • ((W + s • (1 : Mat))⁻¹ * V * (W + s • (1 : Mat))⁻¹) := by
    funext s
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hcongr, integral_smul]

private lemma integral_inv_sq_shifted {a : ℝ} (ha : 0 < a) :
    ∫ s in Set.Ioi (0 : ℝ), a * ((a + s)⁻¹ * (a + s)⁻¹) = 1 := by
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -a * (a + x)⁻¹) (a * ((a + s)⁻¹ * (a + s)⁻¹)) s := by
    intro s hs
    have has : a + s ≠ 0 := (add_pos_of_pos_of_nonneg ha (Set.mem_Ici.mp hs)).ne'
    have h1 := ((hasDerivAt_id' s).const_add a).inv has
    have h2 := h1.const_mul (-a)
    refine h2.congr_deriv ?_
    field_simp [has]
  have hint : IntegrableOn (fun s : ℝ => a * ((a + s)⁻¹ * (a + s)⁻¹)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_inv_pair a a ha ha).const_mul a
  have htop : Tendsto (fun x : ℝ => -a * (a + x)⁻¹) atTop (𝓝 0) := by
    have hadd : Tendsto (fun x : ℝ => a + x) atTop atTop :=
      Filter.tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨b - a, fun x hx => by linarith⟩
    have hlim : Tendsto (fun x : ℝ => (a + x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hadd
    simpa using hlim.const_mul (-a)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
  rw [hftc, add_zero, zero_sub, neg_mul, neg_neg, mul_inv_cancel₀ ha.ne']

/-- Resolvent normalization identity: `Dlog_W[W] = 1` for every `W.PosDef`. -/
theorem dlogMatrix_self {W : Mat} (hW : W.PosDef) :
    dlogMatrix W W = (1 : Mat) := by
  let U : Mat := (hW.1.eigenvectorUnitary : Mat)
  let evals := hW.1.eigenvalues
  have hspec : W = U * diagonal evals * star U := by
    exact hW.1.spectral_theorem
  have hU_mul : U * star U = 1 := by
    simpa [U] using (Unitary.coe_mul_star_self hW.1.eigenvectorUnitary)
  have hU_mul' : star U * U = 1 := by
    simpa [U] using (Unitary.coe_star_mul_self hW.1.eigenvectorUnitary)
  have hcongr : (fun s : ℝ => (W + s • (1 : Mat))⁻¹ * W * (W + s • (1 : Mat))⁻¹) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun s : ℝ => ∑ i : Fin n, (evals i * ((evals i + s)⁻¹ * (evals i + s)⁻¹)) •
        (U * basisMat i i * star U)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
    filter_upwards with s hs
    rw [posDef_add_smul_one_inv hW (Set.mem_Ioi.mp hs).le]
    have hdiag_mid : star U * W * U = diagonal evals := by
      rw [hspec]
      calc
        star U * (U * diagonal evals * star U) * U
            = (star U * U) * diagonal evals * (star U * U) := by simp only [Matrix.mul_assoc]
        _ = diagonal evals := by rw [hU_mul', Matrix.one_mul, Matrix.mul_one]
    have htriple : diagonal (fun i => (evals i + s)⁻¹) * diagonal evals * diagonal (fun i => (evals i + s)⁻¹) =
        ∑ i : Fin n, (evals i * ((evals i + s)⁻¹ * (evals i + s)⁻¹)) • basisMat i i := by
      ext r c
      simp only [Matrix.mul_diagonal, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, basisMat, Matrix.of_apply, diagonal_apply]
      by_cases hrc : r = c
      · subst hrc
        simp only [↓reduceIte, mul_ite, mul_one, mul_zero, and_self,
          Finset.sum_ite_eq, Finset.mem_univ]
        rw [mul_comm _ (evals r), mul_assoc]
      · simp only [hrc, ↓reduceIte, zero_mul]
        symm
        exact Finset.sum_eq_zero fun i _ => by
          split_ifs with h1
          · exact False.elim (hrc (h1.1.trans h1.2.symm))
          · exact mul_zero _
    calc
      (U * diagonal (fun i => (evals i + s)⁻¹) * star U) * W *
          (U * diagonal (fun i => (evals i + s)⁻¹) * star U)
          = U * (diagonal (fun i => (evals i + s)⁻¹) * (star U * W * U) *
              diagonal (fun i => (evals i + s)⁻¹)) * star U := by
            simp only [Matrix.mul_assoc]
      _ = U * (∑ i : Fin n, (evals i * ((evals i + s)⁻¹ * (evals i + s)⁻¹)) • basisMat i i) * star U := by
            rw [hdiag_mid, htriple]
      _ = ∑ i : Fin n, (evals i * ((evals i + s)⁻¹ * (evals i + s)⁻¹)) • (U * basisMat i i * star U) := by
            simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [dlogMatrix, integral_congr_ae hcongr,
    integral_finsetSum Finset.univ (fun i _ =>
      ((integrableOn_inv_pair (evals i) (evals i) (hW.eigenvalues_pos i) (hW.eigenvalues_pos i)).const_mul (evals i)).smul_const _)]
  have hsum_basis : (∑ i : Fin n, basisMat i i) = (1 : Mat) := by
    ext r c
    simp only [Matrix.sum_apply, basisMat, Matrix.of_apply, Matrix.one_apply]
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc, show ∀ x : Fin n, ¬ (r = x ∧ c = x) from fun x hx => hrc (hx.1.trans hx.2.symm)]
  calc
    ∑ i : Fin n, ∫ s in Set.Ioi (0 : ℝ),
        (evals i * ((evals i + s)⁻¹ * (evals i + s)⁻¹)) • (U * basisMat i i * star U)
        = ∑ i : Fin n, (∫ s in Set.Ioi (0 : ℝ), evals i * ((evals i + s)⁻¹ * (evals i + s)⁻¹)) •
            (U * basisMat i i * star U) := by
          refine Finset.sum_congr rfl fun i _ => integral_smul_const _ _
    _ = ∑ i : Fin n, U * basisMat i i * star U := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_inv_sq_shifted (hW.eigenvalues_pos i), one_smul]
    _ = U * (∑ i : Fin n, basisMat i i) * star U := by
          simp only [Matrix.mul_sum, Matrix.sum_mul]
    _ = 1 := by rw [hsum_basis, Matrix.mul_one, hU_mul]

/-- Scale invariance of `Dlog`: `Dlog_{Z ρ}[Z V] = Dlog_ρ[V]` for `Z > 0`. -/
theorem dlogMatrix_scale {Z : ℝ} (hZ : 0 < Z) (ρ V : Mat) :
    dlogMatrix (Z • ρ) (Z • V) = dlogMatrix ρ V := by
  unfold dlogMatrix
  have hcongr : (fun s : ℝ => (Z • ρ + s • (1 : Mat))⁻¹ * (Z • V) * (Z • ρ + s • (1 : Mat))⁻¹) =
      fun s : ℝ => Z⁻¹ • ((ρ + (Z⁻¹ * s) • (1 : Mat))⁻¹ * V * (ρ + (Z⁻¹ * s) • (1 : Mat))⁻¹) := by
    funext s
    have hinv_eq : (Z • ρ + s • (1 : Mat))⁻¹ = Z⁻¹ • (ρ + (Z⁻¹ * s) • (1 : Mat))⁻¹ := by
      let M : Mat := ρ + (Z⁻¹ * s) • (1 : Mat)
      have hfac : Z • ρ + s • (1 : Mat) = Z • M := by
        dsimp [M]
        rw [smul_add, smul_smul, mul_inv_cancel_left₀ hZ.ne']
      rw [hfac]
      change (Z • M)⁻¹ = Z⁻¹ • M⁻¹
      by_cases hdet : IsUnit M.det
      · exact Matrix.inv_smul' M (Units.mk0 Z hZ.ne') hdet
      · have hM0 : M.det = 0 := by simpa [isUnit_iff_ne_zero] using hdet
        have hZM0 : (Z • M).det = 0 := by simp [hM0]
        simp [Matrix.inv_def, hM0, hZM0]
    rw [hinv_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul,
      mul_assoc Z⁻¹ Z⁻¹, mul_assoc, inv_mul_cancel₀ hZ.ne', mul_one]
  rw [hcongr, integral_smul]
  have hsub := integral_comp_mul_left_Ioi
    (fun u : ℝ => (ρ + u • (1 : Mat))⁻¹ * V * (ρ + u • (1 : Mat))⁻¹) 0 (inv_pos.mpr hZ)
  rw [mul_zero, inv_inv] at hsub
  rw [hsub, smul_smul, inv_mul_cancel₀ hZ.ne', one_smul]

/-- Symmetry of the BKM metric pairing `g_W(U, V) = g_W(V, U)` for `W.PosDef`. -/
theorem bkmMetric_symm {W : Mat} (hW : W.PosDef) (U V : Mat) :
    bkmMetric W U V = bkmMetric W V U := by
  let trMulLM (M : Mat) : Mat →ₗ[ℝ] ℝ :=
    { toFun := fun X => Matrix.trace (M * X)
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
  let trMulCLM (M : Mat) : Mat →L[ℝ] ℝ :=
    { toLinearMap := trMulLM M
      cont := LinearMap.continuous_of_finiteDimensional (trMulLM M) }
  have h1 : bkmMetric W U V =
      ∫ s in Set.Ioi (0 : ℝ), Matrix.trace (U * ((W + s • (1 : Mat))⁻¹ * V * (W + s • (1 : Mat))⁻¹)) := by
    unfold bkmMetric dlogMatrix
    exact (ContinuousLinearMap.integral_comp_comm (trMulCLM U) (dlogMatrix_integrableOn hW V)).symm
  have h2 : bkmMetric W V U =
      ∫ s in Set.Ioi (0 : ℝ), Matrix.trace (V * ((W + s • (1 : Mat))⁻¹ * U * (W + s • (1 : Mat))⁻¹)) := by
    unfold bkmMetric dlogMatrix
    exact (ContinuousLinearMap.integral_comp_comm (trMulCLM V) (dlogMatrix_integrableOn hW U)).symm
  rw [h1, h2]
  refine integral_congr_ae ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
  filter_upwards with s _
  let A : Mat := (W + s • (1 : Mat))⁻¹
  calc
    Matrix.trace (U * (A * V * A))
        = Matrix.trace ((U * A * V) * A) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (A * (U * A * V)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((A * U * A) * V) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (V * (A * U * A)) := Matrix.trace_mul_comm _ _

/-- Noncommutative BKM intensity–shape decomposition on `W = Z • ρ`:
`g_W(dZ • ρ + Z • dρ, dZ • ρ + Z • dρ) = dZ² / Z + Z * g_ρ(dρ, dρ)`. -/
theorem bkmMetric_intensity_shape_split
    {Z : ℝ} (hZ : 0 < Z) (dZ : ℝ) {ρ dρ : Mat}
    (hρ : ρ.PosDef) (htr_ρ : Matrix.trace ρ = 1)
    (htr_dρ : Matrix.trace dρ = 0) :
    bkmMetric (Z • ρ) (dZ • ρ + Z • dρ) (dZ • ρ + Z • dρ) =
      dZ ^ 2 / Z + Z * bkmMetric ρ dρ dρ := by
  have hZρ : (Z • ρ).PosDef := hρ.smul hZ
  have hdlog_vec : dlogMatrix (Z • ρ) (dZ • ρ + Z • dρ) =
      (dZ / Z) • (1 : Mat) + dlogMatrix ρ dρ := by
    rw [dlogMatrix_add hZρ]
    have h1 : dlogMatrix (Z • ρ) (dZ • ρ) = (dZ / Z) • (1 : Mat) := by
      have hsm : dZ • ρ = (dZ / Z) • (Z • ρ) := by
        rw [smul_smul, div_mul_cancel₀ dZ hZ.ne']
      rw [hsm, dlogMatrix_smul, dlogMatrix_self hZρ]
    have h2 : dlogMatrix (Z • ρ) (Z • dρ) = dlogMatrix ρ dρ :=
      dlogMatrix_scale hZ ρ dρ
    rw [h1, h2]
  have hcross : Matrix.trace (ρ * dlogMatrix ρ dρ) = 0 := by
    change bkmMetric ρ ρ dρ = 0
    rw [bkmMetric_symm hρ]
    unfold bkmMetric
    rw [dlogMatrix_self hρ, Matrix.mul_one, htr_dρ]
  unfold bkmMetric
  simp only [hdlog_vec, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    smul_eq_mul, htr_ρ, htr_dρ, hcross]
  have hZ0 : Z ≠ 0 := hZ.ne'
  field_simp [hZ0]
  noncomm_ring

end NoncommutativeBKMIntensityShape

end InfoGeometry.Thermo.BrockettSpectralContractionAndIntensityShape

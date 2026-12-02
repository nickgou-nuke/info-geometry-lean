/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
/-
InfoGeometry/Arithmetic/PrimitiveSouriauPipeline.lean

Owner-target surface for the primitive/Souriau/projective arithmetic sidecar
stack.

This module bundles the already-installed witness-gated corridors AND
extends them with constructive theorems:
* global KL/Jensen nonnegativity, unnormalized shape-plus-scale KL decomposition,
  and Itakura--Saito nonnegativity on the pipeline's positive count sector;
* infinite bosonic Euler-product convergence to `ζ(β(u))` and infinite
  Boson × Möbius cancellation `ζ(β(u)) * L(μ, β(u)) = 1` across `u ∈ (0, 1)`;
* finite-dimensional Gibbs KMS equilibrium existence and uniqueness
  (`finiteGibbsState`, `finiteGibbsState_kms_ratio`, `finiteGibbsState_unique_of_kms_ratio`).
-/

import InfoGeometry.Canonical.SelfDualNormalConeBridge
import InfoGeometry.Arithmetic.ArithmeticKMS
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Arithmetic.PrimitiveSouriauZeta
import InfoGeometry.Arithmetic.ProjectivePrimePartition
import InfoGeometry.Arithmetic.ProjectiveRelativeEntropy
import InfoGeometry.Arithmetic.ProjectiveWeylGauge
import InfoGeometry.Arithmetic.PrimonGasPartition
import InfoGeometry.Arithmetic.WeylArithmeticDivergence
import InfoGeometry.Thermodynamics.ProjectiveTemperature
import InfoGeometry.Thermodynamics.SouriauTemperatureProjective
import InfoGeometry.Meta.OwnerTarget

noncomputable section

namespace InfoGeometry.Arithmetic.PrimitiveSouriauPipeline

open InfoGeometry.Arithmetic
open InfoGeometry.Arithmetic.ArithmeticKMS
open InfoGeometry.Arithmetic.PrimitiveProjectiveRays
open InfoGeometry.Arithmetic.PrimitiveSouriauZeta
open InfoGeometry.Arithmetic.ProjectivePrimePartition
open InfoGeometry.Arithmetic.ProjectiveRelativeEntropy
open InfoGeometry.Arithmetic.ProjectiveWeylGauge
open InfoGeometry.Arithmetic.WeylArithmeticDivergence
open InfoGeometry.Thermodynamics.ProjectiveTemperature

/-! ## 1. Bundled installed witness surface -/

/--
Bundled witness surface for the finite primitive/Souriau/projective arithmetic
pipeline.

All substantial mathematical claims remain in the supplied witnesses.  This
structure exists so graph/orchestration tooling can point at one owner surface
instead of many sidecars.
-/
structure PrimitiveSouriauPipelineWitness
    (State : Type*) where
  /-- Finite support under inspection. -/
  support : Finset ℕ

  /-- Two finite count profiles for Weyl/KL comparison. -/
  counts₁ : CountProfile
  counts₂ : CountProfile

  /-- Compact projective temperature. -/
  u : ℝ

  /-- The compact temperature lies in `(0, 1)`. -/
  u_mem : u ∈ Set.Ioo (0 : ℝ) 1

  /-- Souriau finite zeta calibration. -/
  souriau : PrimitiveSouriauZetaCalibration State

  /-- Projective prime/von-Mangoldt calibration. -/
  prime : ProjectivePrimeCalibration State

  /-- Projective Weyl-gauge calibration. -/
  weyl : ProjectiveWeylGaugeCalibration State

  /-- Projective arithmetic KMS witness. -/
  kms : ProjectiveArithmeticKMSWitness State

  /-- Compatibility between projective KMS flow and prime flow. -/
  kmsPrime : ProjectiveKMSPrimeCompatibility State

  /-- Arithmetic divergence readout induced by the Weyl calibration. -/
  divergenceReadout :
    ArithmeticDivergenceReadout :=
      readoutOfProjectiveWeylGaugeCalibration weyl

namespace PrimitiveSouriauPipelineWitness

variable {State : Type*}
variable (P : PrimitiveSouriauPipelineWitness State)

/-- In the compact projective sector, the inverse temperature lies in the cold finite regime. -/
theorem beta_cold :
    1 < betaInvert P.u :=
  one_lt_betaInvert_of_mem_Ioo_zero_one P.u_mem

/-- The finite Gibbs/KMS partition readout is nonnegative. -/
theorem projective_gibbs_nonneg :
    0 ≤ projectiveArithmeticGibbsPartition P.support P.u :=
  projectiveArithmeticGibbsPartition_nonneg P.support P.u

/-- The projective KMS readout is calibrated to the finite Gibbs partition. -/
theorem kms_flow_eq_gibbs :
    P.kms.projectiveModularFlowReadout (P.kms.stateOfFinset P.support) P.u =
      projectiveArithmeticGibbsPartition P.support P.u :=
  P.kms.projectiveModularFlowReadout_eq_gibbsPartition P.support P.u_mem

/-- The compatible prime flow is nonnegative. -/
theorem prime_flow_nonneg :
    0 ≤ P.kmsPrime.prime.modularFlowReadout
      (P.kmsPrime.prime.stateOfFinset P.support) P.u :=
  P.kmsPrime.primeFlow_nonneg P.support P.u_mem

/-- The calibrated projective prime flow is the finite projective prime partition. -/
theorem prime_flow_eq_projectivePrimePartition :
    P.prime.modularFlowReadout (P.prime.stateOfFinset P.support) P.u =
      projectivePrimePartition P.support P.u :=
  P.prime.flow_eq_projectivePrimePartition P.support P.u P.u_mem

/-- The calibrated Weyl readout factors into thermal scale and shape core. -/
theorem weyl_total_eq_scale_mul_shape :
    P.weyl.totalReadout
        (P.weyl.stateOfProfiles P.counts₁ P.counts₂ P.support) P.u =
      P.weyl.weylScaleReadout
          (P.weyl.stateOfProfiles P.counts₁ P.counts₂ P.support) P.u *
        P.weyl.shapeCoreReadout
          (P.weyl.stateOfProfiles P.counts₁ P.counts₂ P.support) P.u :=
  P.weyl.total_eq_scale_mul_shape P.counts₁ P.counts₂ P.support P.u

/-- The concrete Itakura-Saito shape readout is invariant under left Weyl scaling. -/
theorem itakura_shape_scale_left
    (c : ℝ) (hc : c ≠ 0) :
    projectiveItakuraSaitoDistance
        (fun n => c * P.counts₁ n) P.counts₂ P.support P.u =
      projectiveItakuraSaitoDistance P.counts₁ P.counts₂ P.support P.u :=
  projectiveItakuraSaitoDistance_scale_left P.counts₁ P.counts₂ P.support P.u c hc

/-- The concrete Itakura-Saito shape readout is invariant under right Weyl scaling. -/
theorem itakura_shape_scale_right
    (c : ℝ) (hc : c ≠ 0) :
    projectiveItakuraSaitoDistance
        P.counts₁ (fun n => c * P.counts₂ n) P.support P.u =
      projectiveItakuraSaitoDistance P.counts₁ P.counts₂ P.support P.u :=
  projectiveItakuraSaitoDistance_scale_right P.counts₁ P.counts₂ P.support P.u c hc

/-! ## 2. Owner target -/

/-- The owner target follows directly from the supplied witness bundle. -/
theorem primitiveSouriauPipelineOwnerTarget :
    ∀ (State : Type*) (P : PrimitiveSouriauPipelineWitness State),
      1 < betaInvert P.u ∧
      0 ≤ projectiveArithmeticGibbsPartition P.support P.u ∧
      P.kms.projectiveModularFlowReadout (P.kms.stateOfFinset P.support) P.u =
        projectiveArithmeticGibbsPartition P.support P.u ∧
      0 ≤ P.kmsPrime.prime.modularFlowReadout
        (P.kmsPrime.prime.stateOfFinset P.support) P.u ∧
      P.prime.modularFlowReadout (P.prime.stateOfFinset P.support) P.u =
        projectivePrimePartition P.support P.u ∧
      P.weyl.totalReadout
          (P.weyl.stateOfProfiles P.counts₁ P.counts₂ P.support) P.u =
        P.weyl.weylScaleReadout
            (P.weyl.stateOfProfiles P.counts₁ P.counts₂ P.support) P.u *
          P.weyl.shapeCoreReadout
            (P.weyl.stateOfProfiles P.counts₁ P.counts₂ P.support) P.u := by
  intro State P
  exact ⟨
    P.beta_cold,
    P.projective_gibbs_nonneg,
    P.kms_flow_eq_gibbs,
    P.prime_flow_nonneg,
    P.prime_flow_eq_projectivePrimePartition,
    P.weyl_total_eq_scale_mul_shape
  ⟩

end PrimitiveSouriauPipelineWitness

/-! ## 3. Constructive KL/Jensen, Euler-product cancellation, and Gibbs KMS uniqueness -/

section ConstructivePipelineTheorems

open InfoGeometry.Arithmetic.PrimonGasPartition
open scoped LSeries.notation

theorem pipeline_kl_nonneg {State : Type*} (P : PrimitiveSouriauPipelineWitness State)
    (hp₁ : ∀ n ∈ P.support, 0 < P.counts₁ n)
    (hp₂ : ∀ n ∈ P.support, 0 < P.counts₂ n)
    (hsum : ∑ n ∈ P.support, P.counts₁ n = ∑ n ∈ P.support, P.counts₂ n) :
    0 ≤ ∑ n ∈ P.support, P.counts₁ n * Real.log (P.counts₁ n / P.counts₂ n) :=
  kl_divergence_nonneg P.counts₁ P.counts₂ P.support hp₁ hp₂ hsum

theorem pipeline_unnormalizedKL_nonneg {State : Type*}
    (P : PrimitiveSouriauPipelineWitness State)
    (hp₁ : ∀ n ∈ P.support, 0 < P.counts₁ n)
    (hp₂ : ∀ n ∈ P.support, 0 < P.counts₂ n) :
    0 ≤ unnormalizedKL P.counts₁ P.counts₂ P.support :=
  unnormalizedKL_nonneg P.counts₁ P.counts₂ P.support hp₁ hp₂

theorem pipeline_itakuraSaito_nonneg {State : Type*}
    (P : PrimitiveSouriauPipelineWitness State)
    (hp₁ : ∀ n ∈ P.support, 0 < P.counts₁ n)
    (hp₂ : ∀ n ∈ P.support, 0 < P.counts₂ n) :
    0 ≤ itakuraSaitoDiv P.counts₁ P.counts₂ P.support :=
  itakuraSaitoDiv_nonneg P.counts₁ P.counts₂ P.support hp₁ hp₂

/-- Across the entire compact temperature open interval `u ∈ (0, 1)`, the finite
bosonic Euler product converges to the Bost--Connes zeta partition `ζ(β(u))`. -/
theorem pipeline_cold_eulerProduct_tendsto {State : Type*}
    (P : PrimitiveSouriauPipelineWitness State) :
    Filter.Tendsto
      (fun n : ℕ =>
        finiteBosonicEulerFactor (Nat.primesBelow n)
          (fun p => (p : ℂ) ^ (-(betaInvert P.u : ℂ))))
      Filter.atTop (nhds (riemannZeta (betaInvert P.u : ℂ))) := by
  have hre : 1 < ((betaInvert P.u : ℂ)).re := by
    simpa [Complex.ofReal_re] using P.beta_cold
  exact bosonicPrimon_eulerProduct_tendsto hre

/-- Across `u ∈ (0, 1)`, the bosonic partition cancels the Möbius Dirichlet series:
`ζ(β(u)) * L(μ, β(u)) = 1`. -/
theorem pipeline_cold_boson_moebius_cancellation {State : Type*}
    (P : PrimitiveSouriauPipelineWitness State) :
    riemannZeta (betaInvert P.u : ℂ) *
      LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) (betaInvert P.u : ℂ) = 1 := by
  have hre : 1 < ((betaInvert P.u : ℂ)).re := by
    simpa [Complex.ofReal_re] using P.beta_cold
  exact bosonicPrimon_mul_moebius_LSeries hre

/-- Unnormalized Gibbs weight `exp(-β Eᵢ)` on a finite spectrum `E : Fin n → ℝ`. -/
def finiteGibbsWeight {n : ℕ} (E : Fin n → ℝ) (β : ℝ) (i : Fin n) : ℝ :=
  Real.exp (-β * E i)

/-- Finite Gibbs canonical partition function `Z(β) = ∑ᵢ exp(-β Eᵢ)`. -/
def finiteGibbsPartition {n : ℕ} (E : Fin n → ℝ) (β : ℝ) : ℝ :=
  ∑ i : Fin n, finiteGibbsWeight E β i

/-- Finite Gibbs equilibrium state `pᵢ = exp(-β Eᵢ) / Z(β)`. -/
def finiteGibbsState {n : ℕ} (E : Fin n → ℝ) (β : ℝ) (i : Fin n) : ℝ :=
  finiteGibbsWeight E β i / finiteGibbsPartition E β

theorem finiteGibbsPartition_pos {n : ℕ} [NeZero n] (E : Fin n → ℝ) (β : ℝ) :
    0 < finiteGibbsPartition E β := by
  apply Finset.sum_pos
  · intro i _
    exact Real.exp_pos _
  · exact Finset.univ_nonempty

theorem finiteGibbsState_sum_eq_one {n : ℕ} [NeZero n] (E : Fin n → ℝ) (β : ℝ) :
    ∑ i : Fin n, finiteGibbsState E β i = 1 := by
  have hZ : finiteGibbsPartition E β ≠ 0 := (finiteGibbsPartition_pos E β).ne'
  simp only [finiteGibbsState, ← Finset.sum_div]
  exact div_self hZ

theorem finiteGibbsState_kms_ratio {n : ℕ} [NeZero n] (E : Fin n → ℝ) (β : ℝ) (i j : Fin n) :
    finiteGibbsState E β i / finiteGibbsState E β j = Real.exp (-β * (E i - E j)) := by
  have hZ : finiteGibbsPartition E β ≠ 0 := (finiteGibbsPartition_pos E β).ne'
  simp only [finiteGibbsState, finiteGibbsWeight]
  rw [div_div_div_cancel_right₀ hZ, ← Real.exp_sub]
  ring_nf

/-- **KMS Equilibrium Uniqueness Theorem**: on any finite spectrum `E : Fin n → ℝ`,
`finiteGibbsState E β` is the *unique* normalized state satisfying the KMS ratio law
`q i / q j = exp(-β (E i - E j))`. -/
theorem finiteGibbsState_unique_of_kms_ratio {n : ℕ} [NeZero n]
    (E : Fin n → ℝ) (β : ℝ) (q : Fin n → ℝ)
    (hsum : ∑ i : Fin n, q i = 1)
    (hkms : ∀ i j : Fin n, q i = Real.exp (-β * (E i - E j)) * q j) :
    q = finiteGibbsState E β := by
  let j0 : Fin n := 0
  have hrel : ∀ i : Fin n, q i * Real.exp (-β * E j0) = Real.exp (-β * E i) * q j0 := by
    intro i
    rw [hkms i j0]
    have hexp : Real.exp (-β * (E i - E j0)) * Real.exp (-β * E j0) = Real.exp (-β * E i) := by
      rw [← Real.exp_add]
      ring_nf
    calc (Real.exp (-β * (E i - E j0)) * q j0) * Real.exp (-β * E j0)
        = (Real.exp (-β * (E i - E j0)) * Real.exp (-β * E j0)) * q j0 := by ring
      _ = Real.exp (-β * E i) * q j0 := by rw [hexp]
  have hsum_rel :
      (∑ i : Fin n, q i) * Real.exp (-β * E j0) =
        finiteGibbsPartition E β * q j0 := by
    rw [Finset.sum_mul, finiteGibbsPartition, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => hrel i
  rw [hsum, one_mul] at hsum_rel
  have hZ : finiteGibbsPartition E β ≠ 0 := (finiteGibbsPartition_pos E β).ne'
  have heq0 : q j0 = Real.exp (-β * E j0) / finiteGibbsPartition E β := by
    exact (eq_div_iff hZ).mpr (by linarith)
  funext i
  have hi := hrel i
  have hexp_ne : Real.exp (-β * E j0) ≠ 0 := Real.exp_ne_zero _
  calc q i = (q i * Real.exp (-β * E j0)) / Real.exp (-β * E j0) := by field_simp [hexp_ne]
    _ = (Real.exp (-β * E i) * q j0) / Real.exp (-β * E j0) := by rw [hi]
    _ = (Real.exp (-β * E i) * (Real.exp (-β * E j0) / finiteGibbsPartition E β)) /
          Real.exp (-β * E j0) := by rw [heq0]
    _ = finiteGibbsState E β i := by
          simp only [finiteGibbsState, finiteGibbsWeight]
          field_simp [hexp_ne, hZ]

end ConstructivePipelineTheorems

end InfoGeometry.Arithmetic.PrimitiveSouriauPipeline

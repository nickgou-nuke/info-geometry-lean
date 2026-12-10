/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ThermofieldDoubleStateBridge
import InfoGeometry.Geometry.NewmanPenroseSpinBoost
import InfoGeometry.Thermodynamics.UnruhTemperature
import InfoGeometry.Dynamics.BisognanoWichmann
import InfoGeometry.Dynamics.KanDecomposition
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Unruh scale, thermofield odds, and Newman--Penrose spin boost

This bridge identifies the two-level thermofield excitation odds with the
positive null-ray multiplier of the existing Newman--Penrose spin-boost. At
the Unruh inverse temperature, its rapidity parameter is one real `2π`
period, whose finite imaginary-time continuation is owned by
`Dynamics.BisognanoWichmann`.

The result is a parameter and scale identity. It does not identify a full
thermofield state with a modular-flow representation or prove the analytic
Bisognano--Wichmann theorem for a local algebra.
-/

namespace InfoGeometry.Canonical.ThermofieldUnruhSpinBoostBridge

open InfoGeometry.Canonical.ThermofieldDoubleStateBridge
open InfoGeometry.Thermodynamics.UnruhTemperature
open InfoGeometry.Geometry.NewmanPenrose
open InfoGeometry.Dynamics.BisognanoWichmann
open InfoGeometry.Dynamics.KanDecomposition

/-- The two-level energy function used by the finite fermionic TFD owner. -/
def twoLevelEnergy (ω : ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then 0 else ω

/-- A positive spin-boost parameter whose null-ray scale is the thermal odds
`exp(-β ω)`. -/
noncomputable def thermalSpinBoostParameter (β ω : ℝ) : ℂˣ :=
  Units.mk0 ((Real.exp (-(β * ω) / 2) : ℝ) : ℂ) (by
    exact_mod_cast (ne_of_gt (Real.exp_pos (-(β * ω) / 2))))

private lemma twoLevel_partitionFunction (β ω : ℝ) :
    partitionFunction β (twoLevelEnergy ω) = 1 + Real.exp (-(β * ω)) := by
  unfold partitionFunction twoLevelEnergy
  simp [Fin.sum_univ_two]

private lemma tfd_ground_probability (β ω : ℝ) :
    (tfdAmplitude β (twoLevelEnergy ω) 0 0) ^ 2 =
      1 / (1 + Real.exp (-(β * ω))) := by
  have hZ : partitionFunction β (twoLevelEnergy ω) =
      1 + Real.exp (-(β * ω)) := twoLevel_partitionFunction β ω
  have hpos : 0 < 1 + Real.exp (-(β * ω)) := by positivity
  simp only [tfdAmplitude, twoLevelEnergy, ↓reduceIte, mul_zero, zero_div, Real.exp_zero]
  rw [hZ, div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos)]

private lemma tfd_excited_probability (β ω : ℝ) :
    (tfdAmplitude β (twoLevelEnergy ω) 1 1) ^ 2 =
      Real.exp (-(β * ω)) / (1 + Real.exp (-(β * ω))) := by
  have hZ : partitionFunction β (twoLevelEnergy ω) =
      1 + Real.exp (-(β * ω)) := twoLevel_partitionFunction β ω
  have hpos : 0 < 1 + Real.exp (-(β * ω)) := by positivity
  simp only [tfdAmplitude, twoLevelEnergy, Fin.isValue, one_ne_zero, ↓reduceIte]
  rw [hZ]
  rw [div_pow]
  have harg : -β * ω / 2 = -(β * ω) / 2 := by ring
  rw [harg]
  have hexp : (Real.exp (-(β * ω) / 2)) ^ 2 = Real.exp (-(β * ω)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hexp, Real.sq_sqrt (le_of_lt hpos)]

/-- The ratio of excited to ground TFD probabilities is exactly the
Newman--Penrose spin-boost scale on the forward null ray. -/
theorem tfd_excitation_odds_eq_spinBoost_scale (β ω : ℝ) :
    let z := thermalSpinBoostParameter β ω
    let p₀ := (tfdAmplitude β (twoLevelEnergy ω) 0 0) ^ 2
    let p₁ := (tfdAmplitude β (twoLevelEnergy ω) 1 1) ^ 2
    p₁ / p₀ = Complex.normSq (z : ℂ) ∧
    spinBoost z ell = (↑(p₁ / p₀) : ℂ) • ell := by
  let z := thermalSpinBoostParameter β ω
  let p₀ := (tfdAmplitude β (twoLevelEnergy ω) 0 0) ^ 2
  let p₁ := (tfdAmplitude β (twoLevelEnergy ω) 1 1) ^ 2
  have hden : 1 + Real.exp (-(β * ω)) ≠ 0 := by positivity
  have hOdds : p₁ / p₀ = Real.exp (-(β * ω)) := by
    change (tfdAmplitude β (twoLevelEnergy ω) 1 1) ^ 2 /
        (tfdAmplitude β (twoLevelEnergy ω) 0 0) ^ 2 = _
    rw [tfd_excited_probability, tfd_ground_probability]
    field_simp [hden]
  have hNormSq : Complex.normSq (z : ℂ) = Real.exp (-(β * ω)) := by
    change Complex.normSq ((Real.exp (-(β * ω) / 2) : ℝ) : ℂ) = _
    rw [Complex.normSq_ofReal]
    rw [← Real.exp_add]
    congr 1
    ring
  refine ⟨hOdds.trans hNormSq.symm, ?_⟩
  rw [spinBoost_ell, spinBoost_boost_eq_normSq]
  exact congrArg (fun r : ℝ => (r : ℂ) • ell) (hNormSq.trans hOdds.symm)

/-- At the Unruh inverse temperature `β = 2π/a`, the thermofield odds are the
null-ray scale of the corresponding spin boost, and the real rapidity over
that inverse-temperature interval is `2π`. The last conjunct is the existing
finite Bisognano--Wichmann imaginary-period theorem. -/
theorem unruh_tfd_spinBoost_bisognano_wichmann (obs : RindlerObserver) (ω : ℝ) :
    inverseTemperature obs = (2 * Real.pi) / obs.a ∧
    rapidity obs (inverseTemperature obs) = 2 * Real.pi ∧
    bwRapidity 1 = Complex.I * (rapidity obs (inverseTemperature obs) : ℂ) ∧
    (let z := thermalSpinBoostParameter (inverseTemperature obs) ω
     let p₀ := (tfdAmplitude (inverseTemperature obs) (twoLevelEnergy ω) 0 0) ^ 2
     let p₁ := (tfdAmplitude (inverseTemperature obs) (twoLevelEnergy ω) 1 1) ^ 2
     p₁ / p₀ = Complex.normSq (z : ℂ) ∧
       spinBoost z ell = (↑(p₁ / p₀) : ℂ) • ell) ∧
    componentA (bwRapidity 1) = 1 := by
  have hrap : rapidity obs (inverseTemperature obs) = 2 * Real.pi := by
    rw [rapidity, inverseTemperature_eq]
    have ha : obs.a ≠ 0 := ne_of_gt obs.ha
    field_simp [ha]
  refine ⟨inverseTemperature_eq obs, hrap, ?_, ?_, bisognano_wichmann_period_one⟩
  · rw [hrap]
    simp [bwRapidity, mul_comm]
  · exact tfd_excitation_odds_eq_spinBoost_scale (inverseTemperature obs) ω

end InfoGeometry.Canonical.ThermofieldUnruhSpinBoostBridge

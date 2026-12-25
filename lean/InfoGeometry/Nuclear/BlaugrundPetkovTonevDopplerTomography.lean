/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InfoGeometry.Nuclear.BlaugrundPetkovTonevDopplerTomography

open MeasureTheory intervalIntegral

/-!
# Blaugrund–Petkov–Tonev Time-Resolved 4D Doppler Tomography Bridge

Formalizes the analytic continuous-slowing-down (CSDA) clock mapping
converting a $\gamma_1\text{--}\gamma_2$ joint recoil velocity cloud $f(v_1, v_2)$
into an elapsed decay-time distribution $P(\Delta t)$ via the Blaugrund integral
$\Delta t(v_1, v_2) = \int_{v_2}^{v_1} \frac{M}{S(v)}\,dv$.
-/

section BlaugrundClock

/--
Blaugrund continuous-slowing-down elapsed time between emission speeds `v₁` and `v₂`
for recoil mass `M` and total stopping power `S = S_e + S_n`.
-/
noncomputable def blaugrundTime (M : ℝ) (S : ℝ → ℝ) (v₁ v₂ : ℝ) : ℝ :=
  ∫ v in v₂..v₁, M / S v

theorem blaugrund_time_self (M : ℝ) (S : ℝ → ℝ) (v : ℝ) :
    blaugrundTime M S v v = 0 := by
  unfold blaugrundTime
  exact integral_same

theorem blaugrund_time_antisymm (M : ℝ) (S : ℝ → ℝ) (v₁ v₂ : ℝ) :
    blaugrundTime M S v₂ v₁ = -blaugrundTime M S v₁ v₂ := by
  unfold blaugrundTime
  exact integral_symm v₂ v₁

/--
Chasles / 1-cocycle time additivity across three sequential velocity stages
`v₃ → v₂ → v₁`.
-/
theorem blaugrund_time_additivity
    {M v₁ v₂ v₃ : ℝ} {S : ℝ → ℝ}
    (h₃₂ : IntervalIntegrable (fun v => M / S v) volume v₃ v₂)
    (h₂₁ : IntervalIntegrable (fun v => M / S v) volume v₂ v₁) :
    blaugrundTime M S v₁ v₃ = blaugrundTime M S v₁ v₂ + blaugrundTime M S v₂ v₃ := by
  unfold blaugrundTime
  rw [add_comm]
  exact (integral_add_adjacent_intervals h₃₂ h₂₁).symm

theorem blaugrund_time_nonneg
    {M v₁ v₂ : ℝ} {S : ℝ → ℝ}
    (hM : 0 ≤ M) (hv : v₂ ≤ v₁) (hS : ∀ v ∈ Set.Icc v₂ v₁, 0 ≤ S v) :
    0 ≤ blaugrundTime M S v₁ v₂ := by
  unfold blaugrundTime
  exact integral_nonneg hv (fun v hvI => div_nonneg hM (hS v hvI))

end BlaugrundClock

section LindhardDSAMAndDecay

/--
Exact logarithmic stopping-time law under Lindhard velocity-proportional
electronic stopping `S(v) = (M / τ_s) * v`.
-/
theorem blaugrund_lindhard_exact_log
    {M τ_s v₁ v₂ : ℝ} (hM : M ≠ 0) (hτ : τ_s ≠ 0) (hv₂ : 0 < v₂) (hv₁ : 0 < v₁) :
    blaugrundTime M (fun v => (M / τ_s) * v) v₁ v₂ = τ_s * Real.log (v₁ / v₂) := by
  unfold blaugrundTime
  have hfun : (fun v : ℝ => M / ((M / τ_s) * v)) = fun v : ℝ => τ_s * v⁻¹ := by
    ext v
    by_cases hv : v = 0
    · simp [hv]
    · field_simp [hM, hτ, hv]
  rw [hfun, intervalIntegral.integral_const_mul, integral_inv_of_pos hv₂ hv₁]

/--
Exact clock recovery along the Lindhard exponential slowing-down trajectory
`v(t) = v₀ * exp (-t / τ_s)`.
-/
theorem blaugrund_exponential_velocity_clock
    {M v₀ τ_s t₁ t₂ : ℝ} (hM : M ≠ 0) (hv₀ : 0 < v₀) (hτ : τ_s ≠ 0) :
    blaugrundTime M (fun v => (M / τ_s) * v)
      (v₀ * Real.exp (-t₁ / τ_s)) (v₀ * Real.exp (-t₂ / τ_s)) = t₂ - t₁ := by
  have hv₁ : 0 < v₀ * Real.exp (-t₁ / τ_s) := mul_pos hv₀ (Real.exp_pos _)
  have hv₂ : 0 < v₀ * Real.exp (-t₂ / τ_s) := mul_pos hv₀ (Real.exp_pos _)
  rw [blaugrund_lindhard_exact_log hM hτ hv₂ hv₁]
  have hdiv : (v₀ * Real.exp (-t₁ / τ_s)) / (v₀ * Real.exp (-t₂ / τ_s)) =
      Real.exp ((t₂ - t₁) / τ_s) := by
    rw [mul_div_mul_left _ _ hv₀.ne', ← Real.exp_sub]
    congr 1
    field_simp
    ring
  rw [hdiv, Real.log_exp]
  field_simp

/--
Exact DSAM attenuation factor `F(τ) = τ_s / (τ + τ_s) ∈ (0, 1)` under exponential
stopping `v(t) = v₀ exp(-t / τ_s)` and exponential nuclear decay `exp(-t / τ) / τ`.
-/
theorem dsam_attenuation_factor_identity
    {τ τ_s : ℝ} (hτ : 0 < τ) (hτs : 0 < τ_s) :
    (1 / τ) / (1 / τ + 1 / τ_s) = τ_s / (τ + τ_s) ∧
      0 < τ_s / (τ + τ_s) ∧ τ_s / (τ + τ_s) < 1 := by
  refine ⟨?_, div_pos hτs (add_pos hτ hτs), ?_⟩
  · field_simp
    ring
  · rw [div_lt_one (add_pos hτ hτs)]
    linarith

noncomputable def gammaGammaDecayDensity (τ Δt : ℝ) : ℝ :=
  (1 / τ) * Real.exp (-Δt / τ)

/--
Model-independent lifetime extraction from two bins of the reconstructed
$\gamma_1\text{--}\gamma_2$ elapsed-time curve $P(\Delta t)$.
-/
theorem gamma_gamma_decay_log_ratio_lifetime
    {τ Δt₁ Δt₂ : ℝ} (hτ : 0 < τ) :
    Real.log (gammaGammaDecayDensity τ Δt₁ / gammaGammaDecayDensity τ Δt₂) =
      -(Δt₁ - Δt₂) / τ := by
  unfold gammaGammaDecayDensity
  have htau0 : (1 / τ : ℝ) ≠ 0 := one_div_ne_zero hτ.ne'
  rw [mul_div_mul_left _ _ htau0, ← Real.exp_sub, Real.log_exp]
  field_simp
  ring

theorem gamma_gamma_lifetime_from_log_ratio
    {τ Δt₁ Δt₂ : ℝ} (hτ : 0 < τ) (hne : Δt₁ ≠ Δt₂) :
    τ = -(Δt₁ - Δt₂) /
      Real.log (gammaGammaDecayDensity τ Δt₁ / gammaGammaDecayDensity τ Δt₂) := by
  rw [gamma_gamma_decay_log_ratio_lifetime hτ]
  have hdiff : -(Δt₁ - Δt₂) ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr hne)
  field_simp [hdiff, hτ.ne']

end LindhardDSAMAndDecay

end InfoGeometry.Nuclear.BlaugrundPetkovTonevDopplerTomography

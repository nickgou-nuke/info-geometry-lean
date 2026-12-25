/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Nuclear.BlaugrundPetkovTonevDopplerTomography
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blaugrund Scattering, Bateman–DDCM Identities, Improper DSAM Integrals, & Causal Pushforward

Complements `BlaugrundPetkovTonevDopplerTomography` with the strictly non-overlapping theorems
required for time-resolved 4D γ₁–γ₂ Doppler tomography:

1. **Blaugrund (1966) Mean-Cosine Scattering Attenuation (`BlaugrundScatteringFactor`)**:
   `⟨cos φ⟩(v) = exp(-Γ(v))` (`Nucl. Phys. 88, 501 (1966)`), `(0, 1]` bounds, multiplicative
   path cocycle, and projected-velocity bound `v * ⟨cos φ⟩(v) ≤ v`.
2. **Petkov–Yavahchova–Tonev–Goutev–Dewald (2013) DDCM & Two-Level Bateman Cascade (`PetkovTonevDDCM`)**:
   algebraic DDCM formulas `1 / λ = n / (F - n')` and `-n / n'` (`NIM A 711, 96–100 (2013)`),
   the two-level Bateman population ODE `batemanPop_hasDerivAt`, and memoryless feeder
   cancellation in gated `γ₁–γ₂` coincidences.
3. **Integral DDCM & Stopping-Power Scaling (`IntegralDDCMAndScaling`)**:
   interval-integral DDCM ratio `τ = (∫ P) / (P(t_a) - P(t_b))`, integrated Bateman balance,
   and exact `blaugrundTime` scaling law under `S ↦ c * S` (`NIM A 915, 40 (2019)`).
4. **Improper-Integral DSAM & Bateman Feeding Bias (`ImproperIntegralDSAMAndBateman`)**:
   `MeasureTheory.integral_Ioi` proofs of `F(τ) = α / (α + τ)` and the ungated Bateman mean
   decay time `1/λ₁ + 1/λ₂`, demonstrating the `τ₁` feeding bias eliminated by 4D gating.
5. **Causal Slowing-Down Cone & Pushforward Time-Domain Mass Conservation (`CausalSlowingPushforward`)**:
   nonnegativity and total-mass conservation of pushing `f(v₁, v₂)` (`v₂ ≤ v₁`) onto `P(Δt)`.
-/

noncomputable section
set_option autoImplicit false

namespace InfoGeometry.Nuclear.BlaugrundDDCMTimeResolvedTomography

open InfoGeometry.Nuclear.BlaugrundPetkovTonevDopplerTomography
open scoped BigOperators

section BlaugrundScatteringFactor

/-- Blaugrund (1966) mean-cosine angular-straggling attenuation factor `⟨cos φ⟩(v) = exp (-Γ(v))`. -/
def blaugrundMeanCos (Γ : ℝ → ℝ) (v : ℝ) : ℝ :=
  Real.exp (-(Γ v))

theorem blaugrundMeanCos_pos (Γ : ℝ → ℝ) (v : ℝ) :
    0 < blaugrundMeanCos Γ v :=
  Real.exp_pos _

theorem blaugrundMeanCos_le_one {Γ : ℝ → ℝ} {v : ℝ} (hΓ : 0 ≤ Γ v) :
    blaugrundMeanCos Γ v ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr hΓ)

theorem blaugrundMeanCos_multiplicative_cocycle (Γ₁ Γ₂ : ℝ → ℝ) (v : ℝ) :
    blaugrundMeanCos Γ₁ v * blaugrundMeanCos Γ₂ v = Real.exp (-(Γ₁ v + Γ₂ v)) := by
  unfold blaugrundMeanCos
  rw [← Real.exp_add]
  congr 1
  ring

/-- Effective beam-axis projected velocity `v_eff(v) = v * ⟨cos φ⟩(v)`. -/
def blaugrundProjectedVelocity (Γ : ℝ → ℝ) (v : ℝ) : ℝ :=
  v * blaugrundMeanCos Γ v

theorem blaugrundProjectedVelocity_le {Γ : ℝ → ℝ} {v : ℝ} (hv : 0 ≤ v) (hΓ : 0 ≤ Γ v) :
    blaugrundProjectedVelocity Γ v ≤ v :=
  mul_le_of_le_one_right hv (blaugrundMeanCos_le_one hΓ)

end BlaugrundScatteringFactor

section PetkovTonevDDCM

/-- General DDCM master identity: from the Bateman balance `n' = F - λ * n`,
the mean lifetime `τ = 1 / λ` satisfies `τ = n / (F - n')`. -/
theorem ddcm_tau_eq_ratio {n F n' lam : ℝ}
    (hlam : lam ≠ 0) (hn : n ≠ 0) (hbal : n' = F - lam * n) :
    1 / lam = n / (F - n') := by
  have hden : F - n' = lam * n := by rw [hbal]; ring
  rw [hden]
  field_simp [hlam, hn]

/-- Gate-from-above DDCM identity (`F = 0`): `n' = -λ * n` implies `τ = -n / n'`. -/
theorem ddcm_gated_from_above_tau {n n' lam : ℝ}
    (hlam : lam ≠ 0) (hn : n ≠ 0) (hbal : n' = -lam * n) :
    1 / lam = -n / n' := by
  rw [hbal]
  field_simp [hlam, hn]

/-- Exact two-level Bateman population `n₂(t)` fed by rate `λ₁ exp(-λ₁ t)` and decaying at `λ₂`. -/
def batemanPop (lam₁ lam₂ t : ℝ) : ℝ :=
  (lam₁ / (lam₂ - lam₁)) * (Real.exp (-lam₁ * t) - Real.exp (-lam₂ * t))

theorem batemanPop_hasDerivAt {lam₁ lam₂ t : ℝ} (hne : lam₂ ≠ lam₁) :
    HasDerivAt (batemanPop lam₁ lam₂)
      (lam₁ * Real.exp (-lam₁ * t) - lam₂ * batemanPop lam₁ lam₂ t) t := by
  have hd1 : HasDerivAt (fun s : ℝ => Real.exp (-lam₁ * s))
      (Real.exp (-lam₁ * t) * (-lam₁)) t :=
    (Real.hasDerivAt_exp (-lam₁ * t)).comp t
      (by simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-lam₁))
  have hd2 : HasDerivAt (fun s : ℝ => Real.exp (-lam₂ * s))
      (Real.exp (-lam₂ * t) * (-lam₂)) t :=
    (Real.hasDerivAt_exp (-lam₂ * t)).comp t
      (by simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-lam₂))
  have hcomb := (hd1.sub hd2).const_mul (lam₁ / (lam₂ - lam₁))
  change HasDerivAt (batemanPop lam₁ lam₂) _ t at hcomb
  convert hcomb using 1
  unfold batemanPop
  have hsub : lam₂ - lam₁ ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hsub]
  ring

/-- Gating from above decouples the cascade: conditioning on feeder emission at `t₁` cancels
`λ₁ exp(-λ₁ t₁)`, leaving the pure memoryless decay law `λ₂ exp(-λ₂ Δt)`. -/
theorem gated_interEmission_memoryless {lam₁ lam₂ t₁ dt : ℝ} (hlam₁ : lam₁ ≠ 0) :
    (lam₁ * Real.exp (-lam₁ * t₁) * (lam₂ * Real.exp (-lam₂ * dt))) /
        (lam₁ * Real.exp (-lam₁ * t₁)) =
      lam₂ * Real.exp (-lam₂ * dt) := by
  have hne : lam₁ * Real.exp (-lam₁ * t₁) ≠ 0 := mul_ne_zero hlam₁ (Real.exp_ne_zero _)
  field_simp [hne]

/-- Exact logarithmic decay slope for extracting `λ₂ = 1 / τ₂` from `log P(Δt)`. -/
theorem expDecay_log_slope {lam₂ dt₁ dt₂ : ℝ} (hlam₂ : 0 < lam₂) :
    Real.log (lam₂ * Real.exp (-lam₂ * dt₂)) - Real.log (lam₂ * Real.exp (-lam₂ * dt₁)) =
      -lam₂ * (dt₂ - dt₁) := by
  rw [Real.log_mul hlam₂.ne' (Real.exp_ne_zero _),
    Real.log_mul hlam₂.ne' (Real.exp_ne_zero _),
    Real.log_exp, Real.log_exp]
  ring

end PetkovTonevDDCM

section CausalSlowingPushforward

/-- Causal slowing-down mask: a joint `(v₁, v₂)` density vanishes whenever `v₁ < v₂`. -/
def CausalSupport {N : ℕ} (v : Fin N → ℝ) (f : Fin N → Fin N → ℝ) : Prop :=
  ∀ i j, v i < v j → f i j = 0

theorem causalSupport_nonneg_time {N : ℕ} {v T : Fin N → ℝ} {f : Fin N → Fin N → ℝ}
    (hmono : ∀ i j, v j ≤ v i → T i ≤ T j)
    (hsupp : CausalSupport v f)
    (i j : Fin N) (h : f i j ≠ 0) :
    0 ≤ T j - T i := by
  have hnot : ¬ v i < v j := fun hlt => h (hsupp i j hlt)
  exact sub_nonneg.mpr (hmono i j (not_lt.mp hnot))

/-- Pushforward time-domain histogram `P(k) = ∑_{(i,j) : bin(i,j) = k} f(i, j)`. -/
def pushforwardHist {N K : ℕ}
    (bin : Fin N × Fin N → Fin K) (f : Fin N → Fin N → ℝ) (k : Fin K) : ℝ :=
  ∑ p : Fin N × Fin N, if bin p = k then f p.1 p.2 else 0

theorem pushforwardHist_nonneg {N K : ℕ}
    (bin : Fin N × Fin N → Fin K) {f : Fin N → Fin N → ℝ}
    (hf : ∀ i j, 0 ≤ f i j) (k : Fin K) :
    0 ≤ pushforwardHist bin f k := by
  unfold pushforwardHist
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · exact hf p.1 p.2
  · exact le_rfl

theorem pushforwardHist_sum_eq {N K : ℕ}
    (bin : Fin N × Fin N → Fin K) (f : Fin N → Fin N → ℝ) :
    ∑ k : Fin K, pushforwardHist bin f k = ∑ i : Fin N, ∑ j : Fin N, f i j := by
  unfold pushforwardHist
  rw [Finset.sum_comm]
  calc
    ∑ p : Fin N × Fin N, ∑ k : Fin K, (if bin p = k then f p.1 p.2 else 0) =
        ∑ p : Fin N × Fin N, f p.1 p.2 := by
      apply Finset.sum_congr rfl
      intro p _
      simp
    _ = ∑ i : Fin N, ∑ j : Fin N, f i j := Fintype.sum_prod_type _

end CausalSlowingPushforward

section IntegralDDCMAndScaling

open MeasureTheory intervalIntegral Set Filter
open scoped Topology

/-- Exact interval integral of an exponential decay curve `c * exp (-t / τ)`. -/
theorem ddcm_integral_exp_eq_sub {τ c t_a t_b : ℝ} (hτ : τ ≠ 0) :
    (∫ t in t_a..t_b, c * Real.exp (-t / τ)) =
      τ * (c * Real.exp (-t_a / τ) - c * Real.exp (-t_b / τ)) := by
  let F : ℝ → ℝ := fun t => -τ * c * Real.exp (-t / τ)
  have hderiv : ∀ t ∈ Set.uIcc t_a t_b, HasDerivAt F (c * Real.exp (-t / τ)) t := by
    intro t _ht
    have hlin : HasDerivAt (fun s : ℝ => -(1 / τ) * s) (-(1 / τ)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(1 / τ))
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(1 / τ) * s))
        (Real.exp (-(1 / τ) * t) * -(1 / τ)) t :=
      (Real.hasDerivAt_exp (-(1 / τ) * t)).comp t hlin
    have hmul := hexp.const_mul (-τ * c)
    have hfn : (fun s : ℝ => (-τ * c) * Real.exp (-(1 / τ) * s)) = F := by
      funext s
      simp only [F]
      congr 1
      ring
    rw [hfn] at hmul
    refine hmul.congr_deriv ?_
    have hneg : -(1 / τ) * t = -t / τ := by ring
    rw [hneg]
    field_simp [hτ]
  have hint : IntervalIntegrable (fun t : ℝ => c * Real.exp (-t / τ)) volume t_a t_b := by
    have hcont : Continuous (fun t : ℝ => c * Real.exp (-t / τ)) := by fun_prop
    exact hcont.intervalIntegrable t_a t_b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  ring

/-- Integral Petkov–Yavahchova–Tonev–Goutev–Dewald (2013) DDCM ratio identity:
`τ = (∫_{t_a}^{t_b} c exp(-t/τ) dt) / (c exp(-t_a/τ) - c exp(-t_b/τ))`. -/
theorem ddcm_integral_ratio_eq_tau {τ c t_a t_b : ℝ}
    (hτ : 0 < τ) (hc : c ≠ 0) (hne : t_a ≠ t_b) :
    (∫ t in t_a..t_b, c * Real.exp (-t / τ)) /
        (c * Real.exp (-t_a / τ) - c * Real.exp (-t_b / τ)) = τ := by
  rw [ddcm_integral_exp_eq_sub hτ.ne']
  have harg : -t_a / τ ≠ -t_b / τ := by
    intro h
    apply hne
    have h' : -t_a = -t_b := by
      calc -t_a = (-t_a / τ) * τ := by field_simp [hτ.ne']
        _ = (-t_b / τ) * τ := by rw [h]
        _ = -t_b := by field_simp [hτ.ne']
    linarith
  have hexp : Real.exp (-t_a / τ) ≠ Real.exp (-t_b / τ) :=
    fun h => harg (Real.exp_injective h)
  have hden : c * Real.exp (-t_a / τ) - c * Real.exp (-t_b / τ) ≠ 0 := by
    intro h
    apply hexp
    have hmul : c * (Real.exp (-t_a / τ) - Real.exp (-t_b / τ)) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hc0 | hdiff0
    · exact False.elim (hc hc0)
    · exact sub_eq_zero.mp hdiff0
  simp only [neg_div] at hden ⊢
  field_simp [hden]
  have hexp' : Real.exp (-(t_a / τ)) - Real.exp (-(t_b / τ)) ≠ 0 :=
    sub_ne_zero.mpr (by simpa [neg_div] using hexp)
  exact div_self hexp'

/-- Integrated Bateman population balance for DDCM on arbitrary interval `[t_a, t_b]`:
`λ ∫ n = ∫ F - (n(t_b) - n(t_a))`. -/
theorem ddcm_bateman_integral_balance
    {n F : ℝ → ℝ} {lam t_a t_b : ℝ}
    (hderiv : ∀ t ∈ Set.uIcc t_a t_b, HasDerivAt n (F t - lam * n t) t)
    (hF : IntervalIntegrable F volume t_a t_b)
    (hn : IntervalIntegrable n volume t_a t_b) :
    lam * (∫ t in t_a..t_b, n t) = (∫ t in t_a..t_b, F t) - (n t_b - n t_a) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hF.sub (hn.const_mul lam))
  rw [intervalIntegral.integral_sub hF (hn.const_mul lam),
    intervalIntegral.integral_const_mul] at hftc
  linarith

/-- Exact Petkov–Müller-Gatermann (*NIM A* 915, 40 (2019)) stopping-power scaling law:
scaling `S ↦ c * S` scales `blaugrundTime` identically by `c⁻¹`. -/
theorem blaugrundTime_stopping_scaling (M c v₁ v₂ : ℝ) (S : ℝ → ℝ) :
    blaugrundTime M (fun v => c * S v) v₁ v₂ = c⁻¹ * blaugrundTime M S v₁ v₂ := by
  unfold blaugrundTime
  have hfun : (fun v : ℝ => M / (c * S v)) = fun v : ℝ => c⁻¹ * (M / S v) := by
    ext v
    rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    ring
  rw [hfun, intervalIntegral.integral_const_mul]

end IntegralDDCMAndScaling

section ImproperIntegralDSAMAndBateman

open MeasureTheory Set Filter
open scoped Topology

theorem integrableOn_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Set.Ioi 0) :=
  integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0

theorem integral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t)) = a⁻¹ := by
  rw [integral_exp_mul_Ioi (neg_neg_of_pos ha) 0]
  simp

theorem tendsto_mul_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => t * Real.exp (-a * t)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t : ℝ => a * t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop ha tendsto_id
  have hpow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hlin
  have hdiv := hpow.div_const a
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards with t
  simp only [Function.comp_def, pow_one, neg_mul]
  field_simp [ha.ne']

private theorem hasDerivAt_mul_exp_primitive {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (fun s : ℝ => -(s / a + (a ^ 2)⁻¹) * Real.exp (-a * s))
      (t * Real.exp (-a * t)) t := by
  have hlin1 : HasDerivAt (fun s : ℝ => -(s / a + (a ^ 2)⁻¹)) (-(1 / a)) t := by
    have hs := (((hasDerivAt_id t).div_const a).add_const ((a ^ 2)⁻¹)).neg
    refine hs.congr_deriv ?_
    ring
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-a * s)) (Real.exp (-a * t) * (-a)) t :=
    (Real.hasDerivAt_exp (-a * t)).comp t
      (by simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-a))
  have hmul := hlin1.mul hexp
  refine hmul.congr_deriv ?_
  field_simp [ha.ne']
  ring

private theorem tendsto_mul_exp_primitive {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℝ => -(s / a + (a ^ 2)⁻¹) * Real.exp (-a * s)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t : ℝ => a * t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop ha tendsto_id
  have h1 := ((tendsto_mul_exp_neg_mul_atTop ha).const_mul (-(1 / a)))
  have hexp : Tendsto (fun s : ℝ => Real.exp (-a * s)) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have h2 := hexp.const_mul (-(a ^ 2)⁻¹)
  have hsum := h1.add h2
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards with s
  ring

theorem integrableOn_Ioi_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-a * t)) (Set.Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun t _ => hasDerivAt_mul_exp_primitive ha t)
    (fun t ht => mul_nonneg (Set.mem_Ioi.mp ht).le (Real.exp_pos _).le)
    (tendsto_mul_exp_primitive ha)

theorem integral_Ioi_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    (∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-a * t)) = (a ^ 2)⁻¹ := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ => hasDerivAt_mul_exp_primitive ha t)
    (integrableOn_Ioi_mul_exp_neg_mul ha)
    (tendsto_mul_exp_primitive ha)]
  simp [Real.exp_zero]

/-- Improper-integral derivation of the exact DSAM attenuation factor
`F(τ) = (1/(v₀ τ)) ∫₀^∞ (v₀ exp(-t/α)) exp(-t/τ) dt = α / (α + τ)`. -/
theorem dsam_integral_attenuation_factor {α τ v₀ : ℝ}
    (hα : 0 < α) (hτ : 0 < τ) (hv₀ : 0 < v₀) :
    (1 / (v₀ * τ)) *
        (∫ t in Set.Ioi (0 : ℝ), (v₀ * Real.exp (-t / α)) * Real.exp (-t / τ)) =
      α / (α + τ) := by
  have ha : 0 < 1 / α + 1 / τ := add_pos (one_div_pos.mpr hα) (one_div_pos.mpr hτ)
  have hfun : (fun t : ℝ => (v₀ * Real.exp (-t / α)) * Real.exp (-t / τ)) =
      fun t : ℝ => v₀ * Real.exp (-(1 / α + 1 / τ) * t) := by
    funext t
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hfun, integral_const_mul, integral_Ioi_exp_neg_mul ha]
  field_simp [hα.ne', hτ.ne', hv₀.ne']
  ring

/-- Exact mean lifetime identity `∫₀^∞ t (λ exp(-λ t)) dt = 1 / λ`. -/
theorem exp_decay_mean_time_eq_tau {lam : ℝ} (hlam : 0 < lam) :
    (∫ t in Set.Ioi (0 : ℝ), t * (lam * Real.exp (-lam * t))) = 1 / lam := by
  have hfun : (fun t : ℝ => t * (lam * Real.exp (-lam * t))) =
      fun t : ℝ => lam * (t * Real.exp (-lam * t)) := by
    funext t
    ring
  rw [hfun, integral_const_mul, integral_Ioi_mul_exp_neg_mul hlam]
  field_simp [hlam.ne']

/-- Exact ungated two-level Bateman mean decay time `∫₀^∞ t (λ₂ n₂(t)) dt = 1/λ₁ + 1/λ₂`,
proving the `τ₁` cascade feeding bias eliminated by gated 4D tomography. -/
theorem bateman_ungated_mean_time_eq_sum {lam₁ lam₂ : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hne : lam₂ ≠ lam₁) :
    (∫ t in Set.Ioi (0 : ℝ), t * (lam₂ * batemanPop lam₁ lam₂ t)) =
      1 / lam₁ + 1 / lam₂ := by
  have hfun : (fun t : ℝ => t * (lam₂ * batemanPop lam₁ lam₂ t)) =
      fun t : ℝ => (lam₁ * lam₂ / (lam₂ - lam₁)) *
        (t * Real.exp (-lam₁ * t) - t * Real.exp (-lam₂ * t)) := by
    funext t
    unfold batemanPop
    ring
  rw [hfun, integral_const_mul,
    integral_sub (integrableOn_Ioi_mul_exp_neg_mul h₁) (integrableOn_Ioi_mul_exp_neg_mul h₂),
    integral_Ioi_mul_exp_neg_mul h₁, integral_Ioi_mul_exp_neg_mul h₂]
  have hsub : lam₂ - lam₁ ≠ 0 := sub_ne_zero.mpr hne
  field_simp [h₁.ne', h₂.ne', hsub]
  ring

end ImproperIntegralDSAMAndBateman

end InfoGeometry.Nuclear.BlaugrundDDCMTimeResolvedTomography

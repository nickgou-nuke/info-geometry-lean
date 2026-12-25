/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace InfoGeometry.Nuclear.PlungerRDDSAndEuclidesGateBounds

/-!
# Plunger RDDS Lifetime Bounds and EUCLIDES–NEDA `2α0p0n` Gate Selectivity

Formalizes the analytic bounds underlying the AGATA + EUCLIDES + NEDA Plunger
lifetime measurement of the $3_1^-$ state in $^{64}\mathrm{Ge}$:

1. **`PlungerRDDS`**:
   - Shifted fraction $R_{\mathrm{shift}}(d, v, \tau) = 1 - \exp(-d / (v\tau)) \in (0, 1)$,
   - Strict anti-monotonicity in level lifetime $\tau$ and recoil speed $v$,
   - Strict monotonicity in target-to-stopper distance $d$,
   - Exact closed-form lifetime inversion $\tau = -d / (v \ln(1 - R_{\mathrm{shift}}))$,
   - Strict anti-monotonicity of the ensemble-averaged shifted fraction over a
     non-empty velocity distribution.

2. **`EuclidesNedaGate`**:
   - Two-alpha distinct-segment factor $(N_{\mathrm{seg}} - 1) / N_{\mathrm{seg}} \in [1/2, 1)$
     for $N_{\mathrm{seg}} \ge 2$ EUCLIDES segments,
   - Contaminant transmission $(1 - \varepsilon_p)^{n_p}$ strictly decreasing in $\varepsilon_p$
     whenever $n_p \ge 1$ protons are emitted,
   - Strict monotonicity of the $(2\alpha, 0p, 0n)$ signal-to-background ratio $S/B$
     in the proton-veto efficiency $\varepsilon_p$.
-/

section PlungerRDDS

/--
Recoil-distance Doppler-shift (RDDS) shifted fraction
`R_shift(d, v, τ) = 1 - exp(-d / (v * τ))` for target-to-stopper distance `d`,
recoil speed `v`, and mean level lifetime `τ`.
-/
noncomputable def plungerShiftedFraction (d v τ : ℝ) : ℝ :=
  1 - Real.exp (-d / (v * τ))

private theorem exp_neg_div_lt_of_denom_lt {d a b : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hab : a < b) :
    Real.exp (-d / a) < Real.exp (-d / b) := by
  apply Real.exp_lt_exp.mpr
  have hb : 0 < b := lt_trans ha hab
  have hsub : 0 < -d / b - -d / a := by
    have hdiff : -d / b - -d / a = d * (b - a) / (a * b) := by
      field_simp [ha.ne', hb.ne']
      ring
    rw [hdiff]
    exact div_pos (mul_pos hd (sub_pos.mpr hab)) (mul_pos ha hb)
  linarith

/-- For strictly positive `(d, v, τ)`, the RDDS shifted fraction lies strictly inside `(0, 1)`. -/
theorem plungerShiftedFraction_bounds {d v τ : ℝ}
    (hd : 0 < d) (hv : 0 < v) (hτ : 0 < τ) :
    0 < plungerShiftedFraction d v τ ∧ plungerShiftedFraction d v τ < 1 := by
  have hvt : 0 < v * τ := mul_pos hv hτ
  have hexp_pos : 0 < Real.exp (-d / (v * τ)) := Real.exp_pos _
  have hneg : -d / (v * τ) < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hd) hvt
  have hexp_lt : Real.exp (-d / (v * τ)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr hneg
  unfold plungerShiftedFraction
  exact ⟨by linarith, by linarith⟩

/-- Increasing the nuclear lifetime `τ` strictly decreases the shifted fraction at fixed `(d, v)`. -/
theorem plungerShiftedFraction_strictAnti_tau {d v τ₁ τ₂ : ℝ}
    (hd : 0 < d) (hv : 0 < v) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    plungerShiftedFraction d v τ₂ < plungerShiftedFraction d v τ₁ := by
  have hmul : v * τ₁ < v * τ₂ := mul_lt_mul_of_pos_left hτ hv
  have hexp := exp_neg_div_lt_of_denom_lt hd (mul_pos hv hτ₁) hmul
  unfold plungerShiftedFraction
  linarith

/-- Increasing the recoil velocity `v` strictly decreases the shifted fraction at fixed `(d, τ)`. -/
theorem plungerShiftedFraction_strictAnti_velocity {d v₁ v₂ τ : ℝ}
    (hd : 0 < d) (hv₁ : 0 < v₁) (hv : v₁ < v₂) (hτ : 0 < τ) :
    plungerShiftedFraction d v₂ τ < plungerShiftedFraction d v₁ τ := by
  have hmul : v₁ * τ < v₂ * τ := mul_lt_mul_of_pos_right hv hτ
  have hexp := exp_neg_div_lt_of_denom_lt hd (mul_pos hv₁ hτ) hmul
  unfold plungerShiftedFraction
  linarith

/-- Increasing the target-to-stopper distance `d` strictly increases the shifted fraction. -/
theorem plungerShiftedFraction_strictMono_distance {d₁ d₂ v τ : ℝ}
    (hd : d₁ < d₂) (hv : 0 < v) (hτ : 0 < τ) :
    plungerShiftedFraction d₁ v τ < plungerShiftedFraction d₂ v τ := by
  have hvt : 0 < v * τ := mul_pos hv hτ
  have hexp : Real.exp (-d₂ / (v * τ)) < Real.exp (-d₁ / (v * τ)) := by
    apply Real.exp_lt_exp.mpr
    have hsub : 0 < -d₁ / (v * τ) - -d₂ / (v * τ) := by
      have hdiff : -d₁ / (v * τ) - -d₂ / (v * τ) = (d₂ - d₁) / (v * τ) := by
        field_simp [hvt.ne']
        ring
      rw [hdiff]
      exact div_pos (sub_pos.mpr hd) hvt
    linarith
  unfold plungerShiftedFraction
  linarith

/-- Closed-form lifetime inversion recovering `τ` from `R_shift(d, v, τ)`. -/
theorem plunger_lifetime_inversion {d v τ : ℝ}
    (hd : 0 < d) (hv : 0 < v) (hτ : 0 < τ) :
    -d / (v * Real.log (1 - plungerShiftedFraction d v τ)) = τ := by
  unfold plungerShiftedFraction
  have hsub : 1 - (1 - Real.exp (-d / (v * τ))) = Real.exp (-d / (v * τ)) := by ring
  rw [hsub, Real.log_exp]
  field_simp [hd.ne', hv.ne', hτ.ne']

/--
For any non-empty finite velocity ensemble with strictly positive weights and speeds,
the ensemble-averaged shifted fraction is strictly anti-monotone in the lifetime `τ`.
-/
theorem plunger_ensemble_average_strictAnti_tau {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (w v : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (hv : ∀ i ∈ s, 0 < v i)
    {d τ₁ τ₂ : ℝ} (hd : 0 < d) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    (∑ i ∈ s, w i * plungerShiftedFraction d (v i) τ₂) / (∑ i ∈ s, w i) <
      (∑ i ∈ s, w i * plungerShiftedFraction d (v i) τ₁) / (∑ i ∈ s, w i) := by
  have hW : 0 < ∑ i ∈ s, w i := Finset.sum_pos hw hs
  refine div_lt_div_of_pos_right ?_ hW
  exact Finset.sum_lt_sum_of_nonempty hs fun i hi =>
    mul_lt_mul_of_pos_left (plungerShiftedFraction_strictAnti_tau hd (hv i hi) hτ₁ hτ) (hw i hi)

/-- Matching a target-slowed shifted fraction using bare recoil speed `v_bare > v_exit`
systematically underestimates the extracted lifetime: `τ_hat = (v_exit / v_bare) * τ < τ`. -/
theorem plunger_inferred_tau_underestimate {d v_exit v_bare τ τ_hat : ℝ}
    (hd : 0 < d) (hve : 0 < v_exit) (hvb : v_exit < v_bare) (hτ : 0 < τ) (hτ_hat : 0 < τ_hat)
    (heq : plungerShiftedFraction d v_bare τ_hat = plungerShiftedFraction d v_exit τ) :
    τ_hat = (v_exit / v_bare) * τ ∧ τ_hat < τ := by
  unfold plungerShiftedFraction at heq
  have hexp : Real.exp (-d / (v_bare * τ_hat)) = Real.exp (-d / (v_exit * τ)) := by linarith
  have harg : -d / (v_bare * τ_hat) = -d / (v_exit * τ) := Real.exp_injective hexp
  have hdiv : d / (v_bare * τ_hat) = d / (v_exit * τ) := by
    have hn : -(d / (v_bare * τ_hat)) = -(d / (v_exit * τ)) := by
      simpa [neg_div] using harg
    exact neg_inj.mp hn
  have hvb_pos : 0 < v_bare := lt_trans hve hvb
  have hprod : v_bare * τ_hat = v_exit * τ := by
    field_simp [hd.ne', (mul_pos hvb_pos hτ_hat).ne', (mul_pos hve hτ).ne'] at hdiv
    exact hdiv.symm
  have htau_eq : τ_hat = (v_exit / v_bare) * τ := by
    field_simp [hvb_pos.ne']
    linarith [hprod]
  have hratio : v_exit / v_bare < 1 := (div_lt_one hvb_pos).mpr hvb
  have hlt : τ_hat < τ := by
    rw [htau_eq]
    simpa [one_mul] using mul_lt_mul_of_pos_right hratio hτ
  exact ⟨htau_eq, hlt⟩

/-- Derivative of `plungerShiftedFraction d vz τ` with respect to `τ`. -/
theorem plungerShiftedFraction_hasDerivAt_tau {d vz τ : ℝ} (hv : vz ≠ 0) (hτ : τ ≠ 0) :
    HasDerivAt (fun t => plungerShiftedFraction d vz t)
      (-((d / (vz * τ ^ 2)) * Real.exp (-d / (vz * τ)))) τ := by
  unfold plungerShiftedFraction
  have h_inv := HasDerivAt.inv (hasDerivAt_id τ) hτ
  have h_arg : HasDerivAt (fun t : ℝ => -d / (vz * t)) (d / (vz * τ ^ 2)) τ := by
    have h1 := h_inv.const_mul (-d / vz)
    have hfn : (fun t : ℝ => (-d / vz) * (id⁻¹ t)) = (fun t : ℝ => -d / (vz * t)) := by
      ext t
      simp only [Pi.inv_apply, id_eq]
      ring
    have hd1 : (-d / vz) * (-1 / id τ ^ 2) = d / (vz * τ ^ 2) := by
      simp only [id_eq]
      field_simp [hv, hτ]
    rwa [hfn, hd1] at h1
  have h_exp : HasDerivAt (fun t : ℝ => Real.exp (-d / (vz * t)))
      (Real.exp (-d / (vz * τ)) * (d / (vz * τ ^ 2))) τ :=
    Real.hasDerivAt_exp _ |>.comp τ h_arg
  have h_sub := h_exp.const_sub 1
  have hderiv : -(Real.exp (-d / (vz * τ)) * (d / (vz * τ ^ 2))) =
      -((d / (vz * τ ^ 2)) * Real.exp (-d / (vz * τ))) := by ring
  rwa [hderiv] at h_sub

/-- **Optimal Plunger Sensitivity Theorem:**
The logarithmic lifetime sensitivity `|τ ∂R_shift/∂τ| = x * exp (-x)` (for `x = d / (v_z τ)`)
never exceeds `exp (-1)`, attaining its global maximum at `x = 1` (`d = v_z * τ`). -/
theorem plunger_log_sensitivity_le_inv_exp (x : ℝ) :
    x * Real.exp (-x) ≤ Real.exp (-1) := by
  have h1 : x ≤ Real.exp (x - 1) := by
    linarith [Real.add_one_le_exp (x - 1)]
  have h2 : x * Real.exp (-x) ≤ Real.exp (x - 1) * Real.exp (-x) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x)).le
  have hexp : Real.exp (x - 1) * Real.exp (-x) = Real.exp (-1) := by
    rw [← Real.exp_add]
    ring_nf
  rwa [hexp] at h2

/-- **3D Recoil-Ensemble Jensen Bound:** Averaging RDDS shifted fractions over a convex weight
ensemble `∑ w_i = 1` is bounded above by evaluating `R_shift` at the mean flight time `∑ w_i t_i`. -/
theorem plungerShiftedFraction_jensen_flight_time {n : ℕ} (w t : Fin n → ℝ) (τ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : Fin n, w i = 1) (hτ : 0 < τ) :
    ∑ i : Fin n, w i * (1 - Real.exp (-(t i / τ))) ≤
      1 - Real.exp (-((∑ i : Fin n, w i * t i) / τ)) := by
  let X : ℝ := (∑ i : Fin n, w i * t i) / τ
  have h_pt : ∀ i : Fin n,
      w i * ((1 + X - t i / τ) * Real.exp (-X)) ≤ w i * Real.exp (-(t i / τ)) := by
    intro i
    refine mul_le_mul_of_nonneg_left ?_ (hw i)
    have h1 : 1 + X - t i / τ ≤ Real.exp (X - t i / τ) := by
      linarith [Real.add_one_le_exp (X - t i / τ)]
    have h2 : (1 + X - t i / τ) * Real.exp (-X) ≤ Real.exp (X - t i / τ) * Real.exp (-X) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-X)).le
    have hexp : Real.exp (X - t i / τ) * Real.exp (-X) = Real.exp (-(t i / τ)) := by
      rw [← Real.exp_add]
      ring_nf
    rwa [hexp] at h2
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h_pt i
  have h_lhs :
      (∑ i : Fin n, w i * ((1 + X - t i / τ) * Real.exp (-X))) = Real.exp (-X) := by
    have h_split : ∀ i : Fin n,
        w i * ((1 + X - t i / τ) * Real.exp (-X)) =
        (w i * (1 + X) - (w i * t i) / τ) * Real.exp (-X) := by
      intro i
      field_simp [hτ.ne']
    simp_rw [h_split, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, hsum]
    ring
  have h_rhs :
      (∑ i : Fin n, w i * (1 - Real.exp (-(t i / τ)))) =
      1 - ∑ i : Fin n, w i * Real.exp (-(t i / τ)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one, hsum]
  linarith [hsum_le, h_lhs, h_rhs]

end PlungerRDDS

section ZBLAndFiniteDSAM

/-- ZBL (1985) universal nuclear stopping screening function `s_n(ε)` for `ε ≤ 30`. -/
noncomputable def zblScreeningFn (ε : ℝ) : ℝ :=
  Real.log (1 + 1.1383 * ε) /
    (2 * (ε + 0.01321 * ε ^ (0.21226 : ℝ) + 0.19593 * Real.sqrt ε))

theorem zblScreeningFn_pos {ε : ℝ} (hε : 0 < ε) :
    0 < zblScreeningFn ε := by
  unfold zblScreeningFn
  apply div_pos
  · exact Real.log_pos (by linarith [hε])
  · have hp1 : 0 < ε ^ (0.21226 : ℝ) := Real.rpow_pos_of_pos hε _
    have hp2 : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    nlinarith [hε, hp1, hp2]

/-- Exact finite-stopper CSDA DSAM attenuation bounds:
for continuous relative recoil speed `0 ≤ u(t) ≤ 1` on `[0, t_stop]`,
`0 ≤ F_stop(τ) ≤ 1 - exp(-t_stop / τ) < 1`. -/
theorem dsamFiniteAttenuation_bounds {u : ℝ → ℝ} {t_stop τ : ℝ}
    (ht : 0 < t_stop) (hτ : 0 < τ)
    (hu_cont : ContinuousOn u (Set.Icc 0 t_stop))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 t_stop, 0 ≤ u t)
    (hu_le : ∀ t ∈ Set.Icc 0 t_stop, u t ≤ 1) :
    0 ≤ (1 / τ) * ∫ t in (0 : ℝ)..t_stop, u t * Real.exp (-(t / τ)) ∧
    (1 / τ) * ∫ t in (0 : ℝ)..t_stop, u t * Real.exp (-(t / τ)) ≤ 1 - Real.exp (-(t_stop / τ)) ∧
    1 - Real.exp (-(t_stop / τ)) < 1 := by
  have hexp_cont : Continuous (fun t : ℝ => Real.exp (-(t / τ))) :=
    Real.continuous_exp.comp ((continuous_id.div_const τ).neg)
  have hu_int : IntervalIntegrable (fun t => u t * Real.exp (-(t / τ)))
      MeasureTheory.volume 0 t_stop := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    exact (hu_cont.mul hexp_cont.continuousOn).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hexp_int : IntervalIntegrable (fun t => Real.exp (-(t / τ)))
      MeasureTheory.volume 0 t_stop :=
    hexp_cont.intervalIntegrable 0 t_stop
  have h_lower : 0 ≤ (1 / τ) * ∫ t in (0 : ℝ)..t_stop, u t * Real.exp (-(t / τ)) := by
    refine mul_nonneg (one_div_nonneg.mpr hτ.le) ?_
    apply intervalIntegral.integral_nonneg ht.le
    intro t ht_mem
    exact mul_nonneg (hu_nonneg t ht_mem) (Real.exp_pos _).le
  have h_mono :
      ∫ t in (0 : ℝ)..t_stop, u t * Real.exp (-(t / τ)) ≤
      ∫ t in (0 : ℝ)..t_stop, Real.exp (-(t / τ)) := by
    apply intervalIntegral.integral_mono_on ht.le hu_int hexp_int
    intro t ht_mem
    calc u t * Real.exp (-(t / τ)) ≤ 1 * Real.exp (-(t / τ)) :=
          mul_le_mul_of_nonneg_right (hu_le t ht_mem) (Real.exp_pos _).le
      _ = Real.exp (-(t / τ)) := one_mul _
  have h_ftc : ∫ t in (0 : ℝ)..t_stop, Real.exp (-(t / τ)) =
      (-τ * Real.exp (-(t_stop / τ))) - (-τ * Real.exp (-(0 / τ))) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t _
      have harg : HasDerivAt (fun x : ℝ => -(x / τ)) (-(1 / τ)) t := by
        have h1 : HasDerivAt (fun x : ℝ => x / (-τ)) (1 / (-τ)) t := (hasDerivAt_id t).div_const (-τ)
        have hfn : (fun x : ℝ => x / (-τ)) = (fun x : ℝ => -(x / τ)) := by ext x; ring
        have hdv : (1 / (-τ) : ℝ) = -(1 / τ) := by ring
        rw [hfn, hdv] at h1
        exact h1
      have hexp := (Real.hasDerivAt_exp _).comp t harg
      have hmul := hexp.const_mul (-τ)
      have hval : -τ * (Real.exp (-(t / τ)) * -(1 / τ)) = Real.exp (-(t / τ)) := by
        field_simp [hτ.ne']
      rwa [hval] at hmul
    · exact hexp_int
  have h_eval : (1 / τ) * ∫ t in (0 : ℝ)..t_stop, Real.exp (-(t / τ)) = 1 - Real.exp (-(t_stop / τ)) := by
    rw [h_ftc]
    have h0 : -(0 / τ) = 0 := by ring
    rw [h0, Real.exp_zero]
    field_simp [hτ.ne']
    ring
  have h_upper : (1 / τ) * ∫ t in (0 : ℝ)..t_stop, u t * Real.exp (-(t / τ)) ≤
      1 - Real.exp (-(t_stop / τ)) := by
    rw [← h_eval]
    exact mul_le_mul_of_nonneg_left h_mono (one_div_nonneg.mpr hτ.le)
  have h_lt1 : 1 - Real.exp (-(t_stop / τ)) < 1 := by
    linarith [Real.exp_pos (-(t_stop / τ))]
  exact ⟨h_lower, h_upper, h_lt1⟩

end ZBLAndFiniteDSAM

section EuclidesNedaGate

/-- Probability that two evaporated alphas hit distinct segments of an `n_seg`-segment array. -/
noncomputable def euclidesPileupFactor (n_seg : ℕ) : ℝ :=
  ((n_seg : ℝ) - 1) / (n_seg : ℝ)

/--
Joint `(2α, 0p, 0n)` gate transmission probability for a fusion-evaporation channel
emitting `2` alphas, `n_p` protons, and `n_n` neutrons under single-particle detection
efficiencies `(ε_α, ε_p, ε_n)`.
-/
noncomputable def euclidesTwoAlphaGateProb (n_seg : ℕ) (ε_α ε_p ε_n : ℝ) (n_p n_n : ℕ) : ℝ :=
  ε_α ^ 2 * euclidesPileupFactor n_seg * (1 - ε_p) ^ n_p * (1 - ε_n) ^ n_n

private theorem pow_strictMono_of_nonneg {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) : ∀ {n : ℕ}, 1 ≤ n → a ^ n < b ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simpa using hab
  | succ m hm ih =>
    have hb_pos : 0 < b := lt_of_le_of_lt ha hab
    rw [pow_succ, pow_succ]
    calc
      a ^ m * a ≤ a ^ m * b := mul_le_mul_of_nonneg_left (le_of_lt hab) (pow_nonneg ha m)
      _ < b ^ m * b := mul_lt_mul_of_pos_right ih hb_pos

/-- For `n_seg ≥ 2`, the distinct-segment non-pileup factor lies in `[1/2, 1)`. -/
theorem euclides_pileup_factor_bounds {n_seg : ℕ} (hn : 2 ≤ n_seg) :
    (1 : ℝ) / 2 ≤ euclidesPileupFactor n_seg ∧ euclidesPileupFactor n_seg < 1 := by
  have hn_real : (2 : ℝ) ≤ (n_seg : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n_seg : ℝ) := by linarith
  unfold euclidesPileupFactor
  constructor
  · have hdiff : ((n_seg : ℝ) - 1) / (n_seg : ℝ) - 1 / 2 =
        ((n_seg : ℝ) - 2) / (2 * (n_seg : ℝ)) := by
      field_simp [hn_pos.ne']
      ring
    have hnonneg : 0 ≤ ((n_seg : ℝ) - 2) / (2 * (n_seg : ℝ)) :=
      div_nonneg (by linarith) (by linarith)
    linarith
  · have hdiff : 1 - ((n_seg : ℝ) - 1) / (n_seg : ℝ) = 1 / (n_seg : ℝ) := by
      field_simp [hn_pos.ne']
      ring
    have hpos : 0 < 1 / (n_seg : ℝ) := div_pos one_pos hn_pos
    linarith

/-- Positivity of the `(2α, 0p, 0n)` gate probability under non-trivial detector efficiencies. -/
theorem euclides_gate_prob_pos {n_seg : ℕ} (hn : 2 ≤ n_seg)
    {ε_α ε_p ε_n : ℝ} (hα : 0 < ε_α) (hp : ε_p < 1) (hn_veto : ε_n < 1)
    (n_p n_n : ℕ) :
    0 < euclidesTwoAlphaGateProb n_seg ε_α ε_p ε_n n_p n_n := by
  have hpile : 0 < euclidesPileupFactor n_seg :=
    lt_of_lt_of_le (by norm_num) (euclides_pileup_factor_bounds hn).1
  unfold euclidesTwoAlphaGateProb
  exact mul_pos
    (mul_pos (mul_pos (sq_pos_of_pos hα) hpile) (pow_pos (sub_pos.mpr hp) n_p))
    (pow_pos (sub_pos.mpr hn_veto) n_n)

/--
For any proton-emitting contaminant (`n_p ≥ 1`, e.g. `63Ga` or `62Zn`), increasing the
EUCLIDES proton-veto efficiency `ε_p` strictly suppresses gate leakage.
-/
theorem euclides_proton_veto_strictAnti {n_seg : ℕ} (hn : 2 ≤ n_seg)
    {ε_α ε_p₁ ε_p₂ ε_n : ℝ} (hα : 0 < ε_α) (hp : ε_p₁ < ε_p₂) (hp₂ : ε_p₂ < 1)
    (hn_veto : ε_n < 1) {n_p : ℕ} (hnp : 1 ≤ n_p) (n_n : ℕ) :
    euclidesTwoAlphaGateProb n_seg ε_α ε_p₂ ε_n n_p n_n <
      euclidesTwoAlphaGateProb n_seg ε_α ε_p₁ ε_n n_p n_n := by
  have hpile : 0 < euclidesPileupFactor n_seg :=
    lt_of_lt_of_le (by norm_num) (euclides_pileup_factor_bounds hn).1
  have hpre : 0 < ε_α ^ 2 * euclidesPileupFactor n_seg := mul_pos (sq_pos_of_pos hα) hpile
  have hnn : 0 < (1 - ε_n) ^ n_n := pow_pos (sub_pos.mpr hn_veto) n_n
  have hpow : (1 - ε_p₂) ^ n_p < (1 - ε_p₁) ^ n_p :=
    pow_strictMono_of_nonneg (le_of_lt (sub_pos.mpr hp₂)) (sub_lt_sub_left hp 1) hnp
  unfold euclidesTwoAlphaGateProb
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpow hpre) hnn

/--
The `(2α, 0p, 0n)` signal-to-background ratio (`n_p = 0, n_n = 0` signal against proton-emitting
background channels `n_p c ≥ 1`) increases strictly with EUCLIDES proton-veto efficiency `ε_p`.
-/
theorem euclides_signal_to_background_strictMono {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (n_p n_n : ι → ℕ)
    (σ_bg : ι → ℝ) (hσ_bg : ∀ c ∈ s, 0 < σ_bg c) (hnp : ∀ c ∈ s, 1 ≤ n_p c)
    {n_seg : ℕ} (hn : 2 ≤ n_seg) {ε_α ε_p₁ ε_p₂ ε_n σ_sig : ℝ}
    (hα : 0 < ε_α) (hσ_sig : 0 < σ_sig)
    (hp : ε_p₁ < ε_p₂) (hp₂ : ε_p₂ < 1) (hn_veto : ε_n < 1) :
    (σ_sig * euclidesTwoAlphaGateProb n_seg ε_α ε_p₁ ε_n 0 0) /
        (∑ c ∈ s, σ_bg c * euclidesTwoAlphaGateProb n_seg ε_α ε_p₁ ε_n (n_p c) (n_n c)) <
      (σ_sig * euclidesTwoAlphaGateProb n_seg ε_α ε_p₂ ε_n 0 0) /
        (∑ c ∈ s, σ_bg c * euclidesTwoAlphaGateProb n_seg ε_α ε_p₂ ε_n (n_p c) (n_n c)) := by
  have hsig_eq :
      euclidesTwoAlphaGateProb n_seg ε_α ε_p₁ ε_n 0 0 =
        euclidesTwoAlphaGateProb n_seg ε_α ε_p₂ ε_n 0 0 := by
    simp [euclidesTwoAlphaGateProb]
  set S : ℝ := σ_sig * euclidesTwoAlphaGateProb n_seg ε_α ε_p₂ ε_n 0 0
  set B₁ : ℝ := ∑ c ∈ s, σ_bg c * euclidesTwoAlphaGateProb n_seg ε_α ε_p₁ ε_n (n_p c) (n_n c)
  set B₂ : ℝ := ∑ c ∈ s, σ_bg c * euclidesTwoAlphaGateProb n_seg ε_α ε_p₂ ε_n (n_p c) (n_n c)
  have hS_pos : 0 < S :=
    mul_pos hσ_sig (euclides_gate_prob_pos hn hα hp₂ hn_veto 0 0)
  have hB₂_pos : 0 < B₂ := Finset.sum_pos
    (fun c hc => mul_pos (hσ_bg c hc) (euclides_gate_prob_pos hn hα hp₂ hn_veto (n_p c) (n_n c))) hs
  have hB₂_lt_B₁ : B₂ < B₁ := Finset.sum_lt_sum_of_nonempty hs fun c hc =>
    mul_lt_mul_of_pos_left
      (euclides_proton_veto_strictAnti hn hα hp hp₂ hn_veto (hnp c hc) (n_n c))
      (hσ_bg c hc)
  have hB₁_pos : 0 < B₁ := lt_trans hB₂_pos hB₂_lt_B₁
  rw [hsig_eq]
  have hsub : S / B₂ - S / B₁ = S * (B₁ - B₂) / (B₁ * B₂) := by
    field_simp [hB₁_pos.ne', hB₂_pos.ne']
  have hsub_pos : 0 < S / B₂ - S / B₁ := by
    rw [hsub]
    exact div_pos (mul_pos hS_pos (sub_pos.mpr hB₂_lt_B₁)) (mul_pos hB₁_pos hB₂_pos)
  linarith

/-- Raising EUCLIDES proton detection efficiency from `ε_p₁` to `ε_p₂` suppresses `2α2p` (`⁶²Zn`)
leakage quadratically by `((1 - ε_p₁) / (1 - ε_p₂))²`. -/
theorem euclides_2a2p_quadratic_ratio {n_seg : ℕ} (hn : 2 ≤ n_seg)
    {ε_α ε_p₁ ε_p₂ ε_n : ℝ} (n_n : ℕ)
    (hα : ε_α ≠ 0) (hp2 : ε_p₂ ≠ 1) (hn_veto : ε_n ≠ 1) :
    euclidesTwoAlphaGateProb n_seg ε_α ε_p₁ ε_n 2 n_n /
      euclidesTwoAlphaGateProb n_seg ε_α ε_p₂ ε_n 2 n_n =
      ((1 - ε_p₁) / (1 - ε_p₂)) ^ 2 := by
  have hpile : euclidesPileupFactor n_seg ≠ 0 :=
    (lt_of_lt_of_le (by norm_num) (euclides_pileup_factor_bounds hn).1).ne'
  have h1 : 1 - ε_p₂ ≠ 0 := sub_ne_zero.mpr hp2.symm
  have h2 : 1 - ε_n ≠ 0 := sub_ne_zero.mpr hn_veto.symm
  unfold euclidesTwoAlphaGateProb
  field_simp [hα, hpile, h1, h2]

end EuclidesNedaGate

end InfoGeometry.Nuclear.PlungerRDDSAndEuclidesGateBounds

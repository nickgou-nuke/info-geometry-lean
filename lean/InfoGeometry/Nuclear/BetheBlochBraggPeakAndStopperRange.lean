/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace InfoGeometry.Nuclear.BetheBlochBraggPeakAndStopperRange

open MeasureTheory intervalIntegral

/-!
# Bethe–Bloch Bragg Peak and CSDA Stopper Punch-Through Bounds

Formalizes the stopping-power and CSDA range inequalities underlying target/stopper foil
calculations for heavy-ion plunger and DSAM experiments (e.g., $^{64}\mathrm{Ge}$ recoils
entering an $\mathrm{Au}$ stopper foil):

1. **`BetheBlochBraggPeak`**:
   - Scaled Bethe–Bloch electronic stopping function $S_{\mathrm{BB}}(E) = \frac{K}{E}\ln(E / I)$,
   - Positivity above threshold $E > I$,
   - Exact Bragg peak at $E = e \cdot I$ where $S_{\mathrm{BB}}(e I) = K / (e I)$,
   - Global upper bound $S_{\mathrm{BB}}(E) \le K / (e I)$ for all $E > 0$ and strict
     maximality away from $E = e I$.

2. **`CSDAStopperPunchThrough`**:
   - Continuous-slowing-down range integral $R(E_0) = \int_0^{E_0} \frac{1}{S(E)}\,dE$,
   - Interval-additivity splitting remaining range past stopper exit energy $E_{\mathrm{exit}}$,
   - Two-sided range enclosure $E_0 / S_{\max} \le R(E_0) \le E_0 / S_{\min}$,
   - Sufficient thin-foil punch-through criterion $d_{\mathrm{stopper}} < E_0 / S_{\max}
     \implies d_{\mathrm{stopper}} < R(E_0)$.
-/

section BetheBlochBraggPeak

/--
Bethe–Bloch stopping-power form `S_BB(E) = (K / E) * log(E / I)` parametrized by
prefactor `K` and mean excitation scale `I`.
-/
noncomputable def betheBlochStopping (K I E : ℝ) : ℝ :=
  (K / E) * Real.log (E / I)

/-- Positivity of Bethe–Bloch stopping above threshold `I < E`. -/
theorem betheBlochStopping_pos {K I E : ℝ} (hK : 0 < K) (hI : 0 < I) (hIE : I < E) :
    0 < betheBlochStopping K I E := by
  have hE : 0 < E := lt_trans hI hIE
  have hlog : 0 < Real.log (E / I) := Real.log_pos ((one_lt_div hI).mpr hIE)
  unfold betheBlochStopping
  exact mul_pos (div_pos hK hE) hlog

/-- Value of the Bethe–Bloch curve at the exact Bragg peak `E = e * I`. -/
theorem betheBlochStopping_at_braggPeak {K I : ℝ} (hI : 0 < I) :
    betheBlochStopping K I (Real.exp 1 * I) = K / (Real.exp 1 * I) := by
  unfold betheBlochStopping
  rw [mul_div_cancel_right₀ _ hI.ne', Real.log_exp, mul_one]

/-- Global upper bound `S_BB(E) ≤ K / (e * I)` for all `E > 0`. -/
theorem betheBlochStopping_le_braggPeak {K I E : ℝ} (hK : 0 < K) (hI : 0 < I) (hE : 0 < E) :
    betheBlochStopping K I E ≤ K / (Real.exp 1 * I) := by
  set u : ℝ := E / (Real.exp 1 * I)
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hu : 0 < u := div_pos hE (mul_pos hexp_pos hI)
  have hsplit : E / I = Real.exp 1 * u := by
    dsimp [u]
    field_simp [hexp_pos.ne', hI.ne']
  have hlog_eq : Real.log (E / I) = 1 + Real.log u := by
    rw [hsplit, Real.log_mul hexp_pos.ne' hu.ne', Real.log_exp]
  have hlog_le : Real.log (E / I) ≤ u := by
    linarith [Real.log_le_sub_one_of_pos hu]
  have hpre : 0 ≤ K / E := (div_pos hK hE).le
  have hmul : (K / E) * Real.log (E / I) ≤ (K / E) * u :=
    mul_le_mul_of_nonneg_left hlog_le hpre
  have hid : (K / E) * u = K / (Real.exp 1 * I) := by
    dsimp [u]
    field_simp [hE.ne', hexp_pos.ne', hI.ne']
  unfold betheBlochStopping
  linarith

/-- Strict maximality of the Bragg peak `E = e * I` among all `E > 0`. -/
theorem betheBlochStopping_strictMax_braggPeak {K I E : ℝ}
    (hK : 0 < K) (hI : 0 < I) (hE : 0 < E) (hne : E ≠ Real.exp 1 * I) :
    betheBlochStopping K I E < K / (Real.exp 1 * I) := by
  set u : ℝ := E / (Real.exp 1 * I)
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hu : 0 < u := div_pos hE (mul_pos hexp_pos hI)
  have hu_ne : u ≠ 1 := by
    intro hu1
    apply hne
    have hEeq : E = u * (Real.exp 1 * I) := by
      dsimp [u]
      field_simp [hexp_pos.ne', hI.ne']
    rw [hu1, one_mul] at hEeq
    exact hEeq
  have hlog_ne : Real.log u ≠ 0 := by
    intro hlog0
    apply hu_ne
    rw [← Real.exp_log hu, hlog0, Real.exp_zero]
  have hlt_exp : Real.log u + 1 < u := by
    have hs := Real.add_one_lt_exp hlog_ne
    rwa [Real.exp_log hu] at hs
  have hsplit : E / I = Real.exp 1 * u := by
    dsimp [u]
    field_simp [hexp_pos.ne', hI.ne']
  have hlog_eq : Real.log (E / I) = 1 + Real.log u := by
    rw [hsplit, Real.log_mul hexp_pos.ne' hu.ne', Real.log_exp]
  have hlog_lt : Real.log (E / I) < u := by linarith
  have hpre : 0 < K / E := div_pos hK hE
  have hmul : (K / E) * Real.log (E / I) < (K / E) * u :=
    mul_lt_mul_of_pos_left hlog_lt hpre
  have hid : (K / E) * u = K / (Real.exp 1 * I) := by
    dsimp [u]
    field_simp [hE.ne', hexp_pos.ne', hI.ne']
  unfold betheBlochStopping
  linarith

end BetheBlochBraggPeak

section CSDAStopperPunchThrough

/-- Continuous-slowing-down range `R(E₀) = ∫ E in 0..E₀, 1 / S E` for stopping power `S`. -/
noncomputable def csdaRange (S : ℝ → ℝ) (E₀ : ℝ) : ℝ :=
  ∫ E in (0 : ℝ)..E₀, 1 / S E

/-- Zero initial kinetic energy has zero CSDA range. -/
theorem csdaRange_zero (S : ℝ → ℝ) : csdaRange S 0 = 0 := by
  unfold csdaRange
  exact integral_same

/-- Additivity of CSDA range decomposition at residual stopper-exit energy `E_exit`. -/
theorem csdaRange_add_exit {S : ℝ → ℝ} {E_exit E₀ : ℝ}
    (h₁ : IntervalIntegrable (fun E => 1 / S E) volume 0 E_exit)
    (h₂ : IntervalIntegrable (fun E => 1 / S E) volume E_exit E₀) :
    csdaRange S E₀ = csdaRange S E_exit + ∫ E in E_exit..E₀, 1 / S E := by
  unfold csdaRange
  exact (integral_add_adjacent_intervals h₁ h₂).symm

/-- Lower range bound `E₀ / S_max ≤ csdaRange S E₀` under uniform upper stopping bound `S ≤ S_max`. -/
theorem csdaRange_ge_of_upper_bound {S : ℝ → ℝ} {E₀ S_max : ℝ}
    (hE₀ : 0 ≤ E₀) (hInt : IntervalIntegrable (fun E => 1 / S E) volume 0 E₀)
    (hSmax : 0 < S_max) (hS : ∀ E ∈ Set.Icc 0 E₀, 0 < S E ∧ S E ≤ S_max) :
    E₀ / S_max ≤ csdaRange S E₀ := by
  have hmono : ∀ E ∈ Set.Icc 0 E₀, (1 / S_max : ℝ) ≤ 1 / S E := by
    intro E hE
    have hpos : 0 < S E := (hS E hE).1
    have hle : S E ≤ S_max := (hS E hE).2
    have hdiff : 1 / S E - 1 / S_max = (S_max - S E) / (S E * S_max) := by
      field_simp [hpos.ne', hSmax.ne']
    have hnonneg : 0 ≤ 1 / S E - 1 / S_max := by
      rw [hdiff]
      exact div_nonneg (sub_nonneg.mpr hle) (mul_pos hpos hSmax).le
    linarith
  have hcmp := intervalIntegral.integral_mono_on hE₀
    (intervalIntegrable_const (c := 1 / S_max)) hInt hmono
  rw [intervalIntegral.integral_const, smul_eq_mul] at hcmp
  have heq : (E₀ - 0) * (1 / S_max) = E₀ / S_max := by ring
  rw [heq] at hcmp
  exact hcmp

/-- Upper range bound `csdaRange S E₀ ≤ E₀ / S_min` under uniform lower stopping bound `S_min ≤ S`. -/
theorem csdaRange_le_of_lower_bound {S : ℝ → ℝ} {E₀ S_min : ℝ}
    (hE₀ : 0 ≤ E₀) (hInt : IntervalIntegrable (fun E => 1 / S E) volume 0 E₀)
    (hSmin : 0 < S_min) (hS : ∀ E ∈ Set.Icc 0 E₀, S_min ≤ S E) :
    csdaRange S E₀ ≤ E₀ / S_min := by
  have hmono : ∀ E ∈ Set.Icc 0 E₀, 1 / S E ≤ (1 / S_min : ℝ) := by
    intro E hE
    have hle : S_min ≤ S E := hS E hE
    have hpos : 0 < S E := lt_of_lt_of_le hSmin hle
    have hdiff : 1 / S_min - 1 / S E = (S E - S_min) / (S E * S_min) := by
      field_simp [hpos.ne', hSmin.ne']
    have hnonneg : 0 ≤ 1 / S_min - 1 / S E := by
      rw [hdiff]
      exact div_nonneg (sub_nonneg.mpr hle) (mul_pos hpos hSmin).le
    linarith
  have hcmp := intervalIntegral.integral_mono_on hE₀
    hInt (intervalIntegrable_const (c := 1 / S_min)) hmono
  rw [intervalIntegral.integral_const, smul_eq_mul] at hcmp
  have heq : (E₀ - 0) * (1 / S_min) = E₀ / S_min := by ring
  rw [heq] at hcmp
  exact hcmp

/-- Thin-foil punch-through criterion: `d_stopper < E₀ / S_max` guarantees `d_stopper < csdaRange S E₀`. -/
theorem stopper_punch_through_of_thin_foil {S : ℝ → ℝ} {E₀ S_max d_stopper : ℝ}
    (hE₀ : 0 ≤ E₀) (hInt : IntervalIntegrable (fun E => 1 / S E) volume 0 E₀)
    (hSmax : 0 < S_max) (hS : ∀ E ∈ Set.Icc 0 E₀, 0 < S E ∧ S E ≤ S_max)
    (hthin : d_stopper < E₀ / S_max) :
    d_stopper < csdaRange S E₀ :=
  lt_of_lt_of_le hthin (csdaRange_ge_of_upper_bound hE₀ hInt hSmax hS)

end CSDAStopperPunchThrough

end InfoGeometry.Nuclear.BetheBlochBraggPeakAndStopperRange

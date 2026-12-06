/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Arithmetic.WeightedMangoldtSmoothing

/-!
# Weighted Mangoldt bounds in logarithmic coordinates

The logarithmic profile is the actual normalized weighted smoothing
`G(exp t) / exp t`.  Its finite prefix formula and its relation to the existing
`centeredRemainder` are identities, with no arithmetic cancellation premise.

The growth theorems identify real-cutoff power bounds with exponential bounds
in `t = log x`, preserving the fixed sign and the multiplicative constant.
Passing from `G` to its normalized profile shifts the exponent by one.  Only
the integer-cutoff equivalences need the existing interpolation hypotheses.

These are equivalences of explicit growth hypotheses.  In particular a
one-sided bound is not promoted to an absolute-value or integrability estimate.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.WeightedMangoldtSmoothing

/-- The normalized centered smoothing in the additive logarithmic coordinate. -/
def logRemainder (a : ℕ → ℝ) (κ β t : ℝ) : ℝ :=
  centeredSmoothing a κ β (Real.exp t) / Real.exp t

theorem logRemainder_eq_centeredRemainder (a : ℕ → ℝ) (κ β t : ℝ) :
    logRemainder a κ β t = centeredRemainder a κ β (Real.exp t) :=
  centeredSmoothing_div_eq_centeredRemainder a κ β (Real.exp t) (Real.exp_ne_zero t)

/-- The logarithmic coordinate linearizes the centering term exactly. -/
theorem logRemainder_eq_prefix (a : ℕ → ℝ) (κ β t : ℝ) :
    logRemainder a κ β t =
      harmonicPrefix a ⌊Real.exp t⌋₊ - coefficientPrefix a ⌊Real.exp t⌋₊ / Real.exp t -
        κ * t + β := by
  rw [logRemainder_eq_centeredRemainder, centeredRemainder,
    normalizedSmoothing_eq_harmonic_sub_prefix, Real.log_exp]

/-- At a positive cutoff, normalization lowers the exponential growth rate by one. -/
theorem centeredSmoothing_exp_bound_iff_logRemainder
    (a : ℕ → ℝ) (κ β sign C alpha t : ℝ) :
    sign * centeredSmoothing a κ β (Real.exp t) ≤ C * Real.exp (alpha * t) ↔
      sign * logRemainder a κ β t ≤ C * Real.exp ((alpha - 1) * t) := by
  have hpow (r : ℝ) : (Real.exp t) ^ r = Real.exp (r * t) := by
    rw [← Real.exp_mul, mul_comm]
  simpa only [logRemainder_eq_centeredRemainder, hpow] using
    centeredSmoothing_power_bound_iff a κ β sign C alpha (Real.exp t) (Real.exp_pos t)

/-- An eventual fixed-sign exponential bound on the actual logarithmic profile. -/
def LogRemainderExpBound (a : ℕ → ℝ) (κ β sign exponent : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ t₀ : ℝ, 0 ≤ t₀ ∧
    ∀ t : ℝ, t₀ ≤ t → sign * logRemainder a κ β t ≤ C * Real.exp (exponent * t)

/-- Real power bounds and logarithmic exponential bounds use the same constant.
The cutoff changes by `t₀ = log x₀` or `x₀ = exp t₀`. -/
theorem realRemainderPowerBound_iff_log
    (a : ℕ → ℝ) (κ β sign exponent : ℝ) :
    RealRemainderPowerBound a κ β sign exponent ↔
      LogRemainderExpBound a κ β sign exponent := by
  constructor
  · rintro ⟨C, hC, x₀, hx₀, hbound⟩
    have hx₀pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one hx₀
    refine ⟨C, hC, Real.log x₀, Real.log_nonneg hx₀, ?_⟩
    intro t ht
    have hcut : x₀ ≤ Real.exp t := by
      simpa only [Real.exp_log hx₀pos] using Real.exp_le_exp.mpr ht
    have hpow : (Real.exp t) ^ exponent = Real.exp (exponent * t) := by
      rw [← Real.exp_mul, mul_comm]
    rw [logRemainder_eq_centeredRemainder, ← hpow]
    exact hbound (Real.exp t) hcut
  · rintro ⟨C, hC, t₀, ht₀, hbound⟩
    refine ⟨C, hC, Real.exp t₀, ?_, ?_⟩
    · simpa only [Real.exp_zero] using Real.exp_le_exp.mpr ht₀
    · intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos t₀) hx
      have hcut : t₀ ≤ Real.log x := by
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos t₀) hx
      have h := hbound (Real.log x) hcut
      rw [logRemainder_eq_centeredRemainder, Real.exp_log hxpos] at h
      have hpow : x ^ exponent = Real.exp (exponent * Real.log x) := by
        rw [Real.rpow_def_of_pos hxpos, mul_comm]
      simpa only [← hpow] using h

/-- Exact normalization followed by the logarithmic coordinate change. -/
theorem realCenteredPowerBound_iff_log
    (a : ℕ → ℝ) (κ β sign alpha : ℝ) :
    RealCenteredPowerBound a κ β sign alpha ↔
      LogRemainderExpBound a κ β sign (alpha - 1) :=
  (realCenteredPowerBound_iff_remainder a κ β sign alpha).trans
    (realRemainderPowerBound_iff_log a κ β sign (alpha - 1))

/-- The integer-to-logarithmic bridge retains every interpolation hypothesis. -/
theorem integerCenteredPowerBound_iff_log
    (a : ℕ → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (β : ℝ) {sign alpha : ℝ}
    (hsign : sign = 1 ∨ sign = -1) (halpha : 0 ≤ alpha) :
    IntegerCenteredPowerBound a κ β sign alpha ↔
      LogRemainderExpBound a κ β sign (alpha - 1) :=
  (integerCenteredPowerBound_iff_remainder a hκ β hsign halpha).trans
    (realRemainderPowerBound_iff_log a κ β sign (alpha - 1))

/-- A larger exponential rate weakens the same fixed-sign bound. -/
theorem logRemainderExpBound_mono (a : ℕ → ℝ) (κ β sign : ℝ)
    {exponent larger : ℝ} (hle : exponent ≤ larger)
    (h : LogRemainderExpBound a κ β sign exponent) :
    LogRemainderExpBound a κ β sign larger := by
  obtain ⟨C, hC, t₀, ht₀, hbound⟩ := h
  refine ⟨C, hC, t₀, ht₀, ?_⟩
  intro t ht
  exact (hbound t ht).trans
    (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (ht₀.trans ht))) hC)

/-- Any strictly larger exponent absorbs the multiplicative constant into an
explicitly later cutoff.  The proof works for a fixed one-sided sign. -/
theorem logRemainder_unit_exp_bound_of_lt
    (a : ℕ → ℝ) (κ β sign : ℝ) {exponent larger : ℝ}
    (hlt : exponent < larger) (h : LogRemainderExpBound a κ β sign exponent) :
    ∃ t₁ : ℝ, 0 ≤ t₁ ∧ ∀ t : ℝ, t₁ ≤ t →
      sign * logRemainder a κ β t ≤ Real.exp (larger * t) := by
  obtain ⟨C, _hC, t₀, ht₀, hbound⟩ := h
  let delta := larger - exponent
  have hdelta : 0 < delta := sub_pos.mpr hlt
  refine ⟨max t₀ (C / delta), ht₀.trans (le_max_left _ _), ?_⟩
  intro t ht
  have hCmul : C ≤ delta * t := by
    have hcut : C / delta ≤ t := (le_max_right _ _).trans ht
    simpa only [mul_comm] using (div_le_iff₀ hdelta).mp hcut
  have hCexp : C ≤ Real.exp (delta * t) := by
    linarith [Real.add_one_le_exp (delta * t)]
  calc
    sign * logRemainder a κ β t ≤ C * Real.exp (exponent * t) :=
      hbound t ((le_max_left _ _).trans ht)
    _ ≤ Real.exp (delta * t) * Real.exp (exponent * t) :=
      mul_le_mul_of_nonneg_right hCexp (Real.exp_pos _).le
    _ = Real.exp (larger * t) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [delta]
      ring

/-- The sign is fixed before the positive epsilon is quantified. -/
def LogRemainderSqrtBound (a : ℕ → ℝ) (κ β sign : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → LogRemainderExpBound a κ β sign (ε - (1 : ℝ) / 2)

theorem realRemainderSqrtBound_iff_log (a : ℕ → ℝ) (κ β sign : ℝ) :
    RealRemainderSqrtBound a κ β sign ↔ LogRemainderSqrtBound a κ β sign := by
  constructor
  · intro h ε hε
    exact (realRemainderPowerBound_iff_log a κ β sign (ε - (1 : ℝ) / 2)).mp (h ε hε)
  · intro h ε hε
    exact (realRemainderPowerBound_iff_log a κ β sign (ε - (1 : ℝ) / 2)).mpr (h ε hε)

/-- Integer square-root-plus-epsilon growth is exactly the corresponding
logarithmic exponential-growth hypothesis, under the existing chord control. -/
theorem integerCenteredSqrtBound_iff_log
    (a : ℕ → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (β : ℝ) {sign : ℝ}
    (hsign : sign = 1 ∨ sign = -1) :
    IntegerCenteredSqrtBound a κ β sign ↔ LogRemainderSqrtBound a κ β sign :=
  (integerCenteredSqrtBound_iff_remainder a hκ β hsign).trans
    (realRemainderSqrtBound_iff_log a κ β sign)

/-- Epsilon slack absorbs the unknown constant, giving the unit-coefficient
exponential envelope used by a one-sided Laplace/Landau estimate. -/
theorem logRemainderSqrtBound_iff_unit_exp_bound
    (a : ℕ → ℝ) (κ β sign : ℝ) :
    LogRemainderSqrtBound a κ β sign ↔
      ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
        sign * logRemainder a κ β t ≤ Real.exp ((ε - (1 : ℝ) / 2) * t) := by
  constructor
  · intro h ε hε
    exact logRemainder_unit_exp_bound_of_lt a κ β sign
      (by linarith : ε / 2 - (1 : ℝ) / 2 < ε - (1 : ℝ) / 2)
      (h (ε / 2) (half_pos hε))
  · intro h ε hε
    obtain ⟨t₀, ht₀, hbound⟩ := h ε hε
    refine ⟨1, zero_le_one, t₀, ht₀, ?_⟩
    intro t ht
    simpa only [one_mul] using hbound t ht

/-- The native square-root-plus-epsilon predicate supplies the precise
eventual exponential envelope at every `sigma > 1/2`.

This supplies only the growth premise of a Landau argument.  Polar
continuation and residue-sign conditions are separate analytic obligations. -/
theorem realRemainderSqrtBound_eventually_log_envelope
    (a : ℕ → ℝ) (κ β sign : ℝ) (h : RealRemainderSqrtBound a κ β sign)
    {sigma : ℝ} (hsigma : (1 : ℝ) / 2 < sigma) :
    ∀ᶠ t : ℝ in Filter.atTop,
      sign * logRemainder a κ β t ≤ Real.exp ((sigma - 1) * t) := by
  have hlog := (realRemainderSqrtBound_iff_log a κ β sign).mp h
  have hunit := (logRemainderSqrtBound_iff_unit_exp_bound a κ β sign).mp hlog
  obtain ⟨t₀, _ht₀, hbound⟩ := hunit (sigma - (1 : ℝ) / 2) (sub_pos.mpr hsigma)
  apply Filter.eventually_atTop.mpr
  refine ⟨t₀, ?_⟩
  intro t ht
  have hexponent : sigma - (1 : ℝ) / 2 - (1 : ℝ) / 2 = sigma - 1 := by ring
  simpa only [hexponent] using hbound t ht

end InfoGeometry.Arithmetic.WeightedMangoldtSmoothing

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
# The unconditional wave core of Riemann's explicit formula

For a non-trivial zero `ρ = β + iγ` of the Riemann zeta function and a real
`x > 0`, the complex power `x^ρ = exp(ρ · log x)` is one oscillatory term of
the explicit formula.  Because zeros come in complex-conjugate pairs, the two
terms combine into a single **real cosine wave** whose

- frequency is the imaginary part `γ = ρ.im` (pitch in `log x`),
- amplitude envelope is `x^β = x^(ρ.re)` with `1/|ρ|` damping,
- and whose magnitude is capped by `2 x^β / |ρ|`.

This file proves the *unconditional* algebraic core (no Riemann Hypothesis):

1. `x^(star ρ) = star (x^ρ)` — the conjugate symmetry of the power.
2. the conjugate pair sum is real and equals `2 · Re(x^ρ/ρ)`;
3. `|x^ρ| = x^(ρ.re)` — the amplitude envelope;
4. the pair-sum magnitude bound `|x^ρ/ρ + x^(star ρ)/star ρ| ≤ 2 x^(ρ.re)/|ρ|`;
5. the Riemann-Hypothesis cap: `ρ.re = 1/2 ⇒ |pair sum| ≤ 2 sqrt(x)/|ρ|`.

The full residue identity `ψ₀(x) = x − Σ_ρ x^ρ/ρ − log(2π) − ½ log(1 − x^{-2})`
requires Perron's formula and the residue theorem and is **not** claimed here.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.ZetaWaveCore

open Complex

/-- The complex power `x^ρ = exp(ρ · log x)` for real `x > 0`. -/
def cpow (ρ : ℂ) (x : ℝ) : ℂ := Complex.exp (ρ * (Real.log x : ℂ))

/-- Conjugate symmetry of the power: `x^(star ρ) = star (x^ρ)`. -/
theorem cpow_conj (ρ : ℂ) (x : ℝ) :
    cpow (star ρ) x = star (cpow ρ x) := by
  simp only [cpow]
  rw [show star ρ * (Real.log x : ℂ) = star (ρ * (Real.log x : ℂ)) by
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal]]
  simp only [Complex.star_def]
  exact Complex.exp_conj _

/-- The amplitude envelope `|x^ρ| = x^(ρ.re)`. -/
theorem cpow_norm (ρ : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖cpow ρ x‖ = x ^ ρ.re := by
  rw [cpow, Complex.norm_exp]
  rw [show (ρ * (Real.log x : ℂ)).re = ρ.re * Real.log x by simp [mul_re]]
  simpa [mul_comm] using (Real.rpow_def_of_pos hx ρ.re).symm

/-- A conjugate pair of terms sums to twice the real part. -/
theorem pairSum_eq_two_re (ρ : ℂ) (x : ℝ) :
    cpow ρ x / ρ + cpow (star ρ) x / star ρ =
      ((2 * (cpow ρ x / ρ).re : ℝ) : ℂ) := by
  rw [cpow_conj ρ x]
  have hdiv : star (cpow ρ x) / star ρ = star (cpow ρ x / ρ) := by simp
  rw [hdiv]
  simpa only [Complex.star_def] using Complex.add_conj (cpow ρ x / ρ)

/-- Magnitude bound for a single conjugate-pair wave. -/
theorem pairSum_norm_le (ρ : ℂ) (hρ : ρ ≠ 0) {x : ℝ} (hx : 0 < x) :
    ‖cpow ρ x / ρ + cpow (star ρ) x / star ρ‖ ≤
      2 * x ^ ρ.re / ‖ρ‖ := by
  rw [pairSum_eq_two_re ρ x]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hnorm : ‖cpow ρ x‖ = x ^ ρ.re := cpow_norm ρ hx
  have hdiv : ‖cpow ρ x / ρ‖ = x ^ ρ.re / ‖ρ‖ := by
    rw [norm_div, hnorm]
  have hre : |(cpow ρ x / ρ).re| ≤ ‖cpow ρ x / ρ‖ := Complex.abs_re_le_norm _
  rw [hdiv] at hre
  have hρn : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  rw [le_div_iff₀ hρn]
  have hmul := mul_le_mul_of_nonneg_right hre (norm_nonneg ρ)
  have hmul' : |(cpow ρ x / ρ).re| * ‖ρ‖ ≤ x ^ ρ.re := by
    simpa only [div_mul_cancel₀ (x ^ ρ.re) (ne_of_gt hρn)] using hmul
  nlinarith

/-- Riemann-Hypothesis amplitude cap: on the critical line the wave is
`O(sqrt x)`. -/
theorem pairSum_norm_le_sqrt (ρ : ℂ) (hρ : ρ ≠ 0) (hβ : ρ.re = 1 / 2)
    {x : ℝ} (hx : 0 < x) :
    ‖cpow ρ x / ρ + cpow (star ρ) x / star ρ‖ ≤
      2 * Real.sqrt x / ‖ρ‖ := by
  have hpow : x ^ (1 / 2 : ℝ) = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
  calc
    ‖cpow ρ x / ρ + cpow (star ρ) x / star ρ‖ ≤ 2 * x ^ ρ.re / ‖ρ‖ :=
      pairSum_norm_le ρ hρ hx
    _ = 2 * Real.sqrt x / ‖ρ‖ := by rw [hβ, hpow]

end InfoGeometry.Canonical.ZetaWaveCore
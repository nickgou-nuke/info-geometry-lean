/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import InfoGeometry.Canonical.CayleyCriticalLineCircleBridge

/-!
# Direct Mathlib zeta and Lee--Yang Cayley bridge

This module reformulates Mathlib's concrete `RiemannHypothesis` statement in
the critical strip, for the completed zeta function, and in the existing
Lee--Yang Cayley coordinate. It does not prove RH. The finite Lee--Yang and
LogCFT owners remain separate: passing from their finite results to completed
zeta zeros still requires a convergence/zero-transfer witness.
-/

noncomputable section

namespace InfoGeometry.Canonical.PrimeLeeYangMathlibZetaBridge

open Complex
open InfoGeometry.Canonical.CayleyCriticalLineCircleBridge

/-- A nontrivial zero of `riemannZeta` lies in the open critical strip. -/
theorem re_mem_strip_of_nontrivial {s : ℂ} (hz : riemannZeta s = 0)
    (ht : ¬ ∃ n : ℕ, s = -2 * (n + 1)) (h1 : s ≠ 1) :
    0 < s.re ∧ s.re < 1 := by
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    by_cases h0 : s = 0
    · subst h0
      rw [riemannZeta_zero] at hz
      norm_num at hz
    · let w : ℂ := 1 - s
      have hw_re : 1 ≤ w.re := by
        simp only [w, Complex.sub_re, Complex.one_re]
        linarith
      have hw_ne : w ≠ 0 := by
        intro h
        rw [h, Complex.zero_re] at hw_re
        linarith
      have hζw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re hw_re
      have hΛw : completedRiemannZeta w ≠ 0 := by
        rw [riemannZeta_def_of_ne_zero hw_ne] at hζw
        exact fun hzero => hζw (by rw [hzero, zero_div])
      have hΛs : completedRiemannZeta s ≠ 0 := by
        simpa [w, completedRiemannZeta_one_sub s] using hΛw
      rw [riemannZeta_def_of_ne_zero h0] at hz
      have hΓs : s.Gammaℝ = 0 := by
        by_contra hne
        exact hΛs (by
          calc completedRiemannZeta s =
                (completedRiemannZeta s / s.Gammaℝ) * s.Gammaℝ :=
                  (div_mul_cancel₀ _ hne).symm
            _ = 0 := by rw [hz, zero_mul])
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hΓs
      rcases n with _ | m
      · exact h0 (by simpa using hn)
      · exact ht ⟨m, by rw [hn]; push_cast; ring⟩
  · by_contra hge
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hz

/-- Mathlib's RH statement is equivalent to the critical-strip zero statement. -/
theorem riemannHypothesis_iff_strip :
    RiemannHypothesis ↔
      ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2 := by
  constructor
  · intro hRH s hs0 hs1 hz
    have htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by
        simp [Complex.mul_re, Complex.add_re]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hs_ne1 : s ≠ 1 := by
      intro h
      rw [h, Complex.one_re] at hs1
      exact lt_irrefl 1 hs1
    exact hRH s hz htriv hs_ne1
  · intro hstrip s hz ht h1
    obtain ⟨hs0, hs1⟩ := re_mem_strip_of_nontrivial hz ht h1
    exact hstrip s hs0 hs1 hz

/-- In the critical strip, zeros of completed zeta and zeta coincide. -/
theorem riemannHypothesis_iff_completedRiemannZeta :
    RiemannHypothesis ↔
      ∀ s : ℂ, 0 < s.re → s.re < 1 → completedRiemannZeta s = 0 → s.re = 1 / 2 := by
  rw [riemannHypothesis_iff_strip]
  constructor
  · intro hcomp s hs0 hs1 hΛ
    have hs_ne : s ≠ 0 := by
      intro h
      rw [h, Complex.zero_re] at hs0
      exact lt_irrefl 0 hs0
    have hζ : riemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hs_ne, hΛ, zero_div]
    exact hcomp s hs0 hs1 hζ
  · intro hζ s hs0 hs1 hzero
    have hs_ne : s ≠ 0 := by
      intro h
      rw [h, Complex.zero_re] at hs0
      exact lt_irrefl 0 hs0
    have hΓ : s.Gammaℝ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs0
    have hΛ : completedRiemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hs_ne] at hzero
      exact (div_eq_zero_iff.mp hzero).resolve_right hΓ
    exact hζ s hs0 hs1 hΛ

/--
Mathlib's RH statement is equivalent to unit-circle localization of completed
zeta zeros in the open strip, expressed in the repository's canonical Cayley
coordinate `z = s / (1 - s)`. The equivalence is conditional on the same
completed-zeta zeros; no finite polynomial convergence is inferred here.
-/
theorem riemannHypothesis_iff_cayley_unitCircle :
    RiemannHypothesis ↔
      ∀ z : ℂ, 1 + z ≠ 0 →
        0 < (cayleyToTemperature z).re → (cayleyToTemperature z).re < 1 →
        completedRiemannZeta (cayleyToTemperature z) = 0 → OnLeeYangCircle z := by
  rw [riemannHypothesis_iff_completedRiemannZeta]
  constructor
  · intro hRH z hzden hs0 hs1 hΛ
    have hline : OnCriticalLine (cayleyToTemperature z) :=
      hRH (cayleyToTemperature z) hs0 hs1 hΛ
    have hcirc := cayleyToFugacity_mem_unitCircle_of_criticalLine
      (cayleyToTemperature z) hline
    rw [cayleyToFugacity_cayleyToTemperature z hzden] at hcirc
    exact hcirc
  · intro hcircle s hs0 hs1 hΛ
    have hsne : 1 - s ≠ 0 := by
      intro h
      have hre : s.re = 1 := by
        have := congrArg Complex.re h
        simp only [Complex.sub_re, Complex.one_re] at this
        simp only [Complex.zero_re] at this
        linarith
      linarith
    let z := cayleyToFugacity s
    have hzden : 1 + z ≠ 0 := by
      have hrewrite : 1 + s / (1 - s) = 1 / (1 - s) := by
        field_simp [hsne]
        ring
      rw [show z = s / (1 - s) by rfl, hrewrite]
      exact one_div_ne_zero hsne
    have hinv : cayleyToTemperature z = s := by
      dsimp [z]
      exact cayleyToTemperature_cayleyToFugacity s hsne
    have hroot := hcircle z hzden (by simpa [hinv] using hs0)
      (by simpa [hinv] using hs1) (by simpa [hinv] using hΛ)
    have hzre : z.re ≠ -1 := by
      intro h
      apply hzden
      have hz : z = -1 := by
        change Complex.normSq z = 1 at hroot
        rw [Complex.normSq_apply] at hroot
        have him : z.im = 0 := by nlinarith [hroot, h]
        apply Complex.ext
        · exact h
        · simp [him]
      rw [hz]
      norm_num
    have hline : OnCriticalLine (cayleyToTemperature z) :=
      cayleyToTemperature_mem_criticalLine_of_unitCircle z hroot hzre
    simpa [hinv, OnCriticalLine] using hline

/--
For a real prime-base `p > 1`, the fugacity `(p : ℂ)^(1/2-s)` has unit norm
exactly on the critical line.
-/
theorem primeFugacity_unitCircle_iff_criticalLine {p : ℕ} (hp : 2 ≤ p) (s : ℂ) :
    ‖(p : ℂ) ^ (1 / 2 - s)‖ = 1 ↔ s.re = 1 / 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hp_cast : (p : ℂ) = ((p : ℝ) : ℂ) := by norm_cast
  rw [hp_cast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.sub_re,
    show (1 / 2 : ℂ).re = 1 / 2 by norm_num]
  constructor
  · intro hnorm
    have hpow : (p : ℝ) ^ (1 / 2 - s.re) = (p : ℝ) ^ (0 : ℝ) := by
      simpa using hnorm
    have hexp : 1 / 2 - s.re = 0 :=
      (Real.rpow_right_inj hp_pos hp_gt1.ne').mp hpow
    linarith
  · intro hs
    rw [hs, sub_self, Real.rpow_zero]

end InfoGeometry.Canonical.PrimeLeeYangMathlibZetaBridge

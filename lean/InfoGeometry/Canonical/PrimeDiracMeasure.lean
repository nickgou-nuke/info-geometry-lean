/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.PrimeGibbsInfiniteLimit
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.PrimeDiracMeasure
open MeasureTheory ArithmeticFunction ArithmeticDirichletSusceptibility
open scoped ENNReal ArithmeticFunction

def logLength (n : ℕ) : ℝ := Real.log (n : ℝ)
def primeComb : Measure ℝ :=
  Measure.sum (fun n : ℕ => ENNReal.ofReal (Λ n) • Measure.dirac (logLength n))

theorem comb_lintegral (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂primeComb = ∑' n : ℕ, ENNReal.ofReal (Λ n) * f (logLength n) := by
  rw [primeComb, lintegral_sum_measure]
  congr with n
  rw [lintegral_smul_measure, lintegral_dirac]
  rfl

theorem comb_integral (f : ℝ → ℝ) :
    ∫ x, f x ∂primeComb = ∑' n : ℕ, Λ n * f (logLength n) := by
  unfold primeComb
  rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  simp [ENNReal.toReal_ofReal, vonMangoldt_nonneg, smul_eq_mul]

theorem comb_integrable_iff (f : ℝ → ℝ) :
    Integrable f primeComb ↔ Summable (fun n : ℕ => Λ n * ‖f (logLength n)‖) := by
  unfold primeComb
  rw [integrable_sum_dirac_iff (fun _ => ENNReal.ofReal_ne_top)]
  simp [ENNReal.toReal_ofReal, vonMangoldt_nonneg]

/-- The exponentially dense comb is nonetheless locally finite. -/
theorem comb_Iic_finite (B : ℝ) : primeComb (Set.Iic B) < ∞ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp B)
  rw [primeComb, Measure.sum_apply _ measurableSet_Iic]
  rw [tsum_eq_sum (s := Finset.range N)]
  · apply ENNReal.sum_lt_top.mpr
    intro n hn
    rw [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Iic]
    rw [Set.indicator_apply]
    split_ifs <;> simp
  · intro n hn
    have hn' : N ≤ n := Nat.not_lt.mp (fun h => hn (Finset.mem_range.mpr h))
    have hne : 0 < (n : ℝ) := lt_trans (Real.exp_pos B) (lt_of_lt_of_le hN (by exact_mod_cast hn'))
    have hl : B < logLength n := by
      unfold logLength
      rw [← Real.exp_lt_exp, Real.exp_log hne]
      exact lt_of_lt_of_le hN (by exact_mod_cast hn')
    rw [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Iic]
    simp [Set.mem_Iic, not_le.mpr hl]

instance primeComb_locallyFinite : IsLocallyFiniteMeasure primeComb where
  finiteAtNhds x := ⟨Set.Iic (x+1), Filter.mem_of_superset (Iio_mem_nhds (show x < x+1 by linarith)) (fun y hy => Set.mem_Iic.mpr (le_of_lt (Set.mem_Iio.mp hy))),
    comb_Iic_finite (x+1)⟩

/-- The cumulative mass at log X is exactly the discrete Chebyshev sum. -/
theorem comb_chebyshev (X : ℕ) (hX : 0 < X) :
    primeComb (Set.Iic (Real.log (X : ℝ))) =
      ∑ n ∈ Finset.range (X+1), ENNReal.ofReal (Λ n) := by
  rw [primeComb, Measure.sum_apply _ measurableSet_Iic]
  rw [tsum_eq_sum (s := Finset.range (X+1))]
  · apply Finset.sum_congr rfl
    intro n hn
    by_cases h0 : n=0
    · subst n; simp
    · have hnx : n ≤ X := by
        have := Finset.mem_range.mp hn
        omega
      have hl : logLength n ≤ Real.log (X : ℝ) := by
        unfold logLength
        exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0) (by exact_mod_cast hnx)
      rw [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Iic]
      simp [Set.mem_Iic, hl]
  · intro n hn
    have hnx : X < n := by
      have h : ¬ n < X+1 := fun hh => hn (Finset.mem_range.mpr hh)
      omega
    have hl : Real.log (X : ℝ) < logLength n := by
      unfold logLength
      exact Real.log_lt_log (by exact_mod_cast hX) (by exact_mod_cast hnx)
    rw [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Iic]
    simp [Set.mem_Iic, not_le.mpr hl]

theorem prime_power_length_atom (p m : ℕ) (hp : p.Prime) (hm : m ≠ 0) :
    logLength (p^m) = (m : ℝ)*Real.log (p : ℝ) ∧ Λ (p^m) = Real.log (p : ℝ) := by
  constructor
  · simp [logLength, Nat.cast_pow, Real.log_pow]
  · rw [vonMangoldt_apply_pow hm, vonMangoldt_apply_prime hp]

def laplaceTest (β x : ℝ) : ℝ := Real.exp (-β*x)
def susceptibilityTest (β x : ℝ) : ℝ := x * laplaceTest β x

theorem term_laplace (β : ℝ) (n : ℕ) :
    LSeries.term mangoldtSequence (β : ℂ) n =
      ((Λ n * laplaceTest β (logLength n) : ℝ) : ℂ) := by
  by_cases hn : n=0
  · subst n; simp [LSeries.term, laplaceTest, logLength]
  · rw [LSeries.term_of_ne_zero hn, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn),
      ← Complex.natCast_log]
    unfold mangoldtSequence complexSequence laplaceTest logLength
    push_cast
    rw [show - (β : ℂ) * Complex.log (n : ℂ) = -(Complex.log (n : ℂ) * (β : ℂ)) by ring, Complex.exp_neg, div_eq_mul_inv]

theorem term_susceptibility (β : ℝ) (n : ℕ) :
    LSeries.term (LSeries.logMul mangoldtSequence) (β : ℂ) n =
      ((Λ n * susceptibilityTest β (logLength n) : ℝ) : ℂ) := by
  by_cases hn : n=0
  · subst n; simp [LSeries.term, susceptibilityTest, laplaceTest, logLength]
  · rw [LSeries.term_of_ne_zero hn, LSeries.logMul, ← Complex.natCast_log,
      mul_div_assoc, ← LSeries.term_of_ne_zero hn, term_laplace]
    unfold susceptibilityTest logLength
    push_cast
    ring

theorem laplace_integrable (β : ℝ) (hβ : 1 < β) :
    Integrable (laplaceTest β) primeComb := by
  rw [comb_integrable_iff]
  have h := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (β : ℂ)) (by simpa using hβ))
  change Summable (LSeries.term mangoldtSequence (β : ℂ)) at h
  have hr := Complex.reCLM.summable h
  convert hr using 1
  funext n
  rw [Complex.reCLM_apply, term_laplace, Complex.ofReal_re, Real.norm_eq_abs, abs_of_pos (show 0 < laplaceTest β (logLength n) from Real.exp_pos _)]

theorem susceptibility_integrable (β : ℝ) (hβ : 1 < β) :
    Integrable (susceptibilityTest β) primeComb := by
  rw [comb_integrable_iff]
  have h := zeta_susceptibility_summable β hβ
  change Summable (LSeries.term (LSeries.logMul mangoldtSequence) (β : ℂ)) at h
  have hr := Complex.reCLM.summable h
  have hp (n : ℕ) : 0 ≤ susceptibilityTest β (logLength n) :=
    mul_nonneg (Real.log_natCast_nonneg n) (Real.exp_pos _).le
  simpa [term_susceptibility, Real.norm_eq_abs, abs_of_nonneg (hp _)] using hr

theorem comb_laplace (β : ℝ) (hβ : 1 < β) :
    ∫ x, laplaceTest β x ∂primeComb = zetaMean β := by
  rw [comb_integral, zetaMean, LSeries, Complex.re_tsum]
  · simp [term_laplace]
  · exact ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hβ)

theorem comb_susceptibility (β : ℝ) (hβ : 1 < β) :
    ∫ x, susceptibilityTest β x ∂primeComb = zetaSusceptibility β := by
  rw [comb_integral, zetaSusceptibility, LSeries, Complex.re_tsum (zeta_susceptibility_summable β hβ)]
  simp [term_susceptibility]

theorem comb_massieu_hessian (β : ℝ) (hβ : 1 < β) :
    HasDerivAt (deriv zetaMassieu) (∫ x, susceptibilityTest β x ∂primeComb) β := by
  rw [comb_susceptibility β hβ]
  exact zeta_massieu_hessian β hβ

theorem comb_susceptibility_pos (β : ℝ) (hβ : 1 < β) :
    0 < ∫ x, susceptibilityTest β x ∂primeComb := by
  rw [comb_susceptibility β hβ]
  exact zeta_susceptibility_pos β hβ

end InfoGeometry.Canonical.PrimeDiracMeasure

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.PrimeGibbsModularGeometry
import InfoGeometry.Canonical.ArithmeticDirichletSusceptibility

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.PrimeGibbsInfiniteLimit
open ArithmeticDirichletSusceptibility PrimeGibbsModularGeometry
open ArithmeticLogarithmicDerivation SouriauFiniteGibbsEquivariance
open Complex LSeries Filter
open scoped BigOperators _root_.Topology ComplexOrder

def momentSequence (k : ℕ) : ℕ → ℂ := (logMul^[k]) (1 : ℕ → ℂ)
def moment (k : ℕ) (β : ℝ) : ℝ := (LSeries (momentSequence k) (β : ℂ)).re

theorem moment_summable (k : ℕ) (β : ℝ) (hβ : 1 < β) :
    LSeriesSummable (momentSequence k) (β : ℂ) := by
  apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
  simp only [momentSequence, absicssaOfAbsConv_logPowMul, abscissaOfAbsConv_one, ofReal_re]
  exact_mod_cast hβ

theorem momentSequence_apply (k n : ℕ) : momentSequence k n = (Complex.log n)^k := by
  induction k with
  | zero => simp [momentSequence]
  | succ k ih =>
    rw [momentSequence, Function.iterate_succ_apply', logMul]
    change Complex.log n * momentSequence k n = _
    rw [ih, pow_succ']
    
theorem moment_term (k : ℕ) (β : ℝ) (n : ℕ) :
    LSeries.term (momentSequence k) (β : ℂ) n =
      if n=0 then 0 else (((Real.log (n : ℝ))^k * Real.exp (-β*Real.log (n : ℝ))) : ℝ) := by
  by_cases hn : n=0
  · simp [hn]
  rw [if_neg hn, LSeries.term_of_ne_zero hn, momentSequence_apply, ← Complex.natCast_log]
  rw [← Complex.ofReal_natCast n, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_div]
  congr 1
  rw [Real.rpow_def_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn), div_eq_mul_inv,
    ← Real.exp_neg]
  ring_nf

theorem moment_nonneg_complex (k : ℕ) (β : ℝ) :
    0 ≤ LSeries (momentSequence k) (β : ℂ) := by
  unfold LSeries
  apply tsum_nonneg
  intro n
  rw [moment_term]
  split
  · rfl
  · exact Complex.zero_le_real.mpr (mul_nonneg (pow_nonneg (Real.log_natCast_nonneg n) _) (Real.exp_pos _).le)

theorem moment_real (k : ℕ) (β : ℝ) :
    LSeries (momentSequence k) (β : ℂ) = (moment k β : ℂ) := by
  have hh := Complex.nonneg_iff.mp (moment_nonneg_complex k β)
  apply Complex.ext <;> simp [moment, hh.2]

theorem susceptibility_moment_identity (s : ℂ) (hs : 1 < s.re) :
    LSeries (logMul mangoldtSequence) s =
      LSeries (momentSequence 2) s / LSeries (momentSequence 0) s -
        (LSeries (momentSequence 1) s / LSeries (momentSequence 0) s)^2 := by
  have h0 : abscissaOfAbsConv (momentSequence 0) < s.re := by
    simp [momentSequence, abscissaOfAbsConv_one]
    exact_mod_cast hs
  have h1 : abscissaOfAbsConv (momentSequence 1) < s.re := by
    simpa [momentSequence, absicssaOfAbsConv_logPowMul] using h0
  have he0 : momentSequence 0 = (1 : ℕ → ℂ) := rfl
  have he1 : logMul (momentSequence 0) = momentSequence 1 := rfl
  have he2 : logMul (momentSequence 1) = momentSequence 2 := by
    funext n
    simp [momentSequence_apply, logMul, pow_two]
  have hn : LSeries (momentSequence 0) s ≠ 0 := by
    rw [he0]
    exact LSeries_one_ne_zero_of_one_lt_re hs
  have hq := (LSeries_hasDerivAt h1).div (LSeries_hasDerivAt h0) hn
  rw [he1, he2] at hq
  have hEq : (fun z => LSeries (momentSequence 1) z / LSeries (momentSequence 0) z) =ᶠ[nhds s]
      LSeries mangoldtSequence := by
    filter_upwards [((isOpen_lt (continuous_const : Continuous fun _ : ℂ => (1 : ℝ))
      Complex.continuous_re).mem_nhds hs)] with z hz
    have hh : abscissaOfAbsConv (1 : ℕ → ℂ) < z.re := by
      rw [abscissaOfAbsConv_one]; exact_mod_cast hz
    have hlog := ArithmeticFunction.LSeries_vonMangoldt_eq hz
    rw [LSeries_deriv hh, neg_neg] at hlog
    exact hlog.symm
  have hh := (hq.congr_of_eventuallyEq hEq.symm).unique (mangoldt_susceptibility_derivative s hs)
  field_simp [hn] at hh ⊢
  linear_combination hh

theorem zeta_variance (β : ℝ) (hβ : 1 < β) :
    zetaSusceptibility β = moment 2 β / moment 0 β - (moment 1 β / moment 0 β)^2 := by
  have hh := susceptibility_moment_identity (β : ℂ) (by simpa using hβ)
  rw [moment_real 0, moment_real 1, moment_real 2] at hh
  have hre := congrArg Complex.re hh
  simpa [zetaSusceptibility, ← Complex.ofReal_div, ← Complex.ofReal_pow, ← Complex.ofReal_sub] using hre

/-- Cutoff moments, with the zero Dirichlet term omitted by construction. -/
def cutoffMoment (k : ℕ) (β : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, if n=0 then 0 else
    (Real.log (n : ℝ))^k * Real.exp (-β*Real.log (n : ℝ))

theorem cutoff_moment_limit (k : ℕ) (β : ℝ) (hβ : 1 < β) :
    Tendsto (cutoffMoment k β) atTop (𝓝 (moment k β)) := by
  have hh := (moment_summable k β hβ).hasSum.tendsto_sum_nat
  change Tendsto (fun N => ∑ n ∈ Finset.range N,
    LSeries.term (momentSequence k) (β : ℂ) n) atTop
      (𝓝 (LSeries (momentSequence k) (β : ℂ))) at hh
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hh
  convert hr using 1
  · funext N
    simp only [Function.comp_apply, cutoffMoment, Complex.re_sum, moment_term, Complex.ofReal_re]
    
  · rfl

theorem moment_zero_pos (β : ℝ) (hβ : 1 < β) : 0 < moment 0 β := by
  unfold moment
  change 0 < (LSeries (1 : ℕ → ℂ) (β : ℂ)).re
  rw [LSeries_one_eq_riemannZeta (by simpa using hβ)]
  exact riemannZeta_re_pos_of_one_lt hβ

def cutoffVariance (β : ℝ) (N : ℕ) : ℝ :=
  cutoffMoment 2 β N / cutoffMoment 0 β N -
    (cutoffMoment 1 β N / cutoffMoment 0 β N)^2

theorem cutoff_variance_limit (β : ℝ) (hβ : 1 < β) :
    Tendsto (cutoffVariance β) atTop (𝓝 (zetaSusceptibility β)) := by
  rw [zeta_variance β hβ]
  exact ((cutoff_moment_limit 2 β hβ).div (cutoff_moment_limit 0 β hβ)
      (moment_zero_pos β hβ).ne').sub (((cutoff_moment_limit 1 β hβ).div
      (cutoff_moment_limit 0 β hβ) (moment_zero_pos β hβ).ne').pow 2)

def positiveLabel (N : ℕ) (i : Fin (N+1)) : ℕ := i.val+1

theorem cutoff_moment_shift (k : ℕ) (β : ℝ) (N : ℕ) :
    cutoffMoment k β (N+2) =
      ∑ i : Fin (N+1), (arithmeticEnergy (positiveLabel N) i)^k *
        Real.exp (-arithmeticCost (positiveLabel N) β i) := by
  unfold cutoffMoment
  rw [Finset.sum_range_succ']
  simp [positiveLabel, arithmeticEnergy, arithmeticCost, neg_mul]
  exact (Fin.sum_univ_eq_sum_range (fun x : ℕ => Real.log ((x:ℝ)+1)^k * Real.exp (-(β*Real.log ((x:ℝ)+1)))) (N+1)).symm

theorem cutoff_variance_eq_gibbs (β : ℝ) (N : ℕ) :
    cutoffVariance β (N+2) = susceptibility (positiveLabel N) β := by
  unfold cutoffVariance susceptibility covariance expectation probability partition
  rw [cutoff_moment_shift, cutoff_moment_shift, cutoff_moment_shift]
  simp only [pow_zero, one_mul, pow_one]
  congr 1
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · rw [Finset.sum_div, pow_two]
    congr 1
    all_goals
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem finite_gibbs_to_zeta (β : ℝ) (hβ : 1 < β) :
    Tendsto (fun N : ℕ => deriv (deriv (massieu (positiveLabel N))) β) atTop
      (𝓝 (zetaSusceptibility β)) := by
  have hh := (cutoff_variance_limit β hβ).comp (tendsto_add_atTop_nat 2)
  convert hh using 1
  funext N
  rw [(massieu_hessian (positiveLabel N) β).deriv]
  exact (cutoff_variance_eq_gibbs β N).symm

end InfoGeometry.Canonical.PrimeGibbsInfiniteLimit

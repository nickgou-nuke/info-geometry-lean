/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.ActualRiemannZetaVonMangoldtBridge
import InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Masullo Trace Formula and Riemann Hypothesis Bridge

Formalizes the mathematical structure behind John Baez's November 22, 2026
exposition *"Masullo on the Riemann Hypothesis"*:

1. **Zeros as poles & holomorphic obstruction**: A zero of order `n ≥ 1` of an
   analytic function creates a simple pole of `-logDeriv f` with residue `-n`,
   preventing any continuous extension across zeros on a connected open domain.
2. **Functional-equation reflection & conditional RH theorem**: Using the
   existing `actualRiemannZetaLogDerivative` from
   `ActualRiemannZetaVonMangoldtBridge`, any holomorphic continuation `G` of
   `actualRiemannZetaLogDerivative` across `{s | 1 / 2 < s.re ∧ s ≠ 1}`
   forces all nontrivial zeros of `riemannZeta` to lie on `s.re = 1 / 2`.
3. **Masullo's cutoff test function & Mellin transform**: Computes the finite
   cutoff Mellin integral `∫ x in (1 : ℝ)..R, (x : ℂ) ^ (z - s - 1)`, its
   convergence to `(s - z)⁻¹` for `z.re < s.re`, and its boundary divergence
   for `s.re < z.re`.
4. **Schauder vs. Markushevich regular bases (p. 444 functional analysis note)**:
   Proves that a regular biorthogonal system with a uniform Schauder partial-sum
   bound has uniformly bounded dual functionals `‖f n‖ ≤ 2 * C / δ`, whereas an
   explicit regular complete biorthogonal (Markushevich) system in `ℓ²(ℕ)` can
   have unbounded dual functionals `‖f (2 * k + 1)‖ ≥ k + 1`.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.MasulloTraceFormulaRHBridge

open Complex Filter Topology MeasureTheory Set
open scoped BigOperators ENNReal

/-! ## Part 1: Zeros as Poles of `-logDeriv` -/

section
open scoped LSeries.notation

/-- Bridge from `ActualRiemannZetaVonMangoldtBridge` to Mathlib's `logDeriv` and
the von Mangoldt `L`-series on the convergent half-plane `1 < s.re`. -/
theorem masullo_logDeriv_eq_vonMangoldt {s : ℂ} (hs : 1 < s.re) :
    -logDeriv riemannZeta s = L ↗ArithmeticFunction.vonMangoldt s := by
  rw [← ActualRiemannZetaVonMangoldtBridge.actualRiemannZetaLogDerivative_eq_neg_logDeriv]
  exact ActualRiemannZetaVonMangoldtBridge.actualRiemannZetaLogDerivative_eq_vonMangoldt_LSeries hs

end

private lemma hasDerivAt_sub_pow (n : ℕ) (z z₀ : ℂ) :
    HasDerivAt (fun w : ℂ => (w - z₀) ^ n) ((n : ℂ) * (z - z₀) ^ (n - 1)) z := by
  induction n with
  | zero =>
    simpa using hasDerivAt_const z (1 : ℂ)
  | succ k ih =>
    have hsub : HasDerivAt (fun w : ℂ => w - z₀) 1 z := (hasDerivAt_id z).sub_const z₀
    have hmul : HasDerivAt (fun w : ℂ => (w - z₀) ^ k * (w - z₀))
        ((k : ℂ) * (z - z₀) ^ (k - 1) * (z - z₀) + (z - z₀) ^ k * 1) z :=
      ih.mul hsub
    have hfun : (fun w : ℂ => (w - z₀) ^ (k + 1)) = (fun w : ℂ => (w - z₀) ^ k * (w - z₀)) := by
      ext w
      exact pow_succ (w - z₀) k
    rw [hfun]
    cases k with
    | zero =>
      simpa using hmul
    | succ m =>
      convert hmul using 1
      have hsucc : (z - z₀) ^ (m + 1) = (z - z₀) ^ m * (z - z₀) := pow_succ (z - z₀) m
      rw [Nat.add_sub_cancel, hsucc]
      push_cast
      ring

/-- Near a zero of order `n ≥ 1`, `(z - z₀) * logDeriv f z → n` along the
punctured neighborhood `𝓝[≠] z₀`. -/
theorem tendsto_mul_logDeriv_of_zero_order
    {f g : ℂ → ℂ} {z₀ : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hf : f =ᶠ[𝓝 z₀] fun z => (z - z₀) ^ n * g z)
    (hg_an : AnalyticAt ℂ g z₀) (hg_ne : g z₀ ≠ 0) :
    Tendsto (fun z => (z - z₀) * logDeriv f z) (𝓝[≠] z₀) (𝓝 (n : ℂ)) := by
  have hlog : logDeriv f =ᶠ[𝓝[≠] z₀] logDeriv (fun z => (z - z₀) ^ n * g z) :=
    logDeriv_congr_nhdsNE (hf.filter_mono nhdsWithin_le_nhds)
  have h_ev : ∀ᶠ z in 𝓝[≠] z₀,
      (z - z₀) * logDeriv f z = (n : ℂ) + (z - z₀) * (deriv g z / g z) := by
    have hz_ne : ∀ᶠ z in 𝓝[≠] z₀, z ≠ z₀ := eventually_mem_nhdsWithin
    have hg_ev_an : ∀ᶠ z in 𝓝[≠] z₀, AnalyticAt ℂ g z :=
      hg_an.eventually_analyticAt.filter_mono nhdsWithin_le_nhds
    have hg_ev_ne : ∀ᶠ z in 𝓝[≠] z₀, g z ≠ 0 :=
      (hg_an.continuousAt.eventually_ne hg_ne).filter_mono nhdsWithin_le_nhds
    filter_upwards [hlog, hz_ne, hg_ev_an, hg_ev_ne] with z hlogz hz hganz hgz_ne
    have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
    have hpow_deriv :
        HasDerivAt (fun w : ℂ => (w - z₀) ^ n) ((n : ℂ) * (z - z₀) ^ (n - 1)) z :=
      hasDerivAt_sub_pow n z z₀
    have hprod_deriv :
        HasDerivAt (fun w : ℂ => (w - z₀) ^ n * g w)
          (((n : ℂ) * (z - z₀) ^ (n - 1)) * g z + (z - z₀) ^ n * deriv g z) z :=
      hpow_deriv.mul hganz.differentiableAt.hasDerivAt
    have hpow_succ : (z - z₀) ^ n = (z - z₀) * (z - z₀) ^ (n - 1) := by
      have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel hn
      conv_lhs => rw [← hsucc, pow_succ']
    calc
      (z - z₀) * logDeriv f z
          = (z - z₀) * logDeriv (fun w => (w - z₀) ^ n * g w) z := by rw [hlogz]
      _ = (z - z₀) *
            ((((n : ℂ) * (z - z₀) ^ (n - 1)) * g z + (z - z₀) ^ n * deriv g z) /
              ((z - z₀) ^ n * g z)) := by
            rw [logDeriv_apply, hprod_deriv.deriv]
      _ = (n : ℂ) + (z - z₀) * (deriv g z / g z) := by
            rw [hpow_succ]
            have hpow1_ne : (z - z₀) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hsub
            field_simp [hsub, hpow1_ne, hgz_ne]
  refine Tendsto.congr' (EventuallyEq.symm h_ev) ?_
  have hg_cont : ContinuousAt g z₀ := hg_an.continuousAt
  have hdg_cont : ContinuousAt (deriv g) z₀ := by
    rcases hg_an.exists_mem_nhds_analyticOnNhd with ⟨s, hs_mem, hs_an⟩
    obtain ⟨u, hu_sub, hu_open, hu_mem⟩ := mem_nhds_iff.mp hs_mem
    have hdu : AnalyticOnNhd ℂ (deriv g) u := (hs_an.mono hu_sub).deriv
    exact (hdu z₀ hu_mem).continuousAt
  have hsub_t : Tendsto (fun z : ℂ => z - z₀) (𝓝[≠] z₀) (𝓝 0) := by
    have ht : Tendsto (fun z : ℂ => z - z₀) (𝓝 z₀) (𝓝 (z₀ - z₀)) :=
      (continuous_id.sub continuous_const).continuousAt
    rw [sub_self] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hquot_t : Tendsto (fun z : ℂ => deriv g z / g z) (𝓝[≠] z₀) (𝓝 (deriv g z₀ / g z₀)) :=
    (hdg_cont.div hg_cont hg_ne).tendsto.mono_left nhdsWithin_le_nhds
  have hmul_t : Tendsto (fun z : ℂ => (n : ℂ) + (z - z₀) * (deriv g z / g z)) (𝓝[≠] z₀)
      (𝓝 ((n : ℂ) + 0 * (deriv g z₀ / g z₀))) :=
    tendsto_const_nhds.add (hsub_t.mul hquot_t)
  simpa using hmul_t

/-- No function continuous at `z₀` can agree with `-logDeriv f` on a punctured
neighborhood of a zero of order `n ≥ 1`. -/
theorem not_continuousAt_neg_logDeriv_of_zero_order
    {f g G : ℂ → ℂ} {z₀ : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hf : f =ᶠ[𝓝 z₀] fun z => (z - z₀) ^ n * g z)
    (hg_an : AnalyticAt ℂ g z₀) (hg_ne : g z₀ ≠ 0)
    (hG_cont : ContinuousAt G z₀)
    (hG_eq : ∀ᶠ z in 𝓝[≠] z₀, G z = -logDeriv f z) : False := by
  have h_pole : Tendsto (fun z => (z - z₀) * (-logDeriv f z)) (𝓝[≠] z₀) (𝓝 (-(n : ℂ))) := by
    have ht := (tendsto_mul_logDeriv_of_zero_order hn hf hg_an hg_ne).neg
    simpa [mul_neg] using ht
  have h_G_mul : Tendsto (fun z => (z - z₀) * G z) (𝓝[≠] z₀) (𝓝 0) := by
    have ht : Tendsto (fun z : ℂ => (z - z₀) * G z) (𝓝 z₀) (𝓝 ((z₀ - z₀) * G z₀)) :=
      ((continuous_id.sub continuous_const).continuousAt.mul hG_cont).tendsto
    rw [sub_self, zero_mul] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have h_eq_mul : (fun z => (z - z₀) * G z) =ᶠ[𝓝[≠] z₀] (fun z => (z - z₀) * (-logDeriv f z)) :=
    hG_eq.mono fun z hz => by dsimp only; rw [hz]
  have h0_eq : (0 : ℂ) = -(n : ℂ) :=
    tendsto_nhds_unique h_G_mul (h_pole.congr' h_eq_mul.symm)
  have hn_pos : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact hn_pos (neg_eq_zero.mp h0_eq.symm)

/-- On an open connected domain `U`, if `f` is analytic and not identically zero,
and `-logDeriv f` extends to a function `G` continuous on `U`, then `f` has no
zeros in `U`. -/
theorem no_zeros_of_analytic_and_continuous_neg_logDeriv
    {f G : ℂ → ℂ} {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    (hf_an : AnalyticOnNhd ℂ f U) (hw : ∃ w ∈ U, f w ≠ 0)
    (hG_cont : ContinuousOn G U)
    (hG_eq : ∀ z ∈ U, f z ≠ 0 → G z = -logDeriv f z) :
    ∀ z ∈ U, f z ≠ 0 := by
  intro z₀ hz₀ hf0
  have h_not_ev_zero : ¬ ∀ᶠ z in 𝓝 z₀, f z = 0 := by
    intro hev
    rcases hw with ⟨w, hwU, hfw⟩
    have hzero : EqOn f 0 U := hf_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn hz₀ hev
    exact hfw (hzero hwU)
  obtain ⟨n, g, hg_an, hg_ne, hfac⟩ :=
    (hf_an z₀ hz₀).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr h_not_ev_zero
  have hfac' : f =ᶠ[𝓝 z₀] fun z => (z - z₀) ^ n * g z :=
    hfac.mono fun z hz => by simpa [smul_eq_mul] using hz
  have hn : 1 ≤ n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    have h0 := hfac'.eq_of_nhds
    simp [hn_eq, hf0] at h0
    exact hg_ne h0.symm
  have h_ne_nhds : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0 :=
    (hf_an z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero.resolve_left h_not_ev_zero
  have hU_nhds : ∀ᶠ z in 𝓝[≠] z₀, z ∈ U :=
    mem_nhdsWithin_of_mem_nhds (hU_open.mem_nhds hz₀)
  have hG_ev : ∀ᶠ z in 𝓝[≠] z₀, G z = -logDeriv f z := by
    filter_upwards [hU_nhds, h_ne_nhds] with z hzU hfz
    exact hG_eq z hzU hfz
  exact not_continuousAt_neg_logDeriv_of_zero_order hn hfac' hg_an hg_ne
    (hG_cont.continuousAt (hU_open.mem_nhds hz₀)) hG_ev

/-! ## Part 2: Functional Equation Reflection & Conditional Masullo RH -/

/-- Inside the critical strip `0 < s.re < 1`, `riemannZeta s = 0 ↔ riemannZeta (1 - s) = 0`. -/
theorem riemannZeta_zero_iff_one_sub {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    riemannZeta s = 0 ↔ riemannZeta (1 - s) = 0 := by
  have hs_ne : s ≠ 0 := by
    intro h
    rw [h, zero_re] at hs0
    exact lt_irrefl 0 hs0
  have h1s_re : 0 < (1 - s).re := by
    simpa [sub_re, one_re] using sub_pos.mpr hs1
  have h1s_ne : 1 - s ≠ 0 := by
    intro h
    rw [h, zero_re] at h1s_re
    exact lt_irrefl 0 h1s_re
  have hGs : Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs0
  have hG1s : Gammaℝ (1 - s) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos h1s_re
  rw [riemannZeta_def_of_ne_zero hs_ne, riemannZeta_def_of_ne_zero h1s_ne,
    completedRiemannZeta_one_sub]
  simp [div_eq_zero_iff, hGs, hG1s]

/-- If `riemannZeta` has no zeros in `1 / 2 < s.re < 1`, then every zero in the
critical strip `0 < ρ.re < 1` lies on the critical line `ρ.re = 1 / 2`. -/
theorem critical_line_of_right_half_zero_free
    (hright : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → riemannZeta s ≠ 0) :
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = 1 / 2 := by
  intro ρ hρ h0 h1
  rcases lt_trichotomy ρ.re (1 / 2 : ℝ) with hlt | heq | hgt
  · have h1ρ : riemannZeta (1 - ρ) = 0 := (riemannZeta_zero_iff_one_sub h0 h1).mp hρ
    have hre1 : (1 / 2 : ℝ) < (1 - ρ).re := by
      rw [sub_re, one_re]
      linarith
    have hre2 : (1 - ρ).re < 1 := by
      rw [sub_re, one_re]
      linarith
    exact absurd h1ρ (hright (1 - ρ) hre1 hre2)
  · exact heq
  · exact absurd hρ (hright ρ hgt h1)

/-- The punctured right-of-critical-line domain `U = {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1}`. -/
def masulloStrip : Set ℂ := {s : ℂ | (1 / 2 : ℝ) < s.re ∧ s ≠ 1}

private lemma convex_combo_gt {c x y a b : ℝ} (hc_x : c < x) (hc_y : c < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : c < a * x + b * y := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab
    rw [hab, zero_mul, zero_add, one_mul]
    exact hc_y
  · have hb_nonneg : 0 ≤ b * (y - c) := mul_nonneg hb (sub_pos.mpr hc_y).le
    have ha_pos : 0 < a * (x - c) := mul_pos ha' (sub_pos.mpr hc_x)
    have hdiff : 0 < a * x + b * y - c := by
      have : a * x + b * y - c = a * (x - c) + b * (y - c) := by
        calc
          a * x + b * y - c = a * x + b * y - (a + b) * c := by rw [hab, one_mul]
          _ = a * (x - c) + b * (y - c) := by ring
      rw [this]
      linarith
    linarith

private lemma convex_combo_lt {c x y a b : ℝ} (hx_c : x < c) (hy_c : y < c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : a * x + b * y < c := by
  have h := convex_combo_gt (neg_lt_neg hx_c) (neg_lt_neg hy_c) ha hb hab
  linarith

theorem isOpen_masulloStrip : IsOpen masulloStrip := by
  have h1 : IsOpen {s : ℂ | (1 / 2 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen ({(1 : ℂ)}ᶜ) := isOpen_compl_singleton
  have hEq : masulloStrip = {s : ℂ | (1 / 2 : ℝ) < s.re} ∩ ({(1 : ℂ)}ᶜ) := rfl
  rw [hEq]
  exact h1.inter h2

theorem isPreconnected_masulloStrip : IsPreconnected masulloStrip := by
  let A : Set ℂ := {s : ℂ | (1 / 2 : ℝ) < s.re ∧ 0 < s.im}
  let B : Set ℂ := {s : ℂ | 1 < s.re}
  let C : Set ℂ := {s : ℂ | (1 / 2 : ℝ) < s.re ∧ s.im < 0}
  let D : Set ℂ := {s : ℂ | (1 / 2 : ℝ) < s.re ∧ s.re < 1}
  have hA_conv : Convex ℝ A := by
    intro x hx y hy a b ha hb hab
    dsimp only [A] at hx hy ⊢
    simp only [Set.mem_ofPred_eq, real_smul, add_re, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero, add_im, mul_im, add_zero]
    exact ⟨convex_combo_gt hx.1 hy.1 ha hb hab, convex_combo_gt hx.2 hy.2 ha hb hab⟩
  have hB_conv : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    dsimp only [B] at hx hy ⊢
    simp only [Set.mem_ofPred_eq, real_smul, add_re, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero]
    exact convex_combo_gt hx hy ha hb hab
  have hC_conv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    dsimp only [C] at hx hy ⊢
    simp only [Set.mem_ofPred_eq, real_smul, add_re, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero, add_im, mul_im, add_zero]
    exact ⟨convex_combo_gt hx.1 hy.1 ha hb hab, convex_combo_lt hx.2 hy.2 ha hb hab⟩
  have hD_conv : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    dsimp only [D] at hx hy ⊢
    simp only [Set.mem_ofPred_eq, real_smul, add_re, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero]
    exact ⟨convex_combo_gt hx.1 hy.1 ha hb hab, convex_combo_lt hx.2 hy.2 ha hb hab⟩
  have hAB : (A ∩ B).Nonempty := ⟨(2 : ℂ) + Complex.I, by norm_num [A, B]⟩
  have hABC : ((A ∪ B) ∩ C).Nonempty :=
    ⟨(2 : ℂ) - Complex.I, Or.inr (by norm_num [B]), by norm_num [C]⟩
  have hABCD : (((A ∪ B) ∪ C) ∩ D).Nonempty :=
    ⟨(3 / 4 : ℂ) + Complex.I, Or.inl (Or.inl (by norm_num [A])), by norm_num [D]⟩
  have hU_eq : masulloStrip = ((A ∪ B) ∪ C) ∪ D := by
    ext s
    simp only [masulloStrip, A, B, C, D, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hre, hne⟩
      rcases lt_trichotomy s.re 1 with hlt | heq | hgt
      · exact Or.inr ⟨hre, hlt⟩
      · have him : s.im ≠ 0 := by
          intro him0
          apply hne
          exact Complex.ext heq (by simpa using him0)
        rcases lt_or_gt_of_ne him with him_lt | him_gt
        · exact Or.inl (Or.inr ⟨hre, him_lt⟩)
        · exact Or.inl (Or.inl (Or.inl ⟨hre, him_gt⟩))
      · exact Or.inl (Or.inl (Or.inr hgt))
    · rintro (((⟨hre, him⟩ | hre) | ⟨hre, him⟩) | ⟨hre, hlt⟩)
      · refine ⟨hre, ?_⟩
        intro h1
        rw [h1, one_im] at him
        exact lt_irrefl 0 him
      · refine ⟨by linarith, ?_⟩
        intro h1
        rw [h1, one_re] at hre
        exact lt_irrefl 1 hre
      · refine ⟨hre, ?_⟩
        intro h1
        rw [h1, one_im] at him
        exact lt_irrefl 0 him
      · refine ⟨hre, ?_⟩
        intro h1
        rw [h1, one_re] at hlt
        exact lt_irrefl 1 hlt
  rw [hU_eq]
  exact (((hA_conv.isPreconnected.union' hAB hB_conv.isPreconnected).union' hABC
    hC_conv.isPreconnected).union' hABCD hD_conv.isPreconnected)

/-- **Conditional Masullo RH Theorem**: If `actualRiemannZetaLogDerivative` admits a
complex-differentiable continuation `G` on `{s : ℂ | 1 / 2 < s.re ∧ s ≠ 1}`,
then every nontrivial zero `ρ` (`0 < ρ.re < 1`) of `riemannZeta` satisfies
`ρ.re = 1 / 2`. -/
theorem masullo_rh_of_holomorphic_trace_extension
    (G : ℂ → ℂ)
    (hG_diff : DifferentiableOn ℂ G masulloStrip)
    (hG_eq : ∀ s : ℂ, 1 < s.re →
      G s = ActualRiemannZetaVonMangoldtBridge.actualRiemannZetaLogDerivative s) :
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = 1 / 2 := by
  let H : ℂ → ℂ := fun s => G s * riemannZeta s + deriv riemannZeta s
  have hU_sub : masulloStrip ⊆ ({(1 : ℂ)}ᶜ) := fun s hs => hs.2
  have hzeta_an : AnalyticOnNhd ℂ riemannZeta masulloStrip :=
    analyticOn_riemannZeta.mono hU_sub
  have hdzeta_an : AnalyticOnNhd ℂ (deriv riemannZeta) masulloStrip := hzeta_an.deriv
  have hG_an : AnalyticOnNhd ℂ G masulloStrip := hG_diff.analyticOnNhd isOpen_masulloStrip
  have hH_an : AnalyticOnNhd ℂ H masulloStrip := (hG_an.mul hzeta_an).add hdzeta_an
  have h2_mem : (2 : ℂ) ∈ masulloStrip := by norm_num [masulloStrip]
  have hH_ev : ∀ᶠ s in 𝓝 (2 : ℂ), H s = 0 := by
    have h1_open : IsOpen {s : ℂ | (1 : ℝ) < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have h2_re : (2 : ℂ) ∈ {s : ℂ | (1 : ℝ) < s.re} := by norm_num
    filter_upwards [h1_open.mem_nhds h2_re] with s hs1
    have hzs : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs1
    simp only [H, hG_eq s hs1, ActualRiemannZetaVonMangoldtBridge.actualRiemannZetaLogDerivative]
    field_simp [hzs]
    ring
  have hH_zero : EqOn H 0 masulloStrip :=
    hH_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_masulloStrip h2_mem hH_ev
  have hG_log : ∀ s ∈ masulloStrip, riemannZeta s ≠ 0 → G s = -logDeriv riemannZeta s := by
    intro s hs hzs
    have hHs : G s * riemannZeta s + deriv riemannZeta s = 0 := hH_zero hs
    rw [logDeriv_apply]
    field_simp [hzs]
    linear_combination hHs
  have h_no_zeros : ∀ s ∈ masulloStrip, riemannZeta s ≠ 0 :=
    no_zeros_of_analytic_and_continuous_neg_logDeriv
      isOpen_masulloStrip isPreconnected_masulloStrip hzeta_an
      ⟨(2 : ℂ), h2_mem, riemannZeta_ne_zero_of_one_lt_re (by norm_num)⟩
      hG_diff.continuousOn hG_log
  refine critical_line_of_right_half_zero_free fun s hs_half hs_lt => ?_
  exact h_no_zeros s ⟨hs_half, fun h1 => by rw [h1, one_re] at hs_lt; exact lt_irrefl 1 hs_lt⟩

/-! ## Part 3: Masullo's Cutoff Test Function & Exact Mellin Integral -/

/-- Masullo's unsmoothed test function `f_s(x) = x^{-s} · 1_{[1, ∞)}(x)`. -/
def masulloTest (s : ℂ) (x : ℝ) : ℂ :=
  if 1 ≤ x then (x : ℂ) ^ (-s) else 0

theorem masulloTest_apply_of_one_le {s : ℂ} {x : ℝ} (hx : 1 ≤ x) :
    masulloTest s x = (x : ℂ) ^ (-s) := by
  simp [masulloTest, hx]

theorem masulloTest_mul_cpow {s z : ℂ} {x : ℝ} (hx : 1 ≤ x) :
    masulloTest s x * (x : ℂ) ^ (z - 1) = (x : ℂ) ^ (z - s - 1) := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [masulloTest_apply_of_one_le hx, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hxpos.ne')]
  congr 1
  ring

/-- **Exact Finite-Cutoff Mellin Integral**:
For `1 ≤ R` and `z ≠ s`, integrating Masullo's test kernel on `[1, R]` gives
`(1 - R ^ (z - s)) / (s - z)`. -/
theorem masullo_cutoff_mellin_integral {s z : ℂ} {R : ℝ} (hR : 1 ≤ R) (hzs : z ≠ s) :
    (∫ x in (1 : ℝ)..R, (x : ℂ) ^ (z - s - 1)) = (1 - (R : ℂ) ^ (z - s)) / (s - z) := by
  have hsz : s - z ≠ 0 := sub_ne_zero.mpr hzs.symm
  have hr : z - s - 1 ≠ -1 := by
    intro h
    apply hzs
    linear_combination h
  let F : ℝ → ℂ := fun y => (y : ℂ) ^ (z - s - 1 + 1) / (z - s - 1 + 1)
  have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) R, HasDerivAt F ((x : ℂ) ^ (z - s - 1)) x := by
    intro x hx
    rw [Set.uIcc_of_le hR] at hx
    have hx_ne : x ≠ 0 := (lt_of_lt_of_le zero_lt_one hx.1).ne'
    exact _root_.hasDerivAt_ofReal_cpow_const' hx_ne hr
  have hcont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (z - s - 1)) (Set.uIcc (1 : ℝ) R) := by
    intro x hx
    rw [Set.uIcc_of_le hR] at hx
    have hx_slit : (x : ℂ) ∈ Complex.slitPlane :=
      Complex.ofReal_mem_slitPlane.mpr (lt_of_lt_of_le zero_lt_one hx.1)
    have hca : ContinuousAt (fun w : ℂ => w ^ (z - s - 1)) (x : ℂ) :=
      _root_.continuousAt_cpow_const hx_slit
    exact (hca.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hR_pow : ((z - s - 1 + 1 : ℂ)) = z - s := by ring
  have h1_pow : ((1 : ℝ) : ℂ) ^ (z - s) = 1 := by simp [Complex.one_cpow]
  simp only [F, hR_pow, h1_pow]
  field_simp [hsz]
  ring

/-- When `z.re < s.re`, the finite-cutoff Mellin integral converges as `R → ∞` to `1 / (s - z)`. -/
theorem masullo_mellin_tendsto {s z : ℂ} (hzs_re : z.re < s.re) :
    Tendsto (fun R : ℝ => ∫ x in (1 : ℝ)..R, (x : ℂ) ^ (z - s - 1))
      atTop (𝓝 (1 / (s - z))) := by
  have hzs : z ≠ s := by
    intro h
    rw [h] at hzs_re
    exact lt_irrefl _ hzs_re
  have h_ev : (fun R : ℝ => ∫ x in (1 : ℝ)..R, (x : ℂ) ^ (z - s - 1)) =ᶠ[atTop]
      (fun R : ℝ => (1 - (R : ℂ) ^ (z - s)) / (s - z)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact masullo_cutoff_mellin_integral hR hzs
  refine Tendsto.congr' h_ev.symm ?_
  have hpow_norm : Tendsto (fun R : ℝ => ‖(R : ℂ) ^ (z - s)‖) atTop (𝓝 0) := by
    have hy : 0 < s.re - z.re := sub_pos.mpr hzs_re
    have hnorm_ev : (fun R : ℝ => ‖(R : ℂ) ^ (z - s)‖) =ᶠ[atTop]
        (fun R : ℝ => R ^ (-(s.re - z.re))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hR]
      congr 1
      rw [sub_re]
      ring
    exact (tendsto_rpow_neg_atTop hy).congr' (hnorm_ev.mono fun _ h => h.symm)
  have hpow : Tendsto (fun R : ℝ => (R : ℂ) ^ (z - s)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hpow_norm
  have hquot : Tendsto (fun R : ℝ => (1 - (R : ℂ) ^ (z - s)) / (s - z)) atTop
      (𝓝 ((1 - 0) / (s - z))) :=
    (tendsto_const_nhds.sub hpow).div_const (s - z)
  simpa using hquot

/-- To the left of `s.re` (`s.re < z.re`), the boundary cutoff term `‖R ^ (z - s)‖`
diverges to `+∞`, highlighting why extending across `Re(z) = Re(s)` requires
cancellation/uniform bounds before taking the limit. -/
theorem masullo_cutoff_norm_diverges {s z : ℂ} (hs_re : s.re < z.re) :
    Tendsto (fun R : ℝ => ‖(R : ℂ) ^ (z - s)‖) atTop atTop := by
  have hy : 0 < z.re - s.re := sub_pos.mpr hs_re
  have h_ev : (fun R : ℝ => ‖(R : ℂ) ^ (z - s)‖) =ᶠ[atTop] (fun R : ℝ => R ^ (z.re - s.re)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hR, sub_re]
  exact (tendsto_rpow_atTop hy).congr' h_ev.symm

/-! ## Part 4: Schauder vs. Markushevich Regular Bases (Page 444 Objection) -/

/-- A biorthogonal system `(eₙ, fₙ)` in a real normed space `E`. -/
structure BiorthogonalSystem (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  e : ℕ → E
  f : ℕ → E →L[ℝ] ℝ
  biorth : ∀ m n, f m (e n) = if m = n then 1 else 0

/-- Masullo's "regularity" condition: basis vectors stay bounded away from zero. -/
def IsRegular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : BiorthogonalSystem E) : Prop :=
  ∃ r0 : ℝ, 0 < r0 ∧ ∀ n, r0 ≤ ‖B.e n‖

/-- Uniform boundedness of the partial-sum projections (Schauder basis property). -/
def HasUniformSchauderBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : BiorthogonalSystem E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N (x : E), ‖∑ k ∈ Finset.range N, B.f k x • B.e k‖ ≤ C * ‖x‖

/-- **True for Schauder bases**: If a biorthogonal system is regular (`r0 ≤ ‖eₙ‖`)
AND has uniformly bounded partial-sum projections (`≤ C`), then its coordinate
functionals are uniformly bounded: `‖fₙ‖ ≤ 2 * C / r0`. -/
theorem schauder_regular_implies_dual_bounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : BiorthogonalSystem E)
    {r0 C : ℝ} (hr0 : 0 < r0) (hreg : ∀ n, r0 ≤ ‖B.e n‖)
    (hC : 0 ≤ C) (hschauder : ∀ N (x : E), ‖∑ k ∈ Finset.range N, B.f k x • B.e k‖ ≤ C * ‖x‖) :
    ∀ n, ‖B.f n‖ ≤ 2 * C / r0 := by
  intro n
  refine ContinuousLinearMap.opNorm_le_bound (B.f n) (div_nonneg (by linarith) hr0.le) fun x => ?_
  have hdiff : B.f n x • B.e n =
      (∑ k ∈ Finset.range (n + 1), B.f k x • B.e k) -
        (∑ k ∈ Finset.range n, B.f k x • B.e k) := by
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  have hnorm_smul : ‖B.f n x‖ * ‖B.e n‖ ≤ 2 * C * ‖x‖ := by
    calc
      ‖B.f n x‖ * ‖B.e n‖ = ‖B.f n x • B.e n‖ := (norm_smul (B.f n x) (B.e n)).symm
      _ = ‖(∑ k ∈ Finset.range (n + 1), B.f k x • B.e k) -
            (∑ k ∈ Finset.range n, B.f k x • B.e k)‖ := by rw [hdiff]
      _ ≤ ‖∑ k ∈ Finset.range (n + 1), B.f k x • B.e k‖ +
            ‖∑ k ∈ Finset.range n, B.f k x • B.e k‖ := norm_sub_le _ _
      _ ≤ C * ‖x‖ + C * ‖x‖ := add_le_add (hschauder (n + 1) x) (hschauder n x)
      _ = 2 * C * ‖x‖ := by ring
  have hnorm_r0 : ‖B.f n x‖ * r0 ≤ 2 * C * ‖x‖ := by
    calc
      ‖B.f n x‖ * r0 ≤ ‖B.f n x‖ * ‖B.e n‖ :=
        mul_le_mul_of_nonneg_left (hreg n) (norm_nonneg _)
      _ ≤ 2 * C * ‖x‖ := hnorm_smul
  have hdiv : ‖B.f n x‖ ≤ 2 * C * ‖x‖ / r0 := (le_div_iff₀ hr0).mpr hnorm_r0
  calc
    ‖B.f n x‖ ≤ 2 * C * ‖x‖ / r0 := hdiv
    _ = 2 * C / r0 * ‖x‖ := by ring

section MarkushevichCounterexample

private instance : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩

/-- Real Hilbert sequence space `ℓ²(ℕ)`. -/
abbrev L2Seq := lp (fun _ : ℕ => ℝ) 2

private def evalL2 (n : ℕ) : L2Seq →L[ℝ] ℝ :=
  lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n

private lemma evalL2_apply (n : ℕ) (x : L2Seq) : evalL2 n x = x n := rfl

private def stdBasisL2 (n : ℕ) : L2Seq :=
  lp.single 2 n (1 : ℝ)

private def mkBasisE (n : ℕ) : L2Seq :=
  if n % 2 = 0 then stdBasisL2 n
  else stdBasisL2 (n - 1) + ((((n / 2 : ℕ) : ℝ) + 1)⁻¹) • stdBasisL2 n

private def mkDualF (n : ℕ) : L2Seq →L[ℝ] ℝ :=
  if n % 2 = 0 then evalL2 n - (((n / 2 : ℕ) : ℝ) + 1) • evalL2 (n + 1)
  else (((n / 2 : ℕ) : ℝ) + 1) • evalL2 n

private lemma mkBasisE_even (k : ℕ) : mkBasisE (2 * k) = stdBasisL2 (2 * k) := by
  simp [mkBasisE]

private lemma mkBasisE_odd (k : ℕ) :
    mkBasisE (2 * k + 1) = stdBasisL2 (2 * k) + ((k + 1 : ℝ)⁻¹) • stdBasisL2 (2 * k + 1) := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [mkBasisE, hmod, hdiv]

private lemma mkDualF_even (k : ℕ) (x : L2Seq) :
    mkDualF (2 * k) x = x (2 * k) - (k + 1 : ℝ) * x (2 * k + 1) := by
  have hmod : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  simp [mkDualF, hmod, hdiv, evalL2_apply]

private lemma mkDualF_odd (k : ℕ) (x : L2Seq) :
    mkDualF (2 * k + 1) x = (k + 1 : ℝ) * x (2 * k + 1) := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [mkDualF, hmod, hdiv, evalL2_apply]

private lemma stdBasisL2_apply (i j : ℕ) :
    stdBasisL2 i j = if i = j then (1 : ℝ) else 0 := by
  by_cases h : i = j
  · subst h
    simp [stdBasisL2]
  · have h' : j ≠ i := Ne.symm h
    simp [stdBasisL2, h, h']

private lemma mkDualF_mkBasisE (m n : ℕ) :
    mkDualF m (mkBasisE n) = if m = n then 1 else 0 := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · rw [mkDualF_even, mkBasisE_even]
    simp only [stdBasisL2_apply]
    by_cases hkj : k = j
    · subst hkj; norm_num
    · have h1 : 2 * j ≠ 2 * k := by omega
      have h2 : 2 * j ≠ 2 * k + 1 := by omega
      have h3 : 2 * k ≠ 2 * j := by omega
      simp [h1, h2, h3]
  · rw [mkDualF_even, mkBasisE_odd]
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      stdBasisL2_apply]
    by_cases hkj : k = j
    · subst hkj
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      simp
      field_simp [hk1]
      ring
    · have h1 : 2 * j ≠ 2 * k := by omega
      have h2 : 2 * j + 1 ≠ 2 * k := by omega
      have h3 : 2 * j ≠ 2 * k + 1 := by omega
      have hm : 2 * k ≠ 2 * j + 1 := by omega
      simp [h1, h2, h3, hm]
  · rw [mkDualF_odd, mkBasisE_even]
    simp only [stdBasisL2_apply]
    have hne : 2 * j ≠ 2 * k + 1 := by omega
    have hm : 2 * k + 1 ≠ 2 * j := by omega
    simp [hne, hm]
  · rw [mkDualF_odd, mkBasisE_odd]
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      stdBasisL2_apply]
    by_cases hkj : k = j
    · subst hkj
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      simp
      exact mul_inv_cancel₀ hk1
    · have h1 : 2 * j ≠ 2 * k + 1 := by omega
      simp [h1, hkj, Ne.symm hkj]

/-- Concrete Markushevich system in `ℓ²(ℕ)` that is regular, complete, and total,
yet has unbounded coordinate functionals. -/
def markushevichCounterexample : BiorthogonalSystem L2Seq where
  e := mkBasisE
  f := mkDualF
  biorth := mkDualF_mkBasisE

/-- **Explicit Counterexample (Markushevich vs. Schauder, p. 444)**:
In `ℓ²(ℕ)`, there exists a regular (`1 ≤ ‖eₙ‖`), complete, and total
biorthogonal (Markushevich) system whose dual functionals are unbounded
(`∀ M, ∃ n, M < ‖fₙ‖`), refuting the general inference from regularity alone
outside Schauder bases. -/
theorem markushevich_regular_unbounded_dual_exists :
    ∃ B : BiorthogonalSystem L2Seq,
      (∀ n, 1 ≤ ‖B.e n‖) ∧
      (∀ x : L2Seq, (∀ n, B.f n x = 0) → x = 0) ∧
      (∀ n : ℕ, stdBasisL2 n ∈ Submodule.span ℝ (Set.range B.e)) ∧
      (∀ M : ℝ, ∃ n : ℕ, M < ‖B.f n‖) := by
  refine ⟨markushevichCounterexample, ?_, ?_, ?_, ?_⟩
  · intro n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · calc
        (1 : ℝ) = ‖mkBasisE (2 * k) (2 * k)‖ := by
          rw [mkBasisE_even, stdBasisL2_apply]; norm_num
        _ ≤ ‖mkBasisE (2 * k)‖ := lp.norm_apply_le_norm (by norm_num) (mkBasisE (2 * k)) (2 * k)
    · calc
        (1 : ℝ) = ‖mkBasisE (2 * k + 1) (2 * k)‖ := by
          rw [mkBasisE_odd]
          simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            stdBasisL2_apply]
          simp
        _ ≤ ‖mkBasisE (2 * k + 1)‖ :=
          lp.norm_apply_le_norm (by norm_num) (mkBasisE (2 * k + 1)) (2 * k)
  · intro x hx
    ext n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have h0 := hx (2 * k)
      have h1 := hx (2 * k + 1)
      dsimp [markushevichCounterexample] at h0 h1
      rw [mkDualF_odd] at h1
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      have hx1 : x (2 * k + 1) = 0 := (mul_eq_zero.mp h1).resolve_left hk1
      rw [mkDualF_even, hx1, mul_zero, sub_zero] at h0
      exact h0
    · have h1 := hx (2 * k + 1)
      dsimp [markushevichCounterexample] at h1
      rw [mkDualF_odd] at h1
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h1).resolve_left hk1
  · intro n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [← mkBasisE_even k]
      exact Submodule.subset_span ⟨2 * k, rfl⟩
    · have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      have heq : stdBasisL2 (2 * k + 1) =
          (k + 1 : ℝ) • (mkBasisE (2 * k + 1) - mkBasisE (2 * k)) := by
        rw [mkBasisE_odd, mkBasisE_even, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hk1,
          one_smul]
      rw [heq]
      exact Submodule.smul_mem _ _
        (Submodule.sub_mem _ (Submodule.subset_span ⟨2 * k + 1, rfl⟩)
          (Submodule.subset_span ⟨2 * k, rfl⟩))
  · intro M
    obtain ⟨k, hk⟩ := exists_nat_gt M
    refine ⟨2 * k + 1, ?_⟩
    change M < ‖mkDualF (2 * k + 1)‖
    have hu_norm : ‖stdBasisL2 (2 * k + 1)‖ = 1 := by
      simp [stdBasisL2]
    have hval : (k + 1 : ℝ) ≤ ‖mkDualF (2 * k + 1)‖ := by
      calc
        (k + 1 : ℝ) = ‖mkDualF (2 * k + 1) (stdBasisL2 (2 * k + 1))‖ := by
          rw [mkDualF_odd, stdBasisL2_apply]
          simp [abs_of_pos (by positivity : (0 : ℝ) < k + 1)]
        _ ≤ ‖mkDualF (2 * k + 1)‖ * ‖stdBasisL2 (2 * k + 1)‖ :=
          (mkDualF (2 * k + 1)).le_opNorm _
        _ = ‖mkDualF (2 * k + 1)‖ := by rw [hu_norm, mul_one]
    linarith

end MarkushevichCounterexample

/-! ## Part 5: Dirichlet L-Function GRH Extension & Primitive Dual-Strip Companion -/

section DirichletGRH

open scoped Classical in
/-- Right-of-critical-line domain for a Dirichlet character `χ`:
`{s : ℂ | 1 / 2 < s.re}` when `χ ≠ 1`, and `masulloStrip = {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1}`
when `χ = 1`. -/
def dirichletStrip {N : ℕ} (χ : DirichletCharacter ℂ N) : Set ℂ :=
  if χ = 1 then masulloStrip else {s : ℂ | (1 / 2 : ℝ) < s.re}

theorem masulloStrip_subset_dirichletStrip {N : ℕ} (χ : DirichletCharacter ℂ N) :
    masulloStrip ⊆ dirichletStrip χ := by
  intro s hs
  by_cases hχ : χ = 1
  · simp [dirichletStrip, hχ, hs]
  · simpa [dirichletStrip, hχ] using hs.1

theorem isOpen_dirichletStrip {N : ℕ} (χ : DirichletCharacter ℂ N) :
    IsOpen (dirichletStrip χ) := by
  by_cases hχ : χ = 1
  · simp [dirichletStrip, hχ, isOpen_masulloStrip]
  · simp [dirichletStrip, hχ]
    exact isOpen_lt continuous_const Complex.continuous_re

theorem isPreconnected_dirichletStrip {N : ℕ} (χ : DirichletCharacter ℂ N) :
    IsPreconnected (dirichletStrip χ) := by
  by_cases hχ : χ = 1
  · simp [dirichletStrip, hχ, isPreconnected_masulloStrip]
  · simp only [dirichletStrip, hχ, ↓reduceIte]
    have hconv : Convex ℝ {s : ℂ | (1 / 2 : ℝ) < s.re} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, real_smul, add_re, mul_re, ofReal_re, ofReal_im,
        zero_mul, sub_zero] at hx hy ⊢
      exact convex_combo_gt hx hy ha hb hab
    exact hconv.isPreconnected

/-- `χ.LFunction` is complex-analytic on `masulloStrip = {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1}`. -/
theorem analyticOnNhd_LFunction_masulloStrip {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    AnalyticOnNhd ℂ χ.LFunction masulloStrip := by
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) isOpen_masulloStrip
  exact (DirichletCharacter.differentiableAt_LFunction χ s (.inl hs.2)).differentiableWithinAt

/-- `χ.LFunction` is complex-analytic on `dirichletStrip χ`. -/
theorem analyticOnNhd_LFunction_dirichletStrip {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) :
    AnalyticOnNhd ℂ χ.LFunction (dirichletStrip χ) := by
  by_cases hχ : χ = 1
  · simp [dirichletStrip, hχ, analyticOnNhd_LFunction_masulloStrip]
  · simp only [dirichletStrip, hχ, ↓reduceIte]
    refine DifferentiableOn.analyticOnNhd (fun s _ => ?_)
      (isOpen_lt continuous_const Complex.continuous_re)
    exact (DirichletCharacter.differentiableAt_LFunction χ s (.inr hχ)).differentiableWithinAt

section
open scoped LSeries.notation

/-- On `1 < s.re`, `-logDeriv χ.LFunction s` equals the Dirichlet `L`-series of the twisted
von Mangoldt function `n ↦ χ n * Λ n`. -/
theorem dirichlet_logDeriv_eq_twist_vonMangoldt {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    -logDeriv χ.LFunction s =
      LSeries (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  have hL : χ.LFunction s = LSeries (χ ·) s := DirichletCharacter.LFunction_eq_LSeries χ hs
  have hd : deriv χ.LFunction s = deriv (LSeries (χ ·)) s :=
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs
  have htwist := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  rw [logDeriv_apply, hL, hd, ← neg_div]
  exact htwist.symm

end

/-- **Conditional Dirichlet Masullo GRH Theorem (`masulloStrip`)**:
if `LSeries (fun n => χ n * Λ n)` admits a complex-differentiable continuation `G` on
`masulloStrip = {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1}`, then `χ.LFunction` has no zeros on
`masulloStrip`. -/
theorem dirichlet_masullo_grh_of_holomorphic_trace_extension
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (G : ℂ → ℂ)
    (hG_diff : DifferentiableOn ℂ G masulloStrip)
    (hG_eq : ∀ s : ℂ, 1 < s.re →
      G s = LSeries (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s) :
    ∀ s ∈ masulloStrip, χ.LFunction s ≠ 0 := by
  let H : ℂ → ℂ := fun s => G s * χ.LFunction s + deriv χ.LFunction s
  have hL_an : AnalyticOnNhd ℂ χ.LFunction masulloStrip :=
    analyticOnNhd_LFunction_masulloStrip χ
  have hdL_an : AnalyticOnNhd ℂ (deriv χ.LFunction) masulloStrip := hL_an.deriv
  have hG_an : AnalyticOnNhd ℂ G masulloStrip := hG_diff.analyticOnNhd isOpen_masulloStrip
  have hH_an : AnalyticOnNhd ℂ H masulloStrip := (hG_an.mul hL_an).add hdL_an
  have h2_mem : (2 : ℂ) ∈ masulloStrip := by norm_num [masulloStrip]
  have hH_ev : ∀ᶠ s in 𝓝 (2 : ℂ), H s = 0 := by
    have h1_open : IsOpen {s : ℂ | (1 : ℝ) < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have h2_re : (2 : ℂ) ∈ {s : ℂ | (1 : ℝ) < s.re} := by norm_num
    filter_upwards [h1_open.mem_nhds h2_re] with s hs1
    have hs_ne_one : s ≠ 1 := by
      intro h1
      rw [h1, one_re] at hs1
      exact lt_irrefl 1 hs1
    have hLs : χ.LFunction s ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr hs_ne_one) hs1.le
    have hGs : G s = -logDeriv χ.LFunction s := by
      rw [hG_eq s hs1, dirichlet_logDeriv_eq_twist_vonMangoldt χ hs1]
    simp only [H, hGs, logDeriv_apply]
    field_simp [hLs]
    ring
  have hH_zero : EqOn H 0 masulloStrip :=
    hH_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_masulloStrip h2_mem hH_ev
  have hG_log : ∀ s ∈ masulloStrip, χ.LFunction s ≠ 0 → G s = -logDeriv χ.LFunction s := by
    intro s hs hLs
    have hHs : G s * χ.LFunction s + deriv χ.LFunction s = 0 := hH_zero hs
    rw [logDeriv_apply]
    field_simp [hLs]
    linear_combination hHs
  have hL2 : χ.LFunction 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
      (.inr (by norm_num)) (by norm_num)
  exact no_zeros_of_analytic_and_continuous_neg_logDeriv
    isOpen_masulloStrip isPreconnected_masulloStrip hL_an
    ⟨(2 : ℂ), h2_mem, hL2⟩ hG_diff.continuousOn hG_log

/-- Variant of `dirichlet_masullo_grh_of_holomorphic_trace_extension` on `dirichletStrip χ`,
covering `s = 1` as well when `χ ≠ 1`. -/
theorem dirichlet_masullo_grh_of_holomorphic_trace_extension_dirichletStrip
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (G : ℂ → ℂ)
    (hG_diff : DifferentiableOn ℂ G (dirichletStrip χ))
    (hG_eq : ∀ s : ℂ, 1 < s.re →
      G s = LSeries (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s) :
    ∀ s ∈ dirichletStrip χ, χ.LFunction s ≠ 0 := by
  have h_mas : ∀ s ∈ masulloStrip, χ.LFunction s ≠ 0 :=
    dirichlet_masullo_grh_of_holomorphic_trace_extension χ G
      (hG_diff.mono (masulloStrip_subset_dirichletStrip χ)) hG_eq
  intro s hs
  by_cases hχ : χ = 1
  · simp only [dirichletStrip, hχ, ↓reduceIte] at hs
    exact h_mas s hs
  · by_cases hs1 : s = 1
    · subst hs1
      exact DirichletCharacter.LFunction_apply_one_ne_zero hχ
    · simp only [dirichletStrip, hχ, ↓reduceIte] at hs
      exact h_mas s ⟨hs, hs1⟩

/-- Inside `0 < s.re`, the Archimedean gamma factor is non-zero, so `χ.completedLFunction`
and `χ.LFunction` have the exact same zeros. -/
theorem completedLFunction_eq_zero_iff_LFunction_eq_zero_of_re_pos
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) :
    χ.completedLFunction s = 0 ↔ χ.LFunction s = 0 := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_re] at hs
    exact lt_irrefl 0 hs
  have hgamma : χ.gammaFactor s ≠ 0 := by
    rcases χ.even_or_odd with hχ | hχ
    · rw [hχ.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos hs
    · rw [hχ.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith)
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (.inl hs0)]
  simp [div_eq_zero_iff, hgamma]

/-- For a primitive Dirichlet character `χ`, functional-equation reflection pairs zeros of
`χ.completedLFunction` at `s` with zeros of `χ⁻¹.completedLFunction` at `1 - s`. -/
theorem completedLFunction_zero_iff_inv_one_sub
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (s : ℂ) :
    χ.completedLFunction s = 0 ↔ χ⁻¹.completedLFunction (1 - s) = 0 := by
  have hfe := hχ.completedLFunction_one_sub (1 - s)
  have h11 : 1 - (1 - s) = s := sub_sub_cancel 1 s
  rw [h11] at hfe
  have hN : (N : ℂ) ^ ((1 - s) - 1 / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne N)))
  have hroot : DirichletCharacter.rootNumber χ ≠ 0 :=
    DirichletCharacter.rootNumber_ne_zero hχ
  rw [hfe, mul_eq_zero, mul_eq_zero]
  simp only [hN, hroot, false_or]

/-- If both `χ.LFunction` and `χ⁻¹.LFunction` are zero-free on `1 / 2 < s.re < 1` for primitive
`χ`, then every critical-strip zero of `χ.completedLFunction` lies on `s.re = 1 / 2`. -/
theorem dirichlet_critical_line_of_dual_right_half_zero_free
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hright : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → χ.LFunction s ≠ 0)
    (hright_inv : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → χ⁻¹.LFunction s ≠ 0) :
    ∀ ρ : ℂ, χ.completedLFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = 1 / 2 := by
  intro ρ hρ h0 h1
  rcases lt_trichotomy ρ.re (1 / 2 : ℝ) with hlt | heq | hgt
  · have hinv : χ⁻¹.completedLFunction (1 - ρ) = 0 :=
      (completedLFunction_zero_iff_inv_one_sub hχ ρ).mp hρ
    have h1ρ_pos : 0 < (1 - ρ).re := by rw [sub_re, one_re]; linarith
    have hinv_L : χ⁻¹.LFunction (1 - ρ) = 0 :=
      (completedLFunction_eq_zero_iff_LFunction_eq_zero_of_re_pos χ⁻¹ h1ρ_pos).mp hinv
    have hre1 : (1 / 2 : ℝ) < (1 - ρ).re := by rw [sub_re, one_re]; linarith
    have hre2 : (1 - ρ).re < 1 := by rw [sub_re, one_re]; linarith
    exact absurd hinv_L (hright_inv (1 - ρ) hre1 hre2)
  · exact heq
  · have hL : χ.LFunction ρ = 0 :=
      (completedLFunction_eq_zero_iff_LFunction_eq_zero_of_re_pos χ h0).mp hρ
    exact absurd hL (hright ρ hgt h1)

/-- **Primitive Dual-Strip Companion (`completedLFunction`)**:
for primitive `χ`, if both `χ` and `χ⁻¹` admit holomorphic trace extensions on `masulloStrip`,
then every zero of `χ.completedLFunction` in `0 < ρ.re < 1` satisfies `ρ.re = 1 / 2`. -/
theorem dirichlet_completedLFunction_grh_of_dual_holomorphic_trace_extension
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (G G_inv : ℂ → ℂ)
    (hG_diff : DifferentiableOn ℂ G masulloStrip)
    (hG_eq : ∀ s : ℂ, 1 < s.re →
      G s = LSeries (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s)
    (hG_inv_diff : DifferentiableOn ℂ G_inv masulloStrip)
    (hG_inv_eq : ∀ s : ℂ, 1 < s.re →
      G_inv s = LSeries (fun n : ℕ => χ⁻¹ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s) :
    ∀ ρ : ℂ, χ.completedLFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = 1 / 2 := by
  have h1 := dirichlet_masullo_grh_of_holomorphic_trace_extension χ G hG_diff hG_eq
  have h2 := dirichlet_masullo_grh_of_holomorphic_trace_extension χ⁻¹ G_inv hG_inv_diff hG_inv_eq
  refine dirichlet_critical_line_of_dual_right_half_zero_free hχ ?_ ?_
  · intro s hs_half hs_lt
    exact h1 s ⟨hs_half, fun hs1 => by rw [hs1, one_re] at hs_lt; exact lt_irrefl 1 hs_lt⟩
  · intro s hs_half hs_lt
    exact h2 s ⟨hs_half, fun hs1 => by rw [hs1, one_re] at hs_lt; exact lt_irrefl 1 hs_lt⟩

/-- **Primitive Dual-Strip Companion (`LFunction`)**:
for primitive `χ`, if both `χ` and `χ⁻¹` admit holomorphic trace extensions on `masulloStrip`,
then every zero of `χ.LFunction` in `0 < ρ.re < 1` satisfies `ρ.re = 1 / 2`. -/
theorem dirichlet_LFunction_grh_of_dual_holomorphic_trace_extension
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (G G_inv : ℂ → ℂ)
    (hG_diff : DifferentiableOn ℂ G masulloStrip)
    (hG_eq : ∀ s : ℂ, 1 < s.re →
      G s = LSeries (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s)
    (hG_inv_diff : DifferentiableOn ℂ G_inv masulloStrip)
    (hG_inv_eq : ∀ s : ℂ, 1 < s.re →
      G_inv s = LSeries (fun n : ℕ => χ⁻¹ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s) :
    ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = 1 / 2 := by
  intro ρ hρ h0 h1
  have hcomp : χ.completedLFunction ρ = 0 :=
    (completedLFunction_eq_zero_iff_LFunction_eq_zero_of_re_pos χ h0).mpr hρ
  exact dirichlet_completedLFunction_grh_of_dual_holomorphic_trace_extension
    hχ G G_inv hG_diff hG_eq hG_inv_diff hG_inv_eq ρ hcomp h0 h1

end DirichletGRH

/-! ## Part 6: Prime-2 Euler Factor Truncation (`Re(s) = 0` Boundary Zeros) -/

section PrimeTwoEulerTruncation

/-- The prime-2 Euler factor `1 - χ(2) * 2^(-s)` for a Dirichlet character `χ`. -/
def primeTwoEulerFactor {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  1 - χ 2 * (2 : ℂ) ^ (-s)

/-- **Prime-2 Euler Cutoff Zeros Lie Strictly on `Re(s) = 0`**:
if `1 - χ(2) * 2^(-s) = 0`, then necessarily `s.re = 0` and `‖χ 2‖ = 1`. -/
theorem primeTwoEulerFactor_eq_zero_imp_re_eq_zero {N : ℕ} (χ : DirichletCharacter ℂ N)
    {s : ℂ} (h : primeTwoEulerFactor χ s = 0) :
    s.re = 0 ∧ ‖χ 2‖ = 1 := by
  have hmul : χ 2 * (2 : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  have hχ2_ne : χ 2 ≠ 0 := by
    intro hz
    simp [hz] at hmul
  have hunit : IsUnit (2 : ZMod N) := by
    by_contra hnu
    exact hχ2_ne (by simpa using MulChar.map_nonunit χ hnu)
  have hnormχ : ‖χ 2‖ = 1 := by
    rw [← hunit.unit_spec]
    exact DirichletCharacter.unit_norm_eq_one χ hunit.unit
  have hnorm_mul : ‖χ 2‖ * ‖(2 : ℂ) ^ (-s)‖ = 1 := by
    rw [← norm_mul, hmul, norm_one]
  have hnorm2 : ‖(2 : ℂ) ^ (-s)‖ = (2 : ℝ) ^ (-s.re) := by
    rw [← Complex.ofReal_ofNat 2, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num) (-s), neg_re]
  rw [hnormχ, one_mul, hnorm2] at hnorm_mul
  have hpow : (2 : ℝ) ^ (-s.re) = (2 : ℝ) ^ (0 : ℝ) := by
    simpa [Real.rpow_zero] using hnorm_mul
  have hneg : -s.re = 0 := (Real.rpow_right_inj (by norm_num) (by norm_num)).mp hpow
  exact ⟨by linarith, hnormχ⟩

/-- Off the imaginary axis (`s.re ≠ 0`), the prime-2 Euler factor never vanishes. -/
theorem primeTwoEulerFactor_ne_zero_of_re_ne_zero {N : ℕ} (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : s.re ≠ 0) :
    primeTwoEulerFactor χ s ≠ 0 := by
  intro h
  exact hs (primeTwoEulerFactor_eq_zero_imp_re_eq_zero χ h).1

/-- For `0 < s.re` (in particular on the open critical strip `0 < s.re < 1`), the prime-2 Euler
factor never vanishes. -/
theorem primeTwoEulerFactor_ne_zero_of_strip {N : ℕ} (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs0 : 0 < s.re) :
    primeTwoEulerFactor χ s ≠ 0 :=
  primeTwoEulerFactor_ne_zero_of_re_ne_zero χ hs0.ne'

/-- Conversely, whenever `‖χ 2‖ = 1`, dropping/multiplying the prime-2 Euler factor produces
zeros on the boundary `s.re = 0`. -/
theorem exists_re_zero_primeTwoEulerFactor_eq_zero {N : ℕ} (χ : DirichletCharacter ℂ N)
    (hnorm : ‖χ 2‖ = 1) :
    ∃ s : ℂ, s.re = 0 ∧ primeTwoEulerFactor χ s = 0 := by
  let r : ℝ := Complex.arg (χ 2) / Real.log 2
  let s : ℂ := (r : ℂ) * Complex.I
  refine ⟨s, by simp [s, Complex.mul_re], ?_⟩
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
    rw [← Complex.ofReal_ofNat 2, Complex.ofReal_log (by norm_num)]
  have hlog2_ne : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff.zero_ne_log_two.symm
  have hexp_arg : χ 2 = Complex.exp ((Complex.arg (χ 2) : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (χ 2)
    rw [hnorm, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hcpow : (2 : ℂ) ^ (-s) = Complex.exp (-((Complex.arg (χ 2) : ℂ) * Complex.I)) := by
    rw [Complex.cpow_def_of_ne_zero h2_ne, hlog2]
    congr 1
    dsimp [s, r]
    push_cast
    field_simp [hlog2_ne]
  have hprod : χ 2 * (2 : ℂ) ^ (-s) = 1 := by
    rw [hcpow]
    nth_rw 1 [hexp_arg]
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [primeTwoEulerFactor, hprod, sub_self]

/-- Multiplying or truncating by the prime-2 Euler factor preserves exact zero equivalence for
`0 < s.re` (in particular on the open critical strip `0 < s.re < 1`). -/
theorem primeTwo_truncated_LFunction_zero_iff_of_strip {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs0 : 0 < s.re) :
    primeTwoEulerFactor χ s * χ.LFunction s = 0 ↔ χ.LFunction s = 0 := by
  have hne := primeTwoEulerFactor_ne_zero_of_strip χ hs0
  simp [mul_eq_zero, hne]

/-- For an odd modulus `M`, lifting `χ : DirichletCharacter ℂ M` to level `M * 2` multiplies
`χ.LFunction` precisely by the prime-2 Euler factor `primeTwoEulerFactor χ s`. -/
theorem LFunction_mul_two_eq_of_odd {M : ℕ} [NeZero M] (hM : Odd M)
    (χ : DirichletCharacter ℂ M) {s : ℂ} (hs : χ ≠ 1 ∨ s ≠ 1) :
    (DirichletCharacter.changeLevel (dvd_mul_right M 2) χ).LFunction s =
      χ.LFunction s * primeTwoEulerFactor χ s := by
  rw [DirichletCharacter.LFunction_changeLevel (dvd_mul_right M 2) χ hs]
  congr 1
  have hM0 : M ≠ 0 := NeZero.ne M
  have h2_not_dvd : ¬ 2 ∣ M := by
    intro hdvd
    rcases hM with ⟨k, rfl⟩
    omega
  have h2_not_mem : 2 ∉ M.primeFactors := by
    simp [Nat.mem_primeFactors, h2_not_dvd]
  have hpf : (M * 2).primeFactors = insert 2 M.primeFactors := by
    rw [Nat.primeFactors_mul hM0 (by norm_num), Nat.Prime.primeFactors Nat.prime_two]
    ext p
    simp [or_comm]
  rw [hpf, Finset.prod_insert h2_not_mem]
  have hprod_one :
      (∏ p ∈ M.primeFactors, (1 - χ p * (p : ℂ) ^ (-s))) = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hnotunit : ¬ IsUnit (p : ZMod M) := by
      rw [ZMod.isUnit_prime_iff_not_dvd hp_prime]
      exact not_not.mpr hp_dvd
    rw [MulChar.map_nonunit χ hnotunit, zero_mul, sub_zero]
  rw [hprod_one, mul_one]
  rfl

/-- On the open critical strip `0 < s.re < 1`, lifting an odd-modulus character `χ` to level
`M * 2` preserves exact zero equivalence, while creating zeros on `s.re = 0`. -/
theorem LFunction_mul_two_zero_iff_of_strip_of_odd {M : ℕ} [NeZero M] (hM : Odd M)
    (χ : DirichletCharacter ℂ M) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    (DirichletCharacter.changeLevel (dvd_mul_right M 2) χ).LFunction s = 0 ↔
      χ.LFunction s = 0 := by
  have hs_ne : s ≠ 1 := by
    intro h1
    rw [h1, one_re] at hs1
    exact lt_irrefl 1 hs1
  rw [LFunction_mul_two_eq_of_odd hM χ (.inr hs_ne), mul_comm]
  exact primeTwo_truncated_LFunction_zero_iff_of_strip χ hs0

/-- For any odd modulus `M`, lifting `χ` to level `M * 2` introduces zeros on the boundary
`s.re = 0` coming from the prime-2 Euler factor. -/
theorem exists_re_zero_LFunction_mul_two_eq_zero_of_odd {M : ℕ} [NeZero M] (hM : Odd M)
    (χ : DirichletCharacter ℂ M) :
    ∃ s : ℂ, s.re = 0 ∧
      (DirichletCharacter.changeLevel (dvd_mul_right M 2) χ).LFunction s = 0 := by
  have h2_not_dvd : ¬ 2 ∣ M := by
    intro hdvd
    rcases hM with ⟨k, rfl⟩
    omega
  have hunit : IsUnit (2 : ZMod M) :=
    (ZMod.isUnit_prime_iff_not_dvd Nat.prime_two).mpr h2_not_dvd
  have hnorm : ‖χ 2‖ = 1 := by
    rw [← hunit.unit_spec]
    exact DirichletCharacter.unit_norm_eq_one χ hunit.unit
  obtain ⟨s, hs_re, hs_fac⟩ := exists_re_zero_primeTwoEulerFactor_eq_zero χ hnorm
  have hs_ne : s ≠ 1 := by
    intro h1
    rw [h1, one_re] at hs_re
    exact one_ne_zero hs_re
  refine ⟨s, hs_re, ?_⟩
  rw [LFunction_mul_two_eq_of_odd hM χ (.inr hs_ne), hs_fac, mul_zero]

end PrimeTwoEulerTruncation

/-! ## Part 7: Baez Prime-2 Incompatible-Support Cutoff & Spectral Obstruction Bridge -/

section BaezPrimeTwoCutoffBridge

/-- Inside the strip `s.re < 1` (in particular on `0 < s.re < 1`), Masullo's unsmoothed Mellin
cutoff norm at the pole/abscissa `z = 1` diverges to `+∞`. -/
theorem masullo_critical_strip_mellin_diverges {s : ℂ} (hs1 : s.re < 1) :
    Tendsto (fun R : ℝ => ‖(R : ℂ) ^ ((1 : ℂ) - s)‖) atTop atTop :=
  masullo_cutoff_norm_diverges (by simpa using hs1)

/-- **Operator-Ring Trace-Formula Prime-2 Cutoff Obstruction**:
over any genuine noncommutative ring `[Ring B] [Module ℝ B]` with an additive trace
`τ : B →+ ℝ` and operator family `T : ℕ → B` satisfying `τ (T 2) ≠ 0`, any cutoff `φ`
supported in `(-Real.log 2, Real.log 2)` (or disjoint from `{Real.log 2}`) annihilates the
prime-2 trace contribution and cannot match `Λ 2 * τ (T 2)`. -/
theorem masullo_operator_ring_prime_two_cutoff_obstruction
    {B : Type*} [Ring B] [Module ℝ B]
    (τ : B →+ ℝ) (T : ℕ → B) (hT2 : τ (T 2) ≠ 0)
    {φ : ℝ → ℝ} (hsupp : Function.support φ ⊆ Set.Ioo (-Real.log 2) (Real.log 2))
    (N : ℕ) :
    (∑ n ∈ Finset.range N,
      τ ((ArithmeticFunction.vonMangoldt n * φ (Real.log (n : ℝ))) • T n)) = 0 ∧
    (∑ n ∈ Finset.range N,
      τ ((ArithmeticFunction.vonMangoldt n * φ (Real.log (n : ℝ))) • T n)) ≠
      ArithmeticFunction.vonMangoldt 2 * τ (T 2) :=
  InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff.operator_ring_prime_two_cutoff_obstruction τ T hT2 hsupp N

/-- **Unified Baez Prime-2 Incompatible-Support, Markushevich-Schauder & Mellin Obstruction**:
connects:
1. the prime-2 von Mangoldt atom `Λ 2 = Real.log 2 ≠ 0` (`0 < Real.log 2`),
2. incompatible support on `Ioo (-Real.log 2) (Real.log 2)` killing `φ (Real.log 2)` and
   preventing matching `Λ 2`,
3. failure of uniform Schauder boundedness in `L2Seq →L[ℝ] L2Seq` both for the unscaled
   Markushevich system (`markushevich_not_schauder`) and its prime-2 weighted counterpart, and
4. divergence of Masullo's unsmoothed Mellin boundary norm `‖R ^ (1 - s)‖` across `s.re < 1`. -/
theorem masullo_baez_prime_two_spectral_obstruction
    {φ : ℝ → ℝ} (hsupp : Function.support φ ⊆ Set.Ioo (-Real.log 2) (Real.log 2))
    {s : ℂ} (hs1 : s.re < 1) :
    (ArithmeticFunction.vonMangoldt 2 = Real.log 2 ∧ (0 : ℝ) ≠ Real.log 2) ∧
    (φ (Real.log 2) ≠ ArithmeticFunction.vonMangoldt 2) ∧
    (¬ ∃ (P : ℕ → (InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff.L2Seq →L[ℝ]
        InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff.L2Seq)) (M : ℝ),
      (∀ x, P 0 x = InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff.markushevichCoord 0 x •
        InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff.markushevichVec 0) ∧
      (∀ n x, (P (n + 1) - P n) x =
        InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff.markushevichCoord (n + 1) x •
          InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff.markushevichVec (n + 1)) ∧
      0 ≤ M ∧ (∀ n, ‖P n‖ ≤ M)) ∧
    (¬ ∃ (P : ℕ → (InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff.L2Seq →L[ℝ]
        InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff.L2Seq)) (M : ℝ),
      (∀ x, P 0 x = InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff.primeTwoScaledCoord 0 x •
        InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff.markushevichVec 0) ∧
      (∀ n x, (P (n + 1) - P n) x =
        InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff.primeTwoScaledCoord (n + 1) x •
          InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff.markushevichVec (n + 1)) ∧
      0 ≤ M ∧ (∀ n, ‖P n‖ ≤ M)) ∧
    Tendsto (fun R : ℝ => ‖(R : ℂ) ^ ((1 : ℂ) - s)‖) atTop atTop := by
  refine ⟨⟨InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff.vonMangoldt_two_eq_log_two,
      InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff.zero_ne_log_two⟩,
    InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff.cutoff_ne_vonMangoldt_two_of_support_Ioo hsupp,
    InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff.markushevich_not_schauder,
    InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff.primeTwoScaled_markushevich_not_schauder,
    masullo_critical_strip_mellin_diverges hs1⟩

end BaezPrimeTwoCutoffBridge

end InfoGeometry.Arithmetic.MasulloTraceFormulaRHBridge

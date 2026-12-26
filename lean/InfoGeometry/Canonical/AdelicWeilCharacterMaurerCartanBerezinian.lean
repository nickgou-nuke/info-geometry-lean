/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ArtinSatakeWeilWeightAdelicDrazinBridge
import InfoGeometry.Analysis.ComplexMatrixJacobi
import InfoGeometry.Cocycle.MatrixDetExpTrace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Adelic Weil Character–Maurer–Cartan–Modular Berezinian Anomaly Correspondence

This module formalizes the logarithmic determinant character unifying conformal Weil scaling,
adelic lattice heights, Maurer–Cartan connections, unrestricted modular Gibbs evolution, and
central Pin anomaly cancellation for arbitrary finite index types `n, n₀, n₁` and arbitrary
noncommuting operators:

1. **Superdimension, Weil-weight logarithmic determinant, & adelic valuation formula:**
   - `sdim n₀ n₁ = (card n₀ : ℤ) - (card n₁ : ℤ)`
   - `weilWeight_logDet_eq`, `weilWeight_adelicHeight_eq`, `graded_weilWeight_logBerezinian_eq`,
     `adelic_superdimension_valuation_formula`
2. **Maurer–Cartan connection & logarithmic Berezinian derivative:**
   - `maurerCartanForm F F' = F⁻¹ * F'`
   - `hasDerivAt_log_norm_complex`, `hasDerivAt_log_norm_det_eq_maurerCartan_trace`,
     `logBerezinian_deriv_eq_maurerCartan_supertrace` (built directly on
     `InfoGeometry.Analysis.ComplexMatrixJacobi.hasDerivAt_det`)
3. **Unrestricted modular supertrace = logarithmic Berezinian:**
   - `modular_supertrace_eq_logBerezinian` (complex) and `modular_supertrace_eq_logBerezinian_real`
     (real), built directly on `InfoGeometry.Cocycle.MatrixDetExpTrace.det_exp_eq_exp_trace`
4. **Superdimension Pin multiplier & balanced-grading central anomaly cancellation:**
   - `superdimension_pin_multiplier` and `balanced_grading_central_anomaly_cancellation`

## Honest Scope Boundary
Vanishing of the superdimension cancels the common central continuous volume scaling and the
common central binary Pin multiplier; it does not eliminate noncentral curvature, global
topological obstructions, or open analytic obligations of the global Riemann Hypothesis.
-/

namespace InfoGeometry.Canonical.AdelicWeilCharacterMaurerCartanBerezinian

noncomputable section

open InfoGeometry.Canonical.GLnArtinSatakeWeilPurity
open InfoGeometry.Canonical.ArtinSatakeWeilWeightAdelicDrazinBridge
open InfoGeometry.Arithmetic.IntegralDeterminantalIdeal
open InfoGeometry.Arithmetic.SmithAdelicSynthesisHeight
open InfoGeometry.Analysis.ComplexMatrixJacobi
open InfoGeometry.Cocycle.MatrixDetExpTrace
open scoped Matrix ComplexOrder BigOperators

/-! ## 1. Superdimension, Weil-Weight Logarithmic Determinant, & Adelic Valuation Formula -/

/-- Superdimension `sdim(V₀ ⊕ V₁) = card n₀ - card n₁` as an integer. -/
def sdim (n₀ n₁ : Type*) [Fintype n₀] [Fintype n₁] : ℤ :=
  (Fintype.card n₀ : ℤ) - (Fintype.card n₁ : ℤ)

/-- Logarithmic determinant scaling of a Weil-weight-`w` operator. -/
theorem weilWeight_logDet_eq {n : Type*} [Fintype n] [DecidableEq n]
    {F H : Matrix n n ℂ} {q w : ℝ} (hW : HasWeilWeight F H q w) :
    Real.log ‖F.det‖ = (Fintype.card n : ℝ) * w / 2 * Real.log q :=
  weilWeight_log_det_norm hW

/-- Adelic prime-budget height of an integral Weil-weight-`w` operator. -/
theorem weilWeight_adelicHeight_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) {H : Matrix n n ℂ} {q w : ℝ}
    (hW : HasWeilWeight (complexMatrix A) H q w) :
    primeBudget (divisor A (Fintype.card n)) =
      (Fintype.card n : ℝ) * w / 2 * Real.log q :=
  integral_weilWeight_adelic_height A hW

/-- Graded Weil–Berezinian logarithmic volume formula in terms of `sdim`. -/
theorem graded_weilWeight_logBerezinian_eq
    {n₀ n₁ : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    {F₀ H₀ : Matrix n₀ n₀ ℂ} {F₁ H₁ : Matrix n₁ n₁ ℂ} {q w : ℝ}
    (hW₀ : HasWeilWeight F₀ H₀ q w) (hW₁ : HasWeilWeight F₁ H₁ q w) :
    Real.log (‖F₀.det‖ / ‖F₁.det‖) = w / 2 * (sdim n₀ n₁ : ℝ) * Real.log q := by
  rw [graded_weilWeight_log_berezinian hW₀ hW₁]
  simp [sdim]

/-- Adelic superdimension valuation formula equating the signed prime-valuation budget of an
    integral graded pure Frobenius pair to `(w / 2) * sdim * log q`. -/
theorem adelic_superdimension_valuation_formula
    {n₀ n₁ : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    (A₀ : Matrix n₀ n₀ ℤ) (A₁ : Matrix n₁ n₁ ℤ)
    {H₀ : Matrix n₀ n₀ ℂ} {H₁ : Matrix n₁ n₁ ℂ} {q w : ℝ}
    (hW₀ : HasWeilWeight (complexMatrix A₀) H₀ q w)
    (hW₁ : HasWeilWeight (complexMatrix A₁) H₁ q w) :
    primeBudget (divisor A₀ (Fintype.card n₀)) -
      primeBudget (divisor A₁ (Fintype.card n₁)) =
      w / 2 * (sdim n₀ n₁ : ℝ) * Real.log q := by
  rw [integral_weilWeight_adelic_height A₀ hW₀, integral_weilWeight_adelic_height A₁ hW₁]
  simp only [sdim, Int.cast_sub, Int.cast_natCast]
  linear_combination 1

/-! ## 2. Maurer–Cartan Connection & Logarithmic Berezinian Derivative -/

/-- The left-invariant Maurer–Cartan 1-form `Θ = F⁻¹ F'` along a matrix path. -/
def maurerCartanForm {n : Type*} [Fintype n] [DecidableEq n]
    (F F' : Matrix n n ℂ) : Matrix n n ℂ :=
  F⁻¹ * F'

/-- Real derivative of `z ↦ log ‖f z‖` at a nonvanishing point equals `Re(f' / f t)`. -/
theorem hasDerivAt_log_norm_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hft : f t ≠ 0) :
    HasDerivAt (fun z : ℝ => Real.log ‖f z‖) (f' / f t).re t := by
  have hlog_eq : (fun z : ℝ => Real.log ‖f z‖) =
      fun z : ℝ => (1 / 2 : ℝ) * Real.log (f z).normSq := by
    ext z
    rw [Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg _)]
    ring
  rw [hlog_eq]
  have hre : HasDerivAt (fun z : ℝ => (f z).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun z : ℝ => (f z).im) f'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hns_eq : (fun z : ℝ => (f z).normSq) =
      fun z : ℝ => (f z).re * (f z).re + (f z).im * (f z).im := by
    ext z; exact Complex.normSq_apply (f z)
  have hns : HasDerivAt (fun z : ℝ => (f z).normSq)
      (2 * ((f t).re * f'.re + (f t).im * f'.im)) t := by
    rw [hns_eq]
    have hsum := (hre.mul hre).add (him.mul him)
    refine hsum.congr_deriv ?_
    ring
  have hns_ne : (f t).normSq ≠ 0 := (Complex.normSq_pos.mpr hft).ne'
  have hlog : HasDerivAt (fun z : ℝ => (1 / 2 : ℝ) * Real.log (f z).normSq)
      ((1 / 2 : ℝ) * (((f t).normSq)⁻¹ * (2 * ((f t).re * f'.re + (f t).im * f'.im)))) t :=
    ((Real.hasDerivAt_log hns_ne).comp t hns).const_mul (1 / 2 : ℝ)
  refine hlog.congr_deriv ?_
  rw [Complex.div_re]
  field_simp [hns_ne]

/-- Along any entrywise-differentiable path of complex matrices invertible at `t`,
    `d/dz log ‖det F(z)‖ = Re Tr(F(t)⁻¹ F')`. -/
theorem hasDerivAt_log_norm_det_eq_maurerCartan_trace {n : Type*} [Fintype n] [DecidableEq n]
    {F : ℝ → Matrix n n ℂ} {F' : Matrix n n ℂ} {t : ℝ}
    (hF : ∀ i j : n, HasDerivAt (fun z : ℝ => F z i j) (F' i j) t)
    (hunit : IsUnit (F t)) :
    HasDerivAt (fun z : ℝ => Real.log ‖(F z).det‖)
      (maurerCartanForm (F t) F').trace.re t := by
  have hdet := InfoGeometry.Analysis.ComplexMatrixJacobi.hasDerivAt_det hF hunit
  have hdet_ne : (F t).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  have hlog := hasDerivAt_log_norm_complex hdet hdet_ne
  refine hlog.congr_deriv ?_
  unfold maurerCartanForm
  rw [mul_div_cancel_left₀ _ hdet_ne]

/-- **Maurer–Cartan Supertrace Formula:** along any entrywise-differentiable graded pair
    `(F₀, F₁)` invertible at `t`, the derivative of `log |Ber F(z)|` equals the real part of the
    Maurer–Cartan supertrace `Tr(F₀⁻¹ F₀') - Tr(F₁⁻¹ F₁')`. -/
theorem logBerezinian_deriv_eq_maurerCartan_supertrace
    {n₀ n₁ : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    {F₀ : ℝ → Matrix n₀ n₀ ℂ} {F₀' : Matrix n₀ n₀ ℂ}
    {F₁ : ℝ → Matrix n₁ n₁ ℂ} {F₁' : Matrix n₁ n₁ ℂ} {t : ℝ}
    (hF₀ : ∀ i j : n₀, HasDerivAt (fun z : ℝ => F₀ z i j) (F₀' i j) t)
    (hF₁ : ∀ i j : n₁, HasDerivAt (fun z : ℝ => F₁ z i j) (F₁' i j) t)
    (hunit₀ : IsUnit (F₀ t)) (hunit₁ : IsUnit (F₁ t)) :
    HasDerivAt (fun z : ℝ => Real.log (‖(F₀ z).det‖ / ‖(F₁ z).det‖))
      ((maurerCartanForm (F₀ t) F₀').trace - (maurerCartanForm (F₁ t) F₁').trace).re t := by
  have hd₀ := hasDerivAt_log_norm_det_eq_maurerCartan_trace hF₀ hunit₀
  have hd₁ := hasDerivAt_log_norm_det_eq_maurerCartan_trace hF₁ hunit₁
  have hdet₀_ne : (F₀ t).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit₀).ne_zero
  have hdet₁_ne : (F₁ t).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit₁).ne_zero
  have hcont₀ : ContinuousAt (fun z : ℝ => (F₀ z).det) t :=
    (InfoGeometry.Analysis.ComplexMatrixJacobi.hasDerivAt_det hF₀ hunit₀).continuousAt
  have hcont₁ : ContinuousAt (fun z : ℝ => (F₁ z).det) t :=
    (InfoGeometry.Analysis.ComplexMatrixJacobi.hasDerivAt_det hF₁ hunit₁).continuousAt
  have hev₀ : ∀ᶠ z in nhds t, (F₀ z).det ≠ 0 := hcont₀.eventually_ne hdet₀_ne
  have hev₁ : ∀ᶠ z in nhds t, (F₁ z).det ≠ 0 := hcont₁.eventually_ne hdet₁_ne
  have heq : (fun z : ℝ => Real.log (‖(F₀ z).det‖ / ‖(F₁ z).det‖)) =ᶠ[nhds t]
      fun z : ℝ => Real.log ‖(F₀ z).det‖ - Real.log ‖(F₁ z).det‖ := by
    filter_upwards [hev₀, hev₁] with z hz₀ hz₁
    exact Real.log_div (norm_ne_zero_iff.mpr hz₀) (norm_ne_zero_iff.mpr hz₁)
  have hsub := (hd₀.sub hd₁).congr_of_eventuallyEq heq
  simpa [Complex.sub_re] using hsub

/-! ## 3. Unrestricted Modular Supertrace = Logarithmic Berezinian -/

private lemma norm_det_exp_neg_complex {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) :
    ‖(NormedSpace.exp (-K)).det‖ = Real.exp (-(K.trace.re)) := by
  rw [InfoGeometry.Cocycle.MatrixDetExpTrace.det_exp_eq_exp_trace (-K),
    ← Complex.exp_eq_exp_ℂ, Complex.norm_exp, Matrix.trace_neg, Complex.neg_re]

private lemma det_exp_neg_real {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℝ) :
    (NormedSpace.exp (-K)).det = Real.exp (-K.trace) := by
  rw [InfoGeometry.Cocycle.MatrixDetExpTrace.det_exp_eq_exp_trace_real (-K),
    ← Real.exp_eq_exp_ℝ, Matrix.trace_neg]

/-- For arbitrary unrestricted complex modular Hamiltonians `K₀, K₁`,
    `log (‖det exp(-K₀)‖ / ‖det exp(-K₁)‖) = -Re(Tr K₀ - Tr K₁)`. -/
theorem modular_supertrace_eq_logBerezinian
    {n₀ n₁ : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    (K₀ : Matrix n₀ n₀ ℂ) (K₁ : Matrix n₁ n₁ ℂ) :
    Real.log (‖(NormedSpace.exp (-K₀)).det‖ / ‖(NormedSpace.exp (-K₁)).det‖) =
      -((K₀.trace - K₁.trace).re) := by
  rw [norm_det_exp_neg_complex K₀, norm_det_exp_neg_complex K₁,
    ← Real.exp_sub, Real.log_exp, Complex.sub_re]
  ring

/-- For arbitrary unrestricted real modular Hamiltonians `K₀, K₁`,
    `log (det exp(-K₀) / det exp(-K₁)) = -(Tr K₀ - Tr K₁)`. -/
theorem modular_supertrace_eq_logBerezinian_real
    {n₀ n₁ : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    (K₀ : Matrix n₀ n₀ ℝ) (K₁ : Matrix n₁ n₁ ℝ) :
    Real.log ((NormedSpace.exp (-K₀)).det / (NormedSpace.exp (-K₁)).det) =
      -(K₀.trace - K₁.trace) := by
  rw [det_exp_neg_real K₀, det_exp_neg_real K₁, ← Real.exp_sub, Real.log_exp]
  ring

/-! ## 4. Superdimension Pin Multiplier & Balanced-Grading Central Anomaly Cancellation -/

/-- The central sign Berezinian equals `(-1) ^ (sdim n₀ n₁)` in `ℂ`. -/
theorem superdimension_pin_multiplier
    {n₀ n₁ : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁] :
    (-(1 : Matrix n₀ n₀ ℂ)).det / (-(1 : Matrix n₁ n₁ ℂ)).det =
      (-1 : ℂ) ^ (sdim n₀ n₁) := by
  rw [graded_neg_one_berezinian, sdim, zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0),
    zpow_natCast, zpow_natCast]

/-- **Balanced-Grading Central Anomaly Cancellation:** when `sdim n₀ n₁ = 0`, the common central
    Weil Berezinian volume, the common central Pin multiplier, and the signed integral adelic
    valuation budget all cancel simultaneously. -/
theorem balanced_grading_central_anomaly_cancellation
    {n₀ n₁ : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    (hs : sdim n₀ n₁ = 0)
    {F₀ H₀ : Matrix n₀ n₀ ℂ} {F₁ H₁ : Matrix n₁ n₁ ℂ} {q w : ℝ}
    (hW₀ : HasWeilWeight F₀ H₀ q w) (hW₁ : HasWeilWeight F₁ H₁ q w)
    (A₀ : Matrix n₀ n₀ ℤ) (A₁ : Matrix n₁ n₁ ℤ)
    (hA₀ : HasWeilWeight (complexMatrix A₀) H₀ q w)
    (hA₁ : HasWeilWeight (complexMatrix A₁) H₁ q w) :
    Real.log (‖F₀.det‖ / ‖F₁.det‖) = 0 ∧
      (-(1 : Matrix n₀ n₀ ℂ)).det / (-(1 : Matrix n₁ n₁ ℂ)).det = 1 ∧
      primeBudget (divisor A₀ (Fintype.card n₀)) -
        primeBudget (divisor A₁ (Fintype.card n₁)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [graded_weilWeight_logBerezinian_eq hW₀ hW₁, hs]
    simp
  · rw [superdimension_pin_multiplier, hs, zpow_zero]
  · rw [adelic_superdimension_valuation_formula A₀ A₁ hA₀ hA₁, hs]
    simp

end

end InfoGeometry.Canonical.AdelicWeilCharacterMaurerCartanBerezinian

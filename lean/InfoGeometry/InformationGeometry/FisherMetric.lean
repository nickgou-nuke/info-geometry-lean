/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

set_option autoImplicit false

namespace InfoGeometry.InformationGeometry.FisherMetric

noncomputable section

/-!
# Bernoulli Fisher information and the scalar log barrier

The statistical Fisher information below is derived from the score of the
two-outcome Bernoulli model.  The curvature of `-log p` is recorded separately:
it is a barrier Hessian and is not the Fisher information of that model.
No Cramér--Rao bound is asserted here, since that requires an estimator and an
unbiasedness hypothesis.
-/

/-- Bernoulli likelihood on the outcomes `true` (success) and `false` (failure). -/
def bernoulliLikelihood (p : ℝ) (outcome : Bool) : ℝ :=
  if outcome then p else 1 - p

/-- Log likelihood of a Bernoulli observation. -/
def bernoulliLogLikelihood (p : ℝ) (outcome : Bool) : ℝ :=
  Real.log (bernoulliLikelihood p outcome)

/-- The score `d/dp log likelihood` on the open Bernoulli parameter interval. -/
def bernoulliScore (p : ℝ) (outcome : Bool) : ℝ :=
  if outcome then p⁻¹ else -(1 - p)⁻¹

/-- The finite-model Fisher information, defined as the expected squared score. -/
def FisherInformation (p : ℝ) : ℝ :=
  ∑ outcome : Bool,
    bernoulliLikelihood p outcome * (bernoulliScore p outcome) ^ 2

/-- Inverse Fisher information; no estimator bound is implicit in this name. -/
def inverseFisherInformation (p : ℝ) : ℝ :=
  1 / FisherInformation p

/-- The scalar negative-log barrier on the positive half-line. -/
def logBarrier (p : ℝ) : ℝ := -Real.log p

/-- The second derivative coefficient of `-log p`, defined on `p > 0`. -/
def logBarrierCurvature (p : ℝ) : ℝ := p⁻¹ ^ 2

/-- The score is the derivative of the Bernoulli log likelihood for `0 < p < 1`. -/
theorem hasDerivAt_bernoulliLogLikelihood {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (outcome : Bool) :
    HasDerivAt (fun x : ℝ => bernoulliLogLikelihood x outcome)
      (bernoulliScore p outcome) p := by
  cases outcome
  · have hlinear : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
      convert (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p) using 1
      · ext x
        simp
      · norm_num
    have hlog := hlinear.log (by linarith : 1 - p ≠ 0)
    change HasDerivAt (fun x : ℝ => Real.log (1 - x)) _ p at hlog
    have hcoef : -1 / (1 - p) = -(1 - p)⁻¹ := by
      field_simp [(sub_pos.mpr hp₁).ne']
    rw [hcoef] at hlog
    simpa [bernoulliLogLikelihood, bernoulliLikelihood, bernoulliScore] using hlog
  · have hlog := Real.hasDerivAt_log hp₀.ne'
    change HasDerivAt (fun x : ℝ => Real.log x) _ p at hlog
    simpa [bernoulliLogLikelihood, bernoulliLikelihood, bernoulliScore] using hlog

/-- Exact Fisher information of a Bernoulli observation: `1 / (p (1-p))`. -/
theorem fisherInformation_eq_bernoulli_formula {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    FisherInformation p = 1 / (p * (1 - p)) := by
  simp [FisherInformation, bernoulliLikelihood, bernoulliScore]
  have hp : p ≠ 0 := hp₀.ne'
  have hq : 1 - p ≠ 0 := (sub_pos.mpr hp₁).ne'
  field_simp [hp, hq]
  ring_nf

/-- Fisher information in the Bernoulli model is strictly positive in its domain. -/
theorem fisherInformation_pos {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    0 < FisherInformation p := by
  rw [fisherInformation_eq_bernoulli_formula hp₀ hp₁]
  positivity

/-- The reciprocal Fisher coefficient is exactly `p (1-p)` in the model domain. -/
theorem inverseFisherInformation_eq {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    inverseFisherInformation p = p * (1 - p) := by
  rw [inverseFisherInformation, fisherInformation_eq_bernoulli_formula hp₀ hp₁]
  field_simp

/-- The negative-log barrier has first derivative `-1/p` on its domain. -/
theorem hasDerivAt_logBarrier {p : ℝ} (hp : 0 < p) :
    HasDerivAt logBarrier (-p⁻¹) p := by
  change HasDerivAt (fun x : ℝ => -Real.log x) _ _
  exact (Real.hasDerivAt_log hp.ne').neg

/-- The derivative of the barrier gradient is its reciprocal-square Hessian. -/
theorem hasDerivAt_logBarrierGradient {p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun x : ℝ => -x⁻¹) (logBarrierCurvature p) p := by
  have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(p ^ 2)⁻¹) p :=
    hasDerivAt_inv hp.ne'
  convert hinv.neg using 1
  dsimp [logBarrierCurvature]
  field_simp [hp.ne']

/-- The barrier curvature and Bernoulli Fisher information differ at `p = 1/3`. -/
theorem logBarrierCurvature_ne_fisherInformation_at_third :
    logBarrierCurvature (1 / 3 : ℝ) ≠ FisherInformation (1 / 3 : ℝ) := by
  norm_num [logBarrierCurvature, FisherInformation, bernoulliLikelihood, bernoulliScore]

/-- The log barrier itself diverges when its positive scalar argument tends to zero. -/
theorem logBarrier_tendsto_atTop :
    Filter.Tendsto logBarrier (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  change Filter.Tendsto (fun p : ℝ => -Real.log p) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop
  exact Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

/-- Its Hessian diverges to positive infinity at the boundary `p = 0`. -/
theorem logBarrierCurvature_tendsto_atTop :
    Filter.Tendsto logBarrierCurvature (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hinv : Filter.Tendsto (fun p : ℝ => p⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero
  have hlarge : ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0), 1 ≤ p⁻¹ :=
    hinv.eventually (Filter.eventually_ge_atTop 1)
  have hsquare : Filter.Tendsto (fun p : ℝ => (p⁻¹) * (p⁻¹))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    apply Filter.tendsto_atTop_mono' _ ?_ hinv
    filter_upwards [hlarge] with p hp
    nlinarith
  change Filter.Tendsto (fun p : ℝ => (p⁻¹) ^ 2)
    (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop
  simpa only [pow_two] using hsquare

/-- Bernoulli Fisher information also diverges at the zero-probability boundary. -/
theorem fisherInformation_tendsto_atTop :
    Filter.Tendsto FisherInformation (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hlt : ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0), p < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  have hbound : ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0), p⁻¹ ≤ FisherInformation p := by
    filter_upwards [self_mem_nhdsWithin, hlt] with p hp₀ hp₁
    rw [fisherInformation_eq_bernoulli_formula hp₀ hp₁]
    have hden : p * (1 - p) ≤ p := by
      calc p * (1 - p) ≤ p * 1 :=
            mul_le_mul_of_nonneg_left (sub_le_self 1 hp₀.le) hp₀.le
        _ = p := mul_one p
    simpa only [one_div] using
      (one_div_le_one_div_of_le (mul_pos hp₀ (sub_pos.mpr hp₁)) hden)
  exact Filter.tendsto_atTop_mono' _ hbound tendsto_inv_nhdsGT_zero

end

end InfoGeometry.InformationGeometry.FisherMetric

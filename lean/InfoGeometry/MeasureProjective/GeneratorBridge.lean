/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.MeasureProjective
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Measure.DiscreteRN
import InfoGeometry.Measure.Normalized
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

set_option autoImplicit false

namespace InfoGeometry.MeasureProjective.GeneratorBridge

open MeasureTheory
open MeasureProjective
open InfoGeometry.Measure.DiscreteRN
open InfoGeometry.MeasureProjective.Normalized

variable {α : Type*} [MeasurableSpace α] [Countable α] [Nonempty α]
  [MeasurableSingletonClass α]

/--
On the PMF slice, the projective logarithmic generator evaluates almost everywhere
to the negative log-ratio of the probability mass functions.
-/
theorem logGenerator_pmf_eq_log_div (P Q : PMF α)
    [P.toMeasure.HaveLebesgueDecomposition Q.toMeasure]
    (hPQ : P.toMeasure.AbsolutelyContinuous Q.toMeasure) :
    ProjectiveState.logGenerator (pmfToProjectiveState Q) (pmfToProjectiveState P)
      =ᶠ[ae P.toMeasure] fun x => - Real.log ((P x).toReal / (Q x).toReal) := by
  have h_rn := rnDeriv_pmf_eq_div P Q hPQ
  filter_upwards [h_rn] with x hx_rn
  unfold ProjectiveState.logGenerator logPotential
  simp only [normalize_pmfToProjectiveState, pmfToProbMeasure, ProbabilityMeasure.coe_mk]
  rw [MeasureTheory.llr_def]
  simp only [hx_rn]
  rw [ENNReal.toReal_div]

end InfoGeometry.MeasureProjective.GeneratorBridge

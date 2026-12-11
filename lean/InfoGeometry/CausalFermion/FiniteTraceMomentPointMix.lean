/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteCompactMeasureKKT
import InfoGeometry.CausalFermion.FiniteCompactConstrainedMeasureMinimizer

set_option autoImplicit false

noncomputable section

/-!
# Trace moment under a point mixture

The real trace moment is affine under convex interpolation with a point mass.
The only analytic hypothesis is integrability of the base measure's real
trace function. This identity supplies feasibility of point-mixture
variations in a fixed trace fiber; it does not assert a first-variation or
KKT condition for the CFS action.
-/

namespace InfoGeometry.CausalFermion

open MeasureTheory

variable {n d : ℕ}

/-- The mean real trace is preserved by mixing a trace-`τ` probability with a
Dirac mass at an operator whose real trace is also `τ`. The explicit
integrability hypothesis is precisely what justifies the Bochner integral
over the base measure. -/
theorem finiteCFSMeasureTraceMoment_pointMix_eq_of_integrable
    (μ : ProbabilityMeasure (FiniteCFSOperator n d))
    (htraceInt : Integrable finiteCFSOperatorRealTrace
      (μ : Measure (FiniteCFSOperator n d))) {τ : ℝ}
    (hμ : finiteCFSMeasureTraceMoment (n := n) (d := d) μ = τ)
    (A : FiniteCFSOperator n d)
    (hA : finiteCFSOperatorRealTrace A = τ)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    finiteCFSMeasureTraceMoment (n := n) (d := d)
      (compactPointMix μ A t ht0 ht1) = τ := by
  let ν : ProbabilityMeasure (FiniteCFSOperator n d) :=
    compactPointMix μ A t ht0 ht1
  let a := compactPointMixLeftCoeff t ht1
  let b := compactPointMixRightCoeff t ht0
  have hab : (a : ℝ) = 1 - t := by
    dsimp [a, compactPointMixLeftCoeff]
    rfl
  have hbb : (b : ℝ) = t := by
    dsimp [b, compactPointMixRightCoeff]
    rfl
  have hdiracInt : Integrable finiteCFSOperatorRealTrace
      (Measure.dirac A) := integrable_dirac (by simp)
  have hmixIntLeft : Integrable finiteCFSOperatorRealTrace
      (a • (μ : Measure (FiniteCFSOperator n d))) :=
    htraceInt.smul_measure_nnreal
  have hmixIntRight : Integrable finiteCFSOperatorRealTrace
      (b • Measure.dirac A) := hdiracInt.smul_measure_nnreal
  have hmixMeasure : (ν : Measure (FiniteCFSOperator n d)) =
      a • (μ : Measure (FiniteCFSOperator n d)) + b • Measure.dirac A := by
    rfl
  have hμint : (∫ X, finiteCFSOperatorRealTrace X
      ∂(μ : Measure (FiniteCFSOperator n d))) = τ := by
    simpa [finiteCFSMeasureTraceMoment] using hμ
  change (∫ X, finiteCFSOperatorRealTrace X
    ∂(ν : Measure (FiniteCFSOperator n d))) = τ
  calc
    (∫ X, finiteCFSOperatorRealTrace X
        ∂(ν : Measure (FiniteCFSOperator n d))) =
      ∫ X, finiteCFSOperatorRealTrace X ∂
        (a • (μ : Measure (FiniteCFSOperator n d)) +
          b • Measure.dirac A) := by rw [hmixMeasure]
    _ = (∫ X, finiteCFSOperatorRealTrace X
          ∂(a • (μ : Measure (FiniteCFSOperator n d)))) +
        ∫ X, finiteCFSOperatorRealTrace X ∂(b • Measure.dirac A) :=
      integral_add_measure hmixIntLeft hmixIntRight
    _ = (a : ℝ) * (∫ X, finiteCFSOperatorRealTrace X
          ∂(μ : Measure (FiniteCFSOperator n d))) +
        (b : ℝ) * finiteCFSOperatorRealTrace A := by
      rw [integral_smul_nnreal_measure, integral_smul_nnreal_measure,
        integral_dirac]
      change ((a : ℝ) * (∫ X, finiteCFSOperatorRealTrace X
        ∂(μ : Measure (FiniteCFSOperator n d))) +
        (b : ℝ) * finiteCFSOperatorRealTrace A) = _
      rfl
    _ = τ := by rw [hab, hbb, hμint, hA]; ring

end InfoGeometry.CausalFermion

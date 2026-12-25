/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import InfoGeometry.Canonical.FiniteFisherRaoSquareRoot
import InfoGeometry.LLM.AttentionEntropyProductionFlow

/-!
# Fisher geometry of the attention square-root amplitude

The attention-flow owner represents an interior finite simplex by
`AttentionFlow.SimplexState` and proves that its natural-gradient velocity has
Fisher squared norm equal to the variance of the score. The canonical finite
Fisher owner represents the same data by `StrictProbability` and proves that
the differential of `p ↦ 2 * sqrt p` pulls the Fisher pairing back to the
Euclidean pairing. This file connects those two existing owners and verifies
that the canonical differential is the derivative of the coordinate curve.

The results are finite-dimensional and use strictly positive probabilities.
They do not assert a boundary extension or an infinite-dimensional
identification.
-/

noncomputable section

namespace InfoGeometry.LLM.AttentionSquareRootFisherBridge

open InfoGeometry.Canonical.FiniteFisherRaoSquareRoot
open InfoGeometry.LLM.AttentionFlow

variable {ι : Type*} [Fintype ι]

/-- Regard the LLM owner's strictly positive normalized state as the canonical
finite Fisher probability object. -/
def toStrictProbability (s : SimplexState ι) : StrictProbability ι where
  probability := s.p
  probability_pos := s.pos
  sum_probability := s.sum_one

@[simp] theorem toStrictProbability_probability (s : SimplexState ι) :
    (toStrictProbability s).probability = s.p := rfl

/-- The affine probability curve `p + t u`, mapped coordinatewise by
`p ↦ 2 * sqrt p`. -/
def twoSqrtAffineCurve (s : SimplexState ι) (u : ι → ℝ) (t : ℝ) : ι → ℝ :=
  fun i => 2 * Real.sqrt (s.p i + t * u i)

/-- The coordinate derivative of the radius-two square-root amplitude is the
canonical Fisher differential `uᵢ / sqrt(pᵢ)`. -/
theorem hasDerivAt_twoSqrtAffineCurve_coordinate
    (s : SimplexState ι) (u : ι → ℝ) (i : ι) :
    HasDerivAt (fun t : ℝ => twoSqrtAffineCurve s u t i)
      (u i / Real.sqrt (s.p i)) 0 := by
  change HasDerivAt (fun t : ℝ => 2 * Real.sqrt (s.p i + t * u i))
    (u i / Real.sqrt (s.p i)) 0
  have hpath : HasDerivAt (fun t : ℝ => s.p i + t * u i) (u i) 0 := by
    simpa only [one_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (u i)).const_add (s.p i)
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (s.p i + t * u i))
      (u i / (2 * Real.sqrt (s.p i))) 0 := by
    have hstart : 0 < s.p i + (0 : ℝ) * u i := by
      simpa using s.pos i
    simpa using hpath.sqrt (ne_of_gt hstart)
  have hsqrt_ne : Real.sqrt (s.p i) ≠ 0 :=
    (Real.sqrt_ne_zero').2 (s.pos i)
  have hscaled := hsqrt.const_mul (2 : ℝ)
  have hderiv : 2 * (u i / (2 * Real.sqrt (s.p i))) =
      u i / Real.sqrt (s.p i) := by
    field_simp [hsqrt_ne]
  rw [hderiv] at hscaled
  exact hscaled

/-- Along the actual LLM natural-gradient direction, the derivative of each
square-root amplitude coordinate is the canonical two-square-root differential.
-/
theorem attentionFlow_amplitude_coordinate_deriv
    (s : SimplexState ι) (g : ι → ℝ) (i : ι) :
    HasDerivAt
      (fun t : ℝ => twoSqrtAffineCurve s (attentionFlowVelocity s g) t i)
      ((toStrictProbability s).twoSqrtDifferential
        (attentionFlowVelocity s g) i) 0 := by
  rw [StrictProbability.twoSqrtDifferential_apply]
  exact hasDerivAt_twoSqrtAffineCurve_coordinate s _ i

/-- The normalized attention state maps to the radius-two sphere under the
canonical square-root amplitude. -/
theorem attentionState_amplitude_normSq (s : SimplexState ι) :
    ∑ i : ι, ((toStrictProbability s).twoSqrtAmplitude i) ^ 2 = 4 :=
  (toStrictProbability s).twoSqrtAmplitude_normSq

/-- The square-root image of the attention-flow velocity is tangent to that
radius-two sphere, because the probability velocity sums to zero. -/
theorem attentionFlow_amplitude_velocity_tangent
    (s : SimplexState ι) (g : ι → ℝ) :
    (toStrictProbability s).euclideanPair
      (toStrictProbability s).twoSqrtAmplitude
      ((toStrictProbability s).twoSqrtDifferential
        (attentionFlowVelocity s g)) = 0 := by
  exact (toStrictProbability s).amplitude_orthogonal_differential
    ⟨attentionFlowVelocity s g, flow_preserves_simplex s g⟩

/-- The Euclidean squared speed of the square-root amplitude along the
attention flow equals the Fisher–Rao velocity norm, hence the score variance.
-/
theorem attentionFlow_amplitude_speedSq_eq_variance
    (s : SimplexState ι) (g : ι → ℝ) :
    (toStrictProbability s).euclideanPair
      ((toStrictProbability s).twoSqrtDifferential
        (attentionFlowVelocity s g))
      ((toStrictProbability s).twoSqrtDifferential
        (attentionFlowVelocity s g)) =
      fisherRaoVelocityNormSq s g := by
  let P := toStrictProbability s
  calc
    P.euclideanPair (P.twoSqrtDifferential (attentionFlowVelocity s g))
        (P.twoSqrtDifferential (attentionFlowVelocity s g)) =
      P.fisherPair (attentionFlowVelocity s g) (attentionFlowVelocity s g) :=
        P.euclideanPair_twoSqrtDifferential _ _
    _ = ∑ i : ι, (attentionFlowVelocity s g i) ^ 2 / s.p i := by
      change (∑ i : ι,
        attentionFlowVelocity s g i * attentionFlowVelocity s g i / s.p i) = _
      apply Finset.sum_congr rfl
      intro i hi
      rw [sq]
    _ = fisherRaoVelocityNormSq s g := velocity_fisher_rao_norm_eq s g

end InfoGeometry.LLM.AttentionSquareRootFisherBridge

end noncomputable section

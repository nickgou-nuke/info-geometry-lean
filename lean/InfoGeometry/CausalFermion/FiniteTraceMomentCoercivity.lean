/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteMeasureTightness
import InfoGeometry.CausalFermion.FiniteTraceConstrainedMeasureMinimizer

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.CausalFermion

open MeasureTheory
open Filter
open scoped BigOperators

open BoundedContinuousFunction
open scoped Topology

variable {n d : ℕ}

private def boundedMomentClip (R : ℝ) (x : ℝ) : ℝ :=
  max (-R) (min R x)

private theorem boundedMomentClip_abs_le {R x : ℝ} (hR : 0 < R) :
    |boundedMomentClip R x| ≤ R := by
  have hRR : -R ≤ R := le_of_lt (by linarith [hR])
  apply abs_le.mpr
  constructor
  · exact le_max_left _ _
  · apply max_le
    · exact hRR
    · exact min_le_left _ _

private theorem boundedMomentClip_eq_self {R x : ℝ}
    (hlo : -R ≤ x) (hhi : x ≤ R) : boundedMomentClip R x = x := by
  simp [boundedMomentClip, min_eq_right hhi, max_eq_right hlo]

private theorem boundedMomentClip_eq_upper {R x : ℝ}
    (h : R < x) (hR : 0 < R) : boundedMomentClip R x = R := by
  have hRR : -R ≤ R := le_of_lt (by linarith [hR])
  simp [boundedMomentClip, min_eq_left h.le, max_eq_right hRR]

private theorem boundedMomentClip_eq_lower {R x : ℝ}
    (h : x < -R) (hR : 0 < R) : boundedMomentClip R x = -R := by
  have hmin : min R x = x := min_eq_right (le_of_lt (by linarith [hR]))
  rw [boundedMomentClip, hmin, max_eq_left h.le]

private theorem abs_sub_boundedMomentClip_le_sq_div {R x : ℝ} (hR : 0 < R) :
    |x - boundedMomentClip R x| ≤ x ^ 2 / R := by
  by_cases hupper : R < x
  · rw [boundedMomentClip_eq_upper hupper hR,
      abs_of_nonneg (sub_nonneg.mpr hupper.le)]
    apply (le_div_iff₀ hR).2
    nlinarith [sq_nonneg (x - R / 2)]
  · by_cases hlower : x < -R
    · rw [boundedMomentClip_eq_lower hlower hR,
        abs_of_nonpos (sub_nonpos.mpr (by linarith))]
      apply (le_div_iff₀ hR).2
      nlinarith [sq_nonneg (x + R / 2)]
    · have hlo : -R ≤ x := le_of_not_gt hlower
      have hhi : x ≤ R := le_of_not_gt hupper
      rw [boundedMomentClip_eq_self hlo hhi]
      simpa using div_nonneg (sq_nonneg x) hR.le

private def boundedMomentClipBCF {X : Type*} [TopologicalSpace X]
    (R : ℝ) (f : C(X, ℝ)) (hR : 0 < R) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => boundedMomentClip R (f x),
      (continuous_const.max (continuous_const.min f.continuous))⟩
    (2 * R) (by
      intro x y
      calc
        dist (boundedMomentClip R (f x)) (boundedMomentClip R (f y)) ≤
            dist (boundedMomentClip R (f x)) 0 +
              dist 0 (boundedMomentClip R (f y)) := dist_triangle _ _ _
        _ = |boundedMomentClip R (f x)| +
              |boundedMomentClip R (f y)| := by
                simp [Real.dist_eq]
        _ ≤ R + R := add_le_add
              (boundedMomentClip_abs_le hR) (boundedMomentClip_abs_le hR)
        _ = 2 * R := by ring)

private theorem integral_sub_boundedMomentClip_abs_le
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {f : X → ℝ} (hf : Continuous f) (μ : ProbabilityMeasure X)
    (hfi : Integrable f (μ : Measure X))
    (hfiSq : Integrable (fun x => f x ^ 2) (μ : Measure X))
    {C R : ℝ} (hC : ∫ x, f x ^ 2 ∂(μ : Measure X) ≤ C)
    (hR : 0 < R) :
    |(∫ x, f x ∂(μ : Measure X)) -
      ∫ x, boundedMomentClip R (f x) ∂(μ : Measure X)| ≤ C / R := by
  let g : X → ℝ := fun x => f x - boundedMomentClip R (f x)
  have hg : Integrable g (μ : Measure X) := by
    apply hfi.sub
    exact (boundedMomentClipBCF R ⟨f, hf⟩ hR).integrable _
  have hclip : Integrable
      (fun x => boundedMomentClip R (f x)) (μ : Measure X) :=
    (boundedMomentClipBCF R ⟨f, hf⟩ hR).integrable _
  have hbound : ∀ x, |g x| ≤ f x ^ 2 / R := by
    intro x
    exact abs_sub_boundedMomentClip_le_sq_div hR
  have hmono :
      (∫ x, |g x| ∂(μ : Measure X)) ≤
        ∫ x, f x ^ 2 / R ∂(μ : Measure X) := by
    apply integral_mono hg.abs (hfiSq.div_const R)
    exact hbound
  have hsub :
      (∫ x, g x ∂(μ : Measure X)) =
        (∫ x, f x ∂(μ : Measure X)) -
          ∫ x, boundedMomentClip R (f x) ∂(μ : Measure X) := by
    dsimp [g]
    rw [integral_sub hfi hclip]
  have hnorm :
      |∫ x, f x ∂(μ : Measure X) -
        ∫ x, boundedMomentClip R (f x) ∂(μ : Measure X)| ≤
        ∫ x, |g x| ∂(μ : Measure X) := by
    calc
      |∫ x, f x ∂(μ : Measure X) -
          ∫ x, boundedMomentClip R (f x) ∂(μ : Measure X)| =
          ‖∫ x, g x ∂(μ : Measure X)‖ := by
            rw [Real.norm_eq_abs, ← hsub]
      _ ≤ ∫ x, ‖g x‖ ∂(μ : Measure X) :=
        norm_integral_le_integral_norm g
      _ = ∫ x, |g x| ∂(μ : Measure X) := by
        simp [Real.norm_eq_abs]
  have hRintegral :
      (∫ x, f x ^ 2 / R ∂(μ : Measure X)) =
        (∫ x, f x ^ 2 ∂(μ : Measure X)) / R := by
    exact integral_div R (fun x => f x ^ 2)
  rw [hRintegral] at hmono
  exact hnorm.trans (hmono.trans (div_le_div_of_nonneg_right hC hR.le))

/-- The square of the real trace is controlled by the realified Frobenius
square, with a dimension factor. This is the finite-dimensional pointwise
estimate needed to turn action coercivity into uniform integrability of the
trace. -/
theorem finiteCFSOperatorRealTrace_sq_le_dimension_mul_realifiedFrobeniusSq
    (A : FiniteCFSOperator n d) :
    (finiteCFSOperatorRealTrace A) ^ 2 ≤
      (d : ℝ) ^ 2 * finiteCFSOperatorRealifiedFrobeniusSq A := by
  have htrace : finiteCFSOperatorRealTrace A =
      ∑ i : Fin d, (A.1 i i).re := by
    simp [finiteCFSOperatorRealTrace, Matrix.trace]
  rw [htrace]
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := (Finset.univ : Finset (Fin d)))
    (f := fun i : Fin d => (A.1 i i).re)
  have hdiag : (∑ i : Fin d, ((A.1 i i).re) ^ 2) ≤
      (d : ℝ) * finiteCFSOperatorRealifiedFrobeniusSq A := by
    calc
      (∑ i : Fin d, ((A.1 i i).re) ^ 2) ≤
          ∑ i : Fin d, finiteCFSOperatorRealifiedFrobeniusSq A :=
        Finset.sum_le_sum fun i hi => by
          unfold finiteCFSOperatorRealifiedFrobeniusSq
          simpa [finiteCFSOperatorRealCoordinates, matrixEntryRealCoordinate] using
            (Finset.single_le_sum
              (fun k (_ : k ∈ Finset.univ) =>
                sq_nonneg (finiteCFSOperatorRealCoordinates A k))
              (Finset.mem_univ ((i, i), false)))
      _ = (d : ℝ) * finiteCFSOperatorRealifiedFrobeniusSq A := by
        simp
  calc
    (∑ i : Fin d, (A.1 i i).re) ^ 2 ≤
        (d : ℝ) * ∑ i : Fin d, ((A.1 i i).re) ^ 2 := by
      simpa using hcs
    _ ≤ (d : ℝ) * ((d : ℝ) *
        finiteCFSOperatorRealifiedFrobeniusSq A) :=
      mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg d)
    _ = (d : ℝ) ^ 2 * finiteCFSOperatorRealifiedFrobeniusSq A := by ring

/-- Finite `κ = 1` action makes the square of the real trace Bochner
integrable on the admissible probability-measure carrier. -/
theorem finiteCFSMeasureAction_finite_implies_realTraceSq_integrable
    (μ : ProbabilityMeasure (FiniteCFSOperator n d))
    (hfinite : finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
      (μ : Measure (FiniteCFSOperator n d))
      (μ : Measure (FiniteCFSOperator n d)) ≠ ⊤)
    (hn : 0 < n) :
    Integrable (fun A : FiniteCFSOperator n d =>
      (finiteCFSOperatorRealTrace A) ^ 2)
      (μ : Measure (FiniteCFSOperator n d)) := by
  let ν : Measure (FiniteCFSOperator n d) := μ
  have hF := finiteCFSMeasureAction_finite_implies_realifiedFrobenius_integrable
    μ hfinite hn
  have hF' : Integrable finiteCFSOperatorRealifiedFrobeniusSq ν := by
    simpa [ν] using hF
  have hFscaled : Integrable (fun A : FiniteCFSOperator n d =>
      (d : ℝ) ^ 2 * finiteCFSOperatorRealifiedFrobeniusSq A) ν :=
    hF'.const_mul ((d : ℝ) ^ 2)
  apply hFscaled.mono'
    (continuous_finiteCFSOperatorRealTrace.pow 2).aestronglyMeasurable
  filter_upwards with A
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact finiteCFSOperatorRealTrace_sq_le_dimension_mul_realifiedFrobeniusSq A

/-- The first real-trace moment is integrable whenever the finite action is
finite. The probability normalization and the trace-square integrability
bound supply an integrable quadratic majorant. -/
theorem finiteCFSMeasureAction_finite_implies_realTrace_integrable
    (μ : ProbabilityMeasure (FiniteCFSOperator n d))
    (hfinite : finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
      (μ : Measure (FiniteCFSOperator n d))
      (μ : Measure (FiniteCFSOperator n d)) ≠ ⊤)
    (hn : 0 < n) :
    Integrable finiteCFSOperatorRealTrace
      (μ : Measure (FiniteCFSOperator n d)) := by
  have hsq := finiteCFSMeasureAction_finite_implies_realTraceSq_integrable
    μ hfinite hn
  have hmajorant : Integrable
      (fun A : FiniteCFSOperator n d =>
        (1 + (finiteCFSOperatorRealTrace A) ^ 2) / 2)
      (μ : Measure (FiniteCFSOperator n d)) := by
    exact ((integrable_const (1 : ℝ)).add hsq).div_const 2
  apply hmajorant.mono'
    continuous_finiteCFSOperatorRealTrace.aestronglyMeasurable
  filter_upwards with A
  have hnonneg : 0 ≤
      (1 + (finiteCFSOperatorRealTrace A) ^ 2) / 2 := by positivity
  have hbound : |finiteCFSOperatorRealTrace A| ≤
      (1 + (finiteCFSOperatorRealTrace A) ^ 2) / 2 := by
    nlinarith [sq_nonneg (|finiteCFSOperatorRealTrace A| - 1),
      sq_abs (finiteCFSOperatorRealTrace A)]
  simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hbound

private theorem boundedMomentClip_integral_error
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {f : X → ℝ} (hf : Continuous f) (μ : ProbabilityMeasure X)
    (hfi : Integrable f (μ : Measure X))
    (hfiSq : Integrable (fun x => f x ^ 2) (μ : Measure X))
    {C R : ℝ} (hC : ∫ x, f x ^ 2 ∂(μ : Measure X) ≤ C)
    (hR : 0 < R) :
    |(∫ x, f x ∂(μ : Measure X)) -
      ∫ x, boundedMomentClip R (f x) ∂(μ : Measure X)| ≤ C / R :=
  integral_sub_boundedMomentClip_abs_le hf μ hfi hfiSq hC hR

/-- Weak convergence of probability measures preserves the expectation of a
continuous real function when the function has a common integrable second
moment bound. The proof uses bounded continuous clipping tests and the explicit
`C / R` tail estimate; no boundedness of the original function is assumed. -/
theorem tendsto_integral_of_weak_of_uniform_second_moment
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [T2Space X] [BorelSpace X]
    [SecondCountableTopology X] [TopologicalSpace.PseudoMetrizableSpace X]
    (f : C(X, ℝ))
    (μseq : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (hweak : Tendsto μseq atTop (𝓝 μ))
    (C : ℝ) (hC : 0 ≤ C)
    (hfi : ∀ j, Integrable (fun x => f x) (μseq j : Measure X))
    (hfiLimit : Integrable (fun x => f x) (μ : Measure X))
    (hfiSq : ∀ j, Integrable (fun x => f x ^ 2) (μseq j : Measure X))
    (hfiSqLimit : Integrable (fun x => f x ^ 2) (μ : Measure X))
    (hmoment : ∀ j, ∫ x, f x ^ 2 ∂(μseq j : Measure X) ≤ C)
    (hmomentLimit : ∫ x, f x ^ 2 ∂(μ : Measure X) ≤ C) :
    Tendsto (fun j => ∫ x, f x ∂(μseq j : Measure X)) atTop
      (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R : ℝ := 6 * C / ε + 1
  have hR : 0 < R := by
    dsimp [R]
    positivity
  have hscaledC : 0 ≤ 6 * C / ε :=
    div_nonneg (mul_nonneg (by norm_num) hC) hε.le
  have hCR : C / R ≤ ε / 6 := by
    rw [div_le_iff₀ hR]
    dsimp [R]
    field_simp [ne_of_gt hε]
    nlinarith [hscaledC]
  let fClip := boundedMomentClipBCF R f hR
  have hclip :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) fClip
  have hclip' : Tendsto
      (fun j => ∫ x, boundedMomentClip R (f x) ∂(μseq j : Measure X)) atTop
      (𝓝 (∫ x, boundedMomentClip R (f x) ∂(μ : Measure X))) := by
    change Tendsto (fun j => ∫ x, (fClip : X → ℝ) x
      ∂(μseq j : Measure X)) atTop
      (𝓝 (∫ x, (fClip : X → ℝ) x ∂(μ : Measure X)))
    exact hclip
  have hclipEventually : ∀ᶠ j in atTop,
      dist (∫ x, boundedMomentClip R (f x) ∂(μseq j : Measure X))
        (∫ x, boundedMomentClip R (f x) ∂(μ : Measure X)) < ε / 3 :=
    Metric.tendsto_nhds.mp hclip' (ε / 3) (by linarith)
  filter_upwards [hclipEventually] with j hj
  have herrorSeq := boundedMomentClip_integral_error f.continuous
    (μseq j) (hfi j) (hfiSq j) (hmoment j) hR
  have herrorLimit := boundedMomentClip_integral_error f.continuous
    μ hfiLimit hfiSqLimit hmomentLimit hR
  have hmiddle :
      |(∫ x, boundedMomentClip R (f x) ∂(μseq j : Measure X)) -
        ∫ x, boundedMomentClip R (f x) ∂(μ : Measure X)| < ε / 3 := by
    simpa [Real.dist_eq] using hj
  have htriangle :
      dist (∫ x, f x ∂(μseq j : Measure X))
          (∫ x, f x ∂(μ : Measure X)) ≤
        |(∫ x, f x ∂(μseq j : Measure X)) -
            ∫ x, boundedMomentClip R (f x) ∂(μseq j : Measure X)| +
          |(∫ x, boundedMomentClip R (f x) ∂(μseq j : Measure X)) -
            ∫ x, boundedMomentClip R (f x) ∂(μ : Measure X)| +
          |(∫ x, boundedMomentClip R (f x) ∂(μ : Measure X)) -
            ∫ x, f x ∂(μ : Measure X)| := by
    rw [Real.dist_eq]
    calc
      |(∫ x, f x ∂(μseq j : Measure X)) -
          ∫ x, f x ∂(μ : Measure X)| ≤
        |(∫ x, f x ∂(μseq j : Measure X)) -
            ∫ x, boundedMomentClip R (f x) ∂(μseq j : Measure X)| +
          |(∫ x, boundedMomentClip R (f x) ∂(μseq j : Measure X)) -
            ∫ x, f x ∂(μ : Measure X)| := abs_sub_le _ _ _
      _ ≤
        |(∫ x, f x ∂(μseq j : Measure X)) -
            ∫ x, boundedMomentClip R (f x) ∂(μseq j : Measure X)| +
          (|(∫ x, boundedMomentClip R (f x) ∂(μseq j : Measure X)) -
              ∫ x, boundedMomentClip R (f x) ∂(μ : Measure X)| +
            |(∫ x, boundedMomentClip R (f x) ∂(μ : Measure X)) -
              ∫ x, f x ∂(μ : Measure X)|) := by
          gcongr
          exact abs_sub_le _ _ _
      _ = _ := by ring
  have hfinal :
      dist (∫ x, f x ∂(μseq j : Measure X))
          (∫ x, f x ∂(μ : Measure X)) < ε := by
    have herrorLimit' :
        |(∫ x, boundedMomentClip R (f x) ∂(μ : Measure X)) -
          ∫ x, f x ∂(μ : Measure X)| ≤ C / R := by
      rw [abs_sub_comm]
      exact herrorLimit
    nlinarith [htriangle, herrorSeq, herrorLimit', hmiddle, hCR]
  exact hfinal

/-- A finite `κ = 1` action gives an explicit second-moment bound for the real
trace on the full finite admissible subtype. The estimate is
`∫ trace² ≤ d² * sqrt (2 d² * action.toReal)`. -/
theorem finiteCFSMeasureAction_realTrace_secondMoment_le_sqrt_action
    (μ : ProbabilityMeasure (FiniteCFSOperator n d))
    (hfinite : finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
      (μ : Measure (FiniteCFSOperator n d))
      (μ : Measure (FiniteCFSOperator n d)) ≠ ⊤)
    (hn : 0 < n) :
    ∫ A, (finiteCFSOperatorRealTrace A) ^ 2
      ∂(μ : Measure (FiniteCFSOperator n d)) ≤
      (d : ℝ) ^ 2 * Real.sqrt (2 * (d : ℝ) ^ 2 *
        (finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
          (μ : Measure (FiniteCFSOperator n d))
          (μ : Measure (FiniteCFSOperator n d))).toReal) := by
  let ν : Measure (FiniteCFSOperator n d) := μ
  have hF := finiteCFSMeasureAction_finite_implies_realifiedFrobenius_integrable
    μ hfinite hn
  have hF' : Integrable finiteCFSOperatorRealifiedFrobeniusSq ν := by
    simpa [ν] using hF
  have hFnn : ∀ᵐ A ∂ν, 0 ≤ finiteCFSOperatorRealifiedFrobeniusSq A :=
    Filter.Eventually.of_forall finiteCFSOperatorRealifiedFrobeniusSq_nonneg
  have htraceSqMeas : AEStronglyMeasurable
      (fun A : FiniteCFSOperator n d =>
        (finiteCFSOperatorRealTrace A) ^ 2) ν :=
    (continuous_finiteCFSOperatorRealTrace.pow 2).aestronglyMeasurable
  have hFscaled : Integrable (fun A : FiniteCFSOperator n d =>
      (d : ℝ) ^ 2 * finiteCFSOperatorRealifiedFrobeniusSq A) ν :=
    hF'.const_mul ((d : ℝ) ^ 2)
  have htraceSqInt : Integrable
      (fun A : FiniteCFSOperator n d =>
        (finiteCFSOperatorRealTrace A) ^ 2) ν := by
    apply hFscaled.mono' htraceSqMeas
    filter_upwards with A
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact finiteCFSOperatorRealTrace_sq_le_dimension_mul_realifiedFrobeniusSq A
  have hpoint : ∀ A : FiniteCFSOperator n d,
      (finiteCFSOperatorRealTrace A) ^ 2 ≤
        (d : ℝ) ^ 2 * finiteCFSOperatorRealifiedFrobeniusSq A :=
    finiteCFSOperatorRealTrace_sq_le_dimension_mul_realifiedFrobeniusSq
  have hintegral := integral_mono htraceSqInt hFscaled (fun A => hpoint A)
  have hmoment := finiteCFSMeasureAction_realifiedFrobenius_moment_sq_le_toReal
    μ hfinite hn
  have hMnn : 0 ≤ ∫ A, finiteCFSOperatorRealifiedFrobeniusSq A ∂ν :=
    integral_nonneg_of_ae hFnn
  have hroot : Real.sqrt (2 * (d : ℝ) ^ 2 *
      (finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
        (μ : Measure (FiniteCFSOperator n d))
        (μ : Measure (FiniteCFSOperator n d))).toReal) ^ 2 =
      2 * (d : ℝ) ^ 2 *
        (finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
          (μ : Measure (FiniteCFSOperator n d))
          (μ : Measure (FiniteCFSOperator n d))).toReal := by
    rw [Real.sq_sqrt]
    positivity
  have hmoment_le :
      (∫ A, finiteCFSOperatorRealifiedFrobeniusSq A ∂ν) ≤
        Real.sqrt (2 * (d : ℝ) ^ 2 *
          (finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
            (μ : Measure (FiniteCFSOperator n d))
            (μ : Measure (FiniteCFSOperator n d))).toReal) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [hmoment]
  calc
    (∫ A, (finiteCFSOperatorRealTrace A) ^ 2 ∂ν) ≤
        (d : ℝ) ^ 2 *
          ∫ A, finiteCFSOperatorRealifiedFrobeniusSq A ∂ν := by
      simpa [MeasureTheory.integral_const_mul] using hintegral
    _ ≤ (d : ℝ) ^ 2 * Real.sqrt (2 * (d : ℝ) ^ 2 *
        (finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
          (μ : Measure (FiniteCFSOperator n d))
          (μ : Measure (FiniteCFSOperator n d))).toReal) :=
      mul_le_mul_of_nonneg_left hmoment_le (sq_nonneg _)

/- A uniform action bound and weak convergence imply a common second-moment
bound for the real trace, and hence convergence of its expectation. -/
theorem tendsto_finiteCFSMeasureTraceMoment_of_weak_of_uniform_action_bound
    (μseq : ℕ → ProbabilityMeasure (FiniteCFSOperator n d))
    (μ : ProbabilityMeasure (FiniteCFSOperator n d))
    (hweak : Tendsto μseq atTop (𝓝 μ))
    (hn : 0 < n) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ j, finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
      (μseq j : Measure (FiniteCFSOperator n d))
      (μseq j : Measure (FiniteCFSOperator n d)) ≤ ENNReal.ofReal C) :
    Tendsto (fun j => finiteCFSMeasureTraceMoment (n := n) (d := d) (μseq j))
      atTop (𝓝 (finiteCFSMeasureTraceMoment (n := n) (d := d) μ)) := by
  let actionSeq : ℕ → ENNReal := fun j =>
    finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
      (μseq j : Measure (FiniteCFSOperator n d))
      (μseq j : Measure (FiniteCFSOperator n d))
  have hliminf : atTop.liminf actionSeq ≤ ENNReal.ofReal C := by
    apply Filter.liminf_le_of_le ⟨0, by simp⟩
    intro y hy
    obtain ⟨j, hj⟩ := (hy.and (Filter.Eventually.of_forall hbound)).exists
    exact hj.1.trans hj.2
  have hboundLimit :
      finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
        (μ : Measure (FiniteCFSOperator n d))
        (μ : Measure (FiniteCFSOperator n d)) ≤ ENNReal.ofReal C := by
    calc
      _ ≤ atTop.liminf actionSeq := by
        simpa [actionSeq] using
          finiteCFSMeasureAction_le_liminf_of_tendsto_probabilityMeasure
            (n := n) (d := d) 1 (by norm_num) μseq μ hweak
      _ ≤ ENNReal.ofReal C := hliminf
  have hfiniteLimit :
      finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
        (μ : Measure (FiniteCFSOperator n d))
        (μ : Measure (FiniteCFSOperator n d)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hboundLimit
  have hfiniteSeq : ∀ j,
      finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
        (μseq j : Measure (FiniteCFSOperator n d))
        (μseq j : Measure (FiniteCFSOperator n d)) ≠ ⊤ := by
    intro j
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound j)
  let action : ProbabilityMeasure (FiniteCFSOperator n d) → ENNReal := fun ν =>
    finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
      (ν : Measure (FiniteCFSOperator n d)) (ν : Measure (FiniteCFSOperator n d))
  have htoRealLimit : (action μ).toReal ≤ C :=
    ENNReal.toReal_le_of_le_ofReal hC hboundLimit
  have htoRealSeq : ∀ j, (action (μseq j)).toReal ≤ C := by
    intro j
    exact ENNReal.toReal_le_of_le_ofReal hC (hbound j)
  let M : ℝ := (d : ℝ) ^ 2 * Real.sqrt (2 * (d : ℝ) ^ 2 * C)
  have hMnn : 0 ≤ M := by
    dsimp [M]
    positivity
  have hmomentLimit :
      ∫ A, (finiteCFSOperatorRealTrace A) ^ 2
        ∂(μ : Measure (FiniteCFSOperator n d)) ≤ M := by
    have hbase := finiteCFSMeasureAction_realTrace_secondMoment_le_sqrt_action
      μ hfiniteLimit hn
    have harg := mul_le_mul_of_nonneg_left htoRealLimit
      (show 0 ≤ 2 * (d : ℝ) ^ 2 by positivity)
    calc
      _ ≤ (d : ℝ) ^ 2 * Real.sqrt
          (2 * (d : ℝ) ^ 2 * (action μ).toReal) := by
        simpa [action] using hbase
      _ ≤ M := by
        dsimp [M]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt harg) (sq_nonneg _)
  have hmomentSeq : ∀ j,
      ∫ A, (finiteCFSOperatorRealTrace A) ^ 2
        ∂(μseq j : Measure (FiniteCFSOperator n d)) ≤ M := by
    intro j
    have hbase := finiteCFSMeasureAction_realTrace_secondMoment_le_sqrt_action
      (μseq j) (hfiniteSeq j) hn
    have harg := mul_le_mul_of_nonneg_left (htoRealSeq j)
      (show 0 ≤ 2 * (d : ℝ) ^ 2 by positivity)
    calc
      _ ≤ (d : ℝ) ^ 2 * Real.sqrt
          (2 * (d : ℝ) ^ 2 * (action (μseq j)).toReal) := by
        simpa [action] using hbase
      _ ≤ M := by
        dsimp [M]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt harg) (sq_nonneg _)
  have htraceI : Integrable finiteCFSOperatorRealTrace
      (μ : Measure (FiniteCFSOperator n d)) :=
    finiteCFSMeasureAction_finite_implies_realTrace_integrable μ hfiniteLimit hn
  have htraceSqI : Integrable (fun A : FiniteCFSOperator n d =>
      (finiteCFSOperatorRealTrace A) ^ 2)
      (μ : Measure (FiniteCFSOperator n d)) :=
    finiteCFSMeasureAction_finite_implies_realTraceSq_integrable μ hfiniteLimit hn
  have htraceSeqI : ∀ j, Integrable finiteCFSOperatorRealTrace
      (μseq j : Measure (FiniteCFSOperator n d)) := by
    intro j
    exact finiteCFSMeasureAction_finite_implies_realTrace_integrable
      (μseq j) (hfiniteSeq j) hn
  have htraceSqSeqI : ∀ j, Integrable (fun A : FiniteCFSOperator n d =>
      (finiteCFSOperatorRealTrace A) ^ 2)
      (μseq j : Measure (FiniteCFSOperator n d)) := by
    intro j
    exact finiteCFSMeasureAction_finite_implies_realTraceSq_integrable
      (μseq j) (hfiniteSeq j) hn
  let f : C(FiniteCFSOperator n d, ℝ) :=
    ⟨finiteCFSOperatorRealTrace, continuous_finiteCFSOperatorRealTrace⟩
  have htrace := tendsto_integral_of_weak_of_uniform_second_moment
    f μseq μ hweak M hMnn
    (fun j => by simpa [f] using htraceSeqI j)
    (by simpa [f] using htraceI)
    (fun j => by simpa [f] using htraceSqSeqI j)
    (by simpa [f] using htraceSqI)
    hmomentSeq hmomentLimit
  simpa [finiteCFSMeasureTraceMoment, f] using htrace

theorem finiteCFSMeasureTraceMoment_eq_of_tendsto_of_uniform_action_bound
    (μseq : ℕ → ProbabilityMeasure (FiniteCFSOperator n d))
    (μ : ProbabilityMeasure (FiniteCFSOperator n d))
    (hweak : Tendsto μseq atTop (𝓝 μ))
    (hn : 0 < n) {C τ : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ j, finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
      (μseq j : Measure (FiniteCFSOperator n d))
      (μseq j : Measure (FiniteCFSOperator n d)) ≤ ENNReal.ofReal C)
    (htrace : ∀ j, finiteCFSMeasureTraceMoment (n := n) (d := d) (μseq j) = τ) :
    finiteCFSMeasureTraceMoment (n := n) (d := d) μ = τ := by
  have hconv := tendsto_finiteCFSMeasureTraceMoment_of_weak_of_uniform_action_bound
    μseq μ hweak hn hC hbound
  have hconst : Tendsto
      (fun j => finiteCFSMeasureTraceMoment (n := n) (d := d) (μseq j))
      atTop (𝓝 τ) := by
    convert tendsto_const_nhds (x := τ) using 1
    funext j
    exact htrace j
  exact tendsto_nhds_unique hconv hconst

end InfoGeometry.CausalFermion

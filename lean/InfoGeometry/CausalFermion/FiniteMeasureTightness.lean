/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteMeasurePairMomentIntegrability
import InfoGeometry.CausalFermion.FiniteAdmissibleOperatorClosedness
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.Bounded

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.CausalFermion

open Filter MeasureTheory Topology

open scoped BigOperators

variable {n d : ℕ}

private instance finiteCFSMatrix_metricSpace :
    MetricSpace (Matrix (Fin d) (Fin d) ℂ) :=
  inferInstanceAs (MetricSpace (Fin d → Fin d → ℂ))

private instance finiteCFSMatrix_properSpace :
    ProperSpace (Matrix (Fin d) (Fin d) ℂ) := by
  change ProperSpace (Fin d → Fin d → ℂ)
  infer_instance

private instance finiteCFSOperator_metricSpace :
    MetricSpace (FiniteCFSOperator n d) :=
  Topology.IsEmbedding.comapMetricSpace (f := Subtype.val)
    Topology.IsEmbedding.subtypeVal

private instance finiteCFSOperator_properSpace :
    ProperSpace (FiniteCFSOperator n d) :=
  ProperSpace.of_isClosed (isClosed_admissibleOperator_set (n := n) (d := d))

private theorem continuous_finiteCFSOperatorRealCoordinates_tight (k : (Fin d × Fin d) × Bool) :
    Continuous (fun A : FiniteCFSOperator n d => finiteCFSOperatorRealCoordinates A k) := by
  rcases k with ⟨⟨i, j⟩, b⟩
  have hmatrix : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hentry : Continuous (fun A : FiniteCFSOperator n d => A.1 i j) :=
    hmatrix.comp continuous_subtype_val
  cases b
  · change Continuous (fun A : FiniteCFSOperator n d => (A.1 i j).re)
    exact Complex.continuous_re.comp hentry
  · change Continuous (fun A : FiniteCFSOperator n d => (A.1 i j).im)
    exact Complex.continuous_im.comp hentry

private theorem continuous_finiteCFSOperatorRealifiedFrobeniusSq_tight :
    Continuous (finiteCFSOperatorRealifiedFrobeniusSq (n := n) (d := d)) := by
  unfold finiteCFSOperatorRealifiedFrobeniusSq
  exact continuous_finsetSum _ fun k hk =>
    (continuous_finiteCFSOperatorRealCoordinates_tight k).pow 2

/-- Realified-Frobenius sublevel sets are compact in the finite admissible
operator subtype. Closedness uses the admissible-class theorem; boundedness
uses the finite real and imaginary coordinate sum defining the sublevel. -/
theorem isCompact_finiteCFSOperator_realifiedFrobeniusSq_sublevel (R : ℝ) :
    IsCompact {A : FiniteCFSOperator n d |
      finiteCFSOperatorRealifiedFrobeniusSq A ≤ R} := by
  classical
  let K : Set (FiniteCFSOperator n d) := {A |
    finiteCFSOperatorRealifiedFrobeniusSq A ≤ R}
  have hclosed : IsClosed K :=
    isClosed_le continuous_finiteCFSOperatorRealifiedFrobeniusSq_tight continuous_const
  have hbounded : Bornology.IsBounded K := by
    let A0 : FiniteCFSOperator n d := zeroFiniteCFSOperator n d
    rw [Metric.isBounded_iff_subset_closedBall A0]
    refine ⟨Real.sqrt (2 * max R 0), ?_⟩
    intro A hA
    rw [Metric.mem_closedBall]
    change finiteCFSOperatorRealifiedFrobeniusSq A ≤ R at hA
    change dist (fun i : Fin d => fun j : Fin d => A.1 i j)
      (fun _ : Fin d => fun _ : Fin d => (0 : ℂ)) ≤ Real.sqrt (2 * max R 0)
    rw [dist_pi_le_iff (Real.sqrt_nonneg _)]
    intro i
    rw [dist_pi_le_iff (Real.sqrt_nonneg _)]
    intro j
    have hR : finiteCFSOperatorRealifiedFrobeniusSq A ≤ max R 0 :=
      hA.trans (le_max_left R 0)
    have hre : (A.1 i j).re ^ 2 ≤ finiteCFSOperatorRealifiedFrobeniusSq A := by
      unfold finiteCFSOperatorRealifiedFrobeniusSq
      simpa [finiteCFSOperatorRealCoordinates, matrixEntryRealCoordinate] using
        (Finset.single_le_sum
          (fun k (_ : k ∈ Finset.univ) =>
            sq_nonneg (finiteCFSOperatorRealCoordinates A k))
          (Finset.mem_univ ((i, j), false)))
    have him : (A.1 i j).im ^ 2 ≤ finiteCFSOperatorRealifiedFrobeniusSq A := by
      unfold finiteCFSOperatorRealifiedFrobeniusSq
      simpa [finiteCFSOperatorRealCoordinates, matrixEntryRealCoordinate] using
        (Finset.single_le_sum
          (fun k (_ : k ∈ Finset.univ) =>
            sq_nonneg (finiteCFSOperatorRealCoordinates A k))
          (Finset.mem_univ ((i, j), true)))
    have hnormSq : ‖A.1 i j‖ ^ 2 ≤ 2 * max R 0 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith
    have hnorm : ‖A.1 i j‖ ≤ Real.sqrt (2 * max R 0) :=
      Real.le_sqrt_of_sq_le hnormSq
    simpa using hnorm
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbounded⟩

/-- Any family of probability measures with a common finite `κ = 1` action
bound is tight on the full finite admissible operator subtype. The positive-spin
assumption is inherited from the realified-Frobenius tail estimate. -/
theorem finiteCFSMeasureAction_bounded_family_isTight
    (S : Set (ProbabilityMeasure (FiniteCFSOperator n d)))
    (hn : 0 < n) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ μ ∈ S,
      finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
        (μ : Measure (FiniteCFSOperator n d))
        (μ : Measure (FiniteCFSOperator n d)) ≤ ENNReal.ofReal C) :
    IsTightMeasureSet {μ : Measure (FiniteCFSOperator n d) |
      ∃ ν ∈ S, (ν : Measure (FiniteCFSOperator n d)) = μ} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hlarge : 1 ≤ ε
  · refine ⟨∅, isCompact_empty, ?_⟩
    intro μ hμ
    rcases hμ with ⟨ν, hνS, rfl⟩
    simpa using hlarge
  · have hεtop : ε ≠ ⊤ := by
      intro htop
      apply hlarge
      rw [htop]
      exact le_top
    have hεreal : 0 < ε.toReal := by
      exact ENNReal.toReal_pos hε.ne' hεtop
    let M : ℝ := Real.sqrt (2 * (d : ℝ) ^ 2 * C)
    have hM : 0 ≤ M := Real.sqrt_nonneg _
    let R : ℝ := M / ε.toReal + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have hsmall : ENNReal.ofReal (M / R) ≤ ε := by
      rw [← ENNReal.ofReal_toReal hεtop]
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_iff₀ hR).2
      dsimp [R]
      have hεne : ε.toReal ≠ 0 := ne_of_gt hεreal
      field_simp [hεne]
      nlinarith [hM, hεreal]
    let K : Set (FiniteCFSOperator n d) := {A |
      finiteCFSOperatorRealifiedFrobeniusSq A ≤ R}
    have hcompact : IsCompact K :=
      isCompact_finiteCFSOperator_realifiedFrobeniusSq_sublevel R
    refine ⟨K, hcompact, ?_⟩
    intro μ hμ
    rcases hμ with ⟨ν, hνS, rfl⟩
    have hfinite : finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
        (ν : Measure (FiniteCFSOperator n d))
        (ν : Measure (FiniteCFSOperator n d)) ≠ ⊤ := by
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound ν hνS)
    have htail := finiteCFSMeasureAction_frobenius_tail_le_sqrt_action ν hfinite hn hR
    calc
      (ν : Measure (FiniteCFSOperator n d)) Kᶜ ≤
          (ν : Measure (FiniteCFSOperator n d))
            {A | R ≤ finiteCFSOperatorRealifiedFrobeniusSq A} := by
              apply measure_mono
              intro A hA
              change ¬ finiteCFSOperatorRealifiedFrobeniusSq A ≤ R at hA
              exact le_of_lt (lt_of_not_ge hA)
      _ ≤ ENNReal.ofReal
          (Real.sqrt (2 * (d : ℝ) ^ 2 *
            (finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
              (ν : Measure (FiniteCFSOperator n d))
              (ν : Measure (FiniteCFSOperator n d))).toReal) / R) := htail
      _ ≤ ENNReal.ofReal (M / R) := by
        apply ENNReal.ofReal_le_ofReal
        apply div_le_div_of_nonneg_right _ hR.le
        apply Real.sqrt_le_sqrt
        have haction := hbound ν hνS
        have hreal : (finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
            (ν : Measure (FiniteCFSOperator n d))
            (ν : Measure (FiniteCFSOperator n d))).toReal ≤ C := by
          exact ENNReal.toReal_le_of_le_ofReal hC haction
        exact mul_le_mul_of_nonneg_left hreal (by positivity)
      _ ≤ ε := hsmall

/-- Prokhorov compactness for a set of finite-dimensional CFS probability
measures whose `κ = 1` action is uniformly bounded. This is compactness in the
weak topology on probability measures; it does not assert that a trace or
other unbounded moment constraint is closed in that topology. -/
theorem finiteCFSMeasureAction_bounded_family_hasCompactClosure
    (S : Set (ProbabilityMeasure (FiniteCFSOperator n d)))
    (hn : 0 < n) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ μ ∈ S,
      finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
        (μ : Measure (FiniteCFSOperator n d))
        (μ : Measure (FiniteCFSOperator n d)) ≤ ENNReal.ofReal C) :
    IsCompact (closure S) := by
  have htight := finiteCFSMeasureAction_bounded_family_isTight S hn hC hbound
  have hsets :
      {((μ : ProbabilityMeasure (FiniteCFSOperator n d)) :
          Measure (FiniteCFSOperator n d)) | μ ∈ S} =
        {μ : Measure (FiniteCFSOperator n d) |
          ∃ ν ∈ S, (ν : Measure (FiniteCFSOperator n d)) = μ} := by
    ext μ
    constructor
    · rintro ⟨ν, hνS, rfl⟩
      exact ⟨ν, hνS, rfl⟩
    · rintro ⟨ν, hνS, hνμ⟩
      exact ⟨ν, hνS, hνμ⟩
  apply isCompact_closure_of_isTightMeasureSet
  rw [hsets]
  exact htight

/-- The extended `κ`-action is lower semicontinuous along weakly convergent
sequences of probability measures when `κ ≥ 0`. The product probability
measure varies continuously, and the action kernel is continuous and
nonnegative, so Mathlib's integral Portmanteau inequality applies. -/
theorem finiteCFSMeasureAction_le_liminf_of_tendsto_probabilityMeasure
    (κ : ℝ) (hκ : 0 ≤ κ)
    (μseq : ℕ → ProbabilityMeasure (FiniteCFSOperator n d))
    (μ : ProbabilityMeasure (FiniteCFSOperator n d))
    (hμ : Tendsto μseq atTop (𝓝 μ)) :
    finiteCFSMeasureAction (n := n) (d := d) κ hκ
        (μ : Measure (FiniteCFSOperator n d)) μ ≤
      atTop.liminf (fun j =>
        finiteCFSMeasureAction (n := n) (d := d) κ hκ
          (μseq j : Measure (FiniteCFSOperator n d)) (μseq j)) := by
  let μprod : ℕ → ProbabilityMeasure
      (FiniteCFSOperator n d × FiniteCFSOperator n d) :=
    fun j => (μseq j).prod (μseq j)
  have hdiag : Tendsto (fun j => (μseq j, μseq j)) atTop (𝓝 (μ, μ)) :=
    hμ.prodMk_nhds hμ
  have hprod : Tendsto μprod atTop (𝓝 (μ.prod μ)) := by
    exact (ProbabilityMeasure.continuous_prod.tendsto (μ, μ)).comp hdiag
  have hopen : ∀ U, IsOpen U →
      ((μ.prod μ : ProbabilityMeasure
        (FiniteCFSOperator n d × FiniteCFSOperator n d)) :
          Measure (FiniteCFSOperator n d × FiniteCFSOperator n d)) U ≤
        atTop.liminf (fun j => ((μprod j : ProbabilityMeasure
          (FiniteCFSOperator n d × FiniteCFSOperator n d)) :
            Measure (FiniteCFSOperator n d × FiniteCFSOperator n d)) U) := by
    intro U hU
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto hprod hU
  have hk : Continuous (fun z : FiniteCFSOperator n d × FiniteCFSOperator n d =>
      finiteAdmissibleOperatorActionKernel (n := n) κ z.1 z.2) :=
    continuous_finiteAdmissibleOperatorActionKernel_all κ
  have hknn : ∀ z : FiniteCFSOperator n d × FiniteCFSOperator n d, 0 ≤
      finiteAdmissibleOperatorActionKernel (n := n) κ z.1 z.2 :=
    fun z => finiteAdmissibleOperatorActionKernel_nonneg κ hκ z.1 z.2
  have hportmanteau :=
    lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      hk hknn hopen
  simpa [finiteCFSMeasureAction, finiteAdmissibleActionKernelENN,
    μprod, ProbabilityMeasure.toMeasure_prod] using hportmanteau

end InfoGeometry.CausalFermion

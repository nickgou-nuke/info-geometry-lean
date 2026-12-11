/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteCompactMeasureMinimizer
import InfoGeometry.CausalFermion.FiniteTraceConstrainedMeasureMinimizer

set_option autoImplicit false

noncomputable section

/-!
# Compact-family CFS minimizers with trace and boundedness constraints

This owner minimizes over probability measures on a supplied compact
parameter space continuously mapped into the finite admissible operator
subtype. It imposes the real trace constraint and the pair-spectral second
moment bound. Compactness of the full admissible subtype and nonemptiness of
the constrained feasible family are not inferred.
-/

namespace InfoGeometry.CausalFermion

open MeasureTheory

variable {n d : ℕ}
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [T2Space X] [BorelSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [TopologicalSpace.PseudoMetrizableSpace X]
  [CompactSpace X]

local instance compactProductBorelSpace : BorelSpace (X × X) := by
  infer_instance

/-- The mean real trace of a compactly parameterized admissible operator
measure. -/
noncomputable def finiteCFSCompactTraceMoment
    (site : X → FiniteCFSOperator n d) (μ : ProbabilityMeasure X) : ℝ :=
  ∫ x, finiteCFSOperatorRealTrace (site x) ∂μ

/-- The integrated square of the finite CFS pair-spectral weight on a compact
parameter family. This is the finite-model boundedness moment. -/
noncomputable def finiteCFSCompactBoundednessMoment
    (site : X → FiniteCFSOperator n d) (μ : ProbabilityMeasure X) : ℝ :=
  ∫ p : X × X, (finiteCFSOperatorPairSpectralWeight (site p.1) (site p.2)) ^ 2
    ∂μ.prod μ

/-- The mean real trace of a probability measure on the admissible operator
subtype. -/
noncomputable def finiteCFSMeasureTraceMoment
    (μ : ProbabilityMeasure (FiniteCFSOperator n d)) : ℝ :=
  ∫ A, finiteCFSOperatorRealTrace A ∂(μ : Measure (FiniteCFSOperator n d))

/-- The integrated squared pair-spectral weight of a probability measure on
the admissible operator subtype. -/
noncomputable def finiteCFSMeasureBoundednessMoment
    (μ : ProbabilityMeasure (FiniteCFSOperator n d)) : ℝ :=
  ∫ p : FiniteCFSOperator n d × FiniteCFSOperator n d,
    (finiteCFSOperatorPairSpectralWeight p.1 p.2) ^ 2
      ∂(μ : Measure (FiniteCFSOperator n d)).prod μ

/-- The real trace is continuous on the finite admissible matrix subtype. -/
theorem continuous_finiteCFSOperatorRealTrace :
    Continuous (finiteCFSOperatorRealTrace (n := n) (d := d)) := by
  have hmatrix : Continuous (fun A : Matrix (Fin d) (Fin d) ℂ =>
      ∑ i : Fin d, (A i i).re) := by
    fun_prop
  have hsubtype :
      (fun A : FiniteCFSOperator n d => finiteCFSOperatorRealTrace A) =
        fun A => ∑ i : Fin d, (A.1 i i).re := by
    funext A
    simp [finiteCFSOperatorRealTrace, Matrix.trace]
  change Continuous (fun A : FiniteCFSOperator n d => finiteCFSOperatorRealTrace A)
  rw [hsubtype]
  exact hmatrix.comp continuous_subtype_val

/-- Probability-measure integration of the real trace varies continuously
with the measure. -/
theorem continuous_finiteCFSCompactTraceMoment
    (site : X → FiniteCFSOperator n d) (hsite : Continuous site) :
    Continuous (finiteCFSCompactTraceMoment (n := n) (d := d) site) := by
  let f : C(X, ℝ) :=
    ⟨finiteCFSOperatorRealTrace ∘ site,
      (continuous_finiteCFSOperatorRealTrace.comp hsite)⟩
  convert ProbabilityMeasure.continuous_integral_continuousMap f using 1
  rfl

/-- The pair-spectral second-moment kernel is continuous on a compact
parameter family. Its continuity follows from the existing exact identity
with the difference of the `κ=1` and `κ=0` action kernels. -/
theorem continuous_finiteCFSCompactBoundednessKernel
    (hn : 0 < n) (site : X → FiniteCFSOperator n d)
    (hsite : Continuous site) :
    Continuous (fun p : X × X =>
      (finiteCFSOperatorPairSpectralWeight (site p.1) (site p.2)) ^ 2) := by
  have hpoint :
      (fun p : X × X =>
        (finiteCFSOperatorPairSpectralWeight (site p.1) (site p.2)) ^ 2) =
      fun p => finiteCFSCompactKernel (n := n) (d := d) site 1 p -
        finiteCFSCompactKernel (n := n) (d := d) site 0 p := by
    funext p
    calc
      (finiteCFSOperatorPairSpectralWeight (site p.1) (site p.2)) ^ 2 =
          finiteAdmissibleOperatorActionKernel (n := n) 1 (site p.1) (site p.2) -
            finiteAdmissibleOperatorActionKernel (n := n) 0 (site p.1) (site p.2) :=
        finiteCFSOperatorPairSpectralWeight_sq_eq_kappa_action_difference hn
          (site p.1) (site p.2)
      _ = finiteCFSCompactKernel (n := n) (d := d) site 1 p -
            finiteCFSCompactKernel (n := n) (d := d) site 0 p := by
        rw [← finiteCFSCompactKernel_eq_admissible hn site 1 p,
          ← finiteCFSCompactKernel_eq_admissible hn site 0 p]
  rw [hpoint]
  exact (continuous_finiteCFSCompactKernel site 1 hsite).sub
    (continuous_finiteCFSCompactKernel site 0 hsite)

/-- The squared pair-spectral weight is continuous on the full finite
admissible operator pair carrier for positive spin bound. -/
theorem continuous_finiteCFSOperatorPairSpectralWeight_sq
    (hn : 0 < n) :
    Continuous (fun p : FiniteCFSOperator n d × FiniteCFSOperator n d =>
      (finiteCFSOperatorPairSpectralWeight p.1 p.2) ^ 2) := by
  have hpoint :
      (fun p : FiniteCFSOperator n d × FiniteCFSOperator n d =>
        (finiteCFSOperatorPairSpectralWeight p.1 p.2) ^ 2) =
      fun p => finiteAdmissibleOperatorActionKernel (n := n) 1 p.1 p.2 -
        finiteAdmissibleOperatorActionKernel (n := n) 0 p.1 p.2 := by
    funext p
    exact finiteCFSOperatorPairSpectralWeight_sq_eq_kappa_action_difference
      hn p.1 p.2
  rw [hpoint]
  exact (continuous_finiteAdmissibleOperatorActionKernel_all (n := n) 1).sub
    (continuous_finiteAdmissibleOperatorActionKernel_all (n := n) 0)

/-- The pair-spectral second moment is continuous in the probability measure. -/
theorem continuous_finiteCFSCompactBoundednessMoment
    (hn : 0 < n) (site : X → FiniteCFSOperator n d)
    (hsite : Continuous site) :
    Continuous (finiteCFSCompactBoundednessMoment (n := n) (d := d) site) := by
  let f : C(X × X, ℝ) :=
    ⟨fun p => (finiteCFSOperatorPairSpectralWeight (site p.1) (site p.2)) ^ 2,
      continuous_finiteCFSCompactBoundednessKernel hn site hsite⟩
  have hInt : Continuous
      (fun ν : ProbabilityMeasure (X × X) => ∫ p, f p ∂ν) :=
    ProbabilityMeasure.continuous_integral_continuousMap f
  have hdiag : Continuous (fun μ : ProbabilityMeasure X => (μ, μ)) :=
    continuous_id.prodMk continuous_id
  convert hInt.comp (ProbabilityMeasure.continuous_prod.comp hdiag) using 1
  funext μ
  rfl

/-- The compact-family trace constraint is exactly the trace moment of the
pushforward operator probability measure. -/
theorem finiteCFSCompactTraceMoment_eq_pushforward
    (site : X → FiniteCFSOperator n d) (hsite : Continuous site)
    (μ : ProbabilityMeasure X) :
    finiteCFSCompactTraceMoment (n := n) (d := d) site μ =
      finiteCFSMeasureTraceMoment (μ.map site) := by
  unfold finiteCFSCompactTraceMoment finiteCFSMeasureTraceMoment
  have hsm : AEStronglyMeasurable finiteCFSOperatorRealTrace
      ((μ : Measure X).map site) :=
    continuous_finiteCFSOperatorRealTrace.aestronglyMeasurable
  symm
  exact integral_map hsite.measurable.aemeasurable hsm

/-- The compact-family boundedness constraint is exactly the pair-spectral
second moment of the pushforward operator probability measure. -/
theorem finiteCFSCompactBoundednessMoment_eq_pushforward
    (hn : 0 < n) (site : X → FiniteCFSOperator n d) (hsite : Continuous site)
    (μ : ProbabilityMeasure X) :
    finiteCFSCompactBoundednessMoment (n := n) (d := d) site μ =
      finiteCFSMeasureBoundednessMoment (μ.map site) := by
  let φ : X × X → FiniteCFSOperator n d × FiniteCFSOperator n d :=
    fun p => (site p.1, site p.2)
  have hmapProduct :
      ((μ.map site : Measure (FiniteCFSOperator n d)).prod
        (μ.map site : Measure (FiniteCFSOperator n d))) =
      ((μ : Measure X).prod μ).map φ := by
    calc
      ((μ.map site : Measure (FiniteCFSOperator n d)).prod
          (μ.map site : Measure (FiniteCFSOperator n d))) =
        (((μ : Measure X).map site).prod ((μ : Measure X).map site)) := by rfl
      _ = ((μ : Measure X).prod μ).map (Prod.map site site) :=
        Measure.map_prod_map (μ : Measure X) (μ : Measure X)
          hsite.measurable hsite.measurable
      _ = ((μ : Measure X).prod μ).map φ := by rfl
  have hφ : Measurable φ :=
    (hsite.measurable.comp measurable_fst).prodMk
      (hsite.measurable.comp measurable_snd)
  have hsm : AEStronglyMeasurable
      (fun p : FiniteCFSOperator n d × FiniteCFSOperator n d =>
        (finiteCFSOperatorPairSpectralWeight p.1 p.2) ^ 2)
      (((μ : Measure X).prod μ).map φ) := by
    rw [← hmapProduct]
    exact (continuous_finiteCFSOperatorPairSpectralWeight_sq hn).aestronglyMeasurable
  unfold finiteCFSCompactBoundednessMoment finiteCFSMeasureBoundednessMoment
  calc
    (∫ p : X × X,
        (finiteCFSOperatorPairSpectralWeight (site p.1) (site p.2)) ^ 2
        ∂μ.prod μ) =
      ∫ p : FiniteCFSOperator n d × FiniteCFSOperator n d,
        (finiteCFSOperatorPairSpectralWeight p.1 p.2) ^ 2
        ∂((μ.map site : Measure (FiniteCFSOperator n d)).prod
          (μ.map site : Measure (FiniteCFSOperator n d))) := by
      rw [hmapProduct]
      symm
      exact integral_map hφ.aemeasurable hsm
    _ = _ := rfl

/-- Probability measures satisfying the prescribed mean trace and the CFS
pair-spectral second-moment bound. -/
def finiteCFSCompactTraceBoundedFeasibleSet
    (site : X → FiniteCFSOperator n d) (traceTarget bound : ℝ) :
    Set (ProbabilityMeasure X) :=
  {μ | finiteCFSCompactTraceMoment (n := n) (d := d) site μ = traceTarget ∧
    finiteCFSCompactBoundednessMoment (n := n) (d := d) site μ ≤ bound}

/-- The constrained compact-family feasible set is closed in the space of
probability measures. -/
theorem isClosed_finiteCFSCompactTraceBoundedFeasibleSet
    (hn : 0 < n) (site : X → FiniteCFSOperator n d)
    (hsite : Continuous site) (traceTarget bound : ℝ) :
    IsClosed (finiteCFSCompactTraceBoundedFeasibleSet
      (n := n) (d := d) site traceTarget bound) := by
  have htrace : IsClosed {μ : ProbabilityMeasure X |
      finiteCFSCompactTraceMoment (n := n) (d := d) site μ = traceTarget} :=
    isClosed_eq (continuous_finiteCFSCompactTraceMoment site hsite) continuous_const
  have hbound : IsClosed {μ : ProbabilityMeasure X |
      finiteCFSCompactBoundednessMoment (n := n) (d := d) site μ ≤ bound} :=
    isClosed_le (continuous_finiteCFSCompactBoundednessMoment hn site hsite)
      continuous_const
  change IsClosed ({μ : ProbabilityMeasure X |
      finiteCFSCompactTraceMoment (n := n) (d := d) site μ = traceTarget} ∩
    {μ : ProbabilityMeasure X |
      finiteCFSCompactBoundednessMoment (n := n) (d := d) site μ ≤ bound})
  exact htrace.inter hbound

/-- A feasible CFS measure minimizes the finite pair-action energy among all
probability measures on the supplied compact parameter family satisfying the
same mean-trace and boundedness constraints. Feasibility is an explicit
hypothesis; the theorem does not claim that the full admissible operator
subtype is compact. -/
theorem exists_finiteCFSCompactTraceBoundedMinimizer
    (hn : 0 < n) (site : X → FiniteCFSOperator n d) (κ traceTarget bound : ℝ)
    (hsite : Continuous site)
    (hfeasible : (finiteCFSCompactTraceBoundedFeasibleSet
      (n := n) (d := d) site traceTarget bound).Nonempty) :
    ∃ μ ∈ finiteCFSCompactTraceBoundedFeasibleSet
        (n := n) (d := d) site traceTarget bound,
      ∀ ν ∈ finiteCFSCompactTraceBoundedFeasibleSet
          (n := n) (d := d) site traceTarget bound,
        finiteCFSCompactEnergy (n := n) (d := d) site κ μ ≤
          finiteCFSCompactEnergy (n := n) (d := d) site κ ν := by
  have hclosed := isClosed_finiteCFSCompactTraceBoundedFeasibleSet
    hn site hsite traceTarget bound
  have hcompact : IsCompact (finiteCFSCompactTraceBoundedFeasibleSet
      (n := n) (d := d) site traceTarget bound) := by
    have h := isCompact_univ.inter_right hclosed
    simpa [finiteCFSCompactTraceBoundedFeasibleSet] using h
  obtain ⟨μ, hμ, hmin⟩ := hcompact.exists_isMinOn hfeasible
    (continuous_finiteCFSCompactEnergy site κ hsite).continuousOn
  exact ⟨μ, hμ, fun ν hν => hmin hν⟩

/-- For positive spin bound and nonnegative correction, the constrained
compact-family minimizer also minimizes the existing ENNReal CFS measure
action among pushforwards of feasible parameter-space probability measures.
Compact support makes both extended action values finite, so comparison of
their real `toReal` values recovers the ENNReal inequality. -/
theorem exists_finiteCFSCompactTraceBoundedMeasureActionMinimizer
    (hn : 0 < n) (site : X → FiniteCFSOperator n d) (κ traceTarget bound : ℝ)
    (hκ : 0 ≤ κ) (hsite : Continuous site)
    (hfeasible : (finiteCFSCompactTraceBoundedFeasibleSet
      (n := n) (d := d) site traceTarget bound).Nonempty) :
    ∃ μ ∈ finiteCFSCompactTraceBoundedFeasibleSet
        (n := n) (d := d) site traceTarget bound,
      ∀ ν ∈ finiteCFSCompactTraceBoundedFeasibleSet
          (n := n) (d := d) site traceTarget bound,
        finiteCFSMeasureAction (n := n) (d := d) κ hκ
          (μ.map site : Measure (FiniteCFSOperator n d))
          (μ.map site : Measure (FiniteCFSOperator n d)) ≤
        finiteCFSMeasureAction (n := n) (d := d) κ hκ
          (ν.map site : Measure (FiniteCFSOperator n d))
          (ν.map site : Measure (FiniteCFSOperator n d)) := by
  obtain ⟨μ, hμ, hmin⟩ := exists_finiteCFSCompactTraceBoundedMinimizer
    hn site κ traceTarget bound hsite hfeasible
  refine ⟨μ, hμ, ?_⟩
  intro ν hν
  let μp : ProbabilityMeasure (FiniteCFSOperator n d) := μ.map site
  let νp : ProbabilityMeasure (FiniteCFSOperator n d) := ν.map site
  have hμcompact : IsCompact ((μp : Measure (FiniteCFSOperator n d)).support) :=
    isCompact_support_probabilityMap site hsite μ
  have hνcompact : IsCompact ((νp : Measure (FiniteCFSOperator n d)).support) :=
    isCompact_support_probabilityMap site hsite ν
  have hμtop : finiteCFSMeasureAction (n := n) (d := d) κ hκ
      (μp : Measure (FiniteCFSOperator n d))
      (μp : Measure (FiniteCFSOperator n d)) ≠ ⊤ :=
    finiteCFSMeasureAction_ne_top_of_compact_support κ hκ μp μp
      hμcompact hμcompact
  have hνtop : finiteCFSMeasureAction (n := n) (d := d) κ hκ
      (νp : Measure (FiniteCFSOperator n d))
      (νp : Measure (FiniteCFSOperator n d)) ≠ ⊤ :=
    finiteCFSMeasureAction_ne_top_of_compact_support κ hκ νp νp
      hνcompact hνcompact
  have hμreal : finiteCFSCompactEnergy (n := n) (d := d) site κ μ =
      (finiteCFSMeasureAction (n := n) (d := d) κ hκ
        (μp : Measure (FiniteCFSOperator n d))
        (μp : Measure (FiniteCFSOperator n d))).toReal := by
    simpa [μp] using finiteCFSCompactEnergy_eq_measureAction_toReal
      hn site κ hκ hsite μ
  have hνreal : finiteCFSCompactEnergy (n := n) (d := d) site κ ν =
      (finiteCFSMeasureAction (n := n) (d := d) κ hκ
        (νp : Measure (FiniteCFSOperator n d))
        (νp : Measure (FiniteCFSOperator n d))).toReal := by
    simpa [νp] using finiteCFSCompactEnergy_eq_measureAction_toReal
      hn site κ hκ hsite ν
  have hreal :
      (finiteCFSMeasureAction (n := n) (d := d) κ hκ
        (μp : Measure (FiniteCFSOperator n d))
        (μp : Measure (FiniteCFSOperator n d))).toReal ≤
      (finiteCFSMeasureAction (n := n) (d := d) κ hκ
        (νp : Measure (FiniteCFSOperator n d))
        (νp : Measure (FiniteCFSOperator n d))).toReal := by
    rw [← hμreal, ← hνreal]
    exact hmin ν hν
  exact (ENNReal.toReal_le_toReal hμtop hνtop).mp hreal

/-- Membership in the compact-family feasible set is equivalent to the two
trace and boundedness constraints on the pushed-forward operator measure. -/
theorem mem_finiteCFSCompactTraceBoundedFeasibleSet_iff_pushforward
    (hn : 0 < n) (site : X → FiniteCFSOperator n d) (hsite : Continuous site)
    (traceTarget bound : ℝ) (μ : ProbabilityMeasure X) :
    μ ∈ finiteCFSCompactTraceBoundedFeasibleSet
        (n := n) (d := d) site traceTarget bound ↔
      finiteCFSMeasureTraceMoment (μ.map site) = traceTarget ∧
        finiteCFSMeasureBoundednessMoment (μ.map site) ≤ bound := by
  change finiteCFSCompactTraceMoment (n := n) (d := d) site μ = traceTarget ∧
      finiteCFSCompactBoundednessMoment (n := n) (d := d) site μ ≤ bound ↔ _
  rw [finiteCFSCompactTraceMoment_eq_pushforward site hsite,
    finiteCFSCompactBoundednessMoment_eq_pushforward hn site hsite]

end InfoGeometry.CausalFermion

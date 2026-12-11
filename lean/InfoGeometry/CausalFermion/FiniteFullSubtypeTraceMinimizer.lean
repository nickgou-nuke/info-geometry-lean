/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteTraceMomentCoercivity
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences

set_option autoImplicit false

noncomputable section

/-!
# Full-subtype trace-constrained finite CFS action minimizer

The carrier is the full finite-dimensional admissible operator subtype. The
direct method combines action-coercive tightness, preservation of the real
trace moment under action-bounded weak limits, and lower semicontinuity of the
extended action. The direct-method theorem is conditional on a trace-feasible
probability measure with finite action. A rank-at-most-one Hermitian diagonal
witness discharges this hypothesis exactly when the matrix dimension is
positive or the target trace is zero (under a positive spin bound).
-/

namespace InfoGeometry.CausalFermion

open Filter MeasureTheory Topology
open scoped ENNReal

variable {n d : ℕ}

private instance finiteCFSMatrixMetricSpace_fullTraceMinimizer :
    MetricSpace (Matrix (Fin d) (Fin d) ℂ) :=
  inferInstanceAs (MetricSpace (Fin d → Fin d → ℂ))

private instance finiteCFSOperatorMetricSpace_fullTraceMinimizer :
    MetricSpace (FiniteCFSOperator n d) :=
  Topology.IsEmbedding.comapMetricSpace (f := Subtype.val)
    Topology.IsEmbedding.subtypeVal

/-- Trace-feasible probability measures whose `κ = 1` action is bounded by a
finite real level. These sublevels have compact closure when `n > 0`. -/
def finiteCFSMeasureTraceActionSublevel (τ C : ℝ) :
    Set (ProbabilityMeasure (FiniteCFSOperator n d)) :=
  {μ | finiteCFSMeasureTraceMoment (n := n) (d := d) μ = τ ∧
    finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
      (μ : Measure (FiniteCFSOperator n d))
      (μ : Measure (FiniteCFSOperator n d)) ≤ ENNReal.ofReal C}

/-- The extended action is lower semicontinuous on the weak topology of
probability measures. The existing sequence Portmanteau inequality makes each
ENNReal sublevel sequentially closed, and metrizability turns this into a
closed sublevel. -/
theorem finiteCFSMeasureAction_lowerSemicontinuous_probabilityMeasure
    (κ : ℝ) (hκ : 0 ≤ κ) :
    LowerSemicontinuous (fun μ : ProbabilityMeasure (FiniteCFSOperator n d) =>
      finiteCFSMeasureAction (n := n) (d := d) κ hκ
        (μ : Measure (FiniteCFSOperator n d))
        (μ : Measure (FiniteCFSOperator n d))) := by
  let action : ProbabilityMeasure (FiniteCFSOperator n d) → ℝ≥0∞ :=
    fun μ => finiteCFSMeasureAction (n := n) (d := d) κ hκ
      (μ : Measure (FiniteCFSOperator n d))
      (μ : Measure (FiniteCFSOperator n d))
  refine (lowerSemicontinuous_iff_isClosed_preimage).2 ?_
  intro r
  refine (isSeqClosed_iff_isClosed).1 ?_
  intro μseq μ hmem hseq
  change action μ ≤ r
  have haction_liminf :=
    finiteCFSMeasureAction_le_liminf_of_tendsto_probabilityMeasure
      (n := n) (d := d) κ hκ μseq μ hseq
  have hseq_bound : ∀ j, action (μseq j) ≤ r := by
    intro j
    exact hmem j
  have hliminf_bound : atTop.liminf (fun j => action (μseq j)) ≤ r := by
    calc
      atTop.liminf (fun j => action (μseq j)) ≤
          atTop.liminf (fun _ : ℕ => r) :=
        liminf_le_liminf (Filter.Eventually.of_forall hseq_bound)
      _ = r := by simp
  exact haction_liminf.trans hliminf_bound

private theorem traceMoment_eq_on_closure_sublevel
    (τ C : ℝ) (hn : 0 < n)
    (hC : 0 ≤ C)
    (S : Set (ProbabilityMeasure (FiniteCFSOperator n d)))
    (hS : S ⊆ finiteCFSMeasureTraceActionSublevel (n := n) (d := d) τ C)
    (μ : ProbabilityMeasure (FiniteCFSOperator n d))
    (hμ : μ ∈ closure S) :
    finiteCFSMeasureTraceMoment (n := n) (d := d) μ = τ := by
  obtain ⟨μseq, hseqS, hseq⟩ := mem_closure_iff_seq_limit.mp hμ
  apply finiteCFSMeasureTraceMoment_eq_of_tendsto_of_uniform_action_bound
    μseq μ hseq hn hC
  · intro j
    exact (hS (hseqS j)).2
  · intro j
    exact (hS (hseqS j)).1

/-- A trace-feasible finite-action probability measure yields a global
minimizer of the `κ = 1` extended action on the full finite admissible
operator subtype. The positive-spin hypothesis is used by action coercivity;
finite-action feasibility is an explicit input. -/
theorem exists_finiteCFSMeasureTraceConstrainedAction_minimizer
    (hn : 0 < n) (τ : ℝ)
    (hfeasible : ∃ μ : ProbabilityMeasure (FiniteCFSOperator n d),
      finiteCFSMeasureTraceMoment (n := n) (d := d) μ = τ ∧
      finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
        (μ : Measure (FiniteCFSOperator n d))
        (μ : Measure (FiniteCFSOperator n d)) ≠ ⊤) :
    ∃ μstar : ProbabilityMeasure (FiniteCFSOperator n d),
      finiteCFSMeasureTraceMoment (n := n) (d := d) μstar = τ ∧
      finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
        (μstar : Measure (FiniteCFSOperator n d))
        (μstar : Measure (FiniteCFSOperator n d)) ≠ ⊤ ∧
      ∀ ν : ProbabilityMeasure (FiniteCFSOperator n d),
        finiteCFSMeasureTraceMoment (n := n) (d := d) ν = τ →
        finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
          (μstar : Measure (FiniteCFSOperator n d))
          (μstar : Measure (FiniteCFSOperator n d)) ≤
        finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
          (ν : Measure (FiniteCFSOperator n d))
          (ν : Measure (FiniteCFSOperator n d)) := by
  classical
  rcases hfeasible with ⟨μ₀, htrace₀, hfinite₀⟩
  let C : ℝ := (finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
    (μ₀ : Measure (FiniteCFSOperator n d))
    (μ₀ : Measure (FiniteCFSOperator n d))).toReal + 1
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hμ₀bound : finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
      (μ₀ : Measure (FiniteCFSOperator n d))
      (μ₀ : Measure (FiniteCFSOperator n d)) ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_toReal hfinite₀]
    apply ENNReal.ofReal_le_ofReal
    dsimp [C]
    linarith
  let S : Set (ProbabilityMeasure (FiniteCFSOperator n d)) :=
    finiteCFSMeasureTraceActionSublevel (n := n) (d := d) τ C
  have hμ₀S : μ₀ ∈ S := by
    exact ⟨htrace₀, hμ₀bound⟩
  have hbound : ∀ μ ∈ S,
      finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
        (μ : Measure (FiniteCFSOperator n d))
        (μ : Measure (FiniteCFSOperator n d)) ≤ ENNReal.ofReal C := by
    intro μ hμ
    exact hμ.2
  have hcompact : IsCompact (closure S) :=
    finiteCFSMeasureAction_bounded_family_hasCompactClosure S hn hC hbound
  have htraceClosure : ∀ μ ∈ closure S,
      finiteCFSMeasureTraceMoment (n := n) (d := d) μ = τ := by
    intro μ hμ
    apply traceMoment_eq_on_closure_sublevel τ C hn hC S
      (by intro ν hν; exact hν) μ hμ
  let action : ProbabilityMeasure (FiniteCFSOperator n d) → ℝ≥0∞ :=
    fun μ => finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
      (μ : Measure (FiniteCFSOperator n d))
      (μ : Measure (FiniteCFSOperator n d))
  have haction_lsc : LowerSemicontinuous action := by
    simpa [action] using
      (finiteCFSMeasureAction_lowerSemicontinuous_probabilityMeasure
        (n := n) (d := d) 1 (by norm_num))
  obtain ⟨μstar, hμstar, hmin⟩ :=
    LowerSemicontinuousOn.exists_isMinOn
      (s := closure S) ⟨μ₀, subset_closure hμ₀S⟩ hcompact
      (haction_lsc.lowerSemicontinuousOn (closure S))
  have htraceStar := htraceClosure μstar hμstar
  have hstar_le_μ₀ : action μstar ≤ action μ₀ :=
    (isMinOn_iff.mp hmin) μ₀ (subset_closure hμ₀S)
  have hfiniteStar : action μstar ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite₀ hstar_le_μ₀
  refine ⟨μstar, htraceStar, ?_, ?_⟩
  · simpa [action] using hfiniteStar
  · intro ν htraceν
    by_cases hνbound : action ν ≤ ENNReal.ofReal C
    · have hνS : ν ∈ S := ⟨htraceν, hνbound⟩
      exact (isMinOn_iff.mp hmin) ν (subset_closure hνS)
    · have hC_lt_ν : ENNReal.ofReal C < action ν := lt_of_not_ge hνbound
      exact hstar_le_μ₀.trans (hμ₀bound.trans hC_lt_ν.le)

private def finiteCFSRealTraceWitnessIndex (hd : 0 < d) : Fin d := ⟨0, hd⟩

/-- A rank-one diagonal Hermitian matrix realizes any real trace when the
state-space dimension is positive. Its spectral rank is at most one, so it
belongs to every positive-spin finite CFS operator class. -/
def finiteCFSRealTraceWitnessMatrix (hd : 0 < d) (τ : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal (fun i =>
    if i = finiteCFSRealTraceWitnessIndex hd then (τ : ℂ) else 0)

/-- In zero matrix dimension the trace moment of every probability measure on
the finite admissible subtype is zero. -/
theorem finiteCFSMeasureTraceMoment_eq_zero_of_zero_dimension
    (μ : ProbabilityMeasure (FiniteCFSOperator n 0)) :
    finiteCFSMeasureTraceMoment (n := n) (d := 0) μ = 0 := by
  simp [finiteCFSMeasureTraceMoment, finiteCFSOperatorRealTrace]

private theorem finiteCFSRealTraceWitnessMatrix_rank_le_one
    (hd : 0 < d) (τ : ℝ) :
    (finiteCFSRealTraceWitnessMatrix (d := d) hd τ).rank ≤ 1 := by
  classical
  rw [finiteCFSRealTraceWitnessMatrix, Matrix.rank_diagonal]
  apply Fintype.card_le_one_iff.mpr
  intro i j
  apply Subtype.ext
  have hi : i.1 = finiteCFSRealTraceWitnessIndex hd := by
    by_contra hne
    have hzero : (if i.1 = finiteCFSRealTraceWitnessIndex hd
        then (τ : ℂ) else 0) = 0 := by simp [hne]
    exact i.2 hzero
  have hj : j.1 = finiteCFSRealTraceWitnessIndex hd := by
    by_contra hne
    have hzero : (if j.1 = finiteCFSRealTraceWitnessIndex hd
        then (τ : ℂ) else 0) = 0 := by simp [hne]
    exact j.2 hzero
  exact hi.trans hj.symm

/-- The one-coordinate trace witness is admissible for every positive spin
bound. The proof uses the native Hermitian spectral rank theorem, not an
assumed eigenvalue list. -/
theorem finiteCFSRealTraceWitnessMatrix_admissible
    (hn : 0 < n) (hd : 0 < d) (τ : ℝ) :
    admissibleOperator n (finiteCFSRealTraceWitnessMatrix (d := d) hd τ) := by
  classical
  let A := finiteCFSRealTraceWitnessMatrix (d := d) hd τ
  have hA : A.IsHermitian := by
    change (Matrix.diagonal (fun i : Fin d =>
      if i = finiteCFSRealTraceWitnessIndex hd then (τ : ℂ) else 0)).IsHermitian
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    by_cases hi : i = finiteCFSRealTraceWitnessIndex hd <;>
      simp [hi, isSelfAdjoint_iff, Complex.conj_ofReal]
  have hrank : A.rank ≤ 1 := by
    simpa [A] using finiteCFSRealTraceWitnessMatrix_rank_le_one hd τ
  have hpos : positiveInertia A hA ≤ 1 := by
    calc
      positiveInertia A hA ≤ Fintype.card {i : Fin d // hA.eigenvalues i ≠ 0} := by
        apply Fintype.card_le_of_injective
          (fun i : {i : Fin d // 0 < hA.eigenvalues i} =>
            (⟨i.1, ne_of_gt i.2⟩ : {i : Fin d // hA.eigenvalues i ≠ 0}))
        intro i j hij
        apply Subtype.ext
        exact congrArg
          (fun x : {i : Fin d // hA.eigenvalues i ≠ 0} => x.1) hij
      _ = A.rank := hA.rank_eq_card_non_zero_eigs.symm
      _ ≤ 1 := hrank
  have hneg : negativeInertia A hA ≤ 1 := by
    calc
      negativeInertia A hA ≤ Fintype.card {i : Fin d // hA.eigenvalues i ≠ 0} := by
        apply Fintype.card_le_of_injective
          (fun i : {i : Fin d // hA.eigenvalues i < 0} =>
            (⟨i.1, ne_of_lt i.2⟩ : {i : Fin d // hA.eigenvalues i ≠ 0}))
        intro i j hij
        apply Subtype.ext
        exact congrArg
          (fun x : {i : Fin d // hA.eigenvalues i ≠ 0} => x.1) hij
      _ = A.rank := hA.rank_eq_card_non_zero_eigs.symm
      _ ≤ 1 := hrank
  exact ⟨hA, hpos.trans (Nat.succ_le_iff.mpr hn),
    hneg.trans (Nat.succ_le_iff.mpr hn)⟩

/-- The full finite admissible subtype contains a trace-feasible Dirac
probability of finite `κ = 1` action for every real target whenever both the
spin bound and matrix dimension are positive. The point action is finite
because its kernel is a finite real value embedded by `ENNReal.ofReal`. -/
theorem exists_finiteCFSMeasureTraceMoment_finiteAction
    (hn : 0 < n) (τ : ℝ) (hdim : 0 < d ∨ τ = 0) :
    ∃ μ : ProbabilityMeasure (FiniteCFSOperator n d),
      finiteCFSMeasureTraceMoment (n := n) (d := d) μ = τ ∧
      finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
        (μ : Measure (FiniteCFSOperator n d))
        (μ : Measure (FiniteCFSOperator n d)) ≠ ⊤ := by
  rcases hdim with hd | hτ
  · let A : FiniteCFSOperator n d :=
      ⟨finiteCFSRealTraceWitnessMatrix (d := d) hd τ,
        finiteCFSRealTraceWitnessMatrix_admissible hn hd τ⟩
    let μ : ProbabilityMeasure (FiniteCFSOperator n d) :=
      MeasureTheory.diracProba A
    have htrace : finiteCFSOperatorRealTrace A = τ := by
      change (Matrix.trace (finiteCFSRealTraceWitnessMatrix (d := d) hd τ)).re = τ
      simp only [Matrix.trace, finiteCFSRealTraceWitnessMatrix]
      rw [Finset.sum_eq_single (finiteCFSRealTraceWitnessIndex hd)]
      · simp
      · intro i hi hne
        simp [hne]
      · simp
    have hmoment : finiteCFSMeasureTraceMoment (n := n) (d := d) μ = τ := by
      change (∫ B, finiteCFSOperatorRealTrace B ∂(Measure.dirac A)) = τ
      rw [integral_dirac]
      exact htrace
    have hfinite : finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
        (μ : Measure (FiniteCFSOperator n d))
        (μ : Measure (FiniteCFSOperator n d)) ≠ ⊤ := by
      change finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
        (Measure.dirac A) (Measure.dirac A) ≠ ⊤
      rw [finiteCFSMeasureAction_dirac_dirac]
      simp [finiteAdmissibleActionKernelENN]
    exact ⟨μ, hmoment, hfinite⟩
  · let A : FiniteCFSOperator n d := zeroFiniteCFSOperator n d
    let μ : ProbabilityMeasure (FiniteCFSOperator n d) :=
      MeasureTheory.diracProba A
    have hmoment : finiteCFSMeasureTraceMoment (n := n) (d := d) μ = τ := by
      rw [hτ]
      change (∫ B, finiteCFSOperatorRealTrace B ∂(Measure.dirac A)) = 0
      rw [integral_dirac]
      simp [A, finiteCFSOperatorRealTrace, zeroFiniteCFSOperator]
    have hfinite : finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
        (μ : Measure (FiniteCFSOperator n d))
        (μ : Measure (FiniteCFSOperator n d)) ≠ ⊤ := by
      change finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
        (Measure.dirac A) (Measure.dirac A) ≠ ⊤
      rw [finiteCFSMeasureAction_dirac_dirac]
      simp [finiteAdmissibleActionKernelENN]
    exact ⟨μ, hmoment, hfinite⟩

/-- Exact feasibility criterion for finite-action trace constraints on the
full finite admissible subtype: every real target is realizable when `d > 0`,
and only zero is realizable when `d = 0`. -/
theorem finiteCFSMeasureTraceMoment_finiteAction_nonempty_iff
    (hn : 0 < n) (τ : ℝ) :
    (∃ μ : ProbabilityMeasure (FiniteCFSOperator n d),
      finiteCFSMeasureTraceMoment (n := n) (d := d) μ = τ ∧
      finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
        (μ : Measure (FiniteCFSOperator n d))
        (μ : Measure (FiniteCFSOperator n d)) ≠ ⊤) ↔
      0 < d ∨ τ = 0 := by
  constructor
  · rintro ⟨μ, htrace, hfinite⟩
    by_cases hd : 0 < d
    · exact Or.inl hd
    · right
      have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
      subst d
      rw [finiteCFSMeasureTraceMoment_eq_zero_of_zero_dimension] at htrace
      exact htrace.symm
  · exact exists_finiteCFSMeasureTraceMoment_finiteAction hn τ

/-- For positive spin bound, the `κ = 1` full-subtype trace-constrained
minimizer exists whenever the trace target is feasible for the matrix
dimension: any target if `d > 0`, and zero if `d = 0`. The Dirac construction
discharges finite-action feasibility. -/
theorem exists_finiteCFSMeasureTraceConstrainedAction_minimizer_of_feasible_dimension
    (hn : 0 < n) (τ : ℝ) (hdim : 0 < d ∨ τ = 0) :
    ∃ μstar : ProbabilityMeasure (FiniteCFSOperator n d),
      finiteCFSMeasureTraceMoment (n := n) (d := d) μstar = τ ∧
      finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
        (μstar : Measure (FiniteCFSOperator n d))
        (μstar : Measure (FiniteCFSOperator n d)) ≠ ⊤ ∧
      ∀ ν : ProbabilityMeasure (FiniteCFSOperator n d),
        finiteCFSMeasureTraceMoment (n := n) (d := d) ν = τ →
        finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
          (μstar : Measure (FiniteCFSOperator n d))
          (μstar : Measure (FiniteCFSOperator n d)) ≤
        finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
          (ν : Measure (FiniteCFSOperator n d))
          (ν : Measure (FiniteCFSOperator n d)) := by
  apply exists_finiteCFSMeasureTraceConstrainedAction_minimizer hn τ
  exact exists_finiteCFSMeasureTraceMoment_finiteAction hn τ hdim

end InfoGeometry.CausalFermion

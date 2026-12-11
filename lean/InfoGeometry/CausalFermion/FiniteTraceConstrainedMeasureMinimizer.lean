/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteCFSMeasureAction
import InfoGeometry.CausalFermion.FiniteActionVariation
import InfoGeometry.CausalFermion.FiniteAlgebraicSpectrum

set_option autoImplicit false

noncomputable section

/-!
# Trace-constrained finite empirical CFS minimizers

For a fixed finite family of admissible operators, impose both unit total
mass and a prescribed real trace moment on the source weights. The resulting
feasible set is a closed subset of the compact probability simplex. Thus a
finite empirical action minimizer exists whenever this constrained set is
nonempty. The theorem does not assert existence over all measures on the
admissible operator subtype or on an infinite-dimensional spacetime.
-/

namespace InfoGeometry.CausalFermion

open MeasureTheory
open scoped BigOperators ENNReal Topology

variable {n d : ℕ}

/-- The real trace of an admissible finite complex operator. The real part is
used to define the constraint on all ambient matrices; admissibility makes
the imaginary part vanish, so this agrees with the ordinary trace. -/
def finiteCFSOperatorRealTrace (A : FiniteCFSOperator n d) : ℝ :=
  (Matrix.trace A.1).re

/-- A Hermitian matrix has real trace, expressed as vanishing imaginary part. -/
theorem finiteCFSOperator_trace_im_eq_zero [DecidableEq (Fin d)]
    (A : FiniteCFSOperator n d) :
    (Matrix.trace A.1).im = 0 := by
  obtain ⟨hA, _, _⟩ := A.2
  rw [Matrix.IsHermitian.trace_eq_sum_eigenvalues hA]
  simp

/-- On the admissible subtype, the real-trace functional equals the complex
matrix trace after the canonical embedding of `ℝ` into `ℂ`. -/
theorem finiteCFSOperator_trace_eq_coe_realTrace [DecidableEq (Fin d)]
    (A : FiniteCFSOperator n d) :
    (Matrix.trace A.1 : ℂ) = finiteCFSOperatorRealTrace A := by
  apply Complex.ext
  · rfl
  · exact finiteCFSOperator_trace_im_eq_zero A

/-- The trace moment of a finite source ensemble on an admissible operator
family. Weights are real and the trace convention is the ordinary matrix
trace on Hermitian operators. -/
def finiteCFSOperatorTraceMoment {M : Type*} [Fintype M]
    (sites : M → FiniteCFSOperator n d) (w : M → ℝ) : ℝ :=
  ∑ x : M, w x * finiteCFSOperatorRealTrace (sites x)

/-- The trace moment of source weights is the Bochner integral of the real
trace against their pushed-forward admissible-operator measure. This remains
valid when distinct source sites map to the same operator. -/
theorem integral_finiteAdmissibleOperatorMeasure_realTrace
    {M : Type*} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    (sites : M → FiniteCFSOperator n d) (hSites : Measurable sites)
    (w : M → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∫ A, finiteCFSOperatorRealTrace A ∂
        finiteAdmissibleOperatorMeasure sites w hw =
      finiteCFSOperatorTraceMoment sites w := by
  rw [finiteAdmissibleOperatorMeasure]
  rw [integral_finiteAtomicImageMeasure sites hSites w hw finiteCFSOperatorRealTrace]
  rfl

/-- The same trace-moment identity for the native probability-measure wrapper
associated with unit-mass source weights. -/
theorem integral_finiteAdmissibleOperatorProbabilityMeasure_realTrace
    {M : Type*} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    (sites : M → FiniteCFSOperator n d) (hSites : Measurable sites)
    (w : M → ℝ) (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x, w x = 1) :
    ∫ A, finiteCFSOperatorRealTrace A ∂
        (finiteAdmissibleOperatorProbabilityMeasure sites w hw hwsum :
          Measure (FiniteCFSOperator n d)) =
      finiteCFSOperatorTraceMoment sites w := by
  simpa only [finiteAdmissibleOperatorProbabilityMeasure_toMeasure] using
    integral_finiteAdmissibleOperatorMeasure_realTrace sites hSites w hw

/-- The finite operator-pair spectral weight: the sum of absolute values of
the characteristic roots of the ordered product, with algebraic
multiplicity. Zero eigenvalues beyond the finite CFS spin dimension do not
affect this spectral-weight sum. -/
noncomputable def finiteCFSOperatorPairSpectralWeight
    (A B : FiniteCFSOperator n d) : ℝ :=
  matrixRootModulusSum (A.1 * B.1)

/-- The pair spectral weight controls the modulus of the trace pairing. This
is a pointwise coercivity ingredient for the boundedness-moment constraint;
it does not alone give a moment bound or measure-level tightness. -/
theorem norm_trace_mul_le_finiteCFSOperatorPairSpectralWeight
    (A B : FiniteCFSOperator n d) :
    ‖Matrix.trace (A.1 * B.1)‖ ≤
      finiteCFSOperatorPairSpectralWeight A B := by
  exact norm_trace_le_matrixRootModulusSum (A.1 * B.1)

/-- Squaring the trace-pairing bound gives a pointwise lower bound for the
integrand in the finite CFS boundedness moment. -/
theorem trace_mul_norm_sq_le_finiteCFSOperatorPairSpectralWeight_sq
    (A B : FiniteCFSOperator n d) :
    ‖Matrix.trace (A.1 * B.1)‖ ^ 2 ≤
      (finiteCFSOperatorPairSpectralWeight A B) ^ 2 := by
  apply (sq_le_sq₀ (norm_nonneg _) ?_).2
  · exact norm_trace_mul_le_finiteCFSOperatorPairSpectralWeight A B
  · exact matrixRootModulusSum_nonneg (A.1 * B.1)

/-- For positive spin dimension, the squared finite CFS pair spectral weight
is exactly the coefficient of `κ` in the admissible pair action. This uses
`finiteAdmissibleOperatorActionKernel_eq_intrinsic`, which transports the
full-carrier roots to the correctly padded `2*n` closed-chain roots. -/
theorem finiteCFSOperatorPairSpectralWeight_sq_eq_kappa_action_difference
    (hn : 0 < n) (A B : FiniteCFSOperator n d) :
    (finiteCFSOperatorPairSpectralWeight A B) ^ 2 =
      finiteAdmissibleOperatorActionKernel (n := n) 1 A B -
        finiteAdmissibleOperatorActionKernel (n := n) 0 A B := by
  rw [finiteAdmissibleOperatorActionKernel_eq_intrinsic hn 1 A B,
    finiteAdmissibleOperatorActionKernel_eq_intrinsic hn 0 A B]
  unfold finiteCFSOperatorPairSpectralWeight finiteOperatorPairKappaAction
  ring

/-- The finite empirical squared pair-spectral moment. It is the source-sum
form of the CFS boundedness integrand `|xy|^2` on this finite matrix model. -/
noncomputable def finiteCFSFiniteSupportPairSpectralMoment
    {M : Type*} [Fintype M]
    (sites : M → FiniteCFSOperator n d) (w : M → ℝ) : ℝ :=
  ∑ x : M, ∑ y : M,
    (w x * w y) * (finiteCFSOperatorPairSpectralWeight (sites x) (sites y)) ^ 2

/-- The ordered bilinear form associated with the finite squared pair-spectral
moment. Its two arguments are not silently exchanged; the exact variation
below retains both cross terms. -/
noncomputable def finiteCFSFiniteSupportPairSpectralBilinear
    {M : Type*} [Fintype M]
    (sites : M → FiniteCFSOperator n d) (u v : M → ℝ) : ℝ :=
  ∑ x : M, ∑ y : M,
    (u x * v y) * (finiteCFSOperatorPairSpectralWeight (sites x) (sites y)) ^ 2

/-- Exact quadratic expansion of the finite boundedness moment. This identity
does not assume symmetry of the ordered spectral-weight kernel. -/
theorem finiteCFSFiniteSupportPairSpectralMoment_add_variation
    {M : Type*} [Fintype M]
    (sites : M → FiniteCFSOperator n d) (w v : M → ℝ) :
    finiteCFSFiniteSupportPairSpectralMoment sites (fun x => w x + v x) =
      finiteCFSFiniteSupportPairSpectralMoment sites w +
        finiteCFSFiniteSupportPairSpectralBilinear sites v w +
        finiteCFSFiniteSupportPairSpectralBilinear sites w v +
        finiteCFSFiniteSupportPairSpectralMoment sites v := by
  unfold finiteCFSFiniteSupportPairSpectralMoment
    finiteCFSFiniteSupportPairSpectralBilinear
  calc
    (∑ x : M, ∑ y : M,
        ((w x + v x) * (w y + v y)) *
          (finiteCFSOperatorPairSpectralWeight (sites x) (sites y)) ^ 2) =
      ∑ x : M, ∑ y : M,
        ((w x * w y) * (finiteCFSOperatorPairSpectralWeight (sites x) (sites y)) ^ 2 +
          (v x * w y) * (finiteCFSOperatorPairSpectralWeight (sites x) (sites y)) ^ 2 +
          (w x * v y) * (finiteCFSOperatorPairSpectralWeight (sites x) (sites y)) ^ 2 +
          (v x * v y) * (finiteCFSOperatorPairSpectralWeight (sites x) (sites y)) ^ 2) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ =
      (∑ x : M, ∑ y : M,
          (w x * w y) * (finiteCFSOperatorPairSpectralWeight (sites x) (sites y)) ^ 2) +
        (∑ x : M, ∑ y : M,
          (v x * w y) * (finiteCFSOperatorPairSpectralWeight (sites x) (sites y)) ^ 2) +
        (∑ x : M, ∑ y : M,
          (w x * v y) * (finiteCFSOperatorPairSpectralWeight (sites x) (sites y)) ^ 2) +
        (∑ x : M, ∑ y : M,
          (v x * v y) * (finiteCFSOperatorPairSpectralWeight (sites x) (sites y)) ^ 2) := by
      simp only [Finset.sum_add_distrib]

/-- The finite empirical squared pair-spectral moment is nonnegative for
nonnegative source weights. -/
theorem finiteCFSFiniteSupportPairSpectralMoment_nonneg
    {M : Type*} [Fintype M]
    (sites : M → FiniteCFSOperator n d) (w : M → ℝ)
    (hw : ∀ x, 0 ≤ w x) :
    0 ≤ finiteCFSFiniteSupportPairSpectralMoment sites w := by
  unfold finiteCFSFiniteSupportPairSpectralMoment
  apply Finset.sum_nonneg
  intro x hx
  apply Finset.sum_nonneg
  intro y hy
  exact mul_nonneg (mul_nonneg (hw x) (hw y)) (sq_nonneg _)

/-- The squared spectral-weight observable integrated against a finite
empirical probability measure is exactly the source-indexed double sum. This
identity is valid with repeated operator values in the source family. -/
theorem iterated_integral_finiteAdmissiblePairSpectralWeight_sq
    {M : Type*} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    (sites : M → FiniteCFSOperator n d) (hSites : Measurable sites)
    (w : M → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∫ A, (∫ B,
        (finiteCFSOperatorPairSpectralWeight A B) ^ 2
          ∂finiteAdmissibleOperatorMeasure sites w hw)
      ∂finiteAdmissibleOperatorMeasure sites w hw =
      finiteCFSFiniteSupportPairSpectralMoment sites w := by
  have hinner (x : M) :
      ∫ B, (finiteCFSOperatorPairSpectralWeight (sites x) B) ^ 2
          ∂finiteAdmissibleOperatorMeasure sites w hw =
        ∑ y : M, w y *
          (finiteCFSOperatorPairSpectralWeight (sites x) (sites y)) ^ 2 := by
    rw [finiteAdmissibleOperatorMeasure]
    exact integral_finiteAtomicImageMeasure sites hSites w hw
      (fun B => (finiteCFSOperatorPairSpectralWeight (sites x) B) ^ 2)
  have houter :
      ∫ A, (∫ B, (finiteCFSOperatorPairSpectralWeight A B) ^ 2
          ∂finiteAdmissibleOperatorMeasure sites w hw)
        ∂finiteAdmissibleOperatorMeasure sites w hw =
        ∑ x : M, w x *
          (∫ B, (finiteCFSOperatorPairSpectralWeight (sites x) B) ^ 2
            ∂finiteAdmissibleOperatorMeasure sites w hw) := by
    rw [finiteAdmissibleOperatorMeasure]
    exact integral_finiteAtomicImageMeasure sites hSites w hw
      (fun A => ∫ B, (finiteCFSOperatorPairSpectralWeight A B) ^ 2
        ∂finiteAtomicImageMeasure sites w hw)
  rw [houter]
  unfold finiteCFSFiniteSupportPairSpectralMoment
  apply Finset.sum_congr rfl
  intro x hx
  rw [hinner x, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  ring

/-- The squared pair-spectral moment is continuous in finite source weights. -/
theorem continuous_finiteCFSFiniteSupportPairSpectralMoment
    {M : Type*} [Fintype M]
    (sites : M → FiniteCFSOperator n d) :
    Continuous (fun w : M → ℝ =>
      finiteCFSFiniteSupportPairSpectralMoment sites w) := by
  unfold finiteCFSFiniteSupportPairSpectralMoment
  fun_prop

/-- The trace moment is continuous as a function of the finite source
weights. -/
theorem continuous_finiteCFSOperatorTraceMoment {M : Type*} [Fintype M]
    (sites : M → FiniteCFSOperator n d) :
    Continuous (fun w : M → ℝ => finiteCFSOperatorTraceMoment sites w) := by
  unfold finiteCFSOperatorTraceMoment
  fun_prop

/-- Feasible source weights satisfying both the probability normalization and
the prescribed trace moment. -/
def finiteTraceConstrainedProbabilitySimplex {M : Type*} [Fintype M]
    (sites : M → FiniteCFSOperator n d) (target : ℝ) : Set (M → ℝ) :=
  finiteProbabilitySimplex ∩ {w | finiteCFSOperatorTraceMoment sites w = target}

/-- The trace-constrained finite probability simplex is compact. -/
theorem finiteTraceConstrainedProbabilitySimplex_isCompact
    {M : Type*} [Fintype M] (sites : M → FiniteCFSOperator n d) (target : ℝ) :
    IsCompact (finiteTraceConstrainedProbabilitySimplex sites target) := by
  unfold finiteTraceConstrainedProbabilitySimplex
  apply finiteProbabilitySimplex_isCompact.inter_right
  exact isClosed_eq
    (continuous_finiteCFSOperatorTraceMoment sites) continuous_const

/-- The finite admissible action is continuous in the source weights. -/
theorem continuous_finiteAdmissibleCausalAction {M : Type*} [Fintype M]
    [DecidableEq M] (sites : M → FiniteCFSOperator n d) (κ : ℝ) :
    Continuous (fun w : M → ℝ => finiteAdmissibleCausalAction sites κ w) := by
  unfold finiteAdmissibleCausalAction
  exact finiteDiscreteCausalAction_continuous n κ
    (FixedSignatureSlots.balancedSpinForm n)
    (fun x => admissibleOperatorEvaluation (sites x))

/-- A finite family with a feasible trace target has a minimizing empirical
measure among the probability measures generated by that family subject to
the same trace constraint. This is a finite-dimensional compactness result;
feasibility is an explicit hypothesis. -/
theorem exists_finiteTraceConstrainedCausalAction_minimizer
    {M : Type*} [Fintype M] [DecidableEq M]
    (sites : M → FiniteCFSOperator n d) (κ target : ℝ)
    (hfeasible : (finiteTraceConstrainedProbabilitySimplex sites target).Nonempty) :
    ∃ w ∈ finiteTraceConstrainedProbabilitySimplex sites target,
      IsMinOn (fun u => finiteAdmissibleCausalAction sites κ u)
        (finiteTraceConstrainedProbabilitySimplex sites target) w := by
  exact (finiteTraceConstrainedProbabilitySimplex_isCompact sites target).exists_isMinOn
    hfeasible (continuous_finiteAdmissibleCausalAction sites κ).continuousOn

/-- Source weights satisfying the probability, trace, and finite
boundedness-moment constraints. The last condition is the finite empirical
form of the standard CFS boundedness constraint. -/
def finiteCFSBoundedTraceConstrainedProbabilitySimplex
    {M : Type*} [Fintype M]
    (sites : M → FiniteCFSOperator n d) (traceTarget bound : ℝ) :
    Set (M → ℝ) :=
  finiteTraceConstrainedProbabilitySimplex sites traceTarget ∩
    {w | finiteCFSFiniteSupportPairSpectralMoment sites w ≤ bound}

/-- The finite simplex with trace and boundedness-moment constraints is
compact because both constraints are closed. -/
theorem finiteCFSBoundedTraceConstrainedProbabilitySimplex_isCompact
    {M : Type*} [Fintype M]
    (sites : M → FiniteCFSOperator n d) (traceTarget bound : ℝ) :
    IsCompact (finiteCFSBoundedTraceConstrainedProbabilitySimplex
      sites traceTarget bound) := by
  unfold finiteCFSBoundedTraceConstrainedProbabilitySimplex
  apply (finiteTraceConstrainedProbabilitySimplex_isCompact sites traceTarget).inter_right
  exact isClosed_le
    (continuous_finiteCFSFiniteSupportPairSpectralMoment sites) continuous_const

/-- A feasible finite family with prescribed trace and boundedness target has
a global minimizer of the finite CFS action over weights satisfying all three
constraints. -/
theorem exists_finiteCFSBoundedTraceConstrainedCausalAction_minimizer
    {M : Type*} [Fintype M] [DecidableEq M]
    (sites : M → FiniteCFSOperator n d) (κ traceTarget bound : ℝ)
    (hfeasible : (finiteCFSBoundedTraceConstrainedProbabilitySimplex
      sites traceTarget bound).Nonempty) :
    ∃ w ∈ finiteCFSBoundedTraceConstrainedProbabilitySimplex
        sites traceTarget bound,
      IsMinOn (fun u => finiteAdmissibleCausalAction sites κ u)
        (finiteCFSBoundedTraceConstrainedProbabilitySimplex
          sites traceTarget bound) w := by
  exact (finiteCFSBoundedTraceConstrainedProbabilitySimplex_isCompact
    sites traceTarget bound).exists_isMinOn hfeasible
      (continuous_finiteAdmissibleCausalAction sites κ).continuousOn

/-- Differences between feasible weights preserve the linear volume and
trace constraints. The boundedness moment is kept separate because it is a
quadratic constraint and need not be affine along arbitrary directions. -/
theorem finiteCFSBoundedTraceConstrained_direction_preserves_volume_trace
    {M : Type*} [Fintype M]
    (sites : M → FiniteCFSOperator n d) (traceTarget bound : ℝ)
    {w u : M → ℝ}
    (hw : w ∈ finiteCFSBoundedTraceConstrainedProbabilitySimplex
      sites traceTarget bound)
    (hu : u ∈ finiteCFSBoundedTraceConstrainedProbabilitySimplex
      sites traceTarget bound) :
    (∑ x : M, (u x - w x)) = 0 ∧
      finiteCFSOperatorTraceMoment sites (fun x => u x - w x) = 0 := by
  have hwsimplex := (mem_finiteProbabilitySimplex_iff w).mp hw.1.1
  have husimplex := (mem_finiteProbabilitySimplex_iff u).mp hu.1.1
  constructor
  · rw [Finset.sum_sub_distrib, husimplex.2, hwsimplex.2]
    simp
  · unfold finiteCFSOperatorTraceMoment
    calc
      (∑ x : M, (u x - w x) * finiteCFSOperatorRealTrace (sites x)) =
          (∑ x : M, u x * finiteCFSOperatorRealTrace (sites x)) -
            ∑ x : M, w x * finiteCFSOperatorRealTrace (sites x) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        ring
      _ = traceTarget - traceTarget := by
        change finiteCFSOperatorTraceMoment sites u -
          finiteCFSOperatorTraceMoment sites w = _
        rw [hu.1.2, hw.1.2]
      _ = 0 := sub_self _

/-- A minimizer under the finite CFS volume, trace, and boundedness
constraints satisfies the exact quadratic variational inequality along every
feasible competitor. The linear coefficient is the existing noncommutative
finite-action bilinear form evaluated on the constraint-preserving weight
direction; the quadratic remainder is retained, since the boundedness
sublevel need not be convex. -/
theorem finiteCFSBoundedTraceConstrained_minimizer_variationalInequality
    {M : Type*} [Fintype M] [DecidableEq M]
    (sites : M → FiniteCFSOperator n d) (κ traceTarget bound : ℝ)
    {w : M → ℝ}
    (hw : w ∈ finiteCFSBoundedTraceConstrainedProbabilitySimplex
      sites traceTarget bound)
    (hmin : IsMinOn (fun u => finiteAdmissibleCausalAction sites κ u)
      (finiteCFSBoundedTraceConstrainedProbabilitySimplex
        sites traceTarget bound) w)
    (u : M → ℝ)
    (hu : u ∈ finiteCFSBoundedTraceConstrainedProbabilitySimplex
      sites traceTarget bound) :
    ((∑ x : M, (u x - w x)) = 0 ∧
      finiteCFSOperatorTraceMoment sites (fun x => u x - w x) = 0) ∧
    0 ≤ 2 * finiteDiscreteCausalBilinear n κ
        (FixedSignatureSlots.balancedSpinForm n)
        (fun x => admissibleOperatorEvaluation (sites x))
        (fun x => u x - w x) w +
      finiteAdmissibleCausalAction sites κ (fun x => u x - w x) := by
  refine ⟨finiteCFSBoundedTraceConstrained_direction_preserves_volume_trace
    sites traceTarget bound hw hu, ?_⟩
  let η := FixedSignatureSlots.balancedSpinForm n
  let E := fun x => admissibleOperatorEvaluation (sites x)
  have hvariation := finiteDiscreteCausalAction_variation n κ 1 η E w
    (fun x => u x - w x)
  have hpath : (fun x : M => w x + 1 * (u x - w x)) = u := by
    funext x
    ring
  rw [hpath] at hvariation
  have haction : finiteAdmissibleCausalAction sites κ u =
      finiteAdmissibleCausalAction sites κ w +
        2 * finiteDiscreteCausalBilinear n κ η E
          (fun x => u x - w x) w +
        finiteAdmissibleCausalAction sites κ (fun x => u x - w x) := by
    simpa [finiteAdmissibleCausalAction, η, E] using hvariation
  have hmin' := hmin hu
  change finiteAdmissibleCausalAction sites κ w ≤
    finiteAdmissibleCausalAction sites κ u at hmin'
  rw [haction] at hmin'
  linarith

/-- When the boundedness constraint is active at a feasible weight, every
other feasible competitor satisfies the exact secant inequality for the
boundedness moment. Both ordered cross terms are retained; no symmetry or
convexity of the boundedness sublevel is assumed. -/
theorem finiteCFSBoundedTraceConstrained_activeMoment_variation
    {M : Type*} [Fintype M]
    (sites : M → FiniteCFSOperator n d) (traceTarget bound : ℝ)
    {w u : M → ℝ}
    (hw : w ∈ finiteCFSBoundedTraceConstrainedProbabilitySimplex
      sites traceTarget bound)
    (hu : u ∈ finiteCFSBoundedTraceConstrainedProbabilitySimplex
      sites traceTarget bound)
    (hactive : finiteCFSFiniteSupportPairSpectralMoment sites w = bound) :
    ((∑ x : M, (u x - w x)) = 0 ∧
      finiteCFSOperatorTraceMoment sites (fun x => u x - w x) = 0) ∧
    0 ≥ finiteCFSFiniteSupportPairSpectralBilinear sites
          (fun x => u x - w x) w +
        finiteCFSFiniteSupportPairSpectralBilinear sites
          w (fun x => u x - w x) +
        finiteCFSFiniteSupportPairSpectralMoment sites (fun x => u x - w x) := by
  refine ⟨finiteCFSBoundedTraceConstrained_direction_preserves_volume_trace
    sites traceTarget bound hw hu, ?_⟩
  have hvariation := finiteCFSFiniteSupportPairSpectralMoment_add_variation
    sites w (fun x => u x - w x)
  have hpath : (fun x : M => w x + (u x - w x)) = u := by
    funext x
    ring
  rw [hpath] at hvariation
  have huBound : finiteCFSFiniteSupportPairSpectralMoment sites u ≤ bound := hu.2
  rw [hvariation, hactive] at huBound
  linarith

/-- Transport a finite minimizer subject to volume, trace, and the finite
squared pair-spectral moment bound to the existing ENNReal action on native
admissible-operator probability measures. Competitors remain in the supplied
finite source family and obey the same three constraints. -/
theorem exists_finiteCFSBoundedTraceConstrainedOperatorProbabilityMeasure_minimizer
    {M : Type*} [Fintype M] [DecidableEq M] [MeasurableSpace M]
    [MeasurableSingletonClass M]
    (κ traceTarget bound : ℝ) (hκ : 0 ≤ κ)
    (sites : M → FiniteCFSOperator n d) (hSites : Measurable sites)
    (hfeasible : (finiteCFSBoundedTraceConstrainedProbabilitySimplex
      sites traceTarget bound).Nonempty) :
    ∃ (w : M → ℝ)
      (hw : w ∈ finiteCFSBoundedTraceConstrainedProbabilitySimplex
        sites traceTarget bound),
      ∀ (u : M → ℝ)
        (hu : u ∈ finiteCFSBoundedTraceConstrainedProbabilitySimplex
          sites traceTarget bound),
        finiteCFSMeasureAction (n := n) (d := d) κ hκ
          (finiteAdmissibleOperatorProbabilityMeasure sites w
            ((mem_finiteProbabilitySimplex_iff w).mp hw.1.1).1
            ((mem_finiteProbabilitySimplex_iff w).mp hw.1.1).2 :
              Measure (FiniteCFSOperator n d))
          (finiteAdmissibleOperatorProbabilityMeasure sites w
            ((mem_finiteProbabilitySimplex_iff w).mp hw.1.1).1
            ((mem_finiteProbabilitySimplex_iff w).mp hw.1.1).2 :
              Measure (FiniteCFSOperator n d)) ≤
        finiteCFSMeasureAction (n := n) (d := d) κ hκ
          (finiteAdmissibleOperatorProbabilityMeasure sites u
            ((mem_finiteProbabilitySimplex_iff u).mp hu.1.1).1
            ((mem_finiteProbabilitySimplex_iff u).mp hu.1.1).2 :
              Measure (FiniteCFSOperator n d))
          (finiteAdmissibleOperatorProbabilityMeasure sites u
            ((mem_finiteProbabilitySimplex_iff u).mp hu.1.1).1
            ((mem_finiteProbabilitySimplex_iff u).mp hu.1.1).2 :
              Measure (FiniteCFSOperator n d)) := by
  classical
  obtain ⟨w, hw, hmin⟩ :=
    exists_finiteCFSBoundedTraceConstrainedCausalAction_minimizer
      sites κ traceTarget bound hfeasible
  have hmeasureAction (v : M → ℝ)
      (hv : v ∈ finiteCFSBoundedTraceConstrainedProbabilitySimplex
        sites traceTarget bound) :
      finiteCFSMeasureAction (n := n) (d := d) κ hκ
        (finiteAdmissibleOperatorProbabilityMeasure sites v
          ((mem_finiteProbabilitySimplex_iff v).mp hv.1.1).1
          ((mem_finiteProbabilitySimplex_iff v).mp hv.1.1).2 :
            Measure (FiniteCFSOperator n d))
        (finiteAdmissibleOperatorProbabilityMeasure sites v
          ((mem_finiteProbabilitySimplex_iff v).mp hv.1.1).1
          ((mem_finiteProbabilitySimplex_iff v).mp hv.1.1).2 :
            Measure (FiniteCFSOperator n d)) =
        ENNReal.ofReal (finiteAdmissibleCausalAction sites κ v) := by
    simpa only [finiteAdmissibleOperatorProbabilityMeasure_toMeasure] using
      (finiteCFSMeasureAction_finiteAdmissibleOperatorMeasure_eq_ofReal_action
        κ hκ sites hSites v ((mem_finiteProbabilitySimplex_iff v).mp hv.1.1).1)
  refine ⟨w, hw, ?_⟩
  intro u hu
  rw [hmeasureAction w hw, hmeasureAction u hu]
  exact ENNReal.ofReal_le_ofReal (hmin hu)

/-- Transport a trace-constrained finite empirical minimizer to the native
extended action on admissible-operator probability measures. Competitors are
restricted to the same finite family and the same trace target. -/
theorem exists_finiteTraceConstrainedOperatorProbabilityMeasure_minimizer
    {M : Type*} [Fintype M] [DecidableEq M] [MeasurableSpace M]
    [MeasurableSingletonClass M]
    (κ target : ℝ) (hκ : 0 ≤ κ)
    (sites : M → FiniteCFSOperator n d) (hSites : Measurable sites)
    (hfeasible : (finiteTraceConstrainedProbabilitySimplex sites target).Nonempty) :
    ∃ (w : M → ℝ) (hw : w ∈ finiteTraceConstrainedProbabilitySimplex sites target),
      ∀ (u : M → ℝ)
        (hu : u ∈ finiteTraceConstrainedProbabilitySimplex sites target),
        finiteCFSMeasureAction (n := n) (d := d) κ hκ
          (finiteAdmissibleOperatorProbabilityMeasure sites w
            ((mem_finiteProbabilitySimplex_iff w).mp hw.1).1
            ((mem_finiteProbabilitySimplex_iff w).mp hw.1).2 :
              Measure (FiniteCFSOperator n d))
          (finiteAdmissibleOperatorProbabilityMeasure sites w
            ((mem_finiteProbabilitySimplex_iff w).mp hw.1).1
            ((mem_finiteProbabilitySimplex_iff w).mp hw.1).2 :
              Measure (FiniteCFSOperator n d)) ≤
        finiteCFSMeasureAction (n := n) (d := d) κ hκ
          (finiteAdmissibleOperatorProbabilityMeasure sites u
            ((mem_finiteProbabilitySimplex_iff u).mp hu.1).1
            ((mem_finiteProbabilitySimplex_iff u).mp hu.1).2 :
              Measure (FiniteCFSOperator n d))
          (finiteAdmissibleOperatorProbabilityMeasure sites u
            ((mem_finiteProbabilitySimplex_iff u).mp hu.1).1
            ((mem_finiteProbabilitySimplex_iff u).mp hu.1).2 :
              Measure (FiniteCFSOperator n d)) := by
  classical
  obtain ⟨w, hw, hmin⟩ :=
    exists_finiteTraceConstrainedCausalAction_minimizer sites κ target hfeasible
  have hmeasureAction (v : M → ℝ)
      (hv : v ∈ finiteTraceConstrainedProbabilitySimplex sites target) :
      finiteCFSMeasureAction (n := n) (d := d) κ hκ
        (finiteAdmissibleOperatorProbabilityMeasure sites v
          ((mem_finiteProbabilitySimplex_iff v).mp hv.1).1
          ((mem_finiteProbabilitySimplex_iff v).mp hv.1).2 :
            Measure (FiniteCFSOperator n d))
        (finiteAdmissibleOperatorProbabilityMeasure sites v
          ((mem_finiteProbabilitySimplex_iff v).mp hv.1).1
          ((mem_finiteProbabilitySimplex_iff v).mp hv.1).2 :
            Measure (FiniteCFSOperator n d)) =
        ENNReal.ofReal (finiteAdmissibleCausalAction sites κ v) := by
    simpa only [finiteAdmissibleOperatorProbabilityMeasure_toMeasure] using
      (finiteCFSMeasureAction_finiteAdmissibleOperatorMeasure_eq_ofReal_action
        κ hκ sites hSites v ((mem_finiteProbabilitySimplex_iff v).mp hv.1).1)
  refine ⟨w, hw, ?_⟩
  intro u hu
  rw [hmeasureAction w hw, hmeasureAction u hu]
  exact ENNReal.ofReal_le_ofReal (hmin hu)

end InfoGeometry.CausalFermion

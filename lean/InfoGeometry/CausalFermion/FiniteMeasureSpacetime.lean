/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteAdmissibleMeasure
import Mathlib.Topology.Bases

set_option autoImplicit false

/-!
# Support spacetime for a supplied finite CFS probability measure

For any probability measure already given on the finite-dimensional subtype of
admissible operators, its topological support is a nonempty closed set and has
full measure. This formalizes the support construction on this carrier. This
owner does not construct or select a CFS measure, prove minimization, or prove
action-kernel measurability; the finite action's Borel measurability is handled
in `FiniteOperatorPairAction.lean`.
-/

namespace InfoGeometry.CausalFermion

open MeasureTheory

variable {n d : ℕ}

/-- Finite complex matrices are second-countable in the native product
topology. -/
instance finiteCFSMatrixSecondCountableTopology :
    SecondCountableTopology (Matrix (Fin d) (Fin d) ℂ) := by
  change SecondCountableTopology (Fin d → Fin d → ℂ)
  infer_instance

/-- The admissible operator subtype inherits second countability from its
finite matrix carrier. -/
instance finiteCFSOperatorSecondCountableTopology :
    SecondCountableTopology (FiniteCFSOperator n d) := by
  change SecondCountableTopology
    {A : Matrix (Fin d) (Fin d) ℂ // admissibleOperator n A}
  exact TopologicalSpace.secondCountableTopology_induced
    {A : Matrix (Fin d) (Fin d) ℂ // admissibleOperator n A}
    (Matrix (Fin d) (Fin d) ℂ) Subtype.val

/-- The finite-dimensional support spacetime associated to a supplied
probability measure on admissible CFS operators. -/
noncomputable def finiteCausalSpacetime
    (μ : ProbabilityMeasure (FiniteCFSOperator n d)) :
    Set (FiniteCFSOperator n d) :=
  (μ : Measure (FiniteCFSOperator n d)).support

/-- The support spacetime is closed in the inherited finite-matrix topology. -/
theorem finiteCausalSpacetime_isClosed
    (μ : ProbabilityMeasure (FiniteCFSOperator n d)) :
    IsClosed (finiteCausalSpacetime μ) := by
  exact Measure.isClosed_support

/-- Every supplied probability measure on the admissible subtype has nonempty
support spacetime. The proof uses only that its total mass is one. -/
theorem finiteCausalSpacetime_nonempty
    (μ : ProbabilityMeasure (FiniteCFSOperator n d)) :
    (finiteCausalSpacetime μ).Nonempty := by
  apply Measure.nonempty_support
  intro hzero
  have hmass : (μ : Measure (FiniteCFSOperator n d)) Set.univ = 1 :=
    μ.prop.measure_univ
  rw [hzero] at hmass
  simp at hmass

/-- The support spacetime carries full measure. Second countability of the
finite matrix subtype supplies the Lindelöf hypothesis used by Mathlib's
support theorem; this is not an action-minimizer or variational result. -/
theorem finiteCausalSpacetime_compl_measure_zero
    (μ : ProbabilityMeasure (FiniteCFSOperator n d)) :
    (μ : Measure (FiniteCFSOperator n d))
      (finiteCausalSpacetime μ)ᶜ = 0 := by
  exact Measure.measure_compl_support

/-- For a finite empirical probability measure on admissible operators, the
support-defined spacetime is exactly the image of the source sites with
positive weight. This connects the native probability pushforward to the
support-as-spacetime definition without claiming a preferred measure on the
whole operator class. -/
theorem finiteCausalSpacetime_finiteAdmissibleOperatorProbabilityMeasure
    {M : Type*} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    (sites : M → FiniteCFSOperator n d) (hSites : Measurable sites)
    (w : M → ℝ) (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x : M, w x = 1) :
    finiteCausalSpacetime
        (finiteAdmissibleOperatorProbabilityMeasure sites w hw hwsum) =
      sites '' {x | 0 < w x} := by
  change (finiteAdmissibleOperatorProbabilityMeasure sites w hw hwsum :
      Measure (FiniteCFSOperator n d)).support = sites '' {x | 0 < w x}
  rw [finiteAdmissibleOperatorProbabilityMeasure_toMeasure]
  exact finiteAdmissibleOperatorMeasure_support sites hSites w hw

/-- At an interior convex mixture of two finite empirical ensembles, the
support-defined spacetime is the union of the endpoint supports. The strict
interiority hypothesis is needed: at either endpoint, the other ensemble's
positive-weight sites need not occur in the support. -/
theorem finiteCausalSpacetime_finiteAdmissibleOperatorProbabilityMeasure_mix
    {M : Type*} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    (sites : M → FiniteCFSOperator n d) (hSites : Measurable sites)
    (w u : M → ℝ) (hw : ∀ x, 0 ≤ w x) (hu : ∀ x, 0 ≤ u x)
    (hwsum : ∑ x : M, w x = 1) (husum : ∑ x : M, u x = 1)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    finiteCausalSpacetime
        (finiteAdmissibleOperatorProbabilityMeasure sites
          (finiteCFSWeightMix t w u)
          (finiteCFSWeightMix_nonneg t w u hw hu (le_of_lt ht0)
            (le_of_lt ht1))
          (finiteCFSWeightMix_sum t w u hwsum husum)) =
      finiteCausalSpacetime
          (finiteAdmissibleOperatorProbabilityMeasure sites w hw hwsum) ∪
        finiteCausalSpacetime
          (finiteAdmissibleOperatorProbabilityMeasure sites u hu husum) := by
  rw [finiteCausalSpacetime_finiteAdmissibleOperatorProbabilityMeasure
      sites hSites (finiteCFSWeightMix t w u)
      (finiteCFSWeightMix_nonneg t w u hw hu (le_of_lt ht0)
        (le_of_lt ht1))
      (finiteCFSWeightMix_sum t w u hwsum husum),
    finiteCausalSpacetime_finiteAdmissibleOperatorProbabilityMeasure
      sites hSites w hw hwsum,
    finiteCausalSpacetime_finiteAdmissibleOperatorProbabilityMeasure
      sites hSites u hu husum]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    change 0 < (1 - t) * w x + t * u x at hx
    by_cases hwx : 0 < w x
    · exact Or.inl ⟨x, hwx, rfl⟩
    · right
      refine ⟨x, ?_, rfl⟩
      have hwx0 : w x = 0 := le_antisymm (le_of_not_gt hwx) (hw x)
      rw [hwx0] at hx
      simp only [mul_zero, zero_add] at hx
      by_contra hux
      have hu_le : u x ≤ 0 := le_of_not_gt hux
      have hprod : t * u x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht0) hu_le
      exact (not_le_of_gt hx) hprod
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · refine ⟨x, ?_, rfl⟩
      change 0 < (1 - t) * w x + t * u x
      have hscale : 0 < (1 - t) * w x := mul_pos (by linarith) hx
      nlinarith [mul_nonneg (le_of_lt ht0) (hu x)]
    · refine ⟨x, ?_, rfl⟩
      change 0 < (1 - t) * w x + t * u x
      have hscale : 0 < t * u x := mul_pos ht0 hx
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - t) (hw x)]

end InfoGeometry.CausalFermion

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteCFSMeasureAction
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Prokhorov

set_option autoImplicit false

noncomputable section

/-!
# Compact-support minimizer candidate for the finite CFS action

This candidate considers all probability measures on a supplied compact
parameter space mapped continuously into the finite admissible operator
class. The energy is the actual finite CFS pair-action kernel integrated
against the product measure. It is not a minimizer theorem on the full,
noncompact admissible operator class.
-/

namespace InfoGeometry.CausalFermion

open MeasureTheory

variable {n d : ℕ}
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [T2Space X] [BorelSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [TopologicalSpace.PseudoMetrizableSpace X]
  [CompactSpace X]

local instance finiteCFSOperatorT2Space : T2Space (FiniteCFSOperator n d) := by
  change T2Space {A : Matrix (Fin d) (Fin d) ℂ // admissibleOperator n A}
  infer_instance

/-- Pull back the finite CFS pair-action kernel along a map from a compact
parameter space into the admissible operator carrier. -/
def finiteCFSCompactKernel (site : X → FiniteCFSOperator n d) (κ : ℝ)
    (p : X × X) : ℝ :=
  finiteOperatorPairKappaAction n κ (site p.1).1 (site p.2).1

/-- On positive spin bounds, the compact intrinsic kernel agrees with the
selected-representative admissible kernel. -/
theorem finiteCFSCompactKernel_eq_admissible
    (hn : 0 < n) (site : X → FiniteCFSOperator n d) (κ : ℝ)
    (p : X × X) :
    finiteCFSCompactKernel (n := n) (d := d) site κ p =
      finiteAdmissibleOperatorActionKernel (n := n) κ (site p.1) (site p.2) := by
  exact (finiteAdmissibleOperatorActionKernel_eq_intrinsic hn κ
    (site p.1) (site p.2)).symm

theorem continuous_finiteCFSCompactKernel
    (site : X → FiniteCFSOperator n d) (κ : ℝ)
    (hsite : Continuous site) :
    Continuous (finiteCFSCompactKernel (n := n) (d := d) site κ) := by
  have hs : Continuous (fun x : X => (site x).1) :=
    continuous_subtype_val.comp hsite
  have hmap : Continuous (fun p : X × X => ((site p.1).1, (site p.2).1)) :=
    hs.comp continuous_fst |>.prodMk (hs.comp continuous_snd)
  have h := (continuous_finiteOperatorPairKappaAction (d := d) n κ).comp hmap
  change Continuous (fun p : X × X =>
    finiteOperatorPairKappaAction n κ ((site p.1).1) ((site p.2).1))
  exact h

/-- The real product-measure energy of the pulled-back CFS kernel. -/
noncomputable def finiteCFSCompactEnergy
    (site : X → FiniteCFSOperator n d) (κ : ℝ)
    (μ : ProbabilityMeasure X) : ℝ :=
  ∫ p, finiteCFSCompactKernel (n := n) (d := d) site κ p ∂μ.prod μ

/-- A continuous image of a probability measure on a compact Hausdorff space
has compact support in the finite admissible operator carrier. -/
theorem isCompact_support_probabilityMap
    (site : X → FiniteCFSOperator n d) (hsite : Continuous site)
    (μ : ProbabilityMeasure X) :
    IsCompact ((μ.map site : Measure (FiniteCFSOperator n d)).support) := by
  let ν : Measure (FiniteCFSOperator n d) := μ.map site
  have hrange : IsCompact (Set.range site) := isCompact_range hsite
  have hfull : ν (Set.range site)ᶜ = 0 := by
    change ((μ : Measure X).map site) (Set.range site)ᶜ = 0
    rw [Measure.map_apply hsite.measurable
      (MeasurableSet.compl hrange.isClosed.measurableSet)]
    simp
  have hsub : ν.support ⊆ Set.range site :=
    Measure.support_subset_of_isClosed hrange.isClosed hfull
  exact IsCompact.of_isClosed_subset hrange Measure.isClosed_support hsub

/-- The pulled-back product kernel integrates to the selected CFS kernel on
the product of the pushforward probability measures. -/
theorem finiteCFSCompactEnergy_eq_pushforward_integral
    (hn : 0 < n) (site : X → FiniteCFSOperator n d) (κ : ℝ)
    (hκ : 0 ≤ κ) (hsite : Continuous site) (μ : ProbabilityMeasure X) :
    finiteCFSCompactEnergy (n := n) (d := d) site κ μ =
      ∫ p, finiteAdmissibleOperatorActionKernel (n := n) κ p.1 p.2
        ∂((μ.map site).prod (μ.map site) :
          Measure (FiniteCFSOperator n d × FiniteCFSOperator n d)) := by
  let ν : ProbabilityMeasure (FiniteCFSOperator n d) := μ.map site
  have hνcompact : IsCompact ((ν : Measure (FiniteCFSOperator n d)).support) :=
    isCompact_support_probabilityMap site hsite μ
  have hInt : Integrable
      (fun p : FiniteCFSOperator n d × FiniteCFSOperator n d =>
        finiteAdmissibleOperatorActionKernel (n := n) κ p.1 p.2)
      ((ν : Measure (FiniteCFSOperator n d)).prod ν) :=
    finiteAdmissibleOperatorActionKernel_integrable_of_compact_support κ hκ ν ν
      hνcompact hνcompact
  let φ : X × X → FiniteCFSOperator n d × FiniteCFSOperator n d :=
    fun p => (site p.1, site p.2)
  have hmapProduct :
      ((ν : Measure (FiniteCFSOperator n d)).prod ν) =
        ((μ : Measure X).prod μ).map φ := by
    calc
      ((ν : Measure (FiniteCFSOperator n d)).prod ν) =
          ((μ : Measure X).map site).prod ((μ : Measure X).map site) := by rfl
      _ = ((μ : Measure X).prod μ).map (Prod.map site site) :=
        Measure.map_prod_map (μ : Measure X) (μ : Measure X)
          hsite.measurable hsite.measurable
      _ = ((μ : Measure X).prod μ).map φ := by rfl
  have hmapMeasurable : Measurable (fun p : X × X => (site p.1, site p.2)) :=
    (hsite.measurable.comp measurable_fst).prodMk
      (hsite.measurable.comp measurable_snd)
  have hsm : AEStronglyMeasurable
      (fun p : FiniteCFSOperator n d × FiniteCFSOperator n d =>
        finiteAdmissibleOperatorActionKernel (n := n) κ p.1 p.2)
      (((μ.prod μ : ProbabilityMeasure (X × X)) : Measure (X × X)).map φ) := by
    simpa only [ProbabilityMeasure.toMeasure_prod, ← hmapProduct] using
      hInt.aestronglyMeasurable
  calc
    finiteCFSCompactEnergy (n := n) (d := d) site κ μ =
        ∫ p : X × X, finiteAdmissibleOperatorActionKernel (n := n) κ
          (site p.1) (site p.2) ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards with p
      rw [finiteCFSCompactKernel_eq_admissible hn site κ p]
    _ = ∫ p : FiniteCFSOperator n d × FiniteCFSOperator n d,
          finiteAdmissibleOperatorActionKernel (n := n) κ p.1 p.2
          ∂(ν : Measure (FiniteCFSOperator n d)).prod ν := by
      rw [hmapProduct]
      symm
      exact integral_map hmapMeasurable.aemeasurable hsm
    _ = ∫ p : FiniteCFSOperator n d × FiniteCFSOperator n d,
          finiteAdmissibleOperatorActionKernel (n := n) κ p.1 p.2
          ∂((μ.map site).prod (μ.map site) :
            Measure (FiniteCFSOperator n d × FiniteCFSOperator n d)) := by
      simp [ν]

/-- For positive spin dimension and nonnegative correction, the compact
parameter energy is the real value of the existing extended CFS measure
action on the pushforward probability measure. -/
theorem finiteCFSCompactEnergy_eq_measureAction_toReal
    (hn : 0 < n) (site : X → FiniteCFSOperator n d) (κ : ℝ)
    (hκ : 0 ≤ κ) (hsite : Continuous site) (μ : ProbabilityMeasure X) :
    finiteCFSCompactEnergy (n := n) (d := d) site κ μ =
      (finiteCFSMeasureAction (n := n) (d := d) κ hκ
        (μ.map site : Measure (FiniteCFSOperator n d))
        (μ.map site : Measure (FiniteCFSOperator n d))).toReal := by
  let ν : ProbabilityMeasure (FiniteCFSOperator n d) := μ.map site
  have hνcompact : IsCompact ((ν : Measure (FiniteCFSOperator n d)).support) :=
    isCompact_support_probabilityMap site hsite μ
  calc
    finiteCFSCompactEnergy (n := n) (d := d) site κ μ =
        ∫ p, finiteAdmissibleOperatorActionKernel (n := n) κ p.1 p.2
          ∂(ν : Measure (FiniteCFSOperator n d)).prod ν :=
      finiteCFSCompactEnergy_eq_pushforward_integral hn site κ hκ hsite μ
    _ = (finiteCFSMeasureAction (n := n) (d := d) κ hκ
          (ν : Measure (FiniteCFSOperator n d))
          (ν : Measure (FiniteCFSOperator n d))).toReal := by
      symm
      exact finiteCFSMeasureAction_toReal_eq_integral_of_compact_support κ hκ
        ν ν hνcompact hνcompact
    _ = _ := by rfl


theorem continuous_finiteCFSCompactEnergy
    (site : X → FiniteCFSOperator n d) (κ : ℝ)
    (hsite : Continuous site) :
    Continuous (finiteCFSCompactEnergy (n := n) (d := d) site κ) := by
  let k : C(X × X, ℝ) :=
    ⟨finiteCFSCompactKernel (n := n) (d := d) site κ,
      continuous_finiteCFSCompactKernel (n := n) (d := d) site κ hsite⟩
  have hInt : Continuous
      (fun ν : ProbabilityMeasure (X × X) => ∫ p, k p ∂ν) :=
    ProbabilityMeasure.continuous_integral_continuousMap k
  have hdiag : Continuous (fun μ : ProbabilityMeasure X => (μ, μ)) :=
    continuous_id.prodMk continuous_id
  convert hInt.comp (ProbabilityMeasure.continuous_prod.comp hdiag) using 1
  funext μ
  rfl

/-- A continuous finite CFS action kernel has a minimizing probability
measure among all probability measures on any supplied nonempty compact
parameter space mapped into the admissible operator class. -/
theorem exists_finiteCFSCompactEnergy_minimizer
    (site : X → FiniteCFSOperator n d) (κ : ℝ)
    (hsite : Continuous site) [Inhabited X] :
    ∃ μ : ProbabilityMeasure X, ∀ ν : ProbabilityMeasure X,
      finiteCFSCompactEnergy (n := n) (d := d) site κ μ ≤
        finiteCFSCompactEnergy (n := n) (d := d) site κ ν := by
  obtain ⟨μ, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_finiteCFSCompactEnergy (n := n) (d := d) site κ hsite).continuousOn
  exact ⟨μ, fun ν => hmin (Set.mem_univ ν)⟩

theorem finiteCFSCompactEnergy_nonneg
    (hn : 0 < n) (site : X → FiniteCFSOperator n d) (κ : ℝ) (hκ : 0 ≤ κ)
    (μ : ProbabilityMeasure X) :
    0 ≤ finiteCFSCompactEnergy (n := n) (d := d) site κ μ := by
  apply integral_nonneg
  intro p
  rw [finiteCFSCompactKernel_eq_admissible hn site κ p]
  exact finiteAdmissibleOperatorActionKernel_nonneg κ hκ (site p.1) (site p.2)

/-- A compactly parameterized family has a measure-action minimizer among the
pushforwards of probability measures on the parameter space. This is not a
minimizer over all probability measures on the full admissible subtype. -/
theorem exists_finiteCFSMeasureAction_pushforward_minimizer
    (hn : 0 < n) (site : X → FiniteCFSOperator n d) (κ : ℝ)
    (hκ : 0 ≤ κ) (hsite : Continuous site) [Inhabited X] :
    ∃ μ : ProbabilityMeasure X, ∀ ν : ProbabilityMeasure X,
      finiteCFSMeasureAction (n := n) (d := d) κ hκ
          (μ.map site : Measure (FiniteCFSOperator n d))
          (μ.map site : Measure (FiniteCFSOperator n d)) ≤
        finiteCFSMeasureAction (n := n) (d := d) κ hκ
          (ν.map site : Measure (FiniteCFSOperator n d))
          (ν.map site : Measure (FiniteCFSOperator n d)) := by
  obtain ⟨μ, hmin⟩ :=
    exists_finiteCFSCompactEnergy_minimizer site κ hsite
  refine ⟨μ, fun ν => ?_⟩
  have hμcompact : IsCompact
      (((μ.map site : ProbabilityMeasure (FiniteCFSOperator n d)) :
        Measure (FiniteCFSOperator n d)).support) :=
    isCompact_support_probabilityMap site hsite μ
  have hνcompact : IsCompact
      (((ν.map site : ProbabilityMeasure (FiniteCFSOperator n d)) :
        Measure (FiniteCFSOperator n d)).support) :=
    isCompact_support_probabilityMap site hsite ν
  have hμfinite := finiteCFSMeasureAction_ne_top_of_compact_support κ hκ
    (μ.map site) (μ.map site) hμcompact hμcompact
  have hνfinite := finiteCFSMeasureAction_ne_top_of_compact_support κ hκ
    (ν.map site) (ν.map site) hνcompact hνcompact
  rw [← ENNReal.toReal_le_toReal hμfinite hνfinite]
  rw [← finiteCFSCompactEnergy_eq_measureAction_toReal hn site κ hκ hsite μ,
    ← finiteCFSCompactEnergy_eq_measureAction_toReal hn site κ hκ hsite ν]
  exact hmin ν

end InfoGeometry.CausalFermion

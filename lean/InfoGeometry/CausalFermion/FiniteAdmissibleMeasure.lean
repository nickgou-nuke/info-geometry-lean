/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteAdmissibleAction
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

set_option autoImplicit false

/-!
# Finite atomic measures on the admissible CFS operator subtype

This module pushes a finite weighted source measure into the native subtype of
finite-dimensional admissible complex operators. It proves the support and
integrated-action identities for that finite atomic measure. It does not
construct a preferred probability on the full subtype or a continuum CFS
measure.
-/

noncomputable section

namespace InfoGeometry.CausalFermion

open scoped BigOperators

variable {d n : ℕ}

/-- Equip the admissible-operator subtype with the measurable space induced
from its finite-matrix carrier. -/
instance finiteCFSOperatorMeasurableSpace :
    MeasurableSpace (FiniteCFSOperator n d) := by
  change MeasurableSpace (Subtype (admissibleOperator n))
  infer_instance

/-- Equip the admissible-operator subtype with its inherited matrix topology. -/
instance finiteCFSOperatorTopologicalSpace :
    TopologicalSpace (FiniteCFSOperator n d) := by
  change TopologicalSpace (Subtype (admissibleOperator n))
  infer_instance

/-- The finite-matrix topology separates admissible operators. -/
instance finiteCFSOperatorT1Space : T1Space (FiniteCFSOperator n d) := by
  change T1Space (Subtype (admissibleOperator n))
  infer_instance

/-- Singletons in the admissible subtype are measurable because they are
singletons in the finite-dimensional matrix carrier. -/
instance finiteCFSOperatorMeasurableSingletonClass :
    MeasurableSingletonClass (FiniteCFSOperator n d) := by
  change MeasurableSingletonClass (Subtype (admissibleOperator n))
  infer_instance

/-- The admissible subtype carries the Borel space induced from the matrix
carrier. -/
instance finiteCFSOperatorBorelSpace : BorelSpace (FiniteCFSOperator n d) := by
  change BorelSpace (Subtype (admissibleOperator n))
  infer_instance

/-- The finite source measure viewed as a Borel measure on the admissible
operator subtype. Distinct source sites with equal operators contribute
additively to the same target atom. -/
noncomputable def finiteAdmissibleOperatorMeasure {M : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    (sites : M → FiniteCFSOperator n d) (w : M → ℝ)
    (hw : ∀ x, 0 ≤ w x) :
    MeasureTheory.Measure (FiniteCFSOperator n d) :=
  finiteAtomicImageMeasure sites w hw

/-- A normalized finite source ensemble, pushed forward to a native
probability measure on admissible CFS operators. Its underlying measure is
the finite image measure above; repeated operator values aggregate their
source probabilities. -/
noncomputable def finiteAdmissibleOperatorProbabilityMeasure
    {M : Type*} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    (sites : M → FiniteCFSOperator n d) (w : M → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x : M, w x = 1) :
    MeasureTheory.ProbabilityMeasure (FiniteCFSOperator n d) :=
  (finiteAtomicProbabilityMeasure w hw hwsum).map sites

/-- The probability-measure wrapper has exactly the finite admissible image
measure as its underlying measure. -/
@[simp] theorem finiteAdmissibleOperatorProbabilityMeasure_toMeasure
    {M : Type*} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    (sites : M → FiniteCFSOperator n d) (w : M → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hwsum : ∑ x : M, w x = 1) :
    (finiteAdmissibleOperatorProbabilityMeasure sites w hw hwsum :
      MeasureTheory.Measure (FiniteCFSOperator n d)) =
      finiteAdmissibleOperatorMeasure sites w hw := rfl

/-- The support of the admissible-operator measure is exactly the image of
positive-weight source sites. The target carries its inherited finite-matrix
Borel topology; no closure assumption on the admissible subset is needed. -/
theorem finiteAdmissibleOperatorMeasure_support
    {M : Type*} [Fintype M] [MeasurableSpace M]
    [MeasurableSingletonClass M]
    (sites : M → FiniteCFSOperator n d) (hSites : Measurable sites)
    (w : M → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (finiteAdmissibleOperatorMeasure sites w hw).support =
      sites '' {x | 0 < w x} := by
  exact finiteAtomicImageMeasure_support_eq_positive_image sites hSites w hw

/-- The action kernel obtained from the fixed-signature representative of an
admissible operator. Its point values are independent of representative by
`finiteClosedChainKappaLagrangian_eq_of_same_localCorrelations`; the integral
identity below only samples finitely many values and does not assume global
measurability of this selected-representative function. -/
def finiteAdmissibleOperatorActionKernel (κ : ℝ)
    (A B : FiniteCFSOperator n d) : ℝ :=
  finiteClosedChainKappaLagrangian n κ
    (FixedSignatureSlots.balancedSpinForm n)
    (admissibleOperatorEvaluation A) (admissibleOperatorEvaluation B)

/-- Integrating the selected-representative action kernel twice against the
finite atomic measure on the admissible subtype recovers the finite empirical
CFS action. The theorem is stated for arbitrary measurable finite source
families and nonnegative weights. -/
theorem iterated_integral_finiteAdmissibleOperatorMeasure_eq_action
    {M : Type*} [Fintype M] [DecidableEq M] [MeasurableSpace M]
    [MeasurableSingletonClass M]
    (sites : M → FiniteCFSOperator n d) (hSites : Measurable sites)
    (κ : ℝ) (w : M → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∫ A, (∫ B, finiteAdmissibleOperatorActionKernel κ A B
      ∂finiteAdmissibleOperatorMeasure sites w hw)
      ∂finiteAdmissibleOperatorMeasure sites w hw =
      finiteAdmissibleCausalAction sites κ w := by
  calc
    ∫ A, (∫ B, finiteAdmissibleOperatorActionKernel κ A B
        ∂finiteAdmissibleOperatorMeasure sites w hw)
        ∂finiteAdmissibleOperatorMeasure sites w hw =
      ∑ x : M, w x *
        (∫ B, finiteAdmissibleOperatorActionKernel κ (sites x) B
          ∂finiteAdmissibleOperatorMeasure sites w hw) := by
            simpa only [finiteAdmissibleOperatorMeasure,
              finiteAdmissibleOperatorActionKernel] using
              (integral_finiteAtomicImageMeasure sites hSites w hw
                (fun A : FiniteCFSOperator n d =>
                  ∫ B, finiteClosedChainKappaLagrangian n κ
                    (FixedSignatureSlots.balancedSpinForm n)
                    (admissibleOperatorEvaluation A)
                    (admissibleOperatorEvaluation B)
                    ∂finiteAtomicImageMeasure sites w hw))
    _ = ∑ x : M, w x *
        (∑ y : M, w y * finiteAdmissibleOperatorActionKernel κ
          (sites x) (sites y)) := by
            apply Finset.sum_congr rfl
            intro x hx
            congr 1
            simpa only [finiteAdmissibleOperatorMeasure,
              finiteAdmissibleOperatorActionKernel] using
              (integral_finiteAtomicImageMeasure sites hSites w hw
                (fun B : FiniteCFSOperator n d =>
                  finiteClosedChainKappaLagrangian n κ
                    (FixedSignatureSlots.balancedSpinForm n)
                    (admissibleOperatorEvaluation (sites x))
                    (admissibleOperatorEvaluation B)))
    _ = finiteAdmissibleCausalAction sites κ w := by
      unfold finiteAdmissibleCausalAction finiteDiscreteCausalAction
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      simp only [finiteAdmissibleOperatorActionKernel]
      ring

/-- The finite empirical CFS action is also the iterated expectation under
the native probability measure on admissible operators. This is the
normalized-probability form of the finite image-measure identity, with the
normalization assumption made explicit. -/
theorem iterated_integral_finiteAdmissibleOperatorProbabilityMeasure_eq_action
    {M : Type*} [Fintype M] [DecidableEq M] [MeasurableSpace M]
    [MeasurableSingletonClass M]
    (sites : M → FiniteCFSOperator n d) (hSites : Measurable sites)
    (κ : ℝ) (w : M → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hwsum : ∑ x : M, w x = 1) :
    ∫ A, (∫ B, finiteAdmissibleOperatorActionKernel κ A B
      ∂(finiteAdmissibleOperatorProbabilityMeasure sites w hw hwsum :
        MeasureTheory.Measure (FiniteCFSOperator n d)))
      ∂(finiteAdmissibleOperatorProbabilityMeasure sites w hw hwsum :
        MeasureTheory.Measure (FiniteCFSOperator n d)) =
      finiteAdmissibleCausalAction sites κ w := by
  simpa only [finiteAdmissibleOperatorProbabilityMeasure_toMeasure] using
    (iterated_integral_finiteAdmissibleOperatorMeasure_eq_action
      sites hSites κ w hw)

/-- Convex interpolation of two real site-weight functions. -/
def finiteCFSWeightMix {M : Type*} (t : ℝ) (w u : M → ℝ) : M → ℝ :=
  fun x => (1 - t) * w x + t * u x

/-- Convex combinations preserve nonnegative site weights. -/
theorem finiteCFSWeightMix_nonneg {M : Type*} (t : ℝ) (w u : M → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hu : ∀ x, 0 ≤ u x)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ x, 0 ≤ finiteCFSWeightMix t w u x := by
  intro x
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hw x))
    (mul_nonneg ht0 (hu x))

/-- Convex combinations preserve total mass one. -/
theorem finiteCFSWeightMix_sum {M : Type*} [Fintype M]
    (t : ℝ) (w u : M → ℝ)
    (hwsum : ∑ x : M, w x = 1) (husum : ∑ x : M, u x = 1) :
    ∑ x : M, finiteCFSWeightMix t w u x = 1 := by
  calc
    ∑ x : M, finiteCFSWeightMix t w u x =
        (1 - t) * ∑ x : M, w x + t * ∑ x : M, u x := by
          unfold finiteCFSWeightMix
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 1 := by rw [hwsum, husum]; ring

/-- Along the convex interpolation of two normalized finite ensembles, the
iterated probability-measure action has the exact quadratic variation
formula. The hypotheses `0 ≤ t ≤ 1` ensure that the interpolated source
weights still define a probability measure; the derivative direction itself
may be signed. -/
theorem iterated_integral_finiteAdmissibleOperatorProbabilityMeasure_convex_variation
    {M : Type*} [Fintype M] [DecidableEq M] [MeasurableSpace M]
    [MeasurableSingletonClass M]
    (sites : M → FiniteCFSOperator n d) (hSites : Measurable sites)
    (κ t : ℝ) (w u : M → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hu : ∀ x, 0 ≤ u x)
    (hwsum : ∑ x : M, w x = 1) (husum : ∑ x : M, u x = 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ A, (∫ B, finiteAdmissibleOperatorActionKernel κ A B
      ∂(finiteAdmissibleOperatorProbabilityMeasure sites
        (finiteCFSWeightMix t w u)
        (finiteCFSWeightMix_nonneg t w u hw hu ht0 ht1)
        (finiteCFSWeightMix_sum t w u hwsum husum) :
        MeasureTheory.Measure (FiniteCFSOperator n d)))
      ∂(finiteAdmissibleOperatorProbabilityMeasure sites
        (finiteCFSWeightMix t w u)
        (finiteCFSWeightMix_nonneg t w u hw hu ht0 ht1)
        (finiteCFSWeightMix_sum t w u hwsum husum) :
        MeasureTheory.Measure (FiniteCFSOperator n d)) =
      finiteAdmissibleCausalAction sites κ w +
        t * (2 * finiteDiscreteCausalBilinear n κ
          (FixedSignatureSlots.balancedSpinForm n)
          (fun x => admissibleOperatorEvaluation (sites x))
          (fun x => u x - w x) w) +
        t ^ 2 * finiteAdmissibleCausalAction sites κ (fun x => u x - w x) := by
  let wt : M → ℝ := finiteCFSWeightMix t w u
  have hwt : ∀ x, 0 ≤ wt x := finiteCFSWeightMix_nonneg t w u hw hu ht0 ht1
  have hwtsum : ∑ x : M, wt x = 1 := finiteCFSWeightMix_sum t w u hwsum husum
  calc
    ∫ A, (∫ B, finiteAdmissibleOperatorActionKernel κ A B
        ∂(finiteAdmissibleOperatorProbabilityMeasure sites wt hwt hwtsum :
          MeasureTheory.Measure (FiniteCFSOperator n d)))
        ∂(finiteAdmissibleOperatorProbabilityMeasure sites wt hwt hwtsum :
          MeasureTheory.Measure (FiniteCFSOperator n d)) =
      finiteAdmissibleCausalAction sites κ wt :=
        iterated_integral_finiteAdmissibleOperatorProbabilityMeasure_eq_action
          sites hSites κ wt hwt hwtsum
    _ = finiteAdmissibleCausalAction sites κ w +
          t * (2 * finiteDiscreteCausalBilinear n κ
            (FixedSignatureSlots.balancedSpinForm n)
            (fun x => admissibleOperatorEvaluation (sites x))
            (fun x => u x - w x) w) +
          t ^ 2 * finiteAdmissibleCausalAction sites κ (fun x => u x - w x) := by
        change finiteAdmissibleCausalAction sites κ
            (fun x => (1 - t) * w x + t * u x) = _
        have hmix_eq :
            (fun x : M => (1 - t) * w x + t * u x) =
              (fun x => w x + t * (u x - w x)) := by
          funext x
          ring
        rw [hmix_eq]
        simpa [finiteAdmissibleCausalAction] using
          (finiteDiscreteCausalAction_variation n κ t
            (FixedSignatureSlots.balancedSpinForm n)
            (fun x => admissibleOperatorEvaluation (sites x)) w
            (fun x => u x - w x))

end InfoGeometry.CausalFermion

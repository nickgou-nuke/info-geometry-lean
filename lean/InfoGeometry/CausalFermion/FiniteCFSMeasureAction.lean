/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteOperatorPairAction
import InfoGeometry.CausalFermion.FiniteMeasureSpacetime
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

set_option autoImplicit false

noncomputable section

/-!
# Extended measure action on the finite admissible CFS operator class

The finite-dimensional action kernel is Borel measurable on the full
admissible operator subtype. For nonnegative `κ` it is also nonnegative, so
its product-measure action can be defined as an `ENNReal` lower integral for
arbitrary supplied S-finite measures. This owner does not select a preferred
measure or prove existence of a minimizing measure.
-/

namespace InfoGeometry.CausalFermion

open MeasureTheory
open scoped ENNReal

variable {n d : ℕ}

/-- The extended-nonnegative version of the finite admissible action kernel.
For `κ ≥ 0`, the underlying real kernel is nonnegative, so `ENNReal.ofReal`
does not truncate its value. -/
def finiteAdmissibleActionKernelENN (κ : ℝ)
    (p : FiniteCFSOperator n d × FiniteCFSOperator n d) : ℝ≥0∞ :=
  ENNReal.ofReal (finiteAdmissibleOperatorActionKernel (n := n) κ p.1 p.2)

/-- The extended CFS interaction action of two supplied measures on the
finite admissible operator space. As a lower integral, this is defined even
when its value is infinite. -/
def finiteCFSMeasureAction (κ : ℝ)
    (_hκ : 0 ≤ κ) (μ ν : Measure (FiniteCFSOperator n d)) : ℝ≥0∞ :=
  ∫⁻ p, finiteAdmissibleActionKernelENN (n := n) (d := d) κ p ∂μ.prod ν

/-- The extended action is additive in its first measure argument for
S-finite measures. This ENNReal identity remains valid when one or more
actions are infinite. -/
theorem finiteCFSMeasureAction_add_left
    (κ : ℝ) (hκ : 0 ≤ κ)
    (μ μ' ν : Measure (FiniteCFSOperator n d))
    [SFinite μ] [SFinite μ'] [SFinite ν] :
    finiteCFSMeasureAction (n := n) (d := d) κ hκ (μ + μ') ν =
      finiteCFSMeasureAction (n := n) (d := d) κ hκ μ ν +
        finiteCFSMeasureAction (n := n) (d := d) κ hκ μ' ν := by
  unfold finiteCFSMeasureAction
  rw [Measure.add_prod, lintegral_add_measure]

/-- The extended action is additive in its second measure argument for
S-finite measures. -/
theorem finiteCFSMeasureAction_add_right
    (κ : ℝ) (hκ : 0 ≤ κ)
    (μ ν ν' : Measure (FiniteCFSOperator n d))
    [SFinite μ] [SFinite ν] [SFinite ν'] :
    finiteCFSMeasureAction (n := n) (d := d) κ hκ μ (ν + ν') =
      finiteCFSMeasureAction (n := n) (d := d) κ hκ μ ν +
        finiteCFSMeasureAction (n := n) (d := d) κ hκ μ ν' := by
  unfold finiteCFSMeasureAction
  rw [Measure.prod_add, lintegral_add_measure]

/-- The extended action is homogeneous in its first S-finite measure
argument, with scalar multiplication in `ℝ≥0∞`. -/
theorem finiteCFSMeasureAction_smul_left
    (κ : ℝ) (hκ : 0 ≤ κ) (c : ℝ≥0∞)
    (μ ν : Measure (FiniteCFSOperator n d)) [SFinite μ] [SFinite ν] :
    finiteCFSMeasureAction (n := n) (d := d) κ hκ (c • μ) ν =
      c * finiteCFSMeasureAction (n := n) (d := d) κ hκ μ ν := by
  unfold finiteCFSMeasureAction
  rw [Measure.prod_smul_left, lintegral_smul_measure]
  simp only [smul_eq_mul]

/-- The extended action is homogeneous in its second S-finite measure
argument, with scalar multiplication in `ℝ≥0∞`. -/
theorem finiteCFSMeasureAction_smul_right
    (κ : ℝ) (hκ : 0 ≤ κ) (c : ℝ≥0∞)
    (μ ν : Measure (FiniteCFSOperator n d)) [SFinite μ] [SFinite ν] :
    finiteCFSMeasureAction (n := n) (d := d) κ hκ μ (c • ν) =
      c * finiteCFSMeasureAction (n := n) (d := d) κ hκ μ ν := by
  unfold finiteCFSMeasureAction
  rw [Measure.prod_smul_right, lintegral_smul_measure]
  simp only [smul_eq_mul]

/-- The extended action kernel is Borel measurable for every spin bound. -/
theorem measurable_finiteAdmissibleActionKernelENN (κ : ℝ) :
    Measurable (finiteAdmissibleActionKernelENN (n := n) (d := d) κ) := by
  exact ENNReal.measurable_ofReal.comp
    (measurable_finiteAdmissibleOperatorActionKernel_all (n := n) (d := d) κ)

/-- The selected-representative real kernel is continuous on the admissible
operator-pair subtype. For positive spin bound this follows from its proved
equality with the intrinsic product-root kernel; at zero spin the kernel is
identically zero. -/
theorem continuous_finiteAdmissibleOperatorActionKernel_all (κ : ℝ) :
    Continuous (fun p : FiniteCFSOperator n d × FiniteCFSOperator n d =>
      finiteAdmissibleOperatorActionKernel (n := n) κ p.1 p.2) := by
  by_cases hn : 0 < n
  · have hfun :
        (fun p : FiniteCFSOperator n d × FiniteCFSOperator n d =>
          finiteAdmissibleOperatorActionKernel (n := n) κ p.1 p.2) =
        fun p => finiteOperatorPairKappaAction n κ p.1.1 p.2.1 := by
      funext p
      exact finiteAdmissibleOperatorActionKernel_eq_intrinsic hn κ p.1 p.2
    rw [hfun]
    exact continuous_finiteAdmissibleIntrinsicActionKernel κ
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    have hzero :
        (fun p : FiniteCFSOperator 0 d × FiniteCFSOperator 0 d =>
          finiteAdmissibleOperatorActionKernel (n := 0) κ p.1 p.2) = fun _ => 0 := by
      funext p
      exact finiteClosedChainKappaLagrangian_zero_spin κ
        (FixedSignatureSlots.balancedSpinForm 0)
        (admissibleOperatorEvaluation p.1) (admissibleOperatorEvaluation p.2)
    rw [hzero]
    exact continuous_const

/-- A continuous finite action kernel is bounded above on every compact set
of admissible operator pairs. This is the compact-domain input for later
measure-integrability results; compactness is an explicit hypothesis. -/
theorem finiteAdmissibleOperatorActionKernel_bddAbove_of_compact
    (κ : ℝ) (K : Set (FiniteCFSOperator n d × FiniteCFSOperator n d))
    (hK : IsCompact K) :
    ∃ C : ℝ, ∀ p ∈ K,
      finiteAdmissibleOperatorActionKernel (n := n) κ p.1 p.2 ≤ C := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image
    (continuous_finiteAdmissibleOperatorActionKernel_all (n := n) (d := d) κ).continuousOn
  refine ⟨C, fun p hp => ?_⟩
  exact hC ⟨p, hp, rfl⟩

/-- Supplied probability measures with compact supports have finite extended
finite-dimensional CFS action when `κ ≥ 0`. Continuity bounds the kernel on
the product of the supports, and the product measure is concentrated there.
Compactness of the entire admissible operator subtype is not assumed. -/
theorem finiteCFSMeasureAction_ne_top_of_compact_support
    (κ : ℝ) (hκ : 0 ≤ κ)
    (μ ν : ProbabilityMeasure (FiniteCFSOperator n d))
    (hμ : IsCompact ((μ : Measure (FiniteCFSOperator n d)).support))
    (hν : IsCompact ((ν : Measure (FiniteCFSOperator n d)).support)) :
    finiteCFSMeasureAction (n := n) (d := d) κ hκ
      (μ : Measure (FiniteCFSOperator n d))
      (ν : Measure (FiniteCFSOperator n d)) ≠ ⊤ := by
  let μm : Measure (FiniteCFSOperator n d) := μ
  let νm : Measure (FiniteCFSOperator n d) := ν
  have hμae : ∀ᵐ A ∂μm, A ∈ μm.support := Measure.support_mem_ae
  have hνae : ∀ᵐ B ∂νm, B ∈ νm.support := Measure.support_mem_ae
  have hsupportMeas : MeasurableSet (μm.support ×ˢ νm.support) := by
    exact Measure.isClosed_support.measurableSet.prod
      Measure.isClosed_support.measurableSet
  have hprodAE : ∀ᵐ p ∂μm.prod νm, p ∈ μm.support ×ˢ νm.support := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem hsupportMeas]
    filter_upwards [hμae] with A hA
    filter_upwards [hνae] with B hB
    exact ⟨hA, hB⟩
  have hK : IsCompact (μm.support ×ˢ νm.support) := hμ.prod hν
  obtain ⟨C, hC⟩ := finiteAdmissibleOperatorActionKernel_bddAbove_of_compact
    (n := n) (d := d) κ (μm.support ×ˢ νm.support) hK
  let C₀ : ℝ := max C 0
  have hbound : ∀ᵐ p ∂μm.prod νm,
      finiteAdmissibleActionKernelENN (n := n) (d := d) κ p ≤ ENNReal.ofReal C₀ := by
    filter_upwards [hprodAE] with p hp
    apply ENNReal.ofReal_le_ofReal
    exact (hC p hp).trans (le_max_left C 0)
  have hμtot : μm Set.univ = 1 := μ.prop.measure_univ
  have hνtot : νm Set.univ = 1 := ν.prop.measure_univ
  have hprodTotal : (μm.prod νm) Set.univ = 1 := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, hμtot, hνtot, one_mul]
  have hfinite :
      (∫⁻ p, finiteAdmissibleActionKernelENN (n := n) (d := d) κ p
        ∂μm.prod νm) < ⊤ := by
    calc
      (∫⁻ p, finiteAdmissibleActionKernelENN (n := n) (d := d) κ p
          ∂μm.prod νm) ≤ ∫⁻ _ : FiniteCFSOperator n d × FiniteCFSOperator n d,
          ENNReal.ofReal C₀ ∂μm.prod νm := lintegral_mono_ae hbound
      _ = ENNReal.ofReal C₀ := by simp [hprodTotal]
      _ < ⊤ := by simp
  change (∫⁻ p, finiteAdmissibleActionKernelENN (n := n) (d := d) κ p
      ∂μm.prod νm) ≠ ⊤
  exact hfinite.ne

/-- The selected-representative real action kernel is nonnegative when its
`κ` correction is nonnegative, including at the empty-spin boundary. -/
theorem finiteAdmissibleOperatorActionKernel_nonneg
    (κ : ℝ) (hκ : 0 ≤ κ)
    (A B : FiniteCFSOperator n d) :
    0 ≤ finiteAdmissibleOperatorActionKernel (n := n) κ A B := by
  by_cases hn : 0 < n
  · unfold finiteAdmissibleOperatorActionKernel
    exact finiteClosedChainKappaLagrangian_nonneg n κ hκ hn
      (FixedSignatureSlots.balancedSpinForm n)
      (admissibleOperatorEvaluation A) (admissibleOperatorEvaluation B)
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    unfold finiteAdmissibleOperatorActionKernel
    rw [finiteClosedChainKappaLagrangian_zero_spin]

/-- For supplied probability measures with compact supports, the real-valued
action kernel is Bochner integrable. The proof uses the finite lower integral
and nonnegativity to obtain integrability of its `ENNReal.toReal` representative,
then identifies that representative with the real kernel. -/
theorem finiteAdmissibleOperatorActionKernel_integrable_of_compact_support
    (κ : ℝ) (hκ : 0 ≤ κ)
    (μ ν : ProbabilityMeasure (FiniteCFSOperator n d))
    (hμ : IsCompact ((μ : Measure (FiniteCFSOperator n d)).support))
    (hν : IsCompact ((ν : Measure (FiniteCFSOperator n d)).support)) :
    Integrable
      (fun p : FiniteCFSOperator n d × FiniteCFSOperator n d =>
        finiteAdmissibleOperatorActionKernel (n := n) κ p.1 p.2)
      ((μ : Measure (FiniteCFSOperator n d)).prod
        (ν : Measure (FiniteCFSOperator n d))) := by
  have hfinite := finiteCFSMeasureAction_ne_top_of_compact_support
    (n := n) (d := d) κ hκ μ ν hμ hν
  have hmeas : AEMeasurable
      (finiteAdmissibleActionKernelENN (n := n) (d := d) κ)
      ((μ : Measure (FiniteCFSOperator n d)).prod
        (ν : Measure (FiniteCFSOperator n d))) :=
    (measurable_finiteAdmissibleActionKernelENN (n := n) (d := d) κ).aemeasurable
  have hfinite' :
      (∫⁻ p, finiteAdmissibleActionKernelENN (n := n) (d := d) κ p
        ∂(μ : Measure (FiniteCFSOperator n d)).prod
          (ν : Measure (FiniteCFSOperator n d))) ≠ ⊤ := by
    change finiteCFSMeasureAction (n := n) (d := d) κ hκ
      (μ : Measure (FiniteCFSOperator n d))
      (ν : Measure (FiniteCFSOperator n d)) ≠ ⊤
    exact hfinite
  have htoReal := integrable_toReal_of_lintegral_ne_top hmeas hfinite'
  apply htoReal.congr
  filter_upwards with p
  rw [finiteAdmissibleActionKernelENN, ENNReal.toReal_ofReal]
  exact finiteAdmissibleOperatorActionKernel_nonneg κ hκ p.1 p.2

/-- For supplied probability measures with compact supports, the extended
action agrees with the Bochner integral of the real nonnegative action
kernel. Compact-support finiteness supplies the finite lower integral, and
the preceding theorem establishes Bochner integrability. -/
theorem finiteCFSMeasureAction_toReal_eq_integral_of_compact_support
    (κ : ℝ) (hκ : 0 ≤ κ)
    (μ ν : ProbabilityMeasure (FiniteCFSOperator n d))
    (hμ : IsCompact ((μ : Measure (FiniteCFSOperator n d)).support))
    (hν : IsCompact ((ν : Measure (FiniteCFSOperator n d)).support)) :
    (finiteCFSMeasureAction (n := n) (d := d) κ hκ
      (μ : Measure (FiniteCFSOperator n d))
      (ν : Measure (FiniteCFSOperator n d))).toReal =
      ∫ p, finiteAdmissibleOperatorActionKernel (n := n) κ p.1 p.2
        ∂(μ : Measure (FiniteCFSOperator n d)).prod
          (ν : Measure (FiniteCFSOperator n d)) := by
  have hInt := finiteAdmissibleOperatorActionKernel_integrable_of_compact_support
    (n := n) (d := d) κ hκ μ ν hμ hν
  have hnonneg : ∀ᵐ p ∂(μ : Measure (FiniteCFSOperator n d)).prod
      (ν : Measure (FiniteCFSOperator n d)),
      0 ≤ finiteAdmissibleOperatorActionKernel (n := n) κ p.1 p.2 :=
    Filter.Eventually.of_forall fun p =>
      finiteAdmissibleOperatorActionKernel_nonneg κ hκ p.1 p.2
  change (∫⁻ p, ENNReal.ofReal
      (finiteAdmissibleOperatorActionKernel (n := n) κ p.1 p.2)
      ∂(μ : Measure (FiniteCFSOperator n d)).prod
        (ν : Measure (FiniteCFSOperator n d))).toReal = _
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hnonneg]
  exact ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg)

/-- For `κ ≥ 0`, `ENNReal.ofReal` in the measure kernel agrees with the
canonical embedding of the corresponding nonnegative real into `NNReal`. -/
theorem finiteAdmissibleActionKernelENN_eq_nnreal_coe
    (κ : ℝ) (hκ : 0 ≤ κ)
    (p : FiniteCFSOperator n d × FiniteCFSOperator n d) :
    finiteAdmissibleActionKernelENN (n := n) (d := d) κ p =
      (NNReal.mk (finiteAdmissibleOperatorActionKernel (n := n) κ p.1 p.2)
        (finiteAdmissibleOperatorActionKernel_nonneg κ hκ p.1 p.2) : ℝ≥0∞) := by
  rw [ENNReal.coe_nnreal_eq]
  simp [finiteAdmissibleActionKernelENN]

/-- The extended measure action has its expected iterated-integral form by
Tonelli. Measurability is supplied by the constructed finite action kernel. -/
theorem finiteCFSMeasureAction_eq_lintegral_lintegral
    (κ : ℝ) (hκ : 0 ≤ κ) (μ ν : Measure (FiniteCFSOperator n d))
    [SFinite μ] [SFinite ν] :
    finiteCFSMeasureAction (n := n) (d := d) κ hκ μ ν =
      ∫⁻ A, ∫⁻ B, finiteAdmissibleActionKernelENN (n := n) (d := d) κ (A, B)
        ∂ν ∂μ := by
  unfold finiteCFSMeasureAction
  exact lintegral_prod _
    (measurable_finiteAdmissibleActionKernelENN (n := n) (d := d) κ).aemeasurable

/-- Endpoint symmetry of the finite action kernel. -/
theorem finiteAdmissibleOperatorActionKernel_swap
    (κ : ℝ) (A B : FiniteCFSOperator n d) :
    finiteAdmissibleOperatorActionKernel (n := n) κ A B =
      finiteAdmissibleOperatorActionKernel (n := n) κ B A := by
  unfold finiteAdmissibleOperatorActionKernel
  exact finiteClosedChainKappaLagrangian_swap n κ
    (FixedSignatureSlots.balancedSpinForm n)
    (admissibleOperatorEvaluation A) (admissibleOperatorEvaluation B)

/-- The extended action is symmetric under exchange of its two supplied
measures. The proof uses the kernel's endpoint symmetry and Mathlib's native
product-measure swap identity; no integrability assumption is needed. -/
theorem finiteCFSMeasureAction_swap
    (κ : ℝ) (hκ : 0 ≤ κ) (μ ν : Measure (FiniteCFSOperator n d))
    [SFinite μ] [SFinite ν] :
    finiteCFSMeasureAction (n := n) (d := d) κ hκ μ ν =
      finiteCFSMeasureAction (n := n) (d := d) κ hκ ν μ := by
  unfold finiteCFSMeasureAction
  calc
    (∫⁻ p, finiteAdmissibleActionKernelENN (n := n) (d := d) κ p ∂μ.prod ν) =
        ∫⁻ p, finiteAdmissibleActionKernelENN (n := n) (d := d) κ p.swap ∂μ.prod ν := by
          apply lintegral_congr
          intro p
          cases p with
          | mk A B =>
            simp only [finiteAdmissibleActionKernelENN, Prod.swap_prod_mk]
            rw [finiteAdmissibleOperatorActionKernel_swap]
    _ = ∫⁻ p, finiteAdmissibleActionKernelENN (n := n) (d := d) κ p ∂ν.prod μ :=
      lintegral_prod_swap _

/-- On a pair of Dirac measures, the extended measure action evaluates to
the pointwise nonnegative action kernel. This is the one-site empirical case. -/
theorem finiteCFSMeasureAction_dirac_dirac
    (κ : ℝ) (hκ : 0 ≤ κ)
    (A B : FiniteCFSOperator n d) :
    finiteCFSMeasureAction (n := n) (d := d) κ hκ
      (Measure.dirac A) (Measure.dirac B) =
        finiteAdmissibleActionKernelENN (n := n) (d := d) κ (A, B) := by
  unfold finiteCFSMeasureAction
  rw [Measure.dirac_prod_dirac]
  exact lintegral_dirac' _
    (measurable_finiteAdmissibleActionKernelENN (n := n) (d := d) κ)

/-- The extended measure action of a finite weighted atomic operator measure
is the source-indexed double sum of its nonnegative pair contributions.
Repeated operator values remain separate source terms and therefore aggregate
with the correct product weights. -/
theorem finiteCFSMeasureAction_finiteAdmissibleOperatorMeasure
    {M : Type*} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    (κ : ℝ) (hκ : 0 ≤ κ)
    (sites : M → FiniteCFSOperator n d) (hSites : Measurable sites)
    (w : M → ℝ) (hw : ∀ x, 0 ≤ w x) :
    finiteCFSMeasureAction (n := n) (d := d) κ hκ
      (finiteAdmissibleOperatorMeasure sites w hw)
      (finiteAdmissibleOperatorMeasure sites w hw) =
    ∑ x : M, ∑ y : M,
      ENNReal.ofReal (w x) * ENNReal.ofReal (w y) *
        finiteAdmissibleActionKernelENN (n := n) (d := d) κ
          (sites x, sites y) := by
  rw [finiteCFSMeasureAction, finiteAdmissibleOperatorMeasure,
    finiteAtomicImageMeasure_eq_sum_dirac sites hSites w hw,
    Measure.prod_sum, lintegral_sum_measure]
  simp_rw [Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.dirac_prod_dirac, lintegral_smul_measure, lintegral_dirac]
  simp only [tsum_fintype, Fintype.sum_prod_type, smul_eq_mul, mul_assoc]

/-- For a finite weighted atomic operator measure, its extended action is the
`ENNReal` embedding of the existing real-valued finite admissible action.
Nonnegative weights and `κ ≥ 0` make every pair contribution nonnegative, so
the embedding is exact rather than a truncation. -/
theorem finiteCFSMeasureAction_finiteAdmissibleOperatorMeasure_eq_ofReal_action
    {M : Type*} [Fintype M] [DecidableEq M] [MeasurableSpace M]
    [MeasurableSingletonClass M]
    (κ : ℝ) (hκ : 0 ≤ κ)
    (sites : M → FiniteCFSOperator n d) (hSites : Measurable sites)
    (w : M → ℝ) (hw : ∀ x, 0 ≤ w x) :
    finiteCFSMeasureAction (n := n) (d := d) κ hκ
      (finiteAdmissibleOperatorMeasure sites w hw)
      (finiteAdmissibleOperatorMeasure sites w hw) =
    ENNReal.ofReal (finiteAdmissibleCausalAction sites κ w) := by
  rw [finiteCFSMeasureAction_finiteAdmissibleOperatorMeasure κ hκ sites hSites w hw]
  change (∑ x : M, ∑ y : M,
      ENNReal.ofReal (w x) * ENNReal.ofReal (w y) *
        ENNReal.ofReal (finiteAdmissibleOperatorActionKernel κ (sites x) (sites y))) =
    ENNReal.ofReal (∑ x : M, ∑ y : M,
      (w x * w y) * finiteAdmissibleOperatorActionKernel κ (sites x) (sites y))
  have hkernel (x y : M) :
      0 ≤ finiteAdmissibleOperatorActionKernel κ (sites x) (sites y) :=
    finiteAdmissibleOperatorActionKernel_nonneg κ hκ (sites x) (sites y)
  have hterm (x y : M) :
      0 ≤ (w x * w y) * finiteAdmissibleOperatorActionKernel κ (sites x) (sites y) :=
    mul_nonneg (mul_nonneg (hw x) (hw y)) (hkernel x y)
  have hinner (x : M) :
      0 ≤ ∑ y : M,
        (w x * w y) * finiteAdmissibleOperatorActionKernel κ (sites x) (sites y) :=
    Finset.sum_nonneg fun y _ => hterm x y
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => hinner x)]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => hterm _ y)]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  have hxy : ENNReal.ofReal (w x * w y) =
      ENNReal.ofReal (w x) * ENNReal.ofReal (w y) :=
    ENNReal.ofReal_mul (hw x)
  calc
    ENNReal.ofReal (w x) * ENNReal.ofReal (w y) *
        ENNReal.ofReal (finiteAdmissibleOperatorActionKernel κ (sites x) (sites y)) =
      ENNReal.ofReal (w x * w y) *
        ENNReal.ofReal (finiteAdmissibleOperatorActionKernel κ (sites x) (sites y)) := by
          rw [← hxy]
    _ = ENNReal.ofReal
        (w x * w y * finiteAdmissibleOperatorActionKernel κ (sites x) (sites y)) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (hw x) (hw y))]

/-- Every nonempty finite family of admissible operators has a minimizing
empirical probability measure for the extended action, among the measures
generated by that same finite source family. This transports the existing
compact finite-simplex minimizer through the exact atomic-measure/action
identity; it makes no claim about minimization among arbitrary measures on
the full admissible subtype. -/
theorem exists_finiteAdmissibleOperatorProbabilityMeasure_minimizer
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    (κ : ℝ) (hκ : 0 ≤ κ)
    (sites : M → FiniteCFSOperator n d) (hSites : Measurable sites) :
    ∃ (w : M → ℝ) (hw : w ∈ finiteProbabilitySimplex (M := M)),
      ∀ (u : M → ℝ) (hu : u ∈ finiteProbabilitySimplex (M := M)),
        finiteCFSMeasureAction (n := n) (d := d) κ hκ
          (finiteAdmissibleOperatorProbabilityMeasure sites w
            ((mem_finiteProbabilitySimplex_iff w).mp hw).1
            ((mem_finiteProbabilitySimplex_iff w).mp hw).2 :
              Measure (FiniteCFSOperator n d))
          (finiteAdmissibleOperatorProbabilityMeasure sites w
            ((mem_finiteProbabilitySimplex_iff w).mp hw).1
            ((mem_finiteProbabilitySimplex_iff w).mp hw).2 :
              Measure (FiniteCFSOperator n d)) ≤
        finiteCFSMeasureAction (n := n) (d := d) κ hκ
          (finiteAdmissibleOperatorProbabilityMeasure sites u
            ((mem_finiteProbabilitySimplex_iff u).mp hu).1
            ((mem_finiteProbabilitySimplex_iff u).mp hu).2 :
              Measure (FiniteCFSOperator n d))
          (finiteAdmissibleOperatorProbabilityMeasure sites u
            ((mem_finiteProbabilitySimplex_iff u).mp hu).1
            ((mem_finiteProbabilitySimplex_iff u).mp hu).2 :
              Measure (FiniteCFSOperator n d)) := by
  classical
  obtain ⟨w, hw, hmin⟩ := exists_finiteDiscreteCausalAction_minimizer n κ
    (FixedSignatureSlots.balancedSpinForm n)
    (fun x => admissibleOperatorEvaluation (sites x))
  have hrealmin : ∀ u ∈ finiteProbabilitySimplex (M := M),
      finiteAdmissibleCausalAction sites κ w ≤ finiteAdmissibleCausalAction sites κ u := by
    intro u hu
    simpa [finiteAdmissibleCausalAction] using hmin hu
  have hmeasureAction (v : M → ℝ) (hv : v ∈ finiteProbabilitySimplex (M := M)) :
      finiteCFSMeasureAction (n := n) (d := d) κ hκ
        (finiteAdmissibleOperatorProbabilityMeasure sites v
          ((mem_finiteProbabilitySimplex_iff v).mp hv).1
          ((mem_finiteProbabilitySimplex_iff v).mp hv).2 :
            Measure (FiniteCFSOperator n d))
        (finiteAdmissibleOperatorProbabilityMeasure sites v
          ((mem_finiteProbabilitySimplex_iff v).mp hv).1
          ((mem_finiteProbabilitySimplex_iff v).mp hv).2 :
            Measure (FiniteCFSOperator n d)) =
        ENNReal.ofReal (finiteAdmissibleCausalAction sites κ v) := by
    simpa only [finiteAdmissibleOperatorProbabilityMeasure_toMeasure] using
      (finiteCFSMeasureAction_finiteAdmissibleOperatorMeasure_eq_ofReal_action
        κ hκ sites hSites v ((mem_finiteProbabilitySimplex_iff v).mp hv).1)
  refine ⟨w, hw, ?_⟩
  intro u hu
  rw [hmeasureAction w hw, hmeasureAction u hu]
  exact ENNReal.ofReal_le_ofReal (hrealmin u hu)

/-- The finite admissible action is nonnegative for nonnegative weights and
`κ ≥ 0`, including the zero-spin boundary. -/
theorem finiteAdmissibleCausalAction_nonneg
    {M : Type*} [Fintype M] [DecidableEq M]
    (sites : M → FiniteCFSOperator n d) (κ : ℝ) (hκ : 0 ≤ κ)
    (w : M → ℝ) (hw : ∀ x, 0 ≤ w x) :
    0 ≤ finiteAdmissibleCausalAction sites κ w := by
  unfold finiteAdmissibleCausalAction finiteDiscreteCausalAction
  apply Finset.sum_nonneg
  intro x hx
  apply Finset.sum_nonneg
  intro y hy
  apply mul_nonneg
  · exact mul_nonneg (hw x) (hw y)
  · exact finiteAdmissibleOperatorActionKernel_nonneg κ hκ (sites x) (sites y)

/-- On finite weighted atomic measures, converting the extended action back
to a real number recovers exactly the existing finite admissible action. -/
theorem finiteCFSMeasureAction_finiteAdmissibleOperatorMeasure_toReal
    {M : Type*} [Fintype M] [DecidableEq M] [MeasurableSpace M]
    [MeasurableSingletonClass M]
    (κ : ℝ) (hκ : 0 ≤ κ)
    (sites : M → FiniteCFSOperator n d) (hSites : Measurable sites)
    (w : M → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (finiteCFSMeasureAction (n := n) (d := d) κ hκ
      (finiteAdmissibleOperatorMeasure sites w hw)
      (finiteAdmissibleOperatorMeasure sites w hw)).toReal =
      finiteAdmissibleCausalAction sites κ w := by
  rw [finiteCFSMeasureAction_finiteAdmissibleOperatorMeasure_eq_ofReal_action
    κ hκ sites hSites w hw]
  exact ENNReal.toReal_ofReal
    (finiteAdmissibleCausalAction_nonneg sites κ hκ w hw)

/-- The action of a finite weighted atomic operator measure is finite under
the nonnegative-`κ`, nonnegative-weight hypotheses. -/
theorem finiteCFSMeasureAction_finiteAdmissibleOperatorMeasure_ne_top
    {M : Type*} [Fintype M] [DecidableEq M] [MeasurableSpace M]
    [MeasurableSingletonClass M]
    (κ : ℝ) (hκ : 0 ≤ κ)
    (sites : M → FiniteCFSOperator n d) (hSites : Measurable sites)
    (w : M → ℝ) (hw : ∀ x, 0 ≤ w x) :
    finiteCFSMeasureAction (n := n) (d := d) κ hκ
      (finiteAdmissibleOperatorMeasure sites w hw)
      (finiteAdmissibleOperatorMeasure sites w hw) ≠ ⊤ := by
  rw [finiteCFSMeasureAction_finiteAdmissibleOperatorMeasure_eq_ofReal_action
    κ hκ sites hSites w hw]
  exact ENNReal.ofReal_ne_top

end InfoGeometry.CausalFermion

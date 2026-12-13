/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteSupportPairMomentCoercivity
import InfoGeometry.CausalFermion.FiniteCompactConstrainedMeasureMinimizer
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.CausalFermion

open MeasureTheory
open scoped BigOperators

variable {n d : ℕ}

local notation "Coord" => (Fin d × Fin d) × Bool

local instance finiteCFSOperatorSecondCountableMeasurePairMoment :
    SecondCountableTopology (FiniteCFSOperator n d) := by
  change SecondCountableTopology
    {A : Matrix (Fin d) (Fin d) ℂ // admissibleOperator n A}
  exact TopologicalSpace.Subtype.secondCountableTopology
    {A : Matrix (Fin d) (Fin d) ℂ | admissibleOperator n A}

private theorem integrable_continuous_of_compact_measure_support
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : IsCompact μ.support) (f : X → ℝ) (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := hμ.bddAbove_image
    (_root_.continuous_abs.comp hf).continuousOn
  let C₀ := max C (0 : ℝ)
  have hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C₀ := by
    filter_upwards [Measure.support_mem_ae] with x hx
    rw [Real.norm_eq_abs]
    exact (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  exact (integrable_const C₀).mono' hf.aestronglyMeasurable hbound

/-- Coordinate dot product used in the realification of a finite CFS operator. -/
def finiteCFSCoordinateDot (A B : FiniteCFSOperator n d) : ℝ :=
  ∑ k : Coord, finiteCFSOperatorRealCoordinates A k *
    finiteCFSOperatorRealCoordinates B k

/-- Pair spectral majorant in the realified coordinate estimate. -/
def finiteCFSPairWeightSq (A B : FiniteCFSOperator n d) : ℝ :=
  (finiteCFSOperatorPairSpectralWeight A B) ^ 2

private theorem continuous_finiteCFSOperatorRealCoordinates_at
    (k : Coord) :
    Continuous (fun A : FiniteCFSOperator n d =>
      finiteCFSOperatorRealCoordinates A k) := by
  rcases k with ⟨⟨i, j⟩, b⟩
  have hrow : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ => M i) :=
    continuous_apply i
  have hmatrix : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) :=
    (continuous_apply j).comp hrow
  have hentry : Continuous (fun A : FiniteCFSOperator n d => A.1 i j) :=
    hmatrix.comp continuous_subtype_val
  cases b
  · change Continuous (fun A : FiniteCFSOperator n d => (A.1 i j).re)
    exact Complex.continuous_re.comp hentry
  · change Continuous (fun A : FiniteCFSOperator n d => (A.1 i j).im)
    exact Complex.continuous_im.comp hentry

private theorem continuous_finiteCFSCoordinateDot :
    Continuous (fun z : FiniteCFSOperator n d × FiniteCFSOperator n d =>
      finiteCFSCoordinateDot z.1 z.2) := by
  unfold finiteCFSCoordinateDot
  exact continuous_finsetSum _ fun k hk =>
    (continuous_finiteCFSOperatorRealCoordinates_at k).comp continuous_fst |>.mul
      ((continuous_finiteCFSOperatorRealCoordinates_at k).comp continuous_snd)

private theorem continuous_finiteCFSPairWeightSq (hn : 0 < n) :
    Continuous (fun z : FiniteCFSOperator n d × FiniteCFSOperator n d =>
      finiteCFSPairWeightSq z.1 z.2) := by
  exact continuous_finiteCFSOperatorPairSpectralWeight_sq hn

/-- Measure-level pair-moment coercivity. Coordinate-product integrability makes
every Gram entry a Bochner integral; strong measurability of the coordinate-dot
square permits domination by the integrable pair weight. The pointwise
comparison is the production theorem
`finiteCFSOperatorCoordinateDot_sq_le_pairSpectralWeight_sq`.

The ordered matrix product in the pair weight remains `A.1 * B.1`. -/
theorem measure_realified_frobenius_moment_sq_le_pair_spectral_moment
    (μ : Measure (FiniteCFSOperator n d)) [SFinite μ]
    (hcoord : ∀ k l : Coord,
      Integrable (fun A : FiniteCFSOperator n d =>
        finiteCFSOperatorRealCoordinates A k *
          finiteCFSOperatorRealCoordinates A l) μ)
    (hpair : Integrable
      (fun z : FiniteCFSOperator n d × FiniteCFSOperator n d =>
        finiteCFSPairWeightSq z.1 z.2) (μ.prod μ))
    (hdot_meas : AEStronglyMeasurable
      (fun z : FiniteCFSOperator n d × FiniteCFSOperator n d =>
        (finiteCFSCoordinateDot z.1 z.2) ^ 2) (μ.prod μ)) :
    (∫ A, finiteCFSOperatorRealifiedFrobeniusSq A ∂μ) ^ 2 ≤
      2 * (d : ℝ) ^ 2 *
        (∫ A, ∫ B, finiteCFSPairWeightSq A B ∂μ ∂μ) := by
  classical
  let K := Coord
  let coord : FiniteCFSOperator n d → K → ℝ :=
    finiteCFSOperatorRealCoordinates
  let gram (k l : K) : ℝ := ∫ A, coord A k * coord A l ∂μ
  let pairSq := fun z : FiniteCFSOperator n d × FiniteCFSOperator n d =>
    finiteCFSPairWeightSq z.1 z.2
  let dotSq := fun z : FiniteCFSOperator n d × FiniteCFSOperator n d =>
    (finiteCFSCoordinateDot z.1 z.2) ^ 2
  have hdot_int : Integrable dotSq (μ.prod μ) := by
    apply hpair.mono' hdot_meas
    filter_upwards with z
    have h := finiteCFSOperatorCoordinateDot_sq_le_pairSpectralWeight_sq z.1 z.2
    change ‖(finiteCFSCoordinateDot z.1 z.2) ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact h
  have hdot_integral :
      (∫ z, dotSq z ∂μ.prod μ) =
        ∑ k : K, ∑ l : K, (gram k l) ^ 2 := by
    rw [show dotSq = fun z =>
      ∑ k : K, ∑ l : K,
        (coord z.1 k * coord z.2 k) * (coord z.1 l * coord z.2 l) by
      funext z
      change (∑ k : K, coord z.1 k * coord z.2 k) ^ 2 = _
      rw [pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum]]
    have hterm (k l : K) :
        Integrable (fun z : FiniteCFSOperator n d × FiniteCFSOperator n d =>
          (coord z.1 k * coord z.2 k) * (coord z.1 l * coord z.2 l))
          (μ.prod μ) := by
      have h := (hcoord k l).mul_prod (hcoord k l)
      have heq :
          (fun z : FiniteCFSOperator n d × FiniteCFSOperator n d =>
            (coord z.1 k * coord z.2 k) * (coord z.1 l * coord z.2 l)) =
          fun z => (coord z.1 k * coord z.1 l) *
            (coord z.2 k * coord z.2 l) := by
        funext z
        ring
      rw [heq]
      exact h
    have hinner (k : K) :
        Integrable (fun z : FiniteCFSOperator n d × FiniteCFSOperator n d =>
          ∑ l : K,
            (coord z.1 k * coord z.2 k) * (coord z.1 l * coord z.2 l))
          (μ.prod μ) :=
      integrable_finsetSum Finset.univ (fun l hl => hterm k l)
    rw [integral_finsetSum Finset.univ (fun k hk => hinner k)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [integral_finsetSum Finset.univ (fun l hl => hterm k l)]
    apply Finset.sum_congr rfl
    intro l hl
    calc
      (∫ z : FiniteCFSOperator n d × FiniteCFSOperator n d,
          (coord z.1 k * coord z.2 k) * (coord z.1 l * coord z.2 l) ∂μ.prod μ) =
          ∫ z, (coord z.1 k * coord z.1 l) *
            (coord z.2 k * coord z.2 l) ∂μ.prod μ := by
              apply integral_congr_ae
              filter_upwards with z
              ring
      _ = (∫ A, coord A k * coord A l ∂μ) *
          ∫ A, coord A k * coord A l ∂μ :=
            integral_prod_mul (fun A => coord A k * coord A l)
              (fun A => coord A k * coord A l)
      _ = (gram k l) ^ 2 := by simp [gram, pow_two]
  have hpair_iterated :
      (∫ A, ∫ B, pairSq (A, B) ∂μ ∂μ) =
        ∫ z, pairSq z ∂μ.prod μ := by
    symm
    exact integral_prod pairSq hpair
  have hdom :
      ∫ z, dotSq z ∂μ.prod μ ≤ ∫ z, pairSq z ∂μ.prod μ := by
    apply integral_mono hdot_int hpair
    intro z
    exact finiteCFSOperatorCoordinateDot_sq_le_pairSpectralWeight_sq z.1 z.2
  have hsum_diag_sq_le :
      (∑ k : K, gram k k) ^ 2 ≤
        (Fintype.card K : ℝ) * (∑ k : K, (gram k k) ^ 2) := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun k : K => gram k k)
  have hdiag_le_full :
      (∑ k : K, (gram k k) ^ 2) ≤ ∑ k : K, ∑ l : K, (gram k l) ^ 2 := by
    apply Finset.sum_le_sum
    intro k hk
    exact Finset.single_le_sum (fun l hl => sq_nonneg (gram k l)) (Finset.mem_univ _)
  have hmoment_eq :
      (∫ A, finiteCFSOperatorRealifiedFrobeniusSq A ∂μ) =
        ∑ k : K, gram k k := by
    unfold finiteCFSOperatorRealifiedFrobeniusSq
    rw [integral_finsetSum Finset.univ (fun k hk => by
      simpa [coord, pow_two] using hcoord k k)]
    apply Finset.sum_congr rfl
    intro k hk
    simp [gram, coord, pow_two]
  have hcard : (Fintype.card K : ℝ) = 2 * (d : ℝ) ^ 2 := by
    simp [K, Fintype.card_prod, Fintype.card_fin, pow_two]
    ring
  rw [hmoment_eq]
  calc
    (∑ k : K, gram k k) ^ 2 ≤
        (Fintype.card K : ℝ) * ∑ k : K, (gram k k) ^ 2 := hsum_diag_sq_le
    _ ≤ (Fintype.card K : ℝ) * ∑ k : K, ∑ l : K, (gram k l) ^ 2 :=
      mul_le_mul_of_nonneg_left hdiag_le_full (Nat.cast_nonneg _)
    _ = (Fintype.card K : ℝ) * ∫ z, dotSq z ∂μ.prod μ := by rw [← hdot_integral]
    _ ≤ (Fintype.card K : ℝ) * ∫ z, pairSq z ∂μ.prod μ :=
      mul_le_mul_of_nonneg_left hdom (Nat.cast_nonneg _)
    _ = 2 * (d : ℝ) ^ 2 *
        (∫ A, ∫ B, finiteCFSPairWeightSq A B ∂μ ∂μ) := by
      rw [hcard, ← hpair_iterated]

/-- A finite nonnegative CFS measure action at `κ = 1` makes the squared pair
spectral weight Bochner-integrable. The exact action identity expresses that
weight as the `κ = 1` kernel minus the nonnegative `κ = 0` kernel. -/
theorem finiteCFSMeasureAction_finite_implies_pairWeightSq_integrable
    (μ : Measure (FiniteCFSOperator n d)) [SFinite μ]
    (hfinite : finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
      μ μ ≠ ⊤)
    (hn : 0 < n) :
    Integrable
      (fun z : FiniteCFSOperator n d × FiniteCFSOperator n d =>
        finiteCFSPairWeightSq z.1 z.2) (μ.prod μ) := by
  have hmeas : AEMeasurable
      (finiteAdmissibleActionKernelENN (n := n) (d := d) 1) (μ.prod μ) :=
    (measurable_finiteAdmissibleActionKernelENN (n := n) (d := d) 1).aemeasurable
  have hfinite' :
      (∫⁻ z, finiteAdmissibleActionKernelENN (n := n) (d := d) 1 z ∂μ.prod μ) ≠ ⊤ := by
    change finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num) μ μ ≠ ⊤
    exact hfinite
  have hkernelENN : Integrable
      (fun z : FiniteCFSOperator n d × FiniteCFSOperator n d =>
        (finiteAdmissibleActionKernelENN (n := n) (d := d) 1 z).toReal) (μ.prod μ) :=
    integrable_toReal_of_lintegral_ne_top hmeas hfinite'
  have hkernel : Integrable
      (fun z : FiniteCFSOperator n d × FiniteCFSOperator n d =>
        finiteAdmissibleOperatorActionKernel (n := n) 1 z.1 z.2) (μ.prod μ) := by
    apply hkernelENN.congr
    filter_upwards with z
    rw [finiteAdmissibleActionKernelENN, ENNReal.toReal_ofReal]
    exact finiteAdmissibleOperatorActionKernel_nonneg 1 (by norm_num) z.1 z.2
  have hpair_nonneg : ∀ᵐ z ∂μ.prod μ,
      0 ≤ finiteCFSPairWeightSq z.1 z.2 :=
    Filter.Eventually.of_forall fun z => sq_nonneg _
  have hpair_le : ∀ᵐ z ∂μ.prod μ,
      finiteCFSPairWeightSq z.1 z.2 ≤
        finiteAdmissibleOperatorActionKernel (n := n) 1 z.1 z.2 := by
    filter_upwards with z
    rw [finiteCFSPairWeightSq,
      finiteCFSOperatorPairSpectralWeight_sq_eq_kappa_action_difference hn]
    have hzero := finiteAdmissibleOperatorActionKernel_nonneg 0 (by norm_num) z.1 z.2
    linarith
  exact hkernel.mono_nonneg
    (continuous_finiteCFSPairWeightSq hn).aestronglyMeasurable
    hpair_nonneg hpair_le

/-- Compact support supplies all mixed real-coordinate moments and the pair
spectral second-moment integrability needed by the measure-level inequality.
The positive-spin hypothesis is used only for continuity of the squared
pair-spectral weight. -/
theorem measure_realified_frobenius_moment_sq_le_pair_spectral_moment_of_compact_support
    (μ : ProbabilityMeasure (FiniteCFSOperator n d))
    (hμ : IsCompact ((μ : Measure (FiniteCFSOperator n d)).support))
    (hn : 0 < n) :
    (∫ A, finiteCFSOperatorRealifiedFrobeniusSq A
      ∂(μ : Measure (FiniteCFSOperator n d))) ^ 2 ≤
      2 * (d : ℝ) ^ 2 *
        (∫ A, ∫ B, finiteCFSPairWeightSq A B
          ∂(μ : Measure (FiniteCFSOperator n d))
          ∂(μ : Measure (FiniteCFSOperator n d))) := by
  let μm : Measure (FiniteCFSOperator n d) := μ
  have hcoord : ∀ k l : Coord,
      Integrable (fun A : FiniteCFSOperator n d =>
        finiteCFSOperatorRealCoordinates A k *
          finiteCFSOperatorRealCoordinates A l) μm := by
    intro k l
    apply integrable_continuous_of_compact_measure_support hμ
    exact (continuous_finiteCFSOperatorRealCoordinates_at k).mul
      (continuous_finiteCFSOperatorRealCoordinates_at l)
  have hKcompact : IsCompact (μm.support ×ˢ μm.support) := hμ.prod hμ
  have hKclosed : IsClosed (μm.support ×ˢ μm.support) :=
    Measure.isClosed_support.prod Measure.isClosed_support
  have hKmeas : MeasurableSet (μm.support ×ˢ μm.support) := hKclosed.measurableSet
  have hprodAE : ∀ᵐ z ∂μm.prod μm, z ∈ μm.support ×ˢ μm.support := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem hKmeas]
    filter_upwards [Measure.support_mem_ae] with A hA
    filter_upwards [Measure.support_mem_ae] with B hB
    exact ⟨hA, hB⟩
  have hprodSupport : (μm.prod μm).support ⊆ μm.support ×ˢ μm.support :=
    Measure.support_subset_of_isClosed hKclosed hprodAE
  have hprodSupportCompact : IsCompact (μm.prod μm).support :=
    IsCompact.of_isClosed_subset hKcompact Measure.isClosed_support hprodSupport
  have hpair : Integrable
      (fun z : FiniteCFSOperator n d × FiniteCFSOperator n d =>
        finiteCFSPairWeightSq z.1 z.2) (μm.prod μm) :=
    integrable_continuous_of_compact_measure_support hprodSupportCompact _
      (continuous_finiteCFSPairWeightSq hn)
  have hdot_meas : AEStronglyMeasurable
      (fun z : FiniteCFSOperator n d × FiniteCFSOperator n d =>
        (finiteCFSCoordinateDot z.1 z.2) ^ 2) (μm.prod μm) :=
    ((continuous_finiteCFSCoordinateDot.pow 2).aestronglyMeasurable)
  exact measure_realified_frobenius_moment_sq_le_pair_spectral_moment μm
    hcoord hpair hdot_meas

end InfoGeometry.CausalFermion

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteMeasurePairMomentCoercivity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.CausalFermion

open MeasureTheory
open scoped BigOperators

variable {n d : ℕ}

local notation "Coord" => (Fin d × Fin d) × Bool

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

private theorem continuous_finiteCFSCoordinateDot_local :
    Continuous (fun z : FiniteCFSOperator n d × FiniteCFSOperator n d =>
      finiteCFSCoordinateDot z.1 z.2) := by
  unfold finiteCFSCoordinateDot
  exact continuous_finsetSum _ fun k hk =>
    (continuous_finiteCFSOperatorRealCoordinates_at k).comp continuous_fst |>.mul
      ((continuous_finiteCFSOperatorRealCoordinates_at k).comp continuous_snd)

/-- The squared pair-spectral moment is bounded by the real value of the
extended κ=1 action. The κ=0 kernel is nonnegative, so the pair square is
pointwise bounded by the κ=1 kernel. -/
theorem finiteCFSMeasureAction_pairMoment_le_toReal
    (μ : Measure (FiniteCFSOperator n d)) [SFinite μ]
    (hfinite : finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
      μ μ ≠ ⊤)
    (hn : 0 < n) :
    (∫ z, finiteCFSPairWeightSq z.1 z.2 ∂μ.prod μ) ≤
      (finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num) μ μ).toReal := by
  let pairSq := fun z : FiniteCFSOperator n d × FiniteCFSOperator n d =>
    finiteCFSPairWeightSq z.1 z.2
  let kernelENN := finiteAdmissibleActionKernelENN (n := n) (d := d) 1
  have hpair : Integrable pairSq (μ.prod μ) :=
    finiteCFSMeasureAction_finite_implies_pairWeightSq_integrable μ hfinite hn
  have hmeas : AEMeasurable kernelENN (μ.prod μ) :=
    (measurable_finiteAdmissibleActionKernelENN (n := n) (d := d) 1).aemeasurable
  have hfinite' : (∫⁻ z, kernelENN z ∂μ.prod μ) ≠ ⊤ := by
    change finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num) μ μ ≠ ⊤
    exact hfinite
  have hkernelENN : Integrable (fun z => (kernelENN z).toReal) (μ.prod μ) :=
    integrable_toReal_of_lintegral_ne_top hmeas hfinite'
  have hkernel : Integrable
      (fun z : FiniteCFSOperator n d × FiniteCFSOperator n d =>
        finiteAdmissibleOperatorActionKernel (n := n) 1 z.1 z.2) (μ.prod μ) := by
    apply hkernelENN.congr
    filter_upwards with z
    change (finiteAdmissibleActionKernelENN (n := n) (d := d) 1 z).toReal = _
    rw [finiteAdmissibleActionKernelENN, ENNReal.toReal_ofReal]
    exact finiteAdmissibleOperatorActionKernel_nonneg 1 (by norm_num) z.1 z.2
  have hle : ∀ z : FiniteCFSOperator n d × FiniteCFSOperator n d,
      pairSq z ≤ finiteAdmissibleOperatorActionKernel (n := n) 1 z.1 z.2 := by
    intro z
    change (finiteCFSOperatorPairSpectralWeight z.1 z.2) ^ 2 ≤ _
    rw [finiteCFSOperatorPairSpectralWeight_sq_eq_kappa_action_difference hn]
    have hzero := finiteAdmissibleOperatorActionKernel_nonneg 0 (by norm_num)
      z.1 z.2
    linarith
  have hintegral_le : ∫ z, pairSq z ∂μ.prod μ ≤
      ∫ z, finiteAdmissibleOperatorActionKernel (n := n) 1 z.1 z.2 ∂μ.prod μ :=
    integral_mono hpair hkernel hle
  have hae : ∀ᵐ z ∂μ.prod μ, kernelENN z < ⊤ := ae_lt_top' hmeas hfinite'
  have haction_eq :
      (∫ z, finiteAdmissibleOperatorActionKernel (n := n) 1 z.1 z.2 ∂μ.prod μ) =
        (finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num) μ μ).toReal := by
    have hkernelEq : ∀ z : FiniteCFSOperator n d × FiniteCFSOperator n d,
        finiteAdmissibleOperatorActionKernel (n := n) 1 z.1 z.2 =
          (kernelENN z).toReal := by
      intro z
      change finiteAdmissibleOperatorActionKernel (n := n) 1 z.1 z.2 =
        (finiteAdmissibleActionKernelENN (n := n) (d := d) 1 z).toReal
      rw [finiteAdmissibleActionKernelENN, ENNReal.toReal_ofReal]
      exact finiteAdmissibleOperatorActionKernel_nonneg 1 (by norm_num) z.1 z.2
    calc
      (∫ z, finiteAdmissibleOperatorActionKernel (n := n) 1 z.1 z.2 ∂μ.prod μ) =
          ∫ z, (kernelENN z).toReal ∂μ.prod μ :=
        integral_congr_ae (Filter.Eventually.of_forall hkernelEq)
      _ = (∫⁻ z, kernelENN z ∂μ.prod μ).toReal := integral_toReal hmeas hae
      _ = (finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num) μ μ).toReal := rfl
  exact hintegral_le.trans_eq haction_eq

private theorem finiteCFSOperatorRealifiedFrobeniusSq_integrable_coord_product
    (μ : Measure (FiniteCFSOperator n d))
    (hfi : Integrable finiteCFSOperatorRealifiedFrobeniusSq μ)
    (k l : Coord) :
    Integrable (fun A => finiteCFSOperatorRealCoordinates A k *
      finiteCFSOperatorRealCoordinates A l) μ := by
  have hbound : ∀ᵐ A ∂μ,
      ‖finiteCFSOperatorRealCoordinates A k *
        finiteCFSOperatorRealCoordinates A l‖ ≤
        finiteCFSOperatorRealifiedFrobeniusSq A := by
    filter_upwards with A
    have hk :
        (finiteCFSOperatorRealCoordinates A k) ^ 2 ≤
          finiteCFSOperatorRealifiedFrobeniusSq A := by
      unfold finiteCFSOperatorRealifiedFrobeniusSq
      exact Finset.single_le_sum (fun j _ => sq_nonneg
        (finiteCFSOperatorRealCoordinates A j)) (Finset.mem_univ k)
    have hl :
        (finiteCFSOperatorRealCoordinates A l) ^ 2 ≤
          finiteCFSOperatorRealifiedFrobeniusSq A := by
      unfold finiteCFSOperatorRealifiedFrobeniusSq
      exact Finset.single_le_sum (fun j _ => sq_nonneg
        (finiteCFSOperatorRealCoordinates A j)) (Finset.mem_univ l)
    rw [Real.norm_eq_abs, abs_mul]
    have hk' : |finiteCFSOperatorRealCoordinates A k| ^ 2 ≤
        finiteCFSOperatorRealifiedFrobeniusSq A := by
      simpa only [sq_abs] using hk
    have hl' : |finiteCFSOperatorRealCoordinates A l| ^ 2 ≤
        finiteCFSOperatorRealifiedFrobeniusSq A := by
      simpa only [sq_abs] using hl
    nlinarith [sq_nonneg
      (|finiteCFSOperatorRealCoordinates A k| -
        |finiteCFSOperatorRealCoordinates A l|)]
  exact hfi.mono'
    (((continuous_finiteCFSOperatorRealCoordinates_at k).mul
      (continuous_finiteCFSOperatorRealCoordinates_at l)).aestronglyMeasurable)
    hbound

private theorem continuous_finiteCFSOperatorRealifiedFrobeniusSq :
    Continuous (finiteCFSOperatorRealifiedFrobeniusSq (n := n) (d := d)) := by
  unfold finiteCFSOperatorRealifiedFrobeniusSq
  exact continuous_finsetSum _ fun k _ =>
    (continuous_finiteCFSOperatorRealCoordinates_at k).pow 2

/-- Finite action controls the realified second moment without a compact-support
assumption. The proof first restricts to bounded Frobenius sublevel sets, applies
the pair-moment estimate there, and uses monotone convergence to remove the
truncation. This is a finite-dimensional full-subtype moment theorem; it does
not assert compactness or minimizer existence for the admissible carrier. -/
theorem finiteCFSMeasureAction_finite_implies_realifiedFrobenius_integrable
    (μ : ProbabilityMeasure (FiniteCFSOperator n d))
    (hfinite : finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
      (μ : Measure (FiniteCFSOperator n d))
      (μ : Measure (FiniteCFSOperator n d)) ≠ ⊤)
    (hn : 0 < n) :
    Integrable finiteCFSOperatorRealifiedFrobeniusSq
      (μ : Measure (FiniteCFSOperator n d)) := by
  classical
  let μm : Measure (FiniteCFSOperator n d) := μ
  let f : FiniteCFSOperator n d → ℝ := finiteCFSOperatorRealifiedFrobeniusSq
  let pairSq := fun z : FiniteCFSOperator n d × FiniteCFSOperator n d =>
    finiteCFSPairWeightSq z.1 z.2
  have hfcont : Continuous f := continuous_finiteCFSOperatorRealifiedFrobeniusSq
  have hfmeas : AEStronglyMeasurable f μm := hfcont.aestronglyMeasurable
  have hfnonneg : ∀ A, 0 ≤ f A := finiteCFSOperatorRealifiedFrobeniusSq_nonneg
  have hpair : Integrable pairSq (μm.prod μm) := by
    exact finiteCFSMeasureAction_finite_implies_pairWeightSq_integrable
      μm hfinite hn
  let M : ℝ := ∫ z, pairSq z ∂μm.prod μm
  have hMnonneg : 0 ≤ M := by
    dsimp [M]
    exact integral_nonneg_of_ae
      (Filter.Eventually.of_forall fun z => sq_nonneg _)
  let C : ℝ := 1 + (2 * (d : ℝ) ^ 2) * M
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  have hCfinite : ENNReal.ofReal C < ⊤ := ENNReal.ofReal_lt_top
  apply integrable_of_forall_fin_meas_le (C := ENNReal.ofReal C) hCfinite hfmeas
  intro s hs hμs
  let sets : ℕ → Set (FiniteCFSOperator n d) := fun N =>
    s ∩ {A | f A ≤ (N : ℝ)}
  have hsets_mono : Monotone sets := by
    intro N K hNK A hA
    change A ∈ s ∧ f A ≤ (N : ℝ) at hA
    refine ⟨hA.1, le_trans hA.2 ?_⟩
    exact_mod_cast hNK
  have hsets_union : (⋃ N, sets N) = s := by
    ext A
    simp only [Set.mem_iUnion, sets, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨N, hN, _⟩
      exact hN
    · intro hAs
      obtain ⟨N, hN⟩ := exists_nat_gt (f A)
      exact ⟨N, hAs, le_of_lt hN⟩
  rw [← hsets_union]
  rw [setLIntegral_iUnion_of_directed _ (directed_of_isDirected_le hsets_mono)]
  apply iSup_le
  intro N
  let T := sets N
  let ν : Measure (FiniteCFSOperator n d) := μm.restrict T
  have hTmeas : MeasurableSet T := hs.inter <|
    measurableSet_le hfcont.measurable measurable_const
  have hcoord : ∀ k l : Coord,
      Integrable (fun A : FiniteCFSOperator n d =>
        finiteCFSOperatorRealCoordinates A k *
          finiteCFSOperatorRealCoordinates A l) ν := by
    intro k l
    have hbound : ∀ᵐ A ∂ν,
        ‖finiteCFSOperatorRealCoordinates A k *
          finiteCFSOperatorRealCoordinates A l‖ ≤ (N : ℝ) := by
      filter_upwards [ae_restrict_mem hTmeas] with A hA
      have hk :
          (finiteCFSOperatorRealCoordinates A k) ^ 2 ≤ f A := by
        unfold f finiteCFSOperatorRealifiedFrobeniusSq
        exact Finset.single_le_sum (fun j _ => sq_nonneg
          (finiteCFSOperatorRealCoordinates A j)) (Finset.mem_univ k)
      have hl :
          (finiteCFSOperatorRealCoordinates A l) ^ 2 ≤ f A := by
        unfold f finiteCFSOperatorRealifiedFrobeniusSq
        exact Finset.single_le_sum (fun j _ => sq_nonneg
          (finiteCFSOperatorRealCoordinates A j)) (Finset.mem_univ l)
      rw [Real.norm_eq_abs, abs_mul]
      have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
      have hAf : f A ≤ (N : ℝ) := hA.2
      have hk' : |finiteCFSOperatorRealCoordinates A k| ^ 2 ≤ (N : ℝ) := by
        simpa only [sq_abs] using le_trans hk hAf
      have hl' : |finiteCFSOperatorRealCoordinates A l| ^ 2 ≤ (N : ℝ) := by
        simpa only [sq_abs] using le_trans hl hAf
      nlinarith [sq_nonneg
        (|finiteCFSOperatorRealCoordinates A k| -
          |finiteCFSOperatorRealCoordinates A l|)]
    exact (integrable_const (N : ℝ)).mono'
      (((continuous_finiteCFSOperatorRealCoordinates_at k).mul
        (continuous_finiteCFSOperatorRealCoordinates_at l)).aestronglyMeasurable)
      hbound
  have hpairν : Integrable pairSq (ν.prod ν) := by
    have hprod : ν.prod ν = (μm.prod μm).restrict (T ×ˢ T) := by
      simp [ν, Measure.prod_restrict]
    rw [hprod]
    exact hpair.restrict
  have hdotmeas : AEStronglyMeasurable
      (fun z : FiniteCFSOperator n d × FiniteCFSOperator n d =>
        (finiteCFSCoordinateDot z.1 z.2) ^ 2) (ν.prod ν) :=
    (continuous_finiteCFSCoordinateDot_local.comp continuous_id |>.pow 2).aestronglyMeasurable
  have hmoment := measure_realified_frobenius_moment_sq_le_pair_spectral_moment
    ν hcoord hpairν hdotmeas
  have hprod_le : ν.prod ν ≤ μm.prod μm := by
    rw [show ν.prod ν = (μm.prod μm).restrict (T ×ˢ T) by
      simp [ν, Measure.prod_restrict]]
    exact Measure.restrict_le_self
  have hpairν_nonneg : ∀ᵐ z ∂ν.prod ν, 0 ≤ pairSq z :=
    Filter.Eventually.of_forall fun z => sq_nonneg _
  have hpair_integral_le :
      (∫ z, pairSq z ∂ν.prod ν) ≤ M := by
    dsimp [M]
    exact integral_mono_measure hprod_le
      (Filter.Eventually.of_forall fun z => sq_nonneg _) hpair
  have hiter :
      (∫ A, ∫ B, pairSq (A, B) ∂ν ∂ν) = ∫ z, pairSq z ∂ν.prod ν := by
    symm
    exact integral_prod pairSq hpairν
  have hmoment' : (∫ A, f A ∂ν) ^ 2 ≤
      (2 * (d : ℝ) ^ 2) * M := by
    rw [hiter] at hmoment
    calc
      (∫ A, f A ∂ν) ^ 2 ≤
          2 * (d : ℝ) ^ 2 * ∫ z, pairSq z ∂ν.prod ν := hmoment
      _ ≤ 2 * (d : ℝ) ^ 2 * M := by
        exact mul_le_mul_of_nonneg_left hpair_integral_le (by positivity)
  have hfnnν : 0 ≤ᵐ[ν] f := Filter.Eventually.of_forall hfnonneg
  have hfintegrableν : Integrable f ν := by
    apply integrable_finsetSum Finset.univ
    intro k hk
    simpa [f, finiteCFSOperatorRealifiedFrobeniusSq, pow_two] using hcoord k k
  have hmean_nonneg : 0 ≤ ∫ A, f A ∂ν := integral_nonneg_of_ae hfnnν
  have hmean_le : (∫ A, f A ∂ν) ≤ C := by
    dsimp [C]
    nlinarith [hMnonneg, hmoment']
  have hset_integral :
      ENNReal.ofReal (∫ A, f A ∂ν) =
        ∫⁻ A, ENNReal.ofReal (f A) ∂ν :=
    ofReal_integral_eq_lintegral_ofReal hfintegrableν hfnnν
  have hnorm_eq : ∀ A, ‖f A‖ₑ = ENNReal.ofReal (f A) := by
    intro A
    exact Real.enorm_of_nonneg (hfnonneg A)
  calc
    (∫⁻ x in T, ‖f x‖ₑ ∂μm) = ∫⁻ A, ‖f A‖ₑ ∂ν := rfl
    _ = ∫⁻ A, ENNReal.ofReal (f A) ∂ν :=
      lintegral_congr_ae (Filter.Eventually.of_forall hnorm_eq)
  rw [← hset_integral]
  exact ENNReal.ofReal_le_ofReal hmean_le

/-- Quantitative coercivity on the full finite admissible subtype: the square
of the integrated realified Frobenius second moment is bounded by the κ=1
measure action, with the explicit dimension factor. -/
theorem finiteCFSMeasureAction_realifiedFrobenius_moment_sq_le_toReal
    (μ : ProbabilityMeasure (FiniteCFSOperator n d))
    (hfinite : finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
      (μ : Measure (FiniteCFSOperator n d))
      (μ : Measure (FiniteCFSOperator n d)) ≠ ⊤)
    (hn : 0 < n) :
    (∫ A, finiteCFSOperatorRealifiedFrobeniusSq A
      ∂(μ : Measure (FiniteCFSOperator n d))) ^ 2 ≤
      2 * (d : ℝ) ^ 2 *
        (finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
          (μ : Measure (FiniteCFSOperator n d))
          (μ : Measure (FiniteCFSOperator n d))).toReal := by
  let μm : Measure (FiniteCFSOperator n d) := μ
  have hfi := finiteCFSMeasureAction_finite_implies_realifiedFrobenius_integrable
    μ hfinite hn
  have hcoord : ∀ k l : Coord,
      Integrable (fun A : FiniteCFSOperator n d =>
        finiteCFSOperatorRealCoordinates A k *
          finiteCFSOperatorRealCoordinates A l) μm := by
    intro k l
    exact finiteCFSOperatorRealifiedFrobeniusSq_integrable_coord_product μm
      (by simpa [μm] using hfi) k l
  have hpair := finiteCFSMeasureAction_finite_implies_pairWeightSq_integrable
    μm (by simpa [μm] using hfinite) hn
  have hdotmeas : AEStronglyMeasurable
      (fun z : FiniteCFSOperator n d × FiniteCFSOperator n d =>
        (finiteCFSCoordinateDot z.1 z.2) ^ 2) (μm.prod μm) :=
    (continuous_finiteCFSCoordinateDot_local.pow 2).aestronglyMeasurable
  have hmoment := measure_realified_frobenius_moment_sq_le_pair_spectral_moment
    μm hcoord hpair hdotmeas
  have hpairAction := finiteCFSMeasureAction_pairMoment_le_toReal
    μm (by simpa [μm] using hfinite) hn
  have hiter :
      (∫ A, ∫ B, finiteCFSPairWeightSq A B ∂μm ∂μm) =
        ∫ z, finiteCFSPairWeightSq z.1 z.2 ∂μm.prod μm := by
    symm
    exact integral_prod _ hpair
  rw [hiter] at hmoment
  exact hmoment.trans (mul_le_mul_of_nonneg_left hpairAction (by positivity))

/-- Markov's inequality for the realified Frobenius-square tail. The right-hand
side is finite whenever the finite-action hypothesis holds, by the preceding
integrability theorem. This is a quantitative tail estimate; it does not by
itself assert tightness in the admissible subtype. -/
theorem finiteCFSMeasureAction_frobenius_tail_le
    (μ : ProbabilityMeasure (FiniteCFSOperator n d))
    (hfinite : finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
      (μ : Measure (FiniteCFSOperator n d))
      (μ : Measure (FiniteCFSOperator n d)) ≠ ⊤)
    (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    (μ : Measure (FiniteCFSOperator n d))
        {A | R ≤ finiteCFSOperatorRealifiedFrobeniusSq A} ≤
      ENNReal.ofReal
        ((∫ A, finiteCFSOperatorRealifiedFrobeniusSq A
          ∂(μ : Measure (FiniteCFSOperator n d))) / R) := by
  let μm : Measure (FiniteCFSOperator n d) := μ
  let f : FiniteCFSOperator n d → ℝ :=
    finiteCFSOperatorRealifiedFrobeniusSq
  have hfi : Integrable f μm := by
    exact finiteCFSMeasureAction_finite_implies_realifiedFrobenius_integrable
      μ hfinite hn
  have hfnn : 0 ≤ᵐ[μm] f := Filter.Eventually.of_forall fun A =>
    finiteCFSOperatorRealifiedFrobeniusSq_nonneg A
  have hscaled : Integrable (fun A => R⁻¹ * f A) μm := hfi.const_mul R⁻¹
  have hscaled_nonneg : 0 ≤ᵐ[μm] (fun A => R⁻¹ * f A) := by
    filter_upwards [hfnn] with A hA
    exact mul_nonneg (inv_nonneg.mpr hR.le) hA
  have htail : ∀ A, A ∈ {A | R ≤ f A} → 1 ≤ R⁻¹ * f A := by
    intro A hA
    rw [Set.mem_ofPred_eq] at hA
    have hdiv : 1 ≤ f A / R := (le_div_iff₀ hR).2 (by simpa using hA)
    simpa [div_eq_mul_inv, mul_comm] using hdiv
  have hmarkov := hscaled.measure_le_integral hscaled_nonneg htail
  have hintegral :
      (∫ A, R⁻¹ * f A ∂μm) =
        (∫ A, f A ∂μm) / R := by
    rw [integral_const_mul]
    simp [div_eq_mul_inv, mul_comm]
  simpa [μm, f, hintegral] using hmarkov

/-- The Markov tail estimate with its first moment bounded directly by the
finite κ=1 action. The square-root dependence follows from the preceding
second-moment coercivity theorem. -/
theorem finiteCFSMeasureAction_frobenius_tail_le_sqrt_action
    (μ : ProbabilityMeasure (FiniteCFSOperator n d))
    (hfinite : finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
      (μ : Measure (FiniteCFSOperator n d))
      (μ : Measure (FiniteCFSOperator n d)) ≠ ⊤)
    (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    (μ : Measure (FiniteCFSOperator n d))
        {A | R ≤ finiteCFSOperatorRealifiedFrobeniusSq A} ≤
      ENNReal.ofReal
        (Real.sqrt (2 * (d : ℝ) ^ 2 *
          (finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
            (μ : Measure (FiniteCFSOperator n d))
            (μ : Measure (FiniteCFSOperator n d))).toReal) / R) := by
  let μm : Measure (FiniteCFSOperator n d) := μ
  let f : FiniteCFSOperator n d → ℝ :=
    finiteCFSOperatorRealifiedFrobeniusSq
  let M : ℝ := ∫ A, f A ∂μm
  let Q : ℝ := 2 * (d : ℝ) ^ 2 *
    (finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
      μm μm).toReal
  have hmoment := finiteCFSMeasureAction_realifiedFrobenius_moment_sq_le_toReal
    μ hfinite hn
  have hMle : M ≤ Real.sqrt Q := by
    apply Real.le_sqrt_of_sq_le
    simpa [M, Q, μm, f] using hmoment
  have htail := finiteCFSMeasureAction_frobenius_tail_le μ hfinite hn hR
  have hdiv : M / R ≤ Real.sqrt Q / R :=
    div_le_div_of_nonneg_right hMle hR.le
  calc
    (μ : Measure (FiniteCFSOperator n d))
        {A | R ≤ finiteCFSOperatorRealifiedFrobeniusSq A} ≤
      ENNReal.ofReal (M / R) := by
        simpa [M, μm, f] using htail
    _ ≤ ENNReal.ofReal (Real.sqrt Q / R) := ENNReal.ofReal_le_ofReal hdiv
    _ = _ := by
      simp [Q, μm, div_eq_mul_inv]

end InfoGeometry.CausalFermion

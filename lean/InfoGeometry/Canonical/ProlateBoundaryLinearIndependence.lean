/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import InfoGeometry.Canonical.ProlateFourierAndBoundaryVectors

set_option autoImplicit false

/-!
# Unconditional 4-Dimensionality of `L0_analytic` on `L²(ℝ)`

Owner: `InfoGeometry.Canonical.ProlateBoundaryLinearIndependence`.
Reused owners:
* `InfoGeometry.Canonical.ProlateDifferentialOperator`
  (`potentialCoeff`, `principalCoeff`, `prolateSchwartz`, `prolateCore`, `prolateWMin`,
   `prolateWMax`, `betaPlusL2`, `betaMinusL2`, `betaPlusImageL2`, `betaMinusImageL2`)
* `InfoGeometry.Canonical.ProlateFourierAndBoundaryVectors`
  (`betaPlusHatL2`, `betaMinusHatL2`, `betaPlusWMinDom`, `betaPlusHatWMinDom`,
   `betaMinusWMinDom`, `betaMinusHatWMinDom`, `L0_analytic`, `reflectL2`, `lagrangeGreen_fourier`)

This module proves unconditionally (`L0_analytic_finrank`):
* `{[β₊], [β̂₊], [β₋], [β̂₋]}` is `ℂ`-linearly independent inside `BoundarySpace (prolateWMin lam)`;
* `Module.finrank ℂ (L0_analytic lam hl) = 4`.
-/

noncomputable section

namespace InfoGeometry.Canonical.ProlateBoundaryLinearIndependence

open MeasureTheory LinearPMap Filter FourierTransform SchwartzMap LineDeriv
open scoped Topology InnerProductSpace ComplexConjugate ContDiff Interval
open InfoGeometry.OperatorAlgebra.LinearPMapClosureAndPolar
open InfoGeometry.OperatorAlgebra.UnboundedLagrangeGreenBoundary
open InfoGeometry.Canonical.ProlateDifferentialOperator
open InfoGeometry.Canonical.ProlateFourierAndBoundaryVectors

local notation "𝓢" => SchwartzMap ℝ ℂ
local notation "L²" => Lp ℂ 2 (volume : Measure ℝ)

/-! ## 1. Integrability and `L²(ℝ)` membership of logarithmic dual modes -/

private theorem log_sq_le_bound {u M : ℝ} (hu0 : 0 < u) (huM : u ≤ M) :
    (Real.log u) ^ 2 ≤ M ^ 2 + 16 * u ^ (-(1 / 2 : ℝ)) := by
  by_cases hu1 : 1 ≤ u
  · have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hlog_le : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
    have hleM : Real.log u ≤ M := hlog_le.trans (by linarith [huM])
    have hsq : (Real.log u) ^ 2 ≤ M ^ 2 := by nlinarith
    have hrpow : 0 ≤ 16 * u ^ (-(1 / 2 : ℝ)) := by positivity
    linarith
  · have hu_lt : u < 1 := lt_of_not_ge hu1
    have hlog_neg : Real.log u ≤ 0 := (Real.log_nonpos_iff hu0.le).mpr hu_lt.le
    have hq_pos : 0 < u ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hu0 _
    have hrpow_log : Real.log (u ^ (-(1 / 4 : ℝ))) = -(1 / 4 : ℝ) * Real.log u :=
      Real.log_rpow hu0 _
    have hle : -(1 / 4 : ℝ) * Real.log u ≤ u ^ (-(1 / 4 : ℝ)) - 1 := by
      rw [← hrpow_log]
      exact Real.log_le_sub_one_of_pos hq_pos
    have hneg_le : -Real.log u ≤ 4 * u ^ (-(1 / 4 : ℝ)) := by linarith
    have hsq : (Real.log u) ^ 2 ≤ (4 * u ^ (-(1 / 4 : ℝ))) ^ 2 := by
      have h0 : 0 ≤ -Real.log u := by linarith
      nlinarith
    have hpow2 : (u ^ (-(1 / 4 : ℝ))) ^ 2 = u ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hu0.le]
      norm_num
    have h16 : (4 * u ^ (-(1 / 4 : ℝ))) ^ 2 = 16 * u ^ (-(1 / 2 : ℝ)) := by
      calc
        (4 * u ^ (-(1 / 4 : ℝ))) ^ 2 = 16 * (u ^ (-(1 / 4 : ℝ))) ^ 2 := by ring
        _ = 16 * u ^ (-(1 / 2 : ℝ)) := by rw [hpow2]
    rw [h16] at hsq
    have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
    linarith

private theorem intervalIntegrable_abs_sub_rpow_neg_half (a b c : ℝ) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => |x - c| ^ (-(1 / 2 : ℝ))) volume a b := by
  have hr : (-1 : ℝ) < -(1 / 2 : ℝ) := by norm_num
  have hint_pos : ∀ p q : ℝ, p ≤ q → c ≤ p →
      IntervalIntegrable (fun x : ℝ => |x - c| ^ (-(1 / 2 : ℝ))) volume p q := by
    intro p q hpq hcp
    have hbase : IntervalIntegrable (fun x : ℝ => (x - c) ^ (-(1 / 2 : ℝ))) volume p q := by
      simpa [sub_eq_add_neg] using
        (intervalIntegral.intervalIntegrable_rpow' (a := p - c) (b := q - c) hr).comp_sub_right c
    refine hbase.congr fun x hx => ?_
    rw [Set.uIoc_of_le hpq] at hx
    have hxc : 0 ≤ x - c := by linarith [hx.1]
    simp [abs_of_nonneg hxc]
  have hint_neg : ∀ p q : ℝ, p ≤ q → q ≤ c →
      IntervalIntegrable (fun x : ℝ => |x - c| ^ (-(1 / 2 : ℝ))) volume p q := by
    intro p q hpq hqc
    have hbase : IntervalIntegrable (fun x : ℝ => (c - x) ^ (-(1 / 2 : ℝ))) volume p q := by
      have h0 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume (c - p) (c - q) :=
        intervalIntegral.intervalIntegrable_rpow' hr
      simpa [sub_sub_cancel] using h0.comp_sub_left c
    refine hbase.congr fun x hx => ?_
    rw [Set.uIoc_of_le hpq] at hx
    have hcx : 0 ≤ c - x := by linarith [hx.2]
    rw [abs_sub_comm, abs_of_nonneg hcx]
  by_cases hca : c ≤ a
  · exact hint_pos a b hab hca
  · by_cases hbc : b ≤ c
    · exact hint_neg a b hab hbc
    · have hac : a ≤ c := le_of_not_ge hca
      have hcb : c ≤ b := le_of_not_ge hbc
      exact (hint_neg a c hac le_rfl).trans (hint_pos c b hcb le_rfl)

private theorem log_sq_intervalIntegrable (lam : ℝ) (hl : 0 < lam) :
    IntervalIntegrable (fun x : ℝ => (Real.log (lam ^ 2 - x ^ 2)) ^ 2)
      volume (-(2 * lam)) (2 * lam) := by
  have hab : -(2 * lam) ≤ 2 * lam := by linarith
  let bound : ℝ → ℝ := fun x =>
    (3 * lam ^ 2) ^ 2 + 16 * lam ^ (-(1 / 2 : ℝ)) *
      (|x - lam| ^ (-(1 / 2 : ℝ)) + |x + lam| ^ (-(1 / 2 : ℝ)))
  have hbound_int : IntervalIntegrable bound volume (-(2 * lam)) (2 * lam) := by
    have hconst : IntervalIntegrable (fun _ : ℝ => (3 * lam ^ 2) ^ 2) volume (-(2 * lam)) (2 * lam) :=
      intervalIntegrable_const
    have h1 := intervalIntegrable_abs_sub_rpow_neg_half (-(2 * lam)) (2 * lam) lam hab
    have h2 : IntervalIntegrable (fun x : ℝ => |x + lam| ^ (-(1 / 2 : ℝ)))
        volume (-(2 * lam)) (2 * lam) := by
      simpa [sub_neg_eq_add] using
        intervalIntegrable_abs_sub_rpow_neg_half (-(2 * lam)) (2 * lam) (-lam) hab
    exact hconst.add ((h1.add h2).const_mul _)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hbound_int ⊢
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (Real.log (lam ^ 2 - x ^ 2)) ^ 2)
      (volume.restrict (Set.Ioc (-(2 * lam)) (2 * lam))) := by
    have hcont : Continuous (fun x : ℝ => lam ^ 2 - x ^ 2) := by fun_prop
    exact ((Real.measurable_log.comp hcont.measurable).pow_const 2).aestronglyMeasurable
  refine hbound_int.mono' hmeas ?_
  have hae : ∀ᵐ x ∂volume.restrict (Set.Ioc (-(2 * lam)) (2 * lam)), x ≠ lam ∧ x ≠ -lam := by
    rw [ae_iff]
    refine measure_mono_null ?_ ((Set.Finite.measure_zero (by simp : ({lam, -lam} : Set ℝ).Finite)
      (volume.restrict (Set.Ioc (-(2 * lam)) (2 * lam)))))
    intro x hx
    simp only [Set.mem_ofPred_eq, not_and, not_not, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    by_cases h1 : x = lam
    · exact Or.inl h1
    · exact Or.inr (hx h1)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hae] with x hxI ⟨hx1, hx2⟩
  rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.log_abs (lam ^ 2 - x ^ 2)]
  have hu0 : 0 < |lam ^ 2 - x ^ 2| := by
    refine abs_pos.mpr ?_
    have hfac : lam ^ 2 - x ^ 2 = (lam - x) * (lam + x) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hx1)) (by intro h; apply hx2; linarith)
  have huM : |lam ^ 2 - x ^ 2| ≤ 3 * lam ^ 2 := by
    have hxlo : -(2 * lam) ≤ x := hxI.1.le
    have hxhi : x ≤ 2 * lam := hxI.2
    have hxsq : x ^ 2 ≤ 4 * lam ^ 2 := by nlinarith
    rw [abs_le]
    constructor <;> nlinarith
  have hsq_le := log_sq_le_bound hu0 huM
  have hrpow_le : |lam ^ 2 - x ^ 2| ^ (-(1 / 2 : ℝ)) ≤
      lam ^ (-(1 / 2 : ℝ)) * (|x - lam| ^ (-(1 / 2 : ℝ)) + |x + lam| ^ (-(1 / 2 : ℝ))) := by
    have hfac : |lam ^ 2 - x ^ 2| = |x - lam| * |x + lam| := by
      have h1 : lam ^ 2 - x ^ 2 = -(x - lam) * (x + lam) := by ring
      rw [h1, abs_mul, abs_neg]
    by_cases hnonneg : 0 ≤ x
    · have hxp : lam ≤ |x + lam| := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      have hxlam_pos : 0 < |x - lam| := abs_pos.mpr (sub_ne_zero.mpr hx1)
      have hprod : lam * |x - lam| ≤ |lam ^ 2 - x ^ 2| := by
        rw [hfac, mul_comm]
        exact mul_le_mul_of_nonneg_left hxp hxlam_pos.le
      have hanti : |lam ^ 2 - x ^ 2| ^ (-(1 / 2 : ℝ)) ≤ (lam * |x - lam|) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hl hxlam_pos) hprod (by norm_num)
      rw [Real.mul_rpow hl.le hxlam_pos.le] at hanti
      have hnonneg2 : 0 ≤ |x + lam| ^ (-(1 / 2 : ℝ)) := by positivity
      calc
        |lam ^ 2 - x ^ 2| ^ (-(1 / 2 : ℝ)) ≤ lam ^ (-(1 / 2 : ℝ)) * |x - lam| ^ (-(1 / 2 : ℝ)) := hanti
        _ ≤ lam ^ (-(1 / 2 : ℝ)) * (|x - lam| ^ (-(1 / 2 : ℝ)) + |x + lam| ^ (-(1 / 2 : ℝ))) := by
            gcongr; linarith
    · have hxn : x < 0 := lt_of_not_ge hnonneg
      have hxm : lam ≤ |x - lam| := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      have hxplam_pos : 0 < |x + lam| := abs_pos.mpr (by intro h; apply hx2; linarith)
      have hprod : lam * |x + lam| ≤ |lam ^ 2 - x ^ 2| := by
        rw [hfac]
        exact mul_le_mul_of_nonneg_right hxm hxplam_pos.le
      have hanti : |lam ^ 2 - x ^ 2| ^ (-(1 / 2 : ℝ)) ≤ (lam * |x + lam|) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hl hxplam_pos) hprod (by norm_num)
      rw [Real.mul_rpow hl.le hxplam_pos.le] at hanti
      have hnonneg1 : 0 ≤ |x - lam| ^ (-(1 / 2 : ℝ)) := by positivity
      calc
        |lam ^ 2 - x ^ 2| ^ (-(1 / 2 : ℝ)) ≤ lam ^ (-(1 / 2 : ℝ)) * |x + lam| ^ (-(1 / 2 : ℝ)) := hanti
        _ ≤ lam ^ (-(1 / 2 : ℝ)) * (|x - lam| ^ (-(1 / 2 : ℝ)) + |x + lam| ^ (-(1 / 2 : ℝ))) := by
            gcongr; linarith
  calc
    (Real.log |lam ^ 2 - x ^ 2|) ^ 2
      ≤ (3 * lam ^ 2) ^ 2 + 16 * |lam ^ 2 - x ^ 2| ^ (-(1 / 2 : ℝ)) := hsq_le
    _ ≤ (3 * lam ^ 2) ^ 2 + 16 * (lam ^ (-(1 / 2 : ℝ)) *
          (|x - lam| ^ (-(1 / 2 : ℝ)) + |x + lam| ^ (-(1 / 2 : ℝ)))) := by gcongr
    _ = bound x := by simp only [bound]; ring

private theorem memLp_indicator_log (lam : ℝ) (hl : 0 < lam) :
    MemLp ((Set.Icc (-(2 * lam)) (2 * lam)).indicator
      (fun x : ℝ => (Real.log (lam ^ 2 - x ^ 2) : ℂ))) 2 volume := by
  rw [memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (Real.log (lam ^ 2 - x ^ 2) : ℂ))
      (volume.restrict (Set.Icc (-(2 * lam)) (2 * lam))) :=
    (Complex.measurable_ofReal.comp (Real.measurable_log.comp (by fun_prop))).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
  have hab : -(2 * lam) ≤ 2 * lam := by linarith
  have hint := log_sq_intervalIntegrable lam hl
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab,
    ← integrableOn_Icc_iff_integrableOn_Ioc] at hint
  apply hint.congr_fun
  · intro x hx
    simp [Complex.norm_real, sq_abs]
  · exact measurableSet_Icc

private theorem memLp_indicator_continuous {a b : ℝ} (g : ℝ → ℂ)
    (hg : ContinuousOn g (Set.Icc a b)) :
    MemLp ((Set.Icc a b).indicator g) 2 volume := by
  rw [memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
  have hmeas : AEStronglyMeasurable g (volume.restrict (Set.Icc a b)) :=
    hg.aestronglyMeasurable (μ := volume) measurableSet_Icc
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
  exact (hg.norm.pow 2).integrableOn_compact isCompact_Icc

private theorem memLp_indicator_mul_log (lam : ℝ) (hl : 0 < lam) {w : ℝ → ℂ}
    (hw : ContinuousOn w (Set.Icc (-(2 * lam)) (2 * lam))) :
    MemLp ((Set.Icc (-(2 * lam)) (2 * lam)).indicator
      (fun x : ℝ => w x * (Real.log (lam ^ 2 - x ^ 2) : ℂ))) 2 volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  have hlog := (memLp_indicator_log lam hl).const_mul (M : ℂ)
  refine hlog.mono ?_ ?_
  · rw [aestronglyMeasurable_indicator_iff measurableSet_Icc]
    have hm1 : AEStronglyMeasurable w (volume.restrict (Set.Icc (-(2 * lam)) (2 * lam))) :=
      hw.aestronglyMeasurable measurableSet_Icc
    have hm2 : AEStronglyMeasurable (fun x : ℝ => (Real.log (lam ^ 2 - x ^ 2) : ℂ))
        (volume.restrict (Set.Icc (-(2 * lam)) (2 * lam))) :=
      (Complex.measurable_ofReal.comp (Real.measurable_log.comp (by fun_prop))).aestronglyMeasurable
    exact hm1.mul hm2
  · filter_upwards with x
    by_cases hx : x ∈ Set.Icc (-(2 * lam)) (2 * lam)
    · have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM x hx)
      simp only [Set.indicator_of_mem hx]
      calc
        ‖w x * (Real.log (lam ^ 2 - x ^ 2) : ℂ)‖ =
            ‖w x‖ * ‖(Real.log (lam ^ 2 - x ^ 2) : ℂ)‖ := norm_mul _ _
        _ ≤ M * ‖(Real.log (lam ^ 2 - x ^ 2) : ℂ)‖ :=
            mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)
        _ = ‖(M : ℂ) * (Real.log (lam ^ 2 - x ^ 2) : ℂ)‖ := by
            simp [Complex.norm_real, abs_of_nonneg hM0]
    · simp [Set.indicator_of_notMem hx]

private theorem intervalIntegrable_mul_continuous {a b : ℝ} {φ g : ℝ → ℂ}
    (hab : a ≤ b) (hφ : MemLp ((Set.Icc a b).indicator φ) 2 volume)
    (hg : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable (fun x => φ x * g x) volume a b := by
  have hφ_rest : MemLp φ 2 (volume.restrict (Set.Icc a b)) :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mp hφ
  have hφ_int : Integrable φ (volume.restrict (Set.Icc a b)) :=
    hφ_rest.integrable one_le_two
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hM0 : 0 ≤ M := by
    have hx₀ : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
    exact le_trans (norm_nonneg _) (hM a hx₀)
  have hdom : IntegrableOn (fun x => φ x * g x) (Set.Icc a b) volume := by
    refine (hφ_int.norm.const_mul M).mono'
      (hφ_rest.aestronglyMeasurable.mul (hg.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    calc
      ‖φ x * g x‖ = ‖φ x‖ * ‖g x‖ := norm_mul _ _
      _ ≤ ‖φ x‖ * M :=
        mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _)
      _ = M * ‖φ x‖ := by ring
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact hdom.mono_set Set.Ioc_subset_Icc_self

/-! ## 2. Dual logarithmic modes `y₊`, `y₋` and their `W_max` images -/

def yPlusCore (lam x : ℝ) : ℝ :=
  Real.log (lam ^ 2 - x ^ 2) - x ^ 2 / (3 * lam ^ 2) - Real.log (3 * lam ^ 2) + 4 / 3

def qPlusCore (lam x : ℝ) : ℝ :=
  -2 * x - 2 * x * (lam ^ 2 - x ^ 2) / (3 * lam ^ 2)

def qPlusDerivCore (lam x : ℝ) : ℝ :=
  -8 / 3 + 2 * x ^ 2 / lam ^ 2

def wyPlusCore (lam x : ℝ) : ℝ :=
  -qPlusDerivCore lam x + potentialCoeff lam x * yPlusCore lam x

def yMinusCore (lam x : ℝ) : ℝ :=
  x * yPlusCore lam x

def qMinusCore (lam x : ℝ) : ℝ :=
  (lam ^ 2 - x ^ 2) * yPlusCore lam x + x * qPlusCore lam x

def qMinusDerivCore (lam x : ℝ) : ℝ :=
  2 * qPlusCore lam x - 2 * x * yPlusCore lam x + x * qPlusDerivCore lam x

def wyMinusCore (lam x : ℝ) : ℝ :=
  -qMinusDerivCore lam x + potentialCoeff lam x * yMinusCore lam x

def yPlusFun (lam x : ℝ) : ℂ :=
  (Set.Icc (-(2 * lam)) (2 * lam)).indicator (fun t => (yPlusCore lam t : ℂ)) x

def wyPlusFun (lam x : ℝ) : ℂ :=
  (Set.Icc (-(2 * lam)) (2 * lam)).indicator (fun t => (wyPlusCore lam t : ℂ)) x

def yMinusFun (lam x : ℝ) : ℂ :=
  (Set.Icc (-(2 * lam)) (2 * lam)).indicator (fun t => (yMinusCore lam t : ℂ)) x

def wyMinusFun (lam x : ℝ) : ℂ :=
  (Set.Icc (-(2 * lam)) (2 * lam)).indicator (fun t => (wyMinusCore lam t : ℂ)) x

private theorem yPlusCore_poly_memLp (lam : ℝ) (hl : 0 < lam) {a : ℝ → ℂ}
    (ha : ContinuousOn a (Set.Icc (-(2 * lam)) (2 * lam)))
    {b : ℝ → ℂ} (hb : ContinuousOn b (Set.Icc (-(2 * lam)) (2 * lam))) :
    MemLp ((Set.Icc (-(2 * lam)) (2 * lam)).indicator
      (fun x : ℝ => a x * (Real.log (lam ^ 2 - x ^ 2) : ℂ) + b x)) 2 volume := by
  have h1 := memLp_indicator_mul_log lam hl ha
  have h2 := memLp_indicator_continuous b hb
  have hsum := h1.add h2
  refine hsum.ae_eq ?_
  filter_upwards with x
  by_cases hx : x ∈ Set.Icc (-(2 * lam)) (2 * lam)
  · rw [Pi.add_apply, Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
  · rw [Pi.add_apply, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx,
      Set.indicator_of_notMem hx, add_zero]

theorem yPlus_memLp (lam : ℝ) (hl : 0 < lam) : MemLp (yPlusFun lam) 2 volume := by
  refine (yPlusCore_poly_memLp lam hl (a := fun _ => 1) (b := fun x =>
      ((-(x ^ 2 / (3 * lam ^ 2)) - Real.log (3 * lam ^ 2) + 4 / 3 : ℝ) : ℂ))
      continuousOn_const (Continuous.continuousOn (by fun_prop))).ae_eq ?_
  filter_upwards with x
  by_cases hx : x ∈ Set.Icc (-(2 * lam)) (2 * lam)
  · rw [Set.indicator_of_mem hx, yPlusFun, Set.indicator_of_mem hx, yPlusCore]
    push_cast
    ring
  · rw [Set.indicator_of_notMem hx, yPlusFun, Set.indicator_of_notMem hx]

theorem wyPlus_memLp (lam : ℝ) (hl : 0 < lam) : MemLp (wyPlusFun lam) 2 volume := by
  refine (yPlusCore_poly_memLp lam hl
      (a := fun x => (potentialCoeff lam x : ℂ))
      (b := fun x => ((-qPlusDerivCore lam x + potentialCoeff lam x *
        (-(x ^ 2 / (3 * lam ^ 2)) - Real.log (3 * lam ^ 2) + 4 / 3) : ℝ) : ℂ))
      (Continuous.continuousOn (by unfold potentialCoeff; fun_prop))
      (Continuous.continuousOn (by unfold potentialCoeff qPlusDerivCore; fun_prop))).ae_eq ?_
  filter_upwards with x
  by_cases hx : x ∈ Set.Icc (-(2 * lam)) (2 * lam)
  · rw [Set.indicator_of_mem hx, wyPlusFun, Set.indicator_of_mem hx, wyPlusCore, yPlusCore]
    push_cast
    ring
  · rw [Set.indicator_of_notMem hx, wyPlusFun, Set.indicator_of_notMem hx]

theorem yMinus_memLp (lam : ℝ) (hl : 0 < lam) : MemLp (yMinusFun lam) 2 volume := by
  refine (yPlusCore_poly_memLp lam hl
      (a := fun x => (x : ℂ))
      (b := fun x => ((x * (-(x ^ 2 / (3 * lam ^ 2)) - Real.log (3 * lam ^ 2) + 4 / 3) : ℝ) : ℂ))
      (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop))).ae_eq ?_
  filter_upwards with x
  by_cases hx : x ∈ Set.Icc (-(2 * lam)) (2 * lam)
  · rw [Set.indicator_of_mem hx, yMinusFun, Set.indicator_of_mem hx, yMinusCore, yPlusCore]
    push_cast
    ring
  · rw [Set.indicator_of_notMem hx, yMinusFun, Set.indicator_of_notMem hx]

theorem wyMinus_memLp (lam : ℝ) (hl : 0 < lam) : MemLp (wyMinusFun lam) 2 volume := by
  refine (yPlusCore_poly_memLp lam hl
      (a := fun x => ((-(-2 * x) + potentialCoeff lam x * x : ℝ) : ℂ))
      (b := fun x => ((-(2 * qPlusCore lam x - 2 * x * (-(x ^ 2 / (3 * lam ^ 2)) -
          Real.log (3 * lam ^ 2) + 4 / 3) + x * qPlusDerivCore lam x) +
          potentialCoeff lam x * (x * (-(x ^ 2 / (3 * lam ^ 2)) -
            Real.log (3 * lam ^ 2) + 4 / 3)) : ℝ) : ℂ))
      (Continuous.continuousOn (by unfold potentialCoeff; fun_prop))
      (Continuous.continuousOn (by
        unfold potentialCoeff qPlusCore qPlusDerivCore; fun_prop))).ae_eq ?_
  filter_upwards with x
  by_cases hx : x ∈ Set.Icc (-(2 * lam)) (2 * lam)
  · rw [Set.indicator_of_mem hx, wyMinusFun, Set.indicator_of_mem hx,
      wyMinusCore, qMinusDerivCore, yMinusCore, yPlusCore]
    push_cast
    ring
  · rw [Set.indicator_of_notMem hx, wyMinusFun, Set.indicator_of_notMem hx]

def yPlusL2 (lam : ℝ) (hl : 0 < lam) : L² := (yPlus_memLp lam hl).toLp (yPlusFun lam)
def wyPlusL2 (lam : ℝ) (hl : 0 < lam) : L² := (wyPlus_memLp lam hl).toLp (wyPlusFun lam)
def yMinusL2 (lam : ℝ) (hl : 0 < lam) : L² := (yMinus_memLp lam hl).toLp (yMinusFun lam)
def wyMinusL2 (lam : ℝ) (hl : 0 < lam) : L² := (wyMinus_memLp lam hl).toLp (wyMinusFun lam)

private theorem yPlusL2_coeFn (lam : ℝ) (hl : 0 < lam) :
    (yPlusL2 lam hl : ℝ → ℂ) =ᵐ[volume] yPlusFun lam :=
  (yPlus_memLp lam hl).coeFn_toLp

private theorem wyPlusL2_coeFn (lam : ℝ) (hl : 0 < lam) :
    (wyPlusL2 lam hl : ℝ → ℂ) =ᵐ[volume] wyPlusFun lam :=
  (wyPlus_memLp lam hl).coeFn_toLp

private theorem yMinusL2_coeFn (lam : ℝ) (hl : 0 < lam) :
    (yMinusL2 lam hl : ℝ → ℂ) =ᵐ[volume] yMinusFun lam :=
  (yMinus_memLp lam hl).coeFn_toLp

private theorem wyMinusL2_coeFn (lam : ℝ) (hl : 0 < lam) :
    (wyMinusL2 lam hl : ℝ → ℂ) =ᵐ[volume] wyMinusFun lam :=
  (wyMinus_memLp lam hl).coeFn_toLp

private theorem yPlusL2_inner_eq_setIntegral (lam : ℝ) (hl : 0 < lam) (f : L²) :
    ⟪yPlusL2 lam hl, f⟫_ℂ =
      ∫ x in Set.Icc (-(2 * lam)) (2 * lam), ⟪(yPlusCore lam x : ℂ), f x⟫_ℂ ∂volume := by
  rw [MeasureTheory.L2.inner_def, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [yPlusL2_coeFn lam hl] with x hx
  by_cases hxs : x ∈ Set.Icc (-(2 * lam)) (2 * lam)
  · rw [RCLike.inner_apply, hx, yPlusFun, Set.indicator_of_mem hxs, Set.indicator_of_mem hxs,
      RCLike.inner_apply]
  · rw [RCLike.inner_apply, hx, yPlusFun, Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxs,
      _root_.map_zero, mul_zero]

private theorem wyPlusL2_inner_eq_setIntegral (lam : ℝ) (hl : 0 < lam) (f : L²) :
    ⟪wyPlusL2 lam hl, f⟫_ℂ =
      ∫ x in Set.Icc (-(2 * lam)) (2 * lam), ⟪(wyPlusCore lam x : ℂ), f x⟫_ℂ ∂volume := by
  rw [MeasureTheory.L2.inner_def, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [wyPlusL2_coeFn lam hl] with x hx
  by_cases hxs : x ∈ Set.Icc (-(2 * lam)) (2 * lam)
  · rw [RCLike.inner_apply, hx, wyPlusFun, Set.indicator_of_mem hxs, Set.indicator_of_mem hxs,
      RCLike.inner_apply]
  · rw [RCLike.inner_apply, hx, wyPlusFun, Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxs,
      _root_.map_zero, mul_zero]

private theorem yMinusL2_inner_eq_setIntegral (lam : ℝ) (hl : 0 < lam) (f : L²) :
    ⟪yMinusL2 lam hl, f⟫_ℂ =
      ∫ x in Set.Icc (-(2 * lam)) (2 * lam), ⟪(yMinusCore lam x : ℂ), f x⟫_ℂ ∂volume := by
  rw [MeasureTheory.L2.inner_def, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [yMinusL2_coeFn lam hl] with x hx
  by_cases hxs : x ∈ Set.Icc (-(2 * lam)) (2 * lam)
  · rw [RCLike.inner_apply, hx, yMinusFun, Set.indicator_of_mem hxs, Set.indicator_of_mem hxs,
      RCLike.inner_apply]
  · rw [RCLike.inner_apply, hx, yMinusFun, Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxs,
      _root_.map_zero, mul_zero]

private theorem wyMinusL2_inner_eq_setIntegral (lam : ℝ) (hl : 0 < lam) (f : L²) :
    ⟪wyMinusL2 lam hl, f⟫_ℂ =
      ∫ x in Set.Icc (-(2 * lam)) (2 * lam), ⟪(wyMinusCore lam x : ℂ), f x⟫_ℂ ∂volume := by
  rw [MeasureTheory.L2.inner_def, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [wyMinusL2_coeFn lam hl] with x hx
  by_cases hxs : x ∈ Set.Icc (-(2 * lam)) (2 * lam)
  · rw [RCLike.inner_apply, hx, wyMinusFun, Set.indicator_of_mem hxs, Set.indicator_of_mem hxs,
      RCLike.inner_apply]
  · rw [RCLike.inner_apply, hx, wyMinusFun, Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxs,
      _root_.map_zero, mul_zero]

private theorem hasDerivAt_lamSq_sub_sq (lam x : ℝ) :
    HasDerivAt (fun t : ℝ => lam ^ 2 - t ^ 2) (-2 * x) x := by
  have h := ((hasDerivAt_const x (lam ^ 2)).sub (hasDerivAt_pow 2 x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => rfl)
  exact h.congr_deriv (by ring)

private theorem hasDerivAt_yPlusCore {lam x : ℝ} (hl : 0 < lam) (hx1 : x ≠ lam) (hx2 : x ≠ -lam) :
    HasDerivAt (yPlusCore lam) (qPlusCore lam x / (lam ^ 2 - x ^ 2)) x := by
  have hp_ne : lam ^ 2 - x ^ 2 ≠ 0 := by
    have hfac : lam ^ 2 - x ^ 2 = (lam - x) * (lam + x) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hx1)) (by intro h; apply hx2; linarith)
  have hlog : HasDerivAt (fun t => Real.log (lam ^ 2 - t ^ 2))
      ((lam ^ 2 - x ^ 2)⁻¹ * (-2 * x)) x :=
    ((Real.hasDerivAt_log hp_ne).comp x (hasDerivAt_lamSq_sub_sq lam x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hpoly : HasDerivAt (fun t => -(t ^ 2 / (3 * lam ^ 2)) - Real.log (3 * lam ^ 2) + 4 / 3)
      (-(2 * x / (3 * lam ^ 2))) x := by
    have h1 := ((hasDerivAt_pow 2 x).div_const (3 * lam ^ 2)).neg
    have h2 := (h1.sub_const (Real.log (3 * lam ^ 2))).add_const (4 / 3 : ℝ)
    exact (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
  have hcomb : HasDerivAt (yPlusCore lam)
      ((lam ^ 2 - x ^ 2)⁻¹ * (-2 * x) + -(2 * x / (3 * lam ^ 2))) x :=
    (hlog.add hpoly).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      simp [yPlusCore]; ring)
  refine hcomb.congr_deriv ?_
  unfold qPlusCore
  have hl0 : lam ≠ 0 := hl.ne'
  field_simp [hp_ne, hl0]
  ring

private theorem hasDerivAt_qPlusCore {lam x : ℝ} (hl : 0 < lam) :
    HasDerivAt (qPlusCore lam) (qPlusDerivCore lam x) x := by
  have h1 : HasDerivAt (fun t => -2 * t) (-2) x := by
    simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
  have ha : HasDerivAt (fun t => 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun t => 2 * t * (lam ^ 2 - t ^ 2) / (3 * lam ^ 2))
      ((2 * (lam ^ 2 - x ^ 2) + 2 * x * (-2 * x)) / (3 * lam ^ 2)) x :=
    ((ha.mul (hasDerivAt_lamSq_sub_sq lam x)).div_const (3 * lam ^ 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv (by ring)
  have hcomb := (h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
    change -2 * t - 2 * t * (lam ^ 2 - t ^ 2) / (3 * lam ^ 2) = qPlusCore lam t
    rfl)
  refine hcomb.congr_deriv ?_
  have hl0 : lam ≠ 0 := hl.ne'
  rw [qPlusDerivCore]
  field_simp [hl0]
  ring

private theorem continuous_principal_mul_yPlusCore (lam : ℝ) :
    Continuous (fun x : ℝ => (lam ^ 2 - x ^ 2) * yPlusCore lam x) := by
  have hEq : (fun x : ℝ => (lam ^ 2 - x ^ 2) * yPlusCore lam x) =
      fun x : ℝ => (lam ^ 2 - x ^ 2) * Real.log (lam ^ 2 - x ^ 2) +
        (lam ^ 2 - x ^ 2) * (-(x ^ 2 / (3 * lam ^ 2)) - Real.log (3 * lam ^ 2) + 4 / 3) := by
    ext x; unfold yPlusCore; ring
  rw [hEq]
  exact (Real.continuous_mul_log.comp (by fun_prop)).add (by fun_prop)

private theorem hasDerivAt_principal_mul_yPlusCore {lam x : ℝ} (hl : 0 < lam)
    (hx1 : x ≠ lam) (hx2 : x ≠ -lam) :
    HasDerivAt (fun t => (lam ^ 2 - t ^ 2) * yPlusCore lam t)
      (-2 * x * yPlusCore lam x + qPlusCore lam x) x := by
  have hp_ne : lam ^ 2 - x ^ 2 ≠ 0 := by
    have hfac : lam ^ 2 - x ^ 2 = (lam - x) * (lam + x) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hx1)) (by intro h; apply hx2; linarith)
  have hm := ((hasDerivAt_lamSq_sub_sq lam x).mul (hasDerivAt_yPlusCore hl hx1 hx2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => rfl)
  refine hm.congr_deriv ?_
  field_simp [hp_ne]

private theorem hasDerivAt_yMinusCore {lam x : ℝ} (hl : 0 < lam) (hx1 : x ≠ lam) (hx2 : x ≠ -lam) :
    HasDerivAt (yMinusCore lam) (qMinusCore lam x / (lam ^ 2 - x ^ 2)) x := by
  have hp_ne : lam ^ 2 - x ^ 2 ≠ 0 := by
    have hfac : lam ^ 2 - x ^ 2 = (lam - x) * (lam + x) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hx1)) (by intro h; apply hx2; linarith)
  have hcomb : HasDerivAt (fun t : ℝ => t * yPlusCore lam t)
      (1 * yPlusCore lam x + x * (qPlusCore lam x / (lam ^ 2 - x ^ 2))) x :=
    (hasDerivAt_id x).mul (hasDerivAt_yPlusCore hl hx1 hx2)
  refine hcomb.congr_deriv ?_
  rw [qMinusCore]
  field_simp [hp_ne]

private theorem hasDerivAt_qMinusCore {lam x : ℝ} (hl : 0 < lam) (hx1 : x ≠ lam) (hx2 : x ≠ -lam) :
    HasDerivAt (qMinusCore lam) (qMinusDerivCore lam x) x := by
  have h1 := hasDerivAt_principal_mul_yPlusCore hl hx1 hx2
  have h2 := ((hasDerivAt_id x).mul (hasDerivAt_qPlusCore hl (lam := lam) (x := x))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => rfl)
  have hcomb : HasDerivAt (qMinusCore lam)
      ((-2 * x * yPlusCore lam x + qPlusCore lam x) + (1 * qPlusCore lam x + x * qPlusDerivCore lam x)) x :=
    (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  refine hcomb.congr_deriv ?_
  rw [qMinusDerivCore]
  ring

private theorem continuous_principal_mul_yMinusCore (lam : ℝ) :
    Continuous (fun x : ℝ => (lam ^ 2 - x ^ 2) * yMinusCore lam x) := by
  have hEq : (fun x : ℝ => (lam ^ 2 - x ^ 2) * yMinusCore lam x) =
      fun x : ℝ => x * ((lam ^ 2 - x ^ 2) * yPlusCore lam x) := by
    ext x; unfold yMinusCore; ring
  rw [hEq]
  exact continuous_id.mul (continuous_principal_mul_yPlusCore lam)

private theorem hasDerivAt_principal_mul_yMinusCore {lam x : ℝ} (hl : 0 < lam)
    (hx1 : x ≠ lam) (hx2 : x ≠ -lam) :
    HasDerivAt (fun t => (lam ^ 2 - t ^ 2) * yMinusCore lam t)
      (-2 * x * yMinusCore lam x + qMinusCore lam x) x := by
  have hp_ne : lam ^ 2 - x ^ 2 ≠ 0 := by
    have hfac : lam ^ 2 - x ^ 2 = (lam - x) * (lam + x) := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hx1)) (by intro h; apply hx2; linarith)
  have hm := ((hasDerivAt_lamSq_sub_sq lam x).mul (hasDerivAt_yMinusCore hl hx1 hx2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => rfl)
  refine hm.congr_deriv ?_
  field_simp [hp_ne]

private theorem yPlusCore_boundary (lam : ℝ) (hl : 0 < lam) :
    yPlusCore lam (2 * lam) = 0 ∧ yPlusCore lam (-(2 * lam)) = 0 := by
  have h1 : lam ^ 2 - (2 * lam) ^ 2 = -(3 * lam ^ 2) := by ring
  have h2 : lam ^ 2 - (-(2 * lam)) ^ 2 = -(3 * lam ^ 2) := by ring
  have hl0 : lam ≠ 0 := hl.ne'
  constructor
  · unfold yPlusCore
    rw [h1, Real.log_neg_eq_log]
    field_simp [hl0]
    ring
  · unfold yPlusCore
    rw [h2, Real.log_neg_eq_log]
    field_simp [hl0]
    ring

private theorem qPlusCore_boundary (lam : ℝ) (hl : 0 < lam) :
    qPlusCore lam (2 * lam) = 0 ∧ qPlusCore lam (-(2 * lam)) = 0 := by
  have hl0 : lam ≠ 0 := hl.ne'
  constructor <;>
  · unfold qPlusCore
    field_simp [hl0]
    ring

private theorem yMinusCore_boundary (lam : ℝ) (hl : 0 < lam) :
    yMinusCore lam (2 * lam) = 0 ∧ yMinusCore lam (-(2 * lam)) = 0 := by
  have hy := yPlusCore_boundary lam hl
  refine ⟨?_, ?_⟩
  · unfold yMinusCore; rw [hy.1, mul_zero]
  · unfold yMinusCore; rw [hy.2, mul_zero]

private theorem qMinusCore_boundary (lam : ℝ) (hl : 0 < lam) :
    qMinusCore lam (2 * lam) = 0 ∧ qMinusCore lam (-(2 * lam)) = 0 := by
  have hy := yPlusCore_boundary lam hl
  have hq := qPlusCore_boundary lam hl
  refine ⟨?_, ?_⟩
  · unfold qMinusCore; rw [hy.1, hq.1]; ring
  · unfold qMinusCore; rw [hy.2, hq.2]; ring

private theorem intervalIntegral_split_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {lam : ℝ} (hl : 0 < lam) {F G : ℝ → E}
    (hcont : ContinuousOn F (Set.Icc (-(2 * lam)) (2 * lam)))
    (hderiv : ∀ x ∈ Set.Ioo (-(2 * lam)) (2 * lam), x ≠ -lam → x ≠ lam → HasDerivAt F (G x) x)
    (hint : IntervalIntegrable G volume (-(2 * lam)) (2 * lam)) :
    ∫ x in (-(2 * lam))..(2 * lam), G x = F (2 * lam) - F (-(2 * lam)) := by
  have h_le1 : -(2 * lam) ≤ -lam := by linarith [hl]
  have h_le2 : -lam ≤ lam := by linarith [hl]
  have h_le3 : lam ≤ 2 * lam := by linarith [hl]
  have hc1 : ContinuousOn F (Set.Icc (-(2 * lam)) (-lam)) :=
    hcont.mono (Set.Icc_subset_Icc le_rfl (by linarith))
  have hc2 : ContinuousOn F (Set.Icc (-lam) lam) :=
    hcont.mono (Set.Icc_subset_Icc (by linarith) (by linarith))
  have hc3 : ContinuousOn F (Set.Icc lam (2 * lam)) :=
    hcont.mono (Set.Icc_subset_Icc (by linarith) le_rfl)
  have hint12 : IntervalIntegrable G volume (-(2 * lam)) lam :=
    hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
  have hint1 : IntervalIntegrable G volume (-(2 * lam)) (-lam) :=
    hint.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨le_rfl, by linarith⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
  have hint2 : IntervalIntegrable G volume (-lam) lam :=
    hint.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
  have hint3 : IntervalIntegrable G volume lam (2 * lam) :=
    hint.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, le_rfl⟩)))
  have I1 : ∫ x in (-(2 * lam))..(-lam), G x = F (-lam) - F (-(2 * lam)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h_le1 hc1
      (fun x hx => hderiv x ⟨hx.1, by linarith [hx.2]⟩ hx.2.ne (by linarith [hx.2])) hint1
  have I2 : ∫ x in (-lam)..lam, G x = F lam - F (-lam) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h_le2 hc2
      (fun x hx => hderiv x ⟨by linarith [hx.1], by linarith [hx.2]⟩ hx.1.ne' hx.2.ne) hint2
  have I3 : ∫ x in lam..(2 * lam), G x = F (2 * lam) - F lam :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h_le3 hc3
      (fun x hx => hderiv x ⟨by linarith [hx.1], hx.2⟩ (by linarith [hx.1]) hx.1.ne') hint3
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals hint12 hint3
  rw [← hadj2, ← hadj1, I1, I2, I3]
  abel

private theorem prolateSchwartz_apply_explicit (lam : ℝ) (f : 𝓢) (x : ℝ) :
    prolateSchwartz lam f x =
      -(principalCoeff lam x : ℂ) * deriv (deriv (f : ℝ → ℂ)) x +
        2 * (x : ℂ) * deriv (f : ℝ → ℂ) x + (potentialCoeff lam x : ℂ) * f x := by
  rw [prolateSchwartz_apply lam f x]
  have hp : HasDerivAt (fun y : ℝ => (principalCoeff lam y : ℂ)) (-2 * (x : ℂ)) x := by
    have h0 := (hasDerivAt_lamSq_sub_sq lam x).ofReal_comp
    exact (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
      (by push_cast; ring)
  have hdf : HasDerivAt (deriv (f : ℝ → ℂ)) (deriv (deriv (f : ℝ → ℂ)) x) x :=
    ((f.smooth 2).differentiable_deriv_two).differentiableAt.hasDerivAt
  have hmul : HasDerivAt (fun y : ℝ => (principalCoeff lam y : ℂ) * deriv (f : ℝ → ℂ) y)
      ((-2 * (x : ℂ)) * deriv (f : ℝ → ℂ) x + (principalCoeff lam x : ℂ) * deriv (deriv (f : ℝ → ℂ)) x) x :=
    (hp.mul hdf).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  rw [hmul.deriv]
  ring

private theorem yPlusL2_distributional_eq (lam : ℝ) (hl : 0 < lam) (f : 𝓢) :
    ⟪wyPlusL2 lam hl, schwartzToL2 f⟫_ℂ =
      ⟪yPlusL2 lam hl, prolateSchwartzToL2 lam f⟫_ℂ := by
  rw [wyPlusL2_inner_eq_setIntegral, yPlusL2_inner_eq_setIntegral]
  have hab : -(2 * lam) ≤ 2 * lam := by linarith
  have hcoe : (schwartzToL2 f : ℝ → ℂ) =ᵐ[volume] fun x => f x := f.coeFn_toLp 2 volume
  have hcoeW : (prolateSchwartzToL2 lam f : ℝ → ℂ) =ᵐ[volume]
      fun x => prolateSchwartz lam f x := (prolateSchwartz lam f).coeFn_toLp 2 volume
  have hleft :
      (∫ x in Set.Icc (-(2 * lam)) (2 * lam),
        ⟪(wyPlusCore lam x : ℂ), (schwartzToL2 f : ℝ → ℂ) x⟫_ℂ ∂volume) =
      ∫ x in (-(2 * lam))..(2 * lam), (wyPlusCore lam x : ℂ) * f x := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_ae measurableSet_Icc
    filter_upwards [hcoe] with x hx _
    rw [RCLike.inner_apply, hx, Complex.conj_ofReal]
    ring
  have hright :
      (∫ x in Set.Icc (-(2 * lam)) (2 * lam),
        ⟪(yPlusCore lam x : ℂ), (prolateSchwartzToL2 lam f : ℝ → ℂ) x⟫_ℂ ∂volume) =
      ∫ x in (-(2 * lam))..(2 * lam), (yPlusCore lam x : ℂ) * prolateSchwartz lam f x := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_ae measurableSet_Icc
    filter_upwards [hcoeW] with x hx _
    rw [RCLike.inner_apply, hx, Complex.conj_ofReal]
    ring
  rw [hleft, hright]
  let F : ℝ → ℂ := fun x =>
    (qPlusCore lam x : ℂ) * f x -
      (((lam ^ 2 - x ^ 2 : ℝ) * yPlusCore lam x : ℝ) : ℂ) * deriv (f : ℝ → ℂ) x
  let G : ℝ → ℂ := fun x =>
    (yPlusCore lam x : ℂ) * prolateSchwartz lam f x - (wyPlusCore lam x : ℂ) * f x
  have hcontF : ContinuousOn F (Set.Icc (-(2 * lam)) (2 * lam)) := by
    refine Continuous.continuousOn ?_
    have hq : Continuous (fun x => (qPlusCore lam x : ℂ)) :=
      Complex.continuous_ofReal.comp (by unfold qPlusCore; fun_prop)
    have hp : Continuous (fun x => (((lam ^ 2 - x ^ 2 : ℝ) * yPlusCore lam x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_principal_mul_yPlusCore lam)
    have hf : Continuous (f : ℝ → ℂ) := f.continuous
    have hdf : Continuous (deriv (f : ℝ → ℂ)) := (f.smooth 1).continuous_deriv le_rfl
    exact (hq.mul hf).sub (hp.mul hdf)
  have hderivF : ∀ x ∈ Set.Ioo (-(2 * lam)) (2 * lam), x ≠ -lam → x ≠ lam →
      HasDerivAt F (G x) x := by
    intro x _ hx_neg hx_pos
    have hq : HasDerivAt (fun t => (qPlusCore lam t : ℂ)) (qPlusDerivCore lam x : ℂ) x :=
      (hasDerivAt_qPlusCore hl (lam := lam) (x := x)).ofReal_comp
    have hpy : HasDerivAt (fun t => (((lam ^ 2 - t ^ 2 : ℝ) * yPlusCore lam t : ℝ) : ℂ))
        ((-2 * x * yPlusCore lam x + qPlusCore lam x : ℝ) : ℂ) x :=
      (hasDerivAt_principal_mul_yPlusCore hl hx_pos hx_neg).ofReal_comp
    have hf : HasDerivAt (f : ℝ → ℂ) (deriv (f : ℝ → ℂ) x) x := f.differentiableAt.hasDerivAt
    have hdf : HasDerivAt (deriv (f : ℝ → ℂ)) (deriv (deriv (f : ℝ → ℂ)) x) x :=
      ((f.smooth 2).differentiable_deriv_two).differentiableAt.hasDerivAt
    have hm1 := (hq.mul hf).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hm2 := (hpy.mul hdf).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    refine ((hm1.sub hm2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    dsimp only [G]
    rw [prolateSchwartz_apply_explicit lam f x]
    simp only [wyPlusCore, principalCoeff, potentialCoeff]
    push_cast
    ring
  have hy_mem : MemLp ((Set.Icc (-(2 * lam)) (2 * lam)).indicator
      (fun x => (yPlusCore lam x : ℂ))) 2 volume := by
    change MemLp (yPlusFun lam) 2 volume
    exact yPlus_memLp lam hl
  have hwy_mem : MemLp ((Set.Icc (-(2 * lam)) (2 * lam)).indicator
      (fun x => (wyPlusCore lam x : ℂ))) 2 volume := by
    change MemLp (wyPlusFun lam) 2 volume
    exact wyPlus_memLp lam hl
  have hL_int : IntervalIntegrable (fun x => (yPlusCore lam x : ℂ) * prolateSchwartz lam f x)
      volume (-(2 * lam)) (2 * lam) :=
    intervalIntegrable_mul_continuous hab hy_mem (prolateSchwartz lam f).continuous.continuousOn
  have hR_int : IntervalIntegrable (fun x => (wyPlusCore lam x : ℂ) * f x)
      volume (-(2 * lam)) (2 * lam) :=
    intervalIntegrable_mul_continuous hab hwy_mem f.continuous.continuousOn
  have hintG : IntervalIntegrable G volume (-(2 * lam)) (2 * lam) := hL_int.sub hR_int
  have hsplit := intervalIntegral_split_four hl hcontF hderivF hintG
  have hyb := yPlusCore_boundary lam hl
  have hqb := qPlusCore_boundary lam hl
  have hF0 : F (2 * lam) - F (-(2 * lam)) = 0 := by
    dsimp only [F]
    rw [hyb.1, hyb.2, hqb.1, hqb.2]
    simp
  have hsub0 : ∫ x in (-(2 * lam))..(2 * lam), G x = 0 := hsplit.trans hF0
  have hint_sub : (∫ x in (-(2 * lam))..(2 * lam),
        (yPlusCore lam x : ℂ) * prolateSchwartz lam f x) -
      (∫ x in (-(2 * lam))..(2 * lam), (wyPlusCore lam x : ℂ) * f x) = 0 := by
    rw [← intervalIntegral.integral_sub hL_int hR_int]
    exact hsub0
  exact (sub_eq_zero.mp hint_sub).symm

theorem yPlusL2_mem_WMax (lam : ℝ) (hl : 0 < lam) :
    yPlusL2 lam hl ∈ (prolateWMax lam).domain :=
  (prolateWMax_domain_iff_distributional lam (yPlusL2 lam hl)).2
    ⟨wyPlusL2 lam hl, yPlusL2_distributional_eq lam hl⟩

theorem prolateWMax_apply_yPlusL2 (lam : ℝ) (hl : 0 < lam) :
    prolateWMax lam ⟨yPlusL2 lam hl, yPlusL2_mem_WMax lam hl⟩ = wyPlusL2 lam hl :=
  prolateWMax_apply_of_distributional (yPlusL2_mem_WMax lam hl) (yPlusL2_distributional_eq lam hl)

private theorem yMinusL2_distributional_eq (lam : ℝ) (hl : 0 < lam) (f : 𝓢) :
    ⟪wyMinusL2 lam hl, schwartzToL2 f⟫_ℂ =
      ⟪yMinusL2 lam hl, prolateSchwartzToL2 lam f⟫_ℂ := by
  rw [wyMinusL2_inner_eq_setIntegral, yMinusL2_inner_eq_setIntegral]
  have hab : -(2 * lam) ≤ 2 * lam := by linarith
  have hcoe : (schwartzToL2 f : ℝ → ℂ) =ᵐ[volume] fun x => f x := f.coeFn_toLp 2 volume
  have hcoeW : (prolateSchwartzToL2 lam f : ℝ → ℂ) =ᵐ[volume]
      fun x => prolateSchwartz lam f x := (prolateSchwartz lam f).coeFn_toLp 2 volume
  have hleft :
      (∫ x in Set.Icc (-(2 * lam)) (2 * lam),
        ⟪(wyMinusCore lam x : ℂ), (schwartzToL2 f : ℝ → ℂ) x⟫_ℂ ∂volume) =
      ∫ x in (-(2 * lam))..(2 * lam), (wyMinusCore lam x : ℂ) * f x := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_ae measurableSet_Icc
    filter_upwards [hcoe] with x hx _
    rw [RCLike.inner_apply, hx, Complex.conj_ofReal]
    ring
  have hright :
      (∫ x in Set.Icc (-(2 * lam)) (2 * lam),
        ⟪(yMinusCore lam x : ℂ), (prolateSchwartzToL2 lam f : ℝ → ℂ) x⟫_ℂ ∂volume) =
      ∫ x in (-(2 * lam))..(2 * lam), (yMinusCore lam x : ℂ) * prolateSchwartz lam f x := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_ae measurableSet_Icc
    filter_upwards [hcoeW] with x hx _
    rw [RCLike.inner_apply, hx, Complex.conj_ofReal]
    ring
  rw [hleft, hright]
  let F : ℝ → ℂ := fun x =>
    (qMinusCore lam x : ℂ) * f x -
      (((lam ^ 2 - x ^ 2 : ℝ) * yMinusCore lam x : ℝ) : ℂ) * deriv (f : ℝ → ℂ) x
  let G : ℝ → ℂ := fun x =>
    (yMinusCore lam x : ℂ) * prolateSchwartz lam f x - (wyMinusCore lam x : ℂ) * f x
  have hcontF : ContinuousOn F (Set.Icc (-(2 * lam)) (2 * lam)) := by
    refine Continuous.continuousOn ?_
    have hqPlus : Continuous (qPlusCore lam) := by
      unfold qPlusCore
      exact (continuous_const.mul continuous_id).sub
        (((continuous_const.mul continuous_id).mul
          (continuous_const.sub (continuous_pow 2))).div_const _)
    have hq0 : Continuous (qMinusCore lam) := by
      have hEq : qMinusCore lam = fun x => (lam ^ 2 - x ^ 2) * yPlusCore lam x + x * qPlusCore lam x := rfl
      rw [hEq]
      exact (continuous_principal_mul_yPlusCore lam).add
        (continuous_id.mul hqPlus)
    have hq : Continuous (fun x => (qMinusCore lam x : ℂ)) := Complex.continuous_ofReal.comp hq0
    have hp : Continuous (fun x => (((lam ^ 2 - x ^ 2 : ℝ) * yMinusCore lam x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_principal_mul_yMinusCore lam)
    have hf : Continuous (f : ℝ → ℂ) := f.continuous
    have hdf : Continuous (deriv (f : ℝ → ℂ)) := (f.smooth 1).continuous_deriv le_rfl
    exact (hq.mul hf).sub (hp.mul hdf)
  have hderivF : ∀ x ∈ Set.Ioo (-(2 * lam)) (2 * lam), x ≠ -lam → x ≠ lam →
      HasDerivAt F (G x) x := by
    intro x _ hx_neg hx_pos
    have hq : HasDerivAt (fun t => (qMinusCore lam t : ℂ)) (qMinusDerivCore lam x : ℂ) x :=
      (hasDerivAt_qMinusCore hl hx_pos hx_neg).ofReal_comp
    have hpy : HasDerivAt (fun t => (((lam ^ 2 - t ^ 2 : ℝ) * yMinusCore lam t : ℝ) : ℂ))
        ((-2 * x * yMinusCore lam x + qMinusCore lam x : ℝ) : ℂ) x :=
      (hasDerivAt_principal_mul_yMinusCore hl hx_pos hx_neg).ofReal_comp
    have hf : HasDerivAt (f : ℝ → ℂ) (deriv (f : ℝ → ℂ) x) x := f.differentiableAt.hasDerivAt
    have hdf : HasDerivAt (deriv (f : ℝ → ℂ)) (deriv (deriv (f : ℝ → ℂ)) x) x :=
      ((f.smooth 2).differentiable_deriv_two).differentiableAt.hasDerivAt
    have hm1 := (hq.mul hf).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hm2 := (hpy.mul hdf).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    refine ((hm1.sub hm2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    dsimp only [G]
    rw [prolateSchwartz_apply_explicit lam f x]
    simp only [wyMinusCore, principalCoeff, potentialCoeff]
    push_cast
    ring
  have hy_mem : MemLp ((Set.Icc (-(2 * lam)) (2 * lam)).indicator
      (fun x => (yMinusCore lam x : ℂ))) 2 volume := by
    change MemLp (yMinusFun lam) 2 volume
    exact yMinus_memLp lam hl
  have hwy_mem : MemLp ((Set.Icc (-(2 * lam)) (2 * lam)).indicator
      (fun x => (wyMinusCore lam x : ℂ))) 2 volume := by
    change MemLp (wyMinusFun lam) 2 volume
    exact wyMinus_memLp lam hl
  have hL_int : IntervalIntegrable (fun x => (yMinusCore lam x : ℂ) * prolateSchwartz lam f x)
      volume (-(2 * lam)) (2 * lam) :=
    intervalIntegrable_mul_continuous hab hy_mem (prolateSchwartz lam f).continuous.continuousOn
  have hR_int : IntervalIntegrable (fun x => (wyMinusCore lam x : ℂ) * f x)
      volume (-(2 * lam)) (2 * lam) :=
    intervalIntegrable_mul_continuous hab hwy_mem f.continuous.continuousOn
  have hintG : IntervalIntegrable G volume (-(2 * lam)) (2 * lam) := hL_int.sub hR_int
  have hsplit := intervalIntegral_split_four hl hcontF hderivF hintG
  have hyb := yMinusCore_boundary lam hl
  have hqb := qMinusCore_boundary lam hl
  have hF0 : F (2 * lam) - F (-(2 * lam)) = 0 := by
    dsimp only [F]
    rw [hyb.1, hyb.2, hqb.1, hqb.2]
    simp
  have hsub0 : ∫ x in (-(2 * lam))..(2 * lam), G x = 0 := hsplit.trans hF0
  have hint_sub : (∫ x in (-(2 * lam))..(2 * lam),
        (yMinusCore lam x : ℂ) * prolateSchwartz lam f x) -
      (∫ x in (-(2 * lam))..(2 * lam), (wyMinusCore lam x : ℂ) * f x) = 0 := by
    rw [← intervalIntegral.integral_sub hL_int hR_int]
    exact hsub0
  exact (sub_eq_zero.mp hint_sub).symm

theorem yMinusL2_mem_WMax (lam : ℝ) (hl : 0 < lam) :
    yMinusL2 lam hl ∈ (prolateWMax lam).domain :=
  (prolateWMax_domain_iff_distributional lam (yMinusL2 lam hl)).2
    ⟨wyMinusL2 lam hl, yMinusL2_distributional_eq lam hl⟩

theorem prolateWMax_apply_yMinusL2 (lam : ℝ) (hl : 0 < lam) :
    prolateWMax lam ⟨yMinusL2 lam hl, yMinusL2_mem_WMax lam hl⟩ = wyMinusL2 lam hl :=
  prolateWMax_apply_of_distributional (yMinusL2_mem_WMax lam hl) (yMinusL2_distributional_eq lam hl)

def yPlusWMinDom (lam : ℝ) (hl : 0 < lam) : (prolateWMin lam)†.domain :=
  ⟨yPlusL2 lam hl, mem_wminAdjoint_of_wmax (yPlusL2_mem_WMax lam hl)⟩

def yPlusHatWMinDom (lam : ℝ) (hl : 0 < lam) : (prolateWMin lam)†.domain :=
  ⟨𝓕 (yPlusL2 lam hl), mem_wminAdjoint_of_wmax (fourier_mem_prolateWMax lam (yPlusL2_mem_WMax lam hl))⟩

def yMinusWMinDom (lam : ℝ) (hl : 0 < lam) : (prolateWMin lam)†.domain :=
  ⟨yMinusL2 lam hl, mem_wminAdjoint_of_wmax (yMinusL2_mem_WMax lam hl)⟩

def yMinusHatWMinDom (lam : ℝ) (hl : 0 < lam) : (prolateWMin lam)†.domain :=
  ⟨𝓕 (yMinusL2 lam hl), mem_wminAdjoint_of_wmax (fourier_mem_prolateWMax lam (yMinusL2_mem_WMax lam hl))⟩

/-! ## 3. Nonzero horizon pairings `Ω(β₊, y₊) = -4λ`, `Ω(β₋, y₋) = -4λ³`, and parity -/

theorem lagrangeGreen_betaPlus_yPlus (lam : ℝ) (hl : 0 < lam) :
    lagrangeGreen (prolateWMin lam) (betaPlusWMinDom lam hl) (yPlusWMinDom lam hl) =
      (-4 * lam : ℂ) := by
  dsimp only [lagrangeGreen]
  rw [wminAdjoint_eq_wmax (betaPlusWMinDom lam hl) (betaPlusL2_mem_WMax lam hl),
    wminAdjoint_eq_wmax (yPlusWMinDom lam hl) (yPlusL2_mem_WMax lam hl)]
  dsimp only [betaPlusWMinDom, yPlusWMinDom]
  rw [prolateWMax_apply_betaPlusL2 lam hl, prolateWMax_apply_yPlusL2 lam hl]
  rw [betaPlusImageL2_inner_eq_setIntegral, betaPlusL2_inner_eq_setIntegral]
  have hsubI : Set.Icc (-lam) lam ⊆ Set.Icc (-(2 * lam)) (2 * lam) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hle : -lam ≤ lam := by linarith
  have hleft :
      (∫ x in Set.Icc (-lam) lam,
        ⟪(potentialCoeff lam x : ℂ), (yPlusL2 lam hl : ℝ → ℂ) x⟫_ℂ ∂volume) =
      ∫ x in (-lam)..lam, (yPlusCore lam x : ℂ) * (potentialCoeff lam x : ℂ) := by
    rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_ae measurableSet_Icc
    filter_upwards [yPlusL2_coeFn lam hl] with x hx hxs
    rw [RCLike.inner_apply, hx, yPlusFun, Set.indicator_of_mem (hsubI hxs), Complex.conj_ofReal]
  have hright :
      (∫ x in Set.Icc (-lam) lam,
        ⟪(1 : ℂ), (wyPlusL2 lam hl : ℝ → ℂ) x⟫_ℂ ∂volume) =
      ∫ x in (-lam)..lam, (wyPlusCore lam x : ℂ) * 1 := by
    rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_ae measurableSet_Icc
    filter_upwards [wyPlusL2_coeFn lam hl] with x hx hxs
    rw [RCLike.inner_apply, hx, wyPlusFun, Set.indicator_of_mem (hsubI hxs),
      _root_.map_one, mul_one]
  rw [hleft, hright]
  have hy_mem : MemLp ((Set.Icc (-lam) lam).indicator
      (fun x => (yPlusCore lam x : ℂ))) 2 volume := by
    have hsub := (yPlus_memLp lam hl).indicator (s := Set.Icc (-lam) lam) measurableSet_Icc.nullMeasurableSet
    refine hsub.ae_eq ?_
    filter_upwards with x
    by_cases hx : x ∈ Set.Icc (-lam) lam
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, yPlusFun, Set.indicator_of_mem (hsubI hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  have hwy_mem : MemLp ((Set.Icc (-lam) lam).indicator
      (fun x => (wyPlusCore lam x : ℂ))) 2 volume := by
    have hsub := (wyPlus_memLp lam hl).indicator (s := Set.Icc (-lam) lam) measurableSet_Icc.nullMeasurableSet
    refine hsub.ae_eq ?_
    filter_upwards with x
    by_cases hx : x ∈ Set.Icc (-lam) lam
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, wyPlusFun, Set.indicator_of_mem (hsubI hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  have hV_cont : ContinuousOn (fun x : ℝ => (potentialCoeff lam x : ℂ)) (Set.Icc (-lam) lam) :=
    Continuous.continuousOn (Complex.continuous_ofReal.comp (by unfold potentialCoeff; fun_prop))
  have hL_int : IntervalIntegrable (fun x => (yPlusCore lam x : ℂ) * (potentialCoeff lam x : ℂ))
      volume (-lam) lam :=
    intervalIntegrable_mul_continuous hle hy_mem hV_cont
  have hR_int : IntervalIntegrable (fun x => (wyPlusCore lam x : ℂ) * 1) volume (-lam) lam :=
    intervalIntegrable_mul_continuous hle hwy_mem (continuousOn_const (c := (1 : ℂ)))
  rw [← intervalIntegral.integral_sub hL_int hR_int]
  have hEq : (fun x : ℝ => (yPlusCore lam x : ℂ) * (potentialCoeff lam x : ℂ) - (wyPlusCore lam x : ℂ) * 1) =
      fun x : ℝ => (qPlusDerivCore lam x : ℂ) := by
    ext x; unfold wyPlusCore; push_cast; ring
  rw [hEq]
  have hint_q : IntervalIntegrable (fun x : ℝ => (qPlusDerivCore lam x : ℂ)) volume (-lam) lam :=
    (Continuous.continuousOn (Complex.continuous_ofReal.comp
      (by unfold qPlusDerivCore; fun_prop))).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
    (Continuous.continuousOn (Complex.continuous_ofReal.comp (by unfold qPlusCore; fun_prop)))
    (fun x _ => (hasDerivAt_qPlusCore hl (lam := lam) (x := x)).ofReal_comp) hint_q
  have hq_left : qPlusCore lam lam = -2 * lam := by
    unfold qPlusCore
    ring
  have hq_right : qPlusCore lam (-lam) = 2 * lam := by
    unfold qPlusCore
    ring
  rw [hftc]
  simp only [Function.comp_apply, hq_left, hq_right]
  push_cast
  have hl0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  field_simp [hl0]
  ring

theorem lagrangeGreen_betaMinus_yMinus (lam : ℝ) (hl : 0 < lam) :
    lagrangeGreen (prolateWMin lam) (betaMinusWMinDom lam hl) (yMinusWMinDom lam hl) =
      (-4 * lam ^ 3 : ℂ) := by
  dsimp only [lagrangeGreen]
  rw [wminAdjoint_eq_wmax (betaMinusWMinDom lam hl) (betaMinusL2_mem_WMax lam hl),
    wminAdjoint_eq_wmax (yMinusWMinDom lam hl) (yMinusL2_mem_WMax lam hl)]
  dsimp only [betaMinusWMinDom, yMinusWMinDom]
  rw [prolateWMax_apply_betaMinusL2 lam hl, prolateWMax_apply_yMinusL2 lam hl]
  rw [betaMinusImageL2_inner_eq_setIntegral, betaMinusL2_inner_eq_setIntegral]
  have hsubI : Set.Icc (-lam) lam ⊆ Set.Icc (-(2 * lam)) (2 * lam) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hle : -lam ≤ lam := by linarith
  have hleft :
      (∫ x in Set.Icc (-lam) lam,
        ⟪((2 * x + potentialCoeff lam x * x : ℝ) : ℂ), (yMinusL2 lam hl : ℝ → ℂ) x⟫_ℂ ∂volume) =
      ∫ x in (-lam)..lam, (yMinusCore lam x : ℂ) * ((2 * x + potentialCoeff lam x * x : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_ae measurableSet_Icc
    filter_upwards [yMinusL2_coeFn lam hl] with x hx hxs
    rw [RCLike.inner_apply, hx, yMinusFun, Set.indicator_of_mem (hsubI hxs), Complex.conj_ofReal]
  have hright :
      (∫ x in Set.Icc (-lam) lam,
        ⟪(x : ℂ), (wyMinusL2 lam hl : ℝ → ℂ) x⟫_ℂ ∂volume) =
      ∫ x in (-lam)..lam, (wyMinusCore lam x : ℂ) * (x : ℂ) := by
    rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_ae measurableSet_Icc
    filter_upwards [wyMinusL2_coeFn lam hl] with x hx hxs
    rw [RCLike.inner_apply, hx, wyMinusFun, Set.indicator_of_mem (hsubI hxs), Complex.conj_ofReal]
  rw [hleft, hright]
  have hy_mem : MemLp ((Set.Icc (-lam) lam).indicator
      (fun x => (yMinusCore lam x : ℂ))) 2 volume := by
    have hsub := (yMinus_memLp lam hl).indicator (s := Set.Icc (-lam) lam) measurableSet_Icc.nullMeasurableSet
    refine hsub.ae_eq ?_
    filter_upwards with x
    by_cases hx : x ∈ Set.Icc (-lam) lam
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, yMinusFun, Set.indicator_of_mem (hsubI hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  have hwy_mem : MemLp ((Set.Icc (-lam) lam).indicator
      (fun x => (wyMinusCore lam x : ℂ))) 2 volume := by
    have hsub := (wyMinus_memLp lam hl).indicator (s := Set.Icc (-lam) lam) measurableSet_Icc.nullMeasurableSet
    refine hsub.ae_eq ?_
    filter_upwards with x
    by_cases hx : x ∈ Set.Icc (-lam) lam
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, wyMinusFun, Set.indicator_of_mem (hsubI hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  have hW_cont : ContinuousOn (fun x : ℝ => ((2 * x + potentialCoeff lam x * x : ℝ) : ℂ))
      (Set.Icc (-lam) lam) :=
    Continuous.continuousOn (Complex.continuous_ofReal.comp (by unfold potentialCoeff; fun_prop))
  have hL_int : IntervalIntegrable
      (fun x => (yMinusCore lam x : ℂ) * ((2 * x + potentialCoeff lam x * x : ℝ) : ℂ))
      volume (-lam) lam :=
    intervalIntegrable_mul_continuous hle hy_mem hW_cont
  have hR_int : IntervalIntegrable
      (fun x => (wyMinusCore lam x : ℂ) * (x : ℂ)) volume (-lam) lam :=
    intervalIntegrable_mul_continuous hle hwy_mem
      (Continuous.continuousOn Complex.continuous_ofReal)
  rw [← intervalIntegral.integral_sub hL_int hR_int]
  let F : ℝ → ℂ := fun x =>
    ((x * qMinusCore lam x - (lam ^ 2 - x ^ 2) * yMinusCore lam x : ℝ) : ℂ)
  let G : ℝ → ℂ := fun x =>
    (yMinusCore lam x : ℂ) * ((2 * x + potentialCoeff lam x * x : ℝ) : ℂ) -
      (wyMinusCore lam x : ℂ) * (x : ℂ)
  have hintG : IntervalIntegrable G volume (-lam) lam := hL_int.sub hR_int
  have hcontF : ContinuousOn F (Set.Icc (-lam) lam) := by
    refine Continuous.continuousOn ?_
    have hqPlus : Continuous (qPlusCore lam) := by
      unfold qPlusCore
      exact (continuous_const.mul continuous_id).sub
        (((continuous_const.mul continuous_id).mul
          (continuous_const.sub (continuous_pow 2))).div_const _)
    have hq : Continuous (qMinusCore lam) := by
      have hEq : qMinusCore lam = fun x => (lam ^ 2 - x ^ 2) * yPlusCore lam x + x * qPlusCore lam x := rfl
      rw [hEq]
      exact (continuous_principal_mul_yPlusCore lam).add
        (continuous_id.mul hqPlus)
    exact Complex.continuous_ofReal.comp
      ((continuous_id.mul hq).sub (continuous_principal_mul_yMinusCore lam))
  have hderivF : ∀ x ∈ Set.Ioo (-lam) lam, HasDerivAt F (G x) x := by
    intro x hx
    have hq : HasDerivAt (qMinusCore lam) (qMinusDerivCore lam x) x :=
      hasDerivAt_qMinusCore hl hx.2.ne hx.1.ne'
    have hx_q : HasDerivAt (fun t => t * qMinusCore lam t)
        (1 * qMinusCore lam x + x * qMinusDerivCore lam x) x :=
      ((hasDerivAt_id x).mul hq).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hpy : HasDerivAt (fun t => (lam ^ 2 - t ^ 2) * yMinusCore lam t)
        (-2 * x * yMinusCore lam x + qMinusCore lam x) x :=
      hasDerivAt_principal_mul_yMinusCore hl hx.2.ne hx.1.ne'
    have hdiff := ((hx_q.sub hpy).ofReal_comp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
    refine hdiff.congr_deriv ?_
    dsimp only [G, wyMinusCore]
    push_cast
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcontF hderivF hintG
  rw [hftc]
  have hp_lam : lam ^ 2 - lam ^ 2 = 0 := sub_self _
  have hp_nlam : lam ^ 2 - (-lam) ^ 2 = 0 := by ring
  simp only [F, hp_lam, hp_nlam, zero_mul, sub_zero, qMinusCore, qPlusCore]
  push_cast
  ring

private theorem yPlusL2_even (lam : ℝ) (hl : 0 < lam) :
    reflectL2 (yPlusL2 lam hl) = yPlusL2 lam hl := by
  apply MeasureTheory.Lp.ext
  filter_upwards [reflectL2_coeFn (yPlusL2 lam hl), yPlusL2_coeFn lam hl,
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      (yPlusL2_coeFn lam hl)] with x h1 h2 h3
  have h3' : (yPlusL2 lam hl : ℝ → ℂ) (-x) = yPlusFun lam (-x) := h3
  rw [h1, h2, h3']
  by_cases hx : x ∈ Set.Icc (-(2 * lam)) (2 * lam)
  · have hnx : -x ∈ Set.Icc (-(2 * lam)) (2 * lam) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    dsimp only [yPlusFun]
    rw [Set.indicator_of_mem hnx, Set.indicator_of_mem hx, yPlusCore, yPlusCore]
    simp
  · have hnx : -x ∉ Set.Icc (-(2 * lam)) (2 * lam) := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
    dsimp only [yPlusFun]
    rw [Set.indicator_of_notMem hnx, Set.indicator_of_notMem hx]

private theorem wyPlusL2_even (lam : ℝ) (hl : 0 < lam) :
    reflectL2 (wyPlusL2 lam hl) = wyPlusL2 lam hl := by
  apply MeasureTheory.Lp.ext
  filter_upwards [reflectL2_coeFn (wyPlusL2 lam hl), wyPlusL2_coeFn lam hl,
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      (wyPlusL2_coeFn lam hl)] with x h1 h2 h3
  have h3' : (wyPlusL2 lam hl : ℝ → ℂ) (-x) = wyPlusFun lam (-x) := h3
  rw [h1, h2, h3']
  by_cases hx : x ∈ Set.Icc (-(2 * lam)) (2 * lam)
  · have hnx : -x ∈ Set.Icc (-(2 * lam)) (2 * lam) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    dsimp only [wyPlusFun]
    rw [Set.indicator_of_mem hnx, Set.indicator_of_mem hx,
      wyPlusCore, wyPlusCore, qPlusDerivCore, qPlusDerivCore, potentialCoeff, potentialCoeff,
      yPlusCore, yPlusCore]
    simp
  · have hnx : -x ∉ Set.Icc (-(2 * lam)) (2 * lam) := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
    dsimp only [wyPlusFun]
    rw [Set.indicator_of_notMem hnx, Set.indicator_of_notMem hx]

private theorem yMinusL2_odd (lam : ℝ) (hl : 0 < lam) :
    reflectL2 (yMinusL2 lam hl) = -yMinusL2 lam hl := by
  apply MeasureTheory.Lp.ext
  filter_upwards [reflectL2_coeFn (yMinusL2 lam hl), MeasureTheory.Lp.coeFn_neg (yMinusL2 lam hl),
    yMinusL2_coeFn lam hl,
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      (yMinusL2_coeFn lam hl)] with x h1 hneg h2 h3
  have h3' : (yMinusL2 lam hl : ℝ → ℂ) (-x) = yMinusFun lam (-x) := h3
  rw [h1, hneg, Pi.neg_apply, h2, h3']
  by_cases hx : x ∈ Set.Icc (-(2 * lam)) (2 * lam)
  · have hnx : -x ∈ Set.Icc (-(2 * lam)) (2 * lam) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    dsimp only [yMinusFun]
    rw [Set.indicator_of_mem hnx, Set.indicator_of_mem hx,
      yMinusCore, yMinusCore, yPlusCore, yPlusCore]
    push_cast
    simp
  · have hnx : -x ∉ Set.Icc (-(2 * lam)) (2 * lam) := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
    dsimp only [yMinusFun]
    rw [Set.indicator_of_notMem hnx, Set.indicator_of_notMem hx, neg_zero]

private theorem wyMinusL2_odd (lam : ℝ) (hl : 0 < lam) :
    reflectL2 (wyMinusL2 lam hl) = -wyMinusL2 lam hl := by
  apply MeasureTheory.Lp.ext
  filter_upwards [reflectL2_coeFn (wyMinusL2 lam hl), MeasureTheory.Lp.coeFn_neg (wyMinusL2 lam hl),
    wyMinusL2_coeFn lam hl,
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      (wyMinusL2_coeFn lam hl)] with x h1 hneg h2 h3
  have h3' : (wyMinusL2 lam hl : ℝ → ℂ) (-x) = wyMinusFun lam (-x) := h3
  rw [h1, hneg, Pi.neg_apply, h2, h3']
  by_cases hx : x ∈ Set.Icc (-(2 * lam)) (2 * lam)
  · have hnx : -x ∈ Set.Icc (-(2 * lam)) (2 * lam) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    dsimp only [wyMinusFun]
    rw [Set.indicator_of_mem hnx, Set.indicator_of_mem hx,
      wyMinusCore, wyMinusCore, qMinusDerivCore, qMinusDerivCore, qPlusCore, qPlusCore,
      qPlusDerivCore, qPlusDerivCore, potentialCoeff, potentialCoeff,
      yMinusCore, yMinusCore, yPlusCore, yPlusCore]
    push_cast
    simp
    ring
  · have hnx : -x ∉ Set.Icc (-(2 * lam)) (2 * lam) := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
    dsimp only [wyMinusFun]
    rw [Set.indicator_of_notMem hnx, Set.indicator_of_notMem hx, neg_zero]

private theorem lagrangeGreen_eq_zero_of_even_odd {lam : ℝ}
    (u v : (prolateWMin lam)†.domain)
    (hu : (u : L²) ∈ (prolateWMax lam).domain)
    (hv : (v : L²) ∈ (prolateWMax lam).domain)
    (hu_even : reflectL2 (u : L²) = u)
    (hWu_even : reflectL2 (prolateWMax lam ⟨(u : L²), hu⟩) = prolateWMax lam ⟨(u : L²), hu⟩)
    (hv_odd : reflectL2 (v : L²) = -(v : L²))
    (hWv_odd : reflectL2 (prolateWMax lam ⟨(v : L²), hv⟩) = -prolateWMax lam ⟨(v : L²), hv⟩) :
    lagrangeGreen (prolateWMin lam) u v = 0 := by
  simp only [lagrangeGreen]
  rw [wminAdjoint_eq_wmax u hu, wminAdjoint_eq_wmax v hv]
  rw [inner_eq_zero_of_even_odd hWu_even hv_odd, inner_eq_zero_of_even_odd hu_even hWv_odd,
    sub_self]

/-! ## 4. Smooth cutoff pairings proving `Ω(β̂₊, y₊) = 0` and `Ω(β̂₋, y₋) = 0` -/

def expInt (a b : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in a..b, Complex.exp (↑(-2 * Real.pi * t * x) * Complex.I) * g t

private theorem hasDerivAt_expInt {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Set.Icc a b)) (x₀ : ℝ) :
    HasDerivAt (expInt a b g)
      (expInt a b (fun t => (-2 * Real.pi * Complex.I * (t : ℂ)) * g t) x₀) x₀ := by
  let F : ℝ → ℝ → ℂ := fun x t => Complex.exp (↑(-2 * Real.pi * t * x) * Complex.I) * g t
  let F' : ℝ → ℝ → ℂ := fun x t =>
    Complex.exp (↑(-2 * Real.pi * t * x) * Complex.I) *
      ((-2 * Real.pi * Complex.I * (t : ℂ)) * g t)
  let bound : ℝ → ℝ := fun t => ‖(-2 * Real.pi * Complex.I * (t : ℂ)) * g t‖
  have hcont_exp : ∀ x : ℝ, Continuous (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * x) * Complex.I)) :=
    fun x => Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul
        continuous_const)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict (Ι a b)) := by
    refine Filter.Eventually.of_forall fun x => ?_
    have hcont : ContinuousOn (F x) (Set.Icc a b) := (hcont_exp x).continuousOn.mul hg
    rw [Set.uIoc_of_le hab]
    exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (F x₀) volume a b :=
    ((hcont_exp x₀).continuousOn.mul hg).intervalIntegrable_of_Icc hab
  have hcont_lin : Continuous (fun t : ℝ => -2 * Real.pi * Complex.I * (t : ℂ)) :=
    continuous_const.mul Complex.continuous_ofReal
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Ι a b)) := by
    have hcont : ContinuousOn (F' x₀) (Set.Icc a b) :=
      ((hcont_exp x₀).continuousOn).mul (hcont_lin.continuousOn.mul hg)
    have hcont' : ContinuousOn (F' x₀) (Ι a b) := by
      rw [Set.uIoc_of_le hab]
      exact hcont.mono Set.Ioc_subset_Icc_self
    exact hcont'.aestronglyMeasurable measurableSet_uIoc
  have h_bound : ∀ᵐ t ∂volume, t ∈ Ι a b → ∀ x ∈ (Set.univ : Set ℝ), ‖F' x t‖ ≤ bound t := by
    refine Filter.Eventually.of_forall fun t _ x _ => ?_
    simp only [F', bound, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  have hbound_int : IntervalIntegrable bound volume a b :=
    (hcont_lin.continuousOn.mul hg).norm.intervalIntegrable_of_Icc hab
  have h_diff : ∀ᵐ t ∂volume, t ∈ Ι a b →
      ∀ x ∈ (Set.univ : Set ℝ), HasDerivAt (fun y => F y t) (F' x t) x := by
    refine Filter.Eventually.of_forall fun t _ x _ => ?_
    have h0 : HasDerivAt (fun y : ℝ => ((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I * (y : ℂ))
        (((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt).const_mul (((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    have harg : HasDerivAt (fun y : ℝ => ↑(-2 * Real.pi * t * y) * Complex.I)
        (-2 * Real.pi * Complex.I * (t : ℂ)) x := by
      refine (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
      · push_cast; ring
      · push_cast; ring
    refine (harg.cexp.mul_const (g t)).congr_deriv ?_
    dsimp only [F']
    ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    Filter.univ_mem hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

private theorem expInt_contDiff_nat {a b : ℝ} (hab : a ≤ b) :
    ∀ (n : ℕ) (g : ℝ → ℂ), ContinuousOn g (Set.Icc a b) → ContDiff ℝ n (expInt a b g) := by
  intro n
  induction n with
  | zero =>
      intro g hg
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
        (hasDerivAt_expInt hab hg x).continuousAt)
  | succ n ih =>
      intro g hg
      rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by norm_cast, contDiff_succ_iff_deriv]
      refine ⟨fun x => (hasDerivAt_expInt hab hg x).differentiableAt, fun h => by simp at h, ?_⟩
      have hderiv : deriv (expInt a b g) =
          expInt a b (fun t => (-2 * Real.pi * Complex.I * (t : ℂ)) * g t) := by
        ext x
        exact (hasDerivAt_expInt hab hg x).deriv
      rw [hderiv]
      exact ih _ ((continuous_const.mul Complex.continuous_ofReal).continuousOn.mul hg)

private theorem expInt_contDiff {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Set.Icc a b)) : ContDiff ℝ ∞ (expInt a b g) :=
  contDiff_infty.mpr fun n => expInt_contDiff_nat hab n g hg

private theorem deriv_expInt {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Set.Icc a b)) (x : ℝ) :
    deriv (expInt a b g) x =
      expInt a b (fun t => (-2 * Real.pi * Complex.I * (t : ℂ)) * g t) x :=
  (hasDerivAt_expInt hab hg x).deriv

def FPlus (lam : ℝ) : ℝ → ℂ := expInt (-lam) lam (fun _ => 1)
def FPlus1 (lam : ℝ) : ℝ → ℂ := expInt (-lam) lam (fun t => -2 * Real.pi * Complex.I * (t : ℂ))
def FPlus2 (lam : ℝ) : ℝ → ℂ := expInt (-lam) lam (fun t => (-2 * Real.pi * Complex.I * (t : ℂ)) ^ 2)
def FPlus3 (lam : ℝ) : ℝ → ℂ := expInt (-lam) lam (fun t => (-2 * Real.pi * Complex.I * (t : ℂ)) ^ 3)
def GPlus (lam : ℝ) : ℝ → ℂ := expInt (-lam) lam (fun t => (potentialCoeff lam t : ℂ))
def FMinus (lam : ℝ) : ℝ → ℂ := expInt (-lam) lam (fun t => (t : ℂ))
def GMinus (lam : ℝ) : ℝ → ℂ :=
  expInt (-lam) lam (fun t => ((2 * t + potentialCoeff lam t * t : ℝ) : ℂ))

private theorem hasDerivAt_FPlus {lam : ℝ} (hl : 0 < lam) (x : ℝ) :
    HasDerivAt (FPlus lam) (FPlus1 lam x) x := by
  have hle : -lam ≤ lam := by linarith [hl]
  simpa [FPlus, FPlus1] using hasDerivAt_expInt hle (g := fun _ => (1 : ℂ)) continuousOn_const x

private theorem hasDerivAt_FPlus1 {lam : ℝ} (hl : 0 < lam) (x : ℝ) :
    HasDerivAt (FPlus1 lam) (FPlus2 lam x) x := by
  have hle : -lam ≤ lam := by linarith [hl]
  have hg1 : ContinuousOn (fun t : ℝ => -2 * Real.pi * Complex.I * (t : ℂ)) (Set.Icc (-lam) lam) :=
    (continuous_const.mul Complex.continuous_ofReal).continuousOn
  refine (hasDerivAt_expInt hle hg1 x).congr_deriv ?_
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

private theorem hasDerivAt_FPlus2 {lam : ℝ} (hl : 0 < lam) (x : ℝ) :
    HasDerivAt (FPlus2 lam) (FPlus3 lam x) x := by
  have hle : -lam ≤ lam := by linarith [hl]
  have hg2 : ContinuousOn (fun t : ℝ => (-2 * Real.pi * Complex.I * (t : ℂ)) ^ 2) (Set.Icc (-lam) lam) :=
    ((continuous_const.mul Complex.continuous_ofReal).pow 2).continuousOn
  refine (hasDerivAt_expInt hle hg2 x).congr_deriv ?_
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

private theorem deriv_FPlus_eq {lam : ℝ} (hl : 0 < lam) :
    deriv (FPlus lam) = FPlus1 lam :=
  funext fun x => (hasDerivAt_FPlus hl x).deriv

private theorem deriv_FPlus1_eq {lam : ℝ} (hl : 0 < lam) :
    deriv (FPlus1 lam) = FPlus2 lam :=
  funext fun x => (hasDerivAt_FPlus1 hl x).deriv

private theorem deriv_FPlus2_eq {lam : ℝ} (hl : 0 < lam) :
    deriv (FPlus2 lam) = FPlus3 lam :=
  funext fun x => (hasDerivAt_FPlus2 hl x).deriv

private theorem x_mul_FPlus (lam : ℝ) (hl : 0 < lam) (x : ℝ) :
    (x : ℂ) * FPlus lam x = (Real.sin (2 * Real.pi * lam * x) / Real.pi : ℂ) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have hle : -lam ≤ lam := by linarith [hl]
  let c : ℂ := ((-2 * Real.pi * x : ℝ) : ℂ) * Complex.I
  have hc0 : c ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hx0))
      Complex.I_ne_zero
  have hderiv : ∀ t ∈ Set.uIcc (-lam) lam,
      HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c)
        (Complex.exp (↑(-2 * Real.pi * t * x) * Complex.I) * 1) t := by
    intro t _
    have h0 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt).const_mul c
    refine ((h0.cexp).div_const c).congr_deriv ?_
    rw [mul_one, mul_div_cancel_right₀ _ hc0]
    congr 1
    dsimp only [c]
    push_cast
    ring
  have hint : IntervalIntegrable
      (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * x) * Complex.I) * 1) volume (-lam) lam := by
    have hcont : Continuous (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * x) * Complex.I) * (1 : ℂ)) :=
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const)).mul
        continuous_const
    exact hcont.continuousOn.intervalIntegrable_of_Icc hle
  have hftc : FPlus lam x =
      Complex.exp (c * (lam : ℂ)) / c - Complex.exp (c * ((-lam : ℝ) : ℂ)) / c := by
    simpa [FPlus, expInt] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc]
  have harg1 : c * (lam : ℂ) = ((-(2 * Real.pi * lam * x) : ℝ) : ℂ) * Complex.I := by
    dsimp only [c]; push_cast; ring
  have harg2 : c * ((-lam : ℝ) : ℂ) = ((2 * Real.pi * lam * x : ℝ) : ℂ) * Complex.I := by
    dsimp only [c]; push_cast; ring
  rw [harg1, harg2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
    Real.cos_neg, Real.sin_neg]
  have hcx : c = (x : ℂ) * (-2 * Real.pi * Complex.I) := by
    dsimp only [c]; push_cast; ring
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hx0C : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  rw [hcx]
  push_cast
  field_simp [hpi0, hx0C, Complex.I_ne_zero]
  ring

private theorem GPlus_eq_FPlus2 (lam : ℝ) (y : ℝ) :
    GPlus lam y = -((lam : ℂ) ^ 2) * FPlus2 lam y := by
  rw [GPlus, FPlus2, expInt, expInt, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  have hcast : (↑(-2 * Real.pi * t * y) : ℂ) = -2 * Real.pi * (t : ℂ) * (y : ℂ) := by
    push_cast; ring
  rw [potentialCoeff, hcast]
  push_cast
  linear_combination Complex.exp (-2 * Real.pi * (t : ℂ) * (y : ℂ) * Complex.I) *
    (2 * Real.pi * (lam : ℂ) * (t : ℂ)) ^ 2 * Complex.I_sq

private theorem FPlus_ode_relation (lam : ℝ) (hl : 0 < lam) (y : ℝ) :
    (y : ℂ) * FPlus2 lam y + 2 * FPlus1 lam y +
      (2 * Real.pi * lam : ℂ) ^ 2 * (y : ℂ) * FPlus lam y = 0 := by
  have hstep1 : ∀ s : ℝ, FPlus lam s + (s : ℂ) * FPlus1 lam s =
      (2 * lam * Real.cos (2 * Real.pi * lam * s) : ℂ) := by
    intro s
    have hL : HasDerivAt (fun t : ℝ => (t : ℂ) * FPlus lam t)
        (1 * FPlus lam s + (s : ℂ) * FPlus1 lam s) s :=
      ((Complex.ofRealCLM.hasDerivAt).mul (hasDerivAt_FPlus hl s)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    have hR : HasDerivAt (fun t : ℝ => (Real.sin (2 * Real.pi * lam * t) / Real.pi : ℂ))
        ((2 * lam * Real.cos (2 * Real.pi * lam * s) : ℝ) : ℂ) s := by
      have hs : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * lam * t) / Real.pi)
          (Real.cos (2 * Real.pi * lam * s) * (2 * Real.pi * lam) / Real.pi) s := by
        have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * lam * t) (2 * Real.pi * lam) s := by
          simpa using ((hasDerivAt_id s).const_mul (2 * Real.pi * lam))
        exact hlin.sin.div_const Real.pi
      have hsimp : Real.cos (2 * Real.pi * lam * s) * (2 * Real.pi * lam) / Real.pi =
          2 * lam * Real.cos (2 * Real.pi * lam * s) := by
        field_simp [Real.pi_ne_zero]
      rw [hsimp] at hs
      exact hs.ofReal_comp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by push_cast; rfl)
    have heqFun : (fun t : ℝ => (t : ℂ) * FPlus lam t) =
        fun t : ℝ => (Real.sin (2 * Real.pi * lam * t) / Real.pi : ℂ) :=
      funext (x_mul_FPlus lam hl)
    rw [← heqFun] at hR
    simpa [one_mul] using hL.unique hR
  have hL : HasDerivAt (fun s : ℝ => FPlus lam s + (s : ℂ) * FPlus1 lam s)
      (FPlus1 lam y + (1 * FPlus1 lam y + (y : ℂ) * FPlus2 lam y)) y :=
    ((hasDerivAt_FPlus hl y).add (((Complex.ofRealCLM.hasDerivAt).mul (hasDerivAt_FPlus1 hl y)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hR : HasDerivAt (fun s : ℝ => (2 * lam * Real.cos (2 * Real.pi * lam * s) : ℂ))
      (((-(4 * Real.pi * lam ^ 2 * Real.sin (2 * Real.pi * lam * y)) : ℝ) : ℂ)) y := by
    have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * lam * s) (2 * Real.pi * lam) y := by
      simpa using ((hasDerivAt_id y).const_mul (2 * Real.pi * lam))
    have hc0 : HasDerivAt (fun s : ℝ => 2 * lam * Real.cos (2 * Real.pi * lam * s))
        (2 * lam * (-Real.sin (2 * Real.pi * lam * y) * (2 * Real.pi * lam))) y :=
      (hlin.cos.const_mul (2 * lam))
    have hc : HasDerivAt (fun s : ℝ => 2 * lam * Real.cos (2 * Real.pi * lam * s))
        (-(4 * Real.pi * lam ^ 2 * Real.sin (2 * Real.pi * lam * y))) y :=
      hc0.congr_deriv (by ring)
    exact hc.ofReal_comp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by push_cast; rfl)
  have heqFun : (fun s : ℝ => FPlus lam s + (s : ℂ) * FPlus1 lam s) =
      fun s : ℝ => (2 * lam * Real.cos (2 * Real.pi * lam * s) : ℂ) :=
    funext hstep1
  rw [← heqFun] at hR
  have heq := hL.unique hR
  have hsin := x_mul_FPlus lam hl y
  have hsin' : (Real.sin (2 * Real.pi * lam * y) : ℂ) =
      (Real.pi : ℂ) * ((y : ℂ) * FPlus lam y) := by
    rw [hsin]
    push_cast
    field_simp [Real.pi_ne_zero]
  have hmain : 2 * FPlus1 lam y + (y : ℂ) * FPlus2 lam y =
      -((2 * Real.pi * lam : ℂ) ^ 2) * (y : ℂ) * FPlus lam y := by
    calc
      2 * FPlus1 lam y + (y : ℂ) * FPlus2 lam y
        = FPlus1 lam y + (1 * FPlus1 lam y + (y : ℂ) * FPlus2 lam y) := by ring
      _ = ((-(4 * Real.pi * lam ^ 2 * Real.sin (2 * Real.pi * lam * y)) : ℝ) : ℂ) := heq
      _ = -(4 * (Real.pi : ℂ) * (lam : ℂ) ^ 2 * (Real.sin (2 * Real.pi * lam * y) : ℂ)) := by
            push_cast; ring
      _ = -(4 * (Real.pi : ℂ) * (lam : ℂ) ^ 2 * ((Real.pi : ℂ) * ((y : ℂ) * FPlus lam y))) := by
            rw [hsin']
      _ = -((2 * Real.pi * lam : ℂ) ^ 2) * (y : ℂ) * FPlus lam y := by ring
  linear_combination hmain

private theorem FPlus_ode (lam : ℝ) (hl : 0 < lam) (x : ℝ) :
    -(principalCoeff lam x : ℂ) * deriv (deriv (FPlus lam)) x +
        2 * (x : ℂ) * deriv (FPlus lam) x + (potentialCoeff lam x : ℂ) * FPlus lam x =
      GPlus lam x := by
  rw [deriv_FPlus_eq hl, deriv_FPlus1_eq hl, GPlus_eq_FPlus2]
  unfold principalCoeff potentialCoeff
  push_cast
  linear_combination (x : ℂ) * FPlus_ode_relation lam hl x

private theorem FMinus_ode (lam : ℝ) (hl : 0 < lam) (x : ℝ) :
    -(principalCoeff lam x : ℂ) * deriv (deriv (FMinus lam)) x +
        2 * (x : ℂ) * deriv (FMinus lam) x + (potentialCoeff lam x : ℂ) * FMinus lam x =
      GMinus lam x := by
  have hle : -lam ≤ lam := by linarith [hl]
  let c : ℂ := Complex.I / (2 * Real.pi)
  have hc_mul : c * (-2 * Real.pi * Complex.I) = 1 := by
    dsimp only [c]
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi0]
    simp [Complex.I_sq]
  have hFMinus_eq : FMinus lam = fun y => c * FPlus1 lam y := by
    ext y
    rw [FMinus, FPlus1, expInt, expInt, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    calc
      Complex.exp (↑(-2 * Real.pi * t * y) * Complex.I) * (t : ℂ)
        = (c * (-2 * Real.pi * Complex.I)) * (Complex.exp (↑(-2 * Real.pi * t * y) * Complex.I) * (t : ℂ)) := by
            rw [hc_mul, one_mul]
      _ = c * (Complex.exp (↑(-2 * Real.pi * t * y) * Complex.I) *
            (-2 * Real.pi * Complex.I * (t : ℂ))) := by ring
  have hd_FMinus : deriv (FMinus lam) = fun y => c * FPlus2 lam y := by
    ext y
    rw [hFMinus_eq]
    exact ((hasDerivAt_FPlus1 hl y).const_mul c).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl) |>.deriv
  have hdd_FMinus : deriv (deriv (FMinus lam)) x = c * FPlus3 lam x := by
    rw [hd_FMinus]
    exact ((hasDerivAt_FPlus2 hl x).const_mul c).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl) |>.deriv
  have hGMinus : GMinus lam x =
      2 * FMinus lam x - (lam : ℂ) ^ 2 * deriv (deriv (FMinus lam)) x := by
    rw [congrFun hFMinus_eq x, hdd_FMinus, GMinus, FPlus1, FPlus3, expInt, expInt, expInt,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub]
    · apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      have hpc : (↑(2 * t + potentialCoeff lam t * t) : ℂ) =
          2 * (t : ℂ) + (2 * Real.pi * (lam : ℂ) * (t : ℂ)) ^ 2 * (t : ℂ) := by
        rw [potentialCoeff]
        push_cast
        ring
      have hcube : c * (-2 * Real.pi * Complex.I * (t : ℂ)) ^ 3 =
          -(2 * Real.pi) ^ 2 * (t : ℂ) ^ 3 := by
        have h2p : (-2 * Real.pi * Complex.I * (t : ℂ)) ^ 2 = -(2 * Real.pi) ^ 2 * (t : ℂ) ^ 2 := by
          linear_combination (2 * Real.pi * (t : ℂ)) ^ 2 * Complex.I_sq
        calc
          c * (-2 * Real.pi * Complex.I * (t : ℂ)) ^ 3
            = (c * (-2 * Real.pi * Complex.I)) * (t : ℂ) * (-2 * Real.pi * Complex.I * (t : ℂ)) ^ 2 := by
                ring
          _ = 1 * (t : ℂ) * (-(2 * Real.pi) ^ 2 * (t : ℂ) ^ 2) := by rw [hc_mul, h2p]
          _ = -(2 * Real.pi) ^ 2 * (t : ℂ) ^ 3 := by ring
      have hc1 : c * (-2 * Real.pi * Complex.I * (t : ℂ)) = (t : ℂ) := by
        calc
          c * (-2 * Real.pi * Complex.I * (t : ℂ)) = (c * (-2 * Real.pi * Complex.I)) * (t : ℂ) := by ring
          _ = (t : ℂ) := by rw [hc_mul, one_mul]
      rw [hpc]
      linear_combination
        -2 * Complex.exp (↑(-2 * Real.pi * t * x) * Complex.I) * hc1 +
        (lam : ℂ) ^ 2 * Complex.exp (↑(-2 * Real.pi * t * x) * Complex.I) * hcube
    · have hcont : Continuous (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * x) * Complex.I) *
          (-2 * Real.pi * Complex.I * (t : ℂ))) :=
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const)).mul
          (continuous_const.mul Complex.continuous_ofReal)
      exact ((hcont.continuousOn.const_mul c).const_mul 2).intervalIntegrable_of_Icc hle
    · have hcont : Continuous (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * x) * Complex.I) *
          (-2 * Real.pi * Complex.I * (t : ℂ)) ^ 3) :=
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const)).mul
          ((continuous_const.mul Complex.continuous_ofReal).pow 3)
      exact ((hcont.continuousOn.const_mul c).const_mul ((lam : ℂ) ^ 2)).intervalIntegrable_of_Icc hle
  have hFPlus_eq2 : (x : ℂ) * FPlus3 lam x + 3 * FPlus2 lam x +
      (2 * Real.pi * lam : ℂ) ^ 2 * (x : ℂ) * FPlus1 lam x +
      (2 * Real.pi * lam : ℂ) ^ 2 * FPlus lam x = 0 := by
    have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x :=
      ((hasDerivAt_id x).ofReal_comp.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by simp)
    have ha := (hof.mul (hasDerivAt_FPlus2 hl x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
    have hb := (hasDerivAt_FPlus1 hl x).const_mul (2 : ℂ)
    have hc := ((hof.mul (hasDerivAt_FPlus hl x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)).const_mul ((2 * Real.pi * lam : ℂ) ^ 2)
    have hL : HasDerivAt (fun y : ℝ =>
        (y : ℂ) * FPlus2 lam y + 2 * FPlus1 lam y +
          (2 * Real.pi * lam : ℂ) ^ 2 * (y : ℂ) * FPlus lam y)
        ((1 * FPlus2 lam x + (x : ℂ) * FPlus3 lam x) + 2 * FPlus2 lam x +
          (2 * Real.pi * lam : ℂ) ^ 2 * (1 * FPlus lam x + (x : ℂ) * FPlus1 lam x)) x :=
      ((ha.add hb).add hc).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        dsimp only [Pi.add_apply, Pi.mul_apply]
        ring) |>.congr_deriv (by ring)
    have hfun : (fun y : ℝ => (y : ℂ) * FPlus2 lam y + 2 * FPlus1 lam y +
        (2 * Real.pi * lam : ℂ) ^ 2 * (y : ℂ) * FPlus lam y) = fun _ => 0 :=
      funext (FPlus_ode_relation lam hl)
    rw [hfun] at hL
    have heq := hL.unique (hasDerivAt_const x 0)
    linear_combination heq
  rw [hGMinus, congrFun hFMinus_eq x, congrFun hd_FMinus x, hdd_FMinus]
  unfold principalCoeff potentialCoeff
  push_cast
  linear_combination c * (x : ℂ) * hFPlus_eq2 - c * FPlus_ode_relation lam hl x

def chiBump (lam : ℝ) (hl : 0 < lam) : ContDiffBump (0 : ℝ) where
  rIn := 2 * lam + 1
  rOut := 2 * lam + 2
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

private def cutoffFun (lam : ℝ) (hl : 0 < lam) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (chiBump lam hl x : ℂ) * φ x

private theorem cutoffFun_hasCompactSupport (lam : ℝ) (hl : 0 < lam) (φ : ℝ → ℂ) :
    HasCompactSupport (cutoffFun lam hl φ) := by
  have h1 : HasCompactSupport (fun x : ℝ => (chiBump lam hl x : ℂ)) :=
    (chiBump lam hl).hasCompactSupport.comp_left Complex.ofReal_zero
  exact h1.mul_right

private theorem cutoffFun_contDiff (lam : ℝ) (hl : 0 < lam) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (cutoffFun lam hl φ) :=
  (Complex.ofRealCLM.contDiff.comp (chiBump lam hl).contDiff).mul hφ

def cutoffSchwartz (lam : ℝ) (hl : 0 < lam) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) : 𝓢 :=
  (cutoffFun_hasCompactSupport lam hl φ).toSchwartzMap (cutoffFun_contDiff lam hl φ hφ)

theorem cutoffSchwartz_eq_on_Ioo (lam : ℝ) (hl : 0 < lam) (φ : ℝ → ℂ)
    (hφ : ContDiff ℝ ∞ φ) {x : ℝ} (hx : x ∈ Set.Ioo (-(2 * lam + 1)) (2 * lam + 1)) :
    cutoffSchwartz lam hl φ hφ x = φ x := by
  have hmem : x ∈ Metric.closedBall (0 : ℝ) (chiBump lam hl).rIn := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    change -(2 * lam + 1) ≤ x ∧ x ≤ 2 * lam + 1
    exact ⟨hx.1.le, hx.2.le⟩
  simp [cutoffSchwartz, cutoffFun, (chiBump lam hl).one_of_mem_closedBall hmem]

theorem prolateSchwartz_cutoffSchwartz_eq_on_Ioo (lam : ℝ) (hl : 0 < lam)
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ)
    {x : ℝ} (hx : x ∈ Set.Ioo (-(2 * lam + 1)) (2 * lam + 1)) :
    prolateSchwartz lam (cutoffSchwartz lam hl φ hφ) x =
      -(principalCoeff lam x : ℂ) * deriv (deriv φ) x +
        2 * (x : ℂ) * deriv φ x + (potentialCoeff lam x : ℂ) * φ x := by
  have hev : (cutoffSchwartz lam hl φ hφ : ℝ → ℂ) =ᶠ[𝓝 x] φ := by
    have hball : x ∈ Metric.ball (0 : ℝ) (chiBump lam hl).rIn := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      change -(2 * lam + 1) < x ∧ x < 2 * lam + 1
      exact hx
    filter_upwards [(chiBump lam hl).eventuallyEq_one_of_mem_ball hball] with y hy
    simp [cutoffSchwartz, cutoffFun, hy]
  have hev_deriv : deriv (cutoffSchwartz lam hl φ hφ : ℝ → ℂ) =ᶠ[𝓝 x] deriv φ :=
    hev.deriv
  rw [prolateSchwartz_apply_explicit lam (cutoffSchwartz lam hl φ hφ) x,
    hev.eq_of_nhds, hev_deriv.eq_of_nhds, hev_deriv.deriv_eq]

private def chiMulL2 (lam : ℝ) (hl : 0 < lam) (v : L²) : L² :=
  MemLp.toLp (fun x : ℝ => (chiBump lam hl x : ℂ) * v x) <| by
    refine (MeasureTheory.Lp.memLp v).mono ?_ ?_
    · exact ((Complex.continuous_ofReal.comp (chiBump lam hl).continuous).aestronglyMeasurable).mul
        (MeasureTheory.Lp.memLp v).aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (chiBump lam hl).nonneg]
      calc
        chiBump lam hl x * ‖v x‖ ≤ 1 * ‖v x‖ :=
          mul_le_mul_of_nonneg_right (chiBump lam hl).le_one (norm_nonneg _)
        _ = ‖v x‖ := one_mul _

private theorem chiMulL2_coeFn (lam : ℝ) (hl : 0 < lam) (v : L²) :
    (chiMulL2 lam hl v : ℝ → ℂ) =ᵐ[volume] fun x : ℝ => (chiBump lam hl x : ℂ) * v x :=
  MemLp.coeFn_toLp _

private theorem inner_chiMulL2_of_Icc (lam : ℝ) (hl : 0 < lam) {v w : L²}
    {w₀ : ℝ → ℂ} (hw_ae : (w : ℝ → ℂ) =ᵐ[volume] (Set.Icc (-(2 * lam)) (2 * lam)).indicator w₀) :
    ⟪chiMulL2 lam hl v, w⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [chiMulL2_coeFn lam hl v, hw_ae] with x hcv hxw
  rw [hcv, RCLike.inner_apply, RCLike.inner_apply]
  by_cases hx : x ∈ Set.Icc (-(2 * lam)) (2 * lam)
  · have hmem : x ∈ Metric.closedBall (0 : ℝ) (chiBump lam hl).rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
      change -(2 * lam + 1) ≤ x ∧ x ≤ 2 * lam + 1
      constructor <;> linarith [hx.1, hx.2]
    rw [(chiBump lam hl).one_of_mem_closedBall hmem]
    simp
  · rw [hxw, Set.indicator_of_notMem hx]
    simp

private theorem chiMulL2_fourier_eq_cutoff (lam : ℝ) (hl : 0 < lam)
    (u₀ : ℝ → ℂ) (hu_cont : ContinuousOn u₀ (Set.Icc (-lam) lam))
    (u : L²) (hu_ae : (u : ℝ → ℂ) =ᵐ[volume] (Set.Icc (-lam) lam).indicator u₀) :
    chiMulL2 lam hl (𝓕 u) =
      schwartzToL2 (cutoffSchwartz lam hl (expInt (-lam) lam u₀)
        (expInt_contDiff (by linarith) hu_cont)) := by
  have hle : -lam ≤ lam := by linarith
  let φ : 𝓢 := cutoffSchwartz lam hl (expInt (-lam) lam u₀) (expInt_contDiff hle hu_cont)
  let d : L² := chiMulL2 lam hl (𝓕 u) - schwartzToL2 φ
  have horth : ∀ g : 𝓢, ⟪d, schwartzToL2 g⟫_ℂ = 0 := by
    intro g
    rw [inner_sub_left, sub_eq_zero]
    let χg : 𝓢 := cutoffSchwartz lam hl g g.smooth'
    have h1 : ⟪chiMulL2 lam hl (𝓕 u), schwartzToL2 g⟫_ℂ = ⟪𝓕 u, schwartzToL2 χg⟫_ℂ := by
      rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      have hcg : (schwartzToL2 g : ℝ → ℂ) =ᵐ[volume] fun x => g x := g.coeFn_toLp 2 volume
      have hcxg : (schwartzToL2 χg : ℝ → ℂ) =ᵐ[volume] fun x => χg x := χg.coeFn_toLp 2 volume
      filter_upwards [chiMulL2_coeFn lam hl (𝓕 u), hcg, hcxg] with x hcv hg hxig
      rw [hcv, hg, hxig, RCLike.inner_apply, RCLike.inner_apply]
      simp only [χg, cutoffSchwartz, cutoffFun, HasCompactSupport.toSchwartzMap_toFun]
      rw [map_mul, Complex.conj_ofReal]
      ring
    have h2 : ⟪𝓕 u, schwartzToL2 χg⟫_ℂ = ⟪u, schwartzToL2 (𝓕⁻ χg)⟫_ℂ := by
      calc
        ⟪𝓕 u, schwartzToL2 χg⟫_ℂ
          = ⟪𝓕 u, 𝓕 (schwartzToL2 (𝓕⁻ χg))⟫_ℂ := by
              congr 1
              change schwartzToL2 χg = 𝓕 ((𝓕⁻ χg).toLp 2)
              rw [← SchwartzMap.toLp_fourierInv_eq, FourierTransform.fourier_fourierInv_eq]
              rfl
        _ = ⟪u, schwartzToL2 (𝓕⁻ χg)⟫_ℂ := MeasureTheory.Lp.inner_fourier_eq u _
    have h3 : ⟪u, schwartzToL2 (𝓕⁻ χg)⟫_ℂ = ⟪schwartzToL2 φ, schwartzToL2 g⟫_ℂ := by
      have hu_int : Integrable (fun t : ℝ => (Set.Icc (-lam) lam).indicator u₀ t) volume :=
        (hu_cont.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
      have hLHS : ⟪u, schwartzToL2 (𝓕⁻ χg)⟫_ℂ =
          ∫ t : ℝ, star ((Set.Icc (-lam) lam).indicator u₀ t) *
            (∫ x : ℝ, Complex.exp (↑(2 * Real.pi * t * x) * Complex.I) * χg x) := by
        rw [MeasureTheory.L2.inner_def]
        apply integral_congr_ae
        have hcoeInv : (schwartzToL2 (𝓕⁻ χg) : ℝ → ℂ) =ᵐ[volume] fun t => (𝓕⁻ χg) t :=
          (𝓕⁻ χg).coeFn_toLp 2 volume
        filter_upwards [hu_ae, hcoeInv] with t htu htg
        rw [htu, htg, RCLike.inner_apply]
        rw [starRingEnd_apply]
        have hF : (𝓕⁻ χg) t =
            ∫ x : ℝ, Complex.exp (↑(2 * Real.pi * t * x) * Complex.I) * χg x := by
          have hinv_eq : (𝓕⁻ χg) t = (𝓕 χg) (-t) := by
            change (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
              (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv (𝓕 χg)) t = (𝓕 χg) (-t)
            simp
          rw [hinv_eq, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          simp only [smul_eq_mul]
          congr 1
          push_cast
          ring_nf
        rw [hF, mul_comm]
      have hFub_int : Integrable
          (fun p : ℝ × ℝ => star ((Set.Icc (-lam) lam).indicator u₀ p.1) *
            (Complex.exp (↑(2 * Real.pi * p.1 * p.2) * Complex.I) * χg p.2))
          (volume.prod volume) := by
        have hprod := hu_int.norm.mul_prod (SchwartzMap.integrable (μ := volume) χg).norm
        refine hprod.mono ?_ ?_
        · refine AEStronglyMeasurable.mul ?_ ?_
          · exact (continuous_star.comp_aestronglyMeasurable
              hu_int.aestronglyMeasurable).comp_fst
          · have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ =>
                Complex.exp (↑(2 * Real.pi * p.1 * p.2) * Complex.I)) (volume.prod volume) :=
              (Complex.continuous_exp.comp
                ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)).aestronglyMeasurable
            exact hm1.mul (χg.continuous.aestronglyMeasurable.comp_snd)
        · filter_upwards with p
          simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, norm_star, one_mul, norm_norm, le_refl]
      have hRHS_fub :
          (∫ t : ℝ, star ((Set.Icc (-lam) lam).indicator u₀ t) *
            (∫ x : ℝ, Complex.exp (↑(2 * Real.pi * t * x) * Complex.I) * χg x)) =
          ∫ x : ℝ,
            (∫ t : ℝ, star ((Set.Icc (-lam) lam).indicator u₀ t) *
              Complex.exp (↑(2 * Real.pi * t * x) * Complex.I)) * χg x := by
        calc
          (∫ t : ℝ, star ((Set.Icc (-lam) lam).indicator u₀ t) *
              (∫ x : ℝ, Complex.exp (↑(2 * Real.pi * t * x) * Complex.I) * χg x))
            = ∫ t : ℝ, ∫ x : ℝ, star ((Set.Icc (-lam) lam).indicator u₀ t) *
                (Complex.exp (↑(2 * Real.pi * t * x) * Complex.I) * χg x) := by
                  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
                  exact (integral_const_mul _ _).symm
          _ = ∫ x : ℝ, ∫ t : ℝ, star ((Set.Icc (-lam) lam).indicator u₀ t) *
                (Complex.exp (↑(2 * Real.pi * t * x) * Complex.I) * χg x) :=
              MeasureTheory.integral_integral_swap hFub_int
          _ = ∫ x : ℝ,
                (∫ t : ℝ, star ((Set.Icc (-lam) lam).indicator u₀ t) *
                  Complex.exp (↑(2 * Real.pi * t * x) * Complex.I)) * χg x := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
              simp_rw [← mul_assoc]
              exact integral_mul_const _ _
      have hconj_int : ∀ x : ℝ,
          (∫ t : ℝ, star ((Set.Icc (-lam) lam).indicator u₀ t) *
            Complex.exp (↑(2 * Real.pi * t * x) * Complex.I)) =
          star (expInt (-lam) lam u₀ x) := by
        intro x
        have hI : (∫ t : ℝ, star ((Set.Icc (-lam) lam).indicator u₀ t) *
              Complex.exp (↑(2 * Real.pi * t * x) * Complex.I)) =
            ∫ t in (-lam)..lam,
              starRingEnd ℂ (Complex.exp (↑(-2 * Real.pi * t * x) * Complex.I) * u₀ t) := by
          rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc,
            ← integral_indicator measurableSet_Icc]
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          by_cases ht : t ∈ Set.Icc (-lam) lam
          · simp only [Set.indicator_of_mem ht, map_mul, ← Complex.exp_conj, Complex.star_def]
            have hconj : starRingEnd ℂ (↑(-2 * Real.pi * t * x) * Complex.I) =
                ↑(2 * Real.pi * t * x) * Complex.I := by
              rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
              push_cast
              ring
            rw [← map_mul, hconj, starRingEnd_apply, mul_comm]
          · simp [ht]
        rw [hI, Complex.star_def, expInt, intervalIntegral.integral_of_le hle,
          intervalIntegral.integral_of_le hle, integral_conj]
      rw [hLHS, hRHS_fub, MeasureTheory.L2.inner_def]
      refine (integral_congr_ae (Filter.Eventually.of_forall fun x => by
        rw [hconj_int x])).trans ?_
      apply integral_congr_ae
      have hcφ : (schwartzToL2 φ : ℝ → ℂ) =ᵐ[volume] fun x => φ x := φ.coeFn_toLp 2 volume
      have hcg : (schwartzToL2 g : ℝ → ℂ) =ᵐ[volume] fun x => g x := g.coeFn_toLp 2 volume
      filter_upwards [hcφ, hcg] with x hφx hgx
      rw [hφx, hgx, RCLike.inner_apply]
      simp only [φ, χg, cutoffSchwartz, cutoffFun, HasCompactSupport.toSchwartzMap_toFun]
      rw [map_mul, Complex.conj_ofReal]
      rw [starRingEnd_apply]
      ring
    exact h1.trans (h2.trans h3)
  have hdense := SchwartzMap.denseRange_toLpCLM (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top (E := ℝ) (F := ℂ)
  have hclosed : _root_.IsClosed {x : L² | ⟪d, x⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hall : ∀ x : L², ⟪d, x⟫_ℂ = 0 :=
    fun x => hdense.induction_on x hclosed horth
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall d))

theorem lagrangeGreen_betaPlusHat_yPlus (lam : ℝ) (hl : 0 < lam) :
    lagrangeGreen (prolateWMin lam) (betaPlusHatWMinDom lam hl) (yPlusWMinDom lam hl) = 0 := by
  have hle : -lam ≤ lam := by linarith
  have hgV : ContinuousOn (fun t : ℝ => (potentialCoeff lam t : ℂ)) (Set.Icc (-lam) lam) :=
    Continuous.continuousOn (Complex.continuous_ofReal.comp (by unfold potentialCoeff; fun_prop))
  let φ : 𝓢 := cutoffSchwartz lam hl (FPlus lam) (expInt_contDiff hle continuousOn_const)
  let ψ : 𝓢 := cutoffSchwartz lam hl (GPlus lam) (expInt_contDiff hle hgV)
  have hF_eq : chiMulL2 lam hl (betaPlusHatL2 lam) = schwartzToL2 φ := by
    rw [betaPlusHatL2]
    exact chiMulL2_fourier_eq_cutoff lam hl (fun _ => 1) continuousOn_const
      (betaPlusL2 lam) (betaPlusL2_coeFn lam)
  have hG_eq : chiMulL2 lam hl (𝓕 (betaPlusImageL2 lam hl)) = schwartzToL2 ψ :=
    chiMulL2_fourier_eq_cutoff lam hl (fun t => (potentialCoeff lam t : ℂ)) hgV
      (betaPlusImageL2 lam hl) (betaPlusImageL2_coeFn lam hl)
  have hterm1 :
      ⟪𝓕 (betaPlusImageL2 lam hl), yPlusL2 lam hl⟫_ℂ =
        ⟪prolateSchwartzToL2 lam φ, yPlusL2 lam hl⟫_ℂ := by
    rw [← inner_chiMulL2_of_Icc lam hl (yPlusL2_coeFn lam hl), hG_eq]
    rw [← inner_conj_symm, ← inner_conj_symm (prolateSchwartzToL2 lam φ),
      yPlusL2_inner_eq_setIntegral, yPlusL2_inner_eq_setIntegral]
    congr 1
    apply setIntegral_congr_ae measurableSet_Icc
    have hcψ : (schwartzToL2 ψ : ℝ → ℂ) =ᵐ[volume] fun x => ψ x := ψ.coeFn_toLp 2 volume
    have hcφ : (prolateSchwartzToL2 lam φ : ℝ → ℂ) =ᵐ[volume]
        fun x => prolateSchwartz lam φ x := (prolateSchwartz lam φ).coeFn_toLp 2 volume
    filter_upwards [hcψ, hcφ] with x hxψ hxφ hx
    rw [RCLike.inner_apply, RCLike.inner_apply, hxψ, hxφ]
    have hx_oo : x ∈ Set.Ioo (-(2 * lam + 1)) (2 * lam + 1) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hψ_val : ψ x = GPlus lam x :=
      cutoffSchwartz_eq_on_Ioo lam hl (GPlus lam) (expInt_contDiff hle hgV) hx_oo
    have hφ_val : prolateSchwartz lam φ x = GPlus lam x := by
      rw [prolateSchwartz_cutoffSchwartz_eq_on_Ioo lam hl (FPlus lam)
        (expInt_contDiff hle continuousOn_const) hx_oo]
      exact FPlus_ode lam hl x
    rw [hψ_val, hφ_val]
  have hterm2 :
      ⟪betaPlusHatL2 lam, wyPlusL2 lam hl⟫_ℂ = ⟪schwartzToL2 φ, wyPlusL2 lam hl⟫_ℂ := by
    rw [← inner_chiMulL2_of_Icc lam hl (wyPlusL2_coeFn lam hl), hF_eq]
  have hW_hat :
      (prolateWMin lam)† (betaPlusHatWMinDom lam hl) = 𝓕 (betaPlusImageL2 lam hl) := by
    rw [wminAdjoint_eq_wmax (betaPlusHatWMinDom lam hl) (betaPlusHatL2_mem_WMax lam hl)]
    change prolateWMax lam ⟨𝓕 (betaPlusL2 lam), fourier_mem_prolateWMax lam (betaPlusL2_mem_WMax lam hl)⟩ = _
    rw [prolateWMax_fourier lam ⟨betaPlusL2 lam, betaPlusL2_mem_WMax lam hl⟩,
      prolateWMax_apply_betaPlusL2 lam hl]
  have hW_y : (prolateWMin lam)† (yPlusWMinDom lam hl) = wyPlusL2 lam hl := by
    rw [wminAdjoint_eq_wmax (yPlusWMinDom lam hl) (yPlusL2_mem_WMax lam hl)]
    dsimp only [yPlusWMinDom]
    exact prolateWMax_apply_yPlusL2 lam hl
  have hweak : ⟪prolateSchwartzToL2 lam φ, yPlusL2 lam hl⟫_ℂ =
      ⟪schwartzToL2 φ, wyPlusL2 lam hl⟫_ℂ := by
    rw [← inner_conj_symm, ← inner_conj_symm (schwartzToL2 φ), yPlusL2_distributional_eq lam hl φ]
  simp only [lagrangeGreen]
  rw [hW_hat, hW_y]
  change ⟪𝓕 (betaPlusImageL2 lam hl), yPlusL2 lam hl⟫_ℂ -
    ⟪betaPlusHatL2 lam, wyPlusL2 lam hl⟫_ℂ = 0
  rw [hterm1, hterm2, hweak, sub_self]

theorem lagrangeGreen_betaMinusHat_yMinus (lam : ℝ) (hl : 0 < lam) :
    lagrangeGreen (prolateWMin lam) (betaMinusHatWMinDom lam hl) (yMinusWMinDom lam hl) = 0 := by
  have hle : -lam ≤ lam := by linarith
  have hgF : ContinuousOn (fun t : ℝ => (t : ℂ)) (Set.Icc (-lam) lam) :=
    Continuous.continuousOn Complex.continuous_ofReal
  have hgG : ContinuousOn (fun t : ℝ => ((2 * t + potentialCoeff lam t * t : ℝ) : ℂ))
      (Set.Icc (-lam) lam) :=
    Continuous.continuousOn (Complex.continuous_ofReal.comp (by unfold potentialCoeff; fun_prop))
  let φ : 𝓢 := cutoffSchwartz lam hl (FMinus lam) (expInt_contDiff hle hgF)
  let ψ : 𝓢 := cutoffSchwartz lam hl (GMinus lam) (expInt_contDiff hle hgG)
  have hF_eq : chiMulL2 lam hl (betaMinusHatL2 lam) = schwartzToL2 φ := by
    rw [betaMinusHatL2]
    exact chiMulL2_fourier_eq_cutoff lam hl (fun t => (t : ℂ)) hgF
      (betaMinusL2 lam) (betaMinusL2_coeFn lam)
  have hG_eq : chiMulL2 lam hl (𝓕 (betaMinusImageL2 lam hl)) = schwartzToL2 ψ :=
    chiMulL2_fourier_eq_cutoff lam hl
      (fun t => ((2 * t + potentialCoeff lam t * t : ℝ) : ℂ)) hgG
      (betaMinusImageL2 lam hl) (betaMinusImageL2_coeFn lam hl)
  have hterm1 :
      ⟪𝓕 (betaMinusImageL2 lam hl), yMinusL2 lam hl⟫_ℂ =
        ⟪prolateSchwartzToL2 lam φ, yMinusL2 lam hl⟫_ℂ := by
    rw [← inner_chiMulL2_of_Icc lam hl (yMinusL2_coeFn lam hl), hG_eq]
    rw [← inner_conj_symm, ← inner_conj_symm (prolateSchwartzToL2 lam φ),
      yMinusL2_inner_eq_setIntegral, yMinusL2_inner_eq_setIntegral]
    congr 1
    apply setIntegral_congr_ae measurableSet_Icc
    have hcψ : (schwartzToL2 ψ : ℝ → ℂ) =ᵐ[volume] fun x => ψ x := ψ.coeFn_toLp 2 volume
    have hcφ : (prolateSchwartzToL2 lam φ : ℝ → ℂ) =ᵐ[volume]
        fun x => prolateSchwartz lam φ x := (prolateSchwartz lam φ).coeFn_toLp 2 volume
    filter_upwards [hcψ, hcφ] with x hxψ hxφ hx
    rw [RCLike.inner_apply, RCLike.inner_apply, hxψ, hxφ]
    have hx_oo : x ∈ Set.Ioo (-(2 * lam + 1)) (2 * lam + 1) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hψ_val : ψ x = GMinus lam x :=
      cutoffSchwartz_eq_on_Ioo lam hl (GMinus lam) (expInt_contDiff hle hgG) hx_oo
    have hφ_val : prolateSchwartz lam φ x = GMinus lam x := by
      rw [prolateSchwartz_cutoffSchwartz_eq_on_Ioo lam hl (FMinus lam)
        (expInt_contDiff hle hgF) hx_oo]
      exact FMinus_ode lam hl x
    rw [hψ_val, hφ_val]
  have hterm2 :
      ⟪betaMinusHatL2 lam, wyMinusL2 lam hl⟫_ℂ = ⟪schwartzToL2 φ, wyMinusL2 lam hl⟫_ℂ := by
    rw [← inner_chiMulL2_of_Icc lam hl (wyMinusL2_coeFn lam hl), hF_eq]
  have hW_hat :
      (prolateWMin lam)† (betaMinusHatWMinDom lam hl) = 𝓕 (betaMinusImageL2 lam hl) := by
    rw [wminAdjoint_eq_wmax (betaMinusHatWMinDom lam hl) (betaMinusHatL2_mem_WMax lam hl)]
    change prolateWMax lam ⟨𝓕 (betaMinusL2 lam), fourier_mem_prolateWMax lam (betaMinusL2_mem_WMax lam hl)⟩ = _
    rw [prolateWMax_fourier lam ⟨betaMinusL2 lam, betaMinusL2_mem_WMax lam hl⟩,
      prolateWMax_apply_betaMinusL2 lam hl]
  have hW_y : (prolateWMin lam)† (yMinusWMinDom lam hl) = wyMinusL2 lam hl := by
    rw [wminAdjoint_eq_wmax (yMinusWMinDom lam hl) (yMinusL2_mem_WMax lam hl)]
    dsimp only [yMinusWMinDom]
    exact prolateWMax_apply_yMinusL2 lam hl
  have hweak : ⟪prolateSchwartzToL2 lam φ, yMinusL2 lam hl⟫_ℂ =
      ⟪schwartzToL2 φ, wyMinusL2 lam hl⟫_ℂ := by
    rw [← inner_conj_symm, ← inner_conj_symm (schwartzToL2 φ), yMinusL2_distributional_eq lam hl φ]
  simp only [lagrangeGreen]
  rw [hW_hat, hW_y]
  change ⟪𝓕 (betaMinusImageL2 lam hl), yMinusL2 lam hl⟫_ℂ -
    ⟪betaMinusHatL2 lam, wyMinusL2 lam hl⟫_ℂ = 0
  rw [hterm1, hterm2, hweak, sub_self]

/-! ## 5. Linear independence and `finrank (L0_analytic lam hl) = 4` -/

private theorem lagrangeGreen_betaPlus_yPlusHat (lam : ℝ) (hl : 0 < lam) :
    lagrangeGreen (prolateWMin lam) (betaPlusWMinDom lam hl) (yPlusHatWMinDom lam hl) = 0 := by
  have hF := lagrangeGreen_fourier lam (betaPlusWMinDom lam hl) (yPlusHatWMinDom lam hl)
  have h1 :
      (⟨𝓕 ((betaPlusWMinDom lam hl : (prolateWMin lam)†.domain) : L²),
        mem_wminAdjoint_of_wmax (fourier_mem_prolateWMax lam
          (mem_wmax_of_wminAdjoint (betaPlusWMinDom lam hl).2))⟩ : (prolateWMin lam)†.domain) =
      betaPlusHatWMinDom lam hl := Subtype.ext rfl
  have h2 :
      (⟨𝓕 ((yPlusHatWMinDom lam hl : (prolateWMin lam)†.domain) : L²),
        mem_wminAdjoint_of_wmax (fourier_mem_prolateWMax lam
          (mem_wmax_of_wminAdjoint (yPlusHatWMinDom lam hl).2))⟩ : (prolateWMin lam)†.domain) =
      yPlusWMinDom lam hl := by
    apply Subtype.ext
    change 𝓕 (𝓕 (yPlusL2 lam hl)) = yPlusL2 lam hl
    rw [fourier_fourier_eq_reflect, yPlusL2_even lam hl]
  rw [h1, h2] at hF
  rw [← hF]
  exact lagrangeGreen_betaPlusHat_yPlus lam hl

private theorem lagrangeGreen_betaPlusHat_yPlusHat (lam : ℝ) (hl : 0 < lam) :
    lagrangeGreen (prolateWMin lam) (betaPlusHatWMinDom lam hl) (yPlusHatWMinDom lam hl) =
      (-4 * lam : ℂ) := by
  have hF := lagrangeGreen_fourier lam (betaPlusWMinDom lam hl) (yPlusWMinDom lam hl)
  have h1 :
      (⟨𝓕 ((betaPlusWMinDom lam hl : (prolateWMin lam)†.domain) : L²),
        mem_wminAdjoint_of_wmax (fourier_mem_prolateWMax lam
          (mem_wmax_of_wminAdjoint (betaPlusWMinDom lam hl).2))⟩ : (prolateWMin lam)†.domain) =
      betaPlusHatWMinDom lam hl := Subtype.ext rfl
  have h2 :
      (⟨𝓕 ((yPlusWMinDom lam hl : (prolateWMin lam)†.domain) : L²),
        mem_wminAdjoint_of_wmax (fourier_mem_prolateWMax lam
          (mem_wmax_of_wminAdjoint (yPlusWMinDom lam hl).2))⟩ : (prolateWMin lam)†.domain) =
      yPlusHatWMinDom lam hl := Subtype.ext rfl
  rw [h1, h2] at hF
  rw [hF]
  exact lagrangeGreen_betaPlus_yPlus lam hl

private theorem lagrangeGreen_betaMinus_yMinusHat (lam : ℝ) (hl : 0 < lam) :
    lagrangeGreen (prolateWMin lam) (betaMinusWMinDom lam hl) (yMinusHatWMinDom lam hl) = 0 := by
  have hF := lagrangeGreen_fourier lam (betaMinusWMinDom lam hl) (yMinusHatWMinDom lam hl)
  have h1 :
      (⟨𝓕 ((betaMinusWMinDom lam hl : (prolateWMin lam)†.domain) : L²),
        mem_wminAdjoint_of_wmax (fourier_mem_prolateWMax lam
          (mem_wmax_of_wminAdjoint (betaMinusWMinDom lam hl).2))⟩ : (prolateWMin lam)†.domain) =
      betaMinusHatWMinDom lam hl := Subtype.ext rfl
  have h2 :
      (⟨𝓕 ((yMinusHatWMinDom lam hl : (prolateWMin lam)†.domain) : L²),
        mem_wminAdjoint_of_wmax (fourier_mem_prolateWMax lam
          (mem_wmax_of_wminAdjoint (yMinusHatWMinDom lam hl).2))⟩ : (prolateWMin lam)†.domain) =
      (-1 : ℂ) • yMinusWMinDom lam hl := by
    apply Subtype.ext
    change 𝓕 (𝓕 (yMinusL2 lam hl)) = (-1 : ℂ) • yMinusL2 lam hl
    rw [fourier_fourier_eq_reflect, yMinusL2_odd lam hl, neg_one_smul]
  rw [h1, h2, lagrangeGreen_smul_right] at hF
  rw [← hF, lagrangeGreen_betaMinusHat_yMinus lam hl, mul_zero]

private theorem lagrangeGreen_betaMinusHat_yMinusHat (lam : ℝ) (hl : 0 < lam) :
    lagrangeGreen (prolateWMin lam) (betaMinusHatWMinDom lam hl) (yMinusHatWMinDom lam hl) =
      (-4 * lam ^ 3 : ℂ) := by
  have hF := lagrangeGreen_fourier lam (betaMinusWMinDom lam hl) (yMinusWMinDom lam hl)
  have h1 :
      (⟨𝓕 ((betaMinusWMinDom lam hl : (prolateWMin lam)†.domain) : L²),
        mem_wminAdjoint_of_wmax (fourier_mem_prolateWMax lam
          (mem_wmax_of_wminAdjoint (betaMinusWMinDom lam hl).2))⟩ : (prolateWMin lam)†.domain) =
      betaMinusHatWMinDom lam hl := Subtype.ext rfl
  have h2 :
      (⟨𝓕 ((yMinusWMinDom lam hl : (prolateWMin lam)†.domain) : L²),
        mem_wminAdjoint_of_wmax (fourier_mem_prolateWMax lam
          (mem_wmax_of_wminAdjoint (yMinusWMinDom lam hl).2))⟩ : (prolateWMin lam)†.domain) =
      yMinusHatWMinDom lam hl := Subtype.ext rfl
  rw [h1, h2] at hF
  rw [hF]
  exact lagrangeGreen_betaMinus_yMinus lam hl

/-- The four forced boundary classes `{[β₊], [β̂₊], [β₋], [β̂₋]}` inside
`BoundarySpace (prolateWMin lam)`. -/
def L0_analyticBasis (lam : ℝ) (hl : 0 < lam) :
    Fin 4 → BoundarySpace (prolateWMin lam)
  | 0 => boundaryQuot (prolateWMin lam) (betaPlusWMinDom lam hl)
  | 1 => boundaryQuot (prolateWMin lam) (betaPlusHatWMinDom lam hl)
  | 2 => boundaryQuot (prolateWMin lam) (betaMinusWMinDom lam hl)
  | 3 => boundaryQuot (prolateWMin lam) (betaMinusHatWMinDom lam hl)

/-- The four dual logarithmic test classes `{[y₊], [𝓕 y₊], [y₋], [𝓕 y₋]}` inside
`BoundarySpace (prolateWMin lam)`. -/
def L0_dualTest (lam : ℝ) (hl : 0 < lam) :
    Fin 4 → BoundarySpace (prolateWMin lam)
  | 0 => boundaryQuot (prolateWMin lam) (yPlusWMinDom lam hl)
  | 1 => boundaryQuot (prolateWMin lam) (yPlusHatWMinDom lam hl)
  | 2 => boundaryQuot (prolateWMin lam) (yMinusWMinDom lam hl)
  | 3 => boundaryQuot (prolateWMin lam) (yMinusHatWMinDom lam hl)

private theorem yPlusHatL2_even (lam : ℝ) (hl : 0 < lam) :
    reflectL2 (𝓕 (yPlusL2 lam hl)) = 𝓕 (yPlusL2 lam hl) := by
  rw [reflect_fourier_comm, yPlusL2_even]

private theorem wyPlusHatL2_even (lam : ℝ) (hl : 0 < lam) :
    reflectL2 (𝓕 (wyPlusL2 lam hl)) = 𝓕 (wyPlusL2 lam hl) := by
  rw [reflect_fourier_comm, wyPlusL2_even]

private theorem yMinusHatL2_odd (lam : ℝ) (hl : 0 < lam) :
    reflectL2 (𝓕 (yMinusL2 lam hl)) = -𝓕 (yMinusL2 lam hl) := by
  rw [reflect_fourier_comm, yMinusL2_odd]
  exact (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).map_neg (yMinusL2 lam hl)

private theorem wyMinusHatL2_odd (lam : ℝ) (hl : 0 < lam) :
    reflectL2 (𝓕 (wyMinusL2 lam hl)) = -𝓕 (wyMinusL2 lam hl) := by
  rw [reflect_fourier_comm, wyMinusL2_odd]
  exact (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).map_neg (wyMinusL2 lam hl)

private theorem lagrangeGreen_eq_zero_of_odd_even {lam : ℝ}
    (u v : (prolateWMin lam)†.domain)
    (hu : (u : L²) ∈ (prolateWMax lam).domain)
    (hv : (v : L²) ∈ (prolateWMax lam).domain)
    (hu_odd : reflectL2 (u : L²) = -(u : L²))
    (hWu_odd : reflectL2 (prolateWMax lam ⟨(u : L²), hu⟩) = -prolateWMax lam ⟨(u : L²), hu⟩)
    (hv_even : reflectL2 (v : L²) = v)
    (hWv_even : reflectL2 (prolateWMax lam ⟨(v : L²), hv⟩) = prolateWMax lam ⟨(v : L²), hv⟩) :
    lagrangeGreen (prolateWMin lam) u v = 0 := by
  rw [lagrangeGreen_skewHermitian,
    lagrangeGreen_eq_zero_of_even_odd v u hv hu hv_even hWv_even hu_odd hWu_odd,
    _root_.map_zero, neg_zero]

theorem boundaryForm_L0_dual_diag (lam : ℝ) (hl : 0 < lam) (i j : Fin 4) :
    boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
      (L0_analyticBasis lam hl i) (L0_dualTest lam hl j) =
      if i = j then
        (if i.1 < 2 then (-4 * lam : ℂ) else (-4 * lam ^ 3 : ℂ))
      else 0 := by
  have hWp_even : reflectL2 (prolateWMax lam ⟨betaPlusL2 lam, betaPlusL2_mem_WMax lam hl⟩) =
      prolateWMax lam ⟨betaPlusL2 lam, betaPlusL2_mem_WMax lam hl⟩ := by
    rw [prolateWMax_apply_betaPlusL2]; exact betaPlusImageL2_even lam hl
  have hWph_even : reflectL2 (prolateWMax lam ⟨betaPlusHatL2 lam, betaPlusHatL2_mem_WMax lam hl⟩) =
      prolateWMax lam ⟨betaPlusHatL2 lam, betaPlusHatL2_mem_WMax lam hl⟩ := by
    have heq : (⟨betaPlusHatL2 lam, betaPlusHatL2_mem_WMax lam hl⟩ : (prolateWMax lam).domain) =
        ⟨𝓕 (betaPlusL2 lam), fourier_mem_prolateWMax lam (betaPlusL2_mem_WMax lam hl)⟩ := rfl
    rw [heq, prolateWMax_fourier lam ⟨betaPlusL2 lam, betaPlusL2_mem_WMax lam hl⟩,
      prolateWMax_apply_betaPlusL2 lam hl, reflect_fourier_comm, betaPlusImageL2_even lam hl]
  have hWm_odd : reflectL2 (prolateWMax lam ⟨betaMinusL2 lam, betaMinusL2_mem_WMax lam hl⟩) =
      -prolateWMax lam ⟨betaMinusL2 lam, betaMinusL2_mem_WMax lam hl⟩ := by
    rw [prolateWMax_apply_betaMinusL2]; exact betaMinusImageL2_odd lam hl
  have hWmh_odd : reflectL2 (prolateWMax lam ⟨betaMinusHatL2 lam, betaMinusHatL2_mem_WMax lam hl⟩) =
      -prolateWMax lam ⟨betaMinusHatL2 lam, betaMinusHatL2_mem_WMax lam hl⟩ := by
    have heq : (⟨betaMinusHatL2 lam, betaMinusHatL2_mem_WMax lam hl⟩ : (prolateWMax lam).domain) =
        ⟨𝓕 (betaMinusL2 lam), fourier_mem_prolateWMax lam (betaMinusL2_mem_WMax lam hl)⟩ := rfl
    rw [heq, prolateWMax_fourier lam ⟨betaMinusL2 lam, betaMinusL2_mem_WMax lam hl⟩,
      prolateWMax_apply_betaMinusL2 lam hl, reflect_fourier_comm, betaMinusImageL2_odd lam hl]
    exact (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).map_neg (betaMinusImageL2 lam hl)
  have hWy_even : reflectL2 (prolateWMax lam ⟨yPlusL2 lam hl, yPlusL2_mem_WMax lam hl⟩) =
      prolateWMax lam ⟨yPlusL2 lam hl, yPlusL2_mem_WMax lam hl⟩ := by
    rw [prolateWMax_apply_yPlusL2]; exact wyPlusL2_even lam hl
  have hWyh_even : reflectL2 (prolateWMax lam ⟨𝓕 (yPlusL2 lam hl),
      fourier_mem_prolateWMax lam (yPlusL2_mem_WMax lam hl)⟩) =
      prolateWMax lam ⟨𝓕 (yPlusL2 lam hl), fourier_mem_prolateWMax lam (yPlusL2_mem_WMax lam hl)⟩ := by
    rw [prolateWMax_fourier lam ⟨yPlusL2 lam hl, yPlusL2_mem_WMax lam hl⟩,
      prolateWMax_apply_yPlusL2]; exact wyPlusHatL2_even lam hl
  have hWym_odd : reflectL2 (prolateWMax lam ⟨yMinusL2 lam hl, yMinusL2_mem_WMax lam hl⟩) =
      -prolateWMax lam ⟨yMinusL2 lam hl, yMinusL2_mem_WMax lam hl⟩ := by
    rw [prolateWMax_apply_yMinusL2]; exact wyMinusL2_odd lam hl
  have hWymh_odd : reflectL2 (prolateWMax lam ⟨𝓕 (yMinusL2 lam hl),
      fourier_mem_prolateWMax lam (yMinusL2_mem_WMax lam hl)⟩) =
      -prolateWMax lam ⟨𝓕 (yMinusL2 lam hl), fourier_mem_prolateWMax lam (yMinusL2_mem_WMax lam hl)⟩ := by
    rw [prolateWMax_fourier lam ⟨yMinusL2 lam hl, yMinusL2_mem_WMax lam hl⟩,
      prolateWMax_apply_yMinusL2]; exact wyMinusHatL2_odd lam hl
  fin_cases i <;> fin_cases j <;>
    dsimp only [L0_analyticBasis, L0_dualTest] <;> rw [boundaryForm_mk]
  · rw [lagrangeGreen_betaPlus_yPlus lam hl]; simp
  · rw [lagrangeGreen_betaPlus_yPlusHat lam hl]; simp
  · rw [lagrangeGreen_eq_zero_of_even_odd (betaPlusWMinDom lam hl) (yMinusWMinDom lam hl)
      (betaPlusL2_mem_WMax lam hl) (yMinusL2_mem_WMax lam hl)
      (betaPlusL2_even lam) hWp_even (yMinusL2_odd lam hl) hWym_odd]; simp
  · rw [lagrangeGreen_eq_zero_of_even_odd (betaPlusWMinDom lam hl) (yMinusHatWMinDom lam hl)
      (betaPlusL2_mem_WMax lam hl) (fourier_mem_prolateWMax lam (yMinusL2_mem_WMax lam hl))
      (betaPlusL2_even lam) hWp_even (yMinusHatL2_odd lam hl) hWymh_odd]; simp
  · rw [lagrangeGreen_betaPlusHat_yPlus lam hl]; simp
  · rw [lagrangeGreen_betaPlusHat_yPlusHat lam hl]; simp
  · rw [lagrangeGreen_eq_zero_of_even_odd (betaPlusHatWMinDom lam hl) (yMinusWMinDom lam hl)
      (betaPlusHatL2_mem_WMax lam hl) (yMinusL2_mem_WMax lam hl)
      (betaPlusHatL2_even lam) hWph_even (yMinusL2_odd lam hl) hWym_odd]; simp
  · rw [lagrangeGreen_eq_zero_of_even_odd (betaPlusHatWMinDom lam hl) (yMinusHatWMinDom lam hl)
      (betaPlusHatL2_mem_WMax lam hl) (fourier_mem_prolateWMax lam (yMinusL2_mem_WMax lam hl))
      (betaPlusHatL2_even lam) hWph_even (yMinusHatL2_odd lam hl) hWymh_odd]; simp
  · rw [lagrangeGreen_eq_zero_of_odd_even (betaMinusWMinDom lam hl) (yPlusWMinDom lam hl)
      (betaMinusL2_mem_WMax lam hl) (yPlusL2_mem_WMax lam hl)
      (betaMinusL2_odd lam) hWm_odd (yPlusL2_even lam hl) hWy_even]; simp
  · rw [lagrangeGreen_eq_zero_of_odd_even (betaMinusWMinDom lam hl) (yPlusHatWMinDom lam hl)
      (betaMinusL2_mem_WMax lam hl) (fourier_mem_prolateWMax lam (yPlusL2_mem_WMax lam hl))
      (betaMinusL2_odd lam) hWm_odd (yPlusHatL2_even lam hl) hWyh_even]; simp
  · rw [lagrangeGreen_betaMinus_yMinus lam hl]; simp
  · rw [lagrangeGreen_betaMinus_yMinusHat lam hl]; simp
  · rw [lagrangeGreen_eq_zero_of_odd_even (betaMinusHatWMinDom lam hl) (yPlusWMinDom lam hl)
      (betaMinusHatL2_mem_WMax lam hl) (yPlusL2_mem_WMax lam hl)
      (betaMinusHatL2_odd lam) hWmh_odd (yPlusL2_even lam hl) hWy_even]; simp
  · rw [lagrangeGreen_eq_zero_of_odd_even (betaMinusHatWMinDom lam hl) (yPlusHatWMinDom lam hl)
      (betaMinusHatL2_mem_WMax lam hl) (fourier_mem_prolateWMax lam (yPlusL2_mem_WMax lam hl))
      (betaMinusHatL2_odd lam) hWmh_odd (yPlusHatL2_even lam hl) hWyh_even]; simp
  · rw [lagrangeGreen_betaMinusHat_yMinus lam hl]; simp
  · rw [lagrangeGreen_betaMinusHat_yMinusHat lam hl]; simp

/-- **Unconditional linear independence** of `{[β₊], [β̂₊], [β₋], [β̂₋]}` inside
`BoundarySpace (prolateWMin lam)`. -/
theorem L0_analytic_linearIndependent (lam : ℝ) (hl : 0 < lam) :
    LinearIndependent ℂ (L0_analyticBasis lam hl) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hform :
      boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
        (∑ j : Fin 4, c j • L0_analyticBasis lam hl j) (L0_dualTest lam hl i) = 0 := by
    rw [hc]
    have h0 : (0 : BoundarySpace (prolateWMin lam)) =
        (0 : ℂ) • (0 : BoundarySpace (prolateWMin lam)) := by simp
    rw [h0, boundaryForm_smul_left, _root_.map_zero, zero_mul]
  have hsum :
      boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
        (∑ j : Fin 4, c j • L0_analyticBasis lam hl j) (L0_dualTest lam hl i) =
      starRingEnd ℂ (c i) *
        (if i.1 < 2 then (-4 * lam : ℂ) else (-4 * lam ^ 3 : ℂ)) := by
    have hlin : ∀ (s : Finset (Fin 4)),
        boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
          (prolateWMin_hasDenseDomain lam)
          (∑ j ∈ s, c j • L0_analyticBasis lam hl j) (L0_dualTest lam hl i) =
        ∑ j ∈ s, starRingEnd ℂ (c j) *
          boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
            (prolateWMin_hasDenseDomain lam)
            (L0_analyticBasis lam hl j) (L0_dualTest lam hl i) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simp only [Finset.sum_empty]
          have h0 : (0 : BoundarySpace (prolateWMin lam)) =
              (0 : ℂ) • (0 : BoundarySpace (prolateWMin lam)) := by simp
          rw [h0, boundaryForm_smul_left, _root_.map_zero, zero_mul]
      | @insert a s has ih =>
          rw [Finset.sum_insert has, Finset.sum_insert has, boundaryForm_add_left,
            boundaryForm_smul_left, ih]
    rw [hlin Finset.univ]
    have hdiag : ∀ j ∈ Finset.univ,
        starRingEnd ℂ (c j) *
          boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
            (prolateWMin_hasDenseDomain lam)
            (L0_analyticBasis lam hl j) (L0_dualTest lam hl i) =
        if j = i then
          starRingEnd ℂ (c i) *
            (if i.1 < 2 then (-4 * lam : ℂ) else (-4 * lam ^ 3 : ℂ))
        else 0 := by
      intro j _
      rw [boundaryForm_L0_dual_diag lam hl j i]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq' Finset.univ i]
    simp
  rw [hsum] at hform
  have hdiag_ne : (if i.1 < 2 then (-4 * lam : ℂ) else (-4 * lam ^ 3 : ℂ)) ≠ 0 := by
    split_ifs
    · exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hl.ne')
    · exact mul_ne_zero (by norm_num) (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hl.ne'))
  have hstar : starRingEnd ℂ (c i) = 0 := (mul_eq_zero.mp hform).resolve_right hdiag_ne
  exact star_eq_zero.mp hstar

/-- **Unconditional dimension theorem:** `L0_analytic lam hl` is exact 4-dimensional inside
`BoundarySpace (prolateWMin lam)`. -/
theorem L0_analytic_finrank (lam : ℝ) (hl : 0 < lam) :
    Module.finrank ℂ (L0_analytic lam hl) = 4 := by
  have hrange :
      Set.range (L0_analyticBasis lam hl) =
        {boundaryQuot (prolateWMin lam) (betaPlusWMinDom lam hl),
         boundaryQuot (prolateWMin lam) (betaPlusHatWMinDom lam hl),
         boundaryQuot (prolateWMin lam) (betaMinusWMinDom lam hl),
         boundaryQuot (prolateWMin lam) (betaMinusHatWMinDom lam hl)} := by
    ext v
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [L0_analyticBasis]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hspan : Submodule.span ℂ (Set.range (L0_analyticBasis lam hl)) = L0_analytic lam hl := by
    rw [hrange]; rfl
  rw [← hspan, finrank_span_eq_card (L0_analytic_linearIndependent lam hl)]
  simp

private theorem inner_chiMulL2_of_ae_zero_compl (lam : ℝ) (hl : 0 < lam) {v w : L²}
    (hw_ae : ∀ᵐ x : ℝ ∂volume, x ∉ Set.Icc (-lam) lam → (w : ℝ → ℂ) x = 0) :
    ⟪chiMulL2 lam hl v, w⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [chiMulL2_coeFn lam hl v, hw_ae] with x hcv hxw
  rw [hcv, RCLike.inner_apply, RCLike.inner_apply]
  by_cases hx : x ∈ Set.Icc (-lam) lam
  · have hmem : x ∈ Metric.closedBall (0 : ℝ) (chiBump lam hl).rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
      change -(2 * lam + 1) ≤ x ∧ x ≤ 2 * lam + 1
      constructor <;> linarith [hx.1, hx.2]
    rw [(chiBump lam hl).one_of_mem_closedBall hmem]
    simp
  · rw [hxw hx]
    simp

private theorem lagrangeGreen_fourier_of_supported_Icc_aux {lam : ℝ} (hl : 0 < lam)
    {v₀ : ℝ → ℂ}
    {b bImg : L²}
    (hbMax : b ∈ (prolateWMax lam).domain)
    (hbImg_eq : prolateWMax lam ⟨b, hbMax⟩ = bImg)
    {u : L²} (hu : u ∈ (prolateWMax lam).domain)
    (hsupp_u : ∀ᵐ x : ℝ ∂volume, x ∉ Set.Icc (-lam) lam → (u : ℝ → ℂ) x = 0)
    (hsupp_Wu : ∀ᵐ x : ℝ ∂volume, x ∉ Set.Icc (-lam) lam →
      (prolateWMax lam ⟨u, hu⟩ : ℝ → ℂ) x = 0)
    (φ ψ : 𝓢)
    (hF_eq : chiMulL2 lam hl (𝓕 b) = schwartzToL2 φ)
    (hG_eq : chiMulL2 lam hl (𝓕 bImg) = schwartzToL2 ψ)
    (hψ_oo : ∀ x ∈ Set.Ioo (-(2 * lam + 1)) (2 * lam + 1),
      ψ x = expInt (-lam) lam v₀ x)
    (hφ_oo : ∀ x ∈ Set.Ioo (-(2 * lam + 1)) (2 * lam + 1),
      prolateSchwartz lam φ x = expInt (-lam) lam v₀ x) :
    lagrangeGreen (prolateWMin lam)
      ⟨𝓕 b, mem_wminAdjoint_of_wmax (fourier_mem_prolateWMax lam hbMax)⟩
      ⟨u, mem_wminAdjoint_of_wmax hu⟩ = 0 := by
  have hterm1 : ⟪𝓕 bImg, u⟫_ℂ = ⟪prolateSchwartzToL2 lam φ, u⟫_ℂ := by
    rw [← inner_chiMulL2_of_ae_zero_compl lam hl hsupp_u, hG_eq,
      MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    have hcψ : (schwartzToL2 ψ : ℝ → ℂ) =ᵐ[volume] fun x => ψ x := ψ.coeFn_toLp 2 volume
    have hcφ : (prolateSchwartzToL2 lam φ : ℝ → ℂ) =ᵐ[volume]
        fun x => prolateSchwartz lam φ x := (prolateSchwartz lam φ).coeFn_toLp 2 volume
    filter_upwards [hsupp_u, hcψ, hcφ] with x hux hxψ hxφ
    rw [RCLike.inner_apply, RCLike.inner_apply, hxψ, hxφ]
    by_cases hx : x ∈ Set.Icc (-lam) lam
    · have hx_oo : x ∈ Set.Ioo (-(2 * lam + 1)) (2 * lam + 1) :=
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [hψ_oo x hx_oo, hφ_oo x hx_oo]
    · simp [hux hx]
  have hterm2 :
      ⟪𝓕 b, prolateWMax lam ⟨u, hu⟩⟫_ℂ = ⟪schwartzToL2 φ, prolateWMax lam ⟨u, hu⟩⟫_ℂ := by
    rw [← inner_chiMulL2_of_ae_zero_compl lam hl hsupp_Wu, hF_eq]
  have hW_hat :
      (prolateWMin lam)† ⟨𝓕 b, mem_wminAdjoint_of_wmax (fourier_mem_prolateWMax lam hbMax)⟩ =
        𝓕 bImg := by
    rw [wminAdjoint_eq_wmax ⟨𝓕 b, mem_wminAdjoint_of_wmax (fourier_mem_prolateWMax lam hbMax)⟩
        (fourier_mem_prolateWMax lam hbMax),
      prolateWMax_fourier lam ⟨b, hbMax⟩, hbImg_eq]
  have hW_u : (prolateWMin lam)† ⟨u, mem_wminAdjoint_of_wmax hu⟩ = prolateWMax lam ⟨u, hu⟩ :=
    wminAdjoint_eq_wmax ⟨u, mem_wminAdjoint_of_wmax hu⟩ hu
  have hdomφ : schwartzToL2 φ ∈ (prolateCore lam).domain := by
    rw [prolateCore_domain_eq]; exact LinearMap.mem_range.mpr ⟨φ, rfl⟩
  have hweak : ⟪prolateSchwartzToL2 lam φ, u⟫_ℂ =
      ⟪schwartzToL2 φ, prolateWMax lam ⟨u, hu⟩⟫_ℂ := by
    have hadj := congrArg (starRingEnd ℂ) (adjoint_isFormalAdjoint (T := prolateCore lam)
      (prolateCore_hasDenseDomain lam) ⟨u, hu⟩ ⟨schwartzToL2 φ, hdomφ⟩).symm
    change (starRingEnd ℂ) ⟪u, (prolateCore lam) ⟨schwartzToL2 φ, hdomφ⟩⟫_ℂ =
      (starRingEnd ℂ) ⟪(prolateWMax lam) ⟨u, hu⟩, schwartzToL2 φ⟫_ℂ at hadj
    rwa [inner_conj_symm, inner_conj_symm, prolateCore_apply lam φ hdomφ] at hadj
  simp only [lagrangeGreen]
  rw [hW_hat, hW_u]
  change ⟪𝓕 bImg, u⟫_ℂ - ⟪𝓕 b, prolateWMax lam ⟨u, hu⟩⟫_ℂ = 0
  rw [hterm1, hterm2, hweak, sub_self]

private theorem lagrangeGreen_fourier_of_supported_Icc {lam : ℝ} (hl : 0 < lam)
    {u₀ v₀ : ℝ → ℂ}
    (hu₀_cont : ContinuousOn u₀ (Set.Icc (-lam) lam))
    (hv₀_cont : ContinuousOn v₀ (Set.Icc (-lam) lam))
    (hode : ∀ x : ℝ, -(principalCoeff lam x : ℂ) * deriv (deriv (expInt (-lam) lam u₀)) x +
      2 * (x : ℂ) * deriv (expInt (-lam) lam u₀) x +
      (potentialCoeff lam x : ℂ) * expInt (-lam) lam u₀ x = expInt (-lam) lam v₀ x)
    {b bImg : L²}
    (hb_ae : (b : ℝ → ℂ) =ᵐ[volume] (Set.Icc (-lam) lam).indicator u₀)
    (hbImg_ae : (bImg : ℝ → ℂ) =ᵐ[volume] (Set.Icc (-lam) lam).indicator v₀)
    (hbMax : b ∈ (prolateWMax lam).domain)
    (hbImg_eq : prolateWMax lam ⟨b, hbMax⟩ = bImg)
    {u : L²} (hu : u ∈ (prolateWMax lam).domain)
    (hsupp_u : ∀ᵐ x : ℝ ∂volume, x ∉ Set.Icc (-lam) lam → (u : ℝ → ℂ) x = 0)
    (hsupp_Wu : ∀ᵐ x : ℝ ∂volume, x ∉ Set.Icc (-lam) lam →
      (prolateWMax lam ⟨u, hu⟩ : ℝ → ℂ) x = 0) :
    lagrangeGreen (prolateWMin lam)
      ⟨𝓕 b, mem_wminAdjoint_of_wmax (fourier_mem_prolateWMax lam hbMax)⟩
      ⟨u, mem_wminAdjoint_of_wmax hu⟩ = 0 := by
  have hle : -lam ≤ lam := by linarith
  exact lagrangeGreen_fourier_of_supported_Icc_aux hl hbMax hbImg_eq hu hsupp_u hsupp_Wu
    (cutoffSchwartz lam hl (expInt (-lam) lam u₀) (expInt_contDiff hle hu₀_cont))
    (cutoffSchwartz lam hl (expInt (-lam) lam v₀) (expInt_contDiff hle hv₀_cont))
    (chiMulL2_fourier_eq_cutoff lam hl u₀ hu₀_cont b hb_ae)
    (chiMulL2_fourier_eq_cutoff lam hl v₀ hv₀_cont bImg hbImg_ae)
    (fun x hx_oo =>
      cutoffSchwartz_eq_on_Ioo lam hl (expInt (-lam) lam v₀) (expInt_contDiff hle hv₀_cont) hx_oo)
    (fun x hx_oo => by
      rw [prolateSchwartz_cutoffSchwartz_eq_on_Ioo lam hl (expInt (-lam) lam u₀)
        (expInt_contDiff hle hu₀_cont) hx_oo]
      exact hode x)

/-- Any `u ∈ (prolateWMax lam).domain` such that both `u` and `prolateWMax lam u` vanish a.e.
outside `[-lam, lam]` is Lagrange–Green orthogonal to `β̂₊`. -/
theorem lagrangeGreen_betaPlusHat_of_supported_Icc {lam : ℝ} (hl : 0 < lam) {u : L²}
    (hu : u ∈ (prolateWMax lam).domain)
    (hsupp_u : ∀ᵐ x : ℝ ∂volume, x ∉ Set.Icc (-lam) lam → (u : ℝ → ℂ) x = 0)
    (hsupp_Wu : ∀ᵐ x : ℝ ∂volume, x ∉ Set.Icc (-lam) lam →
      (prolateWMax lam ⟨u, hu⟩ : ℝ → ℂ) x = 0) :
    lagrangeGreen (prolateWMin lam) (betaPlusHatWMinDom lam hl)
      ⟨u, mem_wminAdjoint_of_wmax hu⟩ = 0 :=
  lagrangeGreen_fourier_of_supported_Icc hl continuousOn_const
    (Continuous.continuousOn (Complex.continuous_ofReal.comp (by unfold potentialCoeff; fun_prop)))
    (fun x => FPlus_ode lam hl x)
    (betaPlusL2_coeFn lam) (betaPlusImageL2_coeFn lam hl)
    (betaPlusL2_mem_WMax lam hl) (prolateWMax_apply_betaPlusL2 lam hl)
    hu hsupp_u hsupp_Wu

/-- Any `u ∈ (prolateWMax lam).domain` such that both `u` and `prolateWMax lam u` vanish a.e.
outside `[-lam, lam]` is Lagrange–Green orthogonal to `β̂₋`. -/
theorem lagrangeGreen_betaMinusHat_of_supported_Icc {lam : ℝ} (hl : 0 < lam) {u : L²}
    (hu : u ∈ (prolateWMax lam).domain)
    (hsupp_u : ∀ᵐ x : ℝ ∂volume, x ∉ Set.Icc (-lam) lam → (u : ℝ → ℂ) x = 0)
    (hsupp_Wu : ∀ᵐ x : ℝ ∂volume, x ∉ Set.Icc (-lam) lam →
      (prolateWMax lam ⟨u, hu⟩ : ℝ → ℂ) x = 0) :
    lagrangeGreen (prolateWMin lam) (betaMinusHatWMinDom lam hl)
      ⟨u, mem_wminAdjoint_of_wmax hu⟩ = 0 :=
  lagrangeGreen_fourier_of_supported_Icc hl
    (Continuous.continuousOn Complex.continuous_ofReal)
    (Continuous.continuousOn (Complex.continuous_ofReal.comp (by unfold potentialCoeff; fun_prop)))
    (fun x => FMinus_ode lam hl x)
    (betaMinusL2_coeFn lam) (betaMinusImageL2_coeFn lam hl)
    (betaMinusL2_mem_WMax lam hl) (prolateWMax_apply_betaMinusL2 lam hl)
    hu hsupp_u hsupp_Wu

end InfoGeometry.Canonical.ProlateBoundaryLinearIndependence

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.InformationGeometry.BurgSteinSelfConcordance
import InfoGeometry.Parahyperkahler.AnalyticExcision
import Mathlib.Order.Bounds.Image

/-!
# Positive-ray Dikin bounds with the Weyl scale retained

This file consumes the existing logarithmic Fisher metric `(v / x)^2` and
the existing Dikin ellipsoid predicate. A uniform normalized bound controls
the original quantity only after multiplication by its positive base scale.
An explicit adaptive normalization exists for every real sequence, including
unbounded ones. This fact is not an arithmetic cancellation estimate.
-/

noncomputable section

namespace InfoGeometry.Analysis.DikinWeylBoundedness

open InfoGeometry.InformationGeometry.BurgStein
open InfoGeometry.Parahyperkahler.AnalyticExcision

/-- The existing quadratic metric and shifted Dikin predicate describe the same ellipsoid. -/
theorem inDikin_add_iff_fisherScaleMetric {x v R : ℝ} (hx : 0 < x) :
    InDikin x (x + v) R ↔ fisherScaleMetric x v ≤ R ^ 2 := by
  simp only [InDikin, add_sub_cancel_left, fisherScaleMetric, div_pow]
  exact (div_le_iff₀ (sq_pos_of_pos hx)).symm

/-- Restoring a positive scale converts the quadratic bound into an absolute bound. -/
theorem fisherScaleMetric_le_sq_iff {x v R : ℝ} (hx : 0 < x) (hR : 0 ≤ R) :
    fisherScaleMetric x v ≤ R ^ 2 ↔ |v| ≤ R * x := by
  rw [fisherScaleMetric, sq_le_sq, abs_div, abs_of_pos hx, abs_of_nonneg hR,
    div_le_iff₀ hx]

/-- Strict normalized bounds retain exactly the same scale factor. -/
theorem fisherScaleMetric_lt_sq_iff {x v R : ℝ} (hx : 0 < x) (hR : 0 < R) :
    fisherScaleMetric x v < R ^ 2 ↔ |v| < R * x := by
  rw [fisherScaleMetric, sq_lt_sq, abs_div, abs_of_pos hx, abs_of_pos hR,
    div_lt_iff₀ hx]

/-- Common nonzero Weyl scaling preserves the actual logarithmic Fisher quadratic. -/
theorem fisherScaleMetric_common_mul (x v : ℝ) {c : ℝ} (hc : c ≠ 0) :
    fisherScaleMetric (c * x) (c * v) = fisherScaleMetric x v := by
  unfold fisherScaleMetric
  rw [mul_div_mul_left v x hc]

/-- Bounded normalized quadratics are precisely uniform absolute bounds with scale restored. -/
theorem bddAbove_fisherScaleMetric_range_iff {ι : Type*} (x v : ι → ℝ)
    (hx : ∀ i, 0 < x i) :
    BddAbove (Set.range fun i => fisherScaleMetric (x i) (v i)) ↔
      ∃ R : ℝ, 0 ≤ R ∧ ∀ i, |v i| ≤ R * x i := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨Real.sqrt (max B 0), Real.sqrt_nonneg _, fun i => ?_⟩
    apply (fisherScaleMetric_le_sq_iff (hx i) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (le_max_right B 0)]
    exact (hB (Set.mem_range_self i)).trans (le_max_left B 0)
  · rintro ⟨R, hR, hv⟩
    refine ⟨R ^ 2, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (fisherScaleMetric_le_sq_iff (hx i) hR).mpr (hv i)

/-- A bound on the base scale is required to transfer a normalized estimate to a chosen weight. -/
theorem abs_le_of_fisherScaleMetric_and_scale_bound {x v R C w : ℝ}
    (hx : 0 < x) (hR : 0 ≤ R)
    (hv : fisherScaleMetric x v ≤ R ^ 2) (hxw : x ≤ C * w) :
    |v| ≤ (R * C) * w := by
  calc
    |v| ≤ R * x := (fisherScaleMetric_le_sq_iff hx hR).mp hv
    _ ≤ R * (C * w) := mul_le_mul_of_nonneg_left hxw hR
    _ = (R * C) * w := (mul_assoc _ _ _).symm

/-- Every real value has a constructive positive normalization of radius strictly below one half. -/
theorem fisherScaleMetric_adaptive_lt_quarter (v : ℝ) :
    fisherScaleMetric (1 + 2 * |v|) v < (1 / 2 : ℝ) ^ 2 := by
  apply (fisherScaleMetric_lt_sq_iff (by positivity) (by norm_num)).mpr
  nlinarith [abs_nonneg v]

/-- Adaptive normalization makes every real sequence bounded in its varying Dikin metric. -/
theorem bddAbove_adaptive_fisherScaleMetric {ι : Type*} (v : ι → ℝ) :
    BddAbove (Set.range fun i => fisherScaleMetric (1 + 2 * |v i|) (v i)) := by
  refine ⟨(1 / 2 : ℝ) ^ 2, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact (fisherScaleMetric_adaptive_lt_quarter (v i)).le

/-- A concrete unbounded sequence still has uniformly bounded adaptive Dikin quadratics. -/
theorem adaptive_dikin_bound_without_bddAbove :
    ∃ v : ℕ → ℝ,
      BddAbove (Set.range fun i => fisherScaleMetric (1 + 2 * |v i|) (v i)) ∧
      ¬ BddAbove (Set.range v) := by
  refine ⟨fun N => (N : ℝ), bddAbove_adaptive_fisherScaleMetric _, ?_⟩
  rintro ⟨B, hB⟩
  obtain ⟨N, hN⟩ := exists_nat_gt B
  exact (not_le_of_gt hN) (hB (Set.mem_range_self N))

section ParallelHarmonicLegendreDikinDuality

/-- Diagonal BKM / Fermi–Dirac dual weight `f (1 - f)` for `Θ = ln R - ln (I - R)`. -/
def bkmDiagDualWeight (f : ℝ) : ℝ := f * (1 - f)

/-- Diagonal BKM / Fermi–Dirac primal Hessian weight `1 / (f (1 - f))`. -/
def bkmDiagPrimalWeight (f : ℝ) : ℝ := 1 / (f * (1 - f))

/-- Log-Det barrier primal Hessian weight `1/(fa fb) + 1/((1-fa)(1-fb))`. -/
def logDetPrimalWeight (fa fb : ℝ) : ℝ :=
  1 / (fa * fb) + 1 / ((1 - fa) * (1 - fb))

/-- Exact parallel (harmonic) dual Log-Det weight matching `(A + B)⁻¹`. -/
def logDetHarmonicDualWeight (fa fb : ℝ) : ℝ :=
  (fa * fb * (1 - fa) * (1 - fb)) / (fa * fb + (1 - fa) * (1 - fb))

/-- Naive additive inverse `A⁻¹ + B⁻¹` (`fa fb + (1-fa)(1-fb)`), which breaks isometry. -/
def logDetNaiveWrongDualWeight (fa fb : ℝ) : ℝ :=
  fa * fb + (1 - fa) * (1 - fb)

/-- Diagonal BKM Legendre–Dikin isometry: `g_R(dr, dr) = g*_Θ(dθ, dθ)` for `dθ = h_R dr`. -/
theorem bkmDiag_legendre_dikin_isometry {f dr : ℝ} (hf0 : 0 < f) (hf1 : f < 1) :
    bkmDiagPrimalWeight f * dr ^ 2 =
      bkmDiagDualWeight f * (bkmDiagPrimalWeight f * dr) ^ 2 := by
  have hf_ne : f ≠ 0 := hf0.ne'
  have h1f_ne : 1 - f ≠ 0 := sub_ne_zero.mpr hf1.ne'
  unfold bkmDiagPrimalWeight bkmDiagDualWeight
  field_simp

/-- Off-diagonal BKM divided-difference Legendre–Dikin isometry. -/
theorem bkmDivDiff_legendre_dikin_isometry {fa fb tha thb dr : ℝ}
    (hf : fa ≠ fb) (hth : tha ≠ thb) :
    ((tha - thb) / (fa - fb)) * dr ^ 2 =
      ((fa - fb) / (tha - thb)) * (((tha - thb) / (fa - fb)) * dr) ^ 2 := by
  have hf_ne : fa - fb ≠ 0 := sub_ne_zero.mpr hf
  have hth_ne : tha - thb ≠ 0 := sub_ne_zero.mpr hth
  field_simp

/-- Exact reciprocal relation `(A + B) * (A⁻¹ + B⁻¹)⁻¹ = 1` for Log-Det weights. -/
theorem logDet_harmonic_dual_mul_primal {fa fb : ℝ}
    (ha0 : 0 < fa) (ha1 : fa < 1) (hb0 : 0 < fb) (hb1 : fb < 1) :
    logDetPrimalWeight fa fb * logDetHarmonicDualWeight fa fb = 1 := by
  have h1a : 0 < 1 - fa := sub_pos.mpr ha1
  have h1b : 0 < 1 - fb := sub_pos.mpr hb1
  have hfa : fa ≠ 0 := ha0.ne'
  have hfb : fb ≠ 0 := hb0.ne'
  have h1a_ne : 1 - fa ≠ 0 := h1a.ne'
  have h1b_ne : 1 - fb ≠ 0 := h1b.ne'
  have hsum : fa * fb + (1 - fa) * (1 - fb) ≠ 0 := by positivity
  unfold logDetPrimalWeight logDetHarmonicDualWeight
  field_simp
  ring

/-- Exact Log-Det harmonic Legendre–Dikin isometry `g_R(dr, dr) = g*_Θ(dθ, dθ)`. -/
theorem logDet_harmonic_legendre_dikin_isometry {fa fb dr : ℝ}
    (ha0 : 0 < fa) (ha1 : fa < 1) (hb0 : 0 < fb) (hb1 : fb < 1) :
    logDetPrimalWeight fa fb * dr ^ 2 =
      logDetHarmonicDualWeight fa fb * (logDetPrimalWeight fa fb * dr) ^ 2 := by
  have hmul := logDet_harmonic_dual_mul_primal ha0 ha1 hb0 hb1
  calc
    logDetPrimalWeight fa fb * dr ^ 2
        = 1 * (logDetPrimalWeight fa fb * dr ^ 2) := (one_mul _).symm
    _ = (logDetPrimalWeight fa fb * logDetHarmonicDualWeight fa fb) *
          (logDetPrimalWeight fa fb * dr ^ 2) := by rw [hmul]
    _ = logDetHarmonicDualWeight fa fb * (logDetPrimalWeight fa fb * dr) ^ 2 := by ring

/-- At `f = 1/2`, the true harmonic dual weight is `1/8`, whereas naive `A⁻¹ + B⁻¹` gives `1/2`. -/
theorem logDet_naive_dual_breaks_isometry_at_half :
    logDetHarmonicDualWeight (1 / 2) (1 / 2) = 1 / 8 ∧
      logDetNaiveWrongDualWeight (1 / 2) (1 / 2) = 1 / 2 := by
  unfold logDetHarmonicDualWeight logDetNaiveWrongDualWeight
  norm_num

/-- The BKM dual weight vanishes at `0` and `1` and attains its maximum `1/4` at `f = 1/2`. -/
theorem bkmDiagDualWeight_bounds {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) :
    0 < bkmDiagDualWeight f ∧ bkmDiagDualWeight f ≤ 1 / 4 := by
  unfold bkmDiagDualWeight
  exact ⟨mul_pos hf0 (sub_pos.mpr hf1), by nlinarith [sq_nonneg (f - 1 / 2)]⟩

end ParallelHarmonicLegendreDikinDuality

end InfoGeometry.Analysis.DikinWeylBoundedness

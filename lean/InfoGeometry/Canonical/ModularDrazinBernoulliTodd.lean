/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import InfoGeometry.Canonical.ModularLogarithmicMean
import InfoGeometry.Canonical.FaithfulModularDrazin

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.ModularDrazinBernoulliTodd

open InfoGeometry.Canonical.ModularLogarithmicMean
open InfoGeometry.Canonical.FaithfulModularDrazin
open Matrix MeasureTheory

/-! ### 1. Analytic Regularization `exprel`, Inverse `dexpInv`, and Todd Function `todd` -/

/-- Integral representation `exprel(x) = ∫₀¹ exp(t * x) dt`, regular at `x = 0`. -/
theorem exprel_eq_integral (x : ℝ) :
    exprel x = ∫ t in (0 : ℝ)..1, Real.exp (t * x) := by
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [exprel_ne_zero_formula hx]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => Real.exp (u * x) / x) (Real.exp (t * x)) t := by
      intro t _
      have hl : HasDerivAt (fun u : ℝ => u * x) x t := by
        simpa using (hasDerivAt_id t).mul_const x
      have he := hl.exp.div_const x
      convert he using 1
      field_simp [hx]
    have hcont : Continuous (fun t : ℝ => Real.exp (t * x)) :=
      Real.continuous_exp.comp (continuous_id.mul continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (μ := volume) 0 1)]
    simp [sub_div]

theorem exprel_pos (x : ℝ) : 0 < exprel x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [exprel_ne_zero_formula hx]
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hlt)) hlt
    · exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hgt)) hgt

theorem exprel_mul_sub (x : ℝ) : x * exprel x = Real.exp x - 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [exprel_ne_zero_formula hx]
    field_simp [hx]

theorem exprel_neg (x : ℝ) : exprel (-x) = Real.exp (-x) * exprel x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    rw [exprel_ne_zero_formula hx, exprel_ne_zero_formula hnx, Real.exp_neg]
    have hexp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    field_simp [hx, hexp]
    ring

/-- Bernoulli inverse differential of exponential: `dexp⁻¹(x) = x / (e^x - 1)` (`1` at `0`). -/
def dexpInv (x : ℝ) : ℝ :=
  (exprel x)⁻¹

/-- Todd characteristic series function: `Td(x) = e^x * exprel(x)⁻¹ = x / (1 - e^{-x})` (`1` at `0`). -/
def todd (x : ℝ) : ℝ :=
  Real.exp x * dexpInv x

@[simp]
theorem dexpInv_zero : dexpInv 0 = 1 := by
  simp [dexpInv]

@[simp]
theorem todd_zero : todd 0 = 1 := by
  simp [todd]

theorem dexpInv_pos (x : ℝ) : 0 < dexpInv x :=
  inv_pos.mpr (exprel_pos x)

theorem todd_pos (x : ℝ) : 0 < todd x :=
  mul_pos (Real.exp_pos x) (dexpInv_pos x)

theorem dexpInv_ne_zero {x : ℝ} (hx : x ≠ 0) :
    dexpInv x = x / (Real.exp x - 1) := by
  unfold dexpInv
  rw [exprel_ne_zero_formula hx, inv_div]

theorem todd_ne_zero {x : ℝ} (hx : x ≠ 0) :
    todd x = x / (1 - Real.exp (-x)) := by
  unfold todd
  rw [dexpInv_ne_zero hx, Real.exp_neg]
  have hexp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have hsub : Real.exp x - 1 ≠ 0 := sub_ne_zero.mpr (by
    intro h
    exact hx (Real.exp_injective (h.trans Real.exp_zero.symm)))
  field_simp [hexp, hsub]

/-- **Fundamental Bernoulli–Todd Shift Identity**: `Td(x) - dexp⁻¹(x) = x`. -/
theorem todd_sub_dexpInv (x : ℝ) : todd x - dexpInv x = x := by
  unfold todd dexpInv
  have hne : exprel x ≠ 0 := (exprel_pos x).ne'
  calc Real.exp x * (exprel x)⁻¹ - (exprel x)⁻¹
      = (Real.exp x - 1) * (exprel x)⁻¹ := by ring
    _ = (x * exprel x) * (exprel x)⁻¹ := by rw [exprel_mul_sub]
    _ = x := by field_simp [hne]

theorem todd_mul_exprel (x : ℝ) : todd x * exprel x = Real.exp x := by
  unfold todd dexpInv
  have hne : exprel x ≠ 0 := (exprel_pos x).ne'
  field_simp [hne]

theorem dexpInv_mul_exprel (x : ℝ) : dexpInv x * exprel x = 1 := by
  unfold dexpInv
  exact inv_mul_cancel₀ (exprel_pos x).ne'

/-- **Todd Reflection Symmetry**: `Td(-x) = dexp⁻¹(x)` and `Td(x) - Td(-x) = x`. -/
theorem todd_neg_eq_dexpInv (x : ℝ) : todd (-x) = dexpInv x := by
  unfold todd dexpInv
  rw [exprel_neg, mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.exp_pos (-x)).ne', one_mul]

theorem todd_sub_todd_neg (x : ℝ) : todd x - todd (-x) = x := by
  rw [todd_neg_eq_dexpInv]
  exact todd_sub_dexpInv x

/-- **Â-genus / Todd Splitting**: `Td(x) = (Td(x) + Td(-x)) / 2 + x / 2`. -/
theorem todd_aHat_splitting (x : ℝ) :
    todd x = (todd x + todd (-x)) / 2 + x / 2 := by
  linarith [todd_sub_todd_neg x]

/-! ### 2. Modular Matrix Drazin–Bernoulli–Todd Correspondence -/

section MatrixCorrespondence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Diagonal Bernoulli inverse differential operator `dexp⁻¹(G_ρ)` on `Mode ι`. -/
def dexpInvMatrix (p : ι → ℝ) : Matrix (Mode ι) (Mode ι) ℝ :=
  diagonal (fun i => dexpInv (gap p i))

/-- Diagonal Todd characteristic operator `Td(G_ρ)` on `Mode ι`. -/
def toddMatrix (p : ι → ℝ) : Matrix (Mode ι) (Mode ι) ℝ :=
  diagonal (fun i => todd (gap p i))

/-- **Modular Drazin–Bernoulli–Todd Correspondence**:
    1. `dexpInvMatrix p * logMeanOperator p = 1`
    2. `toddMatrix p * logMeanOperator p = delta p`
    3. `toddMatrix p - dexpInvMatrix p = generator p`. -/
theorem modular_dexpInv_mul_logMean (p : ι → ℝ) :
    dexpInvMatrix p * logMeanOperator p = 1 := by
  unfold dexpInvMatrix logMeanOperator
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [dexpInv_mul_exprel]
  · simp [hij]

theorem modular_todd_mul_logMean (p : ι → ℝ) :
    toddMatrix p * logMeanOperator p = delta p := by
  unfold toddMatrix logMeanOperator delta
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [todd_mul_exprel]
  · simp [hij]

omit [Fintype ι] in
theorem modular_todd_sub_dexpInv (p : ι → ℝ) :
    toddMatrix p - dexpInvMatrix p = generator p := by
  unfold toddMatrix dexpInvMatrix generator
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [todd_sub_dexpInv]
  · simp [hij]

end MatrixCorrespondence

end InfoGeometry.Canonical.ModularDrazinBernoulliTodd

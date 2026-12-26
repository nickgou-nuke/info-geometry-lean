/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.ModularLogarithmicMean
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ModularBernoulliTodd
open ModularLogarithmicMean Filter Set
open scoped Topology BigOperators

/-- Exponential reflection law of the regularized divided difference, valid on all of `ℝ`. -/
theorem exprel_neg (x : ℝ) : exprel (-x) = Real.exp (-x) * exprel x := by
  by_cases hx : x = 0
  · simp [hx]
  · apply mul_left_cancel₀ (neg_ne_zero.mpr hx)
    rw [exprel_mul (-x)]
    calc
      Real.exp (-x) - 1 = Real.exp (-x) * (1 - Real.exp x) := by
        rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ = Real.exp (-x) * -(x * exprel x) := by rw [exprel_mul x]; ring
      _ = -x * (Real.exp (-x) * exprel x) := by ring

theorem exp_mul_exprel_neg (x : ℝ) : Real.exp x * exprel (-x) = exprel x := by
  rw [exprel_neg, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

theorem logMean_left_exprel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logMean a b = a * exprel (Real.log b - Real.log a) := by
  rw [logMean_symm ha hb]
  rfl

/-- Analytic Bernoulli generating function `x / (e^x - 1)` regularized on all of `ℝ` (`dexp⁻¹`). -/
def dexpInv (x : ℝ) : ℝ := (exprel x)⁻¹

/-- Analytic Todd function `x / (1 - e^{-x})` regularized on all of `ℝ`. -/
def todd (x : ℝ) : ℝ := (exprel (-x))⁻¹

@[simp] theorem dexpInv_zero : dexpInv 0 = 1 := by
  simp [dexpInv]

@[simp] theorem todd_zero : todd 0 = 1 := by
  simp [todd]

theorem dexpInv_pos (x : ℝ) : 0 < dexpInv x :=
  inv_pos.mpr (exprel_pos x)

theorem todd_pos (x : ℝ) : 0 < todd x :=
  inv_pos.mpr (exprel_pos (-x))

theorem exprel_mul_dexpInv (x : ℝ) : exprel x * dexpInv x = 1 :=
  mul_inv_cancel₀ (exprel_pos x).ne'

theorem dexpInv_mul_exprel (x : ℝ) : dexpInv x * exprel x = 1 :=
  inv_mul_cancel₀ (exprel_pos x).ne'

theorem todd_eq_dexpInv_neg (x : ℝ) : todd x = dexpInv (-x) := rfl

theorem todd_neg (x : ℝ) : todd (-x) = dexpInv x := by
  simp [todd, dexpInv]

/-- Global real identity `Td(x) = e^x * exprel(x)⁻¹`. -/
theorem todd_eq_exp_mul_dexpInv (x : ℝ) : todd x = Real.exp x * dexpInv x := by
  unfold todd dexpInv
  rw [exprel_neg, mul_inv, Real.exp_neg, inv_inv]

theorem dexpInv_ne_zero_formula {x : ℝ} (hx : x ≠ 0) :
    dexpInv x = x / (Real.exp x - 1) := by
  rw [dexpInv, exprel_ne_zero_formula hx, inv_div]

theorem todd_ne_zero_formula {x : ℝ} (hx : x ≠ 0) :
    todd x = x / (1 - Real.exp (-x)) := by
  rw [todd, exprel_ne_zero_formula (neg_ne_zero.mpr hx), inv_div]
  have hden : Real.exp (-x) - 1 = -(1 - Real.exp (-x)) := by ring
  rw [hden, neg_div_neg_eq]

/-- Exact global parity split `Td(x) - dexp⁻¹(x) = x` across `x = 0` without division. -/
theorem todd_sub_dexpInv (x : ℝ) : todd x - dexpInv x = x := by
  rw [todd_eq_exp_mul_dexpInv]
  calc
    Real.exp x * dexpInv x - dexpInv x = (Real.exp x - 1) * dexpInv x := by ring
    _ = x * (exprel x * dexpInv x) := by rw [← exprel_mul, mul_assoc]
    _ = x := by rw [exprel_mul_dexpInv, mul_one]

/-- The symmetrized even Bernoulli/Todd generator `(x / 2) * coth(x / 2)`. -/
def evenBernoulli (x : ℝ) : ℝ := dexpInv x + x / 2

theorem todd_eq_evenBernoulli_add (x : ℝ) : todd x = evenBernoulli x + x / 2 := by
  unfold evenBernoulli
  linarith [todd_sub_dexpInv x]

theorem evenBernoulli_even (x : ℝ) : evenBernoulli (-x) = evenBernoulli x := by
  unfold evenBernoulli
  change todd x + -x / 2 = dexpInv x + x / 2
  linarith [todd_sub_dexpInv x]

theorem dexpInv_continuous : Continuous dexpInv :=
  exprel_continuous.inv₀ fun x => (exprel_pos x).ne'

theorem todd_continuous : Continuous todd :=
  dexpInv_continuous.comp continuous_neg

/-- Right-referenced reciprocal of the logarithmic mean via `dexp⁻¹`. -/
theorem logMean_inv_right {a b : ℝ} :
    (logMean a b)⁻¹ = dexpInv (Real.log a - Real.log b) * b⁻¹ := by
  unfold logMean dexpInv
  rw [mul_inv, mul_comm]

/-- Left-referenced reciprocal of the logarithmic mean via `Td`. -/
theorem logMean_inv_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (logMean a b)⁻¹ = todd (Real.log a - Real.log b) * a⁻¹ := by
  rw [logMean_symm ha hb, logMean_inv_right]
  unfold todd dexpInv
  have hneg : -(Real.log a - Real.log b) = Real.log b - Real.log a := by ring
  rw [hneg]

/-- Derivative of `exprel` at `0` equals `1 / 2! = 1 / 2`. -/
theorem exprel_deriv_zero : HasDerivAt exprel (1 / 2) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hlh : Tendsto (fun x : ℝ => (Real.exp x - 1 - x) / x ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    apply HasDerivAt.lhopital_zero_nhdsNE
      (f' := fun x => Real.exp x - 1) (g' := fun x => 2 * x)
    · filter_upwards [self_mem_nhdsWithin] with x _
      exact ((Real.hasDerivAt_exp x).sub_const (1 : ℝ)).fun_sub (hasDerivAt_id x)
    · filter_upwards [self_mem_nhdsWithin] with x _
      exact (hasDerivAt_pow 2 x).congr_deriv (by norm_num)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_ne_zero two_ne_zero (Set.mem_compl_singleton_iff.mp hx)
    · have hc : Continuous (fun x : ℝ => Real.exp x - 1 - x) :=
        (Real.continuous_exp.sub continuous_const).sub continuous_id
      have h0 : Tendsto (fun x : ℝ => Real.exp x - 1 - x) (𝓝 0) (𝓝 (Real.exp 0 - 1 - 0)) :=
        hc.continuousAt.tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
    · have hc : Continuous (fun x : ℝ => x ^ 2) := continuous_id.pow 2
      have h0 : Tendsto (fun x : ℝ => x ^ 2) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2)) :=
        hc.continuousAt.tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
    · have h0 : Tendsto (fun x : ℝ => exprel x / 2) (𝓝 0) (𝓝 (exprel 0 / 2)) :=
        (exprel_continuous.tendsto 0).div_const 2
      have hlim : Tendsto (fun x : ℝ => exprel x / 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
        simpa using h0.mono_left nhdsWithin_le_nhds
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [exprel_ne_zero_formula (Set.mem_compl_singleton_iff.mp hx), div_div, mul_comm]
  refine hlh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := Set.mem_compl_singleton_iff.mp hx
  rw [slope_def_field, exprel_zero, sub_zero, exprel_ne_zero_formula hx0]
  field_simp [hx0]

theorem exprel_deriv_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt exprel (((x - 1) * Real.exp x + 1) / x ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ => Real.exp y - 1) (Real.exp x) x :=
    (Real.hasDerivAt_exp x).sub_const 1
  have h2 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have hh : HasDerivAt (fun y : ℝ => (Real.exp y - 1) / y)
      ((Real.exp x * x - (Real.exp x - 1) * 1) / x ^ 2) x := h1.div h2 hx
  have hd : (Real.exp x * x - (Real.exp x - 1) * 1) / x ^ 2 =
      ((x - 1) * Real.exp x + 1) / x ^ 2 := by ring
  rw [hd] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hx)] with y hy
  exact exprel_ne_zero_formula (Set.mem_compl_singleton_iff.mp hy)

theorem exprel_differentiable : Differentiable ℝ exprel := by
  intro x
  by_cases hx : x = 0
  · subst x
    exact exprel_deriv_zero.differentiableAt
  · exact (exprel_deriv_ne_zero hx).differentiableAt

theorem dexpInv_deriv_zero : HasDerivAt dexpInv (-1 / 2) 0 := by
  have hh : HasDerivAt (fun x : ℝ => (exprel x)⁻¹) (-(1 / 2) / (exprel 0) ^ 2) 0 :=
    exprel_deriv_zero.inv (exprel_pos 0).ne'
  have hd : -(1 / 2 : ℝ) / (exprel 0) ^ 2 = -1 / 2 := by
    rw [exprel_zero]
    norm_num
  exact (hh.congr_deriv hd)

theorem todd_deriv_zero : HasDerivAt todd (1 / 2) 0 := by
  have hneg : HasDerivAt (fun x : ℝ => -x) (-1) 0 := (hasDerivAt_id (0 : ℝ)).fun_neg
  have hd0 : HasDerivAt dexpInv (-1 / 2) (-(0 : ℝ)) := by
    simpa using dexpInv_deriv_zero
  have hh : HasDerivAt (fun x : ℝ => dexpInv (-x)) ((-1 / 2) * (-1)) 0 :=
    hd0.comp (0 : ℝ) hneg
  have hd : (-1 / 2 : ℝ) * (-1) = 1 / 2 := by norm_num
  exact hh.congr_deriv hd

theorem dexpInv_differentiable : Differentiable ℝ dexpInv :=
  fun x => (exprel_differentiable x).inv (exprel_pos x).ne'

theorem todd_differentiable : Differentiable ℝ todd :=
  fun x => (dexpInv_differentiable (-x)).comp x differentiableAt_id.neg

theorem dexpInv_zero_eq_bernoulli : dexpInv 0 = (bernoulli 0 : ℝ) := by
  rw [dexpInv_zero, bernoulli_zero]
  push_cast
  ring

theorem todd_zero_eq_bernoulli' : todd 0 = (bernoulli' 0 : ℝ) := by
  rw [todd_zero, bernoulli'_zero]
  push_cast
  ring

theorem deriv_dexpInv_zero_eq_bernoulli : deriv dexpInv 0 = (bernoulli 1 : ℝ) := by
  rw [dexpInv_deriv_zero.deriv, bernoulli_one]
  push_cast
  ring

theorem deriv_todd_zero_eq_bernoulli' : deriv todd 0 = (bernoulli' 1 : ℝ) := by
  rw [todd_deriv_zero.deriv, bernoulli'_one]
  push_cast
  ring

private theorem eq_of_X_mul_eq {R : Type*} [Semiring R] {φ ψ : PowerSeries R}
    (h : PowerSeries.X * φ = PowerSeries.X * ψ) : φ = ψ := by
  ext n
  have hn := congrArg (PowerSeries.coeff (n + 1)) h
  simpa only [PowerSeries.coeff_succ_X_mul] using hn

section FormalSeries
variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-- Formal exponential divided-difference series `∑_{n≥0} X^n / (n+1)!`. -/
def exprelPowerSeries : PowerSeries A :=
  PowerSeries.mk fun n => PowerSeries.coeff (n + 1) (PowerSeries.exp A)

/-- Formal Todd characteristic power series `∑_{n≥0} B_n^+ X^n / n!`. -/
abbrev toddPowerSeries : PowerSeries A := bernoulli'PowerSeries A

theorem X_mul_exprelPowerSeries :
    PowerSeries.X * exprelPowerSeries A = PowerSeries.exp A - 1 := by
  ext n
  cases n with
  | zero =>
    rw [map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one]
    simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, exprelPowerSeries, PowerSeries.coeff_mk,
      map_sub, PowerSeries.coeff_one]
    simp

/-- Formal Cauchy-product inversion `dexp⁻¹(X) * exprel(X) = 1`. -/
theorem bernoulliPowerSeries_mul_exprel :
    bernoulliPowerSeries A * exprelPowerSeries A = 1 := by
  apply eq_of_X_mul_eq
  calc
    PowerSeries.X * (bernoulliPowerSeries A * exprelPowerSeries A) =
        bernoulliPowerSeries A * (PowerSeries.X * exprelPowerSeries A) := by ring
    _ = bernoulliPowerSeries A * (PowerSeries.exp A - 1) := by
        rw [X_mul_exprelPowerSeries]
    _ = PowerSeries.X * 1 := by
        rw [bernoulliPowerSeries_mul_exp_sub_one, mul_one]

/-- Formal Todd–exprel identity `Td(X) * exprel(X) = exp(X)`. -/
theorem toddPowerSeries_mul_exprel :
    toddPowerSeries A * exprelPowerSeries A = PowerSeries.exp A := by
  apply eq_of_X_mul_eq
  calc
    PowerSeries.X * (toddPowerSeries A * exprelPowerSeries A) =
        toddPowerSeries A * (PowerSeries.X * exprelPowerSeries A) := by ring
    _ = toddPowerSeries A * (PowerSeries.exp A - 1) := by
        rw [X_mul_exprelPowerSeries]
    _ = PowerSeries.X * PowerSeries.exp A := by
        rw [bernoulli'PowerSeries_mul_exp_sub_one]

/-- Formal characteristic power-series correspondence `Td(X) = exp(X) * dexp⁻¹(X)`. -/
theorem toddPowerSeries_eq_exp_mul_bernoulli :
    toddPowerSeries A = PowerSeries.exp A * bernoulliPowerSeries A := by
  calc
    toddPowerSeries A =
        toddPowerSeries A * (exprelPowerSeries A * bernoulliPowerSeries A) := by
      rw [mul_comm (exprelPowerSeries A), bernoulliPowerSeries_mul_exprel, mul_one]
    _ = (toddPowerSeries A * exprelPowerSeries A) * bernoulliPowerSeries A := by
      rw [mul_assoc]
    _ = PowerSeries.exp A * bernoulliPowerSeries A := by
      rw [toddPowerSeries_mul_exprel]

/-- Formal parity split `Td(X) - dexp⁻¹(X) = X`. -/
theorem toddPowerSeries_sub_bernoulliPowerSeries :
    toddPowerSeries A - bernoulliPowerSeries A = PowerSeries.X := by
  calc
    toddPowerSeries A - bernoulliPowerSeries A =
        (PowerSeries.exp A - 1) * bernoulliPowerSeries A := by
      rw [toddPowerSeries_eq_exp_mul_bernoulli, sub_mul, one_mul]
    _ = bernoulliPowerSeries A * (PowerSeries.exp A - 1) := mul_comm _ _
    _ = PowerSeries.X := by
      rw [bernoulliPowerSeries_mul_exp_sub_one]

end FormalSeries
end InfoGeometry.Canonical.ModularBernoulliTodd

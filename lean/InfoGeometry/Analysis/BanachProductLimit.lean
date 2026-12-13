/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.OperatorRootLimits
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A limit criterion for noncommuting exponential products

Compare the nth power of a near-identity step with the nth power of an
exact exponential root. The norm estimate keeps the order of all factors.
No Taylor expansion or commutation hypothesis is used in the comparison.
-/

namespace InfoGeometry.Analysis.BanachProductLimit

open Filter Topology NormedSpace
open InfoGeometry.Analysis.OperatorRootLimits

variable {A : Type*} [NormedRing A] [NormOneClass A]

private theorem power_error {a b : A} {r : ℝ} (hr : 1 ≤ r)
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (n : ℕ) :
    ‖a^n - b^n‖ ≤ r^n * ((n : ℝ) * ‖a-b‖) := by
  have hr0 : 0 ≤ r := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : ‖a^n‖ ≤ r^(n+1) := by
      calc
        _ ≤ ‖a‖^n := norm_pow_le a n
        _ ≤ r^n := pow_le_pow_left₀ (norm_nonneg _) ha n
        _ ≤ _ := pow_le_pow_right₀ hr (Nat.le_succ n)
    calc
      _ = ‖a^n * (a-b) + (a^n-b^n) * b‖ := by
        rw [pow_succ, pow_succ]
        congr 1
        noncomm_ring
      _ ≤ ‖a^n * (a-b)‖ + ‖(a^n-b^n) * b‖ := norm_add_le _ _
      _ ≤ ‖a^n‖ * ‖a-b‖ + ‖a^n-b^n‖ * ‖b‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ r^(n+1) * ‖a-b‖ + (r^n * ((n : ℝ) * ‖a-b‖)) * r :=
        add_le_add (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
          (mul_le_mul ih hb (norm_nonneg _) (by positivity))
      _ = _ := by push_cast; ring

variable [NormedAlgebra ℝ A]

private theorem step_bound {a : A} {n : ℕ} (hn : 0 < n) {c : ℝ}
    (h : ‖(n : ℝ) • (a - 1)‖ < c) : ‖a‖ ≤ 1 + c/n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [norm_smul, Real.norm_of_nonneg hn'.le, mul_comm] at h
  have hl := (lt_div_iff₀ hn').mpr h
  calc
    _ = ‖1 + (a - 1)‖ := by rw [add_sub_cancel]
    _ ≤ ‖(1 : A)‖ + ‖a - 1‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_one]; exact add_le_add le_rfl hl.le

variable [CompleteSpace A]

/-- Convergence of the scaled increment suffices for the product limit. -/
theorem tendsto_pow_of_increment {u : ℕ → A} {x : A}
    (hu : Tendsto (fun n : ℕ => (n : ℝ) • (u n - 1)) atTop (𝓝 x)) :
    Tendsto (fun n => u n ^ n) atTop (𝓝 (exp x)) := by
  let v (n : ℕ) := exp ((n : ℝ)⁻¹ • x)
  have hv : Tendsto (fun n : ℕ => (n : ℝ) • (v n - 1)) atTop (𝓝 x) :=
    tendsto_scaled_root x
  let c := ‖x‖ + 1
  have hc : ‖x‖ < c := by unfold c; linarith
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc.le
  have hd : Tendsto (fun n : ℕ => (n : ℝ) * ‖u n - v n‖) atTop (𝓝 0) := by
    have ht := (hu.sub hv).norm
    simpa only [← smul_sub, sub_sub_sub_cancel_right, sub_self, norm_zero, norm_smul,
      Real.norm_natCast] using ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun n : ℕ => (1 + c/n)^n * ((n : ℝ) * ‖u n - v n‖)) atTop
      (𝓝 0) from by simpa using (Real.tendsto_one_add_div_pow_exp c).mul hd)
  filter_upwards [eventually_gt_atTop 0, hu.norm.eventually (gt_mem_nhds hc),
    hv.norm.eventually (gt_mem_nhds hc)] with n hn ha hb
  have hpow : v n ^ n = exp x := coherent_root_pow x hn.ne'
  rw [← hpow]
  exact power_error (le_add_of_nonneg_right (by positivity))
    (step_bound hn ha) (step_bound hn hb) n

theorem euler_limit (x : A) :
    Tendsto (fun n : ℕ => (1 + (n : ℝ)⁻¹ • x)^n) atTop (𝓝 (exp x)) := by
  apply tendsto_pow_of_increment
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [smul_smul, hn.ne']

/-- Lie–Trotter for any two bounded elements of the same real Banach algebra. -/
theorem lie_trotter (x y : A) :
    Tendsto (fun n : ℕ =>
      (exp ((n : ℝ)⁻¹ • x) * exp ((n : ℝ)⁻¹ • y)) ^ n)
      atTop (𝓝 (exp (x+y))) := by
  apply tendsto_pow_of_increment
  have h := (hasDerivAt_exp_smul_const x (0 : ℝ)).mul (hasDerivAt_exp_smul_const y (0 : ℝ))
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using h.tendsto_slope_zero_right.comp hi

end InfoGeometry.Analysis.BanachProductLimit

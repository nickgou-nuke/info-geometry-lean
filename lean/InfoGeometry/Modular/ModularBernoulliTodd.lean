/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped BigOperators Topology
open Filter

namespace InfoGeometry.Modular

noncomputable section

/-! ## 1. Analytic Scalar Regularization: `exprel`, `dexpInv`, and `todd` -/

/-- Canonical analytic regularization `exprel(x) = (e^x - 1)/x` with `exprel(0) = 1`. -/
def exprel (x : ℝ) : ℝ :=
  if x = 0 then 1 else (Real.exp x - 1) / x

/-- Inverse `dexp` / Bernoulli response `dexpInv(x) = exprel(x)⁻¹`. -/
def dexpInv (x : ℝ) : ℝ :=
  (exprel x)⁻¹

/-- Characteristic Todd function `todd(x) = e^x * exprel(x)⁻¹`. -/
def todd (x : ℝ) : ℝ :=
  Real.exp x * dexpInv x

@[simp] theorem exprel_zero : exprel 0 = 1 := by simp [exprel]
@[simp] theorem dexpInv_zero : dexpInv 0 = 1 := by simp [dexpInv]
@[simp] theorem todd_zero : todd 0 = 1 := by simp [todd]

theorem exprel_of_ne_zero {x : ℝ} (hx : x ≠ 0) : exprel x = (Real.exp x - 1) / x :=
  ite_eq_right hx

theorem exprel_mul (x : ℝ) : x * exprel x = Real.exp x - 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [exprel_of_ne_zero hx, mul_div_cancel₀ _ hx]

theorem exprel_pos (x : ℝ) : 0 < exprel x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hexp : Real.exp x < 1 := by simpa only [Real.exp_zero] using Real.exp_strictMono hx
    rw [exprel_of_ne_zero (ne_of_lt hx)]
    exact div_pos_of_neg_of_neg (sub_neg.mpr hexp) hx
  · simp
  · have hexp : 1 < Real.exp x := by simpa only [Real.exp_zero] using Real.exp_strictMono hx
    rw [exprel_of_ne_zero (ne_of_gt hx)]
    exact div_pos (sub_pos.mpr hexp) hx

theorem exprel_ne_zero (x : ℝ) : exprel x ≠ 0 :=
  ne_of_gt (exprel_pos x)

theorem dexpInv_pos (x : ℝ) : 0 < dexpInv x :=
  inv_pos.mpr (exprel_pos x)

theorem todd_pos (x : ℝ) : 0 < todd x :=
  mul_pos (Real.exp_pos x) (dexpInv_pos x)

@[simp] theorem exprel_mul_dexpInv (x : ℝ) : exprel x * dexpInv x = 1 :=
  mul_inv_cancel₀ (exprel_ne_zero x)

@[simp] theorem dexpInv_mul_exprel (x : ℝ) : dexpInv x * exprel x = 1 :=
  inv_mul_cancel₀ (exprel_ne_zero x)

/-- Duhamel integral formula `exprel(x) = ∫₀¹ e^{t x} dt`. -/
theorem exprel_eq_integral (x : ℝ) :
    exprel x = ∫ t in (0 : ℝ)..1, Real.exp (t * x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Real.exp (s * x) / x) (Real.exp (t * x)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => s * x) (1 * x) t := (hasDerivAt_id t).mul_const x
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (s * x)) (Real.exp (t * x) * (1 * x)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (t * x)).comp t h1
      have h3 := h2.div_const x
      have hcancel : (Real.exp (t * x) * (1 * x)) / x = Real.exp (t * x) := by
        rw [one_mul]; exact mul_div_cancel_right₀ (Real.exp (t * x)) hx
      rwa [hcancel] at h3
    have hint : IntervalIntegrable (fun t : ℝ => Real.exp (t * x)) MeasureTheory.volume 0 1 :=
      (Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, exprel_of_ne_zero hx]
    simp [sub_div]

/-- Parity relation `exprel(-x) = e^{-x} exprel(x)`. -/
theorem exprel_neg (x : ℝ) : exprel (-x) = Real.exp (-x) * exprel x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    have hexp : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    apply mul_left_cancel₀ hnx
    calc
      (-x) * exprel (-x) = Real.exp (-x) - 1 := exprel_mul (-x)
      _ = Real.exp (-x) - Real.exp (-x) * Real.exp x := by rw [hexp]
      _ = -(Real.exp (-x) * (Real.exp x - 1)) := by ring
      _ = -(Real.exp (-x) * (x * exprel x)) := by rw [exprel_mul x]
      _ = (-x) * (Real.exp (-x) * exprel x) := by ring

/-- Left/right trivialization reflection `todd(x) = dexpInv(-x)`. -/
theorem todd_eq_dexpInv_neg (x : ℝ) : todd x = dexpInv (-x) := by
  unfold todd dexpInv
  rw [exprel_neg, mul_inv_rev, Real.exp_neg, inv_inv, mul_comm]

theorem todd_ne_zero_formula {x : ℝ} (hx : x ≠ 0) :
    todd x = x / (1 - Real.exp (-x)) := by
  have h1 : 1 - Real.exp (-x) ≠ 0 := by
    intro h0
    have heq : Real.exp (-x) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    exact hx (neg_eq_zero.mp (Real.exp_strictMono.injective heq))
  apply eq_div_of_mul_eq h1
  unfold todd dexpInv
  have hexp : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    (Real.exp x * (exprel x)⁻¹) * (1 - Real.exp (-x))
        = (Real.exp x - Real.exp x * Real.exp (-x)) * (exprel x)⁻¹ := by ring
    _ = (Real.exp x - 1) * (exprel x)⁻¹ := by rw [hexp]
    _ = (x * exprel x) * (exprel x)⁻¹ := by rw [← exprel_mul x]
    _ = x := mul_inv_cancel_right₀ (exprel_ne_zero x) x

/-- Universal Todd–Bernoulli defect `todd(x) - dexpInv(x) = x` across all `x ∈ ℝ`. -/
theorem todd_sub_dexpInv (x : ℝ) : todd x - dexpInv x = x := by
  unfold todd dexpInv
  calc
    Real.exp x * (exprel x)⁻¹ - (exprel x)⁻¹
        = (Real.exp x - 1) * (exprel x)⁻¹ := by ring
    _ = (x * exprel x) * (exprel x)⁻¹ := by rw [← exprel_mul x]
    _ = x := mul_inv_cancel_right₀ (exprel_ne_zero x) x

/-! ## 2. First-Order Derivative Jets at Zero & Global Smooth Continuity -/

private lemma monotone_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hnn : ∀ x, 0 ≤ f' x) :
    Monotone f :=
  monotone_of_deriv_nonneg (fun x => (hf x).differentiableAt) fun x => by
    rw [(hf x).deriv]; exact hnn x

private lemma exp_quad_bounds (x : ℝ) :
    min (1 / 2) (Real.exp x / 2) * x ^ 2 ≤ Real.exp x - 1 - x ∧
      Real.exp x - 1 - x ≤ max (1 / 2) (Real.exp x / 2) * x ^ 2 := by
  let φ : ℝ → ℝ := fun u => Real.exp u - 1 - u - u ^ 2 / 2
  have hφ_mono : Monotone φ := by
    refine monotone_of_hasDerivAt_nonneg
      (f' := fun u => Real.exp u - 1 - u) (fun u => ?_) (fun u => ?_)
    · have h1 := ((Real.hasDerivAt_exp u).sub_const 1).fun_sub (hasDerivAt_id u)
      have h2 := (hasDerivAt_pow 2 u).div_const 2
      exact (h1.fun_sub h2).congr_deriv (by push_cast; ring)
    · have hle := Real.add_one_le_exp u
      linarith
  let θ : ℝ → ℝ := fun u => (1 + u) * Real.exp (-u) + u ^ 2 / 2
  have hθ_mono : Monotone θ := by
    refine monotone_of_hasDerivAt_nonneg
      (f' := fun u => u * (1 - Real.exp (-u))) (fun u => ?_) (fun u => ?_)
    · have hlin : HasDerivAt (fun s : ℝ => 1 + s) (0 + 1) u :=
        (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-u) * (-1)) u := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
      have hsq := (hasDerivAt_pow 2 u).div_const 2
      convert (hlin.mul hexp).add hsq using 1
      push_cast; ring
    · rcases le_or_gt 0 u with hu | hu
      · have hle : Real.exp (-u) ≤ 1 := by
          simpa only [Real.exp_zero] using Real.exp_strictMono.monotone (neg_nonpos.mpr hu)
        exact mul_nonneg hu (sub_nonneg.mpr hle)
      · have hgt : 1 < Real.exp (-u) := by
          simpa only [Real.exp_zero] using Real.exp_strictMono (neg_pos.mpr hu)
        exact le_of_lt (mul_pos_of_neg_of_neg hu (sub_neg.mpr hgt))
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hθ0 : θ 0 = 1 := by simp [θ]
  have hexp_mul : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rcases le_or_gt 0 x with hx | hx
  · have h1 : 0 ≤ φ x := hφ0 ▸ hφ_mono hx
    have h2 : 1 ≤ θ x := hθ0 ▸ hθ_mono hx
    have hexp_ge : (1 : ℝ) / 2 ≤ Real.exp x / 2 := by
      have hge1 : 1 ≤ Real.exp x := by
        simpa only [Real.exp_zero] using Real.exp_strictMono.monotone hx
      linarith
    rw [min_eq_left hexp_ge, max_eq_right hexp_ge]
    refine ⟨by dsimp only [φ] at h1; linarith, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos x))
    have hrew : Real.exp x * θ x = (1 + x) + (Real.exp x / 2) * x ^ 2 := by
      dsimp only [θ]
      calc
        Real.exp x * ((1 + x) * Real.exp (-x) + x ^ 2 / 2)
            = (1 + x) * (Real.exp x * Real.exp (-x)) + (Real.exp x / 2) * x ^ 2 := by ring
        _ = (1 + x) + (Real.exp x / 2) * x ^ 2 := by rw [hexp_mul]; ring
    rw [mul_one, hrew] at hmul
    linarith
  · have hle0 : x ≤ 0 := le_of_lt hx
    have h1 : φ x ≤ 0 := hφ0 ▸ hφ_mono hle0
    have h2 : θ x ≤ 1 := hθ0 ▸ hθ_mono hle0
    have hexp_le : Real.exp x / 2 ≤ 1 / 2 := by
      have hle1 : Real.exp x ≤ 1 := by
        simpa only [Real.exp_zero] using Real.exp_strictMono.monotone hle0
      linarith
    rw [min_eq_right hexp_le, max_eq_left hexp_le]
    refine ⟨?_, by dsimp only [φ] at h1; linarith⟩
    have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos x))
    have hrew : Real.exp x * θ x = (1 + x) + (Real.exp x / 2) * x ^ 2 := by
      dsimp only [θ]
      calc
        Real.exp x * ((1 + x) * Real.exp (-x) + x ^ 2 / 2)
            = (1 + x) * (Real.exp x * Real.exp (-x)) + (Real.exp x / 2) * x ^ 2 := by ring
        _ = (1 + x) + (Real.exp x / 2) * x ^ 2 := by rw [hexp_mul]; ring
    rw [mul_one, hrew] at hmul
    linarith

/-- Exact first derivative `exprel'(0) = 1/2`. -/
theorem exprel_hasDerivAt_zero : HasDerivAt exprel (1 / 2) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  let lo : ℝ → ℝ := fun x => min (1 / 2) (Real.exp x / 2)
  let hi : ℝ → ℝ := fun x => max (1 / 2) (Real.exp x / 2)
  have hlo_cont : Continuous lo := continuous_const.min (Real.continuous_exp.div_const 2)
  have hhi_cont : Continuous hi := continuous_const.max (Real.continuous_exp.div_const 2)
  have hlo_lim : Tendsto lo (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2)) := by
    have h0 : lo 0 = 1 / 2 := by simp [lo]
    exact h0 ▸ hlo_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hhi_lim : Tendsto hi (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2)) := by
    have h0 : hi 0 = 1 / 2 := by simp [hi]
    exact h0 ▸ hhi_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx'
    have hslope : slope exprel 0 x = (Real.exp x - 1 - x) / x ^ 2 := by
      rw [slope_def_field, sub_zero, exprel_zero, exprel_of_ne_zero hx']
      field_simp
    rw [hslope, le_div_iff₀ hx2]
    exact (exp_quad_bounds x).1
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx'
    have hslope : slope exprel 0 x = (Real.exp x - 1 - x) / x ^ 2 := by
      rw [slope_def_field, sub_zero, exprel_zero, exprel_of_ne_zero hx']
      field_simp
    rw [hslope, div_le_iff₀ hx2]
    exact (exp_quad_bounds x).2

theorem differentiable_exprel : Differentiable ℝ exprel := by
  intro x
  by_cases hx : x = 0
  · subst hx; exact exprel_hasDerivAt_zero.differentiableAt
  · have hq : DifferentiableAt ℝ (fun y : ℝ => (Real.exp y - 1) / y) x :=
      ((Real.differentiable_exp.differentiableAt.sub (differentiableAt_const 1)).div
        differentiableAt_id hx)
    have heq : (fun y : ℝ => (Real.exp y - 1) / y) =ᶠ[𝓝 x] exprel := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact (exprel_of_ne_zero hy).symm
    exact hq.congr_of_eventuallyEq heq.symm

theorem continuous_exprel : Continuous exprel :=
  differentiable_exprel.continuous

/-- Exact first derivative `dexpInv'(0) = -1/2` (`B₁⁻ = -1/2`). -/
theorem dexpInv_hasDerivAt_zero : HasDerivAt dexpInv (-1 / 2) 0 := by
  unfold dexpInv
  exact (exprel_hasDerivAt_zero.inv (exprel_ne_zero 0)).congr_deriv (by rw [exprel_zero]; norm_num)

/-- Exact first derivative `todd'(0) = +1/2` (`B₁⁺ = +1/2`). -/
theorem todd_hasDerivAt_zero : HasDerivAt todd (1 / 2) 0 := by
  have hfun : todd = fun x : ℝ => dexpInv x + x := by
    ext x; linarith [todd_sub_dexpInv x]
  rw [hfun]
  exact (dexpInv_hasDerivAt_zero.fun_add (hasDerivAt_id (0 : ℝ))).congr_deriv (by norm_num)

/-! ## 3. Formal `PowerSeries` Correspondence over Arbitrary Commutative `ℚ`-Algebras -/

/-- Formal `exprel` power series `∑_{n ≥ 0} X^n / (n + 1)!` in `A⟦X⟧`. -/
def exprelPowerSeries (A : Type*) [CommRing A] [Algebra ℚ A] : PowerSeries A :=
  PowerSeries.mk fun n => PowerSeries.coeff (n + 1) (PowerSeries.exp A)

/-- Formal Todd characteristic series `Td(X) = X / (1 - e^{-X})` via `bernoulli'PowerSeries`. -/
def toddPowerSeries (A : Type*) [CommRing A] [Algebra ℚ A] : PowerSeries A :=
  bernoulli'PowerSeries A

lemma powerSeries_X_mul_injective {R : Type*} [Semiring R] {φ ψ : PowerSeries R}
    (h : PowerSeries.X * φ = PowerSeries.X * ψ) : φ = ψ := by
  ext n
  simpa only [PowerSeries.coeff_succ_X_mul] using congr_arg (PowerSeries.coeff (n + 1)) h

theorem X_mul_exprelPowerSeries (A : Type*) [CommRing A] [Algebra ℚ A] :
    PowerSeries.X * exprelPowerSeries A = PowerSeries.exp A - 1 := by
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, exprelPowerSeries, PowerSeries.coeff_mk,
        map_sub, PowerSeries.coeff_one]
    simp

theorem bernoulliPowerSeries_mul_exprel (A : Type*) [CommRing A] [Algebra ℚ A] :
    bernoulliPowerSeries A * exprelPowerSeries A = 1 := by
  apply powerSeries_X_mul_injective
  calc
    PowerSeries.X * (bernoulliPowerSeries A * exprelPowerSeries A)
        = bernoulliPowerSeries A * (PowerSeries.X * exprelPowerSeries A) := by ring
    _ = bernoulliPowerSeries A * (PowerSeries.exp A - 1) := by rw [X_mul_exprelPowerSeries]
    _ = PowerSeries.X * 1 := by rw [bernoulliPowerSeries_mul_exp_sub_one, mul_one]

theorem toddPowerSeries_mul_exprel (A : Type*) [CommRing A] [Algebra ℚ A] :
    toddPowerSeries A * exprelPowerSeries A = PowerSeries.exp A := by
  apply powerSeries_X_mul_injective
  calc
    PowerSeries.X * (toddPowerSeries A * exprelPowerSeries A)
        = bernoulli'PowerSeries A * (PowerSeries.X * exprelPowerSeries A) := by
            unfold toddPowerSeries; ring
    _ = bernoulli'PowerSeries A * (PowerSeries.exp A - 1) := by rw [X_mul_exprelPowerSeries]
    _ = PowerSeries.X * PowerSeries.exp A := bernoulli'PowerSeries_mul_exp_sub_one A

theorem toddPowerSeries_eq_exp_mul_bernoulli (A : Type*) [CommRing A] [Algebra ℚ A] :
    toddPowerSeries A = PowerSeries.exp A * bernoulliPowerSeries A := by
  calc
    toddPowerSeries A
        = toddPowerSeries A * (bernoulliPowerSeries A * exprelPowerSeries A) := by
            rw [bernoulliPowerSeries_mul_exprel, mul_one]
    _ = (toddPowerSeries A * exprelPowerSeries A) * bernoulliPowerSeries A := by ring
    _ = PowerSeries.exp A * bernoulliPowerSeries A := by rw [toddPowerSeries_mul_exprel]

theorem toddPowerSeries_sub_bernoulli (A : Type*) [CommRing A] [Algebra ℚ A] :
    toddPowerSeries A - bernoulliPowerSeries A = PowerSeries.X := by
  calc
    toddPowerSeries A - bernoulliPowerSeries A
        = (PowerSeries.exp A - 1) * bernoulliPowerSeries A := by
            rw [toddPowerSeries_eq_exp_mul_bernoulli]; ring
    _ = (PowerSeries.X * exprelPowerSeries A) * bernoulliPowerSeries A := by
          rw [X_mul_exprelPowerSeries]
    _ = PowerSeries.X * (bernoulliPowerSeries A * exprelPowerSeries A) := by ring
    _ = PowerSeries.X := by rw [bernoulliPowerSeries_mul_exprel, mul_one]

/-! ## 4. Noncommutative Nilpotent Operator Calculus (`N ^ k = 0`) -/

/-- Truncated exponential `∑_{j < k} N^j / j!` for a nilpotent operator `N` (`N^k = 0`). -/
def nilpotentExp {A : Type*} [Ring A] [Algebra ℚ A] (N : A) (k : ℕ) : A :=
  ∑ j ∈ Finset.range k, algebraMap ℚ A (1 / (j.factorial : ℚ)) * N ^ j

/-- Truncated `exprel` operator `∑_{j < k} N^j / (j + 1)!`. -/
def nilpotentExprel {A : Type*} [Ring A] [Algebra ℚ A] (N : A) (k : ℕ) : A :=
  ∑ j ∈ Finset.range k, algebraMap ℚ A (1 / ((j + 1).factorial : ℚ)) * N ^ j

/-- Truncated Bernoulli `dexp⁻¹` operator `∑_{j < k} (B_j / j!) N^j`. -/
def nilpotentBernoulli {A : Type*} [Ring A] [Algebra ℚ A] (N : A) (k : ℕ) : A :=
  ∑ j ∈ Finset.range k, algebraMap ℚ A (bernoulli j / (j.factorial : ℚ)) * N ^ j

/-- Truncated Todd operator `∑_{j < k} (B_j⁺ / j!) N^j`. -/
def nilpotentTodd {A : Type*} [Ring A] [Algebra ℚ A] (N : A) (k : ℕ) : A :=
  ∑ j ∈ Finset.range k, algebraMap ℚ A (bernoulli' j / (j.factorial : ℚ)) * N ^ j

lemma pow_eq_zero_of_ge {M : Type*} [MonoidWithZero M] {N : M} {k m : ℕ}
    (hN : N ^ k = 0) (hkm : k ≤ m) : N ^ m = 0 := by
  rw [← Nat.add_sub_of_le hkm, pow_add, hN, zero_mul]

/-- Fundamental nilpotent generator relation `N * nilpotentExprel(N, k) = nilpotentExp(N, k) - 1`. -/
theorem nilpotent_mul_exprel {A : Type*} [Ring A] [Algebra ℚ A]
    (N : A) {k : ℕ} (hk : 1 ≤ k) (hN : N ^ k = 0) :
    N * nilpotentExprel N k = nilpotentExp N k - 1 := by
  unfold nilpotentExprel nilpotentExp
  rw [Finset.mul_sum]
  have hterm :
      (∑ j ∈ Finset.range k, N * (algebraMap ℚ A (1 / ((j + 1).factorial : ℚ)) * N ^ j)) =
        ∑ j ∈ Finset.range k, algebraMap ℚ A (1 / ((j + 1).factorial : ℚ)) * N ^ (j + 1) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    calc
      N * (algebraMap ℚ A (1 / ((j + 1).factorial : ℚ)) * N ^ j)
          = (N * algebraMap ℚ A (1 / ((j + 1).factorial : ℚ))) * N ^ j := by rw [mul_assoc]
      _ = (algebraMap ℚ A (1 / ((j + 1).factorial : ℚ)) * N) * N ^ j := by
            rw [Algebra.commutes]
      _ = algebraMap ℚ A (1 / ((j + 1).factorial : ℚ)) * N ^ (j + 1) := by
            rw [mul_assoc, ← pow_succ']
  rw [hterm]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Finset.sum_range_succ, hN, mul_zero, add_zero]
  rw [Finset.sum_range_succ' (fun j => algebraMap ℚ A (1 / (j.factorial : ℚ)) * N ^ j) m]
  simp

private lemma sum_triangle {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → M) (k : ℕ) :
    (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (k - i), F i j) =
      ∑ m ∈ Finset.range k, ∑ i ∈ Finset.range (m + 1), F i (m - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ (fun m => ∑ i ∈ Finset.range (m + 1), F i (m - i)) k, ← ih]
    rw [Finset.sum_range_succ (fun i => ∑ j ∈ Finset.range (k + 1 - i), F i j) k]
    have hlast : (∑ j ∈ Finset.range (k + 1 - k), F k j) = F k (k - k) := by
      have hsub : k + 1 - k = 1 := by omega
      rw [hsub, Finset.sum_range_one, Nat.sub_self]
    rw [hlast, Finset.sum_range_succ (fun i => F i (k - i)) k, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hsplit : k + 1 - i = (k - i) + 1 := by omega
    rw [hsplit, Finset.sum_range_succ]

/-- Cauchy product for two truncated rational series in a nilpotent element `N` (`N^k = 0`). -/
lemma cauchy_nilpotent_mul {A : Type*} [Ring A] [Algebra ℚ A]
    (a b : ℕ → ℚ) (N : A) (k : ℕ) (hN : N ^ k = 0) :
    (∑ i ∈ Finset.range k, algebraMap ℚ A (a i) * N ^ i) *
        (∑ j ∈ Finset.range k, algebraMap ℚ A (b j) * N ^ j) =
      ∑ m ∈ Finset.range k,
        algebraMap ℚ A (∑ i ∈ Finset.range (m + 1), a i * b (m - i)) * N ^ m := by
  rw [Finset.sum_mul]
  have houter :
      (∑ i ∈ Finset.range k,
          (algebraMap ℚ A (a i) * N ^ i) * ∑ j ∈ Finset.range k, algebraMap ℚ A (b j) * N ^ j) =
        ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range (k - i),
          algebraMap ℚ A (a i * b j) * N ^ (i + j) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]
    have hterm :
        (∑ j ∈ Finset.range k,
            (algebraMap ℚ A (a i) * N ^ i) * (algebraMap ℚ A (b j) * N ^ j)) =
          ∑ j ∈ Finset.range k, algebraMap ℚ A (a i * b j) * N ^ (i + j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      calc
        (algebraMap ℚ A (a i) * N ^ i) * (algebraMap ℚ A (b j) * N ^ j)
            = algebraMap ℚ A (a i) * ((N ^ i * algebraMap ℚ A (b j)) * N ^ j) := by
                simp only [mul_assoc]
        _ = algebraMap ℚ A (a i) * ((algebraMap ℚ A (b j) * N ^ i) * N ^ j) := by
                rw [Algebra.commutes (b j) (N ^ i)]
        _ = (algebraMap ℚ A (a i) * algebraMap ℚ A (b j)) * (N ^ i * N ^ j) := by
                simp only [mul_assoc]
        _ = algebraMap ℚ A (a i * b j) * N ^ (i + j) := by
                rw [← map_mul, ← pow_add]
    rw [hterm]
    have hik : i ≤ k := Nat.le_of_lt (Finset.mem_range.mp hi)
    have hsub : Finset.range (k - i) ⊆ Finset.range k := Finset.range_mono (Nat.sub_le k i)
    refine (Finset.sum_subset hsub ?_).symm
    intro j _ hnot
    have hkj : k ≤ i + j := by
      have := Finset.mem_range.not.mp hnot
      omega
    rw [pow_eq_zero_of_ge hN hkj, mul_zero]
  rw [houter, sum_triangle (fun i j => algebraMap ℚ A (a i * b j) * N ^ (i + j)) k]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [Nat.add_sub_cancel' him]

/-- Any two rational polynomials in the same operator `N` commute. -/
lemma rat_poly_comm {A : Type*} [Ring A] [Algebra ℚ A]
    (a b : ℕ → ℚ) (N : A) (k : ℕ) :
    (∑ i ∈ Finset.range k, algebraMap ℚ A (a i) * N ^ i) *
        (∑ j ∈ Finset.range k, algebraMap ℚ A (b j) * N ^ j) =
      (∑ j ∈ Finset.range k, algebraMap ℚ A (b j) * N ^ j) *
        (∑ i ∈ Finset.range k, algebraMap ℚ A (a i) * N ^ i) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  calc
    (algebraMap ℚ A (a j) * N ^ j) * (algebraMap ℚ A (b i) * N ^ i)
        = algebraMap ℚ A (a j) * ((N ^ j * algebraMap ℚ A (b i)) * N ^ i) := by
            simp only [mul_assoc]
    _ = algebraMap ℚ A (a j) * ((algebraMap ℚ A (b i) * N ^ j) * N ^ i) := by
            rw [Algebra.commutes (b i) (N ^ j)]
    _ = (algebraMap ℚ A (a j) * algebraMap ℚ A (b i)) * (N ^ j * N ^ i) := by
            simp only [mul_assoc]
    _ = (algebraMap ℚ A (b i) * algebraMap ℚ A (a j)) * (N ^ i * N ^ j) := by
            rw [← map_mul, mul_comm (a j) (b i), map_mul, ← pow_add, add_comm j i, pow_add]
    _ = algebraMap ℚ A (b i) * ((algebraMap ℚ A (a j) * N ^ i) * N ^ j) := by
            simp only [mul_assoc]
    _ = algebraMap ℚ A (b i) * ((N ^ i * algebraMap ℚ A (a j)) * N ^ j) := by
            rw [Algebra.commutes (a j) (N ^ i)]
    _ = (algebraMap ℚ A (b i) * N ^ i) * (algebraMap ℚ A (a j) * N ^ j) := by
            simp only [mul_assoc]

private lemma rat_bernoulli_cauchy (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1),
        (bernoulli i / (i.factorial : ℚ)) * (1 / ((m - i + 1).factorial : ℚ))) =
      if m = 0 then 1 else 0 := by
  have hfm : ((m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hterm :
      (∑ i ∈ Finset.range (m + 1),
          (bernoulli i / (i.factorial : ℚ)) * (1 / ((m - i + 1).factorial : ℚ))) =
        (∑ i ∈ Finset.range (m + 1), ((m + 1).choose i : ℚ) * bernoulli i) /
          ((m + 1).factorial : ℚ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hsub : m + 1 - i = m - i + 1 := by omega
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ m + 1)
    rw [hsub] at hnat
    have hrat :
        ((m + 1).choose i : ℚ) * (i.factorial : ℚ) * ((m - i + 1).factorial : ℚ) =
          ((m + 1).factorial : ℚ) := by exact_mod_cast hnat
    have hfi : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfj : ((m - i + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    apply eq_div_of_mul_eq hfm
    rw [← hrat]
    calc
      ((bernoulli i / (i.factorial : ℚ)) * (1 / ((m - i + 1).factorial : ℚ))) *
          (((m + 1).choose i : ℚ) * (i.factorial : ℚ) * ((m - i + 1).factorial : ℚ))
          = ((m + 1).choose i : ℚ) * ((bernoulli i / (i.factorial : ℚ)) * (i.factorial : ℚ)) *
              ((1 / ((m - i + 1).factorial : ℚ)) * ((m - i + 1).factorial : ℚ)) := by ring
      _ = ((m + 1).choose i : ℚ) * bernoulli i := by
            rw [div_mul_cancel₀ _ hfi, div_mul_cancel₀ _ hfj]; ring
  rw [hterm, sum_bernoulli (m + 1)]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm]

/-- Exact two-sided nilpotent inversion `nilpotentBernoulli(N, k) * nilpotentExprel(N, k) = 1`. -/
theorem nilpotentBernoulli_mul_exprel {A : Type*} [Ring A] [Algebra ℚ A]
    (N : A) {k : ℕ} (hk : 1 ≤ k) (hN : N ^ k = 0) :
    nilpotentBernoulli N k * nilpotentExprel N k = 1 := by
  unfold nilpotentBernoulli nilpotentExprel
  rw [cauchy_nilpotent_mul (fun i => bernoulli i / (i.factorial : ℚ))
      (fun j => 1 / ((j + 1).factorial : ℚ)) N k hN]
  rw [Finset.sum_eq_single 0]
  · rw [rat_bernoulli_cauchy 0]
    simp
  · intro m _ hm0
    rw [rat_bernoulli_cauchy m, ite_eq_right hm0, map_zero, zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr hk))

theorem nilpotentExprel_mul_bernoulli {A : Type*} [Ring A] [Algebra ℚ A]
    (N : A) {k : ℕ} (hk : 1 ≤ k) (hN : N ^ k = 0) :
    nilpotentExprel N k * nilpotentBernoulli N k = 1 := by
  unfold nilpotentExprel nilpotentBernoulli
  rw [rat_poly_comm]
  exact nilpotentBernoulli_mul_exprel N hk hN

/-- Nilpotent Todd–Bernoulli defect `nilpotentTodd(N, k) - nilpotentBernoulli(N, k) = N` (`k ≥ 2`). -/
theorem nilpotentTodd_sub_bernoulli {A : Type*} [Ring A] [Algebra ℚ A]
    (N : A) {k : ℕ} (hk : 2 ≤ k) :
    nilpotentTodd N k - nilpotentBernoulli N k = N := by
  unfold nilpotentTodd nilpotentBernoulli
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
  · rw [← sub_mul, ← map_sub]
    have h1 : (bernoulli' 1 / ((1 : ℕ).factorial : ℚ)) -
        (bernoulli 1 / ((1 : ℕ).factorial : ℚ)) = 1 := by
      rw [bernoulli'_one, bernoulli_one]; norm_num
    rw [h1, map_one, pow_one, one_mul]
  · intro j _ hj1
    rw [(bernoulli_eq_bernoulli'_of_ne_one hj1).symm, sub_self]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr hk))

/-- Nilpotent Todd multiplication `nilpotentTodd(N, k) * nilpotentExprel(N, k) = nilpotentExp(N, k)`. -/
theorem nilpotentTodd_mul_exprel {A : Type*} [Ring A] [Algebra ℚ A]
    (N : A) {k : ℕ} (hk : 1 ≤ k) (hN : N ^ k = 0) :
    nilpotentTodd N k * nilpotentExprel N k = nilpotentExp N k := by
  rcases eq_or_lt_of_le hk with h1 | hk2
  · subst h1
    simp [nilpotentTodd, nilpotentExprel, nilpotentExp]
  · have hT : nilpotentTodd N k = nilpotentBernoulli N k + N :=
      eq_add_of_sub_eq' (nilpotentTodd_sub_bernoulli N hk2)
    rw [hT, add_mul, nilpotentBernoulli_mul_exprel N hk hN, nilpotent_mul_exprel N hk hN]
    abel

end

end InfoGeometry.Modular

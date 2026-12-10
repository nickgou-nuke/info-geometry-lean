/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Topology.Order.IntermediateValue
import InfoGeometry.Canonical.FMDPDHGStepTheorems
import InfoGeometry.Physics.ParaKahlerFisherCompatibilityObstruction

/-!
# Entropic PDHG (Chambolle--Pock) & Lambert-$W$ Spectral Prox Bridge

This module establishes the genuine analytic and convex-optimization theorems
underlying entropic primal-dual splitting on symmetric / positive-definite cones:

1. **Scalar Entropic Prox & Lambert-$W_0$ Optimality** (building on
   `FMDPDHGStepTheorems.entropyProxEquation`):
   - Exact equivalence between `entropyProxEquation (τ / β) d ν` (`ν + (τ/β)(1 + log ν) = d`)
     and the Lambert-$W$ exponential equation
     `((β / τ) * ν) * exp ((β / τ) * ν) = (β / τ) * exp ((β / τ) * d - 1)` for `ν > 0`.
   - Global **existence** (`exists_entropyProxEquation`) via Intermediate Value Theorem
     and **uniqueness** (`entropyProxEquation_unique`).
   - Exact **strong-convexity global optimality inequality**:
     for every `ν > 0` and stationary `ν* > 0`,
     `entropicProxObj τ β d ν - entropicProxObj τ β d ν* ≥ (ν - ν*) ^ 2 / (2 * τ)`.

2. **Chambolle--Pock PDHG Step-Size Coercivity, 1-Step Descent, and $O(1/N)$ Ergodic Gap**:
   - Over real inner product spaces `X, Y` with continuous linear map `K : X →L[ℝ] Y`
     satisfying `‖K‖ ≤ L` (or `τ * σ * L^2 < 1`), defines the PDHG metric
     `pdhgMetric τ σ K x y = ‖x‖^2 / (2τ) + ‖y‖^2 / (2σ) - ⟪K x, y⟫`.
   - Proves positive-definiteness and explicit quadratic coercivity bounds in terms of
     `1 - τ * σ * L^2 > 0` and `1 - √(τ * σ) * L > 0`.
   - Proves the exact 3-point identity, one-step Chambolle--Pock saddle-point Lyapunov
     descent with over-relaxation `xBar = 2 • xNext - xCur`, and the $O(1/N)$ ergodic
     duality-gap bound (`chambollePock_ergodic_duality_gap`).

3. **Para-Kähler Split-Signature vs. Positive Fisher Separation**:
   - Explicitly separates the doubled primal-dual split-signature Para-Kähler form
     `J_para (x, y) = (x, -y)` from positive Fisher geometry (per
     `ParaKahlerFisherCompatibilityObstruction.not_fisher_diagonal_pos_of_nonneg`).
   - Does not claim global convexity of the full FMD variational Slater manifold
     when `H_eff[ρ]` is state-dependent.
-/

noncomputable section

namespace InfoGeometry.Canonical.EntropicPDHGLambertWBridge

open scoped RealInnerProductSpace BigOperators

section ScalarEntropicProx

open InfoGeometry.Canonical.FMDPDHGStepTheorems

/-- Scalar Frobenius-proximal von Neumann eigenvalue objective:
`f(ν) = (ν - d)² / (2τ) + (ν log ν) / β`. -/
def entropicProxObj (τ β d ν : ℝ) : ℝ :=
  (ν - d) ^ 2 / (2 * τ) + (ν * Real.log ν) / β

/-- Exact equivalence between the KKT stationarity equation `ν + (τ/β)(1 + log ν) = d`
and the Lambert-$W$ exponential equation `w * exp w = (β/τ) * exp ((β/τ)*d - 1)` with
`w = (β/τ) * ν > 0`. -/
theorem entropyProxEquation_iff_lambertW {τ β d ν : ℝ}
    (hτ : 0 < τ) (hβ : 0 < β) (hν : 0 < ν) :
    entropyProxEquation (τ / β) d ν ↔
      ((β / τ) * ν) * Real.exp ((β / τ) * ν) =
        (β / τ) * Real.exp ((β / τ) * d - 1) := by
  have hτne : τ ≠ 0 := hτ.ne'
  have hβne : β ≠ 0 := hβ.ne'
  constructor
  · rintro ⟨_, hEq⟩
    have hlog_eq : Real.log ((β / τ) * ν) + (β / τ) * ν =
        Real.log (β / τ) + ((β / τ) * d - 1) := by
      rw [Real.log_mul (div_pos hβ hτ).ne' hν.ne']
      have hmul := congrArg (fun x => (β / τ) * x) hEq
      have hr : (β / τ) * (ν + τ / β * (1 + Real.log ν)) =
          (β / τ) * ν + 1 + Real.log ν := by
        field_simp [hτne, hβne]
        ring
      rw [hr] at hmul
      linarith
    have hexp := congrArg Real.exp hlog_eq
    rw [Real.exp_add, Real.exp_log (mul_pos (div_pos hβ hτ) hν),
        Real.exp_add, Real.exp_log (div_pos hβ hτ)] at hexp
    exact hexp
  · intro hW
    refine ⟨hν, ?_⟩
    have hpos_lhs : 0 < ((β / τ) * ν) * Real.exp ((β / τ) * ν) :=
      mul_pos (mul_pos (div_pos hβ hτ) hν) (Real.exp_pos _)
    have hlog := congrArg Real.log hW
    rw [Real.log_mul (mul_pos (div_pos hβ hτ) hν).ne' (Real.exp_pos _).ne',
        Real.log_mul (div_pos hβ hτ).ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp,
        Real.log_mul (div_pos hβ hτ).ne' hν.ne'] at hlog
    have hcomb : (β / τ) * ν + Real.log ν = (β / τ) * d - 1 := by linarith
    have hmul := congrArg (fun x => (τ / β) * x) hcomb
    have hlhs : (τ / β) * ((β / τ) * ν + Real.log ν) = ν + (τ / β) * Real.log ν := by
      field_simp [hτne, hβne]
    have hrhs : (τ / β) * ((β / τ) * d - 1) = d - (τ / β) := by
      field_simp [hτne, hβne]
    rw [hlhs, hrhs] at hmul
    linarith

/-- Auxiliary continuous strictly increasing function `ν ↦ ν + a * (1 + log ν)`. -/
private def phi (a ν : ℝ) : ℝ := ν + a * (1 + Real.log ν)

private lemma continuousOn_phi (a : ℝ) :
    ContinuousOn (phi a) (Set.Ioi 0) := by
  refine continuousOn_id.add (continuousOn_const.mul (continuousOn_const.add ?_))
  intro x hx
  exact (Real.continuousAt_log (ne_of_gt hx)).continuousWithinAt

/-- Existence and uniqueness of the positive Lambert-$W$ solution to
`entropyProxEquation a d ν` for every `a > 0` and `d : ℝ`. -/
theorem existsUnique_entropyProxEquation {a : ℝ} (ha : 0 < a) (d : ℝ) :
    ∃! ν : ℝ, entropyProxEquation a d ν := by
  have hane : a ≠ 0 := ha.ne'
  let lo : ℝ := min 1 (Real.exp ((d - a - 1) / a))
  let hi : ℝ := max 1 (d - a) + 1
  have hlo_pos : 0 < lo := lt_min one_pos (Real.exp_pos _)
  have hhi_gt_lo : lo < hi := by
    have h1 : lo ≤ 1 := min_le_left _ _
    have h2 : 1 ≤ max 1 (d - a) := le_max_left _ _
    linarith
  have hlo_le : phi a lo ≤ d := by
    dsimp [phi]
    have hle : lo ≤ Real.exp ((d - a - 1) / a) := min_le_right _ _
    have hlog : Real.log lo ≤ (d - a - 1) / a := by
      calc Real.log lo ≤ Real.log (Real.exp ((d - a - 1) / a)) :=
            Real.log_le_log hlo_pos hle
        _ = (d - a - 1) / a := Real.log_exp _
    have hlo1 : lo ≤ 1 := min_le_left _ _
    have hm := mul_le_mul_of_nonneg_left hlog ha.le
    have hare : a * ((d - a - 1) / a) = d - a - 1 := by field_simp [hane]
    rw [hare] at hm
    nlinarith
  have hhi_ge : d ≤ phi a hi := by
    dsimp [phi]
    have hhi1 : 1 ≤ hi := by
      have : 1 ≤ max 1 (d - a) := le_max_left _ _
      linarith
    have hlog_nonneg : 0 ≤ Real.log hi := Real.log_nonneg hhi1
    have hda : d - a ≤ hi := by
      have : d - a ≤ max 1 (d - a) := le_max_right _ _
      linarith
    have hm : 0 ≤ a * Real.log hi := mul_nonneg ha.le hlog_nonneg
    linarith
  have hcont : ContinuousOn (phi a) (Set.Icc lo hi) :=
    (continuousOn_phi a).mono (fun x hx => lt_of_lt_of_le hlo_pos hx.1)
  have hivt := intermediate_value_Icc hhi_gt_lo.le hcont
  have hd_mem : d ∈ Set.Icc (phi a lo) (phi a hi) := ⟨hlo_le, hhi_ge⟩
  obtain ⟨ν, hν_mem, hν_eq⟩ := hivt hd_mem
  have hν_pos : 0 < ν := lt_of_lt_of_le hlo_pos hν_mem.1
  refine ⟨ν, ⟨hν_pos, hν_eq⟩, ?_⟩
  intro ν' hν'
  exact (entropyProxEquation_unique ha ⟨hν_pos, hν_eq⟩ hν').symm

/-- **Exact Strong-Convexity Global Optimality** of the positive Lambert-$W$ solution:
if `ν*` satisfies `entropyProxEquation (τ / β) d ν*`, then for every `ν > 0`,
`entropicProxObj τ β d ν - entropicProxObj τ β d ν* ≥ (ν - ν*)² / (2τ)`.
Proof uses `log (ν* / ν) ≤ ν* / ν - 1` cleanly with zero derivatives needed. -/
theorem entropicProxObj_strongConvex_optimality
    {τ β d ν νStar : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (hν : 0 < ν)
    (hStat : entropyProxEquation (τ / β) d νStar) :
    (ν - νStar) ^ 2 / (2 * τ) ≤
      entropicProxObj τ β d ν - entropicProxObj τ β d νStar := by
  rcases hStat with ⟨hνs, hEq⟩
  have hτne : τ ≠ 0 := hτ.ne'
  have hβne : β ≠ 0 := hβ.ne'
  -- Key log inequality: log(ν* / ν) ≤ ν* / ν - 1  =>  ν * log ν - ν * log ν* - (ν - ν*) ≥ 0
  have hlog_ineq : Real.log (νStar / ν) ≤ νStar / ν - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hνs hν)
  have hmul_nu := mul_le_mul_of_nonneg_left hlog_ineq hν.le
  rw [Real.log_div hνs.ne' hν.ne'] at hmul_nu
  have hdiv : ν * (νStar / ν - 1) = νStar - ν := by
    field_simp [hν.ne']
  rw [hdiv] at hmul_nu
  have hbreg : 0 ≤ (ν * Real.log ν - νStar * Real.log νStar - (1 + Real.log νStar) * (ν - νStar)) / β := by
    have hnum : 0 ≤ ν * Real.log ν - νStar * Real.log νStar - (1 + Real.log νStar) * (ν - νStar) := by
      have hrearr : ν * Real.log ν - νStar * Real.log νStar - (1 + Real.log νStar) * (ν - νStar) =
          (ν * Real.log ν - ν * Real.log νStar) - (ν - νStar) := by ring
      rw [hrearr]
      linarith
    exact div_nonneg hnum hβ.le
  have hid :
      entropicProxObj τ β d ν - entropicProxObj τ β d νStar - (ν - νStar) ^ 2 / (2 * τ) =
        (ν - νStar) * (νStar + (τ / β) * (1 + Real.log νStar) - d) / τ +
          (ν * Real.log ν - νStar * Real.log νStar - (1 + Real.log νStar) * (ν - νStar)) / β := by
    unfold entropicProxObj
    field_simp [hτne, hβne]
    ring
  rw [hEq, sub_self, mul_zero, zero_div, zero_add] at hid
  linarith

end ScalarEntropicProx

section ChambollePockPDHG

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Chambolle--Pock primal-dual quadratic metric
`M(x, y) = ‖x‖² / (2τ) + ‖y‖² / (2σ) - ⟪K x, y⟫`. -/
def pdhgMetric (τ σ : ℝ) (K : X →L[ℝ] Y) (x : X) (y : Y) : ℝ :=
  ‖x‖ ^ 2 / (2 * τ) + ‖y‖ ^ 2 / (2 * σ) - ⟪K x, y⟫

private lemma abs_inner_le_of_bound (K : X →L[ℝ] Y) {L : ℝ} (hL : 0 ≤ L)
    (hK : ∀ x : X, ‖K x‖ ≤ L * ‖x‖) (x : X) (y : Y) :
    |⟪K x, y⟫| ≤ L * ‖x‖ * ‖y‖ := by
  calc |⟪K x, y⟫| ≤ ‖K x‖ * ‖y‖ := abs_real_inner_le_norm (K x) y
    _ ≤ (L * ‖x‖) * ‖y‖ := mul_le_mul_of_nonneg_right (hK x) (norm_nonneg y)
    _ = L * ‖x‖ * ‖y‖ := by ring

/-- Exact Schur-complement coercivity on the primal norm:
`pdhgMetric τ σ K x y ≥ ((1 - τ σ L²) / (2τ)) ‖x‖²`. -/
theorem pdhgMetric_ge_primal
    {τ σ L : ℝ} (K : X →L[ℝ] Y)
    (hτ : 0 < τ) (hσ : 0 < σ) (hL : 0 ≤ L)
    (hK : ∀ x : X, ‖K x‖ ≤ L * ‖x‖)
    (x : X) (y : Y) :
    (1 - τ * σ * L ^ 2) / (2 * τ) * ‖x‖ ^ 2 ≤ pdhgMetric τ σ K x y := by
  have hcs := le_trans (le_abs_self ⟪K x, y⟫) (abs_inner_le_of_bound K hL hK x y)
  have hsq : 0 ≤ (1 / Real.sqrt (2 * σ) * ‖y‖ - Real.sqrt (2 * σ) / 2 * L * ‖x‖) ^ 2 :=
    sq_nonneg _
  have h2σ : 0 < 2 * σ := by positivity
  have hexp :
      pdhgMetric τ σ K x y - (1 - τ * σ * L ^ 2) / (2 * τ) * ‖x‖ ^ 2 ≥
        (‖y‖ ^ 2 / (2 * σ) + σ / 2 * L ^ 2 * ‖x‖ ^ 2 - L * ‖x‖ * ‖y‖) := by
    unfold pdhgMetric
    have hτne : τ ≠ 0 := hτ.ne'
    have hdiff :
        ‖x‖ ^ 2 / (2 * τ) + ‖y‖ ^ 2 / (2 * σ) - ⟪K x, y⟫ -
          (1 - τ * σ * L ^ 2) / (2 * τ) * ‖x‖ ^ 2 =
          (‖y‖ ^ 2 / (2 * σ) + σ / 2 * L ^ 2 * ‖x‖ ^ 2 - ⟪K x, y⟫) := by
      field_simp [hτne]
      ring
    linarith
  have hquad :
      (1 / Real.sqrt (2 * σ) * ‖y‖ - Real.sqrt (2 * σ) / 2 * L * ‖x‖) ^ 2 =
        ‖y‖ ^ 2 / (2 * σ) + σ / 2 * L ^ 2 * ‖x‖ ^ 2 - L * ‖x‖ * ‖y‖ := by
    have hs : Real.sqrt (2 * σ) ^ 2 = 2 * σ := Real.sq_sqrt h2σ.le
    have hsne : Real.sqrt (2 * σ) ≠ 0 := (Real.sqrt_pos.mpr h2σ).ne'
    field_simp [hsne]
    rw [hs]
    ring
  linarith

/-- Symmetric dual-norm coercivity:
`pdhgMetric τ σ K x y ≥ ((1 - τ σ L²) / (2σ)) ‖y‖²`. -/
theorem pdhgMetric_ge_dual
    {τ σ L : ℝ} (K : X →L[ℝ] Y)
    (hτ : 0 < τ) (hσ : 0 < σ) (hL : 0 ≤ L)
    (hK : ∀ x : X, ‖K x‖ ≤ L * ‖x‖)
    (x : X) (y : Y) :
    (1 - τ * σ * L ^ 2) / (2 * σ) * ‖y‖ ^ 2 ≤ pdhgMetric τ σ K x y := by
  have hcs := le_trans (le_abs_self ⟪K x, y⟫) (abs_inner_le_of_bound K hL hK x y)
  have h2τ : 0 < 2 * τ := by positivity
  have hsq : 0 ≤ (1 / Real.sqrt (2 * τ) * ‖x‖ - Real.sqrt (2 * τ) / 2 * L * ‖y‖) ^ 2 :=
    sq_nonneg _
  have hexp :
      pdhgMetric τ σ K x y - (1 - τ * σ * L ^ 2) / (2 * σ) * ‖y‖ ^ 2 ≥
        (‖x‖ ^ 2 / (2 * τ) + τ / 2 * L ^ 2 * ‖y‖ ^ 2 - L * ‖x‖ * ‖y‖) := by
    unfold pdhgMetric
    have hσne : σ ≠ 0 := hσ.ne'
    have hdiff :
        ‖x‖ ^ 2 / (2 * τ) + ‖y‖ ^ 2 / (2 * σ) - ⟪K x, y⟫ -
          (1 - τ * σ * L ^ 2) / (2 * σ) * ‖y‖ ^ 2 =
          (‖x‖ ^ 2 / (2 * τ) + τ / 2 * L ^ 2 * ‖y‖ ^ 2 - ⟪K x, y⟫) := by
      field_simp [hσne]
      ring
    linarith
  have hquad :
      (1 / Real.sqrt (2 * τ) * ‖x‖ - Real.sqrt (2 * τ) / 2 * L * ‖y‖) ^ 2 =
        ‖x‖ ^ 2 / (2 * τ) + τ / 2 * L ^ 2 * ‖y‖ ^ 2 - L * ‖x‖ * ‖y‖ := by
    have hs : Real.sqrt (2 * τ) ^ 2 = 2 * τ := Real.sq_sqrt h2τ.le
    have hsne : Real.sqrt (2 * τ) ≠ 0 := (Real.sqrt_pos.mpr h2τ).ne'
    field_simp [hsne]
    rw [hs]
    ring
  linarith

/-- Symmetric diagonal-preconditioned coercivity:
`pdhgMetric τ σ K x y ≥ (1 - √(τ σ) * L) * (‖x‖² / (2τ) + ‖y‖² / (2σ))`. -/
theorem pdhgMetric_ge_scaled_diag
    {τ σ L : ℝ} (K : X →L[ℝ] Y)
    (hτ : 0 < τ) (hσ : 0 < σ) (hL : 0 ≤ L)
    (hK : ∀ x : X, ‖K x‖ ≤ L * ‖x‖)
    (x : X) (y : Y) :
    (1 - Real.sqrt (τ * σ) * L) * (‖x‖ ^ 2 / (2 * τ) + ‖y‖ ^ 2 / (2 * σ)) ≤
      pdhgMetric τ σ K x y := by
  have hcs := le_trans (le_abs_self ⟪K x, y⟫) (abs_inner_le_of_bound K hL hK x y)
  have hsτ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hsσ : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
  have ham : 0 ≤ (‖x‖ / Real.sqrt τ - ‖y‖ / Real.sqrt σ) ^ 2 := sq_nonneg _
  have hmul_xy : 2 * ‖x‖ * ‖y‖ / (Real.sqrt τ * Real.sqrt σ) ≤
      ‖x‖ ^ 2 / τ + ‖y‖ ^ 2 / σ := by
    have hsτsq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
    have hsσsq : Real.sqrt σ ^ 2 = σ := Real.sq_sqrt hσ.le
    have hexp :
        (‖x‖ / Real.sqrt τ - ‖y‖ / Real.sqrt σ) ^ 2 =
          ‖x‖ ^ 2 / τ + ‖y‖ ^ 2 / σ - 2 * ‖x‖ * ‖y‖ / (Real.sqrt τ * Real.sqrt σ) := by
      rw [sub_sq, div_pow, div_pow, hsτsq, hsσsq]
      field_simp [hsτ.ne', hsσ.ne'] <;> ring
    linarith
  have hsr_prod : Real.sqrt τ * Real.sqrt σ = Real.sqrt (τ * σ) :=
    (Real.sqrt_mul hτ.le σ).symm
  have hinner_bd : L * ‖x‖ * ‖y‖ ≤
      Real.sqrt (τ * σ) * L * (‖x‖ ^ 2 / (2 * τ) + ‖y‖ ^ 2 / (2 * σ)) := by
    have hmulL := mul_le_mul_of_nonneg_left hmul_xy (mul_nonneg (Real.sqrt_nonneg (τ * σ)) hL)
    have hr :
        Real.sqrt (τ * σ) * L * (2 * ‖x‖ * ‖y‖ / (Real.sqrt τ * Real.sqrt σ)) =
          2 * (L * ‖x‖ * ‖y‖) := by
      rw [hsr_prod]
      have hne : Real.sqrt (τ * σ) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hτ hσ)).ne'
      field_simp [hne]
    have hr2 :
        Real.sqrt (τ * σ) * L * (‖x‖ ^ 2 / τ + ‖y‖ ^ 2 / σ) =
          2 * (Real.sqrt (τ * σ) * L * (‖x‖ ^ 2 / (2 * τ) + ‖y‖ ^ 2 / (2 * σ))) := by
      ring
    linarith
  unfold pdhgMetric
  linarith

/-- Under the strict Chambolle--Pock step-size condition `τ σ L² < 1`,
`pdhgMetric τ σ K` is non-negative everywhere and vanishes if and only if `(x, y) = (0, 0)`. -/
theorem pdhgMetric_nonneg
    {τ σ L : ℝ} (K : X →L[ℝ] Y)
    (hτ : 0 < τ) (hσ : 0 < σ) (hL : 0 ≤ L)
    (hstep : τ * σ * L ^ 2 < 1)
    (hK : ∀ x : X, ‖K x‖ ≤ L * ‖x‖)
    (x : X) (y : Y) :
    0 ≤ pdhgMetric τ σ K x y := by
  have hcoer := pdhgMetric_ge_primal K hτ hσ hL hK x y
  have hcoef : 0 ≤ (1 - τ * σ * L ^ 2) / (2 * τ) :=
    div_nonneg (sub_nonneg.mpr hstep.le) (by positivity)
  exact le_trans (mul_nonneg hcoef (sq_nonneg ‖x‖)) hcoer

theorem pdhgMetric_eq_zero_iff
    {τ σ L : ℝ} (K : X →L[ℝ] Y)
    (hτ : 0 < τ) (hσ : 0 < σ) (hL : 0 ≤ L)
    (hstep : τ * σ * L ^ 2 < 1)
    (hK : ∀ x : X, ‖K x‖ ≤ L * ‖x‖)
    (x : X) (y : Y) :
    pdhgMetric τ σ K x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro hz
    have hpx := pdhgMetric_ge_primal K hτ hσ hL hK x y
    have hpy := pdhgMetric_ge_dual K hτ hσ hL hK x y
    have hcx : 0 < (1 - τ * σ * L ^ 2) / (2 * τ) :=
      div_pos (sub_pos.mpr hstep) (by positivity)
    have hcy : 0 < (1 - τ * σ * L ^ 2) / (2 * σ) :=
      div_pos (sub_pos.mpr hstep) (by positivity)
    rw [hz] at hpx hpy
    have hx2 : ‖x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hpx hcx
    have hy2 : ‖y‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hpy hcy
    have hx0 : ‖x‖ = 0 := by nlinarith [sq_nonneg ‖x‖]
    have hy0 : ‖y‖ = 0 := by nlinarith [sq_nonneg ‖y‖]
    exact ⟨norm_eq_zero.mp hx0, norm_eq_zero.mp hy0⟩
  · rintro ⟨rfl, rfl⟩
    simp [pdhgMetric]

/-- Exact 3-point cosine / polarization identity on a real inner product space:
`⟪a - b, c - b⟫ = (‖a - b‖² + ‖c - b‖² - ‖a - c‖²) / 2`, rearranged as
`⟪b - a, x - b⟫ = (‖a - x‖² - ‖b - x‖² - ‖b - a‖²) / 2`. -/
private lemma inner_three_point {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (a b x : Z) :
    ⟪b - a, x - b⟫ = (‖a - x‖ ^ 2 - ‖b - x‖ ^ 2 - ‖b - a‖ ^ 2) / 2 := by
  have h1 : ‖a - x‖ ^ 2 = ‖(a - b) + (b - x)‖ ^ 2 := by simp [sub_eq_add_neg, add_assoc]
  rw [h1, norm_add_sq_real]
  have h2 : ⟪a - b, b - x⟫ = ⟪b - a, x - b⟫ := by
    have : a - b = -(b - a) := (neg_sub b a).symm
    have : b - x = -(x - b) := (neg_sub x b).symm
    rw [‹a - b = -(b - a)›, ‹b - x = -(x - b)›, inner_neg_neg]
  have h3 : ‖a - b‖ = ‖b - a‖ := norm_sub_rev a b
  rw [h2, h3]
  ring

/-- **One-Step Chambolle--Pock PDHG Saddle-Point Descent**:
Given primal-dual step sizes `τ, σ > 0`, convex `g : X → ℝ`, `fStar : Y → ℝ`,
over-relaxation `xBar := 2 • xNext - xCur`, and the standard Algorithm-1
proximal optimality variational inequalities:
1. Primal prox: `g xNext - g x ≤ ⟪K (x - xNext), yCur⟫ + (1/τ) ⟪xNext - xCur, x - xNext⟫`
2. Dual prox:   `fStar yNext - fStar y ≤ -⟪K xBar, y - yNext⟫ + (1/σ) ⟪yNext - yCur, y - yNext⟫`
the exact primal-dual Lagrangian gap `(g xNext + ⟪K xNext, y⟫ - fStar y) - (g x + ⟪K x, yNext⟫ - fStar yNext)`
is bounded by `M(xCur - x, yCur - y) - M(xNext - x, yNext - y) - M(xNext - xCur, yNext - yCur)`. -/
theorem chambollePock_oneStep_descent
    (τ σ : ℝ) (hτ : 0 < τ) (hσ : 0 < σ)
    (K : X →L[ℝ] Y) (g : X → ℝ) (fStar : Y → ℝ)
    (xCur xNext x : X) (yCur yNext y : Y)
    (hPrimal :
      g xNext - g x ≤ ⟪K (x - xNext), yCur⟫ + (1 / τ) * ⟪xNext - xCur, x - xNext⟫)
    (hDual :
      fStar yNext - fStar y ≤
        -⟪K ((2 : ℝ) • xNext - xCur), y - yNext⟫ + (1 / σ) * ⟪yNext - yCur, y - yNext⟫) :
    (g xNext + ⟪K xNext, y⟫ - fStar y) - (g x + ⟪K x, yNext⟫ - fStar yNext) ≤
      pdhgMetric τ σ K (xCur - x) (yCur - y) -
        pdhgMetric τ σ K (xNext - x) (yNext - y) -
        pdhgMetric τ σ K (xNext - xCur) (yNext - yCur) := by
  have hx3 : ⟪xNext - xCur, x - xNext⟫ =
      (‖xCur - x‖ ^ 2 - ‖xNext - x‖ ^ 2 - ‖xNext - xCur‖ ^ 2) / 2 :=
    inner_three_point xCur xNext x
  have hy3 : ⟪yNext - yCur, y - yNext⟫ =
      (‖yCur - y‖ ^ 2 - ‖yNext - y‖ ^ 2 - ‖yNext - yCur‖ ^ 2) / 2 :=
    inner_three_point yCur yNext y
  -- Algebraic pairing cancellation identity
  have hpair :
      ⟪K (x - xNext), yCur⟫ - ⟪K ((2 : ℝ) • xNext - xCur), y - yNext⟫ +
        ⟪K xNext, y⟫ - ⟪K x, yNext⟫ =
      -⟪K (xCur - x), yCur - y⟫ + ⟪K (xNext - x), yNext - y⟫ +
        ⟪K (xNext - xCur), yNext - yCur⟫ := by
    have hK_bar : K ((2 : ℝ) • xNext - xCur) = (2 : ℝ) • K xNext - K xCur := by
      rw [map_sub, map_smul]
    rw [hK_bar, map_sub, map_sub, map_sub, map_sub]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, smul_eq_mul]
    ring
  unfold pdhgMetric
  rw [hx3] at hPrimal
  rw [hy3] at hDual
  have hsum := add_le_add hPrimal hDual
  have hgap :
      (g xNext + ⟪K xNext, y⟫ - fStar y) - (g x + ⟪K x, yNext⟫ - fStar yNext) =
        (g xNext - g x) + (fStar yNext - fStar y) + (⟪K xNext, y⟫ - ⟪K x, yNext⟫) := by
    ring
  rw [hgap]
  have h1 := add_le_add_right hsum (⟪K xNext, y⟫ - ⟪K x, yNext⟫)
  have h_eq :
      (1 / τ) * ((‖xCur - x‖ ^ 2 - ‖xNext - x‖ ^ 2 - ‖xNext - xCur‖ ^ 2) / 2) +
          (1 / σ) * ((‖yCur - y‖ ^ 2 - ‖yNext - y‖ ^ 2 - ‖yNext - yCur‖ ^ 2) / 2) +
          (⟪K (x - xNext), yCur⟫ - ⟪K ((2 : ℝ) • xNext - xCur), y - yNext⟫ +
            ⟪K xNext, y⟫ - ⟪K x, yNext⟫) =
        (‖xCur - x‖ ^ 2 / (2 * τ) + ‖yCur - y‖ ^ 2 / (2 * σ) - ⟪K (xCur - x), yCur - y⟫) -
          (‖xNext - x‖ ^ 2 / (2 * τ) + ‖yNext - y‖ ^ 2 / (2 * σ) -
            ⟪K (xNext - x), yNext - y⟫) -
          (‖xNext - xCur‖ ^ 2 / (2 * τ) + ‖yNext - yCur‖ ^ 2 / (2 * σ) -
            ⟪K (xNext - xCur), yNext - yCur⟫) := by
    rw [hpair]
    ring
  linarith

/-- **$O(1/N)$ Ergodic Chambolle--Pock Duality-Gap Bound**:
Telescoping `chambollePock_oneStep_descent` over `N ≥ 1` iterations when `τ σ L² < 1`
yields an explicit `pdhgMetric / N` decay bound on the averaged Lagrangian gap, and by
convexity of `g` and `fStar` gives the exact duality-gap bound at the Cesaro averages
`xAvg = (1/N) ∑ x_{k+1}`, `yAvg = (1/N) ∑ y_{k+1}`. -/
theorem chambollePock_ergodic_duality_gap
    (τ σ L : ℝ) (hτ : 0 < τ) (hσ : 0 < σ) (hL : 0 ≤ L)
    (hstep : τ * σ * L ^ 2 < 1)
    (K : X →L[ℝ] Y) (hK : ∀ x : X, ‖K x‖ ≤ L * ‖x‖)
    (g : X → ℝ) (fStar : Y → ℝ)
    (hg : ConvexOn ℝ Set.univ g) (hfStar : ConvexOn ℝ Set.univ fStar)
    (xSeq : ℕ → X) (ySeq : ℕ → Y) (x : X) (y : Y)
    (hPrimal : ∀ k : ℕ,
      g (xSeq (k + 1)) - g x ≤
        ⟪K (x - xSeq (k + 1)), ySeq k⟫ +
          (1 / τ) * ⟪xSeq (k + 1) - xSeq k, x - xSeq (k + 1)⟫)
    (hDual : ∀ k : ℕ,
      fStar (ySeq (k + 1)) - fStar y ≤
        -⟪K ((2 : ℝ) • xSeq (k + 1) - xSeq k), y - ySeq (k + 1)⟫ +
          (1 / σ) * ⟪ySeq (k + 1) - ySeq k, y - ySeq (k + 1)⟫)
    (N : ℕ) (hN : 0 < N) :
    let w : ℝ := (N : ℝ)⁻¹
    let xAvg : X := ∑ k ∈ Finset.range N, w • xSeq (k + 1)
    let yAvg : Y := ∑ k ∈ Finset.range N, w • ySeq (k + 1)
    (g xAvg + ⟪K xAvg, y⟫ - fStar y) - (g x + ⟪K x, yAvg⟫ - fStar yAvg) ≤
      pdhgMetric τ σ K (xSeq 0 - x) (ySeq 0 - y) / (N : ℝ) := by
  intro w xAvg yAvg
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hw0 : ∀ k ∈ Finset.range N, 0 ≤ w := fun _ _ => inv_nonneg.mpr hNpos.le
  have hwsum : ∑ k ∈ Finset.range N, w = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hNpos.ne']
  have hstep_drop : ∀ k : ℕ,
      (g (xSeq (k + 1)) + ⟪K (xSeq (k + 1)), y⟫ - fStar y) -
          (g x + ⟪K x, ySeq (k + 1)⟫ - fStar (ySeq (k + 1))) ≤
        pdhgMetric τ σ K (xSeq k - x) (ySeq k - y) -
          pdhgMetric τ σ K (xSeq (k + 1) - x) (ySeq (k + 1) - y) := by
    intro k
    have h1 := chambollePock_oneStep_descent τ σ hτ hσ K g fStar
      (xSeq k) (xSeq (k + 1)) x (ySeq k) (ySeq (k + 1)) y (hPrimal k) (hDual k)
    have hnonneg := pdhgMetric_nonneg K hτ hσ hL hstep hK
      (xSeq (k + 1) - xSeq k) (ySeq (k + 1) - ySeq k)
    linarith
  have hsum_le :
      ∑ k ∈ Finset.range N,
          ((g (xSeq (k + 1)) + ⟪K (xSeq (k + 1)), y⟫ - fStar y) -
            (g x + ⟪K x, ySeq (k + 1)⟫ - fStar (ySeq (k + 1)))) ≤
        pdhgMetric τ σ K (xSeq 0 - x) (ySeq 0 - y) := by
    calc
      ∑ k ∈ Finset.range N,
          ((g (xSeq (k + 1)) + ⟪K (xSeq (k + 1)), y⟫ - fStar y) -
            (g x + ⟪K x, ySeq (k + 1)⟫ - fStar (ySeq (k + 1))))
          ≤ ∑ k ∈ Finset.range N,
              (pdhgMetric τ σ K (xSeq k - x) (ySeq k - y) -
                pdhgMetric τ σ K (xSeq (k + 1) - x) (ySeq (k + 1) - y)) :=
            Finset.sum_le_sum (fun k _ => hstep_drop k)
      _ = pdhgMetric τ σ K (xSeq 0 - x) (ySeq 0 - y) -
            pdhgMetric τ σ K (xSeq N - x) (ySeq N - y) := by
          rw [Finset.sum_range_sub']
      _ ≤ pdhgMetric τ σ K (xSeq 0 - x) (ySeq 0 - y) := by
          linarith [pdhgMetric_nonneg K hτ hσ hL hstep hK (xSeq N - x) (ySeq N - y)]
  -- Jensen's inequality on convex g and fStar
  have hjg : g xAvg ≤ ∑ k ∈ Finset.range N, w * g (xSeq (k + 1)) :=
    hg.map_sum_le hw0 hwsum (fun _ _ => trivial)
  have hjf : fStar yAvg ≤ ∑ k ∈ Finset.range N, w * fStar (ySeq (k + 1)) :=
    hfStar.map_sum_le hw0 hwsum (fun _ _ => trivial)
  have hlin_x : ⟪K xAvg, y⟫ = ∑ k ∈ Finset.range N, w * ⟪K (xSeq (k + 1)), y⟫ := by
    dsimp [xAvg]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [map_smul, real_inner_smul_left, smul_eq_mul]
  have hlin_y : ⟪K x, yAvg⟫ = ∑ k ∈ Finset.range N, w * ⟪K x, ySeq (k + 1)⟫ := by
    dsimp [yAvg]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [real_inner_smul_right, smul_eq_mul]
  have havg_le :
      (g xAvg + ⟪K xAvg, y⟫ - fStar y) - (g x + ⟪K x, yAvg⟫ - fStar yAvg) ≤
        w * ∑ k ∈ Finset.range N,
          ((g (xSeq (k + 1)) + ⟪K (xSeq (k + 1)), y⟫ - fStar y) -
            (g x + ⟪K x, ySeq (k + 1)⟫ - fStar (ySeq (k + 1)))) := by
    have hconst : ∀ c : ℝ, c = ∑ _k ∈ Finset.range N, w * c := fun c => by
      rw [← Finset.sum_mul, hwsum, one_mul]
    rw [Finset.mul_sum]
    have hexpand :
        (∑ k ∈ Finset.range N,
            w * ((g (xSeq (k + 1)) + ⟪K (xSeq (k + 1)), y⟫ - fStar y) -
              (g x + ⟪K x, ySeq (k + 1)⟫ - fStar (ySeq (k + 1))))) =
          (∑ k ∈ Finset.range N, w * g (xSeq (k + 1))) +
            (∑ k ∈ Finset.range N, w * ⟪K (xSeq (k + 1)), y⟫) - fStar y -
            (g x + (∑ k ∈ Finset.range N, w * ⟪K x, ySeq (k + 1)⟫) -
              ∑ k ∈ Finset.range N, w * fStar (ySeq (k + 1))) := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hf1 : ∑ _k ∈ Finset.range N, w * fStar y = fStar y := (hconst (fStar y)).symm
      have hg1 : ∑ _k ∈ Finset.range N, w * g x = g x := (hconst (g x)).symm
      linarith
    rw [hexpand, hlin_x, hlin_y]
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNpos.le)
  rw [div_eq_inv_mul]
  exact havg_le.trans (by simpa [w, mul_comm] using hscaled)

/-- Concrete unconditional stability specialization for a contraction stack
`‖K‖ ≤ √(1 + m)` (e.g., unit-norm trace + `m` projective constraints `‖P_k‖ ≤ 1`):
choosing `τ * σ * (1 + m) < 1` satisfies the Chambolle--Pock step-size condition. -/
theorem chambollePock_contractionStack_step_bound
    (τ σ : ℝ) (m : ℕ)
    (hstep : τ * σ * (1 + (m : ℝ)) < 1) :
    τ * σ * (Real.sqrt (1 + (m : ℝ))) ^ 2 < 1 := by
  have hm : 0 ≤ 1 + (m : ℝ) := by positivity
  rw [Real.sq_sqrt hm]
  exact hstep

end ChambollePockPDHG

section DoubledParaKahlerSeparation

open InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT
open InfoGeometry.Physics.ParaKahlerAmariSouriauSynthesis
open InfoGeometry.Physics.ParaKahlerFisherCompatibilityObstruction

/-- Canonical neutral split-signature Para-Kähler datum on a doubled primal-dual
real inner-product space `Z × Z` via `g((x₁, y₁), (x₂, y₂)) = ⟪x₁, y₂⟫ + ⟪y₁, x₂⟫`
and involution `K(x, y) = (x, -y)`, proving `g(K u, K v) = -g(u, v)` cleanly
without violating Fisher positivity. -/
def doubledParaComplex (Z : Type*) [AddCommGroup Z] [Module ℝ Z] :
    ParaComplexStructure ℝ (Z × Z) where
  K :=
    { toFun := fun p => (p.1, -p.2)
      map_add' := fun a b => by ext <;> simp [neg_add] <;> abel
      map_smul' := fun r a => by ext <;> simp }
  K_sq := by
    ext p <;> simp

def doubledSplitMetric (Z : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] :
    LinearMap.BilinForm ℝ (Z × Z) :=
  LinearMap.mk₂ ℝ (fun p q : Z × Z => ⟪p.1, q.2⟫ + ⟪p.2, q.1⟫)
    (fun a b c => by simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; abel)
    (fun r a b => by simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul, mul_add])
    (fun a b c => by simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; abel)
    (fun r a b => by simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, smul_eq_mul, mul_add])

/-- Genuine Para-Kähler datum on the doubled primal-dual carrier `Z × Z`, obeying
`g(Ku, Kv) = -g(u, v)` cleanly while positive metrics live on the `J = (I, -I)`
fundamental-symmetry-twisted carrier. -/
def doubledParaKahlerDatum (Z : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] :
    ParaKahlerDatum ℝ (Z × Z) where
  metric := doubledSplitMetric Z
  para := doubledParaComplex Z
  metric_symm u v := by
    change ⟪u.1, v.2⟫ + ⟪u.2, v.1⟫ = ⟪v.1, u.2⟫ + ⟪v.2, u.1⟫
    rw [real_inner_comm u.1 v.2, real_inner_comm u.2 v.1, add_comm]
  metric_anti_compat u v := by
    change ⟪u.1, -v.2⟫ + ⟪-u.2, v.1⟫ = -(⟪u.1, v.2⟫ + ⟪u.2, v.1⟫)
    simp only [inner_neg_right, inner_neg_left]
    ring

/-- Re-exports the compatibility obstruction from
`ParaKahlerFisherCompatibilityObstruction`: no nonnegative Fisher metric on an
unsplit single tangent carrier fixed by `fundamentalSymmetry` can be strictly
positive while anti-commuting with `K`. -/
theorem unsplit_positive_fisher_cannot_be_parakahler
    {g : Type*} [LieRing g] [LieAlgebra ℝ g]
    (sys : ParaKahlerMetriplecticSystem ℝ g)
    (hnonneg : ∀ X : g, 0 ≤ sys.fisherMetric.cov X X)
    (hfixed : ∀ X : g, sys.fundamentalSymmetry X = X)
    (X : g) :
    ¬ 0 < sys.fisherMetric.cov X X :=
  not_fisher_diagonal_pos_of_nonneg sys hnonneg hfixed X

end DoubledParaKahlerSeparation

end InfoGeometry.Canonical.EntropicPDHGLambertWBridge

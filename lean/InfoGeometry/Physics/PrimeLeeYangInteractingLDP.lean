/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.PrimeChainTransferMatrixAndFieldHS
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Interacting Prime-Chain Large Deviation Principle and HS Laplace Upper Bound

Completes Item 2 of the Prime Lee–Yang stack:
1. **Finite-volume interacting Gibbs probability, scaled CGF, and exact Cramér / Chernoff
   tail upper bound** for any observable `M : (Fin n → IsingSpin) → ℝ` on the interacting
   prime-chain Gibbs measure.
2. **Thermodynamic-limit asymptotic LDP upper bound** from convergence of the scaled CGF.
3. **Hubbard–Stratonovich Laplace saddle-point upper bound** on `finitePartition C β h`
   derived directly from `finitePartition_field_eq_hubbardStratonovich` and
   `gaussian_density_integral_eq_one`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter
open scoped BigOperators Topology

namespace InfoGeometry.Physics.PrimeLeeYangInteractingLDP

open InfoGeometry.Canonical.PrimeLeeYangFerromagneticChain
open InfoGeometry.Canonical.PrimeLeeYangLargeDeviation
open InfoGeometry.Physics.PrimeChainTransferMatrixAndFieldHS

/-! ## 1. Finite-Volume Interacting Gibbs Measure, SCGF, and Chernoff–Cramér Bound -/

def interactingGibbsProb {n : ℕ} (C : PrimeFerromagneticChain n) (β : ℝ) (h : Fin n → ℝ)
    (σ : Fin n → IsingSpin) : ℝ :=
  boltzmannWeight C β h σ / finitePartition C β h

theorem interactingGibbsProb_nonneg {n : ℕ} (C : PrimeFerromagneticChain n) (β : ℝ)
    (h : Fin n → ℝ) (σ : Fin n → IsingSpin) :
    0 ≤ interactingGibbsProb C β h σ := by
  unfold interactingGibbsProb
  have hbw : 0 ≤ boltzmannWeight C β h σ := by
    rw [boltzmannWeight_eq_rankOne_exponential]
    exact (Real.exp_pos _).le
  exact div_nonneg hbw (finitePartition_pos C β h).le

theorem interactingGibbsProb_sum_one {n : ℕ} (C : PrimeFerromagneticChain n) (β : ℝ)
    (h : Fin n → ℝ) :
    ∑ σ : Fin n → IsingSpin, interactingGibbsProb C β h σ = 1 := by
  unfold interactingGibbsProb
  rw [← Finset.sum_div]
  exact div_self (finitePartition_pos C β h).ne'

def interactingTailProb {n : ℕ} (C : PrimeFerromagneticChain n) (β : ℝ) (h : Fin n → ℝ)
    (M : (Fin n → IsingSpin) → ℝ) (a : ℝ) : ℝ :=
  ∑ σ : Fin n → IsingSpin,
    if a ≤ M σ then interactingGibbsProb C β h σ else 0

def interactingMGF {n : ℕ} (C : PrimeFerromagneticChain n) (β : ℝ) (h : Fin n → ℝ)
    (M : (Fin n → IsingSpin) → ℝ) (θ : ℝ) : ℝ :=
  ∑ σ : Fin n → IsingSpin,
    interactingGibbsProb C β h σ * Real.exp ((n : ℝ) * θ * M σ)

theorem interactingMGF_pos {n : ℕ} (C : PrimeFerromagneticChain n) (β : ℝ) (h : Fin n → ℝ)
    (M : (Fin n → IsingSpin) → ℝ) (θ : ℝ) :
    0 < interactingMGF C β h M θ := by
  unfold interactingMGF
  have hnonneg : ∀ σ : Fin n → IsingSpin,
      0 ≤ interactingGibbsProb C β h σ * Real.exp ((n : ℝ) * θ * M σ) := fun σ =>
    mul_nonneg (interactingGibbsProb_nonneg C β h σ) (Real.exp_pos _).le
  have hsum1 := interactingGibbsProb_sum_one C β h
  have hex : ∃ σ : Fin n → IsingSpin, 0 < interactingGibbsProb C β h σ := by
    by_contra hall
    push_neg at hall
    have hzero : ∀ σ : Fin n → IsingSpin, interactingGibbsProb C β h σ = 0 := fun σ =>
      le_antisymm (hall σ) (interactingGibbsProb_nonneg C β h σ)
    have : (∑ σ : Fin n → IsingSpin, interactingGibbsProb C β h σ) = 0 := by simp [hzero]
    linarith
  obtain ⟨σ₀, hσ₀⟩ := hex
  exact Finset.sum_pos' (fun σ _ => hnonneg σ)
    ⟨σ₀, Finset.mem_univ σ₀, mul_pos hσ₀ (Real.exp_pos _)⟩

def interactingSCGF {n : ℕ} (C : PrimeFerromagneticChain n) (β : ℝ) (h : Fin n → ℝ)
    (M : (Fin n → IsingSpin) → ℝ) (θ : ℝ) : ℝ :=
  (1 / (n : ℝ)) * Real.log (interactingMGF C β h M θ)

theorem interacting_chernoff_cramer_upper_bound
    {n : ℕ} (hn : 0 < n) (C : PrimeFerromagneticChain n) (β : ℝ) (h : Fin n → ℝ)
    (M : (Fin n → IsingSpin) → ℝ) (a θ : ℝ) (hθ : 0 ≤ θ) :
    interactingTailProb C β h M a ≤
      Real.exp (-((n : ℝ) * (θ * a - interactingSCGF C β h M θ))) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmgf_pos : 0 < interactingMGF C β h M θ := interactingMGF_pos C β h M θ
  have hmarkov :
      Real.exp ((n : ℝ) * θ * a) * interactingTailProb C β h M a ≤
        interactingMGF C β h M θ := by
    unfold interactingTailProb interactingMGF
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    by_cases ha : a ≤ M σ
    · simp only [ha, ↓reduceIte]
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha (mul_nonneg hnR.le hθ)))
        (interactingGibbsProb_nonneg C β h σ)
    · simp only [ha, ↓reduceIte, mul_zero]
      exact mul_nonneg (interactingGibbsProb_nonneg C β h σ) (Real.exp_pos _).le
  have hstep : interactingTailProb C β h M a ≤
      Real.exp (-((n : ℝ) * θ * a)) * interactingMGF C β h M θ := by
    have hmul := mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos (-((n : ℝ) * θ * a))).le
    have hcancel : Real.exp (-((n : ℝ) * θ * a)) *
        (Real.exp ((n : ℝ) * θ * a) * interactingTailProb C β h M a) =
        interactingTailProb C β h M a := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rwa [hcancel] at hmul
  have hexp_scgf :
      Real.exp (-((n : ℝ) * θ * a)) * interactingMGF C β h M θ =
        Real.exp (-((n : ℝ) * (θ * a - interactingSCGF C β h M θ))) := by
    have hlog : interactingMGF C β h M θ =
        Real.exp ((n : ℝ) * interactingSCGF C β h M θ) := by
      unfold interactingSCGF
      rw [← mul_assoc, mul_one_div_cancel hnR.ne', one_mul, Real.exp_log hmgf_pos]
    rw [hlog, ← Real.exp_add]
    congr 1
    ring
  rwa [hexp_scgf] at hstep

theorem interacting_log_tail_div_le
    {n : ℕ} (hn : 0 < n) (C : PrimeFerromagneticChain n) (β : ℝ) (h : Fin n → ℝ)
    (M : (Fin n → IsingSpin) → ℝ) (a θ : ℝ) (hθ : 0 ≤ θ)
    (htail : 0 < interactingTailProb C β h M a) :
    (1 / (n : ℝ)) * Real.log (interactingTailProb C β h M a) ≤
      -(θ * a - interactingSCGF C β h M θ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hbound := interacting_chernoff_cramer_upper_bound hn C β h M a θ hθ
  have hlog : Real.log (interactingTailProb C β h M a) ≤
      -((n : ℝ) * (θ * a - interactingSCGF C β h M θ)) := by
    have h := Real.log_le_log htail hbound
    rwa [Real.log_exp] at h
  have hscaled := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / (n : ℝ))
  have hrhs : (1 / (n : ℝ)) * -((n : ℝ) * (θ * a - interactingSCGF C β h M θ)) =
      -(θ * a - interactingSCGF C β h M θ) := by
    field_simp [hnR.ne']
  rwa [hrhs] at hscaled

/-! ## 2. Thermodynamic-Limit Asymptotic LDP Upper Bound -/

/-- Given a sequence of interacting prime chains whose scaled CGF converges at `θ ≥ 0` to
    `Λ_lim`, the finite-volume log-tail rate obeys the asymptotic Cramér upper bound
    for every margin `ε > 0`. -/
theorem thermodynamic_ldp_asymptotic_upper_bound
    (C : ∀ N : ℕ, PrimeFerromagneticChain N)
    (β : ℕ → ℝ) (h : ∀ N : ℕ, Fin N → ℝ)
    (M : ∀ N : ℕ, (Fin N → IsingSpin) → ℝ)
    (a θ Λ_lim : ℝ) (hθ : 0 ≤ θ)
    (htail : ∀ N : ℕ, 0 < N → 0 < interactingTailProb (C N) (β N) (h N) (M N) a)
    (hlim : Tendsto (fun N : ℕ => interactingSCGF (C N) (β N) (h N) (M N) θ)
      atTop (𝓝 Λ_lim))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (1 / (N : ℝ)) * Real.log (interactingTailProb (C N) (β N) (h N) (M N) a) ≤
        -(θ * a - Λ_lim) + ε := by
  have hclose : ∀ᶠ N : ℕ in atTop,
      interactingSCGF (C N) (β N) (h N) (M N) θ < Λ_lim + ε :=
    hlim.eventually (gt_mem_nhds (by linarith [hε]))
  filter_upwards [eventually_gt_atTop 0, hclose] with N hN hscgf
  have hfin := interacting_log_tail_div_le hN (C N) (β N) (h N) (M N) a θ hθ (htail N hN)
  linarith

/-! ## 3. Exact Hubbard–Stratonovich Laplace Saddle-Point Upper Bound -/

/-- Effective free-energy / saddle action inside the Hubbard–Stratonovich Gaussian integral. -/
def hsSaddleAction {n : ℕ} (C : PrimeFerromagneticChain n) (β : ℝ) (h : Fin n → ℝ)
    (x : ℝ) : ℝ :=
  ∑ i : Fin n,
    Real.log (Real.exp (x * C.siteEnergy i + β * h i) +
      Real.exp (-(x * C.siteEnergy i + β * h i)))

/-- Global Laplace saddle-point upper bound: if `hsSaddleAction C β h x ≤ Φ_max` for all `x`,
    then `finitePartition C β h ≤ exp(Φ_max)`. -/
theorem hs_laplace_partition_upper_bound
    {n : ℕ} (C : PrimeFerromagneticChain n) {β : ℝ} (h : Fin n → ℝ)
    (hβ : 0 < β) (hκ : 0 < C.kappa) {Φ_max : ℝ}
    (hsup : ∀ x : ℝ, hsSaddleAction C β h x ≤ Φ_max) :
    finitePartition C β h ≤ Real.exp Φ_max := by
  let J : ℝ := 2 * β * C.kappa
  have hJ : 0 < J := mul_pos (mul_pos two_pos hβ) hκ
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * J) := Real.sqrt_pos.mpr (by positivity)
  rw [finitePartition_field_eq_hubbardStratonovich C h hβ hκ]
  have hprod_le : ∀ x : ℝ,
      ∏ i : Fin n,
        (Real.exp (x * C.siteEnergy i + β * h i) +
          Real.exp (-(x * C.siteEnergy i + β * h i))) ≤ Real.exp Φ_max := by
    intro x
    have hpos_i : ∀ i : Fin n,
        0 < Real.exp (x * C.siteEnergy i + β * h i) +
          Real.exp (-(x * C.siteEnergy i + β * h i)) := fun i =>
      add_pos (Real.exp_pos _) (Real.exp_pos _)
    have hexp_eq :
        ∏ i : Fin n,
          (Real.exp (x * C.siteEnergy i + β * h i) +
            Real.exp (-(x * C.siteEnergy i + β * h i))) =
        Real.exp (hsSaddleAction C β h x) := by
      unfold hsSaddleAction
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ => (Real.exp_log (hpos_i i)).symm
    rw [hexp_eq]
    exact Real.exp_le_exp.mpr (hsup x)
  have hpoint : ∀ x : ℝ,
      Real.exp (-(x ^ 2) / (2 * J)) *
          ∏ i : Fin n,
            (Real.exp (x * C.siteEnergy i + β * h i) +
              Real.exp (-(x * C.siteEnergy i + β * h i))) ≤
        Real.exp (-(x ^ 2) / (2 * J)) * Real.exp Φ_max := fun x =>
    mul_le_mul_of_nonneg_left (hprod_le x) (Real.exp_pos _).le
  have hint_g : Integrable (fun x : ℝ => Real.exp (-(x ^ 2) / (2 * J))) volume := by
    have hfun : (fun x : ℝ => Real.exp (-(x ^ 2) / (2 * J))) =
        fun x : ℝ => Real.exp (-((2 * J)⁻¹) * x ^ 2) := by
      funext x; congr 1; ring
    rw [hfun]
    exact integrable_exp_neg_mul_sq (by positivity : 0 < (2 * J)⁻¹)
  have hint_lhs : Integrable (fun x : ℝ =>
      Real.exp (-(x ^ 2) / (2 * J)) *
        ∏ i : Fin n,
          (Real.exp (x * C.siteEnergy i + β * h i) +
            Real.exp (-(x * C.siteEnergy i + β * h i)))) volume := by
    refine (hint_g.mul_const (Real.exp Φ_max)).mono ?_ ?_
    · refine (Continuous.aestronglyMeasurable ?_)
      refine (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const _)).mul ?_
      have hcp : ∀ s : Finset (Fin n), Continuous (fun x : ℝ =>
          ∏ i ∈ s, (Real.exp (x * C.siteEnergy i + β * h i) +
            Real.exp (-(x * C.siteEnergy i + β * h i)))) := by
        intro s
        classical
        refine Finset.induction continuous_const ?_ s
        intro a s ha ih
        simp_rw [Finset.prod_insert ha]
        have hc : Continuous (fun x : ℝ => x * C.siteEnergy a + β * h a) :=
          (continuous_id.mul continuous_const).add continuous_const
        exact ((Real.continuous_exp.comp hc).add (Real.continuous_exp.comp hc.neg)).mul ih
      exact hcp Finset.univ
    · filter_upwards with x
      have hnn : 0 ≤ Real.exp (-(x ^ 2) / (2 * J)) *
          ∏ i : Fin n,
            (Real.exp (x * C.siteEnergy i + β * h i) +
              Real.exp (-(x * C.siteEnergy i + β * h i))) :=
        mul_nonneg (Real.exp_pos _).le
          (Finset.prod_nonneg fun i _ => (add_pos (Real.exp_pos _) (Real.exp_pos _)).le)
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      exact hpoint x
  have hmono :
      (∫ x : ℝ,
        Real.exp (-(x ^ 2) / (2 * J)) *
          ∏ i : Fin n,
            (Real.exp (x * C.siteEnergy i + β * h i) +
              Real.exp (-(x * C.siteEnergy i + β * h i)))) ≤
      ∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * J)) * Real.exp Φ_max :=
    MeasureTheory.integral_mono hint_lhs (hint_g.mul_const _) hpoint
  have hscaled := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hsqrt_pos.le)
  have hnorm := gaussian_density_integral_eq_one hJ
  calc (Real.sqrt (2 * Real.pi * J))⁻¹ *
          ∫ x : ℝ,
            Real.exp (-(x ^ 2) / (2 * J)) *
              ∏ i : Fin n,
                (Real.exp (x * C.siteEnergy i + β * h i) +
                  Real.exp (-(x * C.siteEnergy i + β * h i)))
      ≤ (Real.sqrt (2 * Real.pi * J))⁻¹ *
          ∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * J)) * Real.exp Φ_max := hscaled
    _ = ((Real.sqrt (2 * Real.pi * J))⁻¹ *
          ∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * J))) * Real.exp Φ_max := by
          rw [MeasureTheory.integral_mul_const]; ring
    _ = Real.exp Φ_max := by rw [hnorm, one_mul]

end InfoGeometry.Physics.PrimeLeeYangInteractingLDP

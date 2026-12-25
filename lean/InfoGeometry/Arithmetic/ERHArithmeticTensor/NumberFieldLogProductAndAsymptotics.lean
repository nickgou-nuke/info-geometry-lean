/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import InfoGeometry.Arithmetic.ERHArithmeticTensor.ConditionalContradictionSchema

/-!
# Number-Field Logarithmic Product Formula and Power-vs-Polylog Asymptotic Contradiction

1. **Logarithmic number-field product formula**:
   - Derives `∑ w : InfinitePlace K, w.mult * log (w x) + ∑ᶠ w : FinitePlace K, log (w x) = 0`
     for nonzero `x : K` directly from Mathlib's `NumberField.prod_abs_eq_one`.
2. **Power-vs-polylog oscillatory contradiction**:
   - Proves `(fun x => (Real.log x) ^ k) =o[atTop] (fun x => x ^ δ)` for `0 < δ`.
   - Proves `not_eventually_polylog_and_frequently_power`: eventual `f x ≤ C * x^α * (log x)^k`
     and frequent `c * x^(α + δ) ≤ f x` (`δ > 0`, `c > 0`) on the same real function `f` are
     contradictory.
   - Wires `erh_conditional_dedekindZeta_grh_of_powerLog_contradiction` directly into
     `InfoGeometry.Arithmetic.GeneralizedRiemannHypothesisContracts.DedekindZetaZerosOnLine`.
-/

noncomputable section

open Filter Asymptotics
open scoped Topology

namespace InfoGeometry.Arithmetic.ERHArithmeticTensor

/-! ## 1. Logarithmic Number-Field Product Formula -/

/-- `[kernel_verified]`: Logarithmic product formula for an arbitrary number field `K`,
retaining infinite-place multiplicities `w.mult ∈ {1, 2}` and Mathlib's finite-place
`FinitePlace.norm` convention. -/
theorem numberField_log_product_formula
    {K : Type*} [Field K] [NumberField K] {x : K} (hx : x ≠ 0) :
    (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.log (w x)) +
      ∑ᶠ w : NumberField.FinitePlace K, Real.log (w x) = 0 := by
  have hprod := NumberField.prod_abs_eq_one hx
  have hlog := congrArg Real.log hprod
  rw [Real.log_one] at hlog
  have hinf_pos : ∀ w : NumberField.InfinitePlace K, 0 < w x := fun w =>
    NumberField.InfinitePlace.pos_iff.mpr hx
  have hfin_pos : ∀ w : NumberField.FinitePlace K, 0 < w x := fun w =>
    NumberField.FinitePlace.pos_iff.mpr hx
  have hinf_ne : (∏ w : NumberField.InfinitePlace K, w x ^ w.mult) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ (hinf_pos w).ne'
  have hfin_supp : (Function.mulSupport (fun w : NumberField.FinitePlace K => w x)).Finite :=
    NumberField.FinitePlace.hasFiniteMulSupport hx
  let S : Finset (NumberField.FinitePlace K) := hfin_supp.toFinset
  have hfinprod_eq :
      (∏ᶠ w : NumberField.FinitePlace K, w x) = ∏ w ∈ S, w x :=
    finprod_eq_prod_of_mulSupport_subset _ hfin_supp.coe_toFinset.symm.subset
  have hfinsum_eq :
      (∑ᶠ w : NumberField.FinitePlace K, Real.log (w x)) = ∑ w ∈ S, Real.log (w x) := by
    refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    intro h1
    dsimp only at h1
    apply hw
    show Real.log (w x) = 0
    rw [h1, Real.log_one]
  have hfin_ne : (∏ w ∈ S, w x) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ => (hfin_pos w).ne'
  rw [hfinprod_eq, Real.log_mul hinf_ne hfin_ne] at hlog
  rw [Real.log_prod (fun w _ => pow_ne_zero _ (hinf_pos w).ne')] at hlog
  rw [Real.log_prod (fun w _ => (hfin_pos w).ne')] at hlog
  have hinf_sum :
      (∑ w : NumberField.InfinitePlace K, Real.log (w x ^ w.mult)) =
        ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.log (w x) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Real.log_pow]
  rw [hinf_sum, ← hfinsum_eq] at hlog
  exact hlog

/-! ## 2. Power-vs-Polylog Oscillatory Contradiction -/

/-- `[kernel_verified]`: For `δ > 0` and `k : ℕ`, `(Real.log x) ^ k = o(x ^ δ)` as
`x → ∞`. -/
theorem log_pow_isLittleO_rpow {k : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (fun x : ℝ => Real.log x ^ k) =o[atTop] (fun x : ℝ => x ^ δ) := by
  have h := isLittleO_log_rpow_rpow_atTop (k : ℝ) hδ
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
  rw [← Real.rpow_natCast]

/-- `[kernel_verified]`: Eventual polylog upper bound `f x ≤ C * x^α * (log x)^k` and
frequent power-excess lower bound `c * x^(α + δ) ≤ f x` (`δ > 0`, `c > 0`) on the same real
function `f` are contradictory. -/
theorem not_eventually_polylog_and_frequently_power
    {f : ℝ → ℝ} {C c α δ : ℝ} {k : ℕ}
    (hδ : 0 < δ) (hc : 0 < c)
    (h_upper : ∀ᶠ x in atTop, f x ≤ C * x ^ α * Real.log x ^ k)
    (h_lower : ∃ᶠ x in atTop, c * x ^ (α + δ) ≤ f x) : False := by
  let C' : ℝ := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have h_small : ∀ᶠ x in atTop, Real.log x ^ k < (c / C') * x ^ δ := by
    have hdiv : ∀ᶠ x in atTop, ‖Real.log x ^ k‖ ≤ (c / (2 * C')) * ‖x ^ δ‖ :=
      (log_pow_isLittleO_rpow (k := k) hδ).bound (div_pos hc (by positivity))
    filter_upwards [hdiv, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hx0 : 0 < x := lt_trans zero_lt_one hx1
    have hxrpow : 0 < x ^ δ := Real.rpow_pos_of_pos hx0 δ
    have hlogpow : 0 ≤ Real.log x ^ k := pow_nonneg (Real.log_pos hx1).le k
    rw [Real.norm_of_nonneg hlogpow, Real.norm_of_nonneg hxrpow.le] at hx
    have hhalf : c / (2 * C') < c / C' := by
      apply div_lt_div_of_pos_left hc hC'
      linarith
    have hmul : (c / (2 * C')) * x ^ δ < (c / C') * x ^ δ :=
      mul_lt_mul_of_pos_right hhalf hxrpow
    exact lt_of_le_of_lt hx hmul
  have h_both : ∀ᶠ x in atTop,
      f x ≤ C * x ^ α * Real.log x ^ k ∧
      Real.log x ^ k < (c / C') * x ^ δ ∧
      1 < x :=
    h_upper.and (h_small.and (eventually_gt_atTop (1 : ℝ)))
  obtain ⟨x, hx_low, hx_up, hx_sm, hx1⟩ := (h_lower.and_eventually h_both).exists
  have hx0 : 0 < x := lt_trans zero_lt_one hx1
  have hxa : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
  have hlog_nonneg : 0 ≤ Real.log x ^ k := pow_nonneg (Real.log_pos hx1).le k
  have hC_le : C ≤ C' := le_max_left C 1
  have hx_up' : f x ≤ C' * x ^ α * Real.log x ^ k := by
    have hmul : C * x ^ α ≤ C' * x ^ α := mul_le_mul_of_nonneg_right hC_le hxa.le
    exact le_trans hx_up (mul_le_mul_of_nonneg_right hmul hlog_nonneg)
  have hx_strict : C' * x ^ α * Real.log x ^ k < C' * x ^ α * ((c / C') * x ^ δ) :=
    mul_lt_mul_of_pos_left hx_sm (mul_pos hC' hxa)
  have hrhs : C' * x ^ α * ((c / C') * x ^ δ) = c * x ^ (α + δ) := by
    rw [Real.rpow_add hx0]
    have hC'0 : C' ≠ 0 := hC'.ne'
    field_simp [hC'0]
  linarith

/-- `[bucket_2_conditional]`: Conditional GRH schema triggered by the oscillatory
power-vs-polylog contradiction on `dedekindZeta K`. -/
theorem erh_conditional_dedekindZeta_grh_of_powerLog_contradiction
    (h_bridge :
      ∀ (K : Type) [Field K] [NumberField K] (f : ℂ → ℂ),
        MeromorphicOn f Set.univ →
          (∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s) →
            ∀ s : ℂ, 0 < s.re → s.re < 1 → s.re ≠ 1 / 2 →
              0 < meromorphicOrderAt f s →
              ∃ (g : ℝ → ℝ) (C c α δ : ℝ) (k : ℕ),
                0 < δ ∧ 0 < c ∧
                (∀ᶠ x in atTop, g x ≤ C * x ^ α * Real.log x ^ k) ∧
                (∃ᶠ x in atTop, c * x ^ (α + δ) ≤ g x)) :
    InfoGeometry.Arithmetic.GeneralizedRiemannHypothesisContracts.DedekindZetaZerosOnLine := by
  intro K _ _ f hf hEq s hs0 hs1 hord
  by_contra hne
  obtain ⟨g, C, c, α, δ, k, hδ, hc, h_up, h_low⟩ := h_bridge K f hf hEq s hs0 hs1 hne hord
  exact not_eventually_polylog_and_frequently_power hδ hc h_up h_low

end InfoGeometry.Arithmetic.ERHArithmeticTensor

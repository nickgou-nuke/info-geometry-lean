/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Atas–Bogomolny–Giraud–Roux Level-Spacing Ratio Random-Matrix Bridge

Formalizes in native Mathlib `v4.36.0`:
1. **Consecutive Level-Spacing Ratio `r = min s₁ s₂ / max s₁ s₂`:**
   Symmetry, unit-interval bounds `0 < r ≤ 1`, positive scale invariance (unfolding-free
   spectrum diagnostic), and degeneracy characterization `r = 1 ↔ s₁ = s₂`.
2. **Exact Poisson Folded Distribution (`2 / (1 + r)^2` on `[0, 1]`):**
   Exact unit normalization `∫ r in 0..1, poissonRatioDensity r = 1` and exact mean
   `∫ r in 0..1, r * poissonRatioDensity r = 2 * log 2 - 1` (`≈ 0.38629`).
3. **Exact GOE Wigner-Surmise Folded Distribution (`(27/4) (r + r^2) / (1 + r + r^2)^(5/2)` on `[0, 1]`):**
   Exact unit normalization `∫ r in 0..1, goeRatioDensity r = 1` and exact mean
   `∫ r in 0..1, r * goeRatioDensity r = 4 - 2 * √3` (`≈ 0.53590`).
4. **Strict RMT Chaos-Regularity Separation:**
   `2 * Real.log 2 - 1 < 4 - 2 * Real.sqrt 3`.
-/

namespace InfoGeometry.Nuclear.LevelSpacingRatioRMTBridge

open MeasureTheory intervalIntegral

/-- Consecutive level-spacing ratio `r = min(s₁, s₂) / max(s₁, s₂)`
(Atas–Bogomolny–Giraud–Roux 2013). -/
noncomputable def spacingRatio (s₁ s₂ : ℝ) : ℝ :=
  min s₁ s₂ / max s₁ s₂

theorem spacingRatio_symm (s₁ s₂ : ℝ) :
    spacingRatio s₁ s₂ = spacingRatio s₂ s₁ := by
  simp [spacingRatio, min_comm, max_comm]

theorem spacingRatio_pos {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) :
    0 < spacingRatio s₁ s₂ := by
  unfold spacingRatio
  exact div_pos (lt_min h₁ h₂) (lt_max_of_lt_left h₁)

theorem spacingRatio_le_one {s₁ s₂ : ℝ} (h₁ : 0 < s₁) :
    spacingRatio s₁ s₂ ≤ 1 := by
  unfold spacingRatio
  have hmax : 0 < max s₁ s₂ := lt_max_of_lt_left h₁
  have hmin_le : min s₁ s₂ ≤ max s₁ s₂ := min_le_max
  exact (div_le_one hmax).2 hmin_le

theorem spacingRatio_scale_invariant {c s₁ s₂ : ℝ} (hc : 0 < c) :
    spacingRatio (c * s₁) (c * s₂) = spacingRatio s₁ s₂ := by
  unfold spacingRatio
  rw [← mul_min_of_nonneg s₁ s₂ hc.le, ← mul_max_of_nonneg s₁ s₂ hc.le]
  exact mul_div_mul_left (min s₁ s₂) (max s₁ s₂) hc.ne'

theorem spacingRatio_eq_one_iff {s₁ s₂ : ℝ} (h₁ : 0 < s₁) :
    spacingRatio s₁ s₂ = 1 ↔ s₁ = s₂ := by
  unfold spacingRatio
  have hmax : max s₁ s₂ ≠ 0 := (lt_max_of_lt_left h₁).ne'
  rw [div_eq_one_iff_eq hmax]
  constructor
  · intro h
    rcases le_total s₁ s₂ with hle | hle
    · rwa [min_eq_left hle, max_eq_right hle] at h
    · exact (min_eq_right hle ▸ max_eq_left hle ▸ h).symm
  · rintro rfl
    simp

/-- Folded Poisson consecutive level-spacing ratio density on `[0, 1]`. -/
noncomputable def poissonRatioDensity (r : ℝ) : ℝ :=
  2 / (1 + r) ^ 2

theorem poissonRatioDensity_nonneg (r : ℝ) :
    0 ≤ poissonRatioDensity r := by
  unfold poissonRatioDensity
  positivity

private lemma one_add_pos_of_mem_uIcc {r : ℝ} (hr : r ∈ Set.uIcc (0 : ℝ) 1) :
    0 < 1 + r := by
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
  linarith [hr.1]

private lemma hasDerivAt_poissonAntideriv (r : ℝ) (hr : 1 + r ≠ 0) :
    HasDerivAt (fun x : ℝ => -2 / (1 + x)) (poissonRatioDensity r) r := by
  have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 r :=
    (hasDerivAt_id r).const_add (1 : ℝ)
  have hnum : HasDerivAt (fun _ : ℝ => (-2 : ℝ)) 0 r :=
    hasDerivAt_const r (-2 : ℝ)
  have hdiv := hnum.fun_div hlin hr
  refine hdiv.congr_deriv ?_
  unfold poissonRatioDensity
  ring

theorem poissonRatioDensity_integral :
    (∫ r in (0 : ℝ)..1, poissonRatioDensity r) = 1 := by
  have hcont : ContinuousOn poissonRatioDensity (Set.uIcc (0 : ℝ) 1) := by
    refine continuousOn_const.div ?_ ?_
    · exact ((continuous_const.add continuous_id).pow 2).continuousOn
    · intro r hr
      exact pow_ne_zero 2 (one_add_pos_of_mem_uIcc hr).ne'
  have hint : IntervalIntegrable poissonRatioDensity volume (0 : ℝ) 1 :=
    hcont.intervalIntegrable
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => -2 / (1 + x)) (poissonRatioDensity r) r :=
    fun r hr => hasDerivAt_poissonAntideriv r (one_add_pos_of_mem_uIcc hr).ne'
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

private lemma hasDerivAt_poissonMeanAntideriv (r : ℝ) (hr : 1 + r ≠ 0) :
    HasDerivAt (fun x : ℝ => 2 * Real.log (1 + x) + 2 / (1 + x))
      (r * poissonRatioDensity r) r := by
  have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 r :=
    (hasDerivAt_id r).const_add (1 : ℝ)
  have hlog : HasDerivAt (fun x : ℝ => 2 * Real.log (1 + x)) (2 * (1 / (1 + r))) r :=
    (hlin.log hr).const_mul (2 : ℝ)
  have hinv : HasDerivAt (fun x : ℝ => 2 / (1 + x))
      ((0 * (1 + r) - 2 * 1) / (1 + r) ^ 2) r :=
    (hasDerivAt_const r (2 : ℝ)).fun_div hlin hr
  have hsum := hlog.fun_add hinv
  refine hsum.congr_deriv ?_
  unfold poissonRatioDensity
  field_simp [hr]
  ring

theorem poissonRatioDensity_mean :
    (∫ r in (0 : ℝ)..1, r * poissonRatioDensity r) = 2 * Real.log 2 - 1 := by
  have hcont : ContinuousOn (fun r : ℝ => r * poissonRatioDensity r) (Set.uIcc (0 : ℝ) 1) := by
    refine continuousOn_id.mul (continuousOn_const.div ?_ ?_)
    · exact ((continuous_const.add continuous_id).pow 2).continuousOn
    · intro r hr
      exact pow_ne_zero 2 (one_add_pos_of_mem_uIcc hr).ne'
  have hint : IntervalIntegrable (fun r : ℝ => r * poissonRatioDensity r) volume (0 : ℝ) 1 :=
    hcont.intervalIntegrable
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => 2 * Real.log (1 + x) + 2 / (1 + x))
        (r * poissonRatioDensity r) r :=
    fun r hr => hasDerivAt_poissonMeanAntideriv r (one_add_pos_of_mem_uIcc hr).ne'
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num
  ring

/-- Folded GOE Wigner-surmise consecutive level-spacing ratio density on `[0, 1]`
(Atas–Bogomolny–Giraud–Roux 2013, *Phys. Rev. Lett.* 110, 084101). -/
noncomputable def goeRatioDensity (r : ℝ) : ℝ :=
  (27 / 4 : ℝ) * (r + r ^ 2) / ((1 + r + r ^ 2) ^ 2 * Real.sqrt (1 + r + r ^ 2))

private lemma quad_pos (r : ℝ) : 0 < 1 + r + r ^ 2 := by
  nlinarith [sq_nonneg (r + 1 / 2)]

theorem goeRatioDensity_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ goeRatioDensity r := by
  unfold goeRatioDensity
  have hnum : 0 ≤ r + r ^ 2 := add_nonneg hr (sq_nonneg r)
  have hq : 0 < 1 + r + r ^ 2 := quad_pos r
  exact div_nonneg (mul_nonneg (by norm_num) hnum) (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))

private lemma hasDerivAt_quad (r : ℝ) :
    HasDerivAt (fun x : ℝ => 1 + x + x ^ 2) (1 + 2 * r) r := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 r :=
    (hasDerivAt_id r).const_add (1 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r ^ (2 - 1)) r :=
    hasDerivAt_pow 2 r
  exact (h1.fun_add h2).congr_deriv (by ring)

private lemma hasDerivAt_goeDenom (r : ℝ) :
    HasDerivAt (fun x : ℝ => 2 * (1 + x + x ^ 2) * Real.sqrt (1 + x + x ^ 2))
      (3 * (1 + 2 * r) * Real.sqrt (1 + r + r ^ 2)) r := by
  have hq := hasDerivAt_quad r
  have hqpos : 0 < 1 + r + r ^ 2 := quad_pos r
  have hs : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x + x ^ 2))
      ((1 + 2 * r) / (2 * Real.sqrt (1 + r + r ^ 2))) r :=
    hq.sqrt hqpos.ne'
  have h2q : HasDerivAt (fun x : ℝ => 2 * (1 + x + x ^ 2)) (2 * (1 + 2 * r)) r :=
    hq.const_mul 2
  have hprod := h2q.fun_mul hs
  refine hprod.congr_deriv ?_
  have hs_pos : 0 < Real.sqrt (1 + r + r ^ 2) := Real.sqrt_pos.mpr hqpos
  have hsq : Real.sqrt (1 + r + r ^ 2) ^ 2 = 1 + r + r ^ 2 :=
    Real.sq_sqrt hqpos.le
  field_simp [hs_pos.ne']
  nlinarith [hsq]

private lemma hasDerivAt_goeNormAntideriv (r : ℝ) :
    HasDerivAt
      (fun x : ℝ =>
        (2 * x ^ 3 + 3 * x ^ 2 - 3 * x - 2) /
          (2 * (1 + x + x ^ 2) * Real.sqrt (1 + x + x ^ 2)))
      (goeRatioDensity r) r := by
  have hnum :
      HasDerivAt (fun x : ℝ => 2 * x ^ 3 + 3 * x ^ 2 - 3 * x - 2)
        (6 * r ^ 2 + 6 * r - 3) r := by
    have h3 : HasDerivAt (fun x : ℝ => 2 * x ^ 3) (2 * (3 * r ^ 2)) r := by
      simpa using (hasDerivAt_pow 3 r).const_mul 2
    have h2 : HasDerivAt (fun x : ℝ => 3 * x ^ 2) (3 * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul 3
    have h1 : HasDerivAt (fun x : ℝ => 3 * x) 3 r := by
      simpa using (hasDerivAt_id r).const_mul 3
    have hderiv := ((h3.fun_add h2).fun_sub h1).fun_sub (hasDerivAt_const r (2 : ℝ))
    exact hderiv.congr_deriv (by ring)
  have hden := hasDerivAt_goeDenom r
  have hqpos : 0 < 1 + r + r ^ 2 := quad_pos r
  have hspos : 0 < Real.sqrt (1 + r + r ^ 2) := Real.sqrt_pos.mpr hqpos
  have hdne : 2 * (1 + r + r ^ 2) * Real.sqrt (1 + r + r ^ 2) ≠ 0 := by positivity
  have hdiv := hnum.fun_div hden hdne
  refine hdiv.congr_deriv ?_
  unfold goeRatioDensity
  field_simp [hqpos.ne', hspos.ne']
  ring

theorem goeRatioDensity_integral :
    (∫ r in (0 : ℝ)..1, goeRatioDensity r) = 1 := by
  have hcont : ContinuousOn goeRatioDensity (Set.uIcc (0 : ℝ) 1) := by
    unfold goeRatioDensity
    have hqcont : Continuous (fun r : ℝ => 1 + r + r ^ 2) := by continuity
    refine (continuous_const.mul (continuous_id.add (continuous_pow 2))).continuousOn.div ?_ ?_
    · exact ((hqcont.pow 2).mul hqcont.sqrt).continuousOn
    · intro r _
      have hqpos : 0 < 1 + r + r ^ 2 := quad_pos r
      have hspos : 0 < Real.sqrt (1 + r + r ^ 2) := Real.sqrt_pos.mpr hqpos
      exact mul_ne_zero (pow_ne_zero 2 hqpos.ne') hspos.ne'
  have hint : IntervalIntegrable goeRatioDensity volume (0 : ℝ) 1 :=
    hcont.intervalIntegrable
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt
        (fun x : ℝ =>
          (2 * x ^ 3 + 3 * x ^ 2 - 3 * x - 2) /
            (2 * (1 + x + x ^ 2) * Real.sqrt (1 + x + x ^ 2)))
        (goeRatioDensity r) r :=
    fun r _ => hasDerivAt_goeNormAntideriv r
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

private lemma hasDerivAt_goeMeanAntideriv (r : ℝ) :
    HasDerivAt
      (fun x : ℝ =>
        (-x ^ 3 - 15 * x ^ 2 - 12 * x - 8) /
          (2 * (1 + x + x ^ 2) * Real.sqrt (1 + x + x ^ 2)))
      (r * goeRatioDensity r) r := by
  have hnum :
      HasDerivAt (fun x : ℝ => -x ^ 3 - 15 * x ^ 2 - 12 * x - 8)
        (-3 * r ^ 2 - 30 * r - 12) r := by
    have h3 : HasDerivAt (fun x : ℝ => -(x ^ 3)) (-(3 * r ^ 2)) r := by
      simpa using (hasDerivAt_pow 3 r).fun_neg
    have h2 : HasDerivAt (fun x : ℝ => 15 * x ^ 2) (15 * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul 15
    have h1 : HasDerivAt (fun x : ℝ => 12 * x) 12 r := by
      simpa using (hasDerivAt_id r).const_mul 12
    have hderiv := ((h3.fun_sub h2).fun_sub h1).fun_sub (hasDerivAt_const r (8 : ℝ))
    exact hderiv.congr_deriv (by ring)
  have hden := hasDerivAt_goeDenom r
  have hqpos : 0 < 1 + r + r ^ 2 := quad_pos r
  have hspos : 0 < Real.sqrt (1 + r + r ^ 2) := Real.sqrt_pos.mpr hqpos
  have hdne : 2 * (1 + r + r ^ 2) * Real.sqrt (1 + r + r ^ 2) ≠ 0 := by positivity
  have hdiv := hnum.fun_div hden hdne
  refine hdiv.congr_deriv ?_
  unfold goeRatioDensity
  field_simp [hqpos.ne', hspos.ne']
  ring

theorem goeRatioDensity_mean :
    (∫ r in (0 : ℝ)..1, r * goeRatioDensity r) = 4 - 2 * Real.sqrt 3 := by
  have hcont : ContinuousOn (fun r : ℝ => r * goeRatioDensity r) (Set.uIcc (0 : ℝ) 1) := by
    unfold goeRatioDensity
    have hqcont : Continuous (fun r : ℝ => 1 + r + r ^ 2) := by continuity
    refine continuousOn_id.mul
      ((continuous_const.mul (continuous_id.add (continuous_pow 2))).continuousOn.div ?_ ?_)
    · exact ((hqcont.pow 2).mul hqcont.sqrt).continuousOn
    · intro r _
      have hqpos : 0 < 1 + r + r ^ 2 := quad_pos r
      have hspos : 0 < Real.sqrt (1 + r + r ^ 2) := Real.sqrt_pos.mpr hqpos
      exact mul_ne_zero (pow_ne_zero 2 hqpos.ne') hspos.ne'
  have hint : IntervalIntegrable (fun r : ℝ => r * goeRatioDensity r) volume (0 : ℝ) 1 :=
    hcont.intervalIntegrable
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt
        (fun x : ℝ =>
          (-x ^ 3 - 15 * x ^ 2 - 12 * x - 8) /
            (2 * (1 + x + x ^ 2) * Real.sqrt (1 + x + x ^ 2)))
        (r * goeRatioDensity r) r :=
    fun r _ => hasDerivAt_goeMeanAntideriv r
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  norm_num
  field_simp [hs3_ne]
  nlinarith [hsq3]

/-- Strict RMT separation: GOE chaotic mean spacing ratio `4 - 2√3 ≈ 0.5359` strictly
exceeds the integrable Poisson mean `2 log 2 - 1 ≈ 0.3863`. -/
theorem poisson_mean_lt_goe_mean :
    2 * Real.log 2 - 1 < 4 - 2 * Real.sqrt 3 := by
  have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hsqrt : Real.sqrt 3 < 1.74 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

end InfoGeometry.Nuclear.LevelSpacingRatioRMTBridge

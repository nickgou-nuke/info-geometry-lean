/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nesterov–Nemirovskii Self-Concordant `ω / ω*` Duality & Damped-Newton Contraction Bridge

Formalizes in native Mathlib `v4.36.0`:
1. **Exact Fenchel–Legendre Conjugacy of `ω(t) = t - log(1 + t)` and `ω*(s) = -s - log(1 - s)`:**
   - `nesterov_fenchel_young`: `t * s ≤ ω(t) + ω*(s)` for all `-1 < t` and `s < 1`.
   - `nesterov_fenchel_equality`: equality attained at `s = t / (1 + t)`.
2. **Exact Nesterov Quadratic Bounds (via FTC):**
   - `nesterovOmega_ge_quad`: `t² / (2 * (1 + t)) ≤ ω(t)` for `0 ≤ t`.
   - `nesterovOmegaStar_le_quad`: `ω*(s) ≤ s² / (2 * (1 - s))` for `0 ≤ s < 1`.
3. **Nesterov Theorem 4.1.12 — Damped-Newton Step Optimality (`t* = 1 / (1 + λ)`):**
   - `dampedNewton_optimal_step_decrease`: `dampedUpperBound λ (1 / (1 + λ)) = -ω(λ)`.
   - `dampedNewton_step_minimizes_upper_bound`: `-ω(λ) ≤ dampedUpperBound λ t` for every
     admissible step `t` (`t * λ < 1`, `0 ≤ λ`).
4. **Exact Quadratic Newton Contraction Basin (`λ < (3 - √5) / 2`):**
   - `newton_quadratic_contraction`: if `0 < λ < (3 - √5) / 2`, then `λ < 1` and
     `(λ / (1 - λ))² < λ`.
-/

namespace InfoGeometry.Optimization.NesterovSelfConcordantNewtonBridge

open MeasureTheory intervalIntegral

/-- Nesterov self-concordant lower-bound auxiliary function `ω(t) = t - log(1 + t)`. -/
noncomputable def nesterovOmega (t : ℝ) : ℝ :=
  t - Real.log (1 + t)

/-- Nesterov self-concordant Fenchel-dual auxiliary function `ω*(s) = -s - log(1 - s)`. -/
noncomputable def nesterovOmegaStar (s : ℝ) : ℝ :=
  -s - Real.log (1 - s)

/-- Exact Fenchel–Young inequality for `(ω, ω*)`:
`t * s ≤ ω(t) + ω*(s)` for all `-1 < t` and `s < 1`. -/
theorem nesterov_fenchel_young {t s : ℝ} (ht : -1 < t) (hs : s < 1) :
    t * s ≤ nesterovOmega t + nesterovOmegaStar s := by
  unfold nesterovOmega nesterovOmegaStar
  have h1t : 0 < 1 + t := by linarith [ht]
  have h1s : 0 < 1 - s := by linarith [hs]
  have hlog : Real.log ((1 + t) * (1 - s)) ≤ (1 + t) * (1 - s) - 1 :=
    Real.log_le_sub_one_of_pos (mul_pos h1t h1s)
  rw [Real.log_mul h1t.ne' h1s.ne'] at hlog
  linarith [hlog]

/-- Equality in Fenchel–Young at the Legendre-dual point `s = t / (1 + t)`. -/
theorem nesterov_fenchel_equality {t : ℝ} (ht : -1 < t) :
    t * (t / (1 + t)) = nesterovOmega t + nesterovOmegaStar (t / (1 + t)) := by
  unfold nesterovOmega nesterovOmegaStar
  have h1t : 0 < 1 + t := by linarith [ht]
  have h1s_eq : 1 - t / (1 + t) = (1 + t)⁻¹ := by
    field_simp [h1t.ne']
    ring
  rw [h1s_eq, Real.log_inv]
  field_simp [h1t.ne']
  ring

private lemma hasDerivAt_omegaQuadGap (u : ℝ) (hu : 1 + u ≠ 0) :
    HasDerivAt (fun x : ℝ => nesterovOmega x - x ^ 2 / (2 * (1 + x)))
      (u ^ 2 / (2 * (1 + u) ^ 2)) u := by
  have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 u :=
    (hasDerivAt_id u).const_add (1 : ℝ)
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by
    simpa [one_div] using hlin.log hu
  have homega : HasDerivAt nesterovOmega (1 - 1 / (1 + u)) u :=
    (hasDerivAt_id u).fun_sub hlog
  have hnum : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
    simpa using hasDerivAt_pow 2 u
  have hden : HasDerivAt (fun x : ℝ => 2 * (1 + x)) 2 u := by
    simpa using hlin.const_mul (2 : ℝ)
  have hq : HasDerivAt (fun x : ℝ => x ^ 2 / (2 * (1 + x)))
      ((2 * u * (2 * (1 + u)) - u ^ 2 * 2) / (2 * (1 + u)) ^ 2) u :=
    hnum.fun_div hden (mul_ne_zero two_ne_zero hu)
  refine (homega.fun_sub hq).congr_deriv ?_
  field_simp [hu]
  ring

/-- Exact Nesterov quadratic lower bound (`0 ≤ t`): `t² / (2 (1 + t)) ≤ ω(t)`. -/
theorem nesterovOmega_ge_quad {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 / (2 * (1 + t)) ≤ nesterovOmega t := by
  let g : ℝ → ℝ := fun u => u ^ 2 / (2 * (1 + u) ^ 2)
  have hmem : ∀ u ∈ Set.uIcc (0 : ℝ) t, 0 ≤ u ∧ 0 < 1 + u := by
    intro u hu
    rw [Set.uIcc_of_le ht] at hu
    exact ⟨hu.1, by linarith [hu.1]⟩
  have hcont : ContinuousOn g (Set.uIcc (0 : ℝ) t) := by
    refine (continuous_pow 2).continuousOn.div ?_ ?_
    · exact ((continuous_const.add continuous_id).pow 2 |>.const_mul (2 : ℝ)).continuousOn
    · intro u hu
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (hmem u hu).2.ne')
  have hint : IntervalIntegrable g volume (0 : ℝ) t := hcont.intervalIntegrable
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun x : ℝ => nesterovOmega x - x ^ 2 / (2 * (1 + x))) (g u) u :=
    fun u hu => hasDerivAt_omegaQuadGap u (hmem u hu).2.ne'
  have hftc := integral_eq_sub_of_hasDerivAt hderiv hint
  have hint_nonneg : 0 ≤ ∫ u in (0 : ℝ)..t, g u := by
    refine integral_nonneg ht ?_
    intro u hu
    have hpos : 0 < 1 + u := by linarith [hu.1]
    dsimp only [g]
    positivity
  have hzero : nesterovOmega 0 - (0 : ℝ) ^ 2 / (2 * (1 + 0)) = 0 := by
    unfold nesterovOmega
    norm_num
  linarith [hftc, hint_nonneg, hzero]

private lemma hasDerivAt_omegaStarQuadGap (u : ℝ) (hu : 1 - u ≠ 0) :
    HasDerivAt (fun x : ℝ => x ^ 2 / (2 * (1 - x)) - nesterovOmegaStar x)
      (u ^ 2 / (2 * (1 - u) ^ 2)) u := by
  have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
  have hnum : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
    simpa using hasDerivAt_pow 2 u
  have hden : HasDerivAt (fun x : ℝ => 2 * (1 - x)) (-2) u := by
    simpa using hlin.const_mul (2 : ℝ)
  have hq : HasDerivAt (fun x : ℝ => x ^ 2 / (2 * (1 - x)))
      ((2 * u * (2 * (1 - u)) - u ^ 2 * (-2)) / (2 * (1 - u)) ^ 2) u :=
    hnum.fun_div hden (mul_ne_zero two_ne_zero hu)
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - u)) u :=
    hlin.log hu
  have homegaStar : HasDerivAt nesterovOmegaStar (-1 - (-1) / (1 - u)) u :=
    (hasDerivAt_id u).fun_neg.fun_sub hlog
  refine (hq.fun_sub homegaStar).congr_deriv ?_
  field_simp [hu]
  ring

/-- Exact Nesterov quadratic upper bound (`0 ≤ s < 1`): `ω*(s) ≤ s² / (2 (1 - s))`. -/
theorem nesterovOmegaStar_le_quad {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    nesterovOmegaStar s ≤ s ^ 2 / (2 * (1 - s)) := by
  let g : ℝ → ℝ := fun u => u ^ 2 / (2 * (1 - u) ^ 2)
  have hmem : ∀ u ∈ Set.uIcc (0 : ℝ) s, 0 ≤ u ∧ 0 < 1 - u := by
    intro u hu
    rw [Set.uIcc_of_le hs0] at hu
    exact ⟨hu.1, by linarith [hu.2, hs1]⟩
  have hcont : ContinuousOn g (Set.uIcc (0 : ℝ) s) := by
    refine (continuous_pow 2).continuousOn.div ?_ ?_
    · exact ((continuous_const.sub continuous_id).pow 2 |>.const_mul (2 : ℝ)).continuousOn
    · intro u hu
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (hmem u hu).2.ne')
  have hint : IntervalIntegrable g volume (0 : ℝ) s := hcont.intervalIntegrable
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt (fun x : ℝ => x ^ 2 / (2 * (1 - x)) - nesterovOmegaStar x) (g u) u :=
    fun u hu => hasDerivAt_omegaStarQuadGap u (hmem u hu).2.ne'
  have hftc := integral_eq_sub_of_hasDerivAt hderiv hint
  have hint_nonneg : 0 ≤ ∫ u in (0 : ℝ)..s, g u := by
    refine integral_nonneg hs0 ?_
    intro u hu
    have hpos : 0 < 1 - u := by linarith [hu.2, hs1]
    dsimp only [g]
    positivity
  have hzero : (0 : ℝ) ^ 2 / (2 * (1 - 0)) - nesterovOmegaStar 0 = 0 := by
    unfold nesterovOmegaStar
    norm_num
  linarith [hftc, hint_nonneg, hzero]

/-- Self-concordant upper-bound objective change for step size `t` and Newton decrement `λ`:
`Δ(λ, t) = -t λ² + ω*(t λ)`. -/
noncomputable def dampedUpperBound (lam t : ℝ) : ℝ :=
  -t * lam ^ 2 + nesterovOmegaStar (t * lam)

/-- Nesterov Theorem 4.1.12 exact step decrease at `t* = 1 / (1 + λ)`:
`Δ(λ, 1 / (1 + λ)) = -ω(λ)`. -/
theorem dampedNewton_optimal_step_decrease {lam : ℝ} (hlam : 0 ≤ lam) :
    dampedUpperBound lam (1 / (1 + lam)) = -nesterovOmega lam := by
  have ht : -1 < lam := by linarith [hlam]
  have heq := nesterov_fenchel_equality ht
  unfold dampedUpperBound
  have harg : (1 / (1 + lam)) * lam = lam / (1 + lam) := by ring
  rw [harg]
  nlinarith [heq]

/-- Nesterov optimal damped-Newton step `t* = 1 / (1 + λ)` minimizes `-t λ² + ω*(t λ)`
over all admissible step lengths `t` satisfying `t * λ < 1`. -/
theorem dampedNewton_step_minimizes_upper_bound {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht : t * lam < 1) :
    dampedUpperBound lam (1 / (1 + lam)) ≤ dampedUpperBound lam t := by
  rw [dampedNewton_optimal_step_decrease hlam]
  have hy := nesterov_fenchel_young (by linarith [hlam] : -1 < lam) ht
  unfold dampedUpperBound
  nlinarith [hy]

/-- **Quadratic Convergence Region `(3 - √5) / 2`:** For any Newton decrement `0 < λ < (3 - √5) / 2`,
we have `λ < 1` and `(λ / (1 - λ))² < λ`. -/
theorem newton_quadratic_contraction {lam : ℝ}
    (hpos : 0 < lam) (hlt : lam < (3 - Real.sqrt 5) / 2) :
    lam < 1 ∧ (lam / (1 - lam)) ^ 2 < lam := by
  have hsqrt_gt : 2 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hlam1 : lam < 1 := by linarith [hlt, hsqrt_gt]
  have h1m : 0 < 1 - lam := by linarith [hlam1]
  have h3m2_pos : 0 < 3 - 2 * lam := by linarith [hlam1]
  have hgt_sqrt5 : Real.sqrt 5 < 3 - 2 * lam := by linarith [hlt]
  have hsq_gt5 : 5 < (3 - 2 * lam) ^ 2 := by
    have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg 5) hgt_sqrt5
    rw [Real.mul_self_sqrt (by norm_num)] at hsq
    nlinarith [hsq]
  have hpoly : 0 < 1 - 3 * lam + lam ^ 2 := by nlinarith [hsq_gt5]
  refine ⟨hlam1, ?_⟩
  rw [div_pow, div_lt_iff₀ (pow_pos h1m 2)]
  nlinarith [hpoly, hpos]

end InfoGeometry.Optimization.NesterovSelfConcordantNewtonBridge

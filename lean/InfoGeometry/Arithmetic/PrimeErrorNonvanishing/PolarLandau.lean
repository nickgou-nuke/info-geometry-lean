/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
/- Adapted from `external_refs/grh-lean/grh-compact` (Levent Alpöge with Claude;
Sernau–Anthropic compact rewriting, Apache-2.0). -/

import Mathlib

set_option autoImplicit false

/-!
# Quadratic-Twist Polar Functions, Functional-Equation Symmetry, and Landau's Lemma

Local owner formalization of the substantive analytic bridge used in condensed GRH
reductions:

1. **Quadratic-character and `entireL` definitions** (`chiK`, `quadTwist`, `entireL`,
   `chowlaSelbergConst`), keeping decidability on `ZMod d` computable prior to local instance
   scoping.
2. **Functional-equation zero symmetry for arbitrary (possibly imprimitive) Dirichlet
   characters** (`prod_euler_factor_ne_zero`, `exists_isPrimitive_changeLevel_eq`,
   `LFunction_one_sub_eq_zero`).
3. **Meromorphic Mellin/Laplace continuation (`IsPolar`) and Landau's one-sign lemma**
   (`quadTwist_apply`, `quadTwist_ne_one`, `integrableOn_laplace_of_abs_le`,
   `laplace_pow`, `analyticAt_entireL`, `entireL_ne_zero`,
   `LSeriesHasSum_mul_vonMangoldt`, `tendsto_sub_mul_logDeriv_entireL`,
   `summable_taylor_of_removable`, `IsPolar.landau`).

All simp and decidability priority adjustments are strictly file-local (`attribute [local ...]`)
and do not leak to downstream importers.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.PrimeErrorNonvanishing

open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory Metric ProbabilityTheory
  Nat Topology AnalyticOnNhd Real

section Definitions

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

/-- The Legendre symbol `(·/d)` as an integer-valued Dirichlet character modulo the prime `d`.
For `d ≡ 3 mod 4`, it is the quadratic character of `ℚ(√(-d))`. -/
def chiK : DirichletCharacter ℤ d := quadraticChar _

lemma chiK_eq_legendreSym (n : ℕ) : chiK d n = legendreSym d n := by
  simp [chiK, legendreSym]

/-- For a Dirichlet character `χ` mod `N` and a prime `d`, the character mod `N * d` that
twists `χ` by the Legendre symbol `(·/d)`. -/
def quadTwist : DirichletCharacter ℂ (N * d) :=
  χ.changeLevel ⟨d, rfl⟩ * .changeLevel (by simp) ((chiK d).ringHomComp (algebraMap ..))

/-- The entire continuation equal to `L(s, χ)` when `χ ≠ 1`, and to the entire function
`(s - 1) L(s, χ) + ...` via `DirichletCharacter.LFunctionTrivChar₁ N` when `χ = 1`. -/
def entireL : ℂ → ℂ := ite (χ = 1) (DirichletCharacter.LFunctionTrivChar₁ N) χ.LFunction

/-- For a prime `d`, the Chowla–Selberg logarithmic-derivative constant
`γ - Re (L'/L)(1, (·/d))`. -/
def chowlaSelbergConst : ℝ :=
  .eulerMascheroniConstant - (logDeriv (entireL (@quadTwist 1 1 d _) (N := 1 * d)) 1).re

end Definitions

section LocalAttributes

open scoped ComplexOrder

attribute [local instance low] Classical.propDecidable
attribute [local instance 101] Classical.decEq
attribute [local instance 20] instDecidableEqSum instDecidableEqProd instDecidableEqPUnit
  instDecidableEqFin instDecidableEqSigma Sigma.instDecidableEqSigma Subtype.instDecidableEq
  instDecidableEqEmpty Fintype.decidablePiFintype LinearOrder.toDecidableEq ZMod.decidableEq
  Matrix.decidableEq

attribute [local simp] ZMod.natCast_self Finset.prod_mul_distrib Finset.sum_add_distrib
  MeasureTheory.integral_const_mul MeasureTheory.integral_mul_const Ideal.map_span
  Complex.norm_exp Set.range_subset_iff Nat.factorial_ne_zero finrank_real_of_complex
  Subgroup.mem_subgroupOf sub_eq_zero Real.log_mul Real.log_div Real.log_rpow Real.log_sqrt
  norm_le_one Complex.norm_cpow_eq_rpow_re_of_pos

section ZeroSymmetry

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

/-- For a Dirichlet character `χ`, a natural number `M`, and `Re s ≠ 0`, the product of Euler
factors `1 - χ(p) p^{-s}` over primes dividing `M` is nonzero. -/
theorem prod_euler_factor_ne_zero {M : ℕ} {s : ℂ} (h0 : s.re ≠ 0) :
    ∏ p ∈ M.primeFactors, (1 - χ p * (p : ℂ) ^ (-s)) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun p hp e ↦ by
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_pos : (0 : ℂ) < p := Nat.cast_pos.mpr hp_prime.pos
    have hmul : χ p * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp e).symm
    have hchi_ne : χ p ≠ 0 := left_ne_zero_of_mul_eq_one hmul
    have hstar : star (χ p) = χ⁻¹ p := χ.star_apply' p
    have hinv : χ⁻¹ p = (χ p)⁻¹ := χ.inv_apply_eq_inv' p
    have hnorm_sq : ‖χ p‖ * ‖χ p‖ = 1 := by
      have hns : ‖χ p‖ = ‖(χ p)⁻¹‖ := by
        calc ‖χ p‖ = ‖star (χ p)‖ := (norm_star _).symm
        _ = ‖χ⁻¹ p‖ := by rw [hstar]
        _ = ‖(χ p)⁻¹‖ := by rw [hinv]
      rw [norm_inv] at hns
      calc ‖χ p‖ * ‖χ p‖ = ‖χ p‖ * ‖χ p‖⁻¹ := by nth_rw 2 [hns]
      _ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr hchi_ne)
    have hnorm : ‖χ p‖ = 1 := by nlinarith [norm_nonneg (χ p)]
    have hpow : (p : ℂ) ^ s = χ p := by
      calc (p : ℂ) ^ s = (p : ℂ) ^ s * (χ p * (p : ℂ) ^ (-s)) := by rw [hmul, mul_one]
      _ = χ p * ((p : ℂ) ^ s * (p : ℂ) ^ (-s)) := by ring
      _ = χ p := by rw [← cpow_add _ _ hp_pos.ne', add_neg_cancel, cpow_zero, mul_one]
    have hnorm_pow : (p : ℝ) ^ s.re = 1 := by
      rw [← hpow] at hnorm
      simpa [norm_natCast_cpow_of_pos hp_prime.pos] using hnorm
    have hre : s.re = 0 := by
      have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
      have hlog := congrArg Real.log hnorm_pow
      rw [Real.log_rpow (Nat.cast_pos.mpr hp_prime.pos), Real.log_one] at hlog
      exact (mul_eq_zero.mp hlog).resolve_right (Real.log_pos hp_gt1).ne'
    exact h0 hre

/-- Every complex Dirichlet character `χ` mod `N` (`N ≥ 1`) is induced by a primitive
character `ψ` mod `M` for some divisor `M ∣ N`. -/
theorem exists_isPrimitive_changeLevel_eq :
    ∃ (M : ℕ) (f : M ∣ N) (ψ : DirichletCharacter ℂ M),
      NeZero M ∧ ψ.IsPrimitive ∧ changeLevel f ψ = χ :=
  ⟨_, _, _, ⟨χ.conductor_ne_zero⟩, χ.primitiveCharacter_isPrimitive, χ.changeLevel_primitiveCharacter⟩

/-- Reflection symmetry of zeros: if `L(s, χ) = 0`, `Re s ≠ 0`, and `s ≠ 1`, then either `s` is a
pole of `χ.gammaFactor` (zero in Mathlib) or `L(1 - s, χ⁻¹) = 0`. -/
theorem LFunction_one_sub_eq_zero (s : ℂ) (h0 : s.re ≠ 0) (h1 : s ≠ 1)
    (hs : LFunction χ s = 0) : χ.gammaFactor s = 0 ∨ LFunction χ⁻¹ (1 - s) = 0 := by
  have h1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr h1.symm
  obtain ⟨M, f, ψ, _, h, rfl⟩ := exists_isPrimitive_changeLevel_eq χ
  have hprod : ∏ p ∈ N.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s)) ≠ 0 :=
    prod_euler_factor_ne_zero ψ (M := N) h0
  have hne_s : 1 - s ≠ 0 := h1'
  have := ψ.changeLevel_eq_cast_of_dvd f (-1)
  have hL : LFunction (changeLevel f ψ) s = 0 := hs
  simp_all [LFunction_changeLevel, ← map_inv, gammaFactor, prod_euler_factor_ne_zero, s.ext_iff,
    @LFunction_eq_completed_div_gammaFactor M, @eq_comm ℂ 1, DirichletCharacter.Even,
    IsPrimitive.completedLFunction_one_sub (ψ.conductor_inv.trans h)]
  lia

end ZeroSymmetry

section PolarLandauSection

variable {N : ℕ} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

/-- For a Dirichlet character `χ` mod `N`, a prime `d`, and any `n : ℤ`,
`quadTwist χ d n = χ n * legendreSym d n`. -/
theorem quadTwist_apply [NeZero N] (n : ℤ) :
    quadTwist χ d n = χ n * legendreSym d n :=
  show _ = _ * (chiK d).ringHomComp (algebraMap ..) n by
    grind [quadTwist, MulChar.mul_apply, changeLevel_eq_cast_of_dvd', apply_eq_zero_iff,
      IsCoprime.mul_right]

/-- For a Dirichlet character `χ` mod `N` and an odd prime `d` coprime to `N`, the quadratic
twist `quadTwist χ d` mod `N * d` is non-principal. -/
theorem quadTwist_ne_one [NeZero N] (hd : d ≠ 2) (h : N.Coprime d) : quadTwist χ d ≠ 1 := by
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (ZMod.ringChar_zmod_n d ▸ hd)
  obtain ⟨n, hnN, hnd⟩ := Nat.chineseRemainder h 1 a.val
  intro h1
  have hN : ((n : ℕ) : ZMod N) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff n 1 N).mpr hnN
  have hd_mod : ((n : ℕ) : ZMod d) = a :=
    ((ZMod.natCast_eq_natCast_iff n a.val d).mpr hnd).trans (ZMod.natCast_zmod_val a)
  have hqt : quadTwist χ d (n : ℤ) = -1 := by
    rw [quadTwist_apply]
    have hchiN : χ ((n : ℤ) : ZMod N) = 1 := by
      have hz : ((n : ℤ) : ZMod N) = 1 := by exact_mod_cast hN
      rw [hz, map_one]
    have hleg : legendreSym d (n : ℤ) = -1 := by
      dsimp [legendreSym]
      have hcast : ((n : ℤ) : ZMod d) = a := by exact_mod_cast hd_mod
      rw [hcast]
      convert ha
    rw [hchiN, hleg]
    norm_num
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0] at ha
    change quadraticChar (ZMod d) 0 = -1 at ha
    rw [MulChar.map_zero] at ha
    norm_num at ha
  have hunit : IsUnit ((n : ℕ) : ZMod (N * d)) := by
    refine isUnit_iff_exists_inv.mpr ⟨(ZMod.chineseRemainder h).symm (1, a⁻¹), ?_⟩
    apply (ZMod.chineseRemainder h).injective
    rw [map_mul, RingEquiv.apply_symm_apply, map_one]
    ext <;> simp [hN, hd_mod, mul_inv_cancel₀ ha_ne]
  have hone : (1 : DirichletCharacter ℂ (N * d)) (n : ℤ) = 1 := by
    rw [← Int.cast_natCast]
    exact_mod_cast MulChar.one_apply hunit
  have heq : (1 : ℂ) = -1 := by
    calc (1 : ℂ) = (1 : DirichletCharacter ℂ (N * d)) (n : ℤ) := hone.symm
    _ = quadTwist χ d (n : ℤ) := by rw [h1]
    _ = -1 := hqt
  norm_num at heq

/-- Polar Laplace-transform predicate: `E` is measurable and `O(e^v)` on `v ≥ 0`, and its shifted
Laplace transform `∫₀^∞ E(v) e^{(1 - s) v} dv` (`Re s > 2`) extends to a meromorphic function `Φ`
such that `(s - 1) Φ(s)` is analytic on `Re s ≥ 1` and `Φ` has at most simple poles with residue
`r(ρ)` in `Re ρ > 0`. -/
def IsPolar (E : ℝ → ℝ) (r : ℂ → ℂ) : Prop :=
  Measurable E ∧
    ∃ C Φ, Meromorphic Φ ∧
      (∀ v ≥ 0, |E v| ≤ C * v.exp) ∧
      (∀ s, 2 < re s → Φ s = ∫ v in Ioi 0, E v * ((1 - s) * v).exp) ∧
      AnalyticOnNhd ℂ (fun s ↦ (s - 1) * Φ s) {s | 1 ≤ s.re} ∧
      ∀ ρ, 0 < ρ.re → (𝓝[≠] ρ).Tendsto (fun z ↦ (z - ρ) * Φ z) (𝓝 (r ρ))

variable {E : ℝ → ℝ} [NeZero N] {s : ℂ}

lemma integrableOn_laplace_of_abs_le {C} (m : Measurable E)
    (h : ∀ v ≥ 0, |E v| ≤ C * v.exp) (hs : 2 < s.re) :
    IntegrableOn (fun v ↦ E v * ((1 - s) * v).exp) (Ioi 0) :=
  ((integrableOn_exp_mul_Ioi (sub_neg.2 hs) 0).const_mul C).mono' (by fun_prop)
    (ae_restrict_of_forall_mem (by simp)
      (by simp_intro ..; grw [h, mul_assoc, ← Real.exp_add] <;> grind))

/-- Laplace transform of a power: for `Re s > 0` and `k : ℕ`,
`∫₀^∞ t^k e^{-st} dt = k! / s^{k+1}`. -/
lemma laplace_pow (h : (-s).re < 0) (k : ℕ) :
    ∫ t : ℝ in Ioi 0, t ^ k * exp (-s * t) = k ! / s ^ (k + 1) :=
  (iteratedDeriv_complexMGF (z := -s)
    (interior_maximal (t := Iio 0) (fun c hc => integrableOn_exp_mul_Ioi (mem_Iio.mp hc) 0) isOpen_Iio (mem_Iio.mpr h)) _ ▸
    EqOn.iteratedDeriv_of_isOpen (@integral_exp_mul_complex_Ioi · · 0) (isOpen_re_lt 0) k h).trans
    (by
      simp [neg_div, iteratedDeriv_eq_iterate, zpow_sub₀ (h.ne ∘ congr rfl),
        neg_pow s, pow_succ, field])

@[fun_prop]
lemma analyticAt_entireL (s : ℂ) : AnalyticAt ℂ (entireL χ) s :=
  Differentiable.analyticAt
    (by grind [entireL, differentiable_LFunctionTrivChar₁, differentiable_LFunction]) s

lemma entireL_ne_zero (hs : 1 ≤ s.re) : entireL χ s ≠ 0 := by
  rw [entireL]
  by_cases hχ : χ = 1
  · simp only [hχ, ↓reduceIte]
    by_cases hs1 : s = 1
    · simpa [hs1] using LFunctionTrivChar₁_apply_one_ne_zero N
    · simp only [LFunctionTrivChar₁, Function.update_of_ne hs1]
      exact mul_ne_zero (sub_ne_zero.mpr hs1)
        (LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ N) (Or.inr hs1) hs)
  · simp only [hχ, ↓reduceIte]
    exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs

lemma LSeriesHasSum_mul_vonMangoldt (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ χ n * Λ n) s
      (ite (χ = 1) 1 0 / (s - 1) - logDeriv (entireL χ) s) :=
  LSeriesHasSum_iff.2 ⟨χ.LSeriesSummable_twist_vonMangoldt hs, by
    erw [entireL, logDeriv_apply, LSeries_twist_vonMangoldt_eq] <;>
      grind [LFunction_ne_zero_of_one_le_re, Complex.one_re, deriv_LFunctionTrivChar₁_apply_of_ne_one,
        LFunction_eq_LSeries, deriv_LFunction_eq_deriv_LSeries]⟩

lemma tendsto_sub_mul_logDeriv_entireL :
    (analyticOrderNatAt (entireL χ) s = 0 ↔ entireL χ s ≠ 0) ∧
      Tendsto (fun z ↦ (z - s) * logDeriv (entireL χ) z) (𝓝[≠] s)
        (𝓝 (analyticOrderNatAt (entireL χ) s + 0)) :=
  have ⟨g, a, b, e⟩ :=
    (analyticAt_entireL χ s).analyticOrderAt_ne_top.1
      (entireL_ne_zero χ le_rfl congr($((analyticOrderAt_eq_top_iff_eq_zero s (by fun_prop)).1 ·) 1))
  ⟨by simp [e.eq_of_nhds, b], .congr' (mem_inf_principal.2 (by
    filter_upwards [e.deriv, e, a.continuousAt.eventually_ne b, a.eventually_analyticAt]
    cases analyticOrderNatAt (entireL χ) s <;>
      simp +contextual (disch := fun_prop) [logDeriv, field]
    grind)) (.const_add _ (.trans_eq (tendsto_inf_left (.mul (.sub_const le_rfl s)
      (a.deriv.div a b).continuousAt)) (by simp)))⟩

/-- Taylor series convergence on a disc around `z` when `(s - a) Ψ(s)` is analytic on that disc
and vanishes at `a`. -/
lemma summable_taylor_of_removable {Ψ : ℂ → ℂ} {ε} {a z : ℂ} (σ : ℂ)
    (D : AnalyticOnNhd ℂ (fun z ↦ (z - a) * Ψ z) (ball z ε))
    (u : z ≠ a ∧ a ∈ ball z ε ∧ σ ∈ ball z ε) :
    Summable fun k ↦ (k ! : ℂ)⁻¹ • (σ - z) ^ k • iteratedDeriv k Ψ z :=
  (hasSum_taylorSeries_on_ball
    ((differentiableOn_dslope (isOpen_ball.mem_nhds u.2.1)).2 D.differentiableOn) u.2.2
    ).summable.congr
    (by erw [(eqOn_dslope_sub_smul ..).iteratedDeriv_of_isOpen isOpen_ne · u.1])

/-- **Landau's Lemma for Polar Laplace Transforms:**
If `E` satisfies `IsPolar` with residues `r`, `β > 0`, `Re r(x) ≥ 0` on `(β, ∞)`, and
`E(v) ≤ e^{(β - 1) v}` eventually as `v → ∞`, then `r(ρ) = 0` for all `Re ρ > β`. -/
theorem IsPolar.landau {r} (h : IsPolar E r) {β : ℝ} (hβ : 0 < β)
    (hr : ∀ x : ℝ, β < x → 0 ≤ (r x).re) (hw : ∀ᶠ v in atTop, E v ≤ ((β - 1) * v).exp)
    {ρ : ℂ} (hρ : β < ρ.re) : r ρ = 0 := by
  obtain ⟨⟨m, C, Φ, M, hC, e, -, h⟩, Y, hY⟩ := h, eventually_atTop.1 hw
  let K := 1 ⊔ |C| * Y.exp ^ 2
  let μ := (volume.restrict (Ioi 0)).withDensity fun v ↦ (K * (β * v).exp - E v * v.exp).toNNReal
  let S := integrableExpSet (-|·|) μ
  let Ψ s := K / (s - β) - Φ s
  have e s (u : 2 < s.re) (w : β - s.re < 0) : s.re ∈ S ∧ complexMGF (-|·|) μ s = Ψ s := by
    obtain ⟨i, j⟩ := (@integrableOn_exp_mul_complex_Ioi (β - s) w 0).const_mul K,
      integrableOn_laplace_of_abs_le m hC u
    refine ⟨((integrable_withDensity_iff_integrable_coe_smul (by fun_prop)).2 ((i.sub j).congr ?q)
      ).norm.congr (by simp), (integral_withDensity_eq_integral_smul (by fun_prop) _).trans
      (integral_congr_ae ?q ▸ by simp [integral_sub i j, integral_exp_mul_complex_Ioi, w]; grind)⟩
    filter_upwards [ae_restrict_mem (by simp)] with v u
    rw [coe_toNNReal, abs_of_pos u]
    simp [sub_mul, mul_assoc, ← Complex.exp_add]
    rfl
    cases le_total Y v <;>
      [grw [hY, sub_mul, Real.exp_sub]; grw [le_of_abs_le (hC ..), ← one_le_exp]] <;>
      simp [field, *, u.out.le] <;> bound
  have H ρ u := ((ContinuousWithinAt.tendsto (by fun_prop (disch := aesop))).sub (h ρ
    (hβ.trans u))).congr fun z ↦ (.symm (mul_sub ..) : _ = _ * Ψ z)
  obtain ⟨a, ha⟩ := exists_isLUB (Sᶜ.insert_nonempty β) ⟨2 + β, (by grind [e ⟨·, 0⟩])⟩
  obtain ⟨A, T⟩ := interior_maximal (t := Ioi a)
      (fun x (hx : a < x) ↦ hx.not_ge.imp_symm (ha.1 <| .inr ·)) isOpen_Ioi,
    ((hasDerivAt_id' a).ofReal_comp.tendsto_nhdsNE one_ne_zero).mono_left (nhdsGT_le_nhdsNE a)
  obtain ⟨N : Meromorphic Ψ, G⟩ := fun _ ↦ by fun_prop,
    analyticOnNhd_complexMGF.mono (s := {z : ℂ | a < z.re}) (fun _ hz ↦ A (mem_Ioi.mpr hz))
  have I {ρ} hρ := eventuallyEq_iff_sub.2 <| meromorphicOrderAt_eq_top_iff.1 <|
    ((N.meromorphicOn.fun_sub G.meromorphicOn).meromorphicOrderAt_ne_top_of_isPreconnected
      (x := ρ) (y := ⟨max a β + 3, 0⟩)
      (convex_halfSpace_re_gt a).isPreconnected hρ
      (show a < max a β + 3 by linarith [le_max_left a β])).mtr <|
      meromorphicOrderAt_eq_top_iff.2 (mem_nhdsWithin.2 ⟨{z | 2 + β < z.re}, isOpen_re_gt (2 + β),
        by dsimp; linarith [le_max_right a β], by
          rintro z ⟨hz, _⟩
          dsimp at hz
          exact sub_eq_zero.mpr (e z (by linarith) (by linarith)).2.symm⟩)
  obtain rfl | p := (ha.1 (.inl rfl)).eq_or_lt
  · simpa using tendsto_nhds_unique ((H ρ hρ).congr' (I hρ).mul_left)
      (tendsto_inf_left (.mul (.sub_const le_rfl ρ) (G _ hρ).continuousAt))
  have J := (T.eventually (N a).eventually_analyticAt).mp (mem_inf_of_right
    fun z u B ↦ (B.frequently_eq_iff_eventually_eq (G _ u)).1 (I u).frequently)
  have hra : 0 ≤ (r a).re := hr a p
  obtain ⟨ε, o, D⟩ := (MeromorphicAt.analyticAt (by fun_prop) (continuousWithinAt_compl_self.1
    ((H a p).trans_eq congr(𝓝 $((ge_of_tendsto ((H a p).comp T) (J.mp (mem_inf_of_right fun z u B ↦
    by simp [B.self_of_nhds, complexMGF_ofReal, mul_nonneg, u.out.le, mgf_nonneg]))).eq_of_not_lt'
    (fun hlt ↦ hlt.1.not_ge (by simpa using hra))))))).exists_ball_analyticOnNhd
  obtain ⟨z, J, w, g⟩ := (J.and (Ioo_mem_nhdsGT (by bound : a < ε / 2 + a))).exists
  obtain ⟨⟨σ, n, v⟩, _⟩ := ha.exists_between (max_lt p (sub_left_lt_of_lt_add g)),
    integrable_pow_mul_exp_of_mem_interior_integrableExpSet (A w)
  use n.elim (by order) <| absurd ⟨by fun_prop, (((lintegral_tsum (by fun_prop)).trans (tsum_congr
    fun k ↦ ?_)).trans_lt
      ((summable_taylor_of_removable σ (D.mono (ball_half_subset ↑z ?_)) ?_).mapL reCLM
      ).tsum_ofReal_lt_top).trans_le' <| lintegral_mono fun y ↦
      ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((σ - z) * -|y|)).mul_right
        (z * -|y|).exp).tsum_eq.trans ?_ ▸ enorm_tsum_le_tsum_enorm⟩
  · rw [EventuallyEq.iteratedDeriv_eq k J,
      iteratedDeriv_complexMGF (z := (z : ℂ)) (by simpa using A w) k]
    simp_rw [← integral_smul, smul_eq_mul, ← ofReal_natCast, mul_pow, mul_assoc]
    rw_mod_cast [← ofReal_integral_norm_eq_lintegral_enorm (by fun_prop)]
    simp [← mul_assoc, abs_of_neg (sub_neg.mpr (lt_of_le_of_lt v.2 w))]
    congr 3
    ext x
    rw [mul_assoc _ ((z - σ) ^ k), ← mul_pow,
      show (z - σ) * |x| = (σ - z) * (-|x|) by ring, mul_pow, mul_assoc]
    ring
  · simp only [Metric.mem_ball]
    rw [dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr w)]
    linarith [g]
  · refine ⟨by exact_mod_cast w.ne', ?_, ?_⟩
    · simp only [Metric.mem_ball, dist_eq_norm, ← ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_neg (sub_neg.mpr w)]
      linarith [g]
    · simp only [Metric.mem_ball, dist_eq_norm, ← ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_neg (sub_neg.mpr (lt_of_le_of_lt v.2 w))]
      linarith [(max_lt_iff.mp v.1).2, v.2, g]
  · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    congr 1
    ring

end PolarLandauSection

end LocalAttributes

end InfoGeometry.Arithmetic.PrimeErrorNonvanishing

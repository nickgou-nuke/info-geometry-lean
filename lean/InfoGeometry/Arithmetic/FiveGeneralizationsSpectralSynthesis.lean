/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.GaloisInvariantSpectralMetric
import InfoGeometry.Canonical.GradedSpectralResolvent
import InfoGeometry.Canonical.DrazinPeirceSpectralResolvent
import InfoGeometry.Canonical.KleinPinSpectralEquivariance
import InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses
import InfoGeometry.Arithmetic.SpectralErlangenBerezinian
import InfoGeometry.Arithmetic.GradedSpectralGaloisRiemannBridge
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Five Generalizations of Arithmetic Spectral Information Geometry

Formalizes in causal order the five generalizations connecting the Galois-invariant
positive metric, quantum relative entropy, Weil convolution positivity, Carleman–Fredholm
and zeta-regularized Berezinians, and arbitrary signature `(p, q)` `Pin±` anomaly cancellation:

1. **Matrix/Galois-Valued Convex Potentials & Distributional Hessians**:
   Convexity of the positive ramp `rampPlus`, Weyl–Galois invariant positive-definite
   quadratic primitives, and exact Laplace-transform antiderivative for `(x - a) e^{-sx}`.
2. **Quantum Relative Entropy → Kubo–Mori–Amari Dual Geometry**:
   Umegaki/Bregman divergence nonnegativity and strict equality iff `p = q`,
   Bogoliubov–Kubo–Mori logarithmic mean weight, and exact first, second (Kubo–Mori
   Fisher metric), and third (Amari cubic skewness tensor) variations along linear paths.
3. **Weil Explicit-Formula Convolution Positivity**:
   Exact factorization of `∑_{x,y} f(x) f(y)* e^{iγ(x-y)}` as `‖∑_x f(x) e^{iγx}‖² ≥ 0`,
   paired with the conditional positive-metric `RiemannHypothesis` mirror-collapse theorem.
4. **Carleman–Fredholm `det₂` & Spectral Zeta-Regularized Berezinian**:
   Exact first-order trace cancellation `d/dt|_{t=0} det₂(I + tT) = 0`, and the exact
   finite-dimensional zeta-regularized Berezinian identity `-ζ_H'(0) = log Ber'(H)`.
5. **Arbitrary Signature `(p, q)` Quadratic Form & `Pin⁺/Pin⁻` Anomaly Cancellation**:
   Exact signature `(p, q)` basis and polarization identities, together with the exact
   native `H²(G_Klein, ℤ/2)` cancellation criterion `(card ι) c_+ - (card κ) c_- = 0`.
6. **OpenGauss T16 Non-Commutativity Witnesses** in `Mat₂(ℂ)` and `Mat₂(ℝ)`.

## Scope Boundary

All finite-dimensional algebraic, variational, analytic, and cohomological theorems are
proved unconditionally. Global construction of an unbounded self-adjoint operator whose
zeta-regularized spectrum realizes the nontrivial zeros of `riemannZeta` (or proving Weil
positivity for the explicit formula) remains an explicit hypothesis where used.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Arithmetic.FiveGeneralizationsSpectralSynthesis

open Matrix
open scoped BigOperators ComplexOrder

/-! ## 1. Matrix/Galois-Valued Convex Potentials & Distributional Hessians -/

section GaloisConvexPotentials

/-- Positive ramp kernel `(t)₊ = max t 0`. -/
def rampPlus (t : ℝ) : ℝ := max t 0

/-- Convexity of the ramp primitive `(t)₊ = max t 0`. -/
theorem rampPlus_convexOn : ConvexOn ℝ Set.univ rampPlus := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  unfold rampPlus
  simp only [smul_eq_mul]
  refine max_le ?_ ?_
  · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left x 0) ha)
      (mul_le_mul_of_nonneg_left (le_max_left y 0) hb)
  · exact add_nonneg (mul_nonneg ha (le_max_right x 0)) (mul_nonneg hb (le_max_right y 0))

/-- Scalar projection `x ↦ (∑_k w_k (x - a_k)₊) · Re ⟨u, H_G u⟩` of the
Galois-metric-weighted convex ramp primitive. -/
def galoisMetricPrimitive {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (weights knots : List ℝ) (u : Fin d → ℂ) (x : ℝ) : ℝ :=
  ((List.zipWith (fun w a => w * rampPlus (x - a)) weights knots).sum) *
    (star u ⬝ᵥ (InfoGeometry.Canonical.GaloisInvariantSpectralMetric.weylGaloisMetric ρ *ᵥ u)).re

private lemma list_sum_zipWith_convex {weights knots : List ℝ}
    (hw : ∀ w ∈ weights, 0 ≤ w) :
    ConvexOn ℝ Set.univ (fun x : ℝ =>
      (List.zipWith (fun w a => w * rampPlus (x - a)) weights knots).sum) := by
  induction weights generalizing knots with
  | nil =>
    refine ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ => ?_⟩
    simp
  | cons w ws ih =>
    cases knots with
    | nil =>
      refine ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ => ?_⟩
      simp
    | cons a as =>
      have hw0 : 0 ≤ w := hw w (List.mem_cons_self ..)
      have hws : ∀ w' ∈ ws, 0 ≤ w' := fun w' hw' => hw w' (List.mem_cons_of_mem w hw')
      have htail := ih (knots := as) hws
      refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
      simp only [List.zipWith_cons_cons, List.sum_cons, smul_eq_mul]
      have hhead : w * rampPlus (s * x + t * y - a) ≤
          s * (w * rampPlus (x - a)) + t * (w * rampPlus (y - a)) := by
        have hlin : s * x + t * y - a = s * (x - a) + t * (y - a) := by
          calc s * x + t * y - a = s * x + t * y - (s + t) * a := by rw [hst, one_mul]
            _ = s * (x - a) + t * (y - a) := by ring
        rw [hlin]
        have hr := rampPlus_convexOn.2 (Set.mem_univ (x - a)) (Set.mem_univ (y - a)) hs ht hst
        simp only [smul_eq_mul] at hr
        have hmul := mul_le_mul_of_nonneg_left hr hw0
        linarith
      have htr := htail.2 (Set.mem_univ x) (Set.mem_univ y) hs ht hst
      simp only [smul_eq_mul] at htr
      linarith

/-- For nonnegative weights, the Weyl–Galois metric projection of the ramp primitive
is globally convex on `ℝ`. -/
theorem galoisMetricPrimitive_convexOn {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ)
    {weights : List ℝ} (hw : ∀ w ∈ weights, 0 ≤ w) (knots : List ℝ) (u : Fin d → ℂ) :
    ConvexOn ℝ Set.univ (galoisMetricPrimitive ρ weights knots u) := by
  have hpos := (InfoGeometry.Canonical.GaloisInvariantSpectralMetric.weylGaloisMetric_posDef_and_invariant ρ).1
  have hq_nn : 0 ≤ (star u ⬝ᵥ
      (InfoGeometry.Canonical.GaloisInvariantSpectralMetric.weylGaloisMetric ρ *ᵥ u)).re := by
    by_cases hu : u = 0
    · subst hu; simp
    · exact (by simpa [RCLike.re_to_complex] using hpos.re_dotProduct_pos hu :
        0 < (star u ⬝ᵥ _).re).le
  have hbase := list_sum_zipWith_convex (knots := knots) hw
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  unfold galoisMetricPrimitive
  have hb := hbase.2 (Set.mem_univ x) (Set.mem_univ y) hs ht hst
  simp only [smul_eq_mul] at hb ⊢
  have hmul := mul_le_mul_of_nonneg_right hb hq_nn
  rwa [add_mul, mul_assoc, mul_assoc] at hmul

/-- Strict positivity and Galois invariance of the Weyl–Galois metric projection. -/
theorem galoisMetricPrimitive_invariant_and_pos {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (weights knots : List ℝ) (σ : G) {u : Fin d → ℂ} (x : ℝ) :
    galoisMetricPrimitive ρ weights knots ((ρ σ : Matrix (Fin d) (Fin d) ℂ) *ᵥ u) x =
      galoisMetricPrimitive ρ weights knots u x ∧
    (u ≠ 0 → 0 < (List.zipWith (fun w a => w * rampPlus (x - a)) weights knots).sum →
      0 < galoisMetricPrimitive ρ weights knots u x) := by
  obtain ⟨hpos, hinv⟩ :=
    InfoGeometry.Canonical.GaloisInvariantSpectralMetric.weylGaloisMetric_posDef_and_invariant ρ
  constructor
  · unfold galoisMetricPrimitive
    congr 2
    have hdot : star ((ρ σ : Matrix (Fin d) (Fin d) ℂ) *ᵥ u) ⬝ᵥ
        (InfoGeometry.Canonical.GaloisInvariantSpectralMetric.weylGaloisMetric ρ *ᵥ
          ((ρ σ : Matrix (Fin d) (Fin d) ℂ) *ᵥ u)) =
        star u ⬝ᵥ
          ((((ρ σ : Matrix (Fin d) (Fin d) ℂ))ᴴ *
            InfoGeometry.Canonical.GaloisInvariantSpectralMetric.weylGaloisMetric ρ *
            (ρ σ : Matrix (Fin d) (Fin d) ℂ)) *ᵥ u) := by
      simp only [Matrix.star_mulVec, dotProduct_mulVec, vecMul_vecMul, mulVec_mulVec,
        Matrix.mul_assoc]
    rw [hdot, hinv σ]
  · intro hu hsum
    unfold galoisMetricPrimitive
    have hq : 0 < (star u ⬝ᵥ
        (InfoGeometry.Canonical.GaloisInvariantSpectralMetric.weylGaloisMetric ρ *ᵥ u)).re := by
      simpa [RCLike.re_to_complex] using hpos.re_dotProduct_pos hu
    exact mul_pos hsum hq

/-- Exact Laplace-transform antiderivative for the shifted ramp kernel `(x - a) e^{-sx}`:
evaluating `[-((s(x-a)+1)/s²) e^{-sx}]_a^∞` yields `e^{-sa} / s²` for `Re(s) > 0`. -/
theorem rampPlus_laplace_antideriv {s : ℂ} (hs : s ≠ 0) (a x : ℝ) :
    HasDerivAt
      (fun t : ℝ => -((s * ((t : ℂ) - (a : ℂ)) + 1) / s ^ 2) * Complex.exp (-s * (t : ℂ)))
      (((x : ℂ) - (a : ℂ)) * Complex.exp (-s * (x : ℂ))) x := by
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
  have hlin : HasDerivAt (fun t : ℝ => -((s * ((t : ℂ) - (a : ℂ)) + 1) / s ^ 2))
      (-(s / s ^ 2)) x := by
    have h1 := ((ht.sub_const (a : ℂ)).const_mul s).add_const (1 : ℂ)
    exact (h1.div_const (s ^ 2)).neg.congr_deriv (by ring)
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-s * (t : ℂ)))
      (Complex.exp (-s * (x : ℂ)) * (-s)) x := by
    have harg := ht.const_mul (-s)
    exact (Complex.hasDerivAt_exp _).comp x harg |>.congr_deriv (by ring)
  refine (hlin.mul hexp).congr_deriv ?_
  field_simp [hs]
  ring

end GaloisConvexPotentials

/-! ## 2. Quantum Relative Entropy → Kubo–Mori–Amari Dual Geometry -/

section UmegakiKuboMoriAmari

/-- Unnormalized Umegaki/Bregman relative entropy potential in a common eigenbasis:
`D(p ‖ q) = ∑_i (p_i (ln p_i - ln q_i) - (p_i - q_i))`. -/
def umegakiBregman {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (p i * (Real.log (p i) - Real.log (q i)) - (p i - q i))

private lemma kl_scalar_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ a * (Real.log a - Real.log b) - (a - b) := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog ha.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ ha.ne', mul_one] at hmul
  linarith

private lemma kl_scalar_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (Real.log a - Real.log b) - (a - b) = 0 ↔ a = b := by
  constructor
  · intro heq
    by_contra hne
    have hdiv_ne : b / a ≠ 1 := by
      intro h1
      exact hne ((div_eq_one_iff_eq ha.ne').mp h1).symm
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hb ha) hdiv_ne
    rw [Real.log_div hb.ne' ha.ne'] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt ha
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ ha.ne', mul_one] at hmul
    linarith
  · intro hab; subst hab; ring

/-- Klein / Gibbs inequality for `umegakiBregman`. -/
theorem umegakiBregman_nonneg {n : ℕ} {p q : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    0 ≤ umegakiBregman p q :=
  Finset.sum_nonneg fun i _ => kl_scalar_nonneg (hp i) (hq i)

/-- Strict definiteness of `umegakiBregman`: `D(p ‖ q) = 0 ↔ p = q`. -/
theorem umegakiBregman_eq_zero_iff {n : ℕ} {p q : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    umegakiBregman p q = 0 ↔ p = q := by
  constructor
  · intro hz
    have heach := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => kl_scalar_nonneg (hp i) (hq i))).mp hz
    funext i
    exact (kl_scalar_eq_zero_iff (hp i) (hq i)).mp (heach i (Finset.mem_univ i))
  · intro h; subst h
    exact Finset.sum_eq_zero fun i _ => by ring

/-- Bogoliubov–Kubo–Mori logarithmic mean weight `M(a, b) = (a - b) / (ln a - ln b)`. -/
def bkmWeight (a b : ℝ) : ℝ :=
  if a = b then a else (a - b) / (Real.log a - Real.log b)

theorem bkmWeight_diag (a : ℝ) : bkmWeight a a = a := by simp [bkmWeight]

theorem bkmWeight_symm (a b : ℝ) : bkmWeight a b = bkmWeight b a := by
  unfold bkmWeight
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := Ne.symm h
    simp only [h, h', ↓reduceIte]
    have hnum : b - a = -(a - b) := by ring
    have hden : Real.log b - Real.log a = -(Real.log a - Real.log b) := by ring
    rw [hnum, hden, neg_div_neg_eq]

theorem bkmWeight_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < bkmWeight a b := by
  unfold bkmWeight
  split_ifs with h
  · exact ha
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · exact div_pos_of_neg_of_neg (by linarith) (sub_neg.mpr (Real.log_lt_log ha hlt))
    · exact div_pos (by linarith) (sub_pos.mpr (Real.log_lt_log hb hgt))

private lemma hasDerivAt_kl_path_1 {n : ℕ} (p v : Fin n → ℝ) {t : ℝ}
    (ht : ∀ i, 0 < p i + t * v i) :
    HasDerivAt (fun s : ℝ => umegakiBregman (fun i => p i + s * v i) p)
      (∑ i : Fin n, v i * (Real.log (p i + t * v i) - Real.log (p i))) t := by
  unfold umegakiBregman
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hp_lin : HasDerivAt (fun s : ℝ => p i + s * v i) (v i) t := by
    have := ((hasDerivAt_id t).mul_const (v i)).const_add (p i)
    simpa [one_mul] using this
  have hlog : HasDerivAt (fun s : ℝ => Real.log (p i + s * v i) - Real.log (p i))
      (v i / (p i + t * v i)) t :=
    (hp_lin.log (ht i).ne').sub_const (Real.log (p i))
  have hterm := (hp_lin.mul hlog).sub (hp_lin.sub_const (p i))
  refine hterm.congr_deriv ?_
  have hne : p i + t * v i ≠ 0 := (ht i).ne'
  rw [mul_div_cancel₀ _ hne]
  ring

/-- First variation of `umegakiBregman` at `t = 0` vanishes identically. -/
theorem umegaki_first_variation_zero {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (v : Fin n → ℝ) :
    HasDerivAt (fun s : ℝ => umegakiBregman (fun i => p i + s * v i) p) 0 0 := by
  have h := hasDerivAt_kl_path_1 p v (t := 0) (fun i => by simpa using hp i)
  refine h.congr_deriv ?_
  simp

/-- Second variation (Kubo–Mori / Fisher information metric) of `umegakiBregman`:
derivative of the first variation at `t = 0` equals `∑_i v_i² / p_i`. -/
theorem umegaki_second_variation_eq_kuboMori {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ i : Fin n, v i * (Real.log (p i + t * v i) - Real.log (p i)))
      (∑ i : Fin n, (v i) ^ 2 / p i) 0 := by
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hp_lin : HasDerivAt (fun s : ℝ => p i + s * v i) (v i) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)
    simpa [one_mul] using this
  have hlog : HasDerivAt (fun s : ℝ => Real.log (p i + s * v i) - Real.log (p i))
      (v i / p i) 0 := by
    have h := (hp_lin.log (by simpa using (hp i).ne')).sub_const (Real.log (p i))
    simpa using h
  refine (hlog.const_mul (v i)).congr_deriv ?_
  ring

/-- Third variation (Amari cubic skewness tensor) of `umegakiBregman`:
derivative of the Fisher metric along `t ↦ p + t v` at `t = 0` equals `-∑_i v_i³ / p_i²`. -/
theorem umegaki_third_variation_eq_amari_cubic {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ i : Fin n, (v i) ^ 2 / (p i + t * v i))
      (-(∑ i : Fin n, (v i) ^ 3 / (p i) ^ 2)) 0 := by
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hp_lin : HasDerivAt (fun s : ℝ => p i + s * v i) (v i) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)
    simpa [one_mul] using this
  have hinv := hp_lin.inv (by simpa using (hp i).ne')
  have hmul := hinv.const_mul ((v i) ^ 2)
  refine hmul.congr_deriv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
    simp [div_eq_mul_inv])
  simp only [zero_mul, add_zero]
  have hne : p i ≠ 0 := (hp i).ne'
  field_simp [hne]

end UmegakiKuboMoriAmari

/-! ## 3. Weil Explicit-Formula Convolution Positivity -/

section WeilConvolutionPositivity

/-- Discrete multiplicative-group Weil convolution quadratic form
`∑_{x,y ∈ S} f(x) f(y)* e^{iγ(x-y)}` evaluated on a spectral ordinate `γ ∈ ℝ`. -/
def weilFourierForm (S : Finset ℝ) (f : ℝ → ℂ) (γ : ℝ) : ℂ :=
  ∑ x ∈ S, ∑ y ∈ S, f x * star (f y) * Complex.exp (Complex.I * (γ : ℂ) * ((x - y : ℝ) : ℂ))

/-- Exact Weil convolution positivity: the double sum factors as `‖∑_{x∈S} f(x) e^{iγx}‖² ≥ 0`. -/
theorem weil_convolution_positivity (S : Finset ℝ) (f : ℝ → ℂ) (γ : ℝ) :
    weilFourierForm S f γ =
      ((‖∑ x ∈ S, f x * Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) ∧
    0 ≤ (weilFourierForm S f γ).re := by
  let Z : ℂ := ∑ x ∈ S, f x * Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ))
  have hstar_exp (y : ℝ) :
      star (Complex.exp (Complex.I * (γ : ℂ) * (y : ℂ))) =
        Complex.exp (-(Complex.I * (γ : ℂ) * (y : ℂ))) := by
    change (starRingEnd ℂ) (Complex.exp _) = _
    rw [← Complex.exp_conj]
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hfact : weilFourierForm S f γ = Z * star Z := by
    dsimp [weilFourierForm, Z]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, show (starRingEnd ℂ) (Complex.exp (Complex.I * (γ : ℂ) * (y : ℂ))) =
        Complex.exp (-(Complex.I * (γ : ℂ) * (y : ℂ))) from hstar_exp y]
    have hexp : Complex.exp (Complex.I * (γ : ℂ) * ((x - y : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (γ : ℂ) * (x : ℂ)) *
          Complex.exp (-(Complex.I * (γ : ℂ) * (y : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hexp]
    ring
  have hnorm : Z * star Z = ((‖Z‖ ^ 2 : ℝ) : ℂ) := by
    change Z * (starRingEnd ℂ) Z = _
    rw [Complex.mul_conj, Complex.sq_norm]
  have heq : weilFourierForm S f γ = ((‖Z‖ ^ 2 : ℝ) : ℂ) := hfact.trans hnorm
  refine ⟨heq, ?_⟩
  rw [heq, Complex.ofReal_re]
  positivity

/-- Combines unconditional Weil convolution positivity with the conditional positive-metric
`RiemannHypothesis` bridge. -/
theorem weil_positivity_and_positive_metric_rh_bridge
    (S : Finset ℝ) (f : ℝ → ℂ) (γ : ℝ)
    {d : ℕ} {q : ℝ} (hq : 1 < q)
    (H F : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    (hF : Fᴴ * H * F = (q : ℂ) • H)
    (realization : ∀ s : ℂ, riemannZeta s = 0 →
      ((¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) ∧ s ≠ 1) →
      ∃ v : Fin d → ℂ, v ≠ 0 ∧ F *ᵥ v = Complex.exp ((Real.log q : ℂ) * s) • v) :
    0 ≤ (weilFourierForm S f γ).re ∧ _root_.RiemannHypothesis :=
  ⟨(weil_convolution_positivity S f γ).2,
   (InfoGeometry.Arithmetic.GradedSpectralGaloisRiemannBridge.positive_metric_spectral_realization_implies_RH_and_mirror_collapse
      hq H F hH hF realization).1⟩

end WeilConvolutionPositivity

/-! ## 4. Carleman–Fredholm `det₂` & Spectral Zeta-Regularized Berezinian -/

section CarlemanFredholmAndSpectralZeta

/-- Finite-dimensional Carleman–Fredholm regularized determinant
`det₂(I + T) = det(I + T) · exp(-Tr(T))`. -/
def det2 {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (1 + T).det * Complex.exp (-T.trace)

theorem det2_zero {n : ℕ} : det2 (0 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  simp [det2]

/-- Exact first-order trace cancellation in `det₂`: `d/dt|_{t=0} det₂(I + tT) = 0`. -/
theorem hasDerivAt_det2_smul_zero {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℂ => det2 (t • T)) 0 0 := by
  have hdet : HasDerivAt (fun t : ℂ => (1 + t • T).det) T.trace 0 :=
    InfoGeometry.Canonical.GradedSpectralResolvent.det_line_at_zero T
  have hexp : HasDerivAt (fun t : ℂ => Complex.exp (-(t • T).trace)) (-T.trace) 0 := by
    have hfun : (fun t : ℂ => Complex.exp (-(t • T).trace)) =
        fun t : ℂ => Complex.exp (t * (-T.trace)) := by
      funext t; simp [Matrix.trace_smul, smul_eq_mul]
    rw [hfun]
    have htr : HasDerivAt (fun t : ℂ => t * (-T.trace)) (-T.trace) 0 := by
      simpa [one_mul] using (hasDerivAt_id (0 : ℂ)).mul_const (-T.trace)
    simpa using htr.cexp
  have hprod := hdet.mul hexp
  refine hprod.congr_deriv ?_
  simp

/-- Finite-dimensional graded spectral zeta function
`ζ_H(s) = ∑_i λ_{E,i}^{-s} - ∑_j λ_{O,j}^{-s}` for strictly positive sectors. -/
def gradedSpectralZeta {p q : ℕ} (lamE : Fin p → ℝ) (lamO : Fin q → ℝ) (s : ℝ) : ℝ :=
  (∑ i : Fin p, (lamE i) ^ (-s)) - (∑ j : Fin q, (lamO j) ^ (-s))

/-- Exact finite-dimensional spectral zeta-regularized Berezinian identity:
`-ζ_H'(0) = log(∏_i λ_{E,i} / ∏_j λ_{O,j}) = log Ber'(H)`. -/
theorem hasDerivAt_gradedSpectralZeta_zero {p q : ℕ}
    {lamE : Fin p → ℝ} {lamO : Fin q → ℝ}
    (hE : ∀ i, 0 < lamE i) (hO : ∀ j, 0 < lamO j) :
    HasDerivAt (gradedSpectralZeta lamE lamO)
      (-Real.log ((∏ i : Fin p, lamE i) / (∏ j : Fin q, lamO j))) 0 := by
  have hd_sector : ∀ {m : ℕ} (lam : Fin m → ℝ), (∀ i, 0 < lam i) →
      HasDerivAt (fun s : ℝ => ∑ i : Fin m, (lam i) ^ (-s))
        (-(∑ i : Fin m, Real.log (lam i))) 0 := by
    intro m lam hlam
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hneg : HasDerivAt (fun s : ℝ => -s) (-1) 0 := hasDerivAt_neg (0 : ℝ)
    have hpow := hneg.const_rpow (hlam i)
    refine hpow.congr_deriv ?_
    simp
  have hd := (hd_sector lamE hE).sub (hd_sector lamO hO)
  refine hd.congr_deriv ?_
  rw [Real.log_div (Finset.prod_ne_zero_iff.mpr fun i _ => (hE i).ne')
        (Finset.prod_ne_zero_iff.mpr fun j _ => (hO j).ne'),
      Real.log_prod (fun i _ => (hE i).ne'),
      Real.log_prod (fun j _ => (hO j).ne')]
  ring

end CarlemanFredholmAndSpectralZeta

/-! ## 5. Arbitrary Signature `(p, q)` Quadratic Form & `Pin±` Anomaly Cancellation -/

section SignaturePQAndPinAnomaly

/-- Arbitrary signature `(p, q)` quadratic form on `ℝ^p ⊕ ℝ^q`. -/
def sigForm (p q : ℕ) (v : Fin p ⊕ Fin q → ℝ) : ℝ :=
  (∑ i : Fin p, (v (Sum.inl i)) ^ 2) - (∑ j : Fin q, (v (Sum.inr j)) ^ 2)

/-- Polarized symmetric bilinear form of signature `(p, q)`. -/
def sigBilin (p q : ℕ) (u v : Fin p ⊕ Fin q → ℝ) : ℝ :=
  (∑ i : Fin p, u (Sum.inl i) * v (Sum.inl i)) -
    (∑ j : Fin q, u (Sum.inr j) * v (Sum.inr j))

theorem sigForm_basis_inl {p q : ℕ} (i : Fin p) :
    sigForm p q (Pi.single (M := fun _ => ℝ) (Sum.inl i) 1) = 1 := by
  unfold sigForm
  have hL : ∑ k : Fin p,
      (Pi.single (M := fun _ => ℝ) (Sum.inl i : Fin p ⊕ Fin q) (1 : ℝ) (Sum.inl k)) ^ 2 = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [Pi.single_eq_same]
    · intro k _ hk; simp [hk]
    · intro h; exact False.elim (h (Finset.mem_univ i))
  have hR : ∑ j : Fin q,
      (Pi.single (M := fun _ => ℝ) (Sum.inl i : Fin p ⊕ Fin q) (1 : ℝ) (Sum.inr j)) ^ 2 = 0 :=
    Finset.sum_eq_zero fun j _ => by simp
  rw [hL, hR]; norm_num

theorem sigForm_basis_inr {p q : ℕ} (j : Fin q) :
    sigForm p q (Pi.single (M := fun _ => ℝ) (Sum.inr j) 1) = -1 := by
  unfold sigForm
  have hL : ∑ i : Fin p,
      (Pi.single (M := fun _ => ℝ) (Sum.inr j : Fin p ⊕ Fin q) (1 : ℝ) (Sum.inl i)) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ => by simp
  have hR : ∑ k : Fin q,
      (Pi.single (M := fun _ => ℝ) (Sum.inr j : Fin p ⊕ Fin q) (1 : ℝ) (Sum.inr k)) ^ 2 = 1 := by
    rw [Finset.sum_eq_single j]
    · simp [Pi.single_eq_same]
    · intro k _ hk; simp [hk]
    · intro h; exact False.elim (h (Finset.mem_univ j))
  rw [hL, hR]; norm_num

theorem sigForm_polarization (p q : ℕ) (u v : Fin p ⊕ Fin q → ℝ) :
    sigForm p q (u + v) - sigForm p q u - sigForm p q v = 2 * sigBilin p q u v := by
  unfold sigForm sigBilin
  simp only [Pi.add_apply, mul_sub]
  have hL : (∑ i : Fin p, (u (Sum.inl i) + v (Sum.inl i)) ^ 2) -
      (∑ i : Fin p, (u (Sum.inl i)) ^ 2) - (∑ i : Fin p, (v (Sum.inl i)) ^ 2) =
      2 * ∑ i : Fin p, u (Sum.inl i) * v (Sum.inl i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hR : (∑ j : Fin q, (u (Sum.inr j) + v (Sum.inr j)) ^ 2) -
      (∑ j : Fin q, (u (Sum.inr j)) ^ 2) - (∑ j : Fin q, (v (Sum.inr j)) ^ 2) =
      2 * ∑ j : Fin q, u (Sum.inr j) * v (Sum.inr j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- Exact native `H²(G_Klein, ℤ/2)` `Pin±` Berezinian anomaly cancellation criterion:
the cohomology class of the dimension-weighted graded determinant multiplier vanishes
if and only if `(card ι mod 2) · defect(E) - (card κ mod 2) · defect(O) = 0` in `F₂`. -/
theorem pin_pm_berezinian_anomaly_cancel_iff
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (E : InfoGeometry.Canonical.KleinPinProjectiveLift.ProjectiveLift (Matrix ι ι ℝ)ˣ)
    (O : InfoGeometry.Canonical.KleinPinProjectiveLift.ProjectiveLift (Matrix κ κ ℝ)ˣ) :
    groupCohomology.H2π InfoGeometry.Canonical.KleinBerezinianCocycle.Coeff
      (InfoGeometry.Canonical.KleinPinMultiplierComparison.nativeCocycle
        (InfoGeometry.Canonical.KleinPinMultiplierComparison.subtract
          (InfoGeometry.Canonical.KleinPinSpectralEquivariance.dimensionMultiplier
            (Fintype.card ι) E.multiplier)
          (InfoGeometry.Canonical.KleinPinSpectralEquivariance.dimensionMultiplier
            (Fintype.card κ) O.multiplier))) = 0 ↔
      (Fintype.card ι : InfoGeometry.Canonical.KleinBerezinianCocycle.F₂) *
          InfoGeometry.Canonical.KleinPinMultiplierComparison.defect E.multiplier -
        (Fintype.card κ : InfoGeometry.Canonical.KleinBerezinianCocycle.F₂) *
          InfoGeometry.Canonical.KleinPinMultiplierComparison.defect O.multiplier = 0 := by
  rw [InfoGeometry.Canonical.KleinPinSpectralEquivariance.matrix_ber_pin_class,
      InfoGeometry.Canonical.KleinBerezinianCocycle.kleinClass_eq_zero_iff]

end SignaturePQAndPinAnomaly

/-! ## 6. OpenGauss T16 Non-Commutativity Witnesses -/

section NonCommutativityWitnesses

/-- Concrete non-commuting witness in `Mat₂(ℂ)` (OpenGauss T16). -/
def fiveGenMatCE1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Concrete non-commuting witness in `Mat₂(ℂ)` (OpenGauss T16). -/
def fiveGenMatCE2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

theorem fiveGen_mat2C_noncomm_witness :
    fiveGenMatCE1 * fiveGenMatCE2 ≠ fiveGenMatCE2 * fiveGenMatCE1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [fiveGenMatCE1, fiveGenMatCE2, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Concrete non-commuting witness in `Mat₂(ℝ)` (OpenGauss T16). -/
def fiveGenMatRE1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- Concrete non-commuting witness in `Mat₂(ℝ)` (OpenGauss T16). -/
def fiveGenMatRE2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

theorem fiveGen_mat2R_noncomm_witness :
    fiveGenMatRE1 * fiveGenMatRE2 ≠ fiveGenMatRE2 * fiveGenMatRE1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [fiveGenMatRE1, fiveGenMatRE2, Matrix.mul_apply, Fin.sum_univ_two] at h01

end NonCommutativityWitnesses

end InfoGeometry.Arithmetic.FiveGeneralizationsSpectralSynthesis

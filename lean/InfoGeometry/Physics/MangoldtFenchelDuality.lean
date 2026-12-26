/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mangoldt–Fenchel Duality, Symmetric Wave Expansion, and Legendre Contact

This module formalizes the four structural results connecting convex Mangoldt
potentials (`S(x) = ∑ (Λ(n)/n)(x - n)_+`), centered entropy (`S₀(x) = x log x - (1 + γ)x`),
Legendre contact transformations (`L[S](x) = x S'(x) - S(x)`), and the
`s ↔ 1 - s` functional-equation symmetry:

1. **Theorem 1**: Convexity of the finite-cutoff potential `S_potential N`,
   `s ↔ 1 - s` invariance and critical-line phase-locking of `ρ(1 - ρ)`,
   and exact Legendre contact mapping of `S₀`, constants, and wave terms.
2. **Theorem 2**: Twin dual-gradient identity exchanging `-s` and `1 - s`
   between quadratic (`(F*)'`) and entropy (`(S*)'`) pushforwards.
3. **Theorem 3**: Boson–fermion pole cancellation at `s = 1/2` and the prime
   Galois connection `n ≤ π(x) ↔ p_{n-1} ≤ x`.
4. **Theorem 4**: Exact quotient derivative `(S(t)/t)' = ψ(t)/t²`, finite-horizon
   tail identity for `S(x) - S₀(x)`, and the real `O(x^{1/2 + ε})` RH transfer bound.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.MangoldtFenchelDuality

open MeasureTheory

section Theorem1_SymmetricWavesAndLegendreContact

/-- Finite-cutoff convex Mangoldt entropy potential `S_N(x) = ∑_{1 ≤ n ≤ N} (Λ(n)/n) (x - n)_+`. -/
def S_potential (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n / (n : ℝ)) * max (x - (n : ℝ)) 0

/-- Centered entropy reference potential `S₀(x) = x log x - (1 + γ) x`. -/
def S0 (γ x : ℝ) : ℝ :=
  x * Real.log x - (1 + γ) * x

/-- Legendre contact operator `L[f](x) = x f'(x) - f(x)`. -/
def legendreContact (f f' : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * f' x - f x

theorem S_potential_convex (N : ℕ) : ConvexOn ℝ Set.univ (S_potential N) := by
  unfold S_potential
  induction (Finset.Icc 1 N) using Finset.induction_on with
  | empty =>
    simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert n s hn ih =>
    simp only [Finset.sum_insert hn]
    have hw : 0 ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)
    have hsub : ConvexOn ℝ Set.univ (fun x : ℝ => x - (n : ℝ)) :=
      (convexOn_id convex_univ).sub (concaveOn_const (n : ℝ) convex_univ)
    have hmax : ConvexOn ℝ Set.univ (fun x : ℝ => max (x - (n : ℝ)) 0) :=
      hsub.sup (convexOn_const 0 convex_univ)
    exact (hmax.smul hw).add ih

theorem waveDenom_symm (ρ : ℂ) :
    ρ * (1 - ρ) = (1 - ρ) * (1 - (1 - ρ)) := by
  ring

theorem waveDenom_im_eq (ρ : ℂ) :
    (ρ * (1 - ρ)).im = ρ.im * (1 - 2 * ρ.re) := by
  simp only [Complex.mul_im, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    zero_sub]
  ring

theorem waveDenom_real_iff_criticalLine (ρ : ℂ) (hγ : ρ.im ≠ 0) :
    (ρ * (1 - ρ)).im = 0 ↔ ρ.re = 1 / 2 := by
  rw [waveDenom_im_eq, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hγ
    · linarith
  · intro h
    right
    linarith

theorem waveDenom_on_criticalLine (γ : ℝ) :
    let ρ : ℂ := ⟨1 / 2, γ⟩
    ρ * (1 - ρ) = ((1 / 4 + γ ^ 2 : ℝ) : ℂ) ∧ 0 < 1 / 4 + γ ^ 2 := by
  intro ρ
  refine ⟨?_, by positivity⟩
  rw [show ((1 / 4 + γ ^ 2 : ℝ) : ℂ) = ⟨1 / 4 + γ ^ 2, 0⟩ from rfl]
  apply Complex.ext
  · simp [ρ, Complex.mul_re, sq]
    ring
  · simp [ρ, Complex.mul_im]
    ring

theorem conjugate_pair_criticalLine_cosine (γ : ℝ) {x : ℝ} (hx : 0 < x) :
    let ρ : ℂ := ⟨1 / 2, γ⟩
    let ρbar : ℂ := ⟨1 / 2, -γ⟩
    (x : ℂ) ^ ρ / (ρ * (1 - ρ)) + (x : ℂ) ^ ρbar / (ρbar * (1 - ρbar)) =
      ((2 * Real.sqrt x * Real.cos (γ * Real.log x) / (1 / 4 + γ ^ 2) : ℝ) : ℂ) := by
  intro ρ ρbar
  have hden1 : ρ * (1 - ρ) = ((1 / 4 + γ ^ 2 : ℝ) : ℂ) := (waveDenom_on_criticalLine γ).1
  have hden2 : ρbar * (1 - ρbar) = ((1 / 4 + γ ^ 2 : ℝ) : ℂ) := by
    have h := (waveDenom_on_criticalLine (-γ)).1
    simpa [ρbar] using h
  rw [hden1, hden2, ← add_div]
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hrpow : (x : ℂ) ^ ρ =
      ((Real.sqrt x : ℝ) : ℂ) * Complex.exp (((γ * Real.log x : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hx_ne, ← Complex.ofReal_log hx.le]
    have hsplit : ((Real.log x : ℝ) : ℂ) * ρ =
        (((1 / 2 : ℝ) * Real.log x : ℝ) : ℂ) + ((γ * Real.log x : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [ρ] <;> ring
    rw [hsplit, Complex.exp_add]
    congr 1
    rw [← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, mul_comm (Real.log x)]
  have hrpow_bar : (x : ℂ) ^ ρbar =
      ((Real.sqrt x : ℝ) : ℂ) * Complex.exp (((-(γ * Real.log x) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hx_ne, ← Complex.ofReal_log hx.le]
    have hsplit : ((Real.log x : ℝ) : ℂ) * ρbar =
        (((1 / 2 : ℝ) * Real.log x : ℝ) : ℂ) + (((-(γ * Real.log x) : ℝ) : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp [ρbar] <;> ring
    rw [hsplit, Complex.exp_add]
    congr 1
    rw [← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, mul_comm (Real.log x)]
  rw [hrpow, hrpow_bar, ← mul_add, Complex.exp_mul_I, Complex.exp_mul_I]
  have hcos : (Complex.cos ((γ * Real.log x : ℝ) : ℂ) +
        Complex.sin ((γ * Real.log x : ℝ) : ℂ) * Complex.I) +
      (Complex.cos (((-(γ * Real.log x) : ℝ) : ℂ)) +
        Complex.sin (((-(γ * Real.log x) : ℝ) : ℂ)) * Complex.I) =
      ((2 * Real.cos (γ * Real.log x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
    push_cast
    ring
  rw [hcos]
  push_cast
  ring

theorem S0_hasDerivAt (γ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (S0 γ) (Real.log x - γ) x := by
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hmul : HasDerivAt (fun t => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul hlog
  have hlin : HasDerivAt (fun t => (1 + γ) * t) (1 + γ) x := by
    simpa using (hasDerivAt_id x).const_mul (1 + γ)
  have hsub : HasDerivAt (S0 γ) ((1 * Real.log x + x * x⁻¹) - (1 + γ)) x :=
    hmul.sub hlin
  convert hsub using 1
  field_simp [hx.ne']
  ring

theorem legendreContact_S0 (γ x : ℝ) :
    legendreContact (S0 γ) (fun t => Real.log t - γ) x = x := by
  unfold legendreContact S0
  ring

theorem legendreContact_const (c x : ℝ) :
    legendreContact (fun _ => c) (fun _ => 0) x = -c := by
  unfold legendreContact
  ring

theorem legendreContact_cpow_wave (ρ : ℂ) (hρ0 : ρ ≠ 0) (hρ1 : 1 - ρ ≠ 0) (x : ℂ) :
    x * (x ^ ρ / (x * (1 - ρ))) - x ^ ρ / (ρ * (1 - ρ)) = -(x ^ ρ / ρ) := by
  by_cases hx : x = 0
  · subst hx
    simp [Complex.zero_cpow hρ0]
  · field_simp [hx, hρ0, hρ1]
    ring

theorem legendreContact_trivial_term (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : x ≠ 0) :
    x * (x ^ (-((2 * k + 1 : ℕ) : ℤ)) / (k : ℝ)) -
      (-x ^ (-((2 * k : ℕ) : ℤ)) / ((2 * k : ℝ) * (2 * k + 1 : ℝ))) =
      -((x ^ (-((2 * k : ℕ) : ℤ))) / (2 * k : ℝ)) +
        x ^ (-((2 * k : ℕ) : ℤ)) * (1 / (k : ℝ) + 1 / ((2 * k : ℝ) * (2 * k + 1 : ℝ)) + 1 / (2 * k : ℝ)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : x * x ^ (-((2 * k + 1 : ℕ) : ℤ)) = x ^ (-((2 * k : ℕ) : ℤ)) := by
    have h1 : (-((2 * k + 1 : ℕ) : ℤ)) + 1 = -((2 * k : ℕ) : ℤ) := by omega
    calc x * x ^ (-((2 * k + 1 : ℕ) : ℤ))
        = x ^ (-((2 * k + 1 : ℕ) : ℤ)) * x ^ (1 : ℤ) := by simp [mul_comm]
      _ = x ^ ((-((2 * k + 1 : ℕ) : ℤ)) + 1) := (zpow_add₀ hx _ 1).symm
      _ = x ^ (-((2 * k : ℕ) : ℤ)) := by rw [h1]
  calc x * (x ^ (-((2 * k + 1 : ℕ) : ℤ)) / (k : ℝ)) -
        (-x ^ (-((2 * k : ℕ) : ℤ)) / ((2 * k : ℝ) * (2 * k + 1 : ℝ)))
      = (x * x ^ (-((2 * k + 1 : ℕ) : ℤ))) / (k : ℝ) +
          x ^ (-((2 * k : ℕ) : ℤ)) / ((2 * k : ℝ) * (2 * k + 1 : ℝ)) := by ring
    _ = x ^ (-((2 * k : ℕ) : ℤ)) / (k : ℝ) +
          x ^ (-((2 * k : ℕ) : ℤ)) / ((2 * k : ℝ) * (2 * k + 1 : ℝ)) := by rw [hpow]
    _ = -((x ^ (-((2 * k : ℕ) : ℤ))) / (2 * k : ℝ)) +
          x ^ (-((2 * k : ℕ) : ℤ)) * (1 / (k : ℝ) + 1 / ((2 * k : ℝ) * (2 * k + 1 : ℝ)) + 1 / (2 * k : ℝ)) := by
        ring

end Theorem1_SymmetricWavesAndLegendreContact

section Theorem2_TwinDualGradientIdentity

theorem dualGradient_entropy_vs_quadratic_sum (N : ℕ) (s : ℂ) :
    ∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.vonMangoldt n / (n : ℝ) : ℝ) : ℂ) * ((n : ℂ) ^ (1 - s)) =
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * ((n : ℂ) ^ (-s)) := by
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcpow : (n : ℂ) ^ (1 - s) = (n : ℂ) * (n : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hn_ne, Complex.cpow_one]
  push_cast
  rw [hcpow]
  field_simp [hn_ne]

theorem dualGradient_criticalLine_wave_sum (N : ℕ) (t : ℝ) :
    ∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.vonMangoldt n / (n : ℝ) : ℝ) : ℂ) *
          ((n : ℂ) ^ (1 - ((1 / 2 : ℂ) - (t : ℂ) * Complex.I))) =
      ∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
          Complex.exp (((t * Real.log n : ℝ) : ℂ) * Complex.I) := by
  rw [dualGradient_entropy_vs_quadratic_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
  have hsqrt_ne : (Real.sqrt n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn_pos).ne'
  have hexp : (n : ℂ) ^ (-((1 / 2 : ℂ) - (t : ℂ) * Complex.I)) =
      ((Real.sqrt n : ℝ) : ℂ)⁻¹ * Complex.exp (((t * Real.log n : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hn_ne,
      show Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) from by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]]
    have hmul : ((Real.log n : ℝ) : ℂ) * (-((1 / 2 : ℂ) - (t : ℂ) * Complex.I)) =
        ((-(1 / 2 : ℝ) * Real.log n : ℝ) : ℂ) + ((t * Real.log n : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp <;> ring
    rw [hmul, Complex.exp_add]
    congr 1
    rw [← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos,
      ← Complex.ofReal_inv, ← Real.exp_neg]
    congr 2
    ring
  rw [hexp]
  push_cast
  ring

end Theorem2_TwinDualGradientIdentity

section Theorem3_BosonFermionAndPrimeGalois

theorem primeCounting_ge_iff_ge_nthPrime (n x : ℕ) :
    n + 1 ≤ Nat.primeCounting x ↔ Nat.nth Nat.Prime n ≤ x := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [← not_lt, ← not_lt]
  refine not_congr ?_
  simpa [Nat.lt_succ_iff] using
    (Nat.gc_count_nth Nat.infinite_setOfPred_prime (a := x + 1) (b := n))

theorem fermionic_pole_at_half_cancellation {s : ℂ} (hs : s ≠ 1 / 2) :
    2 * (-1 / (2 * s - 1)) = -(1 / (s - 1 / 2)) := by
  have h2s : 2 * s - 1 ≠ 0 := by
    intro h0
    apply hs
    linear_combination h0 / 2
  have hs' : s - 1 / 2 ≠ 0 := sub_ne_zero.mpr hs
  field_simp [h2s, hs']

end Theorem3_BosonFermionAndPrimeGalois

section Theorem4_TailIntegralAndRHTransfer

theorem S_over_t_hasDerivAt {S A ψ : ℝ → ℝ} {t : ℝ} (ht : t ≠ 0)
    (hS : HasDerivAt S (A t) t) (hcontact : t * A t - S t = ψ t) :
    HasDerivAt (fun u => S u / u) (ψ t / t ^ 2) t := by
  have hq := hS.div (hasDerivAt_id t) ht
  convert hq using 1
  · rfl
  · rw [← hcontact]
    simp only [id_eq]
    ring

theorem S0_over_t_hasDerivAt (γ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => S0 γ u / u) (1 / t) t := by
  have hq := (S0_hasDerivAt γ ht).div (hasDerivAt_id t) ht.ne'
  convert hq using 1
  · rfl
  · unfold S0
    simp only [id_eq]
    field_simp [ht.ne']
    ring

theorem discrepancy_tail_identity {S A ψ : ℝ → ℝ} (γ : ℝ) {x R : ℝ}
    (hx : 0 < x) (hR : x ≤ R)
    (hS : ∀ t ∈ Set.Icc x R, HasDerivAt S (A t) t)
    (hcontact : ∀ t ∈ Set.Icc x R, t * A t - S t = ψ t)
    (hint : IntervalIntegrable (fun t => (ψ t - t) / t ^ 2) volume x R) :
    (S R - S0 γ R) / R - (S x - S0 γ x) / x =
      ∫ t in x..R, (ψ t - t) / t ^ 2 := by
  have hderiv : ∀ t ∈ Set.uIcc x R,
      HasDerivAt (fun u => (S u - S0 γ u) / u) ((ψ t - t) / t ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hR] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le hx ht.1
    have h1 := S_over_t_hasDerivAt ht_pos.ne' (hS t ht) (hcontact t ht)
    have h2 := S0_over_t_hasDerivAt γ ht_pos
    have hsub := h1.sub h2
    convert hsub using 1
    · funext u
      simp only [Pi.sub_apply]
      ring
    · field_simp [ht_pos.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]

theorem rh_forward_discrepancy_bound {S ψ : ℝ → ℝ} (γ : ℝ) {x C ε : ℝ}
    (hx : 1 ≤ x) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hC : 0 ≤ C)
    (hψ : ∀ t : ℝ, x ≤ t → |ψ t - t| ≤ C * t ^ ((1 / 2 : ℝ) + ε))
    (hint_int : ∀ R : ℝ, x ≤ R → IntervalIntegrable (fun t => (ψ t - t) / t ^ 2) volume x R)
    (htail : Filter.Tendsto (fun R : ℝ => ∫ t in x..R, (ψ t - t) / t ^ 2)
      Filter.atTop (nhds (-((S x - S0 γ x) / x)))) :
    |S x - S0 γ x| ≤ (C / (1 / 2 - ε)) * x ^ ((1 / 2 : ℝ) + ε) := by
  have hx_pos : 0 < x := by linarith
  have hα : 0 < 1 / 2 - ε := sub_pos.mpr hε1
  have hlim_rhs : Filter.Tendsto
      (fun R : ℝ => (C / (1 / 2 - ε)) * (x ^ (-(1 / 2 - ε)) - R ^ (-(1 / 2 - ε))))
      Filter.atTop (nhds ((C / (1 / 2 - ε)) * x ^ (-(1 / 2 - ε)))) := by
    have hR0 : Filter.Tendsto (fun R : ℝ => R ^ (-(1 / 2 - ε))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop hα
    simpa using (tendsto_const_nhds.sub hR0).const_mul (C / (1 / 2 - ε))
  have hbound_R : ∀ᶠ R : ℝ in Filter.atTop,
      |∫ t in x..R, (ψ t - t) / t ^ 2| ≤
        (C / (1 / 2 - ε)) * (x ^ (-(1 / 2 - ε)) - R ^ (-(1 / 2 - ε))) := by
    filter_upwards [Filter.eventually_ge_atTop x] with R hR
    have hint_g : IntervalIntegrable (fun t : ℝ => C * t ^ ((1 / 2 : ℝ) + ε - 2)) volume x R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hR]
      intro t ht
      exact (continuousAt_const.mul (ContinuousAt.rpow continuousAt_id continuousAt_const
        (Or.inl (lt_of_lt_of_le hx_pos ht.1).ne'))).continuousWithinAt
    have hint_f : IntervalIntegrable (fun t : ℝ => |(ψ t - t) / t ^ 2|) volume x R :=
      (hint_int R hR).abs
    have h_le : ∫ t in x..R, |(ψ t - t) / t ^ 2| ≤
        ∫ t in x..R, C * t ^ ((1 / 2 : ℝ) + ε - 2) := by
      refine intervalIntegral.integral_mono_on hR hint_f hint_g fun t ht => ?_
      have ht_pos : 0 < t := lt_of_lt_of_le hx_pos ht.1
      rw [abs_div, abs_of_pos (sq_pos_of_pos ht_pos)]
      have h1 : |ψ t - t| / t ^ 2 ≤ (C * t ^ ((1 / 2 : ℝ) + ε)) / t ^ 2 :=
        div_le_div_of_nonneg_right (hψ t ht.1) (sq_nonneg t)
      have h2 : (C * t ^ ((1 / 2 : ℝ) + ε)) / t ^ 2 = C * t ^ ((1 / 2 : ℝ) + ε - 2) := by
        rw [mul_div_assoc, ← Real.rpow_two t, ← Real.rpow_sub ht_pos]
      exact h2 ▸ h1
    have hcalc : ∫ t in x..R, C * t ^ ((1 / 2 : ℝ) + ε - 2) =
        (C / (1 / 2 - ε)) * (x ^ (-(1 / 2 - ε)) - R ^ (-(1 / 2 - ε))) := by
      have hexp : (1 / 2 : ℝ) + ε - 2 + 1 = -(1 / 2 - ε) := by ring
      have hne : (1 / 2 : ℝ) + ε - 2 ≠ -1 := by linarith
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨hne, Set.notMem_uIcc_of_lt (by linarith) (by linarith)⟩),
        hexp]
      field_simp [hα.ne']
      ring
    calc |∫ t in x..R, (ψ t - t) / t ^ 2|
        ≤ ∫ t in x..R, |(ψ t - t) / t ^ 2| :=
          intervalIntegral.abs_integral_le_integral_abs hR
      _ ≤ ∫ t in x..R, C * t ^ ((1 / 2 : ℝ) + ε - 2) := h_le
      _ = (C / (1 / 2 - ε)) * (x ^ (-(1 / 2 - ε)) - R ^ (-(1 / 2 - ε))) := hcalc
  have hlim_abs : Filter.Tendsto (fun R : ℝ => |∫ t in x..R, (ψ t - t) / t ^ 2|)
      Filter.atTop (nhds |(S x - S0 γ x) / x|) := by
    simpa [abs_neg] using htail.abs
  have hfin := le_of_tendsto_of_tendsto hlim_abs hlim_rhs hbound_R
  rw [abs_div, abs_of_pos hx_pos, div_le_iff₀ hx_pos] at hfin
  have hxpow : x ^ (-(1 / 2 - ε)) * x = x ^ ((1 / 2 : ℝ) + ε) := by
    calc x ^ (-(1 / 2 - ε)) * x
        = x ^ (-(1 / 2 - ε)) * x ^ (1 : ℝ) := by simp
      _ = x ^ (-(1 / 2 - ε) + 1) := (Real.rpow_add hx_pos _ 1).symm
      _ = x ^ ((1 / 2 : ℝ) + ε) := by congr 1; ring
  calc |S x - S0 γ x|
      ≤ (C / (1 / 2 - ε)) * x ^ (-(1 / 2 - ε)) * x := hfin
    _ = (C / (1 / 2 - ε)) * x ^ ((1 / 2 : ℝ) + ε) := by rw [mul_assoc, hxpow]

end Theorem4_TailIntegralAndRHTransfer

end InfoGeometry.Physics.MangoldtFenchelDuality

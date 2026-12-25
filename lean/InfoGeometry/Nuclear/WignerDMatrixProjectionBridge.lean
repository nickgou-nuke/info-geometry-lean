/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# Wigner D-Matrix Angular Momentum Projection Bridge (Erlangen 2.0)

This module formalizes the Erlangen 2.0 angular-momentum projection kernel on $SO(3)$
with normalized Euler Haar measure $d\mu(\alpha,\beta,\gamma) = \frac{1}{8\pi^2}\sin\beta\,d\alpha\,d\beta\,d\gamma$:

1. `rodriguesPoly` and `wignerJacobiPoly` on $t = \sin^2(\beta/2) \in [0, 1]$, proving
   the Rodrigues-Leibniz identity `wignerJacobiPoly_mul_weight`.
2. Non-vacuous $n$-fold `intervalIntegral` integration by parts and Beta integral on $[0, 1]$,
   proving exact $L^2([0, 1])$ orthogonality of `wignerDSmallT` and `wignerDSmall`.
3. `wignerDMatrix` and `wignerOrthogonalityIntegral` via Fourier `intervalIntegral` over
   $\alpha, \gamma \in [0, 2\pi]$ and $\beta \in [0, \pi]$ change-of-variables.
4. `BetaQuadratureRule` (with concrete witness `gaussLegendre2Rule : BetaQuadratureRule 3`),
   `wignerQuadratureSum`, and exact quadrature equivalence `wignerQuadratureSum_eq_integral`.
5. `wignerOrthogonality_same`, `wignerOrthogonality_diff_MK`, `wignerOrthogonality_diff_J`,
   and `projectionNormFactor_cancel`.
-/

open scoped BigOperators Nat Interval
open MeasureTheory

namespace InfoGeometry.Nuclear.WignerDMatrixProjectionBridge

/-! ### 1. Rodrigues and Wigner–Jacobi Polynomials on `[0, 1]` -/

/-- Rodrigues polynomial $R_{n,a,b}(t) = \frac{d^n}{dt^n}\bigl[t^{n+a}(1-t)^{n+b}\bigr]$. -/
noncomputable def rodriguesPoly (n a b : ℕ) : Polynomial ℝ :=
  (Polynomial.derivative^[n]) (Polynomial.X ^ (n + a) * (1 - Polynomial.X) ^ (n + b))

/-- Explicit Wigner–Jacobi polynomial $Q_{n,a,b}(t)$ from the Leibniz expansion:
$$Q_{n,a,b}(t) = \sum_{s=0}^n (-1)^s \binom{n}{s} \frac{(n+a)!(n+b)!}{(a+s)!(b+n-s)!} t^s (1-t)^{n-s}.$$ -/
noncomputable def wignerJacobiPoly (n a b : ℕ) : Polynomial ℝ :=
  ∑ s ∈ Finset.range (n + 1),
    Polynomial.C (((-1 : ℝ) ^ s) * ((n.choose s : ℝ) *
      (((n + a).factorial : ℝ) * ((n + b).factorial : ℝ) /
        (((a + s).factorial : ℝ) * ((b + (n - s)).factorial : ℝ))))) *
      Polynomial.X ^ s * (1 - Polynomial.X) ^ (n - s)

lemma natAbs_sub_add_natAbs_add (M K : ℤ) :
    (M - K).natAbs + (M + K).natAbs = 2 * max M.natAbs K.natAbs := by
  zify
  rcases abs_cases (M - K) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (M + K) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases M with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    rcases abs_cases K with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
    omega

private lemma iterate_derivative_one_sub_X_pow (m k : ℕ) :
    (Polynomial.derivative^[k]) ((1 - Polynomial.X : Polynomial ℝ) ^ m) =
      Polynomial.C (((-1 : ℝ) ^ k) * (m.descFactorial k : ℝ)) *
        (1 - Polynomial.X : Polynomial ℝ) ^ (m - k) := by
  have hcomp : ((1 - Polynomial.X : Polynomial ℝ) ^ m) =
      (Polynomial.X ^ m : Polynomial ℝ).comp (1 - Polynomial.X) := by
    simp [Polynomial.pow_comp]
  rw [hcomp, Polynomial.iterate_derivative_comp_one_sub_X,
    Polynomial.iterate_derivative_X_pow_eq_C_mul]
  simp [Polynomial.mul_comp, Polynomial.pow_comp, mul_assoc]

/-- Rodrigues–Leibniz identity: $t^a (1-t)^b Q_{n,a,b}(t) = R_{n,a,b}(t)$. -/
theorem wignerJacobiPoly_mul_weight (n a b : ℕ) :
    Polynomial.X ^ a * (1 - Polynomial.X) ^ b * wignerJacobiPoly n a b =
      rodriguesPoly n a b := by
  unfold rodriguesPoly wignerJacobiPoly
  rw [Polynomial.iterate_derivative_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hns_le : n - s ≤ n + a := by omega
  have hs_le : s ≤ n + b := by omega
  have hsub1 : (n + a) - (n - s) = a + s := by omega
  have hsub2 : (n + b) - s = b + (n - s) := by omega
  rw [Polynomial.iterate_derivative_X_pow_eq_C_mul, iterate_derivative_one_sub_X_pow,
    hsub1, hsub2]
  have hfac1 : ((a + s).factorial : ℝ) * ((n + a).descFactorial (n - s) : ℝ) =
      ((n + a).factorial : ℝ) := by
    exact_mod_cast (by simpa [hsub1] using Nat.factorial_mul_descFactorial hns_le)
  have hfac2 : ((b + (n - s)).factorial : ℝ) * ((n + b).descFactorial s : ℝ) =
      ((n + b).factorial : ℝ) := by
    exact_mod_cast (by simpa [hsub2] using Nat.factorial_mul_descFactorial hs_le)
  have hpos1 : ((a + s).factorial : ℝ) ≠ 0 := by positivity
  have hpos2 : ((b + (n - s)).factorial : ℝ) ≠ 0 := by positivity
  have hcoef :
      ((n + a).factorial : ℝ) * ((n + b).factorial : ℝ) /
          (((a + s).factorial : ℝ) * ((b + (n - s)).factorial : ℝ)) =
        ((n + a).descFactorial (n - s) : ℝ) * ((n + b).descFactorial s : ℝ) := by
    rw [← hfac1, ← hfac2]
    field_simp [hpos1, hpos2]
  rw [hcoef]
  have hpowX : (Polynomial.X : Polynomial ℝ) ^ (a + s) =
      Polynomial.X ^ a * Polynomial.X ^ s := by rw [pow_add]
  have hpow1X : (1 - Polynomial.X : Polynomial ℝ) ^ (b + (n - s)) =
      (1 - Polynomial.X) ^ b * (1 - Polynomial.X) ^ (n - s) := by rw [pow_add]
  rw [hpowX, hpow1X]
  simp only [nsmul_eq_mul, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg,
    Polynomial.C_1, ← Polynomial.C_eq_natCast]
  ring

theorem natDegree_wignerJacobiPoly_le (n a b : ℕ) :
    (wignerJacobiPoly n a b).natDegree ≤ n := by
  unfold wignerJacobiPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun s hs => ?_⟩
  have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have h1 : ((Polynomial.C (((-1 : ℝ) ^ s) * ((n.choose s : ℝ) *
      (((n + a).factorial : ℝ) * ((n + b).factorial : ℝ) /
        (((a + s).factorial : ℝ) * ((b + (n - s)).factorial : ℝ))))) *
      Polynomial.X ^ s) * (1 - Polynomial.X) ^ (n - s)).natDegree ≤
      ((Polynomial.C (((-1 : ℝ) ^ s) * ((n.choose s : ℝ) *
        (((n + a).factorial : ℝ) * ((n + b).factorial : ℝ) /
          (((a + s).factorial : ℝ) * ((b + (n - s)).factorial : ℝ))))) *
        Polynomial.X ^ s).natDegree) + ((1 - Polynomial.X : Polynomial ℝ) ^ (n - s)).natDegree :=
    Polynomial.natDegree_mul_le
  have h2 : (Polynomial.C (((-1 : ℝ) ^ s) * ((n.choose s : ℝ) *
      (((n + a).factorial : ℝ) * ((n + b).factorial : ℝ) /
        (((a + s).factorial : ℝ) * ((b + (n - s)).factorial : ℝ))))) *
      Polynomial.X ^ s).natDegree ≤ s :=
    (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le s)
  have h3 : ((1 - Polynomial.X : Polynomial ℝ) ^ (n - s)).natDegree ≤ n - s := by
    refine (Polynomial.natDegree_pow_le).trans ?_
    have h1x : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
      simp [sub_eq_add_neg]
    simpa using Nat.mul_le_mul_left (n - s) h1x
  dsimp only [Function.comp_apply]
  omega

private lemma natDegree_one_sub_X_pow (k : ℕ) :
    ((1 - Polynomial.X : Polynomial ℝ) ^ k).natDegree = k := by
  have h : (1 - Polynomial.X : Polynomial ℝ) ^ k =
      Polynomial.C ((-1 : ℝ) ^ k) * (Polynomial.X - Polynomial.C 1) ^ k := by
    rw [show (1 - Polynomial.X : Polynomial ℝ) = -(Polynomial.X - Polynomial.C 1) by simp [sub_eq_add_neg],
      neg_pow, ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow]
  have hne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hmonic : (Polynomial.X - Polynomial.C 1 : Polynomial ℝ).Monic := Polynomial.monic_X_sub_C 1
  rw [h, Polynomial.natDegree_C_mul hne, hmonic.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

private lemma coeff_one_sub_X_pow_self (k : ℕ) :
    ((1 - Polynomial.X : Polynomial ℝ) ^ k).coeff k = (-1 : ℝ) ^ k := by
  have h : (1 - Polynomial.X : Polynomial ℝ) ^ k =
      Polynomial.C ((-1 : ℝ) ^ k) * (Polynomial.X - Polynomial.C 1) ^ k := by
    rw [show (1 - Polynomial.X : Polynomial ℝ) = -(Polynomial.X - Polynomial.C 1) by simp [sub_eq_add_neg],
      neg_pow, ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow]
  have hmonic : (Polynomial.X - Polynomial.C 1 : Polynomial ℝ).Monic := Polynomial.monic_X_sub_C 1
  have hdeg : ((Polynomial.X - Polynomial.C 1 : Polynomial ℝ) ^ k).natDegree = k := by
    rw [hmonic.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hlead : ((Polynomial.X - Polynomial.C 1 : Polynomial ℝ) ^ k).coeff k = 1 := by
    convert (hmonic.pow k).coeff_natDegree
    exact hdeg.symm
  rw [h, Polynomial.coeff_C_mul, hlead, mul_one]

private lemma coeff_X_pow_mul_one_sub_X_pow (p q : ℕ) :
    ((Polynomial.X : Polynomial ℝ) ^ p * (1 - Polynomial.X) ^ q).coeff (p + q) = (-1 : ℝ) ^ q := by
  rw [Polynomial.coeff_X_pow_mul']
  simp only [Nat.le_add_right p q, ↓reduceIte, Nat.add_sub_cancel_left]
  exact coeff_one_sub_X_pow_self q

private lemma natDegree_X_pow_mul_one_sub_X_pow_le (p q : ℕ) :
    ((Polynomial.X : Polynomial ℝ) ^ p * (1 - Polynomial.X) ^ q).natDegree ≤ p + q := by
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_X_pow, natDegree_one_sub_X_pow]

private lemma coeff_iterate_derivative (P : Polynomial ℝ) (k m : ℕ) :
    ((Polynomial.derivative^[k]) P).coeff m =
      ((m + k).descFactorial k : ℝ) * P.coeff (m + k) := by
  induction k generalizing P m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, Polynomial.coeff_derivative]
    have hdesc : (m + (k + 1)).descFactorial (k + 1) =
        (m + k + 1) * (m + k).descFactorial k := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        Nat.succ_descFactorial_succ (m + k) k
    rw [hdesc]
    push_cast
    simp [Nat.add_assoc]
    ring

private lemma coeff_mul_of_natDegree_le {A B : Polynomial ℝ} {dA dB : ℕ}
    (hA : A.natDegree ≤ dA) (hB : B.natDegree ≤ dB) :
    (A * B).coeff (dA + dB) = A.coeff dA * B.coeff dB := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (dA, dB)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    rcases lt_trichotomy x.1 dA with h1 | h1 | h1
    · have h2 : dB < x.2 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB h2), mul_zero]
    · have : x.2 = dB := by omega
      exact absurd (Prod.ext h1 this) hne
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA h1), zero_mul]
  · intro hmem
    exfalso
    exact hmem (Finset.mem_antidiagonal.mpr rfl)

theorem coeff_wignerJacobiPoly_top (n a b : ℕ) :
    (wignerJacobiPoly n a b).coeff n =
      (-1 : ℝ) ^ n * ((2 * n + a + b).descFactorial n : ℝ) := by
  have hmul := congrArg (fun P : Polynomial ℝ => P.coeff (a + b + n))
    (wignerJacobiPoly_mul_weight n a b)
  have hA : ((Polynomial.X : Polynomial ℝ) ^ a * (1 - Polynomial.X) ^ b).natDegree ≤ a + b :=
    natDegree_X_pow_mul_one_sub_X_pow_le a b
  have hB : (wignerJacobiPoly n a b).natDegree ≤ n := natDegree_wignerJacobiPoly_le n a b
  rw [coeff_mul_of_natDegree_le hA hB, coeff_X_pow_mul_one_sub_X_pow] at hmul
  have hrod : (rodriguesPoly n a b).coeff (a + b + n) =
      ((2 * n + a + b).descFactorial n : ℝ) * (-1 : ℝ) ^ (n + b) := by
    unfold rodriguesPoly
    rw [coeff_iterate_derivative]
    have hidx : a + b + n + n = (n + a) + (n + b) := by omega
    rw [hidx, coeff_X_pow_mul_one_sub_X_pow]
    have hidx2 : (n + a) + (n + b) = 2 * n + a + b := by omega
    rw [hidx2]
  rw [hrod] at hmul
  have hsign : (-1 : ℝ) ^ b * (-1 : ℝ) ^ b = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hcalc := congrArg (fun x => (-1 : ℝ) ^ b * x) hmul
  rw [← mul_assoc, hsign, one_mul] at hcalc
  rw [hcalc, pow_add]
  calc
    (-1 : ℝ) ^ b * (↑((2 * n + a + b).descFactorial n) * ((-1) ^ n * (-1) ^ b)) =
        ((-1) ^ b * (-1) ^ b) * (-1) ^ n * ↑((2 * n + a + b).descFactorial n) := by ring
    _ = (-1) ^ n * ↑((2 * n + a + b).descFactorial n) := by rw [hsign, one_mul]

private lemma iterate_derivative_eq_C_factorial_mul_coeff
    {P : Polynomial ℝ} {n : ℕ} (hdeg : P.natDegree ≤ n) :
    (Polynomial.derivative^[n]) P = Polynomial.C ((n.factorial : ℝ) * P.coeff n) := by
  ext m
  rw [coeff_iterate_derivative]
  by_cases hm : m = 0
  · subst hm
    simp [Nat.descFactorial_self]
  · have hlt : P.natDegree < m + n := lt_of_le_of_lt hdeg (by omega)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero, Polynomial.coeff_C_of_ne_zero hm]

/-! ### 2. Beta Integral and `n`-fold Integration by Parts on `[0, 1]` -/

theorem beta_integral_nat (p q : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ p * (1 - t) ^ q =
      ((p.factorial * q.factorial : ℕ) : ℝ) / (((p + q + 1).factorial : ℕ) : ℝ) := by
  induction q generalizing p with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, mul_one, Nat.add_zero]
    rw [integral_pow]
    have hfac : (((p + 1).factorial : ℕ) : ℝ) = ((p + 1 : ℕ) : ℝ) * (p.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ p
    have hp1 : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpf : (p.factorial : ℝ) ≠ 0 := by positivity
    push_cast at hfac hp1 ⊢
    rw [hfac]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero p), sub_zero]
    field_simp [hp1, hpf]
  | succ q ih =>
    let u : ℝ → ℝ := fun t => (1 - t) ^ (q + 1)
    let u' : ℝ → ℝ := fun t => -(((q + 1 : ℕ) : ℝ) * (1 - t) ^ q)
    let v : ℝ → ℝ := fun t => t ^ (p + 1) / ((p + 1 : ℕ) : ℝ)
    let v' : ℝ → ℝ := fun t => t ^ p
    have hu : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivAt u (u' x) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
      have h2 := h1.pow (q + 1)
      convert h2 using 1
      dsimp [u']
      push_cast
      ring
    have hv : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivAt v (v' x) x := by
      intro x _
      have h1 := (hasDerivAt_pow (p + 1) x).div_const ((p + 1 : ℕ) : ℝ)
      convert h1 using 1
      dsimp [v']
      have hp1 : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hp1]
    have hu' : IntervalIntegrable u' volume 0 1 := by
      have hc : Continuous u' := by fun_prop
      exact hc.intervalIntegrable 0 1
    have hv' : IntervalIntegrable v' volume 0 1 := by
      have hc : Continuous v' := by fun_prop
      exact hc.intervalIntegrable 0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have huv1 : u 1 * v 1 = 0 := by
      dsimp [u, v]
      simp [zero_pow (Nat.succ_ne_zero q)]
    have huv0 : u 0 * v 0 = 0 := by
      dsimp [u, v]
      simp [zero_pow (Nat.succ_ne_zero p)]
    have hcomm : (∫ t in (0 : ℝ)..1, t ^ p * (1 - t) ^ (q + 1)) =
        ∫ t in (0 : ℝ)..1, u t * v' t := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp [u, v']
      ring
    rw [hcomm, hibp, huv1, huv0, sub_zero, zero_sub]
    have hrewrite : (∫ t in (0 : ℝ)..1, u' t * v t) =
        -((((q + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) *
          ∫ t in (0 : ℝ)..1, t ^ (p + 1) * (1 - t) ^ q) := by
      have hfun : (fun t => u' t * v t) =
          fun t => -((((q + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) * (t ^ (p + 1) * (1 - t) ^ q)) := by
        ext t
        dsimp [u', v]
        ring
      rw [hfun, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    rw [hrewrite, neg_neg, ih (p + 1)]
    have hf1 : (((p + 1).factorial : ℕ) : ℝ) = ((p + 1 : ℕ) : ℝ) * (p.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ p
    have hf2 : (((q + 1).factorial : ℕ) : ℝ) = ((q + 1 : ℕ) : ℝ) * (q.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ q
    have hsum_eq : p + 1 + q + 1 = p + (q + 1) + 1 := by omega
    rw [hsum_eq]
    have hp1 : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hden : (((p + (q + 1) + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hf1 hf2 hp1 ⊢
    rw [hf1, hf2]
    field_simp [hp1, hden]

private lemma rodrigues_ibp_aux (n a b : ℕ) :
    ∀ k ≤ n, ∀ P : Polynomial ℝ,
      ∫ t in (0 : ℝ)..1,
        ((Polynomial.derivative^[k])
          (Polynomial.X ^ (n + a) * (1 - Polynomial.X : Polynomial ℝ) ^ (n + b))).eval t *
          P.eval t =
        (-1 : ℝ) ^ k *
          ∫ t in (0 : ℝ)..1,
            (Polynomial.X ^ (n + a) * (1 - Polynomial.X : Polynomial ℝ) ^ (n + b)).eval t *
              ((Polynomial.derivative^[k]) P).eval t := by
  intro k hk
  induction k with
  | zero =>
    intro P
    simp
  | succ k ih =>
    intro P
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    have hk_le : k ≤ n := hk_lt.le
    let F : Polynomial ℝ := Polynomial.X ^ (n + a) * (1 - Polynomial.X : Polynomial ℝ) ^ (n + b)
    let Fk : Polynomial ℝ := (Polynomial.derivative^[k]) F
    have hdvd0 : Polynomial.X ^ (n + a - k) ∣ Fk :=
      Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd k (dvd_mul_right _ _)
    have hdvd1 : (1 - Polynomial.X) ^ (n + b - k) ∣ Fk :=
      Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd k (dvd_mul_left _ _)
    have hFk0 : Fk.eval 0 = 0 := by
      rcases hdvd0 with ⟨r, hr⟩
      rw [hr, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (by omega), zero_mul]
    have hFk1 : Fk.eval 1 = 0 := by
      rcases hdvd1 with ⟨r, hr⟩
      rw [hr, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X, sub_self, zero_pow (by omega), zero_mul]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 1)
      (u := fun t => P.eval t) (u' := fun t => P.derivative.eval t)
      (v := fun t => Fk.eval t) (v' := fun t => Fk.derivative.eval t)
      (fun x _ => P.hasDerivAt x)
      (fun x _ => Fk.hasDerivAt x)
      (P.derivative.continuous.intervalIntegrable 0 1)
      (Fk.derivative.continuous.intervalIntegrable 0 1)
    have hleft :
        (∫ t in (0 : ℝ)..1,
          ((Polynomial.derivative^[k + 1]) F).eval t * P.eval t) =
          ∫ t in (0 : ℝ)..1, P.eval t * Fk.derivative.eval t := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [Function.iterate_succ_apply', mul_comm]
    rw [hleft, hibp, hFk1, hFk0, mul_zero, mul_zero, sub_zero, zero_sub]
    have hright :
        (∫ t in (0 : ℝ)..1, P.derivative.eval t * Fk.eval t) =
          ∫ t in (0 : ℝ)..1, Fk.eval t * P.derivative.eval t := by
      refine intervalIntegral.integral_congr fun t _ => mul_comm _ _
    rw [hright, ih hk_le P.derivative]
    have hcomm :
        (∫ t in (0 : ℝ)..1, F.eval t * ((Polynomial.derivative^[k]) P.derivative).eval t) =
          ∫ t in (0 : ℝ)..1, F.eval t * ((Polynomial.derivative^[k + 1]) P).eval t := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [← Function.iterate_succ_apply]
    rw [hcomm, pow_succ]
    ring

theorem rodrigues_integral_mul_poly (n a b : ℕ) (P : Polynomial ℝ) :
    ∫ t in (0 : ℝ)..1, (rodriguesPoly n a b).eval t * P.eval t =
      (-1 : ℝ) ^ n *
        ∫ t in (0 : ℝ)..1,
          t ^ (n + a) * (1 - t) ^ (n + b) * ((Polynomial.derivative^[n]) P).eval t := by
  unfold rodriguesPoly
  rw [rodrigues_ibp_aux n a b n (le_refl n) P]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X]

theorem rodrigues_integral_of_natDegree_lt {n a b : ℕ} {P : Polynomial ℝ}
    (hdeg : P.natDegree < n) :
    ∫ t in (0 : ℝ)..1, (rodriguesPoly n a b).eval t * P.eval t = 0 := by
  rw [rodrigues_integral_mul_poly]
  have hzero : (Polynomial.derivative^[n]) P = 0 := by
    apply Polynomial.iterate_derivative_eq_zero_of_degree_lt
    by_cases hPz : P = 0
    · rw [hPz, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe n
    · rw [Polynomial.degree_eq_natDegree hPz]
      exact_mod_cast hdeg
  simp [hzero]

theorem rodrigues_integral_wignerJacobi_self (n a b : ℕ) :
    ∫ t in (0 : ℝ)..1, (rodriguesPoly n a b).eval t * (wignerJacobiPoly n a b).eval t =
      ((n.factorial * (n + a).factorial * (n + b).factorial : ℕ) : ℝ) /
        (((n + a + b).factorial : ℝ) * ((2 * n + a + b + 1 : ℕ) : ℝ)) := by
  rw [rodrigues_integral_mul_poly]
  have hder : (Polynomial.derivative^[n]) (wignerJacobiPoly n a b) =
      Polynomial.C ((n.factorial : ℝ) * (wignerJacobiPoly n a b).coeff n) :=
    iterate_derivative_eq_C_factorial_mul_coeff (natDegree_wignerJacobiPoly_le n a b)
  rw [hder, coeff_wignerJacobiPoly_top]
  simp only [Polynomial.eval_C, intervalIntegral.integral_mul_const]
  rw [beta_integral_nat (n + a) (n + b)]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hsub : (n + a + b).factorial * (2 * n + a + b).descFactorial n =
      (2 * n + a + b).factorial := by
    have hle : n ≤ 2 * n + a + b := by omega
    simpa [show (2 * n + a + b) - n = n + a + b by omega] using
      Nat.factorial_mul_descFactorial hle
  have hsubR : ((n + a + b).factorial : ℝ) * ((2 * n + a + b).descFactorial n : ℝ) =
      ((2 * n + a + b).factorial : ℝ) := by exact_mod_cast hsub
  have hsucc : ((n + a) + (n + b) + 1).factorial =
      (2 * n + a + b + 1) * (2 * n + a + b).factorial := by
    rw [show (n + a) + (n + b) + 1 = (2 * n + a + b) + 1 by omega]
    exact Nat.factorial_succ (2 * n + a + b)
  have hsuccR : (((n + a + (n + b) + 1).factorial : ℕ) : ℝ) =
      ((2 * n + a + b + 1 : ℕ) : ℝ) * ((2 * n + a + b).factorial : ℝ) := by
    exact_mod_cast hsucc
  have h1 : ((n + a + b).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((2 * n + a + b).factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((2 * n + a + b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hdesc_eq : ((2 * n + a + b).descFactorial n : ℝ) =
      ((2 * n + a + b).factorial : ℝ) / ((n + a + b).factorial : ℝ) := by
    rw [← hsubR]
    field_simp [h1]
  push_cast at hsuccR h3 ⊢
  rw [hsuccR, hdesc_eq]
  field_simp [h1, h2, h3]
  calc
    ((-1 : ℝ) ^ n) ^ 2 = (-1 : ℝ) ^ n * (-1 : ℝ) ^ n := by ring
    _ = 1 := hsign

/-! ### 3. Wigner Small-`d`, Full `D`-Matrix, and Orthogonality Integral -/

/-- Wigner small-$d$ function parameterized by $t = \sin^2(\beta/2) \in [0, 1]$:
$$wignerDSmallT\ J\ M\ K\ t = c_{n,a,b}\sqrt{t^a (1-t)^b}\,Q_{n,a,b}(t)$$
for $|M| \le J, |K| \le J$ with $a = |M-K|, b = |M+K|, n = J - \max(|M|,|K|)$,
and $0$ otherwise. -/
noncomputable def wignerDSmallT (J : ℕ) (M K : ℤ) (t : ℝ) : ℝ :=
  if _h : |M| ≤ (J : ℤ) ∧ |K| ≤ (J : ℤ) then
    let a : ℕ := (M - K).natAbs
    let b : ℕ := (M + K).natAbs
    let n : ℕ := J - max M.natAbs K.natAbs
    let c : ℝ :=
      Real.sqrt (((n + a + b).factorial : ℝ) /
        ((n.factorial * (n + a).factorial * (n + b).factorial : ℕ) : ℝ))
    c * Real.sqrt (t ^ a * (1 - t) ^ b) * (wignerJacobiPoly n a b).eval t
  else 0

/-- Wigner small-$d$ function $d^J_{MK}(\beta) = wignerDSmallT\ J\ M\ K\ (\sin^2(\beta/2))$. -/
noncomputable def wignerDSmall (J : ℕ) (M K : ℤ) (β : ℝ) : ℝ :=
  wignerDSmallT J M K (Real.sin (β / 2) ^ 2)

/-- Full Wigner $D$-matrix element $D^J_{MK}(\alpha, \beta, \gamma) = e^{-i M \alpha} d^J_{MK}(\beta) e^{-i K \gamma}$. -/
noncomputable def wignerDMatrix (J : ℕ) (M K : ℤ) (α β γ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((M : ℝ) : ℂ) * (α : ℂ)) *
    (wignerDSmall J M K β : ℂ) *
    Complex.exp (-Complex.I * ((K : ℝ) : ℂ) * (γ : ℂ))

theorem wignerDMatrix_mul_star (J J' : ℕ) (M K M' K' : ℤ) (α β γ : ℝ) :
    wignerDMatrix J M K α β γ * star (wignerDMatrix J' M' K' α β γ) =
      Complex.exp (Complex.I * (((M' - M : ℤ) : ℝ) : ℂ) * (α : ℂ)) *
      Complex.exp (Complex.I * (((K' - K : ℤ) : ℝ) : ℂ) * (γ : ℂ)) *
      ((wignerDSmall J' M' K' β * wignerDSmall J M K β : ℝ) : ℂ) := by
  unfold wignerDMatrix
  have hstar : star (Complex.exp (-Complex.I * ((M' : ℝ) : ℂ) * (α : ℂ)) *
      (wignerDSmall J' M' K' β : ℂ) *
      Complex.exp (-Complex.I * ((K' : ℝ) : ℂ) * (γ : ℂ))) =
      Complex.exp (Complex.I * ((M' : ℝ) : ℂ) * (α : ℂ)) *
      (wignerDSmall J' M' K' β : ℂ) *
      Complex.exp (Complex.I * ((K' : ℝ) : ℂ) * (γ : ℂ)) := by
    simp only [star_mul, Complex.star_def, ← Complex.exp_conj, Complex.conj_ofReal,
      map_mul, map_neg, Complex.conj_I, neg_neg]
    ring
  rw [hstar]
  have hα : Complex.exp (-Complex.I * ((M : ℝ) : ℂ) * (α : ℂ)) *
      Complex.exp (Complex.I * ((M' : ℝ) : ℂ) * (α : ℂ)) =
      Complex.exp (Complex.I * (((M' - M : ℤ) : ℝ) : ℂ) * (α : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hγ : Complex.exp (-Complex.I * ((K : ℝ) : ℂ) * (γ : ℂ)) *
      Complex.exp (Complex.I * ((K' : ℝ) : ℂ) * (γ : ℂ)) =
      Complex.exp (Complex.I * (((K' - K : ℤ) : ℝ) : ℂ) * (γ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    Complex.exp (-Complex.I * ((M : ℝ) : ℂ) * (α : ℂ)) * (wignerDSmall J M K β : ℂ) *
        Complex.exp (-Complex.I * ((K : ℝ) : ℂ) * (γ : ℂ)) *
        (Complex.exp (Complex.I * ((M' : ℝ) : ℂ) * (α : ℂ)) * (wignerDSmall J' M' K' β : ℂ) *
          Complex.exp (Complex.I * ((K' : ℝ) : ℂ) * (γ : ℂ))) =
      (Complex.exp (-Complex.I * ((M : ℝ) : ℂ) * (α : ℂ)) *
        Complex.exp (Complex.I * ((M' : ℝ) : ℂ) * (α : ℂ))) *
      (Complex.exp (-Complex.I * ((K : ℝ) : ℂ) * (γ : ℂ)) *
        Complex.exp (Complex.I * ((K' : ℝ) : ℂ) * (γ : ℂ))) *
      ((wignerDSmall J' M' K' β : ℂ) * (wignerDSmall J M K β : ℂ)) := by ring
    _ = Complex.exp (Complex.I * (((M' - M : ℤ) : ℝ) : ℂ) * (α : ℂ)) *
        Complex.exp (Complex.I * (((K' - K : ℤ) : ℝ) : ℂ) * (γ : ℂ)) *
        ((wignerDSmall J' M' K' β * wignerDSmall J M K β : ℝ) : ℂ) := by
      rw [hα, hγ, Complex.ofReal_mul]

/-- Normalized $SO(3)$ Haar orthogonality integral of Wigner $D$-matrices:
$$\int_{SO(3)} D^J_{MK}(\Omega)\,\overline{D^{J'}_{M'K'}(\Omega)}\,d\mu(\Omega).$$ -/
noncomputable def wignerOrthogonalityIntegral (J J' : ℕ) (M K M' K' : ℤ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    (∫ α in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (((M' - M : ℤ) : ℝ) : ℂ) * (α : ℂ))) *
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    (∫ γ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (((K' - K : ℤ) : ℝ) : ℂ) * (γ : ℂ))) *
  (((1 / 2 : ℝ) * ∫ β in (0 : ℝ)..Real.pi,
    wignerDSmall J' M' K' β * wignerDSmall J M K β * Real.sin β : ℝ) : ℂ)

lemma continuous_wignerDSmallT (J : ℕ) (M K : ℤ) : Continuous (wignerDSmallT J M K) := by
  unfold wignerDSmallT
  split_ifs
  · fun_prop
  · exact continuous_const

theorem beta_integral_eq_t_integral (J J' : ℕ) (M K M' K' : ℤ) :
    ((1 / 2 : ℝ) * ∫ β in (0 : ℝ)..Real.pi,
      wignerDSmall J' M' K' β * wignerDSmall J M K β * Real.sin β) =
      ∫ t in (0 : ℝ)..1, wignerDSmallT J' M' K' t * wignerDSmallT J M K t := by
  let f : ℝ → ℝ := fun β => Real.sin (β / 2) ^ 2
  let f' : ℝ → ℝ := fun β => (1 / 2 : ℝ) * Real.sin β
  have hf : ∀ β ∈ [[(0 : ℝ), Real.pi]], HasDerivAt f (f' β) β := by
    intro β _
    have hdiv : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) β :=
      (hasDerivAt_id β).div_const 2
    have h2sin : Real.sin β = 2 * Real.sin (β / 2) * Real.cos (β / 2) := by
      simpa [mul_div_cancel₀ β (two_ne_zero)] using Real.sin_two_mul (β / 2)
    have hsq := ((Real.hasDerivAt_sin (β / 2)).comp β hdiv).pow 2
    have heq : (↑(2 : ℕ) : ℝ) * (Real.sin ∘ fun x => x / 2) β ^ (2 - 1) *
        (Real.cos (β / 2) * (1 / 2)) = f' β := by
      dsimp [f']
      rw [h2sin]
      ring
    rw [heq] at hsq
    exact hsq
  have hf' : ContinuousOn f' [[(0 : ℝ), Real.pi]] := by
    fun_prop
  have hg : Continuous (fun t : ℝ => wignerDSmallT J' M' K' t * wignerDSmallT J M K t) :=
    (continuous_wignerDSmallT J' M' K').mul (continuous_wignerDSmallT J M K)
  have hcomp := intervalIntegral.integral_deriv_smul_comp hf hf' hg
  have hf0 : f 0 = 0 := by simp [f]
  have hfpi : f Real.pi = 1 := by simp [f]
  rw [hf0, hfpi] at hcomp
  rw [← hcomp, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun β _ => ?_
  dsimp [f', f, wignerDSmall]
  ring

private lemma fourier_integral_eq_ite (k : ℤ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((k : ℝ) : ℂ) * (x : ℂ))) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, ↓reduceIte]
    norm_cast
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    field_simp [hpi]
  · simp only [hk, ↓reduceIte]
    have hc : Complex.I * ((k : ℝ) : ℂ) ≠ 0 := by
      refine mul_ne_zero Complex.I_ne_zero ?_
      exact_mod_cast hk
    have hint :
        (∫ x in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((k : ℝ) : ℂ) * (x : ℂ))) =
          (Complex.exp (Complex.I * ((k : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((k : ℝ) : ℂ) * ((0 : ℝ) : ℂ))) /
            (Complex.I * ((k : ℝ) : ℂ)) := by
      simpa [mul_assoc] using
        (integral_exp_mul_complex (a := (0 : ℝ)) (b := 2 * Real.pi) hc)
    have hexp : Complex.exp (Complex.I * ((k : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : Complex.I * ((k : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hint, hexp]
    simp

private lemma wignerDSmallT_mul_eq_poly_on_Icc
    (J J' : ℕ) (M K : ℤ)
    (hJ : |M| ≤ (J : ℤ) ∧ |K| ≤ (J : ℤ))
    (hJ' : |M| ≤ (J' : ℤ) ∧ |K| ≤ (J' : ℤ))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let a := (M - K).natAbs
    let b := (M + K).natAbs
    let n := J - max M.natAbs K.natAbs
    let n' := J' - max M.natAbs K.natAbs
    let c := Real.sqrt (((n + a + b).factorial : ℝ) /
      ((n.factorial * (n + a).factorial * (n + b).factorial : ℕ) : ℝ))
    let c' := Real.sqrt (((n' + a + b).factorial : ℝ) /
      ((n'.factorial * (n' + a).factorial * (n' + b).factorial : ℕ) : ℝ))
    wignerDSmallT J' M K t * wignerDSmallT J M K t =
      (c' * c) * ((rodriguesPoly n' a b).eval t * (wignerJacobiPoly n a b).eval t) := by
  intro a b n n' c c'
  unfold wignerDSmallT
  simp only [hJ', hJ]
  have hnonneg : 0 ≤ t ^ a * (1 - t) ^ b := by
    exact mul_nonneg (pow_nonneg ht.1 a) (pow_nonneg (sub_nonneg.mpr ht.2) b)
  have hsq : Real.sqrt (t ^ a * (1 - t) ^ b) * Real.sqrt (t ^ a * (1 - t) ^ b) =
      t ^ a * (1 - t) ^ b :=
    Real.mul_self_sqrt hnonneg
  have hrod := congrArg (fun P : Polynomial ℝ => P.eval t) (wignerJacobiPoly_mul_weight n' a b)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X] at hrod
  calc
    (c' * Real.sqrt (t ^ a * (1 - t) ^ b) * (wignerJacobiPoly n' a b).eval t) *
        (c * Real.sqrt (t ^ a * (1 - t) ^ b) * (wignerJacobiPoly n a b).eval t) =
      (c' * c) *
        (((Real.sqrt (t ^ a * (1 - t) ^ b) * Real.sqrt (t ^ a * (1 - t) ^ b)) *
          (wignerJacobiPoly n' a b).eval t) *
          (wignerJacobiPoly n a b).eval t) := by ring
    _ = (c' * c) *
        (((t ^ a * (1 - t) ^ b) * (wignerJacobiPoly n' a b).eval t) *
          (wignerJacobiPoly n a b).eval t) := by rw [hsq]
    _ = (c' * c) * ((rodriguesPoly n' a b).eval t * (wignerJacobiPoly n a b).eval t) := by
      rw [hrod]

theorem wignerDSmallT_integral_same (J : ℕ) (M K : ℤ)
    (hM : |M| ≤ (J : ℤ)) (hK : |K| ≤ (J : ℤ)) :
    ∫ t in (0 : ℝ)..1, wignerDSmallT J M K t * wignerDSmallT J M K t =
      1 / (2 * (J : ℝ) + 1) := by
  have hJ : |M| ≤ (J : ℤ) ∧ |K| ≤ (J : ℤ) := ⟨hM, hK⟩
  let a := (M - K).natAbs
  let b := (M + K).natAbs
  let n := J - max M.natAbs K.natAbs
  let c := Real.sqrt (((n + a + b).factorial : ℝ) /
    ((n.factorial * (n + a).factorial * (n + b).factorial : ℕ) : ℝ))
  have hcongr :
      (∫ t in (0 : ℝ)..1, wignerDSmallT J M K t * wignerDSmallT J M K t) =
        ∫ t in (0 : ℝ)..1,
          (c * c) * ((rodriguesPoly n a b).eval t * (wignerJacobiPoly n a b).eval t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    exact wignerDSmallT_mul_eq_poly_on_Icc J J M K hJ hJ ht
  rw [hcongr, intervalIntegral.integral_const_mul, rodrigues_integral_wignerJacobi_self]
  have hcsq : c * c = ((n + a + b).factorial : ℝ) /
      ((n.factorial * (n + a).factorial * (n + b).factorial : ℕ) : ℝ) := by
    dsimp [c]
    exact Real.mul_self_sqrt (by positivity)
  rw [hcsq]
  have hmax : max M.natAbs K.natAbs ≤ J := by
    zify
    rcases abs_cases M with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases K with ⟨_, _⟩ | ⟨_, _⟩ <;>
      omega
  have h2J : 2 * n + a + b = 2 * J := by
    have hab := natAbs_sub_add_natAbs_add M K
    dsimp [n, a, b]
    omega
  have h1 : ((n + a + b).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((n.factorial * (n + a).factorial * (n + b).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have h3 : ((2 * n + a + b + 1 : ℕ) : ℝ) = 2 * (J : ℝ) + 1 := by
    rw [h2J]
    push_cast
    ring
  rw [h3]
  push_cast
  field_simp [h1, h2]

theorem wignerDSmallT_integral_diff_J (J J' : ℕ) (M K : ℤ) (hne : J ≠ J') :
    ∫ t in (0 : ℝ)..1, wignerDSmallT J' M K t * wignerDSmallT J M K t = 0 := by
  by_cases hJ : |M| ≤ (J : ℤ) ∧ |K| ≤ (J : ℤ)
  · by_cases hJ' : |M| ≤ (J' : ℤ) ∧ |K| ≤ (J' : ℤ)
    · let a := (M - K).natAbs
      let b := (M + K).natAbs
      let n := J - max M.natAbs K.natAbs
      let n' := J' - max M.natAbs K.natAbs
      have hmax : max M.natAbs K.natAbs ≤ J := by
        zify
        rcases abs_cases M with ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases abs_cases K with ⟨_, _⟩ | ⟨_, _⟩ <;>
          omega
      have hmax' : max M.natAbs K.natAbs ≤ J' := by
        zify
        rcases abs_cases M with ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases abs_cases K with ⟨_, _⟩ | ⟨_, _⟩ <;>
          omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hn_lt : n < n' := by dsimp [n, n']; omega
        let c := Real.sqrt (((n + a + b).factorial : ℝ) /
          ((n.factorial * (n + a).factorial * (n + b).factorial : ℕ) : ℝ))
        let c' := Real.sqrt (((n' + a + b).factorial : ℝ) /
          ((n'.factorial * (n' + a).factorial * (n' + b).factorial : ℕ) : ℝ))
        have hcongr :
            (∫ t in (0 : ℝ)..1, wignerDSmallT J' M K t * wignerDSmallT J M K t) =
              ∫ t in (0 : ℝ)..1,
                (c' * c) * ((rodriguesPoly n' a b).eval t * (wignerJacobiPoly n a b).eval t) := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
          exact wignerDSmallT_mul_eq_poly_on_Icc J J' M K hJ hJ' ht
        rw [hcongr, intervalIntegral.integral_const_mul,
          rodrigues_integral_of_natDegree_lt
            (lt_of_le_of_lt (natDegree_wignerJacobiPoly_le n a b) hn_lt),
          mul_zero]
      · have hn'_lt : n' < n := by dsimp [n, n']; omega
        let c := Real.sqrt (((n + a + b).factorial : ℝ) /
          ((n.factorial * (n + a).factorial * (n + b).factorial : ℕ) : ℝ))
        let c' := Real.sqrt (((n' + a + b).factorial : ℝ) /
          ((n'.factorial * (n' + a).factorial * (n' + b).factorial : ℕ) : ℝ))
        have hcongr :
            (∫ t in (0 : ℝ)..1, wignerDSmallT J' M K t * wignerDSmallT J M K t) =
              ∫ t in (0 : ℝ)..1,
                (c * c') * ((rodriguesPoly n a b).eval t * (wignerJacobiPoly n' a b).eval t) := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
          rw [mul_comm (wignerDSmallT J' M K t)]
          exact wignerDSmallT_mul_eq_poly_on_Icc J' J M K hJ' hJ ht
        rw [hcongr, intervalIntegral.integral_const_mul,
          rodrigues_integral_of_natDegree_lt
            (lt_of_le_of_lt (natDegree_wignerJacobiPoly_le n' a b) hn'_lt),
          mul_zero]
    · have hzero : (fun t => wignerDSmallT J' M K t * wignerDSmallT J M K t) = fun _ => 0 := by
        ext t
        unfold wignerDSmallT
        simp only [hJ', ↓reduceDIte, zero_mul]
      simp [hzero]
  · have hzero : (fun t => wignerDSmallT J' M K t * wignerDSmallT J M K t) = fun _ => 0 := by
      ext t
      unfold wignerDSmallT
      simp only [hJ, ↓reduceDIte, mul_zero]
    simp [hzero]

/-! ### 4. Quadrature Rule Structure, Concrete 2-Point Gauss–Legendre Witness, and Equivalence -/

/-- Exact polynomial quadrature rule on $[0, 1]$ up to degree $D$. -/
structure BetaQuadratureRule (D : ℕ) where
  numNodes : ℕ
  tNodes : Fin numNodes → ℝ
  weights : Fin numNodes → ℝ
  nodes_mem : ∀ i, tNodes i ∈ Set.Icc (0 : ℝ) 1
  exact_poly : ∀ p : Polynomial ℝ, p.natDegree ≤ D →
    (∑ i : Fin numNodes, weights i * p.eval (tNodes i)) = ∫ t in (0 : ℝ)..1, p.eval t

private lemma integral_monomial_on_01 (k : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ k = 1 / ((k : ℝ) + 1) := by
  rw [integral_pow]
  norm_num

/-- Concrete 2-point Gauss–Legendre quadrature rule on $[0, 1]$ exact up to degree $3$. -/
noncomputable def gaussLegendre2Rule : BetaQuadratureRule 3 where
  numNodes := 2
  tNodes := ![1 / 2 - 1 / (2 * Real.sqrt 3), 1 / 2 + 1 / (2 * Real.sqrt 3)]
  weights := ![1 / 2, 1 / 2]
  nodes_mem := by
    have hsqrt_gt1 : (1 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (zero_le_one)]
      norm_num
    have hdelta_pos : 0 < 1 / (2 * Real.sqrt 3) := by positivity
    have hdelta_lt : 1 / (2 * Real.sqrt 3) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    intro i
    fin_cases i
    · dsimp
      constructor <;> linarith
    · dsimp
      constructor <;> linarith
  exact_poly := by
    intro p hp
    have hsplit : p = ∑ k ∈ Finset.range 4, Polynomial.C (p.coeff k) * Polynomial.X ^ k := by
      ext m
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hm : m < 4
      · rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hkm
          simp [Ne.symm hkm]
        · intro hmem
          exact absurd (Finset.mem_range.mpr hm) hmem
      · have hgt : p.natDegree < m := lt_of_le_of_lt hp (by omega)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        symm
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk4 : k < 4 := Finset.mem_range.mp hk
        have hmk : m ≠ k := by omega
        simp [hmk]
    rw [hsplit]
    have hsum_eval : ∀ t : ℝ,
        (∑ k ∈ Finset.range 4, Polynomial.C (p.coeff k) * Polynomial.X ^ k).eval t =
          ∑ k ∈ Finset.range 4, p.coeff k * t ^ k := by
      intro t
      simp [Polynomial.eval_finsetSum]
    simp_rw [hsum_eval]
    have hint_sum :
        (∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range 4, p.coeff k * t ^ k) =
          ∑ k ∈ Finset.range 4, p.coeff k * (∫ t in (0 : ℝ)..1, t ^ k) := by
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_const_mul]
      · intro k _
        have hc : Continuous (fun t : ℝ => p.coeff k * t ^ k) := by fun_prop
        exact hc.intervalIntegrable 0 1
    rw [hint_sum]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      integral_monomial_on_01]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt_ne : Real.sqrt 3 ≠ 0 := by positivity
    let d : ℝ := 1 / (2 * Real.sqrt 3)
    have hd2 : d ^ 2 = 1 / 12 := by
      dsimp [d]
      rw [div_pow, one_pow, mul_pow, hsq3]
      norm_num
    have hm0 : (1 / 2 : ℝ) * (1 / 2 - d) ^ 0 + (1 / 2 : ℝ) * (1 / 2 + d) ^ 0 = 1 / ((0 : ℝ) + 1) := by
      norm_num
    have hm1 : (1 / 2 : ℝ) * (1 / 2 - d) ^ 1 + (1 / 2 : ℝ) * (1 / 2 + d) ^ 1 = 1 / ((1 : ℝ) + 1) := by
      ring
    have hm2 : (1 / 2 : ℝ) * (1 / 2 - d) ^ 2 + (1 / 2 : ℝ) * (1 / 2 + d) ^ 2 = 1 / ((2 : ℝ) + 1) := by
      calc
        (1 / 2 : ℝ) * (1 / 2 - d) ^ 2 + (1 / 2 : ℝ) * (1 / 2 + d) ^ 2 =
            1 / 4 + d ^ 2 := by ring
        _ = 1 / 4 + 1 / 12 := by rw [hd2]
        _ = 1 / ((2 : ℝ) + 1) := by norm_num
    have hm3 : (1 / 2 : ℝ) * (1 / 2 - d) ^ 3 + (1 / 2 : ℝ) * (1 / 2 + d) ^ 3 = 1 / ((3 : ℝ) + 1) := by
      calc
        (1 / 2 : ℝ) * (1 / 2 - d) ^ 3 + (1 / 2 : ℝ) * (1 / 2 + d) ^ 3 =
            1 / 8 + 3 / 2 * d ^ 2 := by ring
        _ = 1 / 8 + 3 / 2 * (1 / 12) := by rw [hd2]
        _ = 1 / ((3 : ℝ) + 1) := by norm_num
    change
      (1 / 2 : ℝ) * (p.coeff 0 * (1 / 2 - d) ^ 0 + p.coeff 1 * (1 / 2 - d) ^ 1 +
          p.coeff 2 * (1 / 2 - d) ^ 2 + p.coeff 3 * (1 / 2 - d) ^ 3) +
        (1 / 2 : ℝ) * (p.coeff 0 * (1 / 2 + d) ^ 0 + p.coeff 1 * (1 / 2 + d) ^ 1 +
          p.coeff 2 * (1 / 2 + d) ^ 2 + p.coeff 3 * (1 / 2 + d) ^ 3) =
        p.coeff 0 * (1 / ((0 : ℝ) + 1)) + p.coeff 1 * (1 / ((1 : ℝ) + 1)) +
          p.coeff 2 * (1 / ((2 : ℝ) + 1)) + p.coeff 3 * (1 / ((3 : ℝ) + 1))
    linear_combination p.coeff 0 * hm0 + p.coeff 1 * hm1 + p.coeff 2 * hm2 + p.coeff 3 * hm3

/-- Discrete 3D Euler quadrature sum matching `wignerOrthogonalityIntegral`. -/
noncomputable def wignerQuadratureSum {D : ℕ} (Nα Nγ : ℕ) (rule : BetaQuadratureRule D)
    (J J' : ℕ) (M K M' K' : ℤ) : ℂ :=
  (1 / (Nα : ℂ)) * (∑ u : Fin Nα,
    let α := 2 * Real.pi * ((u : ℝ) + 1 / 2) / (Nα : ℝ)
    Complex.exp (Complex.I * (((M' - M : ℤ) : ℝ) : ℂ) * (α : ℂ))) *
  (1 / (Nγ : ℂ)) * (∑ v : Fin Nγ,
    let γ := 2 * Real.pi * ((v : ℝ) + 1 / 2) / (Nγ : ℝ)
    Complex.exp (Complex.I * (((K' - K : ℤ) : ℝ) : ℂ) * (γ : ℂ))) *
  ((∑ b : Fin rule.numNodes,
    rule.weights b *
      wignerDSmallT J' M' K' (rule.tNodes b) *
      wignerDSmallT J M K (rule.tNodes b) : ℝ) : ℂ)

private lemma fourier_midpoint_sum_eq_ite {N : ℕ} {k : ℤ} (hN : 0 < N) (hk : |k| < (N : ℤ)) :
    (1 / (N : ℂ)) * (∑ u : Fin N,
      let x := 2 * Real.pi * ((u : ℝ) + 1 / 2) / (N : ℝ)
      Complex.exp (Complex.I * ((k : ℝ) : ℂ) * (x : ℂ))) =
      if k = 0 then 1 else 0 := by
  by_cases hkz : k = 0
  · subst hkz
    simp only [Int.cast_zero, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ↓reduceIte]
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    exact one_div_mul_cancel hNc
  · simp only [hkz, ↓reduceIte]
    let ζ : ℂ := Complex.exp (Complex.I * 2 * Real.pi * (k : ℂ) / (N : ℂ))
    let phase : ℂ := Complex.exp (Complex.I * Real.pi * (k : ℂ) / (N : ℂ))
    have hterm : ∀ u : Fin N,
        Complex.exp (Complex.I * ((k : ℝ) : ℂ) *
          ((2 * Real.pi * ((u : ℝ) + 1 / 2) / (N : ℝ) : ℝ) : ℂ)) =
          phase * ζ ^ (u : ℕ) := by
      intro u
      dsimp [phase, ζ]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      field_simp [hNc]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun u : ℕ => ζ ^ u)]
    have hζpow : ζ ^ N = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have harg : (N : ℂ) * (Complex.I * 2 * Real.pi * (k : ℂ) / (N : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hNc]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hζne : ζ ≠ 1 := by
      intro h1
      dsimp [ζ] at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
        exact_mod_cast Real.pi_ne_zero
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hdiv : ((k : ℂ) / (N : ℂ)) * (2 * Real.pi * Complex.I) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        calc
          ((k : ℂ) / (N : ℂ)) * (2 * Real.pi * Complex.I) =
              Complex.I * 2 * Real.pi * (k : ℂ) / (N : ℂ) := by ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
      have hkmC : (k : ℂ) = (m : ℂ) * (N : ℂ) := by
        have hkm' := mul_right_cancel₀ h2piI hdiv
        field_simp [hNc] at hkm' ⊢
        exact hkm'
      have hkmZ : k = m * (N : ℤ) := by exact_mod_cast hkmC
      have hNabs : (N : ℤ) ≤ |k| := by
        rw [hkmZ, abs_mul, abs_of_pos (Int.natCast_pos.mpr hN)]
        have hm0 : m ≠ 0 := by
          intro hmz
          rw [hmz, zero_mul] at hkmZ
          exact hkz hkmZ
        have hm1 : 1 ≤ |m| := Int.one_le_abs hm0
        nlinarith
      exact absurd hk (not_lt.mpr hNabs)
    have hsum0 : ∑ i ∈ Finset.range N, ζ ^ i = 0 := by
      have hg := geom_sum_mul ζ N
      rw [hζpow, sub_self] at hg
      exact mul_eq_zero.mp hg |>.resolve_right (sub_ne_zero.mpr hζne)
    rw [hsum0, mul_zero, mul_zero]

theorem wignerQuadratureSum_eq_integral {D : ℕ} (Nα Nγ : ℕ) (rule : BetaQuadratureRule D)
    (J J' : ℕ) (M K M' K' : ℤ)
    (hNα : 0 < Nα) (hNγ : 0 < Nγ)
    (hM : |M' - M| < (Nα : ℤ)) (hK : |K' - K| < (Nγ : ℤ))
    (hdeg : J + J' ≤ D) :
    wignerQuadratureSum Nα Nγ rule J J' M K M' K' =
      wignerOrthogonalityIntegral J J' M K M' K' := by
  unfold wignerQuadratureSum wignerOrthogonalityIntegral
  have hα_disc := fourier_midpoint_sum_eq_ite hNα hM
  have hγ_disc := fourier_midpoint_sum_eq_ite hNγ hK
  have hα_cont := fourier_integral_eq_ite (M' - M)
  have hγ_cont := fourier_integral_eq_ite (K' - K)
  rw [mul_assoc _ (1 / (Nγ : ℂ)) _, mul_assoc _ ((1 / (2 * Real.pi) : ℝ) : ℂ) _]
  rw [hα_disc, hγ_disc, hα_cont, hγ_cont]
  by_cases hMM : M' - M = 0
  · by_cases hKK : K' - K = 0
    · have heqM : M = M' := by omega
      have heqK : K = K' := by omega
      subst heqM
      subst heqK
      rw [beta_integral_eq_t_integral]
      by_cases hJ : |M| ≤ (J : ℤ) ∧ |K| ≤ (J : ℤ)
      · by_cases hJ' : |M| ≤ (J' : ℤ) ∧ |K| ≤ (J' : ℤ)
        · let a := (M - K).natAbs
          let b := (M + K).natAbs
          let n := J - max M.natAbs K.natAbs
          let n' := J' - max M.natAbs K.natAbs
          let c := Real.sqrt (((n + a + b).factorial : ℝ) /
            ((n.factorial * (n + a).factorial * (n + b).factorial : ℕ) : ℝ))
          let c' := Real.sqrt (((n' + a + b).factorial : ℝ) /
            ((n'.factorial * (n' + a).factorial * (n' + b).factorial : ℕ) : ℝ))
          let P : Polynomial ℝ := Polynomial.C (c' * c) * (rodriguesPoly n' a b * wignerJacobiPoly n a b)
          have hPdeg : P.natDegree ≤ D := by
            have hrod_deg : (rodriguesPoly n' a b).natDegree ≤ n' + a + b := by
              rw [← wignerJacobiPoly_mul_weight]
              refine Polynomial.natDegree_mul_le.trans ?_
              exact (add_le_add (natDegree_X_pow_mul_one_sub_X_pow_le a b)
                (natDegree_wignerJacobiPoly_le n' a b)).trans (by omega)
            have hmul_deg : (rodriguesPoly n' a b * wignerJacobiPoly n a b).natDegree ≤ n' + a + b + n :=
              Polynomial.natDegree_mul_le.trans (add_le_add hrod_deg (natDegree_wignerJacobiPoly_le n a b))
            have hsum_deg : n' + a + b + n = J + J' := by
              have hmax : max M.natAbs K.natAbs ≤ J := by
                zify
                rcases abs_cases M with ⟨_, _⟩ | ⟨_, _⟩ <;>
                  rcases abs_cases K with ⟨_, _⟩ | ⟨_, _⟩ <;>
                  omega
              have hmax' : max M.natAbs K.natAbs ≤ J' := by
                zify
                rcases abs_cases M with ⟨_, _⟩ | ⟨_, _⟩ <;>
                  rcases abs_cases K with ⟨_, _⟩ | ⟨_, _⟩ <;>
                  omega
              have hab := natAbs_sub_add_natAbs_add M K
              dsimp [n, n', a, b]
              omega
            exact (Polynomial.natDegree_C_mul_le _ _).trans (hmul_deg.trans (hsum_deg ▸ hdeg))
          have hnodes : ∀ i : Fin rule.numNodes,
              rule.weights i * wignerDSmallT J' M K (rule.tNodes i) * wignerDSmallT J M K (rule.tNodes i) =
                rule.weights i * P.eval (rule.tNodes i) := by
            intro i
            rw [mul_assoc, wignerDSmallT_mul_eq_poly_on_Icc J J' M K hJ hJ' (rule.nodes_mem i)]
            dsimp only [P, c', c, n', n, a, b]
            simp only [Polynomial.eval_mul, Polynomial.eval_C]
          have hint_eq :
              (∫ t in (0 : ℝ)..1, wignerDSmallT J' M K t * wignerDSmallT J M K t) =
                ∫ t in (0 : ℝ)..1, P.eval t := by
            refine intervalIntegral.integral_congr fun t ht => ?_
            rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
            rw [wignerDSmallT_mul_eq_poly_on_Icc J J' M K hJ hJ' ht]
            dsimp only [P, c', c, n', n, a, b]
            simp only [Polynomial.eval_mul, Polynomial.eval_C]
          simp_rw [hnodes]
          rw [rule.exact_poly P hPdeg, ← hint_eq]
        · have hz1 : ∀ i : Fin rule.numNodes,
              rule.weights i * wignerDSmallT J' M K (rule.tNodes i) *
                wignerDSmallT J M K (rule.tNodes i) = 0 := by
            intro i
            unfold wignerDSmallT
            simp only [hJ', ↓reduceDIte, mul_zero, zero_mul]
          have hz2 : (fun t => wignerDSmallT J' M K t * wignerDSmallT J M K t) = fun _ => 0 := by
            ext t
            unfold wignerDSmallT
            simp only [hJ', ↓reduceDIte, zero_mul]
          simp [hz1, hz2]
      · have hz1 : ∀ i : Fin rule.numNodes,
            rule.weights i * wignerDSmallT J' M K (rule.tNodes i) *
              wignerDSmallT J M K (rule.tNodes i) = 0 := by
          intro i
          unfold wignerDSmallT
          simp only [hJ, ↓reduceDIte, mul_zero]
        have hz2 : (fun t => wignerDSmallT J' M K t * wignerDSmallT J M K t) = fun _ => 0 := by
          ext t
          unfold wignerDSmallT
          simp only [hJ, ↓reduceDIte, mul_zero]
        simp [hz1, hz2]
    · simp [hMM, hKK]
  · simp [hMM]

/-! ### 5. Primary Orthogonality and Normalization Theorems -/

/-- Projection normalization factor $2J + 1$. -/
def projectionNormFactor (J : ℕ) : ℂ := (2 * J + 1 : ℂ)

/-- Same-$(J, M, K)$ $SO(3)$ orthogonality integral equals $\frac{1}{2J + 1}$. -/
theorem wignerOrthogonality_same (J : ℕ) (M K : ℤ)
    (hM : |M| ≤ (J : ℤ)) (hK : |K| ≤ (J : ℤ)) :
    wignerOrthogonalityIntegral J J M K M K = 1 / (2 * J + 1 : ℂ) := by
  unfold wignerOrthogonalityIntegral
  rw [mul_assoc _ ((1 / (2 * Real.pi) : ℝ) : ℂ) _]
  simp only [sub_self, fourier_integral_eq_ite, ↓reduceIte, one_mul]
  rw [beta_integral_eq_t_integral, wignerDSmallT_integral_same J M K hM hK]
  simp only [Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]

/-- Orthogonality for distinct projection indices $M \ne M' \lor K \ne K'$. -/
theorem wignerOrthogonality_diff_MK (J J' : ℕ) (M K M' K' : ℤ)
    (hne : M ≠ M' ∨ K ≠ K') :
    wignerOrthogonalityIntegral J J' M K M' K' = 0 := by
  unfold wignerOrthogonalityIntegral
  rw [mul_assoc _ ((1 / (2 * Real.pi) : ℝ) : ℂ) _]
  rw [fourier_integral_eq_ite (M' - M), fourier_integral_eq_ite (K' - K)]
  rcases hne with hM | hK
  · have hsub : M' - M ≠ 0 := sub_ne_zero.mpr (Ne.symm hM)
    simp [hsub]
  · have hsub : K' - K ≠ 0 := sub_ne_zero.mpr (Ne.symm hK)
    simp [hsub]

/-- Orthogonality for distinct angular momenta $J \ne J'$. -/
theorem wignerOrthogonality_diff_J (J J' : ℕ) (M K M' K' : ℤ) (hne : J ≠ J') :
    wignerOrthogonalityIntegral J J' M K M' K' = 0 := by
  by_cases hMK : M = M' ∧ K = K'
  · rcases hMK with ⟨rfl, rfl⟩
    unfold wignerOrthogonalityIntegral
    rw [beta_integral_eq_t_integral, wignerDSmallT_integral_diff_J J J' M K hne]
    simp
  · have hneMK : M ≠ M' ∨ K ≠ K' := not_and_or.mp hMK
    exact wignerOrthogonality_diff_MK J J' M K M' K' hneMK

/-- Cancellation of the projection normalization factor with the orthogonality integral:
$(2J + 1) \int_{SO(3)} |D^J_{MK}(\Omega)|^2\, d\mu(\Omega) = 1$. -/
theorem projectionNormFactor_cancel (J : ℕ) (M K : ℤ)
    (hM : |M| ≤ (J : ℤ)) (hK : |K| ≤ (J : ℤ)) :
    projectionNormFactor J * wignerOrthogonalityIntegral J J M K M K = 1 := by
  rw [wignerOrthogonality_same J M K hM hK]
  unfold projectionNormFactor
  have hne : (2 * J + 1 : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero (2 * J))
  exact mul_one_div_cancel hne

end InfoGeometry.Nuclear.WignerDMatrixProjectionBridge

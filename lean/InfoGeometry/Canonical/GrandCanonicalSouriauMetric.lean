/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.PrimeCavityEnsembleLegendre

set_option maxHeartbeats 400000
noncomputable section
namespace InfoGeometry.Canonical.GrandCanonicalSouriauMetric
open PrimeCavityEnsembleLegendre PrimeDrumScatteringAndConvexGenerator
open scoped BigOperators

variable (P : CavityEnsemble)
def effective (p : ℕ) (β ν : ℝ) : ℝ := β - ν / Real.log p
def admissible (β ν : ℝ) : Prop := ∀ p ∈ P.primes, 0 < effective p β ν
def massieu (β ν : ℝ) : ℝ :=
  ∑ p ∈ P.primes, primeCavityLogPotential p (effective p β ν)
def slope (p : ℕ) (a b : ℝ) : ℝ := effective p a b
def directionalMean (β ν a b : ℝ) : ℝ :=
  ∑ p ∈ P.primes, primeCavityFirstDeriv p (effective p β ν) * slope p a b
def directionalHessian (β ν a b : ℝ) : ℝ :=
  ∑ p ∈ P.primes, primeCavityGeneratorDensity p (effective p β ν) * (slope p a b)^2

theorem massieu_zero_chemical (β : ℝ) : massieu P β 0 = P.potential β := by
  simp [massieu, effective, CavityEnsemble.potential]

theorem effective_ray (p : ℕ) (β ν a b : ℝ) :
    (fun u : ℝ => effective p (β+u*a) (ν+u*b)) =
      fun u => effective p β ν + u * slope p a b := by
  funext u
  simp only [slope, effective]
  ring

private lemma hasDerivAt_finset_sum_real {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun u => ∑ i ∈ s, f i u) (∑ i ∈ s, f' i) x :=
  HasDerivAt.fun_sum hf

theorem massieu_directional_derivative {β ν : ℝ} (h : admissible P β ν) (a b : ℝ) :
    HasDerivAt (fun u : ℝ => massieu P (β+u*a) (ν+u*b))
      (directionalMean P β ν a b) 0 := by
  unfold massieu directionalMean
  have hterm : ∀ p ∈ P.primes,
      HasDerivAt (fun u : ℝ => primeCavityLogPotential p (effective p (β+u*a) (ν+u*b)))
        (primeCavityFirstDeriv p (effective p β ν) * slope p a b) 0 := by
    intro p hp
    have hfun : (fun u : ℝ => primeCavityLogPotential p (effective p (β+u*a) (ν+u*b))) =
        fun u : ℝ => primeCavityLogPotential p (effective p β ν + u * slope p a b) := by
      funext u
      exact congrArg (primeCavityLogPotential p) (congrFun (effective_ray p β ν a b) u)
    rw [hfun]
    have he : HasDerivAt (fun u : ℝ => effective p β ν + u * slope p a b) (slope p a b) 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) (effective p β ν)).fun_add
        ((hasDerivAt_id' (0 : ℝ)).mul_const (slope p a b))
      simpa only [zero_add, one_mul] using h1
    have h0 : effective p β ν = effective p β ν + 0 * slope p a b := by
      simp only [zero_mul, add_zero]
    have hf : HasDerivAt (primeCavityLogPotential p)
        (primeCavityFirstDeriv p (effective p β ν)) (effective p β ν) :=
      primeCavityLogPotential_hasDerivAt (P.prime_gt_one hp) (h p hp)
    exact hf.comp_of_eq 0 he h0
  exact hasDerivAt_finset_sum_real P.primes
    (fun p u => primeCavityLogPotential p (effective p (β + u * a) (ν + u * b)))
    (fun p => primeCavityFirstDeriv p (effective p β ν) * slope p a b) 0 hterm

theorem mean_directional_derivative {β ν : ℝ} (h : admissible P β ν) (a b : ℝ) :
    HasDerivAt (fun u : ℝ => directionalMean P (β+u*a) (ν+u*b) a b)
      (directionalHessian P β ν a b) 0 := by
  unfold directionalMean directionalHessian
  have hterm : ∀ p ∈ P.primes,
      HasDerivAt (fun u : ℝ => primeCavityFirstDeriv p (effective p (β+u*a) (ν+u*b)) * slope p a b)
        (primeCavityGeneratorDensity p (effective p β ν) * (slope p a b) ^ 2) 0 := by
    intro p hp
    have hfun : (fun u : ℝ => primeCavityFirstDeriv p (effective p (β+u*a) (ν+u*b)) * slope p a b) =
        fun u : ℝ => primeCavityFirstDeriv p (effective p β ν + u * slope p a b) * slope p a b := by
      funext u
      exact congrArg (fun x => primeCavityFirstDeriv p x * slope p a b)
        (congrFun (effective_ray p β ν a b) u)
    rw [hfun]
    have he : HasDerivAt (fun u : ℝ => effective p β ν + u * slope p a b) (slope p a b) 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) (effective p β ν)).fun_add
        ((hasDerivAt_id' (0 : ℝ)).mul_const (slope p a b))
      simpa only [zero_add, one_mul] using h1
    have h0 : effective p β ν = effective p β ν + 0 * slope p a b := by
      simp only [zero_mul, add_zero]
    have hf : HasDerivAt (primeCavityFirstDeriv p)
        (primeCavityGeneratorDensity p (effective p β ν)) (effective p β ν) :=
      (primeCavityFirstDeriv_hasDerivAt (P.prime_gt_one hp) (h p hp)).1
    have hcomp := (hf.comp_of_eq 0 he h0).mul_const (slope p a b)
    rwa [mul_assoc, ← sq] at hcomp
  exact hasDerivAt_finset_sum_real P.primes
    (fun p u => primeCavityFirstDeriv p (effective p (β + u * a) (ν + u * b)) * slope p a b)
    (fun p => primeCavityGeneratorDensity p (effective p β ν) * (slope p a b) ^ 2) 0 hterm

theorem directional_hessian_nonneg {β ν : ℝ} (h : admissible P β ν) (a b : ℝ) :
    0 ≤ directionalHessian P β ν a b := by
  unfold directionalHessian
  exact Finset.sum_nonneg fun p hp => mul_nonneg
    (primeCavityFirstDeriv_hasDerivAt (P.prime_gt_one hp) (h p hp)).2.le (sq_nonneg _)

theorem directional_hessian_pos_of_active {β ν : ℝ} (h : admissible P β ν)
    (a b : ℝ) {p : ℕ} (hp : p ∈ P.primes) (hs : slope p a b ≠ 0) :
    0 < directionalHessian P β ν a b := by
  unfold directionalHessian
  apply lt_of_lt_of_le (mul_pos (primeCavityFirstDeriv_hasDerivAt (P.prime_gt_one hp) (h p hp)).2
    (sq_pos_of_ne_zero hs))
  exact Finset.single_le_sum (fun q hq => mul_nonneg
    (primeCavityFirstDeriv_hasDerivAt (P.prime_gt_one hq) (h q hq)).2.le (sq_nonneg (slope q a b))) hp

theorem directional_hessian_pos_two_primes {β ν : ℝ} (h : admissible P β ν)
    (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0)
    {p q : ℕ} (hp : p ∈ P.primes) (hq : q ∈ P.primes) (hpq : p ≠ q) :
    0 < directionalHessian P β ν a b := by
  by_cases hsp : slope p a b = 0
  · by_cases hsq : slope q a b = 0
    · exfalso
      have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (P.prime_gt_one hp)).ne'
      have hlq : Real.log (q : ℝ) ≠ 0 := (Real.log_pos (P.prime_gt_one hq)).ne'
      have hlog : Real.log (p : ℝ) ≠ Real.log (q : ℝ) := by
        intro he
        have hh := congrArg Real.exp he
        rw [Real.exp_log (lt_trans zero_lt_one (P.prime_gt_one hp)),
            Real.exp_log (lt_trans zero_lt_one (P.prime_gt_one hq))] at hh
        exact hpq (by exact_mod_cast hh)
      simp only [slope, effective, sub_eq_zero] at hsp hsq
      have hp' := (eq_div_iff hlp).mp hsp
      have hq' := (eq_div_iff hlq).mp hsq
      have ha : a = 0 := (mul_eq_zero.mp (show a * (Real.log p - Real.log q) = 0 by
        rw [mul_sub, hp', hq', sub_self])).resolve_right (sub_ne_zero.mpr hlog)
      have hb : b = 0 := by simpa [ha] using hp'.symm
      exact hab.elim (fun h => h ha) (fun h => h hb)
    · exact directional_hessian_pos_of_active P h a b hq hsq
  · exact directional_hessian_pos_of_active P h a b hp hsp

end InfoGeometry.Canonical.GrandCanonicalSouriauMetric

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.PrimeDrumScatteringAndConvexGenerator
import InfoGeometry.Canonical.PrimePairCurvatureExamples
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace InfoGeometry.Canonical.PrimeDrumArithmeticCurvatureBridge

open PrimeDrumScatteringAndConvexGenerator
open InfoGeometry.Canonical.PrimeExponentialHessian
open InfoGeometry.Canonical.PrimePairCurvatureExamples
open scoped Interval

/-- The cavity Hessian is the positive geometric-counting variance,
not the variance of a finite categorical distribution on prime labels. -/
theorem cavity_hessian_eq (p σ : ℝ) (hp : 1 < p) (hσ : 0 < σ) :
    deriv (deriv (primeCavityLogPotential p)) σ = primeCavityGeneratorDensity p σ := by
  have he : deriv (primeCavityLogPotential p) =ᶠ[nhds σ] primeCavityFirstDeriv p := by
    filter_upwards [lt_mem_nhds hσ] with x hx
    exact (primeCavityLogPotential_hasDerivAt hp hx).deriv
  exact ((primeCavityFirstDeriv_hasDerivAt hp hσ).1.congr_of_eventuallyEq he).deriv

theorem cavity_log_hessian_identity (p σ : ℝ) (hp : 1 < p) (hσ : 0 < σ) :
    Real.log (primeCavityGeneratorDensity p σ) =
      2*Real.log (Real.log p)-σ*Real.log p+2*primeCavityLogPotential p σ := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hl : 0 < Real.log p := Real.log_pos hp
  have hpow : 0 < p ^ σ := Real.rpow_pos_of_pos hp0 _
  have hn : 0 < p ^ σ - 1 := sub_pos.mpr (Real.one_lt_rpow hp hσ)
  have he : 0 < 1-p^(-σ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp (neg_neg_of_pos hσ))
  have hfactor : p^σ-1 = p^σ*(1-p^(-σ)) := by
    rw [Real.rpow_neg hp0.le]
    field_simp [hpow.ne']
  have hlog : Real.log (p^σ-1) = σ*Real.log p + Real.log (1-p^(-σ)) := by
    rw [hfactor, Real.log_mul hpow.ne' he.ne', Real.log_rpow hp0]
  unfold primeCavityGeneratorDensity primeCavityLogPotential
  rw [Real.log_div (mul_pos (sq_pos_of_pos hl) hpow).ne' (sq_pos_of_pos hn).ne',
    Real.log_mul (sq_pos_of_pos hl).ne' hpow.ne', Real.log_pow, Real.log_rpow hp0,
    Real.log_pow, hlog]
  ring

def cavityConnection (p σ : ℝ) : ℝ := -Real.log p+2*primeCavityFirstDeriv p σ

theorem cavity_log_hessian_derivative (p σ : ℝ) (hp : 1 < p) (hσ : 0 < σ) :
    HasDerivAt (fun t => Real.log (primeCavityGeneratorDensity p t))
      (cavityConnection p σ) σ := by
  have he : (fun t => Real.log (primeCavityGeneratorDensity p t)) =ᶠ[nhds σ]
      (fun t => 2*Real.log (Real.log p)-t*Real.log p+2*primeCavityLogPotential p t) := by
    filter_upwards [lt_mem_nhds hσ] with x hx
    exact cavity_log_hessian_identity p x hp hx
  have h₁ := (hasDerivAt_const σ (2*Real.log (Real.log p))).sub
    ((hasDerivAt_id σ).mul_const (Real.log p))
  have h₂ := (primeCavityLogPotential_hasDerivAt hp hσ).const_mul 2
  have hh : HasDerivAt
      (fun t => 2*Real.log (Real.log p)-t*Real.log p+2*primeCavityLogPotential p t)
      (cavityConnection p σ) σ := by
    convert h₁.add h₂ using 1
    · rfl
    · simp [cavityConnection]
  exact hh.congr_of_eventuallyEq he

theorem cavity_connection_derivative (p σ : ℝ) (hp : 1 < p) (hσ : 0 < σ) :
    HasDerivAt (cavityConnection p) (2*primeCavityGeneratorDensity p σ) σ := by
  convert ((primeCavityFirstDeriv_hasDerivAt hp hσ).1.const_mul 2).const_add (-Real.log p) using 1
  · funext t
    unfold cavityConnection
    ring

/-- Unlike a two-point categorical Hessian, the Euler-cavity log Hessian
has positive second derivative, equal to twice its Hessian. -/
theorem cavity_log_hessian_curvature (p σ : ℝ) (hp : 1 < p) (hσ : 0 < σ) :
    deriv (deriv (fun t => Real.log (primeCavityGeneratorDensity p t))) σ =
      2*primeCavityGeneratorDensity p σ := by
  have he : deriv (fun t => Real.log (primeCavityGeneratorDensity p t)) =ᶠ[nhds σ]
      cavityConnection p := by
    filter_upwards [lt_mem_nhds hσ] with t ht
    exact (cavity_log_hessian_derivative p t hp ht).deriv
  exact ((cavity_connection_derivative p σ hp hσ).congr_of_eventuallyEq he).deriv

theorem cavity_curvature_pos (p σ : ℝ) (hp : 1 < p) (hσ : 0 < σ) :
    0 < deriv (deriv (fun t => Real.log (primeCavityGeneratorDensity p t))) σ := by
  rw [cavity_log_hessian_curvature p σ hp hσ]
  exact mul_pos (by norm_num) (primeCavityFirstDeriv_hasDerivAt hp hσ).2

/-- The two previously formalized arithmetic ensembles have opposite
log-Hessian curvature-to-Hessian ratios. -/
theorem cavity_vs_categorical (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hne : p ≠ q) (σ t : ℝ) (hσ : 0 < σ) :
    deriv (deriv (fun u => Real.log (primeCavityGeneratorDensity p u))) σ /
        primeCavityGeneratorDensity p σ = 2 ∧
      (pair p q hp hq hne).curvature t / (pair p q hp hq hne).hessian t = -2 := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  constructor
  · rw [cavity_log_hessian_curvature _ _ hp1 hσ]
    field_simp [(primeCavityFirstDeriv_hasDerivAt hp1 hσ).2.ne']
  · rw [pair_curvature]
    field_simp [((pair p q hp hq hne).hessian_pos t).ne']

/-- Reflection about the critical line negates the resonance density. -/
theorem mirror_density_neg (ρ : ℂ) (k : ℝ) :
    dirichletPerpField (criticalMirror ρ) k = -dirichletPerpField ρ k := by
  unfold dirichletPerpField coulombDistSq criticalMirror
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  rw [show (2*(1-ρ.re)-1) = -(2*ρ.re-1) by ring,
    show (1/2-(1-ρ.re))^2 = (1/2-ρ.re)^2 by ring]
  rw [← neg_div]
  congr 1
  ring

/-- The integral cancellation holds on every finite symmetric window.
This is mirror symmetry, not a proof of the Riemann hypothesis. -/
theorem mirror_window_cancel (ρ : ℂ) (K : ℝ) :
    (∫ k in (-K)..K, dirichletPerpField (criticalMirror ρ) k) +
      (∫ k in (-K)..K, dirichletPerpField ρ k) = 0 := by
  simp_rw [mirror_density_neg]
  rw [intervalIntegral.integral_neg, neg_add_cancel]

end InfoGeometry.Canonical.PrimeDrumArithmeticCurvatureBridge

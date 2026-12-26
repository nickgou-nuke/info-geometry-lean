/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.PrimeDrumScatteringAndConvexGenerator

open Matrix MeasureTheory

private theorem norm_exp_eq (z : ℂ) : ‖Complex.exp z‖ = Real.exp z.re := by
  have hsq : ‖Complex.exp z‖ ^ 2 = (Real.exp z.re) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.exp_re, Complex.exp_im]
    calc Real.exp z.re * Real.cos z.im * (Real.exp z.re * Real.cos z.im) +
          Real.exp z.re * Real.sin z.im * (Real.exp z.re * Real.sin z.im)
        = (Real.exp z.re) ^ 2 * (Real.cos z.im ^ 2 + Real.sin z.im ^ 2) := by ring
      _ = (Real.exp z.re) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (Real.exp_pos z.re).le] at h

private theorem tendsto_const_div_atTop (c : ℝ) :
    Filter.Tendsto (fun σ : ℝ => c / σ) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨(|c| + 1) / ε, fun σ hσ => ?_⟩
  have hσ_pos : 0 < σ := lt_of_lt_of_le (div_pos (by positivity) hε) hσ
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hσ_pos, div_lt_iff₀ hσ_pos]
  have h1 : |c| + 1 ≤ ε * σ := by
    have := (div_le_iff₀ hε).mp hσ
    linarith
  linarith

section SRWaveScatteringAndTimeDelaySpectrum

def twoPortSMatrix (R T : ℂ) (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![T, -star R * Complex.exp (Complex.I * (φ : ℂ));
     R, star T * Complex.exp (Complex.I * (φ : ℂ))]

/-- Non-commutativity witness confirming `Matrix (Fin 2) (Fin 2) ℂ` is genuinely non-commutative. -/
theorem twoPort_mat2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have hh := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hh

theorem twoPortSMatrix_unitary_iff_flux_conservation (R T : ℂ) (φ : ℝ) :
    (twoPortSMatrix R T φ)ᴴ * twoPortSMatrix R T φ = 1 ↔
      Complex.normSq R + Complex.normSq T = 1 := by
  have hmul : ∀ z : ℂ, star z * z = (Complex.normSq z : ℂ) := fun z => by
    apply Complex.ext <;> simp [Complex.normSq] <;> ring
  have hmul_re : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z => by
    rw [hmul, Complex.ofReal_re]
  have hexp : star (Complex.exp (Complex.I * (φ : ℂ))) *
      Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [hmul, ← Complex.sq_norm, norm_exp_eq]
    have hre : (Complex.I * (φ : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero, one_pow, Complex.ofReal_one]
  constructor
  · intro hU
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) hU
    simp only [Fin.isValue, twoPortSMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply_eq, Complex.one_re, Complex.add_re] at h00
    have hT : (star T * T).re = Complex.normSq T := hmul_re T
    have hR : (star R * R).re = Complex.normSq R := hmul_re R
    linarith
  · intro hsum
    have hRT : star R * R + star T * T = 1 := by
      rw [hmul, hmul, ← Complex.ofReal_add, hsum, Complex.ofReal_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.one_apply]
    · change star T * T + star R * R = 1
      rw [add_comm, hRT]
    · change star T * (-star R * Complex.exp (Complex.I * (φ : ℂ))) +
        star R * (star T * Complex.exp (Complex.I * (φ : ℂ))) = 0
      ring
    · change star (-star R * Complex.exp (Complex.I * (φ : ℂ))) * T +
        star (star T * Complex.exp (Complex.I * (φ : ℂ))) * R = 0
      simp only [star_mul', star_neg, star_star]
      ring
    · change star (-star R * Complex.exp (Complex.I * (φ : ℂ))) *
        (-star R * Complex.exp (Complex.I * (φ : ℂ))) +
        star (star T * Complex.exp (Complex.I * (φ : ℂ))) *
        (star T * Complex.exp (Complex.I * (φ : ℂ))) = 1
      simp only [star_mul', star_neg, star_star]
      calc _ = (star (Complex.exp (Complex.I * (φ : ℂ))) *
          Complex.exp (Complex.I * (φ : ℂ))) * (star R * R + star T * T) := by ring
        _ = 1 := by rw [hexp, hRT, mul_one]

def criticalMirror (s : ℂ) : ℂ :=
  1 - star s

def coulombDistSq (ρ : ℂ) (σ k : ℝ) : ℝ :=
  (σ - ρ.re) ^ 2 + (k - ρ.im) ^ 2

def dirichletPerpField (ρ : ℂ) (k : ℝ) : ℝ :=
  (2 * ρ.re - 1) / coulombDistSq ρ (1 / 2) k

def resonanceSMatrix (ρ s : ℂ) : ℂ :=
  (s - ρ) / (s - criticalMirror ρ)

theorem resonanceSMatrix_unitary_on_criticalLine (ρ : ℂ) (k : ℝ)
    (hne : coulombDistSq ρ (1 / 2) k ≠ 0) :
    ‖resonanceSMatrix ρ ((1 / 2 : ℂ) + (k : ℂ) * Complex.I)‖ = 1 := by
  let p : ℂ := (1 / 2 : ℂ) + (k : ℂ) * Complex.I
  have hsq : ‖p - ρ‖ ^ 2 = ‖p - criticalMirror ρ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [p, criticalMirror, Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.star_def, Complex.conj_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
      Complex.one_im, Complex.conj_im]
    norm_num
    ring
  have hnorm_eq : ‖p - ρ‖ = ‖p - criticalMirror ρ‖ := by
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
  have hden_ne : ‖p - criticalMirror ρ‖ ≠ 0 := by
    rw [← hnorm_eq]
    intro h0
    apply hne
    have hp0 : p - ρ = 0 := norm_eq_zero.mp h0
    have hre := congrArg Complex.re hp0
    have him := congrArg Complex.im hp0
    simp [p] at hre him
    unfold coulombDistSq
    have h1 : (1 / 2 : ℝ) - ρ.re = 0 := by norm_num at hre; linarith
    have h2 : k - ρ.im = 0 := by linarith
    rw [h1, h2]
    norm_num
  unfold resonanceSMatrix
  rw [norm_div, hnorm_eq, div_self hden_ne]

theorem wignerSmith_phaseDelay_eq_perpendicular_mirror_field
    (ρ : ℂ) (k : ℝ) (hne : coulombDistSq ρ (1 / 2) k ≠ 0) :
    let γ : ℝ → ℂ := fun τ => (1 / 2 : ℂ) + (τ : ℂ) * Complex.I
    ∃ S' : ℂ,
      HasDerivAt (fun τ => resonanceSMatrix ρ (γ τ)) S' k ∧
      S' / resonanceSMatrix ρ (γ k) = -Complex.I * (dirichletPerpField ρ k : ℂ) := by
  intro γ
  have hnum_ne : γ k - ρ ≠ 0 := by
    intro h0
    apply hne
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp [γ] at hre him
    unfold coulombDistSq
    have h1 : (1 / 2 : ℝ) - ρ.re = 0 := by norm_num at hre; linarith
    have h2 : k - ρ.im = 0 := by linarith
    rw [h1, h2]; norm_num
  have hprod : (γ k - ρ) * (γ k - criticalMirror ρ) =
      -((coulombDistSq ρ (1 / 2) k : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [γ, criticalMirror, coulombDistSq, Complex.mul_re, Complex.sub_re,
        Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.one_re, Complex.star_def, Complex.conj_re, Complex.sub_im, Complex.add_im,
        Complex.mul_im, Complex.one_im, Complex.conj_im, Complex.neg_re]
      norm_num
      ring
    · simp only [γ, criticalMirror, coulombDistSq, Complex.mul_im, Complex.sub_re,
        Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.one_re, Complex.star_def, Complex.conj_re, Complex.sub_im, Complex.add_im,
        Complex.one_im, Complex.conj_im, Complex.neg_im]
      norm_num
      ring
  have hden_ne : γ k - criticalMirror ρ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact hne (Complex.ofReal_eq_zero.mp (neg_eq_zero.mp hprod.symm))
  have hγ_deriv : HasDerivAt γ Complex.I k := by
    have h1 : HasDerivAt (fun τ : ℝ => (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) τ)
        ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ) 1) k := Complex.ofRealCLM.hasDerivAt
    simpa [γ] using (h1.mul_const Complex.I).const_add (1 / 2 : ℂ)
  have hd_num : HasDerivAt (fun τ => γ τ - ρ) Complex.I k := hγ_deriv.sub_const ρ
  have hd_den : HasDerivAt (fun τ => γ τ - criticalMirror ρ) Complex.I k :=
    hγ_deriv.sub_const (criticalMirror ρ)
  have hd_div := hd_num.div hd_den hden_ne
  refine ⟨_, hd_div, ?_⟩
  unfold resonanceSMatrix dirichletPerpField
  have hdiff : Complex.I * (γ k - criticalMirror ρ) - (γ k - ρ) * Complex.I =
      Complex.I * ((2 * ρ.re - 1 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [γ, criticalMirror] <;> ring
  rw [hdiff]
  have hc_ne : ((coulombDistSq ρ (1 / 2) k : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hne
  calc Complex.I * ((2 * ρ.re - 1 : ℝ) : ℂ) / (γ k - criticalMirror ρ) ^ 2 /
        ((γ k - ρ) / (γ k - criticalMirror ρ))
      = Complex.I * ((2 * ρ.re - 1 : ℝ) : ℂ) /
          ((γ k - ρ) * (γ k - criticalMirror ρ)) := by
          field_simp [hnum_ne, hden_ne]
    _ = Complex.I * ((2 * ρ.re - 1 : ℝ) : ℂ) /
          (-((coulombDistSq ρ (1 / 2) k : ℝ) : ℂ)) := by rw [hprod]
    _ = -Complex.I * (((2 * ρ.re - 1) / coulombDistSq ρ (1 / 2) k : ℝ) : ℂ) := by
          push_cast
          field_simp [hc_ne]

theorem wignerSmith_window_integral_and_total_phase_shift
    {η : ℝ} (hη : η ≠ 0) (γ : ℝ) :
    (∀ K : ℝ,
      (∫ k in (-K)..K, (2 * η) / (η ^ 2 + (k - γ) ^ 2)) =
        2 * (Real.arctan ((K - γ) / η) - Real.arctan ((-K - γ) / η))) ∧
    (0 < η → Filter.Tendsto
      (fun K : ℝ => ∫ k in (-K)..K, (2 * η) / (η ^ 2 + (k - γ) ^ 2))
      Filter.atTop (nhds (2 * Real.pi))) ∧
    (η < 0 → Filter.Tendsto
      (fun K : ℝ => ∫ k in (-K)..K, (2 * η) / (η ^ 2 + (k - γ) ^ 2))
      Filter.atTop (nhds (-(2 * Real.pi)))) := by
  have hderiv : ∀ k : ℝ,
      HasDerivAt (fun x : ℝ => 2 * Real.arctan ((x - γ) / η))
        ((2 * η) / (η ^ 2 + (k - γ) ^ 2)) k := by
    intro k
    have hl : HasDerivAt (fun x : ℝ => (x - γ) / η) (1 / η) k := by
      simpa using ((hasDerivAt_id k).sub_const γ).div_const η
    have ha := ((Real.hasDerivAt_arctan ((k - γ) / η)).comp k hl).const_mul 2
    have hpos : 0 < η ^ 2 + (k - γ) ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hη) (sq_nonneg _)
    refine ha.congr_deriv ?_
    field_simp [hη, hpos.ne']
  have hcont : Continuous (fun k : ℝ => (2 * η) / (η ^ 2 + (k - γ) ^ 2)) := by
    refine continuous_const.div ?_ fun k =>
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hη) (sq_nonneg _)).ne'
    exact continuous_const.add ((continuous_id.sub continuous_const).pow 2)
  have heval : ∀ K : ℝ,
      (∫ k in (-K)..K, (2 * η) / (η ^ 2 + (k - γ) ^ 2)) =
        2 * (Real.arctan ((K - γ) / η) - Real.arctan ((-K - γ) / η)) := by
    intro K
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
      (hcont.intervalIntegrable _ _)]
    ring
  have hatan_top : Filter.Tendsto Real.arctan Filter.atTop (nhds (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hatan_bot : Filter.Tendsto Real.arctan Filter.atBot (nhds (-(Real.pi / 2))) :=
    Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
  refine ⟨heval, fun hpos => ?_, fun hneg => ?_⟩
  · have h1 : Filter.Tendsto (fun K : ℝ => (K - γ) / η) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro b
      rw [Filter.eventually_atTop]
      exact ⟨b * η + γ, fun K hK => (le_div_iff₀ hpos).mpr (by linarith)⟩
    have h2 : Filter.Tendsto (fun K : ℝ => (-K - γ) / η) Filter.atTop Filter.atBot := by
      rw [Filter.tendsto_atBot]
      intro b
      rw [Filter.eventually_atTop]
      exact ⟨-(b * η + γ), fun K hK => (div_le_iff₀ hpos).mpr (by linarith)⟩
    have hlim := ((hatan_top.comp h1).sub (hatan_bot.comp h2)).const_mul 2
    simp_rw [heval]
    convert hlim using 2
    · simp only [Function.comp_apply]
    · ring
  · have h1 : Filter.Tendsto (fun K : ℝ => (K - γ) / η) Filter.atTop Filter.atBot := by
      rw [Filter.tendsto_atBot]
      intro b
      rw [Filter.eventually_atTop]
      exact ⟨b * η + γ, fun K hK => (div_le_iff_of_neg hneg).mpr (by linarith)⟩
    have h2 : Filter.Tendsto (fun K : ℝ => (-K - γ) / η) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro b
      rw [Filter.eventually_atTop]
      exact ⟨-(b * η + γ), fun K hK => (le_div_iff_of_neg hneg).mpr (by linarith)⟩
    have hlim := ((hatan_bot.comp h1).sub (hatan_top.comp h2)).const_mul 2
    simp_rw [heval]
    convert hlim using 2
    · simp only [Function.comp_apply]
    · ring

theorem archimedean_scattering_factor_unitary_on_criticalLine
    (γFactor : ℂ → ℂ)
    (hconj : ∀ s : ℂ, γFactor (star s) = star (γFactor s))
    (k : ℝ)
    (hne : γFactor ((1 / 2 : ℂ) + (k : ℂ) * Complex.I) ≠ 0) :
    let s₀ : ℂ := (1 / 2 : ℂ) + (k : ℂ) * Complex.I
    ‖γFactor (1 - s₀) / γFactor s₀‖ = 1 := by
  intro s₀
  have h1s : 1 - s₀ = star s₀ := by
    apply Complex.ext <;> simp [s₀]
    norm_num
  rw [h1s, hconj s₀, norm_div, norm_star]
  exact div_self (norm_ne_zero_iff.mpr hne)

end SRWaveScatteringAndTimeDelaySpectrum

section PrimeDrumEchoesAndFabryPerotSpectrum

def primeRoundTripAmp (p : ℕ) (s : ℂ) : ℂ :=
  Complex.exp (-((Real.log (p : ℝ) : ℂ) * s))

theorem primeRoundTripAmp_eq_cpow {p : ℕ} (hp : p ≠ 0) (s : ℂ) :
    primeRoundTripAmp p s = (p : ℂ) ^ (-s) := by
  unfold primeRoundTripAmp
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp)]
  have hlog : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
    have hc : (p : ℂ) = ((p : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, ← Complex.ofReal_log (Nat.cast_nonneg p)]
  rw [hlog, mul_neg]

theorem primeRoundTripAmp_norm_lt_one {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    ‖primeRoundTripAmp p s‖ < 1 := by
  unfold primeRoundTripAmp
  rw [norm_exp_eq]
  have hp1 : (1 : ℝ) < (p : ℝ) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hre : (-((Real.log (p : ℝ) : ℂ) * s)).re = -(Real.log (p : ℝ) * s.re) := by
    rw [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre, Real.exp_lt_one_iff]
  nlinarith

theorem eulerFactor_fabryPerot_echo_hasSum {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun m : ℕ => (primeRoundTripAmp p s) ^ m) (1 - primeRoundTripAmp p s)⁻¹ :=
  hasSum_geometric_of_norm_lt_one (primeRoundTripAmp_norm_lt_one hp hs)

theorem primeDrum_vonMangoldt_echo_hasSum {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    HasSum
      (fun m : ℕ =>
        (Real.log (p : ℝ) : ℂ) *
          Complex.exp (-(((m + 1 : ℕ) : ℂ) * (Real.log (p : ℝ) : ℂ) * s)))
      (((Real.log (p : ℝ) : ℂ) * primeRoundTripAmp p s) / (1 - primeRoundTripAmp p s)) := by
  have hgeom := (eulerFactor_fabryPerot_echo_hasSum hp hs).mul_left
    ((Real.log (p : ℝ) : ℂ) * primeRoundTripAmp p s)
  rw [← div_eq_mul_inv] at hgeom
  refine hgeom.congr_fun fun m => ?_
  unfold primeRoundTripAmp
  rw [mul_assoc (Real.log (p : ℝ) : ℂ), ← pow_succ', ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem primeDrum_echo_laplace_resolvent_density
    {σ β k γ : ℝ} (hσβ : β < σ) :
    let z : ℂ := ((σ - β : ℝ) : ℂ) + ((k - γ : ℝ) : ℂ) * Complex.I
    z ≠ 0 ∧
      (z⁻¹).re = (σ - β) / ((σ - β) ^ 2 + (k - γ) ^ 2) ∧
      0 < (z⁻¹).re := by
  intro z
  have hpos : 0 < σ - β := sub_pos.mpr hσβ
  have hden : 0 < (σ - β) ^ 2 + (k - γ) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hpos) (sq_nonneg _)
  have hzne : z ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [z] at hre
    linarith
  have hinv_re : (z⁻¹).re = (σ - β) / ((σ - β) ^ 2 + (k - γ) ^ 2) := by
    rw [Complex.inv_re]
    simp [z, Complex.normSq_apply, sq]
  exact ⟨hzne, hinv_re, by rw [hinv_re]; exact div_pos hpos hden⟩

end PrimeDrumEchoesAndFabryPerotSpectrum

section GeneratorSpectralDensityIntegralAndPrimeConvexGeometry

def primeCavityLogPotential (p σ : ℝ) : ℝ :=
  -Real.log (1 - p ^ (-σ))

def primeCavityFirstDeriv (p σ : ℝ) : ℝ :=
  -Real.log p / (p ^ σ - 1)

def primeCavityGeneratorDensity (p σ : ℝ) : ℝ :=
  (Real.log p) ^ 2 * p ^ σ / (p ^ σ - 1) ^ 2

theorem primeCavityLogPotential_hasDerivAt {p σ : ℝ} (hp : 1 < p) (hσ : 0 < σ) :
    HasDerivAt (primeCavityLogPotential p) (primeCavityFirstDeriv p σ) σ := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hlt1 : p ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (neg_neg_of_pos hσ)
  have h1mp : 0 < 1 - p ^ (-σ) := sub_pos.mpr hlt1
  have hrpow_eq : ∀ x : ℝ, p ^ (-x) = Real.exp (-x * Real.log p) := fun x => by
    rw [Real.rpow_def_of_pos hp0]; congr 1; ring
  have hd_rpow : HasDerivAt (fun x : ℝ => p ^ (-x)) (-Real.log p * p ^ (-σ)) σ := by
    have hl : HasDerivAt (fun x : ℝ => -x * Real.log p) (-Real.log p) σ := by
      simpa using ((hasDerivAt_id σ).neg).mul_const (Real.log p)
    have he := hl.exp
    have hfun : (fun x : ℝ => Real.exp (-x * Real.log p)) = fun x => p ^ (-x) :=
      funext fun x => (hrpow_eq x).symm
    rw [hfun, ← hrpow_eq σ] at he
    convert he using 1
    ring
  have hd_sub : HasDerivAt (fun x : ℝ => 1 - p ^ (-x)) (Real.log p * p ^ (-σ)) σ := by
    convert (hasDerivAt_const σ (1 : ℝ)).sub hd_rpow using 1
    ring
  have hd_log := (hd_sub.log h1mp.ne').neg
  show HasDerivAt (primeCavityLogPotential p) (primeCavityFirstDeriv p σ) σ
  unfold primeCavityLogPotential primeCavityFirstDeriv
  convert hd_log using 1
  have hpσ_pos : 0 < p ^ σ := Real.rpow_pos_of_pos hp0 σ
  have hpσ_gt1 : 1 < p ^ σ := Real.one_lt_rpow hp hσ
  have hpσ_inv : p ^ (-σ) = (p ^ σ)⁻¹ := Real.rpow_neg hp0.le σ
  rw [hpσ_inv]
  have hne2 : p ^ σ - 1 ≠ 0 := (sub_pos.mpr hpσ_gt1).ne'
  have hne3 : 1 - (p ^ σ)⁻¹ ≠ 0 := by rw [← hpσ_inv]; exact h1mp.ne'
  field_simp [hpσ_pos.ne', hne2, hne3]

theorem primeCavityFirstDeriv_hasDerivAt {p σ : ℝ} (hp : 1 < p) (hσ : 0 < σ) :
    HasDerivAt (primeCavityFirstDeriv p) (primeCavityGeneratorDensity p σ) σ ∧
      0 < primeCavityGeneratorDensity p σ := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hlog : 0 < Real.log p := Real.log_pos hp
  have hpσ_pos : 0 < p ^ σ := Real.rpow_pos_of_pos hp0 σ
  have hpσ_gt1 : 1 < p ^ σ := Real.one_lt_rpow hp hσ
  have hrpow_eq : ∀ x : ℝ, p ^ x = Real.exp (x * Real.log p) := fun x => by
    rw [Real.rpow_def_of_pos hp0]; congr 1; ring
  have hd_rpow : HasDerivAt (fun x : ℝ => p ^ x) (Real.log p * p ^ σ) σ := by
    have hl : HasDerivAt (fun x : ℝ => x * Real.log p) (Real.log p) σ := by
      simpa using (hasDerivAt_id σ).mul_const (Real.log p)
    have he := hl.exp
    have hfun : (fun x : ℝ => Real.exp (x * Real.log p)) = fun x => p ^ x :=
      funext fun x => (hrpow_eq x).symm
    rw [hfun, ← hrpow_eq σ] at he
    convert he using 1
    ring
  have hd_den : HasDerivAt (fun x : ℝ => p ^ x - 1) (Real.log p * p ^ σ) σ :=
    hd_rpow.sub_const 1
  have hden_ne : p ^ σ - 1 ≠ 0 := (sub_pos.mpr hpσ_gt1).ne'
  have hd_div := (hasDerivAt_const σ (-Real.log p)).div hd_den hden_ne
  refine ⟨?_, ?_⟩
  · show HasDerivAt (primeCavityFirstDeriv p) (primeCavityGeneratorDensity p σ) σ
    unfold primeCavityFirstDeriv primeCavityGeneratorDensity
    convert hd_div using 1
    field_simp [hden_ne]
    ring
  · unfold primeCavityGeneratorDensity
    have hden_pos : 0 < (p ^ σ - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hpσ_gt1)
    positivity

theorem primeCavity_firstDeriv_eq_integral_generatorDensity
    {p σ₁ σ₂ : ℝ} (hp : 1 < p) (hσ₁ : 0 < σ₁) (hle : σ₁ ≤ σ₂) :
    primeCavityFirstDeriv p σ₂ - primeCavityFirstDeriv p σ₁ =
      ∫ u in σ₁..σ₂, primeCavityGeneratorDensity p u := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hcont : ContinuousOn (primeCavityGeneratorDensity p) (Set.uIcc σ₁ σ₂) := by
    rw [Set.uIcc_of_le hle]
    unfold primeCavityGeneratorDensity
    have hc_rpow : ContinuousOn (fun u : ℝ => p ^ u) (Set.Icc σ₁ σ₂) :=
      (Continuous.continuousOn (by
        have hfun : (fun u : ℝ => p ^ u) = fun u => Real.exp (u * Real.log p) :=
          funext fun u => by rw [Real.rpow_def_of_pos hp0]; congr 1; ring
        rw [hfun]
        exact Real.continuous_exp.comp (continuous_id.mul continuous_const)))
    refine (continuousOn_const.mul hc_rpow).div ((hc_rpow.sub continuousOn_const).pow 2) ?_
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hσ₁ hu.1
    exact pow_ne_zero 2 (sub_pos.mpr (Real.one_lt_rpow hp hu_pos)).ne'
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => ?_)
    (hcont.intervalIntegrable)
  rw [Set.uIcc_of_le hle] at hu
  exact (primeCavityFirstDeriv_hasDerivAt hp (lt_of_lt_of_le hσ₁ hu.1)).1

theorem primeCavityFirstDeriv_strictMonoOn {p : ℝ} (hp : 1 < p) :
    StrictMonoOn (primeCavityFirstDeriv p) (Set.Ioi 0) := by
  intro u hu v hv huv
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hlog : 0 < Real.log p := Real.log_pos hp
  have hpu : 1 < p ^ u := Real.one_lt_rpow hp hu
  have hpv : 1 < p ^ v := Real.one_lt_rpow hp hv
  have hpuv : p ^ u < p ^ v := Real.rpow_lt_rpow_of_exponent_lt hp huv
  have hdu : 0 < p ^ u - 1 := sub_pos.mpr hpu
  have hdv : 0 < p ^ v - 1 := sub_pos.mpr hpv
  unfold primeCavityFirstDeriv
  rw [neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_left hlog hdu (by linarith)

theorem primeCavityLogPotential_strictConvexOn {p : ℝ} (hp : 1 < p) :
    StrictConvexOn ℝ (Set.Ioi 0) (primeCavityLogPotential p) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hmono := primeCavityFirstDeriv_strictMonoOn hp
  have hcont_d : ∀ c d : ℝ, 0 < c → c ≤ d →
      ContinuousOn (primeCavityFirstDeriv p) (Set.Icc c d) := by
    intro c d hc _
    unfold primeCavityFirstDeriv
    have hc_rpow : ContinuousOn (fun u : ℝ => p ^ u) (Set.Icc c d) :=
      Continuous.continuousOn (by
        have hfun : (fun u : ℝ => p ^ u) = fun u => Real.exp (u * Real.log p) :=
          funext fun u => by rw [Real.rpow_def_of_pos hp0]; congr 1; ring
        rw [hfun]
        exact Real.continuous_exp.comp (continuous_id.mul continuous_const))
    refine continuousOn_const.div (hc_rpow.sub continuousOn_const) fun u hu => ?_
    exact (sub_pos.mpr (Real.one_lt_rpow hp (lt_of_lt_of_le hc hu.1))).ne'
  have haux : ∀ {x y a b : ℝ}, 0 < x → x < y → 0 < a → 0 < b → a + b = 1 →
      primeCavityLogPotential p (a * x + b * y) <
        a * primeCavityLogPotential p x + b * primeCavityLogPotential p y := by
    intro x y a b hx hxy ha hb hab
    let z : ℝ := a * x + b * y
    have hzx : z - x = b * (y - x) := by dsimp [z]; linear_combination x * hab
    have hyz : y - z = a * (y - x) := by dsimp [z]; linear_combination -y * hab
    have hxz : x < z := by linarith [mul_pos hb (sub_pos.mpr hxy)]
    have hzy : z < y := by linarith [mul_pos ha (sub_pos.mpr hxy)]
    have hz_pos : 0 < z := lt_trans hx hxz
    let m₁ : ℝ := (x + z) / 2
    let m₂ : ℝ := (z + y) / 2
    have hxm₁ : x < m₁ := by dsimp [m₁]; linarith
    have hm₁z : m₁ < z := by dsimp [m₁]; linarith
    have hzm₂ : z < m₂ := by dsimp [m₂]; linarith
    have hm₂y : m₂ < y := by dsimp [m₂]; linarith
    have hftc1 : primeCavityLogPotential p z - primeCavityLogPotential p x =
        ∫ u in x..z, primeCavityFirstDeriv p u := by
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => primeCavityLogPotential_hasDerivAt hp (by
          rw [Set.uIcc_of_le hxz.le] at hu; exact lt_of_lt_of_le hx hu.1))
        ((ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le hxz.le]; exact hcont_d x z hx hxz.le)))
    have hftc2 : primeCavityLogPotential p y - primeCavityLogPotential p z =
        ∫ u in z..y, primeCavityFirstDeriv p u := by
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => primeCavityLogPotential_hasDerivAt hp (by
          rw [Set.uIcc_of_le hzy.le] at hu; exact lt_of_lt_of_le hz_pos hu.1))
        ((ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le hzy.le]; exact hcont_d z y hz_pos hzy.le)))
    have hsplit1 : (∫ u in x..z, primeCavityFirstDeriv p u) =
        (∫ u in x..m₁, primeCavityFirstDeriv p u) +
          (∫ u in m₁..z, primeCavityFirstDeriv p u) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le hxm₁.le]; exact hcont_d x m₁ hx hxm₁.le))
        (ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le hm₁z.le]; exact hcont_d m₁ z (lt_trans hx hxm₁) hm₁z.le))).symm
    have hle1a : (∫ u in x..m₁, primeCavityFirstDeriv p u) ≤
        (m₁ - x) * primeCavityFirstDeriv p m₁ := by
      have hc := intervalIntegral.integral_mono_on hxm₁.le
        (ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le hxm₁.le]; exact hcont_d x m₁ hx hxm₁.le))
        (intervalIntegrable_const (μ := volume)) fun u hu => by
          rcases eq_or_lt_of_le hu.2 with rfl | hlt
          · exact le_rfl
          · exact (hmono (lt_of_lt_of_le hx hu.1) (lt_trans hx hxm₁) hlt).le
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hc
    have hle1b : (∫ u in m₁..z, primeCavityFirstDeriv p u) ≤
        (z - m₁) * primeCavityFirstDeriv p z := by
      have hc := intervalIntegral.integral_mono_on hm₁z.le
        (ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le hm₁z.le]; exact hcont_d m₁ z (lt_trans hx hxm₁) hm₁z.le))
        (intervalIntegrable_const (μ := volume)) fun u hu => by
          rcases eq_or_lt_of_le hu.2 with rfl | hlt
          · exact le_rfl
          · exact (hmono (lt_of_lt_of_le (lt_trans hx hxm₁) hu.1) hz_pos hlt).le
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hc
    have hdm₁z : primeCavityFirstDeriv p m₁ < primeCavityFirstDeriv p z :=
      hmono (lt_trans hx hxm₁) hz_pos hm₁z
    have hlt_left : primeCavityLogPotential p z - primeCavityLogPotential p x <
        (z - x) * primeCavityFirstDeriv p z := by
      have hpos_m1 : 0 < m₁ - x := sub_pos.mpr hxm₁
      have hsum_len : (m₁ - x) + (z - m₁) = z - x := by ring
      calc primeCavityLogPotential p z - primeCavityLogPotential p x
          = (∫ u in x..m₁, primeCavityFirstDeriv p u) +
              (∫ u in m₁..z, primeCavityFirstDeriv p u) := hftc1.trans hsplit1
        _ ≤ (m₁ - x) * primeCavityFirstDeriv p m₁ +
              (z - m₁) * primeCavityFirstDeriv p z := add_le_add hle1a hle1b
        _ < (m₁ - x) * primeCavityFirstDeriv p z +
              (z - m₁) * primeCavityFirstDeriv p z := by
              nlinarith [mul_lt_mul_of_pos_left hdm₁z hpos_m1]
        _ = (z - x) * primeCavityFirstDeriv p z := by rw [← add_mul, hsum_len]
    have hsplit2 : (∫ u in z..y, primeCavityFirstDeriv p u) =
        (∫ u in z..m₂, primeCavityFirstDeriv p u) +
          (∫ u in m₂..y, primeCavityFirstDeriv p u) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le hzm₂.le]; exact hcont_d z m₂ hz_pos hzm₂.le))
        (ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le hm₂y.le]; exact hcont_d m₂ y (lt_trans hz_pos hzm₂) hm₂y.le))).symm
    have hge2a : (m₂ - z) * primeCavityFirstDeriv p z ≤
        (∫ u in z..m₂, primeCavityFirstDeriv p u) := by
      have hc := intervalIntegral.integral_mono_on hzm₂.le
        (intervalIntegrable_const (μ := volume))
        (ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le hzm₂.le]; exact hcont_d z m₂ hz_pos hzm₂.le))
        fun u hu => by
          rcases eq_or_lt_of_le hu.1 with rfl | hlt
          · exact le_rfl
          · exact (hmono hz_pos (lt_trans hz_pos hlt) hlt).le
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hc
    have hge2b : (y - m₂) * primeCavityFirstDeriv p m₂ ≤
        (∫ u in m₂..y, primeCavityFirstDeriv p u) := by
      have hc := intervalIntegral.integral_mono_on hm₂y.le
        (intervalIntegrable_const (μ := volume))
        (ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le hm₂y.le]; exact hcont_d m₂ y (lt_trans hz_pos hzm₂) hm₂y.le))
        fun u hu => by
          rcases eq_or_lt_of_le hu.1 with rfl | hlt
          · exact le_rfl
          · exact (hmono (lt_trans hz_pos hzm₂) (lt_trans (lt_trans hz_pos hzm₂) hlt) hlt).le
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hc
    have hdzm₂ : primeCavityFirstDeriv p z < primeCavityFirstDeriv p m₂ :=
      hmono hz_pos (lt_trans hz_pos hzm₂) hzm₂
    have hlt_right : (y - z) * primeCavityFirstDeriv p z <
        primeCavityLogPotential p y - primeCavityLogPotential p z := by
      have hpos_m2 : 0 < y - m₂ := sub_pos.mpr hm₂y
      have hsum_len : (m₂ - z) + (y - m₂) = y - z := by ring
      calc (y - z) * primeCavityFirstDeriv p z
          = (m₂ - z) * primeCavityFirstDeriv p z +
              (y - m₂) * primeCavityFirstDeriv p z := by rw [← add_mul, hsum_len]
        _ < (m₂ - z) * primeCavityFirstDeriv p z +
              (y - m₂) * primeCavityFirstDeriv p m₂ := by
              nlinarith [mul_lt_mul_of_pos_left hdzm₂ hpos_m2]
        _ ≤ (∫ u in z..m₂, primeCavityFirstDeriv p u) +
              (∫ u in m₂..y, primeCavityFirstDeriv p u) := add_le_add hge2a hge2b
        _ = primeCavityLogPotential p y - primeCavityLogPotential p z :=
              (hftc2.trans hsplit2).symm
    have hmul_a := mul_lt_mul_of_pos_left hlt_left ha
    have hmul_b := mul_lt_mul_of_pos_left hlt_right hb
    rw [hzx] at hmul_a
    rw [hyz] at hmul_b
    have hmid : a * (b * (y - x) * primeCavityFirstDeriv p z) =
        b * (a * (y - x) * primeCavityFirstDeriv p z) := by ring
    have hcomb : a * (primeCavityLogPotential p z - primeCavityLogPotential p x) <
        b * (primeCavityLogPotential p y - primeCavityLogPotential p z) :=
      lt_trans (hmul_a.trans_eq hmid) hmul_b
    have hz_comb : (a + b) * primeCavityLogPotential p z = primeCavityLogPotential p z := by
      rw [hab, one_mul]
    dsimp [z] at hz_comb hcomb
    linarith
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact haux hx hlt ha hb hab
  · rw [add_comm (a * x), add_comm (a * primeCavityLogPotential p x)]
    exact haux hy hgt hb ha (by linarith)

theorem prime_log_extreme_indecomposable {p a b : ℕ}
    (hp : Nat.Prime p) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hlog : Real.log (p : ℝ) = Real.log (a : ℝ) + Real.log (b : ℝ)) :
    a = 1 ∨ b = 1 := by
  have ha_pos : 0 < (a : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ha)
  have hb_pos : 0 < (b : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hb)
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [← Real.log_mul ha_pos.ne' hb_pos.ne'] at hlog
  have hexp := congrArg Real.exp hlog
  rw [Real.exp_log hp_pos, Real.exp_log (mul_pos ha_pos hb_pos)] at hexp
  have hmul : p = a * b := by exact_mod_cast hexp
  rcases hp.eq_one_or_self_of_dvd a ⟨b, hmul⟩ with h1 | hself
  · left; exact h1
  · right
    subst hself
    have ha0 : 0 < a := hp.pos
    nlinarith

theorem primeEcho_support_function_tropical_limit
    {m : ℕ} (w ω : Fin m → ℝ) (hw : ∀ a, 0 < w a)
    (a₀ : Fin m) (hmin : ∀ a, ω a₀ ≤ ω a) :
    Filter.Tendsto
      (fun σ : ℝ => -Real.log (∑ a : Fin m, w a * Real.exp (-σ * ω a)) / σ)
      Filter.atTop (nhds (ω a₀)) := by
  let W : ℝ := ∑ a : Fin m, w a
  have hW_pos : 0 < W :=
    lt_of_lt_of_le (hw a₀) (Finset.single_le_sum (fun a _ => (hw a).le) (Finset.mem_univ a₀))
  have hlo : ∀ᶠ σ : ℝ in Filter.atTop,
      ω a₀ - Real.log W / σ ≤
        -Real.log (∑ a : Fin m, w a * Real.exp (-σ * ω a)) / σ := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with σ hσ
    have hsum_pos : 0 < ∑ a : Fin m, w a * Real.exp (-σ * ω a) :=
      lt_of_lt_of_le (mul_pos (hw a₀) (Real.exp_pos _))
        (Finset.single_le_sum (fun a _ => mul_nonneg (hw a).le (Real.exp_pos _).le)
          (Finset.mem_univ a₀))
    have hsum_le : ∑ a : Fin m, w a * Real.exp (-σ * ω a) ≤ W * Real.exp (-σ * ω a₀) := by
      dsimp [W]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hw a).le
      nlinarith [hmin a]
    have hlog_le : Real.log (∑ a : Fin m, w a * Real.exp (-σ * ω a)) ≤ Real.log W - σ * ω a₀ := by
      have h1 := Real.log_le_log hsum_pos hsum_le
      rw [Real.log_mul hW_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith
    have hneg : σ * ω a₀ - Real.log W ≤ -Real.log (∑ a : Fin m, w a * Real.exp (-σ * ω a)) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hneg hσ.le
    have hL : (σ * ω a₀ - Real.log W) / σ = ω a₀ - Real.log W / σ := by
      field_simp [hσ.ne']
    rwa [hL] at hdiv
  have hhi : ∀ᶠ σ : ℝ in Filter.atTop,
      -Real.log (∑ a : Fin m, w a * Real.exp (-σ * ω a)) / σ ≤
        ω a₀ - Real.log (w a₀) / σ := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with σ hσ
    have hsum_ge : w a₀ * Real.exp (-σ * ω a₀) ≤ ∑ a : Fin m, w a * Real.exp (-σ * ω a) :=
      Finset.single_le_sum (f := fun a => w a * Real.exp (-σ * ω a))
        (fun a _ => mul_nonneg (hw a).le (Real.exp_pos _).le) (Finset.mem_univ a₀)
    have hlog_ge : Real.log (w a₀) - σ * ω a₀ ≤ Real.log (∑ a : Fin m, w a * Real.exp (-σ * ω a)) := by
      have h1 := Real.log_le_log (mul_pos (hw a₀) (Real.exp_pos _)) hsum_ge
      rw [Real.log_mul (hw a₀).ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith
    have hneg : -Real.log (∑ a : Fin m, w a * Real.exp (-σ * ω a)) ≤ σ * ω a₀ - Real.log (w a₀) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hneg hσ.le
    have hR : (σ * ω a₀ - Real.log (w a₀)) / σ = ω a₀ - Real.log (w a₀) / σ := by
      field_simp [hσ.ne']
    rwa [hR] at hdiv
  have hlim_lo : Filter.Tendsto (fun σ : ℝ => ω a₀ - Real.log W / σ) Filter.atTop (nhds (ω a₀)) := by
    have h0 : Filter.Tendsto (fun σ : ℝ => Real.log W / σ) Filter.atTop (nhds (0 : ℝ)) :=
      (tendsto_const_nhds (x := Real.log W)).div_atTop Filter.tendsto_id
    simpa only [sub_zero] using (tendsto_const_nhds (x := ω a₀)).sub h0
  have hlim_hi : Filter.Tendsto (fun σ : ℝ => ω a₀ - Real.log (w a₀) / σ)
      Filter.atTop (nhds (ω a₀)) := by
    have h0 : Filter.Tendsto (fun σ : ℝ => Real.log (w a₀) / σ) Filter.atTop (nhds (0 : ℝ)) :=
      (tendsto_const_nhds (x := Real.log (w a₀))).div_atTop Filter.tendsto_id
    simpa only [sub_zero] using (tendsto_const_nhds (x := ω a₀)).sub h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := fun σ : ℝ => -Real.log (∑ a : Fin m, w a * Real.exp (-σ * ω a)) / σ)
    hlim_lo hlim_hi hlo hhi

end GeneratorSpectralDensityIntegralAndPrimeConvexGeometry

end InfoGeometry.Physics.PrimeDrumScatteringAndConvexGenerator

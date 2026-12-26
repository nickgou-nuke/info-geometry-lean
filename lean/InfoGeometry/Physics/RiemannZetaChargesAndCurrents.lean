/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.IsPrimePow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.RiemannZetaChargesAndCurrents

open MeasureTheory

section ComplexLogarithmicMaxwellDuality

def electricField (G : ℂ → ℂ) (s : ℂ) : ℝ × ℝ :=
  ((G s).re, -(G s).im)

def magneticField (G : ℂ → ℂ) (s : ℂ) : ℝ × ℝ :=
  ((G s).im, (G s).re)

theorem electric_magnetic_orthogonal_and_equinorm (G : ℂ → ℂ) (s : ℂ) :
    (electricField G s).1 * (magneticField G s).1 +
        (electricField G s).2 * (magneticField G s).2 = 0 ∧
      (electricField G s).1 ^ 2 + (electricField G s).2 ^ 2 =
        (magneticField G s).1 ^ 2 + (magneticField G s).2 ^ 2 := by
  unfold electricField magneticField
  exact ⟨by ring, by ring⟩

private theorem hasDerivAt_real_line_re {G : ℂ → ℂ} {G' s₀ : ℂ} (hG : HasDerivAt G G' s₀) :
    HasDerivAt (fun σ : ℝ => (G ((σ : ℂ) + (s₀.im : ℂ) * Complex.I)).re) G'.re s₀.re := by
  have hGR : HasFDerivAt G
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) G').restrictScalars ℝ) s₀ :=
    hG.hasFDerivAt.restrictScalars ℝ
  have hs₀ : (s₀.re : ℂ) + (s₀.im : ℂ) * Complex.I = s₀ := Complex.re_add_im s₀
  rw [← hs₀] at hGR
  have hg₁ : HasDerivAt (fun σ : ℝ => (σ : ℂ) + (s₀.im : ℂ) * Complex.I) (1 : ℂ) s₀.re :=
    (Complex.ofRealCLM.hasDerivAt (x := s₀.re)).add_const ((s₀.im : ℂ) * Complex.I)
  have hd₁ : HasDerivAt (fun σ : ℝ => G ((σ : ℂ) + (s₀.im : ℂ) * Complex.I)) G' s₀.re :=
    (hGR.comp_hasDerivAt s₀.re hg₁).congr_deriv (by
      change (1 : ℂ) • G' = G'
      exact one_smul ℂ G')
  exact (Complex.reCLM.hasFDerivAt (x := G ((s₀.re : ℂ) + (s₀.im : ℂ) * Complex.I))).comp_hasDerivAt
    s₀.re hd₁

private theorem hasDerivAt_imag_line_im {G : ℂ → ℂ} {G' s₀ : ℂ} (hG : HasDerivAt G G' s₀) :
    HasDerivAt (fun t : ℝ => (G ((s₀.re : ℂ) + (t : ℂ) * Complex.I)).im) G'.re s₀.im := by
  have hGR : HasFDerivAt G
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) G').restrictScalars ℝ) s₀ :=
    hG.hasFDerivAt.restrictScalars ℝ
  have hs₀ : (s₀.re : ℂ) + (s₀.im : ℂ) * Complex.I = s₀ := Complex.re_add_im s₀
  rw [← hs₀] at hGR
  have hg₂ : HasDerivAt (fun t : ℝ => (s₀.re : ℂ) + (t : ℂ) * Complex.I) Complex.I s₀.im :=
    (((Complex.ofRealCLM.hasDerivAt (x := s₀.im)).mul_const Complex.I).const_add
      (s₀.re : ℂ)).congr_deriv (by simp)
  have hd₂ : HasDerivAt (fun t : ℝ => G ((s₀.re : ℂ) + (t : ℂ) * Complex.I))
      (Complex.I * G') s₀.im :=
    (hGR.comp_hasDerivAt s₀.im hg₂).congr_deriv (by
      change Complex.I • G' = Complex.I * G'
      exact smul_eq_mul Complex.I G')
  have hc :=
    (Complex.imCLM.hasFDerivAt (x := G ((s₀.re : ℂ) + (s₀.im : ℂ) * Complex.I))).comp_hasDerivAt
      s₀.im hd₂
  exact hc.congr_deriv (by simp)

theorem vacuum_gauss_and_ampere_away_from_sources {G : ℂ → ℂ} {G' s₀ : ℂ}
    (hG : HasDerivAt G G' s₀) :
    HasDerivAt (fun σ : ℝ => (electricField G ((σ : ℂ) + (s₀.im : ℂ) * Complex.I)).1) G'.re s₀.re ∧
      HasDerivAt (fun t : ℝ => (electricField G ((s₀.re : ℂ) + (t : ℂ) * Complex.I)).2) (-G'.re) s₀.im ∧
      HasDerivAt (fun σ : ℝ => (magneticField G ((σ : ℂ) + (s₀.im : ℂ) * Complex.I)).2) G'.re s₀.re ∧
      HasDerivAt (fun t : ℝ => (magneticField G ((s₀.re : ℂ) + (t : ℂ) * Complex.I)).1) G'.re s₀.im ∧
      (G'.re + (-G'.re) = 0) ∧
      (G'.re - G'.re = 0) :=
  ⟨hasDerivAt_real_line_re hG, (hasDerivAt_imag_line_im hG).neg,
   hasDerivAt_real_line_re hG, hasDerivAt_imag_line_im hG, by ring, by ring⟩

end ComplexLogarithmicMaxwellDuality

section QuantizedPointChargesAndVortexCurrents

def pointSourceField (q : ℝ) (s₀ s : ℂ) : ℂ :=
  (q : ℂ) / (s - s₀)

def circleContour (s₀ : ℂ) (R θ : ℝ) : ℂ :=
  s₀ + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

def circleOutwardNormal (θ : ℝ) : ℝ × ℝ :=
  (Real.cos θ, Real.sin θ)

def circleTangent (θ : ℝ) : ℝ × ℝ :=
  (-Real.sin θ, Real.cos θ)

theorem pointSource_gauss_charge_and_ampere_vortex_current
    (q : ℝ) (s₀ : ℂ) {R : ℝ} (hR : 0 < R) :
    let G := pointSourceField q s₀
    let E := fun θ => electricField G (circleContour s₀ R θ)
    let B := fun θ => magneticField G (circleContour s₀ R θ)
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((E θ).1 * (circleOutwardNormal θ).1 + (E θ).2 * (circleOutwardNormal θ).2) * R) =
      2 * Real.pi * q ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((E θ).1 * (circleTangent θ).1 + (E θ).2 * (circleTangent θ).2) * R) = 0 ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((B θ).1 * (circleTangent θ).1 + (B θ).2 * (circleTangent θ).2) * R) =
      2 * Real.pi * q ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((B θ).1 * (circleOutwardNormal θ).1 + (B θ).2 * (circleOutwardNormal θ).2) * R) = 0 := by
  intro G E B
  have hR_C : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hG_eval : ∀ θ : ℝ, G (circleContour s₀ R θ) =
      (((q / R) * Real.cos θ : ℝ) : ℂ) - (((q / R) * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    intro θ
    dsimp [G, pointSourceField, circleContour]
    rw [add_sub_cancel_left, div_mul_eq_div_div, div_eq_mul_inv ((q : ℂ) / (R : ℂ)),
      ← Complex.exp_neg]
    have hqR : (q : ℂ) / (R : ℂ) = ((q / R : ℝ) : ℂ) := by push_cast; rfl
    rw [hqR]
    apply Complex.ext
    · simp [Complex.exp_re, Complex.exp_im, Complex.cos_ofReal_re]
    · simp [Complex.exp_re, Complex.exp_im, Complex.sin_ofReal_re]
  have hE : ∀ θ : ℝ, E θ = ((q / R) * Real.cos θ, (q / R) * Real.sin θ) := by
    intro θ
    dsimp [E, electricField]
    rw [hG_eval θ]
    ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have hB : ∀ θ : ℝ, B θ = (-((q / R) * Real.sin θ), (q / R) * Real.cos θ) := by
    intro θ
    dsimp [B, magneticField]
    rw [hG_eval θ]
    ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have hEn : (fun θ : ℝ => ((E θ).1 * (circleOutwardNormal θ).1 +
        (E θ).2 * (circleOutwardNormal θ).2) * R) = fun _ => q := by
    funext θ
    rw [hE θ]
    dsimp [circleOutwardNormal]
    have h1 : ((q / R) * Real.cos θ * Real.cos θ + (q / R) * Real.sin θ * Real.sin θ) * R =
        ((q / R) * R) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    rw [h1, div_mul_cancel₀ q hR.ne', Real.cos_sq_add_sin_sq, mul_one]
  have hEt : (fun θ : ℝ => ((E θ).1 * (circleTangent θ).1 +
        (E θ).2 * (circleTangent θ).2) * R) = fun _ => 0 := by
    funext θ; rw [hE θ]; dsimp [circleTangent]; ring
  have hBt : (fun θ : ℝ => ((B θ).1 * (circleTangent θ).1 +
        (B θ).2 * (circleTangent θ).2) * R) = fun _ => q := by
    funext θ
    rw [hB θ]
    dsimp [circleTangent]
    have h1 : (-((q / R) * Real.sin θ) * -Real.sin θ + (q / R) * Real.cos θ * Real.cos θ) * R =
        ((q / R) * R) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    rw [h1, div_mul_cancel₀ q hR.ne', Real.cos_sq_add_sin_sq, mul_one]
  have hBn : (fun θ : ℝ => ((B θ).1 * (circleOutwardNormal θ).1 +
        (B θ).2 * (circleOutwardNormal θ).2) * R) = fun _ => 0 := by
    funext θ; rw [hB θ]; dsimp [circleOutwardNormal]; ring
  rw [hEn, hEt, hBt, hBn]
  simp [intervalIntegral.integral_const, smul_eq_mul]

def meromorphicChargeCurrentField {M K : ℕ}
    (zeros : Fin M → ℂ) (poles : Fin K → ℂ) (s : ℂ) : ℂ :=
  (∑ i : Fin M, pointSourceField 1 (zeros i) s) +
    (∑ j : Fin K, pointSourceField (-1) (poles j) s)

theorem meromorphicField_superposition {M K : ℕ}
    (zeros : Fin M → ℂ) (poles : Fin K → ℂ) (s : ℂ) :
    (electricField (meromorphicChargeCurrentField zeros poles) s).1 =
        (∑ i : Fin M, (electricField (pointSourceField 1 (zeros i)) s).1) +
          (∑ j : Fin K, (electricField (pointSourceField (-1) (poles j)) s).1) ∧
      (magneticField (meromorphicChargeCurrentField zeros poles) s).2 =
        (∑ i : Fin M, (magneticField (pointSourceField 1 (zeros i)) s).2) +
          (∑ j : Fin K, (magneticField (pointSourceField (-1) (poles j)) s).2) := by
  unfold meromorphicChargeCurrentField electricField magneticField
  simp [Complex.re_sum]

end QuantizedPointChargesAndVortexCurrents

section ExactZetaChargeInventory

def criticalMirror (s : ℂ) : ℂ :=
  1 - star s

theorem completedZeta_pole_charges_at_zero_and_one :
    Differentiable ℂ completedRiemannZeta₀ ∧
      criticalMirror 0 = 1 ∧
      criticalMirror 1 = 0 ∧
      ∀ s : ℂ, completedRiemannZeta s = completedRiemannZeta₀ s - 1 / s - 1 / (1 - s) := by
  refine ⟨differentiable_completedZeta₀, ?_, ?_, completedRiemannZeta_eq⟩
  · simp [criticalMirror]
  · simp [criticalMirror]

theorem zeta_trivial_zero_charges_at_negative_even_integers (n : ℕ) :
    riemannZeta (-2 * ((n : ℂ) + 1)) = 0 :=
  riemannZeta_neg_two_mul_nat_add_one n

theorem completedZeta_criticalMirror_conj (s : ℂ) :
    completedRiemannZeta (criticalMirror s) = star (completedRiemannZeta s) := by
  unfold criticalMirror
  have h1 : 1 - star s = 1 - (starRingEnd ℂ) s := rfl
  rw [h1, ← map_one (starRingEnd ℂ), ← map_sub, completedRiemannZeta_conj,
    completedRiemannZeta_one_sub]
  rfl

theorem completedZeta_nontrivial_zero_quartet_charges {ρ : ℂ}
    (hρ : completedRiemannZeta ρ = 0) :
    completedRiemannZeta (star ρ) = 0 ∧
      completedRiemannZeta (1 - ρ) = 0 ∧
      completedRiemannZeta (criticalMirror ρ) = 0 ∧
      (criticalMirror ρ = ρ ↔ ρ.re = 1 / 2) := by
  have h1 : completedRiemannZeta (star ρ) = 0 := by
    change completedRiemannZeta ((starRingEnd ℂ) ρ) = 0
    rw [completedRiemannZeta_conj, hρ, map_zero]
  have h2 : completedRiemannZeta (1 - ρ) = 0 := by
    rw [completedRiemannZeta_one_sub, hρ]
  have h3 : completedRiemannZeta (criticalMirror ρ) = 0 := by
    rw [completedZeta_criticalMirror_conj, hρ, star_zero]
  have hfix : criticalMirror ρ = ρ ↔ ρ.re = 1 / 2 := by
    constructor
    · intro h
      have hre := congrArg Complex.re h
      simp only [criticalMirror, Complex.sub_re, Complex.one_re, Complex.star_def,
        Complex.conj_re] at hre
      linarith
    · intro hre
      apply Complex.ext <;> simp [criticalMirror, hre]; norm_num
  exact ⟨h1, h2, h3, hfix⟩

end ExactZetaChargeInventory

section PrimePowerHarmonicCurrentsInRightHalfPlane

theorem zeta_negLogDeriv_eq_primePower_LSeries_current {s : ℂ} (hs : 1 < s.re) :
    -deriv riemannZeta s / riemannZeta s =
      LSeries (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) s :=
  (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs).symm

theorem primePower_current_term_support {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) s n ≠ 0 ↔
      IsPrimePow n := by
  rw [LSeries.term_of_ne_zero hn]
  have hden : (n : ℂ) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
    exact Complex.exp_ne_zero _
  rw [div_ne_zero_iff, and_iff_left hden, Ne, Complex.ofReal_eq_zero,
    ← Ne, ArithmeticFunction.vonMangoldt_ne_zero_iff]

def primePowerCurrentMode (n : ℕ) (σ t : ℝ) : ℝ × ℝ :=
  (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log (n : ℝ)),
   ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * Real.sin (t * Real.log (n : ℝ)))

theorem primePower_LSeries_term_eq_harmonic_current {n : ℕ} (hn : n ≠ 0) (σ t : ℝ) :
    let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let term := LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) s n
    term.re = (primePowerCurrentMode n σ t).1 ∧
      -term.im = (primePowerCurrentMode n σ t).2 := by
  intro s term
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hterm : term = (ArithmeticFunction.vonMangoldt n : ℂ) *
      Complex.exp (-((Real.log (n : ℝ) : ℂ) * s)) := by
    dsimp [term]
    rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv,
      Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), ← Complex.exp_neg]
    have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
      have hc : (n : ℂ) = ((n : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, ← Complex.ofReal_log (Nat.cast_nonneg n)]
    rw [hlog]
  have hexp_re : (Complex.exp (-((Real.log (n : ℝ) : ℂ) * s))).re =
      (n : ℝ) ^ (-σ) * Real.cos (t * Real.log (n : ℝ)) := by
    rw [Complex.exp_re]
    have hre : (-((Real.log (n : ℝ) : ℂ) * s)).re = Real.log (n : ℝ) * (-σ) := by
      simp only [s, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have him : (-((Real.log (n : ℝ) : ℂ) * s)).im = -(t * Real.log (n : ℝ)) := by
      simp only [s, Complex.neg_im, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre, him, Real.cos_neg, ← Real.rpow_def_of_pos hn_pos]
  have hexp_im : (Complex.exp (-((Real.log (n : ℝ) : ℂ) * s))).im =
      -((n : ℝ) ^ (-σ) * Real.sin (t * Real.log (n : ℝ))) := by
    rw [Complex.exp_im]
    have hre : (-((Real.log (n : ℝ) : ℂ) * s)).re = Real.log (n : ℝ) * (-σ) := by
      simp only [s, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have him : (-((Real.log (n : ℝ) : ℂ) * s)).im = -(t * Real.log (n : ℝ)) := by
      simp only [s, Complex.neg_im, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre, him, Real.sin_neg, ← Real.rpow_def_of_pos hn_pos, mul_neg]
  rw [hterm]
  refine ⟨?_, ?_⟩
  · rw [Complex.re_ofReal_mul, hexp_re]
    unfold primePowerCurrentMode
    ring
  · rw [Complex.im_ofReal_mul, hexp_im]
    unfold primePowerCurrentMode
    ring

theorem primePowerCurrentMode_divergence_and_curl_free {n : ℕ} (hn : n ≠ 0) (σ t : ℝ) :
    let J := primePowerCurrentMode n
    let ω := Real.log (n : ℝ)
    let A := ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)
    HasDerivAt (fun x => (J x t).1) (-ω * A * Real.cos (t * ω)) σ ∧
      HasDerivAt (fun y => (J σ y).2) (ω * A * Real.cos (t * ω)) t ∧
      HasDerivAt (fun x => (J x t).2) (-ω * A * Real.sin (t * ω)) σ ∧
      HasDerivAt (fun y => (J σ y).1) (-ω * A * Real.sin (t * ω)) t ∧
      (-ω * A * Real.cos (t * ω) + ω * A * Real.cos (t * ω) = 0) ∧
      (-ω * A * Real.sin (t * ω) - (-ω * A * Real.sin (t * ω)) = 0) := by
  intro J ω A
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hrpow_eq : ∀ x : ℝ, (n : ℝ) ^ (-x) = Real.exp (-x * ω) := fun x => by
    rw [Real.rpow_def_of_pos hn_pos]
    congr 1; dsimp [ω]; ring
  have hd_exp : HasDerivAt (fun x : ℝ => (n : ℝ) ^ (-x)) (-ω * (n : ℝ) ^ (-σ)) σ := by
    have hl : HasDerivAt (fun x : ℝ => -x * ω) (-ω) σ := by
      simpa using ((hasDerivAt_id σ).neg).mul_const ω
    have he := hl.exp
    have hfun : (fun x : ℝ => Real.exp (-x * ω)) = fun x : ℝ => (n : ℝ) ^ (-x) := by
      funext x; exact (hrpow_eq x).symm
    rw [hfun, ← hrpow_eq σ] at he
    convert he using 1
    ring
  have hd_cos : HasDerivAt (fun y : ℝ => Real.cos (y * ω)) (-ω * Real.sin (t * ω)) t := by
    have hl : HasDerivAt (fun y : ℝ => y * ω) ω t := by
      simpa using (hasDerivAt_id t).mul_const ω
    convert (Real.hasDerivAt_cos (t * ω)).comp t hl using 1
    · funext y; simp
    · ring
  have hd_sin : HasDerivAt (fun y : ℝ => Real.sin (y * ω)) (ω * Real.cos (t * ω)) t := by
    have hl : HasDerivAt (fun y : ℝ => y * ω) ω t := by
      simpa using (hasDerivAt_id t).mul_const ω
    convert (Real.hasDerivAt_sin (t * ω)).comp t hl using 1
    · funext y; simp
    · ring
  have h1 : HasDerivAt (fun x => (J x t).1) (-ω * A * Real.cos (t * ω)) σ := by
    have hm := (hd_exp.const_mul (ArithmeticFunction.vonMangoldt n)).mul_const (Real.cos (t * ω))
    convert hm using 1
    · funext x; simp [J, primePowerCurrentMode, ω]
    · dsimp [A]; ring
  have h2 : HasDerivAt (fun y => (J σ y).2) (ω * A * Real.cos (t * ω)) t := by
    have hm := hd_sin.const_mul A
    convert hm using 1
    · funext y; simp [J, primePowerCurrentMode, A, ω]
    · ring
  have h3 : HasDerivAt (fun x => (J x t).2) (-ω * A * Real.sin (t * ω)) σ := by
    have hm := (hd_exp.const_mul (ArithmeticFunction.vonMangoldt n)).mul_const (Real.sin (t * ω))
    convert hm using 1
    · funext x; simp [J, primePowerCurrentMode, ω]
    · dsimp [A]; ring
  have h4 : HasDerivAt (fun y => (J σ y).1) (-ω * A * Real.sin (t * ω)) t := by
    have hm := hd_cos.const_mul A
    convert hm using 1
    · funext y; simp [J, primePowerCurrentMode, A, ω]
    · ring
  exact ⟨h1, h2, h3, h4, by ring, by ring⟩

end PrimePowerHarmonicCurrentsInRightHalfPlane

section CriticalLineTangentialElectricAndPerpendicularMagneticCurrent

theorem mirrorSymmetric_deriv_purely_imaginary_on_criticalLine
    {F : ℂ → ℂ} (hmir : ∀ s : ℂ, F (criticalMirror s) = star (F s))
    (t : ℝ) {F' : ℂ}
    (hd : HasDerivAt F F' ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) :
    (F ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)).im = 0 ∧ F'.re = 0 := by
  let γ : ℝ → ℂ := fun τ => (1 / 2 : ℂ) + (τ : ℂ) * Complex.I
  have him_zero : ∀ τ : ℝ, (F (γ τ)).im = 0 := by
    intro τ
    have hfix : criticalMirror (γ τ) = γ τ := by
      apply Complex.ext <;> simp [criticalMirror, γ]; norm_num
    have hc := hmir (γ τ)
    rw [hfix] at hc
    have hi := congrArg Complex.im hc
    rw [Complex.star_def, Complex.conj_im] at hi
    linarith
  have hdFR : HasFDerivAt F
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) F').restrictScalars ℝ) (γ t) :=
    hd.hasFDerivAt.restrictScalars ℝ
  have hγ : HasDerivAt γ Complex.I t := by
    have h1 : HasDerivAt (fun τ : ℝ => (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) τ)
        ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ) 1) t := Complex.ofRealCLM.hasDerivAt
    simpa [γ] using (h1.mul_const Complex.I).const_add (1 / 2 : ℂ)
  have hd_comp : HasDerivAt (fun τ : ℝ => F (γ τ)) (Complex.I * F') t :=
    (hdFR.comp_hasDerivAt t hγ).congr_deriv (by
      change (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) F') Complex.I = Complex.I * F'
      simp [one_apply_eq_self])
  have hd_im : HasDerivAt (fun τ : ℝ => (F (γ τ)).im) (Complex.I * F').im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd_comp
  have hd_const : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
  have hd_im' : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (Complex.I * F').im t := by
    simpa [funext him_zero] using hd_im
  have hre : (Complex.I * F').im = 0 := hd_im'.unique hd_const
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, one_mul, zero_mul] at hre
  exact ⟨him_zero t, by linarith⟩

theorem completedZeta_criticalLine_zero_normal_electric_pure_perpendicular_magnetic (t : ℝ) :
    let s₀ : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    let G : ℂ → ℂ := fun s => deriv completedRiemannZeta s / completedRiemannZeta s
    (completedRiemannZeta s₀).im = 0 ∧
      (deriv completedRiemannZeta s₀).re = 0 ∧
      (electricField G s₀).1 = 0 ∧
      (magneticField G s₀).2 = 0 := by
  intro s₀ G
  have hs0 : s₀ ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [s₀] at hre
  have hs1 : s₀ ≠ 1 := by
    intro h1
    have hre := congrArg Complex.re h1
    simp [s₀] at hre
  have hd : HasDerivAt completedRiemannZeta (deriv completedRiemannZeta s₀) s₀ :=
    (differentiableAt_completedZeta hs0 hs1).hasDerivAt
  obtain ⟨him, hre⟩ :=
    mirrorSymmetric_deriv_purely_imaginary_on_criticalLine completedZeta_criticalMirror_conj t hd
  have him' : (completedRiemannZeta s₀).im = 0 := him
  have hquot_re : (G s₀).re = 0 := by
    dsimp [G]
    have hval : completedRiemannZeta s₀ = ((completedRiemannZeta s₀).re : ℂ) := by
      apply Complex.ext <;> simp [him']
    rw [hval, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, hre,
      mul_zero]
  exact ⟨him', hre, hquot_re, hquot_re⟩

end CriticalLineTangentialElectricAndPerpendicularMagneticCurrent

end InfoGeometry.Physics.RiemannZetaChargesAndCurrents

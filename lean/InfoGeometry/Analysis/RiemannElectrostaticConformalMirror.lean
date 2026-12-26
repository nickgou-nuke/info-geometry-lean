/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Analysis.RiemannElectrostaticConformalMirror

section ConformalGridAndCauchyRiemannElectrostatics

def CauchyRiemannAt (uσ ut vσ vt : ℝ) : Prop :=
  uσ = vt ∧ ut = -vσ

theorem holomorphic_grid_tangents_perpendicular {f : ℂ → ℂ} {f' s₀ : ℂ}
    (hf : HasDerivAt f f' s₀) :
    HasDerivAt (fun σ : ℝ => f ((σ : ℂ) + (s₀.im : ℂ) * Complex.I)) f' s₀.re ∧
      HasDerivAt (fun t : ℝ => f ((s₀.re : ℂ) + (t : ℂ) * Complex.I)) (Complex.I * f') s₀.im ∧
      (f' * star (Complex.I * f')).re = 0 ∧
      ‖Complex.I * f'‖ = ‖f'‖ := by
  have hs₀ : (s₀.re : ℂ) + (s₀.im : ℂ) * Complex.I = s₀ := Complex.re_add_im s₀
  have hf_at : HasDerivAt f f' ((s₀.re : ℂ) + (s₀.im : ℂ) * Complex.I) := by rwa [hs₀]
  have hc₁ : HasDerivAt (fun w : ℂ => w + (s₀.im : ℂ) * Complex.I) 1 (s₀.re : ℂ) :=
    (hasDerivAt_id (s₀.re : ℂ)).add_const ((s₀.im : ℂ) * Complex.I)
  have hc₂ : HasDerivAt (fun w : ℂ => (s₀.re : ℂ) + w * Complex.I) Complex.I (s₀.im : ℂ) :=
    (((hasDerivAt_id (s₀.im : ℂ)).mul_const Complex.I).const_add (s₀.re : ℂ)).congr_deriv
      (one_mul Complex.I)
  have hd₁ : HasDerivAt (fun σ : ℝ => f ((σ : ℂ) + (s₀.im : ℂ) * Complex.I)) f' s₀.re :=
    ((hf_at.comp (s₀.re : ℂ) hc₁).congr_deriv (mul_one f')).comp_ofReal
  have hd₂ : HasDerivAt (fun t : ℝ => f ((s₀.re : ℂ) + (t : ℂ) * Complex.I))
      (Complex.I * f') s₀.im := by
    rw [mul_comm]
    exact (hf_at.comp (s₀.im : ℂ) hc₂).comp_ofReal
  have horth : (f' * star (Complex.I * f')).re = 0 := by
    have hprod : f' * star (Complex.I * f') = -Complex.I * (f' * star f') := by
      rw [star_mul', Complex.star_def, Complex.conj_I]
      ring
    rw [hprod, Complex.star_def, Complex.mul_conj]
    simp
  have hnorm : ‖Complex.I * f'‖ = ‖f'‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
  exact ⟨hd₁, hd₂, horth, hnorm⟩

theorem cauchyRiemann_equipotential_stream_perpendicular {uσ ut vσ vt : ℝ}
    (hcr : CauchyRiemannAt uσ ut vσ vt) :
    uσ * vσ + ut * vt = 0 ∧ uσ ^ 2 + ut ^ 2 = vσ ^ 2 + vt ^ 2 := by
  rcases hcr with ⟨h1, h2⟩
  rw [h1, h2]
  exact ⟨by ring, by ring⟩

theorem cauchyRiemann_harmonic_laplacian_zero
    {uσσ utt vσσ vtt uσt utσ vσt vtσ : ℝ}
    (hcomm_u : uσt = utσ) (hcomm_v : vσt = vtσ)
    (hcr1 : uσσ = vtσ) (hcr2 : utt = -vσt)
    (hcr3 : vσσ = -utσ) (hcr4 : vtt = uσt) :
    uσσ + utt = 0 ∧ vσσ + vtt = 0 := by
  constructor <;> linarith

end ConformalGridAndCauchyRiemannElectrostatics

section VirtualImageChargesAndConformalCriticalAxis

def criticalMirror (s : ℂ) : ℂ :=
  1 - star s

@[simp]
theorem criticalMirror_re (s : ℂ) : (criticalMirror s).re = 1 - s.re := by
  simp [criticalMirror]

@[simp]
theorem criticalMirror_im (s : ℂ) : (criticalMirror s).im = s.im := by
  simp [criticalMirror]

theorem criticalMirror_involutive (s : ℂ) : criticalMirror (criticalMirror s) = s := by
  apply Complex.ext <;> simp [criticalMirror]

theorem criticalMirror_fixed_iff_criticalLine (s : ℂ) :
    criticalMirror s = s ↔ s.re = 1 / 2 := by
  constructor
  · intro h
    have hre := congrArg Complex.re h
    simp only [criticalMirror_re] at hre
    linarith
  · intro hre
    apply Complex.ext
    · simp [criticalMirror, hre]; norm_num
    · simp [criticalMirror]

theorem criticalMirror_equidistant_from_axis (ρ : ℂ) (t : ℝ) :
    let p : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    ‖p - ρ‖ = ‖p - criticalMirror ρ‖ := by
  intro p
  have hsq : ‖p - ρ‖ ^ 2 = ‖p - criticalMirror ρ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [p, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.add_im,
      Complex.mul_im, criticalMirror_re, criticalMirror_im]
    norm_num
    ring
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

def coulombDistSq (ρ : ℂ) (σ t : ℝ) : ℝ :=
  (σ - ρ.re) ^ 2 + (t - ρ.im) ^ 2

def coulombPotential (ρ : ℂ) (σ t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (coulombDistSq ρ σ t)

def coulombElectricField (ρ : ℂ) (σ t : ℝ) : ℝ × ℝ :=
  (-(σ - ρ.re) / coulombDistSq ρ σ t, -(t - ρ.im) / coulombDistSq ρ σ t)

theorem coulombPotential_neg_grad_eq_field (ρ : ℂ) (σ t : ℝ)
    (hne : coulombDistSq ρ σ t ≠ 0) :
    HasDerivAt (fun x => -coulombPotential ρ x t) (coulombElectricField ρ σ t).1 σ ∧
      HasDerivAt (fun y => -coulombPotential ρ σ y) (coulombElectricField ρ σ t).2 t := by
  have hd1 : HasDerivAt (fun x => coulombDistSq ρ x t) (2 * (σ - ρ.re)) σ := by
    have hl : HasDerivAt (fun x : ℝ => x - ρ.re) 1 σ :=
      (hasDerivAt_id σ).sub_const ρ.re
    exact (((hasDerivAt_pow 2 (σ - ρ.re)).comp σ hl).add_const ((t - ρ.im) ^ 2)).congr_deriv
      (by norm_num)
  have hd2 : HasDerivAt (fun y => coulombDistSq ρ σ y) (2 * (t - ρ.im)) t := by
    have hl : HasDerivAt (fun y : ℝ => y - ρ.im) 1 t :=
      (hasDerivAt_id t).sub_const ρ.im
    exact (((hasDerivAt_pow 2 (t - ρ.im)).comp t hl).const_add ((σ - ρ.re) ^ 2)).congr_deriv
      (by norm_num)
  refine ⟨?_, ?_⟩
  · exact ((hd1.log hne).const_mul (1 / 2 : ℝ)).neg.congr_deriv
      (by dsimp [coulombElectricField]; field_simp [hne])
  · exact ((hd2.log hne).const_mul (1 / 2 : ℝ)).neg.congr_deriv
      (by dsimp [coulombElectricField]; field_simp [hne])

def dirichletImagePotential (ρ : ℂ) (σ t : ℝ) : ℝ :=
  coulombPotential ρ σ t - coulombPotential (criticalMirror ρ) σ t

def dirichletImageField (ρ : ℂ) (σ t : ℝ) : ℝ × ℝ :=
  ((coulombElectricField ρ σ t).1 - (coulombElectricField (criticalMirror ρ) σ t).1,
   (coulombElectricField ρ σ t).2 - (coulombElectricField (criticalMirror ρ) σ t).2)

def conformalBlaschkeMirror (ρ s : ℂ) : ℂ :=
  (s - ρ) / (s - criticalMirror ρ)

theorem oppositeSign_virtualImages_perpendicular_field_and_conformal_circle
    (ρ : ℂ) (t : ℝ) (hne : coulombDistSq ρ (1 / 2) t ≠ 0) :
    let p : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    dirichletImagePotential ρ (1 / 2) t = 0 ∧
      (dirichletImageField ρ (1 / 2) t).2 = 0 ∧
      (dirichletImageField ρ (1 / 2) t).1 = (2 * ρ.re - 1) / coulombDistSq ρ (1 / 2) t ∧
      ‖conformalBlaschkeMirror ρ p‖ = 1 := by
  intro p
  have hdist_eq : coulombDistSq (criticalMirror ρ) (1 / 2) t = coulombDistSq ρ (1 / 2) t := by
    unfold coulombDistSq
    simp only [criticalMirror_re, criticalMirror_im]
    ring
  have hpot : dirichletImagePotential ρ (1 / 2) t = 0 := by
    unfold dirichletImagePotential coulombPotential
    rw [hdist_eq, sub_self]
  have hEy : (dirichletImageField ρ (1 / 2) t).2 = 0 := by
    unfold dirichletImageField coulombElectricField
    simp only [criticalMirror_im, hdist_eq, sub_self]
  have hEx : (dirichletImageField ρ (1 / 2) t).1 =
      (2 * ρ.re - 1) / coulombDistSq ρ (1 / 2) t := by
    unfold dirichletImageField coulombElectricField
    simp only [criticalMirror_re, hdist_eq]
    field_simp [hne]
    ring
  have hp_sub_ne : p - criticalMirror ρ ≠ 0 := by
    intro h0
    apply hne
    have hp_eq : p = criticalMirror ρ := sub_eq_zero.mp h0
    have hre := congrArg Complex.re hp_eq
    have him := congrArg Complex.im hp_eq
    simp only [p, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, criticalMirror_re, Complex.add_im, Complex.mul_im,
      criticalMirror_im] at hre him
    rw [← hdist_eq]
    unfold coulombDistSq
    simp only [criticalMirror_re, criticalMirror_im]
    have h1 : (1 / 2 : ℝ) - (1 - ρ.re) = 0 := by norm_num at hre; linarith
    have h2 : t - ρ.im = 0 := by norm_num at him; linarith
    rw [h1, h2]
    norm_num
  have hnorm : ‖conformalBlaschkeMirror ρ p‖ = 1 := by
    unfold conformalBlaschkeMirror
    rw [norm_div, criticalMirror_equidistant_from_axis ρ t]
    exact div_self (norm_ne_zero_iff.mpr hp_sub_ne)
  exact ⟨hpot, hEy, hEx, hnorm⟩

def neumannImagePotential (ρ : ℂ) (σ t : ℝ) : ℝ :=
  coulombPotential ρ σ t + coulombPotential (criticalMirror ρ) σ t

def neumannImageField (ρ : ℂ) (σ t : ℝ) : ℝ × ℝ :=
  ((coulombElectricField ρ σ t).1 + (coulombElectricField (criticalMirror ρ) σ t).1,
   (coulombElectricField ρ σ t).2 + (coulombElectricField (criticalMirror ρ) σ t).2)

theorem equalSign_virtualImages_mirror_symmetry_and_zero_normal_flux
    (ρ : ℂ) (σ t : ℝ) :
    neumannImagePotential ρ (1 - σ) t = neumannImagePotential ρ σ t ∧
      (neumannImageField ρ (1 / 2) t).1 = 0 := by
  have hswap1 : coulombDistSq ρ (1 - σ) t = coulombDistSq (criticalMirror ρ) σ t := by
    unfold coulombDistSq
    simp only [criticalMirror_re, criticalMirror_im]
    ring
  have hswap2 : coulombDistSq (criticalMirror ρ) (1 - σ) t = coulombDistSq ρ σ t := by
    unfold coulombDistSq
    simp only [criticalMirror_re, criticalMirror_im]
    ring
  have haxis : coulombDistSq (criticalMirror ρ) (1 / 2) t = coulombDistSq ρ (1 / 2) t := by
    unfold coulombDistSq
    simp only [criticalMirror_re, criticalMirror_im]
    ring
  refine ⟨?_, ?_⟩
  · unfold neumannImagePotential coulombPotential
    rw [hswap1, hswap2, add_comm]
  · unfold neumannImageField coulombElectricField
    simp only [criticalMirror_re, haxis, ← add_div]
    have hnum : -((1 / 2 : ℝ) - ρ.re) + -((1 / 2 : ℝ) - (1 - ρ.re)) = 0 := by ring
    rw [hnum, zero_div]

end VirtualImageChargesAndConformalCriticalAxis

section CompletedRiemannZetaMirrorSymmetry

theorem completedRiemannZeta_criticalMirror (s : ℂ) :
    completedRiemannZeta (criticalMirror s) = star (completedRiemannZeta s) := by
  unfold criticalMirror
  have h1 : 1 - star s = 1 - (starRingEnd ℂ) s := rfl
  rw [h1, ← map_one (starRingEnd ℂ), ← map_sub, completedRiemannZeta_conj,
    completedRiemannZeta_one_sub]
  rfl

theorem completedRiemannZeta_im_zero_on_criticalLine (t : ℝ) :
    (completedRiemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)).im = 0 := by
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hfix : criticalMirror s = s := by
    rw [criticalMirror_fixed_iff_criticalLine]
    simp [s]
  have hconj := completedRiemannZeta_criticalMirror s
  rw [hfix] at hconj
  have him := congrArg Complex.im hconj
  rw [Complex.star_def, Complex.conj_im] at him
  linarith

theorem completedRiemannZeta_logPotential_even_across_criticalLine (σ t : ℝ) :
    Real.log ‖completedRiemannZeta (((1 - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ =
      Real.log ‖completedRiemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have hmir : (((1 - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      criticalMirror ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp [criticalMirror]
  rw [hmir, completedRiemannZeta_criticalMirror, norm_star]

theorem completedRiemannZeta_virtual_charge_quartet {ρ : ℂ}
    (hzero : completedRiemannZeta ρ = 0) :
    completedRiemannZeta (star ρ) = 0 ∧
      completedRiemannZeta (1 - ρ) = 0 ∧
      completedRiemannZeta (criticalMirror ρ) = 0 ∧
      (criticalMirror ρ = ρ ↔ ρ.re = 1 / 2) := by
  have h1 : completedRiemannZeta (star ρ) = 0 := by
    change completedRiemannZeta ((starRingEnd ℂ) ρ) = 0
    rw [completedRiemannZeta_conj, hzero, map_zero]
  have h2 : completedRiemannZeta (1 - ρ) = 0 := by
    rw [completedRiemannZeta_one_sub, hzero]
  have h3 : completedRiemannZeta (criticalMirror ρ) = 0 := by
    rw [completedRiemannZeta_criticalMirror, hzero, star_zero]
  exact ⟨h1, h2, h3, criticalMirror_fixed_iff_criticalLine ρ⟩

end CompletedRiemannZetaMirrorSymmetry

section PrimeStaircaseAndWaveVolumeBalance

def chebyshevPsiNat (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n

theorem chebyshevPsiNat_step (N : ℕ) :
    chebyshevPsiNat (N + 1) - chebyshevPsiNat N = ArithmeticFunction.vonMangoldt (N + 1) := by
  unfold chebyshevPsiNat
  have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : N + 1 ∉ Finset.Icc 1 N := by
    simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnotmem]
  ring

theorem vonMangoldt_divisor_sum_eq_log (n : ℕ) :
    ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d = Real.log (n : ℝ) :=
  @ArithmeticFunction.vonMangoldt_sum n

def zeroWaveTerm (x : ℝ) (ρ : ℂ) : ℂ :=
  ((x ^ ρ.re : ℝ) : ℂ) * Complex.exp (Complex.I * ((ρ.im * Real.log x : ℝ) : ℂ))

theorem conjugate_zero_pair_real_wave (x : ℝ) (ρ : ℂ) :
    zeroWaveTerm x ρ + zeroWaveTerm x (star ρ) =
      ((2 * x ^ ρ.re * Real.cos (ρ.im * Real.log x) : ℝ) : ℂ) := by
  unfold zeroWaveTerm
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul]
  rw [← mul_add]
  let θ : ℝ := ρ.im * Real.log x
  have h1 : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
  have h2 : Complex.I * ((-θ : ℝ) : ℂ) = ((-(θ : ℂ)) * Complex.I) := by push_cast; ring
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [Complex.exp_re, Complex.cos_ofReal_re]
      ring
    · simp [Complex.exp_im]
  change ((x ^ ρ.re : ℝ) : ℂ) *
      (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) =
    ((2 * x ^ ρ.re * Real.cos θ : ℝ) : ℂ)
  rw [h1, h2, hexp]
  push_cast
  ring

theorem virtual_pair_wave_envelope_min_iff_criticalLine {x : ℝ} (hx : 1 < x) (ρ : ℂ) :
    Real.sqrt x ≤ max (x ^ ρ.re) (x ^ (criticalMirror ρ).re) ∧
      (max (x ^ ρ.re) (x ^ (criticalMirror ρ).re) = Real.sqrt x ↔ ρ.re = 1 / 2) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  rw [Real.sqrt_eq_rpow, criticalMirror_re]
  have hle : x ^ (1 / 2 : ℝ) ≤ max (x ^ ρ.re) (x ^ (1 - ρ.re)) := by
    rcases le_total (1 / 2 : ℝ) ρ.re with h | h
    · exact (Real.rpow_le_rpow_of_exponent_le hx.le h).trans (le_max_left _ _)
    · have h' : (1 / 2 : ℝ) ≤ 1 - ρ.re := by linarith
      exact (Real.rpow_le_rpow_of_exponent_le hx.le h').trans (le_max_right _ _)
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (1 / 2 : ℝ) < 1 - ρ.re := by linarith
      have hpow : x ^ (1 / 2 : ℝ) < x ^ (1 - ρ.re) := Real.rpow_lt_rpow_of_exponent_lt hx h1
      have hmax := le_max_right (x ^ ρ.re) (x ^ (1 - ρ.re))
      linarith
    · have hpow : x ^ (1 / 2 : ℝ) < x ^ ρ.re := Real.rpow_lt_rpow_of_exponent_lt hx hgt
      have hmax := le_max_left (x ^ ρ.re) (x ^ (1 - ρ.re))
      linarith
  · intro hhalf
    rw [hhalf]
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1, max_self]

end PrimeStaircaseAndWaveVolumeBalance

end InfoGeometry.Analysis.RiemannElectrostaticConformalMirror

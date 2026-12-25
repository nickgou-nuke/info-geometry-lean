/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Fourier.LpSpace
import InfoGeometry.Canonical.ProlateDifferentialOperator
import InfoGeometry.OperatorAlgebra.UnboundedLagrangeGreenBoundary

set_option autoImplicit false

/-!
# Fourier Invariance and Actual `L²(ℝ)` Forced Boundary Subspace for `prolateWMin`

Owner: `InfoGeometry.Canonical.ProlateFourierAndBoundaryVectors`.
Reused owners:
* `InfoGeometry.Canonical.ProlateDifferentialOperator`
  (`prolateSchwartz`, `prolateCore`, `prolateWMin`, `prolateWMax`,
   `betaPlusL2`, `betaMinusL2`, `betaPlusImageL2`, `betaMinusImageL2`)
* `InfoGeometry.OperatorAlgebra.UnboundedLagrangeGreenBoundary`
  (`lagrangeGreen`, `BoundarySpace`, `boundaryForm`, `boundaryRealForm`)

This module discharges analytic properties directly on `L²(ℝ)` without hypothesis
packages:

1. **Concrete horizon-vector actions:**
   `prolateWMax_apply_betaPlusL2`, `betaMinusL2_mem_WMax`, `prolateWMax_apply_betaMinusL2`.
2. **Fourier commutation on Schwartz space and `L²(ℝ)`:**
   `prolateSchwartz_fourier` (`𝓕 (prolateSchwartz lam f) = prolateSchwartz lam (𝓕 f)`),
   Fourier invariance of `prolateCore`, `prolateWMin`, `prolateWMax`, and `lagrangeGreen`.
3. **Actual `L²(ℝ)` forced boundary vectors & isotropy:**
   `betaPlusHatL2 lam := 𝓕 (betaPlusL2 lam)` and `betaMinusHatL2 lam := 𝓕 (betaMinusL2 lam)`
   belong to `(prolateWMax lam).domain`; parity and conjugation symmetries establish
   mutual `lagrangeGreen`-orthogonality of all four vectors `{β₊, β̂₊, β₋, β̂₋}`,
   proving `L0_analytic_isIsotropic` for the actual `L²(ℝ)` boundary quotient
   `BoundarySpace (prolateWMin lam)`.

Follow-on result: `InfoGeometry.Canonical.ProlateBoundaryLinearIndependence`
proves that the four displayed classes are linearly independent and that their
span `L0_analytic` has complex dimension four, using explicit maximal-domain
representatives and nonzero Lagrange boundary pairings. The full boundary-space
dimension `Module.finrank ℂ (BoundarySpace (prolateWMin lam)) = 8` remains open;
the four-class result alone does not establish deficiency indices `(4, 4)`.
-/

noncomputable section

namespace InfoGeometry.Canonical.ProlateFourierAndBoundaryVectors

open MeasureTheory LinearPMap Filter FourierTransform SchwartzMap LineDeriv
open scoped Topology InnerProductSpace ComplexConjugate
open InfoGeometry.OperatorAlgebra.LinearPMapClosureAndPolar
open InfoGeometry.OperatorAlgebra.UnboundedLagrangeGreenBoundary
open InfoGeometry.Canonical.FiniteDimensionalLagrangianRigidity
open InfoGeometry.Canonical.ProlateDifferentialOperator

local notation "𝓢" => SchwartzMap ℝ ℂ
local notation "L²" => Lp ℂ 2 (volume : Measure ℝ)

/-! ## 1. Exact `prolateWMax` actions on `betaPlusL2` and `betaMinusL2` -/

theorem prolateWMax_apply_of_distributional {lam : ℝ} {ξ η : L²}
    (hξ : ξ ∈ (prolateWMax lam).domain)
    (hweak : ∀ f : 𝓢, ⟪η, schwartzToL2 f⟫_ℂ = ⟪ξ, prolateSchwartzToL2 lam f⟫_ℂ) :
    prolateWMax lam ⟨ξ, hξ⟩ = η := by
  change (prolateCore lam)† ⟨ξ, hξ⟩ = η
  refine adjoint_apply_eq (T := prolateCore lam) (prolateCore_hasDenseDomain lam) ⟨ξ, hξ⟩ ?_
  intro x
  obtain ⟨f, hf⟩ := LinearMap.mem_range.mp (by
    rw [← prolateCore_domain_eq lam]
    exact x.property)
  have hdom : schwartzToL2 f ∈ (prolateCore lam).domain := by
    rw [prolateCore_domain_eq]
    exact LinearMap.mem_range.mpr ⟨f, rfl⟩
  have hx : x = ⟨schwartzToL2 f, hdom⟩ := Subtype.ext hf.symm
  rw [hx, prolateCore_apply lam f hdom]
  exact hweak f

private theorem betaPlusL2_distributional_eq (lam : ℝ) (hl : 0 < lam) (f : 𝓢) :
    ⟪betaPlusImageL2 lam hl, schwartzToL2 f⟫_ℂ =
      ⟪betaPlusL2 lam, prolateSchwartzToL2 lam f⟫_ℂ := by
  rw [betaPlusImageL2_inner_eq_setIntegral, betaPlusL2_inner_eq_setIntegral]
  have hcoe : (schwartzToL2 f : ℝ → ℂ) =ᵐ[volume] fun x => f x :=
    f.coeFn_toLp 2 volume
  have hleft :
      (∫ x in Set.Icc (-lam) lam,
        ⟪(potentialCoeff lam x : ℂ), (schwartzToL2 f : ℝ → ℂ) x⟫_ℂ ∂volume) =
      ∫ x in Set.Icc (-lam) lam, (potentialCoeff lam x : ℂ) * f x ∂volume := by
    apply setIntegral_congr_ae measurableSet_Icc
    filter_upwards [hcoe] with x hx
    intro _
    rw [RCLike.inner_apply, hx, Complex.conj_ofReal]
    ring
  rw [hleft]
  have hcoeW :
      (prolateSchwartzToL2 lam f : ℝ → ℂ) =ᵐ[volume]
        fun x => prolateSchwartz lam f x :=
    (prolateSchwartz lam f).coeFn_toLp 2 volume
  have hright :
      (∫ x in Set.Icc (-lam) lam,
        ⟪(1 : ℂ), (prolateSchwartzToL2 lam f : ℝ → ℂ) x⟫_ℂ ∂volume) =
      ∫ x in Set.Icc (-lam) lam, prolateSchwartz lam f x ∂volume := by
    apply setIntegral_congr_ae measurableSet_Icc
    filter_upwards [hcoeW] with x hx
    intro _
    rw [hx]
    simp [RCLike.inner_apply]
  rw [hright]
  have hpoint : ∀ x ∈ Set.Icc (-lam) lam,
      prolateSchwartz lam f x =
        -deriv (fun y : ℝ => (principalCoeff lam y : ℂ) * deriv f y) x
          + (potentialCoeff lam x : ℂ) * f x := fun x _ =>
    prolateSchwartz_apply lam f x
  rw [setIntegral_congr_fun measurableSet_Icc hpoint]
  let g : ℝ → ℂ := fun y => (principalCoeff lam y : ℂ) * deriv f y
  have hcoeff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y : ℝ => (principalCoeff lam y : ℂ)) := by
    change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (Complex.ofRealCLM ∘ fun y : ℝ => principalCoeff lam y)
    exact Complex.ofRealCLM.contDiff.comp (by unfold principalCoeff; fun_prop)
  have hderivf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv (f : ℝ → ℂ)) := by
    have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f : ℝ → ℂ) := by
      exact_mod_cast f.smooth (⊤ : ℕ∞)
    exact (contDiff_infty_iff_deriv.mp hsmooth).2
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := hcoeff.mul hderivf
  have hgd : ∀ x ∈ Set.uIcc (-lam) lam, DifferentiableAt ℝ g x := fun x _ =>
    hg.differentiable (by norm_num) x
  have hgc : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  have hderiv : ∫ x in Set.Icc (-lam) lam, deriv g x ∂volume = 0 := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -lam ≤ lam),
      intervalIntegral.integral_deriv_eq_sub hgd hgc.continuousOn.intervalIntegrable]
    simp [g, principalCoeff]
  have hpotc : ContinuousOn
      (fun x : ℝ => (potentialCoeff lam x : ℂ) * f x) (Set.Icc (-lam) lam) := by
    fun_prop [potentialCoeff]
  have hderiv_neg : ∫ x in Set.Icc (-lam) lam, -deriv g x ∂volume = 0 := by
    rw [integral_neg, hderiv, neg_zero]
  rw [integral_add]
  · simpa [g] using hderiv_neg
  · exact hgc.continuousOn.neg.integrableOn_Icc
  · exact hpotc.integrableOn_Icc

/-- Exact action of `prolateWMax lam` on `betaPlusL2 lam`. -/
theorem prolateWMax_apply_betaPlusL2 (lam : ℝ) (hl : 0 < lam) :
    prolateWMax lam ⟨betaPlusL2 lam, betaPlusL2_mem_WMax lam hl⟩ = betaPlusImageL2 lam hl :=
  prolateWMax_apply_of_distributional (betaPlusL2_mem_WMax lam hl)
    (betaPlusL2_distributional_eq lam hl)

theorem betaMinusImageL2_coeFn (lam : ℝ) (hl : 0 < lam) :
    (betaMinusImageL2 lam hl : ℝ → ℂ) =ᵐ[volume]
      (Set.Icc (-lam) lam).indicator
        (fun x : ℝ => ((2 * x + potentialCoeff lam x * x : ℝ) : ℂ)) :=
  MemLp.coeFn_toLp _

theorem betaMinusImageL2_inner_eq_setIntegral (lam : ℝ) (hl : 0 < lam) (f : L²) :
    ⟪betaMinusImageL2 lam hl, f⟫_ℂ =
      ∫ x in Set.Icc (-lam) lam,
        ⟪((2 * x + potentialCoeff lam x * x : ℝ) : ℂ), f x⟫_ℂ ∂volume := by
  rw [MeasureTheory.L2.inner_def, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [betaMinusImageL2_coeFn lam hl] with x hx
  by_cases hxs : x ∈ Set.Icc (-lam) lam <;> simp [hx, hxs]

theorem betaMinusL2_inner_eq_setIntegral (lam : ℝ) (f : L²) :
    ⟪betaMinusL2 lam, f⟫_ℂ =
      ∫ x in Set.Icc (-lam) lam, ⟪(x : ℂ), f x⟫_ℂ ∂volume := by
  rw [MeasureTheory.L2.inner_def, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [betaMinusL2_coeFn lam] with x hx
  by_cases hxs : x ∈ Set.Icc (-lam) lam <;> simp [hx, hxs]

private theorem betaMinusL2_distributional_eq (lam : ℝ) (hl : 0 < lam) (f : 𝓢) :
    ⟪betaMinusImageL2 lam hl, schwartzToL2 f⟫_ℂ =
      ⟪betaMinusL2 lam, prolateSchwartzToL2 lam f⟫_ℂ := by
  rw [betaMinusImageL2_inner_eq_setIntegral, betaMinusL2_inner_eq_setIntegral]
  have hcoe : (schwartzToL2 f : ℝ → ℂ) =ᵐ[volume] fun x => f x :=
    f.coeFn_toLp 2 volume
  have hleft :
      (∫ x in Set.Icc (-lam) lam,
        ⟪((2 * x + potentialCoeff lam x * x : ℝ) : ℂ),
          (schwartzToL2 f : ℝ → ℂ) x⟫_ℂ ∂volume) =
      ∫ x in Set.Icc (-lam) lam,
        ((2 * x : ℝ) : ℂ) * f x + (x : ℂ) * ((potentialCoeff lam x : ℂ) * f x) ∂volume := by
    apply setIntegral_congr_ae measurableSet_Icc
    filter_upwards [hcoe] with x hx
    intro _
    rw [RCLike.inner_apply, hx, Complex.conj_ofReal]
    push_cast
    ring
  rw [hleft]
  have hcoeW :
      (prolateSchwartzToL2 lam f : ℝ → ℂ) =ᵐ[volume]
        fun x => prolateSchwartz lam f x :=
    (prolateSchwartz lam f).coeFn_toLp 2 volume
  have hright :
      (∫ x in Set.Icc (-lam) lam,
        ⟪(x : ℂ), (prolateSchwartzToL2 lam f : ℝ → ℂ) x⟫_ℂ ∂volume) =
      ∫ x in Set.Icc (-lam) lam, (x : ℂ) * prolateSchwartz lam f x ∂volume := by
    apply setIntegral_congr_ae measurableSet_Icc
    filter_upwards [hcoeW] with x hx
    intro _
    rw [RCLike.inner_apply, hx, Complex.conj_ofReal, mul_comm]
  rw [hright]
  have hpoint : ∀ x ∈ Set.Icc (-lam) lam,
      (x : ℂ) * prolateSchwartz lam f x =
        -((x : ℂ) * deriv (fun y : ℝ => (principalCoeff lam y : ℂ) * deriv f y) x)
          + (x : ℂ) * ((potentialCoeff lam x : ℂ) * f x) := by
    intro x _
    rw [prolateSchwartz_apply lam f x]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc hpoint]
  let pC : ℝ → ℂ := fun y => (principalCoeff lam y : ℂ)
  let h : ℝ → ℂ := fun y =>
    (y : ℂ) * (pC y * deriv f y) - pC y * f y
  have hpC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) pC := by
    change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (Complex.ofRealCLM ∘ fun y : ℝ => principalCoeff lam y)
    exact Complex.ofRealCLM.contDiff.comp (by unfold principalCoeff; fun_prop)
  have hfC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f : ℝ → ℂ) := by
    exact_mod_cast f.smooth (⊤ : ℕ∞)
  have hdfC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv (f : ℝ → ℂ)) :=
    (contDiff_infty_iff_deriv.mp hfC).2
  have hxC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : ℝ => (y : ℂ)) :=
    Complex.ofRealCLM.contDiff
  have hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h :=
    (hxC.mul (hpC.mul hdfC)).sub (hpC.mul hfC)
  have hhd : ∀ x ∈ Set.uIcc (-lam) lam, DifferentiableAt ℝ h x := fun x _ =>
    hh.differentiable (by norm_num) x
  have hhc : Continuous (deriv h) := hh.continuous_deriv (by norm_num)
  have hderiv_zero : ∫ x in Set.Icc (-lam) lam, deriv h x ∂volume = 0 := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -lam ≤ lam),
      intervalIntegral.integral_deriv_eq_sub hhd hhc.continuousOn.intervalIntegrable]
    simp [h, pC, principalCoeff]
  have hderiv_pt : ∀ x : ℝ,
      -((x : ℂ) * deriv (fun y : ℝ => pC y * deriv f y) x) =
        ((2 * x : ℝ) : ℂ) * f x - deriv h x := by
    intro x
    have hdx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have hdp : HasDerivAt pC ((-2 * x : ℝ) : ℂ) x := by
      have hconst : HasDerivAt (fun _ : ℝ => lam ^ 2) 0 x := hasDerivAt_const x (lam ^ 2)
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hreal : HasDerivAt (fun y : ℝ => lam ^ 2 - y ^ 2) (-2 * x) x := by
        convert hconst.sub hsq using 1
        norm_num
      simpa [pC, principalCoeff] using hreal.ofReal_comp
    have hdq : HasDerivAt (fun y : ℝ => pC y * deriv f y)
        (deriv (fun y : ℝ => pC y * deriv f y) x) x :=
      ((hpC.mul hdfC).differentiable (by norm_num) x).hasDerivAt
    have hdr : HasDerivAt (fun y : ℝ => pC y * f y)
        (((-2 * x : ℝ) : ℂ) * f x + pC x * deriv f x) x :=
      hdp.mul (f.hasDerivAt x)
    have hdh : HasDerivAt h
        ((1 * (pC x * deriv f x) +
            (x : ℂ) * deriv (fun y : ℝ => pC y * deriv f y) x) -
          (((-2 * x : ℝ) : ℂ) * f x + pC x * deriv f x)) x :=
      (hdx.mul hdq).sub hdr
    rw [hdh.deriv]
    push_cast
    ring
  have hint_deriv : IntegrableOn (fun x : ℝ => deriv h x) (Set.Icc (-lam) lam) volume :=
    hhc.continuousOn.integrableOn_Icc
  have hint_2xf : IntegrableOn (fun x : ℝ => ((2 * x : ℝ) : ℂ) * f x)
      (Set.Icc (-lam) lam) volume := by
    have : ContinuousOn (fun x : ℝ => ((2 * x : ℝ) : ℂ) * f x) (Set.Icc (-lam) lam) := by
      fun_prop
    exact this.integrableOn_Icc
  have hint_kin : IntegrableOn
      (fun x : ℝ => -((x : ℂ) * deriv (fun y : ℝ => pC y * deriv f y) x))
      (Set.Icc (-lam) lam) volume := by
    have hc' : Continuous (deriv (fun y : ℝ => pC y * deriv f y)) :=
      (hpC.mul hdfC).continuous_deriv (by norm_num)
    exact (Complex.continuous_ofReal.mul hc').neg.continuousOn.integrableOn_Icc
  have hint_pot : IntegrableOn
      (fun x : ℝ => (x : ℂ) * ((potentialCoeff lam x : ℂ) * f x))
      (Set.Icc (-lam) lam) volume := by
    have : ContinuousOn
        (fun x : ℝ => (x : ℂ) * ((potentialCoeff lam x : ℂ) * f x))
        (Set.Icc (-lam) lam) := by
      fun_prop [potentialCoeff]
    exact this.integrableOn_Icc
  have heq_kin :
      ∫ x in Set.Icc (-lam) lam,
        -((x : ℂ) * deriv (fun y : ℝ => pC y * deriv f y) x) ∂volume =
      ∫ x in Set.Icc (-lam) lam, ((2 * x : ℝ) : ℂ) * f x ∂volume := by
    rw [setIntegral_congr_fun measurableSet_Icc (fun x _ => hderiv_pt x),
      integral_sub hint_2xf hint_deriv, hderiv_zero, sub_zero]
  rw [integral_add hint_2xf hint_pot, integral_add hint_kin hint_pot, heq_kin]

/-- The odd interval vector `x 1_{[-λ,λ]}` belongs to `(prolateWMax lam).domain`. -/
theorem betaMinusL2_mem_WMax (lam : ℝ) (hl : 0 < lam) :
    betaMinusL2 lam ∈ (prolateWMax lam).domain :=
  (prolateWMax_domain_iff_distributional lam (betaMinusL2 lam)).2
    ⟨betaMinusImageL2 lam hl, betaMinusL2_distributional_eq lam hl⟩

/-- Exact action of `prolateWMax lam` on `betaMinusL2 lam`. -/
theorem prolateWMax_apply_betaMinusL2 (lam : ℝ) (hl : 0 < lam) :
    prolateWMax lam ⟨betaMinusL2 lam, betaMinusL2_mem_WMax lam hl⟩ = betaMinusImageL2 lam hl :=
  prolateWMax_apply_of_distributional (betaMinusL2_mem_WMax lam hl)
    (betaMinusL2_distributional_eq lam hl)

/-! ## 2. Exact Fourier commutation on Schwartz space, `prolateWMin`, and `prolateWMax` -/

private def coordCLM : 𝓢 →L[ℂ] 𝓢 :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ))

private def derivOpCLM : 𝓢 →L[ℂ] 𝓢 :=
  SchwartzMap.derivCLM ℂ ℂ

private theorem coordCLM_apply (f : 𝓢) (x : ℝ) : coordCLM f x = (x : ℂ) * f x := by
  have ht : (fun x : ℝ => (x : ℂ)).HasTemperateGrowth := by fun_prop
  change (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) f) x = (x : ℂ) * f x
  rw [SchwartzMap.smulLeftCLM_apply_apply ht]
  simp [smul_eq_mul]

private theorem derivOpCLM_eq_lineDeriv (f : 𝓢) :
    derivOpCLM f = ∂_{(1 : ℝ)} f := by
  ext x
  rw [derivOpCLM, SchwartzMap.derivCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    (f.hasDerivAt x).hasFDerivAt.fderiv]
  simp

private theorem fourier_derivOpCLM (f : 𝓢) :
    𝓕 (derivOpCLM f) = (2 * Real.pi * Complex.I) • coordCLM (𝓕 f) := by
  rw [derivOpCLM_eq_lineDeriv, SchwartzMap.fourier_lineDerivOp_eq f (1 : ℝ)]
  ext x
  have ht : (inner ℝ · (1 : ℝ)).HasTemperateGrowth := by fun_prop
  simp only [_root_.smul_apply, smul_eq_mul]
  rw [SchwartzMap.smulLeftCLM_apply_apply ht, coordCLM_apply]
  simp

private theorem derivOpCLM_fourier (f : 𝓢) :
    derivOpCLM (𝓕 f) = -(2 * Real.pi * Complex.I) • 𝓕 (coordCLM f) := by
  have ht : (inner ℝ · (1 : ℝ)).HasTemperateGrowth := by fun_prop
  have hclm : SchwartzMap.smulLeftCLM ℂ (inner ℝ · (1 : ℝ)) f = coordCLM f := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply ht, coordCLM_apply]
    simp
  rw [derivOpCLM_eq_lineDeriv, SchwartzMap.lineDerivOp_fourier_eq f (1 : ℝ), hclm,
    FourierSMul.fourier_smul]

private theorem fourier_coordCLM (f : 𝓢) :
    (2 * Real.pi * Complex.I) • 𝓕 (coordCLM f) = -derivOpCLM (𝓕 f) := by
  rw [derivOpCLM_fourier]
  simp [neg_smul]

/-- Canonical Heisenberg commutator `[D, X] = id` on `𝓢(ℝ, ℂ)`. -/
private theorem derivOpCLM_coordCLM (f : 𝓢) :
    derivOpCLM (coordCLM f) = f + coordCLM (derivOpCLM f) := by
  ext x
  simp only [derivOpCLM, SchwartzMap.derivCLM_apply, _root_.add_apply, coordCLM_apply]
  have hfun : (⇑(coordCLM f) : ℝ → ℂ) = (fun y : ℝ => (y : ℂ)) * ⇑f := by
    ext y; exact coordCLM_apply f y
  rw [hfun]
  have hx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hprod := hx.mul (f.hasDerivAt x)
  rw [hprod.deriv, one_mul]

/-- Mixed operator identity `X D² X = D X² D` on `𝓢(ℝ, ℂ)`. -/
private theorem coord_deriv_sq_coord_eq (f : 𝓢) :
    coordCLM (derivOpCLM (derivOpCLM (coordCLM f))) =
      derivOpCLM (coordCLM (coordCLM (derivOpCLM f))) := by
  calc
    coordCLM (derivOpCLM (derivOpCLM (coordCLM f)))
        = coordCLM (derivOpCLM (f + coordCLM (derivOpCLM f))) := by
          rw [derivOpCLM_coordCLM f]
    _ = coordCLM (derivOpCLM f + derivOpCLM (coordCLM (derivOpCLM f))) := by
          rw [_root_.map_add]
    _ = coordCLM (derivOpCLM f + (derivOpCLM f + coordCLM (derivOpCLM (derivOpCLM f)))) := by
          rw [derivOpCLM_coordCLM (derivOpCLM f)]
    _ = coordCLM (derivOpCLM f) +
          (coordCLM (derivOpCLM f) + coordCLM (coordCLM (derivOpCLM (derivOpCLM f)))) := by
          rw [_root_.map_add, _root_.map_add]
    _ = (coordCLM (derivOpCLM f) + coordCLM (derivOpCLM f)) +
          coordCLM (coordCLM (derivOpCLM (derivOpCLM f))) := by
          abel
    _ = derivOpCLM (coordCLM (coordCLM (derivOpCLM f))) := by
          rw [derivOpCLM_coordCLM (coordCLM (derivOpCLM f)), derivOpCLM_coordCLM (derivOpCLM f),
            _root_.map_add]
          abel

private theorem prolateKinetic_eq_ops (lam : ℝ) (f : 𝓢) :
    prolateKinetic lam f =
      -(lam ^ 2 : ℂ) • derivOpCLM (derivOpCLM f) +
        derivOpCLM (coordCLM (coordCLM (derivOpCLM f))) := by
  have ht : (fun x : ℝ => (principalCoeff lam x : ℂ)).HasTemperateGrowth := by
    unfold principalCoeff; fun_prop
  have hsub : prolateFlux lam f =
      (lam ^ 2 : ℂ) • derivOpCLM f - coordCLM (coordCLM (derivOpCLM f)) := by
    ext y
    change (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (principalCoeff lam x : ℂ))
      (derivOpCLM f)) y = _
    rw [SchwartzMap.smulLeftCLM_apply_apply ht]
    simp only [_root_.sub_apply, _root_.smul_apply, coordCLM_apply, derivOpCLM,
      SchwartzMap.derivCLM_apply, smul_eq_mul, principalCoeff]
    push_cast
    ring
  have hkin : prolateKinetic lam f = -derivOpCLM (prolateFlux lam f) := rfl
  rw [hkin, hsub, _root_.map_sub, _root_.map_smul, neg_sub, sub_eq_add_neg, add_comm, neg_smul]

private theorem prolatePotential_eq_ops (lam : ℝ) (f : 𝓢) :
    prolatePotential lam f =
      ((2 * Real.pi * lam : ℝ) ^ 2 : ℂ) • coordCLM (coordCLM f) := by
  have ht : (fun x : ℝ => (potentialCoeff lam x : ℂ)).HasTemperateGrowth := by
    unfold potentialCoeff; fun_prop
  ext x
  change (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (potentialCoeff lam x : ℂ)) f) x = _
  rw [SchwartzMap.smulLeftCLM_apply_apply ht]
  simp only [_root_.smul_apply, coordCLM_apply, smul_eq_mul, potentialCoeff]
  push_cast
  ring

/-- **Exact Schwartz-core Fourier commutation:**
`𝓕 (prolateSchwartz lam f) = prolateSchwartz lam (𝓕 f)` for all `f ∈ 𝓢(ℝ, ℂ)`. -/
theorem prolateSchwartz_fourier (lam : ℝ) (f : 𝓢) :
    𝓕 (prolateSchwartz lam f) = prolateSchwartz lam (𝓕 f) := by
  have hsum : prolateSchwartz lam f = prolateKinetic lam f + prolatePotential lam f := rfl
  have hsumF : prolateSchwartz lam (𝓕 f) =
      prolateKinetic lam (𝓕 f) + prolatePotential lam (𝓕 f) := rfl
  rw [hsum, hsumF, FourierAdd.fourier_add,
    prolateKinetic_eq_ops, prolatePotential_eq_ops,
    prolateKinetic_eq_ops, prolatePotential_eq_ops,
    FourierAdd.fourier_add]
  have h2piI_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hne : -((2 * Real.pi : ℝ) : ℂ) ^ 2 ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero 2
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)))
  have hc_sq : (2 * Real.pi * Complex.I : ℂ) ^ 2 = -((2 * Real.pi : ℝ) : ℂ) ^ 2 := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  have hD2 : 𝓕 (derivOpCLM (derivOpCLM f)) =
      -((2 * Real.pi : ℝ) : ℂ) ^ 2 • coordCLM (coordCLM (𝓕 f)) := by
    rw [fourier_derivOpCLM, fourier_derivOpCLM, coordCLM.map_smul, smul_smul, ← sq, hc_sq]
  have hX2 : 𝓕 (coordCLM (coordCLM f)) =
      (-((2 * Real.pi : ℝ) : ℂ) ^ 2)⁻¹ • derivOpCLM (derivOpCLM (𝓕 f)) := by
    have hmul : (2 * Real.pi * Complex.I : ℂ) ^ 2 • 𝓕 (coordCLM (coordCLM f)) =
        derivOpCLM (derivOpCLM (𝓕 f)) := by
      rw [sq, mul_smul, fourier_coordCLM, smul_neg, ← derivOpCLM.map_smul,
        fourier_coordCLM, derivOpCLM.map_neg, neg_neg]
    rw [hc_sq] at hmul
    have hinv := congrArg (fun z : 𝓢 => (-((2 * Real.pi : ℝ) : ℂ) ^ 2)⁻¹ • z) hmul
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hinv
  have hmixed : 𝓕 (derivOpCLM (coordCLM (coordCLM (derivOpCLM f)))) =
      derivOpCLM (coordCLM (coordCLM (derivOpCLM (𝓕 f)))) := by
    rw [fourier_derivOpCLM]
    have step1 : (2 * Real.pi * Complex.I : ℂ) • coordCLM (𝓕 (coordCLM (coordCLM (derivOpCLM f)))) =
        coordCLM ((2 * Real.pi * Complex.I : ℂ) • 𝓕 (coordCLM (coordCLM (derivOpCLM f)))) :=
      (coordCLM.map_smul _ _).symm
    rw [step1, fourier_coordCLM, coordCLM.map_neg]
    have step2 : -coordCLM (derivOpCLM (𝓕 (coordCLM (derivOpCLM f)))) =
        -((2 * Real.pi * Complex.I : ℂ)⁻¹ •
          coordCLM (derivOpCLM ((2 * Real.pi * Complex.I : ℂ) • 𝓕 (coordCLM (derivOpCLM f))))) := by
      rw [derivOpCLM.map_smul, coordCLM.map_smul, smul_smul, inv_mul_cancel₀ h2piI_ne, one_smul]
    rw [step2, fourier_coordCLM, derivOpCLM.map_neg, coordCLM.map_neg, smul_neg, neg_neg]
    have step3 : (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        coordCLM (derivOpCLM (derivOpCLM (𝓕 (derivOpCLM f)))) =
        coordCLM (derivOpCLM (derivOpCLM (coordCLM (𝓕 f)))) := by
      rw [fourier_derivOpCLM, derivOpCLM.map_smul, derivOpCLM.map_smul, coordCLM.map_smul,
        smul_smul, inv_mul_cancel₀ h2piI_ne, one_smul]
    rw [step3, coord_deriv_sq_coord_eq]
  rw [FourierSMul.fourier_smul, FourierSMul.fourier_smul, hD2, hX2, hmixed,
    smul_smul, smul_smul]
  have hc1 : -(lam ^ 2 : ℂ) * -((2 * Real.pi : ℝ) : ℂ) ^ 2 =
      ((2 * Real.pi * lam : ℝ) ^ 2 : ℂ) := by
    push_cast; ring
  have hc2 : ((2 * Real.pi * lam : ℝ) ^ 2 : ℂ) * (-((2 * Real.pi : ℝ) : ℂ) ^ 2)⁻¹ =
      -(lam ^ 2 : ℂ) := by
    field_simp [hne]
    push_cast; ring
  rw [hc1, hc2]
  abel

/-- Inverse Fourier transform also commutes with `prolateSchwartz`. -/
theorem prolateSchwartz_fourierInv (lam : ℝ) (f : 𝓢) :
    𝓕⁻ (prolateSchwartz lam f) = prolateSchwartz lam (𝓕⁻ f) := by
  have h := congrArg (𝓕⁻ : 𝓢 → 𝓢) (prolateSchwartz_fourier lam (𝓕⁻ f))
  rw [FourierTransform.fourier_fourierInv_eq, FourierTransform.fourierInv_fourier_eq] at h
  exact h.symm

/-- `L²` Fourier unitary `MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ` preserves `(prolateCore lam).domain`. -/
theorem fourier_mem_prolateCore (lam : ℝ) {x : L²} (hx : x ∈ (prolateCore lam).domain) :
    𝓕 x ∈ (prolateCore lam).domain := by
  rw [prolateCore_domain_eq] at hx ⊢
  obtain ⟨f, rfl⟩ := LinearMap.mem_range.mp hx
  refine LinearMap.mem_range.mpr ⟨𝓕 f, ?_⟩
  exact (SchwartzMap.toLp_fourier_eq f).symm

/-- `prolateCore` commutes with the `L²` Fourier transform. -/
theorem prolateCore_fourier (lam : ℝ) (x : (prolateCore lam).domain) :
    prolateCore lam ⟨𝓕 (x : L²), fourier_mem_prolateCore lam x.2⟩ = 𝓕 (prolateCore lam x) := by
  have hx' : (x : L²) ∈ LinearMap.range schwartzToL2 := by
    rw [← prolateCore_domain_eq lam]; exact x.2
  obtain ⟨f, hf⟩ := LinearMap.mem_range.mp hx'
  have hdomf : schwartzToL2 f ∈ (prolateCore lam).domain := by
    rw [prolateCore_domain_eq]; exact LinearMap.mem_range.mpr ⟨f, rfl⟩
  have hdomFf : schwartzToL2 (𝓕 f) ∈ (prolateCore lam).domain := by
    rw [prolateCore_domain_eq]; exact LinearMap.mem_range.mpr ⟨𝓕 f, rfl⟩
  have hx_eq : x = ⟨schwartzToL2 f, hdomf⟩ := Subtype.ext hf.symm
  have hFx_eq : (⟨𝓕 (x : L²), fourier_mem_prolateCore lam x.2⟩ : (prolateCore lam).domain) =
      ⟨schwartzToL2 (𝓕 f), hdomFf⟩ := by
    apply Subtype.ext
    exact (congrArg (𝓕 : L² → L²) hf.symm).trans (SchwartzMap.toLp_fourier_eq f)
  rw [hFx_eq, hx_eq, prolateCore_apply lam (𝓕 f) hdomFf, prolateCore_apply lam f hdomf]
  change schwartzToL2 (prolateSchwartz lam (𝓕 f)) = 𝓕 (schwartzToL2 (prolateSchwartz lam f))
  rw [← prolateSchwartz_fourier]
  exact (SchwartzMap.toLp_fourier_eq (prolateSchwartz lam f)).symm

/-- `L²` Fourier transform preserves `(prolateWMax lam).domain`. -/
theorem fourier_mem_prolateWMax (lam : ℝ) {ξ : L²} (hξ : ξ ∈ (prolateWMax lam).domain) :
    𝓕 ξ ∈ (prolateWMax lam).domain := by
  rw [prolateWMax_domain_iff_distributional] at hξ ⊢
  obtain ⟨η, hη⟩ := hξ
  refine ⟨𝓕 η, fun f => ?_⟩
  have hf_inv := hη (𝓕⁻ f)
  calc
    ⟪𝓕 η, schwartzToL2 f⟫_ℂ = ⟪𝓕 η, 𝓕 (schwartzToL2 (𝓕⁻ f))⟫_ℂ := by
      congr 1
      change schwartzToL2 f = 𝓕 ((𝓕⁻ f).toLp 2)
      rw [← SchwartzMap.toLp_fourierInv_eq, FourierTransform.fourier_fourierInv_eq]
      rfl
    _ = ⟪η, schwartzToL2 (𝓕⁻ f)⟫_ℂ := MeasureTheory.Lp.inner_fourier_eq η _
    _ = ⟪ξ, prolateSchwartzToL2 lam (𝓕⁻ f)⟫_ℂ := hf_inv
    _ = ⟪𝓕 ξ, 𝓕 (prolateSchwartzToL2 lam (𝓕⁻ f))⟫_ℂ :=
      (MeasureTheory.Lp.inner_fourier_eq ξ _).symm
    _ = ⟪𝓕 ξ, prolateSchwartzToL2 lam f⟫_ℂ := by
      congr 1
      change 𝓕 ((prolateSchwartz lam (𝓕⁻ f)).toLp 2) = (prolateSchwartz lam f).toLp 2
      rw [SchwartzMap.toLp_fourier_eq, prolateSchwartz_fourier,
        FourierTransform.fourier_fourierInv_eq]

/-- `prolateWMax` commutes with the `L²` Fourier transform. -/
theorem prolateWMax_fourier (lam : ℝ) (ξ : (prolateWMax lam).domain) :
    prolateWMax lam ⟨𝓕 (ξ : L²), fourier_mem_prolateWMax lam ξ.2⟩ = 𝓕 (prolateWMax lam ξ) := by
  apply prolateWMax_apply_of_distributional (fourier_mem_prolateWMax lam ξ.2)
  intro f
  have hfa : ⟪prolateWMax lam ξ, schwartzToL2 (𝓕⁻ f)⟫_ℂ =
      ⟪(ξ : L²), prolateSchwartzToL2 lam (𝓕⁻ f)⟫_ℂ := by
    have hdom : schwartzToL2 (𝓕⁻ f) ∈ (prolateCore lam).domain := by
      rw [prolateCore_domain_eq]; exact LinearMap.mem_range.mpr ⟨𝓕⁻ f, rfl⟩
    have h := adjoint_isFormalAdjoint (T := prolateCore lam) (prolateCore_hasDenseDomain lam)
      ξ ⟨schwartzToL2 (𝓕⁻ f), hdom⟩
    rw [prolateCore_apply lam (𝓕⁻ f) hdom] at h
    exact h
  calc
    ⟪𝓕 (prolateWMax lam ξ), schwartzToL2 f⟫_ℂ
        = ⟪𝓕 (prolateWMax lam ξ), 𝓕 (schwartzToL2 (𝓕⁻ f))⟫_ℂ := by
          congr 1
          change schwartzToL2 f = 𝓕 ((𝓕⁻ f).toLp 2)
          rw [← SchwartzMap.toLp_fourierInv_eq, FourierTransform.fourier_fourierInv_eq]
          rfl
    _ = ⟪prolateWMax lam ξ, schwartzToL2 (𝓕⁻ f)⟫_ℂ :=
        MeasureTheory.Lp.inner_fourier_eq _ _
    _ = ⟪(ξ : L²), prolateSchwartzToL2 lam (𝓕⁻ f)⟫_ℂ := hfa
    _ = ⟪𝓕 (ξ : L²), 𝓕 (prolateSchwartzToL2 lam (𝓕⁻ f))⟫_ℂ :=
        (MeasureTheory.Lp.inner_fourier_eq _ _).symm
    _ = ⟪𝓕 (ξ : L²), prolateSchwartzToL2 lam f⟫_ℂ := by
        congr 1
        change 𝓕 ((prolateSchwartz lam (𝓕⁻ f)).toLp 2) = (prolateSchwartz lam f).toLp 2
        rw [SchwartzMap.toLp_fourier_eq, prolateSchwartz_fourier,
          FourierTransform.fourier_fourierInv_eq]

/-- `L²` Fourier transform preserves `(prolateWMin lam).domain`. -/
theorem fourier_mem_prolateWMin (lam : ℝ) {ξ : L²} (hξ : ξ ∈ (prolateWMin lam).domain) :
    𝓕 ξ ∈ (prolateWMin lam).domain := by
  have hmem_graph : (ξ, prolateWMin lam ⟨ξ, hξ⟩) ∈ (prolateWMin lam).graph :=
    (prolateWMin lam).mem_graph ⟨ξ, hξ⟩
  have hcl : (prolateWMin lam).graph = ((prolateCore lam).graph).topologicalClosure := by
    rw [prolateWMin, (isClosable_of_isSymmetric (prolateCore_isSymmetric lam)
      (prolateCore_hasDenseDomain lam)).graph_closure_eq_closure_graph]
  rw [hcl] at hmem_graph
  let Fprod : (L² × L²) ≃L[ℂ] (L² × L²) :=
    (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.prodCongr
      (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv
  have himg : (prolateCore lam).graph ≤
      ((prolateCore lam).graph).comap Fprod.toLinearMap := by
    rintro ⟨a, b⟩ hab
    rw [LinearPMap.mem_graph_iff] at hab
    obtain ⟨x, rfl, rfl⟩ := hab
    change (𝓕 (x : L²), 𝓕 (prolateCore lam x)) ∈ (prolateCore lam).graph
    rw [← prolateCore_fourier lam x]
    exact (prolateCore lam).mem_graph ⟨𝓕 (x : L²), fourier_mem_prolateCore lam x.2⟩
  have hpre_closed : _root_.IsClosed
      ((Submodule.comap Fprod.toLinearMap ((prolateCore lam).graph).topologicalClosure :
        Submodule ℂ (L² × L²)) : Set (L² × L²)) :=
    (Submodule.isClosed_topologicalClosure (prolateCore lam).graph).preimage Fprod.continuous
  have hcl_le : ((prolateCore lam).graph).topologicalClosure ≤
      ((prolateCore lam).graph).topologicalClosure.comap Fprod.toLinearMap :=
    ((prolateCore lam).graph).topologicalClosure_minimal
      (himg.trans (Submodule.comap_mono
        (Submodule.le_topologicalClosure (s := (prolateCore lam).graph))))
      hpre_closed
  have hFmem : (𝓕 ξ, 𝓕 (prolateWMin lam ⟨ξ, hξ⟩)) ∈ (prolateWMin lam).graph := by
    rw [hcl]
    exact hcl_le hmem_graph
  exact LinearPMap.mem_domain_of_mem_graph hFmem

theorem mem_wminAdjoint_of_wmax {lam : ℝ} {ξ : L²}
    (h : ξ ∈ (prolateWMax lam).domain) : ξ ∈ (prolateWMin lam)†.domain := by
  rw [prolateWMin_adjoint_eq_core_adjoint]
  exact h

theorem mem_wmax_of_wminAdjoint {lam : ℝ} {ξ : L²}
    (h : ξ ∈ (prolateWMin lam)†.domain) : ξ ∈ (prolateWMax lam).domain := by
  rw [prolateWMax_eq_WMin_adjoint]
  exact h

theorem wminAdjoint_eq_wmax {lam : ℝ}
    (z : (prolateWMin lam)†.domain) (hz : (z : L²) ∈ (prolateWMax lam).domain) :
    (prolateWMin lam)† z = prolateWMax lam ⟨(z : L²), hz⟩ := by
  have hgraph : ((z : L²), (prolateWMin lam)† z) ∈ (prolateWMax lam).graph := by
    rw [prolateWMax_eq_WMin_adjoint]
    exact (prolateWMin lam)†.mem_graph z
  rw [LinearPMap.mem_graph_iff] at hgraph
  obtain ⟨a, ha, ha_eq⟩ := hgraph
  have ha' : a = ⟨(z : L²), hz⟩ := Subtype.ext ha
  rw [← ha', ha_eq]

/-- Express `lagrangeGreen (prolateWMin lam)` purely in terms of `prolateWMax lam`,
avoiding `isDefEq`/`whnf` unfolding of `LinearPMap.adjoint`. -/
private theorem lagrangeGreen_eq_wmax (lam : ℝ)
    (x y : (prolateWMin lam)†.domain)
    (hx : (x : L²) ∈ (prolateWMax lam).domain)
    (hy : (y : L²) ∈ (prolateWMax lam).domain) :
    lagrangeGreen (prolateWMin lam) x y =
      ⟪prolateWMax lam ⟨(x : L²), hx⟩, (y : L²)⟫_ℂ -
        ⟪(x : L²), prolateWMax lam ⟨(y : L²), hy⟩⟫_ℂ := by
  change ⟪(prolateWMin lam)† x, (y : L²)⟫_ℂ - ⟪(x : L²), (prolateWMin lam)† y⟫_ℂ = _
  rw [wminAdjoint_eq_wmax x hx, wminAdjoint_eq_wmax y hy]

/-- `L²` Fourier transform preserves the Lagrange–Green boundary form of `prolateWMin lam`. -/
theorem lagrangeGreen_fourier (lam : ℝ) (x y : (prolateWMin lam)†.domain) :
    lagrangeGreen (prolateWMin lam)
      ⟨𝓕 (x : L²), mem_wminAdjoint_of_wmax (fourier_mem_prolateWMax lam (mem_wmax_of_wminAdjoint x.2))⟩
      ⟨𝓕 (y : L²), mem_wminAdjoint_of_wmax (fourier_mem_prolateWMax lam (mem_wmax_of_wminAdjoint y.2))⟩ =
      lagrangeGreen (prolateWMin lam) x y := by
  have hx' : (x : L²) ∈ (prolateWMax lam).domain := mem_wmax_of_wminAdjoint x.2
  have hy' : (y : L²) ∈ (prolateWMax lam).domain := mem_wmax_of_wminAdjoint y.2
  let Fx : (prolateWMin lam)†.domain :=
    ⟨𝓕 (x : L²), mem_wminAdjoint_of_wmax (fourier_mem_prolateWMax lam hx')⟩
  let Fy : (prolateWMin lam)†.domain :=
    ⟨𝓕 (y : L²), mem_wminAdjoint_of_wmax (fourier_mem_prolateWMax lam hy')⟩
  change lagrangeGreen (prolateWMin lam) Fx Fy = lagrangeGreen (prolateWMin lam) x y
  rw [lagrangeGreen_eq_wmax lam Fx Fy (fourier_mem_prolateWMax lam hx') (fourier_mem_prolateWMax lam hy'),
      lagrangeGreen_eq_wmax lam x y hx' hy']
  dsimp only [Fx, Fy]
  have hFx := prolateWMax_fourier lam ⟨(x : L²), hx'⟩
  have hFy := prolateWMax_fourier lam ⟨(y : L²), hy'⟩
  rw [hFx, hFy, MeasureTheory.Lp.inner_fourier_eq, MeasureTheory.Lp.inner_fourier_eq]

/-! ## 3. Actual `L²(ℝ)` forced vectors `{β₊, β̂₊, β₋, β̂₋}` & isotropy -/

/-- `L²` Fourier transform of `betaPlusL2 lam`. -/
def betaPlusHatL2 (lam : ℝ) : L² := 𝓕 (betaPlusL2 lam)

/-- `L²` Fourier transform of `betaMinusL2 lam`. -/
def betaMinusHatL2 (lam : ℝ) : L² := 𝓕 (betaMinusL2 lam)

theorem betaPlusHatL2_mem_WMax (lam : ℝ) (hl : 0 < lam) :
    betaPlusHatL2 lam ∈ (prolateWMax lam).domain :=
  fourier_mem_prolateWMax lam (betaPlusL2_mem_WMax lam hl)

theorem betaMinusHatL2_mem_WMax (lam : ℝ) (hl : 0 < lam) :
    betaMinusHatL2 lam ∈ (prolateWMax lam).domain :=
  fourier_mem_prolateWMax lam (betaMinusL2_mem_WMax lam hl)

/-- Parity reflection `x ↦ -x` on `L²(ℝ)`. -/
def reflectL2 : L² →ₗ[ℂ] L² where
  toFun u := MeasureTheory.Lp.compMeasurePreserving (E := ℂ) (p := 2) (μ := volume)
    (μb := volume) (Neg.neg : ℝ → ℝ) (Measure.measurePreserving_neg volume) u
  map_add' u v := (MeasureTheory.Lp.compMeasurePreserving (E := ℂ) (p := 2) (μ := volume)
    (μb := volume) (Neg.neg : ℝ → ℝ) (Measure.measurePreserving_neg volume)).map_add u v
  map_smul' c u := by
    apply MeasureTheory.Lp.ext
    filter_upwards [MeasureTheory.Lp.coeFn_compMeasurePreserving (c • u)
        (Measure.measurePreserving_neg volume),
      MeasureTheory.Lp.coeFn_smul c (MeasureTheory.Lp.compMeasurePreserving (E := ℂ) (p := 2)
        (μ := volume) (μb := volume) (Neg.neg : ℝ → ℝ) (Measure.measurePreserving_neg volume) u),
      MeasureTheory.Lp.coeFn_compMeasurePreserving u
        (Measure.measurePreserving_neg volume),
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
        (MeasureTheory.Lp.coeFn_smul c u)] with x h1 h2 h4 h5
    simp only [RingHom.id_apply]
    rw [h1, h2, Pi.smul_apply, h4]
    exact h5

private theorem reflectL2_continuous : Continuous reflectL2 := by
  refine Isometry.continuous (Isometry.of_dist_eq fun u v => ?_)
  rw [dist_eq_norm, dist_eq_norm, ← _root_.map_sub]
  exact MeasureTheory.Lp.norm_compMeasurePreserving (u - v)
    (Measure.measurePreserving_neg (volume : Measure ℝ))

theorem reflectL2_coeFn (u : L²) :
    (reflectL2 u : ℝ → ℂ) =ᵐ[volume] fun x => u (-x) :=
  MeasureTheory.Lp.coeFn_compMeasurePreserving u (Measure.measurePreserving_neg volume)

theorem inner_eq_zero_of_even_odd {u v : L²}
    (hu : reflectL2 u = u) (hv : reflectL2 v = -v) :
    ⟪u, v⟫_ℂ = 0 := by
  have hisom : ⟪reflectL2 u, reflectL2 v⟫_ℂ = ⟪u, v⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    have hcoe : (fun x : ℝ => inner ℂ ((reflectL2 u) x) ((reflectL2 v) x)) =ᵐ[volume]
        fun x : ℝ => inner ℂ (u (-x)) (v (-x)) := by
      filter_upwards [reflectL2_coeFn u, reflectL2_coeFn v] with x hux hvx
      rw [hux, hvx]
    rw [integral_congr_ae hcoe]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x : ℝ => inner ℂ (u x) (v x))
  rw [hu, hv, inner_neg_right] at hisom
  have h2 : (2 : ℂ) * ⟪u, v⟫_ℂ = 0 := by linear_combination -hisom
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

theorem betaPlusL2_even (lam : ℝ) : reflectL2 (betaPlusL2 lam) = betaPlusL2 lam := by
  apply MeasureTheory.Lp.ext
  filter_upwards [reflectL2_coeFn (betaPlusL2 lam), betaPlusL2_coeFn lam,
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      (betaPlusL2_coeFn lam)]
    with x h1 h2 h3
  have h3' : (betaPlusL2 lam : ℝ → ℂ) (-x) =
      (Set.Icc (-lam) lam).indicator (fun _ : ℝ => (1 : ℂ)) (-x) := h3
  rw [h1, h2, h3']
  by_cases hx : x ∈ Set.Icc (-lam) lam
  · have hnx : -x ∈ Set.Icc (-lam) lam := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simp [hx, hnx]
  · have hnx : -x ∉ Set.Icc (-lam) lam := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
    simp [hx, hnx]

theorem betaPlusImageL2_even (lam : ℝ) (hl : 0 < lam) :
    reflectL2 (betaPlusImageL2 lam hl) = betaPlusImageL2 lam hl := by
  apply MeasureTheory.Lp.ext
  filter_upwards [reflectL2_coeFn (betaPlusImageL2 lam hl), betaPlusImageL2_coeFn lam hl,
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      (betaPlusImageL2_coeFn lam hl)]
    with x h1 h2 h3
  have h3' : (betaPlusImageL2 lam hl : ℝ → ℂ) (-x) =
      (Set.Icc (-lam) lam).indicator (fun y : ℝ => (potentialCoeff lam y : ℂ)) (-x) := h3
  rw [h1, h2, h3']
  by_cases hx : x ∈ Set.Icc (-lam) lam
  · have hnx : -x ∈ Set.Icc (-lam) lam := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simp [hx, hnx, potentialCoeff]
  · have hnx : -x ∉ Set.Icc (-lam) lam := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
    simp [hx, hnx]

theorem betaMinusL2_odd (lam : ℝ) : reflectL2 (betaMinusL2 lam) = -betaMinusL2 lam := by
  apply MeasureTheory.Lp.ext
  filter_upwards [reflectL2_coeFn (betaMinusL2 lam), MeasureTheory.Lp.coeFn_neg (betaMinusL2 lam),
    betaMinusL2_coeFn lam,
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      (betaMinusL2_coeFn lam)]
    with x h1 hneg h2 h3
  have h3' : (betaMinusL2 lam : ℝ → ℂ) (-x) =
      (Set.Icc (-lam) lam).indicator (fun y : ℝ => (y : ℂ)) (-x) := h3
  rw [h1, hneg, Pi.neg_apply, h2, h3']
  by_cases hx : x ∈ Set.Icc (-lam) lam
  · have hnx : -x ∈ Set.Icc (-lam) lam := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simp [hx, hnx]
  · have hnx : -x ∉ Set.Icc (-lam) lam := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
    simp [hx, hnx]

theorem betaMinusImageL2_odd (lam : ℝ) (hl : 0 < lam) :
    reflectL2 (betaMinusImageL2 lam hl) = -betaMinusImageL2 lam hl := by
  apply MeasureTheory.Lp.ext
  filter_upwards [reflectL2_coeFn (betaMinusImageL2 lam hl),
    MeasureTheory.Lp.coeFn_neg (betaMinusImageL2 lam hl),
    betaMinusImageL2_coeFn lam hl,
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      (betaMinusImageL2_coeFn lam hl)]
    with x h1 hneg h2 h3
  have h3' : (betaMinusImageL2 lam hl : ℝ → ℂ) (-x) =
      (Set.Icc (-lam) lam).indicator
        (fun y : ℝ => ((2 * y + potentialCoeff lam y * y : ℝ) : ℂ)) (-x) := h3
  rw [h1, hneg, Pi.neg_apply, h2, h3']
  by_cases hx : x ∈ Set.Icc (-lam) lam
  · have hnx : -x ∈ Set.Icc (-lam) lam := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hnx, potentialCoeff]
    push_cast
    ring
  · have hnx : -x ∉ Set.Icc (-lam) lam := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
    simp [hx, hnx]

theorem fourier_fourier_eq_reflect (u : L²) : 𝓕 (𝓕 u) = reflectL2 u := by
  set p := fun u : L² => 𝓕 (𝓕 u) = reflectL2 u
  refine DenseRange.induction_on (p := p)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) u ?_ ?_
  · refine isClosed_eq (continuous_fourier.comp continuous_fourier) reflectL2_continuous
  · intro f
    dsimp only [p]
    change 𝓕 (𝓕 (f.toLp 2 volume)) = reflectL2 (f.toLp 2 volume)
    rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
    have hcomp : 𝓕 (𝓕 f) =
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv) f := by
      have h1 := SchwartzMap.fourierInv_apply_eq (𝓕 f)
      rw [FourierTransform.fourierInv_fourier_eq] at h1
      have h2 := congrArg (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv) h1
      have hinv : (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv)
          ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
            (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv) (𝓕 (𝓕 f))) =
          𝓕 (𝓕 f) := by
        ext x; simp
      rw [hinv] at h2
      exact h2.symm
    rw [hcomp]
    apply MeasureTheory.Lp.ext
    filter_upwards [((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv) f).coeFn_toLp 2 volume,
      reflectL2_coeFn (f.toLp 2 volume),
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
        (f.coeFn_toLp 2 volume)]
      with x hx1 hx2 hx3
    have hx3' : (f.toLp 2 volume : ℝ → ℂ) (-x) = f (-x) := hx3
    rw [hx1, hx2, hx3']
    simp

theorem reflect_fourier_comm (u : L²) : reflectL2 (𝓕 u) = 𝓕 (reflectL2 u) := by
  have h1 := fourier_fourier_eq_reflect (𝓕 u)
  have h2 := congrArg (𝓕 : L² → L²) (fourier_fourier_eq_reflect u)
  exact h1.symm.trans h2

private theorem lp_fourier_neg (u : L²) : 𝓕 (-u) = -𝓕 u :=
  (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).map_neg u

private theorem lp_fourierInv_neg (u : L²) : 𝓕⁻ (-u) = -𝓕⁻ u :=
  (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm.map_neg u

theorem betaPlusHatL2_even (lam : ℝ) :
    reflectL2 (betaPlusHatL2 lam) = betaPlusHatL2 lam := by
  rw [betaPlusHatL2, reflect_fourier_comm, betaPlusL2_even]

theorem betaMinusHatL2_odd (lam : ℝ) :
    reflectL2 (betaMinusHatL2 lam) = -betaMinusHatL2 lam := by
  rw [betaMinusHatL2, reflect_fourier_comm, betaMinusL2_odd, lp_fourier_neg]

def conjSchwartz (f : 𝓢) : 𝓢 :=
  f.postcompCLM (starL' ℝ).toContinuousLinearMap

def conjL2 : L² →L[ℝ] L² :=
  (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.compLpL (p := 2) (μ := volume)

theorem conjL2_coeFn (u : L²) :
    (conjL2 u : ℝ → ℂ) =ᵐ[volume] fun x => star (u x) := by
  filter_upwards [ContinuousLinearMap.coeFn_compLpL
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap u] with x hx
  simpa [conjL2] using hx

theorem inner_conjL2 (u v : L²) :
    ⟪conjL2 u, conjL2 v⟫_ℂ = starRingEnd ℂ ⟪u, v⟫_ℂ := by
  rw [inner_conj_symm, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [conjL2_coeFn u, conjL2_coeFn v] with x hu hv
  rw [RCLike.inner_apply, RCLike.inner_apply, hu, hv]
  simp only [starRingEnd_apply, star_star]
  ring

theorem conjL2_schwartz (f : 𝓢) :
    conjL2 (f.toLp 2) = (conjSchwartz f).toLp 2 := by
  apply MeasureTheory.Lp.ext
  filter_upwards [conjL2_coeFn (f.toLp 2), f.coeFn_toLp 2 volume,
    (conjSchwartz f).coeFn_toLp 2 volume] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]
  simp [conjSchwartz, SchwartzMap.postcompCLM_apply]

private theorem conjL2_fourier (w : L²) :
    conjL2 (𝓕 w) = reflectL2 (𝓕 (conjL2 w)) := by
  set q := fun w : L² => conjL2 (𝓕 w) = reflectL2 (𝓕 (conjL2 w))
  refine DenseRange.induction_on (p := q)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) w ?_ ?_
  · refine isClosed_eq (conjL2.continuous.comp continuous_fourier)
      (reflectL2_continuous.comp (continuous_fourier.comp conjL2.continuous))
  · intro f
    dsimp only [q]
    change conjL2 (𝓕 (f.toLp 2 volume)) = reflectL2 (𝓕 (conjL2 (f.toLp 2 volume)))
    rw [SchwartzMap.toLp_fourier_eq, conjL2_schwartz, conjL2_schwartz,
      SchwartzMap.toLp_fourier_eq]
    apply MeasureTheory.Lp.ext
    filter_upwards [(conjSchwartz (𝓕 f)).coeFn_toLp 2 volume,
      reflectL2_coeFn ((𝓕 (conjSchwartz f)).toLp 2 volume),
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
        ((𝓕 (conjSchwartz f)).coeFn_toLp 2 volume)]
      with x hx1 hx2 hx3
    have hx3' : ((𝓕 (conjSchwartz f)).toLp 2 volume : ℝ → ℂ) (-x) = (𝓕 (conjSchwartz f)) (-x) := hx3
    rw [hx1, hx2, hx3']
    simp only [conjSchwartz, SchwartzMap.postcompCLM_apply, ContinuousLinearEquiv.coe_coe,
      starL'_apply, SchwartzMap.fourier_coe]
    rw [Real.fourier_eq, Real.fourier_eq, ← starRingEnd_apply, ← integral_conj]
    apply integral_congr_ae
    filter_upwards with y
    change star (𝐞 (-inner ℝ y x) • f y) =
      𝐞 (-inner ℝ y (-x)) • star (f y)
    simp only [Circle.smul_def, smul_eq_mul, star_mul]
    rw [mul_comm (star (f y))]
    congr 1
    change starRingEnd ℂ ((𝐞 (-inner ℝ y x) : Circle) : ℂ) =
      ((𝐞 (-inner ℝ y (-x)) : Circle) : ℂ)
    rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, inner_neg_right, neg_neg]

private theorem conjL2_betaPlusL2 (lam : ℝ) : conjL2 (betaPlusL2 lam) = betaPlusL2 lam := by
  apply MeasureTheory.Lp.ext
  filter_upwards [conjL2_coeFn (betaPlusL2 lam), betaPlusL2_coeFn lam] with x hx1 hx2
  rw [hx1, hx2]
  by_cases h : x ∈ Set.Icc (-lam) lam <;> simp [h]

private theorem conjL2_betaPlusImageL2 (lam : ℝ) (hl : 0 < lam) :
    conjL2 (betaPlusImageL2 lam hl) = betaPlusImageL2 lam hl := by
  apply MeasureTheory.Lp.ext
  filter_upwards [conjL2_coeFn (betaPlusImageL2 lam hl),
    betaPlusImageL2_coeFn lam hl] with x hx1 hx2
  rw [hx1, hx2]
  by_cases h : x ∈ Set.Icc (-lam) lam <;> simp [h]

private theorem conjL2_betaMinusL2 (lam : ℝ) : conjL2 (betaMinusL2 lam) = betaMinusL2 lam := by
  apply MeasureTheory.Lp.ext
  filter_upwards [conjL2_coeFn (betaMinusL2 lam), betaMinusL2_coeFn lam] with x hx1 hx2
  rw [hx1, hx2]
  by_cases h : x ∈ Set.Icc (-lam) lam <;> simp [h]

private theorem conjL2_betaMinusImageL2 (lam : ℝ) (hl : 0 < lam) :
    conjL2 (betaMinusImageL2 lam hl) = betaMinusImageL2 lam hl := by
  apply MeasureTheory.Lp.ext
  filter_upwards [conjL2_coeFn (betaMinusImageL2 lam hl),
    betaMinusImageL2_coeFn lam hl] with x hx1 hx2
  rw [hx1, hx2]
  by_cases h : x ∈ Set.Icc (-lam) lam <;> simp [h]

/-- All four Connes–Moscovici boundary vectors `β₊, β̂₊, β₋, β̂₋` lie in `(prolateWMin lam)†.domain`. -/
def betaPlusWMinDom (lam : ℝ) (hl : 0 < lam) : (prolateWMin lam)†.domain :=
  ⟨betaPlusL2 lam, mem_wminAdjoint_of_wmax (betaPlusL2_mem_WMax lam hl)⟩

def betaPlusHatWMinDom (lam : ℝ) (hl : 0 < lam) : (prolateWMin lam)†.domain :=
  ⟨betaPlusHatL2 lam, mem_wminAdjoint_of_wmax (betaPlusHatL2_mem_WMax lam hl)⟩

def betaMinusWMinDom (lam : ℝ) (hl : 0 < lam) : (prolateWMin lam)†.domain :=
  ⟨betaMinusL2 lam, mem_wminAdjoint_of_wmax (betaMinusL2_mem_WMax lam hl)⟩

def betaMinusHatWMinDom (lam : ℝ) (hl : 0 < lam) : (prolateWMin lam)†.domain :=
  ⟨betaMinusHatL2 lam, mem_wminAdjoint_of_wmax (betaMinusHatL2_mem_WMax lam hl)⟩

theorem lagrangeGreen_betaPlus_self (lam : ℝ) (hl : 0 < lam) :
    lagrangeGreen (prolateWMin lam) (betaPlusWMinDom lam hl) (betaPlusWMinDom lam hl) = 0 := by
  rw [lagrangeGreen_eq_wmax lam (betaPlusWMinDom lam hl) (betaPlusWMinDom lam hl) (betaPlusL2_mem_WMax lam hl) (betaPlusL2_mem_WMax lam hl)]
  dsimp only [betaPlusWMinDom]
  rw [prolateWMax_apply_betaPlusL2 lam hl]
  have hreal : starRingEnd ℂ ⟪betaPlusImageL2 lam hl, betaPlusL2 lam⟫_ℂ =
      ⟪betaPlusImageL2 lam hl, betaPlusL2 lam⟫_ℂ := by
    rw [← inner_conjL2, conjL2_betaPlusImageL2, conjL2_betaPlusL2]
  have h2 : ⟪betaPlusL2 lam, betaPlusImageL2 lam hl⟫_ℂ =
      starRingEnd ℂ ⟪betaPlusImageL2 lam hl, betaPlusL2 lam⟫_ℂ := (inner_conj_symm _ _).symm
  rw [h2, hreal, sub_self]

theorem lagrangeGreen_betaMinus_self (lam : ℝ) (hl : 0 < lam) :
    lagrangeGreen (prolateWMin lam) (betaMinusWMinDom lam hl) (betaMinusWMinDom lam hl) = 0 := by
  rw [lagrangeGreen_eq_wmax lam (betaMinusWMinDom lam hl) (betaMinusWMinDom lam hl) (betaMinusL2_mem_WMax lam hl) (betaMinusL2_mem_WMax lam hl)]
  dsimp only [betaMinusWMinDom]
  rw [prolateWMax_apply_betaMinusL2 lam hl]
  have hreal : starRingEnd ℂ ⟪betaMinusImageL2 lam hl, betaMinusL2 lam⟫_ℂ =
      ⟪betaMinusImageL2 lam hl, betaMinusL2 lam⟫_ℂ := by
    rw [← inner_conjL2, conjL2_betaMinusImageL2, conjL2_betaMinusL2]
  have h2 : ⟪betaMinusL2 lam, betaMinusImageL2 lam hl⟫_ℂ =
      starRingEnd ℂ ⟪betaMinusImageL2 lam hl, betaMinusL2 lam⟫_ℂ := (inner_conj_symm _ _).symm
  rw [h2, hreal, sub_self]

theorem lagrangeGreen_betaPlusHat_self (lam : ℝ) (hl : 0 < lam) :
    lagrangeGreen (prolateWMin lam)
      (betaPlusHatWMinDom lam hl) (betaPlusHatWMinDom lam hl) = 0 := by
  have h := lagrangeGreen_fourier lam (betaPlusWMinDom lam hl) (betaPlusWMinDom lam hl)
  exact h.trans (lagrangeGreen_betaPlus_self lam hl)

theorem lagrangeGreen_betaMinusHat_self (lam : ℝ) (hl : 0 < lam) :
    lagrangeGreen (prolateWMin lam)
      (betaMinusHatWMinDom lam hl) (betaMinusHatWMinDom lam hl) = 0 := by
  have h := lagrangeGreen_fourier lam (betaMinusWMinDom lam hl) (betaMinusWMinDom lam hl)
  exact h.trans (lagrangeGreen_betaMinus_self lam hl)

theorem lagrangeGreen_betaPlus_betaMinus (lam : ℝ) (hl : 0 < lam) :
    lagrangeGreen (prolateWMin lam) (betaPlusWMinDom lam hl) (betaMinusWMinDom lam hl) = 0 := by
  rw [lagrangeGreen_eq_wmax lam (betaPlusWMinDom lam hl) (betaMinusWMinDom lam hl) (betaPlusL2_mem_WMax lam hl) (betaMinusL2_mem_WMax lam hl)]
  dsimp only [betaPlusWMinDom, betaMinusWMinDom]
  rw [prolateWMax_apply_betaPlusL2 lam hl, prolateWMax_apply_betaMinusL2 lam hl]
  rw [inner_eq_zero_of_even_odd (betaPlusImageL2_even lam hl) (betaMinusL2_odd lam),
    inner_eq_zero_of_even_odd (betaPlusL2_even lam) (betaMinusImageL2_odd lam hl),
    sub_zero]

theorem lagrangeGreen_betaPlus_betaMinusHat (lam : ℝ) (hl : 0 < lam) :
    lagrangeGreen (prolateWMin lam) (betaPlusWMinDom lam hl) (betaMinusHatWMinDom lam hl) = 0 := by
  rw [lagrangeGreen_eq_wmax lam (betaPlusWMinDom lam hl) (betaMinusHatWMinDom lam hl) (betaPlusL2_mem_WMax lam hl) (betaMinusHatL2_mem_WMax lam hl)]
  dsimp only [betaPlusWMinDom, betaMinusHatWMinDom]
  rw [prolateWMax_apply_betaPlusL2 lam hl]
  have hWbm : prolateWMax lam ⟨betaMinusHatL2 lam, betaMinusHatL2_mem_WMax lam hl⟩ =
      𝓕 (betaMinusImageL2 lam hl) := by
    rw [← prolateWMax_apply_betaMinusL2 lam hl]
    exact prolateWMax_fourier lam ⟨betaMinusL2 lam, betaMinusL2_mem_WMax lam hl⟩
  rw [hWbm]
  have hWbm_odd : reflectL2 (𝓕 (betaMinusImageL2 lam hl)) = -𝓕 (betaMinusImageL2 lam hl) := by
    rw [reflect_fourier_comm, betaMinusImageL2_odd, lp_fourier_neg]
  rw [inner_eq_zero_of_even_odd (betaPlusImageL2_even lam hl) (betaMinusHatL2_odd lam),
    inner_eq_zero_of_even_odd (betaPlusL2_even lam) hWbm_odd, sub_zero]

theorem lagrangeGreen_betaPlusHat_betaMinus (lam : ℝ) (hl : 0 < lam) :
    lagrangeGreen (prolateWMin lam) (betaPlusHatWMinDom lam hl) (betaMinusWMinDom lam hl) = 0 := by
  rw [lagrangeGreen_eq_wmax lam (betaPlusHatWMinDom lam hl) (betaMinusWMinDom lam hl) (betaPlusHatL2_mem_WMax lam hl) (betaMinusL2_mem_WMax lam hl)]
  dsimp only [betaPlusHatWMinDom, betaMinusWMinDom]
  rw [prolateWMax_apply_betaMinusL2 lam hl]
  have hWbp : prolateWMax lam ⟨betaPlusHatL2 lam, betaPlusHatL2_mem_WMax lam hl⟩ =
      𝓕 (betaPlusImageL2 lam hl) := by
    rw [← prolateWMax_apply_betaPlusL2 lam hl]
    exact prolateWMax_fourier lam ⟨betaPlusL2 lam, betaPlusL2_mem_WMax lam hl⟩
  rw [hWbp]
  have hWbp_even : reflectL2 (𝓕 (betaPlusImageL2 lam hl)) = 𝓕 (betaPlusImageL2 lam hl) := by
    rw [reflect_fourier_comm, betaPlusImageL2_even]
  rw [inner_eq_zero_of_even_odd hWbp_even (betaMinusL2_odd lam),
    inner_eq_zero_of_even_odd (betaPlusHatL2_even lam) (betaMinusImageL2_odd lam hl), sub_zero]

theorem lagrangeGreen_betaPlusHat_betaMinusHat (lam : ℝ) (hl : 0 < lam) :
    lagrangeGreen (prolateWMin lam)
      (betaPlusHatWMinDom lam hl) (betaMinusHatWMinDom lam hl) = 0 := by
  have h := lagrangeGreen_fourier lam (betaPlusWMinDom lam hl) (betaMinusWMinDom lam hl)
  exact h.trans (lagrangeGreen_betaPlus_betaMinus lam hl)

theorem lagrangeGreen_betaPlus_betaPlusHat (lam : ℝ) (hl : 0 < lam) :
    lagrangeGreen (prolateWMin lam) (betaPlusWMinDom lam hl) (betaPlusHatWMinDom lam hl) = 0 := by
  rw [lagrangeGreen_eq_wmax lam (betaPlusWMinDom lam hl) (betaPlusHatWMinDom lam hl) (betaPlusL2_mem_WMax lam hl) (betaPlusHatL2_mem_WMax lam hl)]
  dsimp only [betaPlusWMinDom, betaPlusHatWMinDom]
  rw [prolateWMax_apply_betaPlusL2 lam hl]
  have hWbp : prolateWMax lam ⟨betaPlusHatL2 lam, betaPlusHatL2_mem_WMax lam hl⟩ =
      𝓕 (betaPlusImageL2 lam hl) := by
    rw [← prolateWMax_apply_betaPlusL2 lam hl]
    exact prolateWMax_fourier lam ⟨betaPlusL2 lam, betaPlusL2_mem_WMax lam hl⟩
  rw [hWbp]
  have hF_inv : 𝓕 (betaPlusL2 lam) = 𝓕⁻ (betaPlusL2 lam) := by
    have h1 : 𝓕 (𝓕 (betaPlusL2 lam)) = reflectL2 (betaPlusL2 lam) :=
      fourier_fourier_eq_reflect _
    rw [betaPlusL2_even] at h1
    have h2 := congrArg (𝓕⁻ : L² → L²) h1
    rwa [FourierTransform.fourierInv_fourier_eq] at h2
  have hpair : ⟪betaPlusL2 lam, 𝓕 (betaPlusImageL2 lam hl)⟫_ℂ =
      ⟪betaPlusHatL2 lam, betaPlusImageL2 lam hl⟫_ℂ := by
    calc
      ⟪betaPlusL2 lam, 𝓕 (betaPlusImageL2 lam hl)⟫_ℂ
          = ⟪𝓕 (𝓕⁻ (betaPlusL2 lam)), 𝓕 (betaPlusImageL2 lam hl)⟫_ℂ := by
            rw [FourierTransform.fourier_fourierInv_eq]
      _ = ⟪𝓕⁻ (betaPlusL2 lam), betaPlusImageL2 lam hl⟫_ℂ :=
          MeasureTheory.Lp.inner_fourier_eq _ _
      _ = ⟪betaPlusHatL2 lam, betaPlusImageL2 lam hl⟫_ℂ := by
          rw [← hF_inv]; rfl
  have hconj_hat : conjL2 (betaPlusHatL2 lam) = betaPlusHatL2 lam := by
    rw [betaPlusHatL2, conjL2_fourier, conjL2_betaPlusL2, ← betaPlusHatL2, betaPlusHatL2_even]
  have hreal_inner : ⟪betaPlusHatL2 lam, betaPlusImageL2 lam hl⟫_ℂ =
      ⟪betaPlusImageL2 lam hl, betaPlusHatL2 lam⟫_ℂ := by
    rw [← inner_conj_symm, ← inner_conjL2, conjL2_betaPlusImageL2, hconj_hat]
  rw [hpair, hreal_inner, sub_self]

theorem lagrangeGreen_betaMinus_betaMinusHat (lam : ℝ) (hl : 0 < lam) :
    lagrangeGreen (prolateWMin lam) (betaMinusWMinDom lam hl) (betaMinusHatWMinDom lam hl) = 0 := by
  rw [lagrangeGreen_eq_wmax lam (betaMinusWMinDom lam hl) (betaMinusHatWMinDom lam hl) (betaMinusL2_mem_WMax lam hl) (betaMinusHatL2_mem_WMax lam hl)]
  dsimp only [betaMinusWMinDom, betaMinusHatWMinDom]
  rw [prolateWMax_apply_betaMinusL2 lam hl]
  have hWbm : prolateWMax lam ⟨betaMinusHatL2 lam, betaMinusHatL2_mem_WMax lam hl⟩ =
      𝓕 (betaMinusImageL2 lam hl) := by
    rw [← prolateWMax_apply_betaMinusL2 lam hl]
    exact prolateWMax_fourier lam ⟨betaMinusL2 lam, betaMinusL2_mem_WMax lam hl⟩
  rw [hWbm]
  have hF_inv : 𝓕 (betaMinusL2 lam) = -𝓕⁻ (betaMinusL2 lam) := by
    have h1 : 𝓕 (𝓕 (betaMinusL2 lam)) = reflectL2 (betaMinusL2 lam) :=
      fourier_fourier_eq_reflect _
    rw [betaMinusL2_odd] at h1
    have h2 := congrArg (𝓕⁻ : L² → L²) h1
    rw [FourierTransform.fourierInv_fourier_eq, lp_fourierInv_neg] at h2
    exact h2
  have hpair : ⟪betaMinusL2 lam, 𝓕 (betaMinusImageL2 lam hl)⟫_ℂ =
      -⟪betaMinusHatL2 lam, betaMinusImageL2 lam hl⟫_ℂ := by
    calc
      ⟪betaMinusL2 lam, 𝓕 (betaMinusImageL2 lam hl)⟫_ℂ
          = ⟪𝓕 (𝓕⁻ (betaMinusL2 lam)), 𝓕 (betaMinusImageL2 lam hl)⟫_ℂ := by
            rw [FourierTransform.fourier_fourierInv_eq]
      _ = ⟪𝓕⁻ (betaMinusL2 lam), betaMinusImageL2 lam hl⟫_ℂ :=
          MeasureTheory.Lp.inner_fourier_eq _ _
      _ = ⟪-betaMinusHatL2 lam, betaMinusImageL2 lam hl⟫_ℂ := by
          have hneg : 𝓕⁻ (betaMinusL2 lam) = -betaMinusHatL2 lam := by
            rw [betaMinusHatL2, hF_inv, neg_neg]
          rw [hneg]
      _ = -⟪betaMinusHatL2 lam, betaMinusImageL2 lam hl⟫_ℂ := inner_neg_left _ _
  have hconj_hat : conjL2 (betaMinusHatL2 lam) = -betaMinusHatL2 lam := by
    rw [betaMinusHatL2, conjL2_fourier, conjL2_betaMinusL2, ← betaMinusHatL2, betaMinusHatL2_odd]
  have himag_inner : -⟪betaMinusHatL2 lam, betaMinusImageL2 lam hl⟫_ℂ =
      ⟪betaMinusImageL2 lam hl, betaMinusHatL2 lam⟫_ℂ := by
    rw [← inner_conj_symm, ← inner_conjL2, conjL2_betaMinusImageL2, hconj_hat,
      inner_neg_right, neg_neg]
  rw [hpair, himag_inner, sub_self]

/-- The actual `L²(ℝ)` subspace spanned by `{[β₊], [β̂₊], [β₋], [β̂₋]}` inside
`BoundarySpace (prolateWMin lam)`. -/
def L0_analytic (lam : ℝ) (hl : 0 < lam) : Submodule ℂ (BoundarySpace (prolateWMin lam)) :=
  Submodule.span ℂ
    {boundaryQuot (prolateWMin lam) (betaPlusWMinDom lam hl),
     boundaryQuot (prolateWMin lam) (betaPlusHatWMinDom lam hl),
     boundaryQuot (prolateWMin lam) (betaMinusWMinDom lam hl),
     boundaryQuot (prolateWMin lam) (betaMinusHatWMinDom lam hl)}

/-- The four actual representatives in `Dom((prolateWMin lam)†)`, in the order
`β₊, β̂₊, β₋, β̂₋`. -/
def betaAnalyticRepresentatives (lam : ℝ) (hl : 0 < lam) :
    Fin 4 → (prolateWMin lam)†.domain :=
  ![betaPlusWMinDom lam hl, betaPlusHatWMinDom lam hl,
    betaMinusWMinDom lam hl, betaMinusHatWMinDom lam hl]

/-- A finite linear combination of the four quotient classes vanishes exactly
when the same linear combination of their adjoint-domain representatives
belongs to the minimal domain. This identifies the precise minimal-domain
statement needed for independence; it does not assert that statement. -/
theorem betaAnalyticCombination_eq_zero_iff_mem_minimalDomain
    (lam : ℝ) (hl : 0 < lam) (c : Fin 4 → ℂ) :
    (∑ i : Fin 4, c i •
      boundaryQuot (prolateWMin lam) (betaAnalyticRepresentatives lam hl i) = 0) ↔
      (∑ i : Fin 4, c i • betaAnalyticRepresentatives lam hl i) ∈
        domInAdjoint (prolateWMin lam) := by
  change ((domInAdjoint (prolateWMin lam)).mkQ
      (∑ i : Fin 4, c i • betaAnalyticRepresentatives lam hl i) = 0) ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- **Exact endpoint-analysis contract for independence of the four actual
boundary classes.** Their quotient classes are linearly independent iff every
linear combination of their representatives that lies in the minimal domain
has all coefficients zero. Proving the right-hand condition requires the
endpoint/minimal-domain analysis and is not supplied here. -/
theorem betaAnalyticClasses_linearIndependent_iff_minimalDomain
    (lam : ℝ) (hl : 0 < lam) :
    LinearIndependent ℂ
      (fun i : Fin 4 => boundaryQuot (prolateWMin lam)
        (betaAnalyticRepresentatives lam hl i)) ↔
      ∀ c : Fin 4 → ℂ,
        (∑ i : Fin 4, c i • betaAnalyticRepresentatives lam hl i) ∈
          domInAdjoint (prolateWMin lam) → ∀ i : Fin 4, c i = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hind c hc i
    exact hind c
      ((betaAnalyticCombination_eq_zero_iff_mem_minimalDomain lam hl c).2 hc) i
  · intro h c hc i
    exact h c
      ((betaAnalyticCombination_eq_zero_iff_mem_minimalDomain lam hl c).1 hc) i

/-- The four-dimensional claim for `L0_analytic` is equivalent to linear
independence of the four concrete quotient classes, since this subspace is
their span. -/
theorem L0_analytic_finrank_eq_four_iff_linearIndependent
    (lam : ℝ) (hl : 0 < lam) :
    Module.finrank ℂ (L0_analytic lam hl) = 4 ↔
      LinearIndependent ℂ
        (fun i : Fin 4 => boundaryQuot (prolateWMin lam)
          (betaAnalyticRepresentatives lam hl i)) := by
  let b : Fin 4 → BoundarySpace (prolateWMin lam) := fun i =>
    boundaryQuot (prolateWMin lam) (betaAnalyticRepresentatives lam hl i)
  have hspan : L0_analytic lam hl = Submodule.span ℂ (Set.range b) := by
    apply le_antisymm
    · rw [L0_analytic]
      apply Submodule.span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h | h | h | h
      · exact Submodule.subset_span ⟨0, by simp [b, betaAnalyticRepresentatives, h]⟩
      · exact Submodule.subset_span ⟨1, by simp [b, betaAnalyticRepresentatives, h]⟩
      · exact Submodule.subset_span ⟨2, by simp [b, betaAnalyticRepresentatives, h]⟩
      · exact Submodule.subset_span ⟨3, by simp [b, betaAnalyticRepresentatives, h]⟩
    · apply Submodule.span_le.mpr
      rintro x ⟨i, rfl⟩
      rw [L0_analytic]
      fin_cases i <;>
        apply Submodule.subset_span <;>
        simp [b, betaAnalyticRepresentatives]
  rw [hspan]
  constructor
  · intro hfin
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change 4 = Module.finrank ℂ (Submodule.span ℂ (Set.range b))
    exact hfin.symm
  · intro hli
    rw [finrank_span_eq_card hli]
    simp

/-- **Isotropy of the actual `L²(ℝ)` forced subspace `L0_analytic lam hl`:**
with zero assumed boundary packages, the four concrete vectors `{β₊, β̂₊, β₋, β̂₋}`
span a `boundaryRealForm`-isotropic subspace of `BoundarySpace (prolateWMin lam)`. -/
theorem L0_analytic_isIsotropic (lam : ℝ) (hl : 0 < lam) :
    IsIsotropic (boundaryRealForm (prolateWMin lam)
      (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam))
      ((L0_analytic lam hl).restrictScalars ℝ) := by
  have hsym := prolateWMin_isSymmetric lam
  have hd := prolateWMin_hasDenseDomain lam
  have hgen_orth :
      ∀ x ∈ ({betaPlusWMinDom lam hl, betaPlusHatWMinDom lam hl,
          betaMinusWMinDom lam hl, betaMinusHatWMinDom lam hl} :
          Set ((prolateWMin lam)†.domain)),
      ∀ y ∈ ({betaPlusWMinDom lam hl, betaPlusHatWMinDom lam hl,
          betaMinusWMinDom lam hl, betaMinusHatWMinDom lam hl} :
          Set ((prolateWMin lam)†.domain)),
        lagrangeGreen (prolateWMin lam) x y = 0 := by
    rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl)
    · exact lagrangeGreen_betaPlus_self lam hl
    · exact lagrangeGreen_betaPlus_betaPlusHat lam hl
    · exact lagrangeGreen_betaPlus_betaMinus lam hl
    · exact lagrangeGreen_betaPlus_betaMinusHat lam hl
    · rw [lagrangeGreen_skewHermitian, lagrangeGreen_betaPlus_betaPlusHat lam hl,
        _root_.map_zero, neg_zero]
    · exact lagrangeGreen_betaPlusHat_self lam hl
    · exact lagrangeGreen_betaPlusHat_betaMinus lam hl
    · exact lagrangeGreen_betaPlusHat_betaMinusHat lam hl
    · rw [lagrangeGreen_skewHermitian, lagrangeGreen_betaPlus_betaMinus lam hl,
        _root_.map_zero, neg_zero]
    · rw [lagrangeGreen_skewHermitian, lagrangeGreen_betaPlusHat_betaMinus lam hl,
        _root_.map_zero, neg_zero]
    · exact lagrangeGreen_betaMinus_self lam hl
    · exact lagrangeGreen_betaMinus_betaMinusHat lam hl
    · rw [lagrangeGreen_skewHermitian, lagrangeGreen_betaPlus_betaMinusHat lam hl,
        _root_.map_zero, neg_zero]
    · rw [lagrangeGreen_skewHermitian, lagrangeGreen_betaPlusHat_betaMinusHat lam hl,
        _root_.map_zero, neg_zero]
    · rw [lagrangeGreen_skewHermitian, lagrangeGreen_betaMinus_betaMinusHat lam hl,
        _root_.map_zero, neg_zero]
    · exact lagrangeGreen_betaMinusHat_self lam hl
  have hcomplex : ∀ u ∈ L0_analytic lam hl, ∀ v ∈ L0_analytic lam hl,
      boundaryForm (prolateWMin lam) hsym hd u v = 0 := by
    intro u hu v hv
    have hleft : ∀ w ∈ L0_analytic lam hl,
        ∀ y ∈ ({betaPlusWMinDom lam hl, betaPlusHatWMinDom lam hl,
            betaMinusWMinDom lam hl, betaMinusHatWMinDom lam hl} :
            Set ((prolateWMin lam)†.domain)),
          boundaryForm (prolateWMin lam) hsym hd w (boundaryQuot (prolateWMin lam) y) = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ (rfl | rfl | rfl | rfl) y hy
        · rw [boundaryForm_mk]; exact hgen_orth _ (by simp) _ hy
        · rw [boundaryForm_mk]; exact hgen_orth _ (by simp) _ hy
        · rw [boundaryForm_mk]; exact hgen_orth _ (by simp) _ hy
        · rw [boundaryForm_mk]; exact hgen_orth _ (by simp) _ hy
      · intro y _
        have h0 : (0 : BoundarySpace (prolateWMin lam)) =
            (0 : ℂ) • (0 : BoundarySpace (prolateWMin lam)) := by simp
        rw [h0, boundaryForm_smul_left, _root_.map_zero, zero_mul]
      · intro a b _ _ ha hb y hy
        rw [boundaryForm_add_left, ha y hy, hb y hy, add_zero]
      · intro c a _ ha y hy
        rw [boundaryForm_smul_left, ha y hy, mul_zero]
    revert hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_
    · rintro _ (rfl | rfl | rfl | rfl)
      · exact hleft u hu _ (by simp)
      · exact hleft u hu _ (by simp)
      · exact hleft u hu _ (by simp)
      · exact hleft u hu _ (by simp)
    · have h0 : (0 : BoundarySpace (prolateWMin lam)) =
          (0 : ℂ) • (0 : BoundarySpace (prolateWMin lam)) := by simp
      rw [h0, boundaryForm_smul_right, zero_mul]
    · intro a b _ _ ha hb
      rw [boundaryForm_add_right, ha, hb, add_zero]
    · intro c a _ ha
      rw [boundaryForm_smul_right, ha, mul_zero]
  intro u hu
  change u ∈ orthogonal (boundaryRealForm (prolateWMin lam) hsym hd)
    ((L0_analytic lam hl).restrictScalars ℝ)
  convert (mem_orthogonal_iff (boundaryRealForm (prolateWMin lam) hsym hd)
    ((L0_analytic lam hl).restrictScalars ℝ) u).mpr fun v hv => ?_
  change (boundaryForm (prolateWMin lam) hsym hd u v).re = 0
  rw [hcomplex u hu v hv, Complex.zero_re]

end InfoGeometry.Canonical.ProlateFourierAndBoundaryVectors

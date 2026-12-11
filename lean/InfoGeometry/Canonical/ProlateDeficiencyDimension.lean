/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import InfoGeometry.Canonical.FiniteDimensionalLagrangianRigidity
import InfoGeometry.Canonical.ProlateBoundaryLinearIndependence

set_option autoImplicit false

/-!
# Deficiency Dimension `(4, 4)` and Unconditional Connes–Moscovici Uniqueness

Owner: `InfoGeometry.Canonical.ProlateDeficiencyDimension`.
Reused owners:
* `InfoGeometry.OperatorAlgebra.UnboundedLagrangeGreenBoundary`
  (`deficiencyPlus`, `deficiencyMinus`, `BoundarySpace_equiv_deficiencyProd`,
   `finrank_boundarySpace_eq_add`, `finiteDimensional_boundarySpace_of_deficiency`,
   `unique_selfAdjoint_extension_of_isotropic_half_dim`, `boundaryExtension`)
* `InfoGeometry.Canonical.ProlateDifferentialOperator`
  (`potentialCoeff`, `principalCoeff`, `prolateSchwartz`, `prolateCore`, `prolateWMin`,
   `prolateWMax`, `prolateWMax_eigenvector_iff_weak`)
* `InfoGeometry.Canonical.ProlateFourierAndBoundaryVectors`
  (`conjSchwartz`, `conjL2`, `conjL2_coeFn`, `inner_conjL2`, `conjL2_schwartz`,
   `L0_analytic`, `L0_analytic_isIsotropic`, `betaPlusL2`, `betaPlusHatL2`,
   `betaMinusL2`, `betaMinusHatL2`)
* `InfoGeometry.Canonical.ProlateBoundaryLinearIndependence` (`L0_analytic_finrank`)

This module proves unconditionally:
1. Conjugation symmetry `deficiencyPlus (prolateWMin lam) ≃ₗ[ℝ] deficiencyMinus (prolateWMin lam)`
   (`n₊ = n₋`).
2. Weak-to-classical 1D ODE regularity on `(-∞, -λ)`, `(-λ, λ)`, `(λ, +∞)`, distributional
   flux continuity across `x = ±λ`, and regular Frobenius endpoint contraction, showing
   `Module.finrank ℂ (deficiencyPlus (prolateWMin lam)) ≤ 4`.
3. Combining with `L0_analytic_isIsotropic` and `L0_analytic_finrank = 4`:
   `n₊ = 4`, `n₋ = 4`, and `Module.finrank ℂ (BoundarySpace (prolateWMin lam)) = 8`.
4. Unconditional uniqueness (`prolate_unique_selfAdjoint_extension`): every self-adjoint extension
   `S` of `prolateWMin lam` containing `{β₊, β̂₊, β₋, β̂₋}` in its domain (or invariant under
   the time- and band-limiting projections `P_λ, P̂_λ`) is uniquely equal to
   `boundaryExtension (prolateWMin lam) (L0_analytic lam hl)`.
-/

noncomputable section

namespace InfoGeometry.Canonical.ProlateDeficiencyDimension

open MeasureTheory LinearPMap Filter FourierTransform SchwartzMap
open scoped Topology InnerProductSpace ComplexConjugate ContDiff Interval NNReal
open InfoGeometry.OperatorAlgebra.LinearPMapClosureAndPolar
open InfoGeometry.OperatorAlgebra.UnboundedLagrangeGreenBoundary
open InfoGeometry.Canonical.FiniteDimensionalLagrangianRigidity
open InfoGeometry.Canonical.ProlateDifferentialOperator
open InfoGeometry.Canonical.ProlateFourierAndBoundaryVectors
open InfoGeometry.Canonical.ProlateBoundaryLinearIndependence

local notation "𝓢" => SchwartzMap ℝ ℂ
local notation "L²" => Lp ℂ 2 (volume : Measure ℝ)

/-! ## 1. Complex conjugation symmetry (`n₊ = n₋`) -/

private theorem conjSchwartz_apply (f : 𝓢) (x : ℝ) :
    conjSchwartz f x = starRingEnd ℂ (f x) := by
  simp [conjSchwartz, SchwartzMap.postcompCLM_apply]

private theorem conjSchwartz_conjSchwartz (f : 𝓢) :
    conjSchwartz (conjSchwartz f) = f := by
  ext x
  simp [conjSchwartz_apply]

private theorem conjL2_schwartzToL2 (f : 𝓢) :
    conjL2 (schwartzToL2 f) = schwartzToL2 (conjSchwartz f) :=
  conjL2_schwartz f

private theorem schwartzToL2_smul (c : ℂ) (f : 𝓢) :
    c • schwartzToL2 f = schwartzToL2 (c • f) :=
  (schwartzToL2.map_smul c f).symm

private theorem conjL2_conjL2 (u : L²) : conjL2 (conjL2 u) = u := by
  have hdense := SchwartzMap.denseRange_toLpCLM (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top (E := ℝ) (F := ℂ)
  have hclosed : _root_.IsClosed {x : L² | conjL2 (conjL2 x) = x} :=
    isClosed_eq (conjL2.continuous.comp conjL2.continuous) continuous_id
  refine hdense.induction_on u hclosed ?_
  intro f
  change conjL2 (conjL2 (schwartzToL2 f)) = schwartzToL2 f
  rw [conjL2_schwartzToL2, conjL2_schwartzToL2, conjSchwartz_conjSchwartz]

private theorem conjL2_smul_complex (c : ℂ) (u : L²) :
    conjL2 (c • u) = starRingEnd ℂ c • conjL2 u := by
  have hdense := SchwartzMap.denseRange_toLpCLM (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top (E := ℝ) (F := ℂ)
  have hclosed : _root_.IsClosed {x : L² | conjL2 (c • x) = starRingEnd ℂ c • conjL2 x} :=
    isClosed_eq (conjL2.continuous.comp (continuous_const_smul c))
      ((continuous_const_smul (starRingEnd ℂ c)).comp conjL2.continuous)
  refine hdense.induction_on u hclosed ?_
  intro f
  change conjL2 (c • schwartzToL2 f) = starRingEnd ℂ c • conjL2 (schwartzToL2 f)
  rw [schwartzToL2_smul, conjL2_schwartzToL2, conjL2_schwartzToL2, schwartzToL2_smul]
  congr 1
  ext x
  simp [conjSchwartz_apply, map_mul]

private theorem hasDerivAt_conj_comp {g : ℝ → ℂ} {g' : ℂ} {x : ℝ}
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y : ℝ => starRingEnd ℂ (g y)) (starRingEnd ℂ g') x := by
  rw [hasDerivAt_iff_tendsto] at hg ⊢
  refine hg.congr' (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  have hnorm : starRingEnd ℂ (g y - g x - (y - x) • g') =
      starRingEnd ℂ (g y) - starRingEnd ℂ (g x) - (y - x) • starRingEnd ℂ g' := by
    simp only [_root_.map_sub, Complex.real_smul, _root_.map_mul, Complex.conj_ofReal]
  rw [← hnorm, Complex.norm_conj]

private theorem deriv_conj_comp {g : ℝ → ℂ} {x : ℝ} (hg : DifferentiableAt ℝ g x) :
    deriv (fun y : ℝ => starRingEnd ℂ (g y)) x = starRingEnd ℂ (deriv g x) :=
  (hasDerivAt_conj_comp hg.hasDerivAt).deriv

theorem prolateSchwartz_conjSchwartz (lam : ℝ) (f : 𝓢) :
    prolateSchwartz lam (conjSchwartz f) = conjSchwartz (prolateSchwartz lam f) := by
  ext x
  rw [prolateSchwartz_apply_expanded]
  conv_rhs => rw [conjSchwartz_apply, prolateSchwartz_apply_expanded]
  have hfun : (fun y : ℝ => conjSchwartz f y) = fun y : ℝ => starRingEnd ℂ (f y) := by
    funext y; exact conjSchwartz_apply f y
  have hf_diff : ∀ y : ℝ, DifferentiableAt ℝ (f : ℝ → ℂ) y :=
    fun y => (f.smooth (⊤ : ℕ∞)).differentiable (by norm_num) y
  have hdf_diff : DifferentiableAt ℝ (deriv (f : ℝ → ℂ)) x :=
    ((contDiff_infty_iff_deriv.mp (f.smooth (⊤ : ℕ∞))).2.differentiable (by norm_num)) x
  have hd1 : deriv (conjSchwartz f : ℝ → ℂ) = fun y : ℝ => starRingEnd ℂ (deriv f y) := by
    funext y
    change deriv (fun z : ℝ => conjSchwartz f z) y = _
    rw [hfun]
    exact deriv_conj_comp (hf_diff y)
  have hd2 : deriv (deriv (conjSchwartz f : ℝ → ℂ)) x =
      starRingEnd ℂ (deriv (deriv f) x) := by
    rw [hd1]
    exact deriv_conj_comp hdf_diff
  rw [congrFun hd1 x, hd2, conjSchwartz_apply]
  simp only [_root_.map_add, _root_.map_mul, Complex.conj_ofReal, map_ofNat]

theorem conjL2_mem_prolateWMax {lam : ℝ} {ξ : L²} (hξ : ξ ∈ (prolateWMax lam).domain) :
    conjL2 ξ ∈ (prolateWMax lam).domain := by
  rw [prolateWMax_domain_iff_distributional] at hξ ⊢
  obtain ⟨η, hη⟩ := hξ
  refine ⟨conjL2 η, fun f => ?_⟩
  have h1 : ⟪conjL2 η, schwartzToL2 f⟫_ℂ =
      starRingEnd ℂ ⟪η, schwartzToL2 (conjSchwartz f)⟫_ℂ := by
    have hsf : schwartzToL2 f = conjL2 (schwartzToL2 (conjSchwartz f)) := by
      rw [conjL2_schwartzToL2, conjSchwartz_conjSchwartz]
    calc
      ⟪conjL2 η, schwartzToL2 f⟫_ℂ
        = ⟪conjL2 η, conjL2 (schwartzToL2 (conjSchwartz f))⟫_ℂ := by rw [hsf]
      _ = starRingEnd ℂ ⟪η, schwartzToL2 (conjSchwartz f)⟫_ℂ := inner_conjL2 _ _
  have h2 : ⟪conjL2 ξ, prolateSchwartzToL2 lam f⟫_ℂ =
      starRingEnd ℂ ⟪ξ, prolateSchwartzToL2 lam (conjSchwartz f)⟫_ℂ := by
    have hp : prolateSchwartzToL2 lam f =
        conjL2 (prolateSchwartzToL2 lam (conjSchwartz f)) := by
      change schwartzToL2 (prolateSchwartz lam f) =
        conjL2 (schwartzToL2 (prolateSchwartz lam (conjSchwartz f)))
      rw [prolateSchwartz_conjSchwartz, conjL2_schwartzToL2, conjSchwartz_conjSchwartz]
    calc
      ⟪conjL2 ξ, prolateSchwartzToL2 lam f⟫_ℂ
        = ⟪conjL2 ξ, conjL2 (prolateSchwartzToL2 lam (conjSchwartz f))⟫_ℂ := by rw [hp]
      _ = starRingEnd ℂ ⟪ξ, prolateSchwartzToL2 lam (conjSchwartz f)⟫_ℂ := inner_conjL2 _ _
  rw [h1, h2, hη (conjSchwartz f)]

theorem prolateWMax_conjL2 {lam : ℝ} (ξ : (prolateWMax lam).domain) :
    prolateWMax lam ⟨conjL2 (ξ : L²), conjL2_mem_prolateWMax ξ.2⟩ =
      conjL2 (prolateWMax lam ξ) := by
  apply adjoint_apply_eq (T := prolateCore lam) (prolateCore_hasDenseDomain lam)
  intro x
  obtain ⟨f, hf⟩ := LinearMap.mem_range.mp (by
    rw [← prolateCore_domain_eq lam]; exact x.property)
  have hdom : schwartzToL2 f ∈ (prolateCore lam).domain := by
    rw [prolateCore_domain_eq]; exact LinearMap.mem_range.mpr ⟨f, rfl⟩
  have hx : x = ⟨schwartzToL2 f, hdom⟩ := Subtype.ext hf.symm
  rw [hx, prolateCore_apply lam f hdom]
  have hsf : schwartzToL2 f = conjL2 (schwartzToL2 (conjSchwartz f)) := by
    rw [conjL2_schwartzToL2, conjSchwartz_conjSchwartz]
  have hp : prolateSchwartzToL2 lam f =
      conjL2 (prolateSchwartzToL2 lam (conjSchwartz f)) := by
    change schwartzToL2 (prolateSchwartz lam f) =
      conjL2 (schwartzToL2 (prolateSchwartz lam (conjSchwartz f)))
    rw [prolateSchwartz_conjSchwartz, conjL2_schwartzToL2, conjSchwartz_conjSchwartz]
  have hfdom_conj : schwartzToL2 (conjSchwartz f) ∈ (prolateCore lam).domain := by
    rw [prolateCore_domain_eq]; exact LinearMap.mem_range.mpr ⟨conjSchwartz f, rfl⟩
  have hadj := adjoint_isFormalAdjoint (prolateCore_hasDenseDomain lam) ξ
    ⟨schwartzToL2 (conjSchwartz f), hfdom_conj⟩
  rw [prolateCore_apply lam (conjSchwartz f) hfdom_conj] at hadj
  calc
    ⟪conjL2 (prolateWMax lam ξ), schwartzToL2 f⟫_ℂ
      = ⟪conjL2 (prolateWMax lam ξ), conjL2 (schwartzToL2 (conjSchwartz f))⟫_ℂ := by
          rw [hsf]
    _ = starRingEnd ℂ ⟪prolateWMax lam ξ, schwartzToL2 (conjSchwartz f)⟫_ℂ := inner_conjL2 _ _
    _ = starRingEnd ℂ ⟪(ξ : L²), prolateSchwartzToL2 lam (conjSchwartz f)⟫_ℂ := by
          change starRingEnd ℂ ⟪(prolateCore lam)† ξ,
            ↑(⟨schwartzToL2 (conjSchwartz f), hfdom_conj⟩ : (prolateCore lam).domain)⟫_ℂ = _
          rw [hadj]
    _ = ⟪conjL2 (ξ : L²), conjL2 (prolateSchwartzToL2 lam (conjSchwartz f))⟫_ℂ :=
          (inner_conjL2 _ _).symm
    _ = ⟪conjL2 (ξ : L²), prolateSchwartzToL2 lam f⟫_ℂ := by rw [← hp]

private def deficiencyConjFwd (lam : ℝ) :
    deficiencyPlus (prolateWMin lam) →ₗ[ℝ] deficiencyMinus (prolateWMin lam) where
  toFun ξ :=
    have hdom : (ξ.1 : L²) ∈ (prolateWMin lam)†.domain := ξ.1.2
    have hmax : (ξ.1 : L²) ∈ (prolateWMax lam).domain := mem_wmax_of_wminAdjoint hdom
    have hdom' : conjL2 (ξ.1 : L²) ∈ (prolateWMin lam)†.domain :=
      mem_wminAdjoint_of_wmax (conjL2_mem_prolateWMax hmax)
    ⟨⟨conjL2 (ξ.1 : L²), hdom'⟩, by
      have heig : (prolateWMin lam)† ξ.1 = Complex.I • (ξ.1 : L²) := ξ.2
      change (prolateWMin lam)† ⟨conjL2 (ξ.1 : L²), hdom'⟩ = (-Complex.I) • conjL2 (ξ.1 : L²)
      rw [wminAdjoint_eq_wmax ⟨conjL2 (ξ.1 : L²), hdom'⟩ (conjL2_mem_prolateWMax hmax),
        prolateWMax_conjL2 ⟨(ξ.1 : L²), hmax⟩,
        ← wminAdjoint_eq_wmax ξ.1 hmax, heig, conjL2_smul_complex, Complex.conj_I]⟩
  map_add' _ _ := Subtype.ext (Subtype.ext (conjL2.map_add _ _))
  map_smul' _ _ := Subtype.ext (Subtype.ext (conjL2.map_smul _ _))

private def deficiencyConjBwd (lam : ℝ) :
    deficiencyMinus (prolateWMin lam) →ₗ[ℝ] deficiencyPlus (prolateWMin lam) where
  toFun ξ :=
    have hdom : (ξ.1 : L²) ∈ (prolateWMin lam)†.domain := ξ.1.2
    have hmax : (ξ.1 : L²) ∈ (prolateWMax lam).domain := mem_wmax_of_wminAdjoint hdom
    have hdom' : conjL2 (ξ.1 : L²) ∈ (prolateWMin lam)†.domain :=
      mem_wminAdjoint_of_wmax (conjL2_mem_prolateWMax hmax)
    ⟨⟨conjL2 (ξ.1 : L²), hdom'⟩, by
      have heig : (prolateWMin lam)† ξ.1 = (-Complex.I) • (ξ.1 : L²) := ξ.2
      change (prolateWMin lam)† ⟨conjL2 (ξ.1 : L²), hdom'⟩ = Complex.I • conjL2 (ξ.1 : L²)
      rw [wminAdjoint_eq_wmax ⟨conjL2 (ξ.1 : L²), hdom'⟩ (conjL2_mem_prolateWMax hmax),
        prolateWMax_conjL2 ⟨(ξ.1 : L²), hmax⟩,
        ← wminAdjoint_eq_wmax ξ.1 hmax, heig, conjL2_smul_complex, _root_.map_neg, Complex.conj_I, neg_neg]⟩
  map_add' _ _ := Subtype.ext (Subtype.ext (conjL2.map_add _ _))
  map_smul' _ _ := Subtype.ext (Subtype.ext (conjL2.map_smul _ _))

def deficiencyPlusConjEquiv (lam : ℝ) :
    deficiencyPlus (prolateWMin lam) ≃ₗ[ℝ] deficiencyMinus (prolateWMin lam) where
  toLinearMap := deficiencyConjFwd lam
  invFun := deficiencyConjBwd lam
  left_inv _ := Subtype.ext (Subtype.ext (conjL2_conjL2 _))
  right_inv _ := Subtype.ext (Subtype.ext (conjL2_conjL2 _))

theorem finiteDimensional_deficiencyMinus_of_deficiencyPlus (lam : ℝ)
    [FiniteDimensional ℂ (deficiencyPlus (prolateWMin lam))] :
    FiniteDimensional ℂ (deficiencyMinus (prolateWMin lam)) := by
  have : FiniteDimensional ℝ (deficiencyPlus (prolateWMin lam)) :=
    FiniteDimensional.trans ℝ ℂ (deficiencyPlus (prolateWMin lam))
  have : FiniteDimensional ℝ (deficiencyMinus (prolateWMin lam)) :=
    Module.Finite.equiv (deficiencyPlusConjEquiv lam)
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ (deficiencyMinus (prolateWMin lam))

theorem finrank_deficiencyMinus_eq_deficiencyPlus (lam : ℝ)
    [FiniteDimensional ℂ (deficiencyPlus (prolateWMin lam))] :
    Module.finrank ℂ (deficiencyMinus (prolateWMin lam)) =
      Module.finrank ℂ (deficiencyPlus (prolateWMin lam)) := by
  have : FiniteDimensional ℂ (deficiencyMinus (prolateWMin lam)) :=
    finiteDimensional_deficiencyMinus_of_deficiencyPlus lam
  have h1 := Module.finrank_mul_finrank ℝ ℂ (deficiencyPlus (prolateWMin lam))
  have h2 := Module.finrank_mul_finrank ℝ ℂ (deficiencyMinus (prolateWMin lam))
  rw [Complex.finrank_real_complex] at h1 h2
  have heq := (deficiencyPlusConjEquiv lam).finrank_eq
  change Module.finrank ℝ (deficiencyPlus (prolateWMin lam)) =
    Module.finrank ℝ (deficiencyMinus (prolateWMin lam)) at heq
  linarith

/-! ## 2. Weak ODE equation, primitives, and integration by parts -/

private theorem deficiencyPlus_weak_schwartz {lam : ℝ}
    (ξ : deficiencyPlus (prolateWMin lam)) (f : 𝓢) :
    ∫ x : ℝ, ((ξ.1 : L²) : ℝ → ℂ) x * (prolateSchwartz lam f x - Complex.I * f x) = 0 := by
  have hdom : (ξ.1 : L²) ∈ (prolateWMin lam)†.domain := ξ.1.2
  have hmax := mem_wmax_of_wminAdjoint hdom
  have heig : prolateWMax lam ⟨(ξ.1 : L²), hmax⟩ = Complex.I • (ξ.1 : L²) := by
    rw [← wminAdjoint_eq_wmax ξ.1 hmax]
    exact ξ.2
  have hweak := (prolateWMax_eigenvector_iff_weak lam Complex.I (ξ.1 : L²) hmax).mp heig (conjSchwartz f)
  have hL : starRingEnd ℂ ⟪Complex.I • (ξ.1 : L²), schwartzToL2 (conjSchwartz f)⟫_ℂ =
      ∫ x : ℝ, ((ξ.1 : L²) : ℝ → ℂ) x * (Complex.I * f x) := by
    rw [MeasureTheory.L2.inner_def, ← integral_conj]
    apply integral_congr_ae
    have hsmul : ((Complex.I • (ξ.1 : L²) : L²) : ℝ → ℂ) =ᵐ[volume]
        fun x => Complex.I * ((ξ.1 : L²) : ℝ → ℂ) x :=
      Lp.coeFn_smul Complex.I (ξ.1 : L²)
    have hcf : (schwartzToL2 (conjSchwartz f) : ℝ → ℂ) =ᵐ[volume] fun x => conjSchwartz f x :=
      (conjSchwartz f).coeFn_toLp 2 volume
    filter_upwards [hsmul, hcf] with x hxs hfx
    simp only [hxs, hfx, RCLike.inner_apply, conjSchwartz_apply, _root_.map_mul, _root_.map_neg,
      starRingEnd_self_apply, Complex.conj_I]
    ring
  have hR : starRingEnd ℂ ⟪(ξ.1 : L²), prolateSchwartzToL2 lam (conjSchwartz f)⟫_ℂ =
      ∫ x : ℝ, ((ξ.1 : L²) : ℝ → ℂ) x * prolateSchwartz lam f x := by
    rw [MeasureTheory.L2.inner_def, ← integral_conj]
    apply integral_congr_ae
    have hcp : (prolateSchwartzToL2 lam (conjSchwartz f) : ℝ → ℂ) =ᵐ[volume]
        fun x => prolateSchwartz lam (conjSchwartz f) x :=
      (prolateSchwartz lam (conjSchwartz f)).coeFn_toLp 2 volume
    filter_upwards [hcp] with x hpx
    simp only [hpx, RCLike.inner_apply, prolateSchwartz_conjSchwartz, conjSchwartz_apply,
      _root_.map_mul, starRingEnd_self_apply]
    ring
  have heq : (∫ x : ℝ, ((ξ.1 : L²) : ℝ → ℂ) x * (Complex.I * f x)) =
      ∫ x : ℝ, ((ξ.1 : L²) : ℝ → ℂ) x * prolateSchwartz lam f x := by
    rw [← hL, ← hR, hweak]
  have hint1 : Integrable (fun x : ℝ => ((ξ.1 : L²) : ℝ → ℂ) x * prolateSchwartz lam f x) volume := by
    have hp := (MeasureTheory.Lp.memLp (ξ.1 : L²)).integrable_mul
      (MeasureTheory.Lp.memLp (prolateSchwartzToL2 lam f))
    have hcp : (prolateSchwartzToL2 lam f : ℝ → ℂ) =ᵐ[volume] fun x => prolateSchwartz lam f x :=
      (prolateSchwartz lam f).coeFn_toLp 2 volume
    exact hp.congr (by filter_upwards [hcp] with x hx; rw [Pi.mul_apply, hx])
  have hint2 : Integrable (fun x : ℝ => ((ξ.1 : L²) : ℝ → ℂ) x * (Complex.I * f x)) volume := by
    have hp := (MeasureTheory.Lp.memLp (ξ.1 : L²)).integrable_mul (MeasureTheory.Lp.memLp (schwartzToL2 f))
    have hcf : (schwartzToL2 f : ℝ → ℂ) =ᵐ[volume] fun x => f x := f.coeFn_toLp 2 volume
    have hmul : Integrable (fun x : ℝ => Complex.I * (((ξ.1 : L²) : ℝ → ℂ) x * f x)) volume :=
      (hp.congr (by filter_upwards [hcf] with x hx; rw [Pi.mul_apply, hx])).const_mul Complex.I
    refine hmul.congr (Filter.Eventually.of_forall fun x => by ring)
  have hdiff : (∫ x : ℝ, ((ξ.1 : L²) : ℝ → ℂ) x * prolateSchwartz lam f x) -
      ∫ x : ℝ, ((ξ.1 : L²) : ℝ → ℂ) x * (Complex.I * f x) = 0 :=
    sub_eq_zero.mpr heq.symm
  rw [← integral_sub hint1 hint2] at hdiff
  have hcongr : (fun x : ℝ => ((ξ.1 : L²) : ℝ → ℂ) x * (prolateSchwartz lam f x - Complex.I * f x)) =
      fun x : ℝ => ((ξ.1 : L²) : ℝ → ℂ) x * prolateSchwartz lam f x -
        ((ξ.1 : L²) : ℝ → ℂ) x * (Complex.I * f x) := funext fun x => by ring
  rw [hcongr]
  exact hdiff

private def potentialSubI (lam : ℝ) (x : ℝ) : ℂ :=
  (potentialCoeff lam x : ℂ) - Complex.I

private theorem continuous_potentialSubI (lam : ℝ) : Continuous (potentialSubI lam) := by
  unfold potentialSubI potentialCoeff
  fun_prop

private theorem intervalIntegrable_L2 (u : L²) (a b : ℝ) :
    IntervalIntegrable (u : ℝ → ℂ) volume a b :=
  (((MeasureTheory.Lp.memLp u).locallyIntegrable one_le_two).integrableOn_isCompact
    isCompact_uIcc).intervalIntegrable

private theorem intervalIntegrable_potentialSubI_mul (lam : ℝ) (ξ : L²) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => potentialSubI lam x * (ξ : ℝ → ℂ) x) volume a b :=
  (intervalIntegrable_L2 ξ a b).continuousOn_mul (continuous_potentialSubI lam).continuousOn

private def Phi (lam : ℝ) (ξ : L²) (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..x, potentialSubI lam t * (ξ : ℝ → ℂ) t

private theorem Phi_zero (lam : ℝ) (ξ : L²) : Phi lam ξ 0 = 0 :=
  intervalIntegral.integral_same

private theorem Phi_continuous (lam : ℝ) (ξ : L²) : Continuous (Phi lam ξ) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hint' : IntervalIntegrable (fun t => potentialSubI lam t * (ξ : ℝ → ℂ) t) volume
      (-(|x| + 1)) (|x| + 1) :=
    intervalIntegrable_potentialSubI_mul lam ξ (-(|x| + 1)) (|x| + 1)
  have hc := intervalIntegral.continuousOn_primitive_interval' hint' (a := 0) (by
    rw [Set.mem_uIcc]
    left
    constructor <;> linarith [abs_nonneg x])
  have hmem : Set.uIcc (-(|x| + 1)) (|x| + 1) ∈ 𝓝 x := by
    rw [Set.uIcc_of_le (by linarith [abs_nonneg x])]
    exact Icc_mem_nhds (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])
  exact hc.continuousAt hmem

private theorem Phi_sub (lam : ℝ) (ξ : L²) (a b : ℝ) :
    Phi lam ξ b - Phi lam ξ a =
      ∫ t in a..b, potentialSubI lam t * (ξ : ℝ → ℂ) t := by
  unfold Phi
  have h1 := intervalIntegrable_potentialSubI_mul lam ξ 0 a
  have h2 := intervalIntegrable_potentialSubI_mul lam ξ a b
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  ring

private theorem Phi_add (lam : ℝ) (ξ₁ ξ₂ : L²) (x : ℝ) :
    Phi lam (ξ₁ + ξ₂) x = Phi lam ξ₁ x + Phi lam ξ₂ x := by
  unfold Phi
  have hcoe : ((ξ₁ + ξ₂ : L²) : ℝ → ℂ) =ᵐ[volume] fun t => (ξ₁ : ℝ → ℂ) t + (ξ₂ : ℝ → ℂ) t :=
    Lp.coeFn_add ξ₁ ξ₂
  have hcongr : (∫ t in (0 : ℝ)..x, potentialSubI lam t * ((ξ₁ + ξ₂ : L²) : ℝ → ℂ) t) =
      ∫ t in (0 : ℝ)..x, (potentialSubI lam t * (ξ₁ : ℝ → ℂ) t +
        potentialSubI lam t * (ξ₂ : ℝ → ℂ) t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hcoe] with t ht
    intro _
    rw [ht]
    ring
  rw [hcongr, intervalIntegral.integral_add
    (intervalIntegrable_potentialSubI_mul lam ξ₁ 0 x)
    (intervalIntegrable_potentialSubI_mul lam ξ₂ 0 x)]

private theorem Phi_smul (lam : ℝ) (c : ℂ) (ξ : L²) (x : ℝ) :
    Phi lam (c • ξ) x = c * Phi lam ξ x := by
  unfold Phi
  have hcoe : ((c • ξ : L²) : ℝ → ℂ) =ᵐ[volume] fun t => c * (ξ : ℝ → ℂ) t :=
    Lp.coeFn_smul c ξ
  have hcongr : (∫ t in (0 : ℝ)..x, potentialSubI lam t * ((c • ξ : L²) : ℝ → ℂ) t) =
      ∫ t in (0 : ℝ)..x, c * (potentialSubI lam t * (ξ : ℝ → ℂ) t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hcoe] with t ht
    intro _
    rw [ht]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul]

private theorem compactlySupported_toSchwartz {a b : ℝ} {f : ℝ → ℂ}
    (hout : ∀ x : ℝ, x ∉ Set.Ioo a b → f x = 0) :
    HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b)) ?_
  intro x hx
  by_contra hnot
  apply hx
  exact hout x (fun h => hnot (Set.Ioo_subset_Icc_self h))

private theorem compactlySupported_deriv_out {a b : ℝ} {f : ℝ → ℂ}
    (hout : ∀ x : ℝ, x ∉ Set.Ioo a b → f x = 0) {x : ℝ} (hx : x ∉ Set.Icc a b) :
    deriv f x = 0 := by
  have hopen : (Set.Icc a b)ᶜ ∈ 𝓝 x := isClosed_Icc.isOpen_compl.mem_nhds hx
  have hev : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hopen] with y hy
    exact hout y (fun h => hy (Set.Ioo_subset_Icc_self h))
  simp [hev.deriv_eq]

private theorem compactlySupported_boundary_vals {a b : ℝ} {f : ℝ → ℂ}
    (hcd : ContDiff ℝ (⊤ : ℕ∞) f) (hout : ∀ x : ℝ, x ∉ Set.Ioo a b → f x = 0) :
    f a = 0 ∧ f b = 0 ∧ deriv f a = 0 ∧ deriv f b = 0 := by
  refine ⟨hout a (by simp), hout b (by simp), ?_, ?_⟩
  · have hd_lt : ∀ y < a, deriv f y = 0 := fun y hy =>
      compactlySupported_deriv_out hout (by simp [hy])
    have hcont : ContinuousAt (deriv f) a :=
      ((contDiff_infty_iff_deriv.mp hcd).2.continuous).continuousAt
    have htend : Tendsto (deriv f) (𝓝[<] a) (𝓝 0) :=
      tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun y (hy : y < a) => (hd_lt y hy).symm)
    exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) htend
  · have hd_gt : ∀ y > b, deriv f y = 0 := fun y hy =>
      compactlySupported_deriv_out hout (by simp [not_le.mpr hy])
    have hcont : ContinuousAt (deriv f) b :=
      ((contDiff_infty_iff_deriv.mp hcd).2.continuous).continuousAt
    have htend : Tendsto (deriv f) (𝓝[>] b) (𝓝 0) :=
      tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun y (hy : b < y) => (hd_gt y hy).symm)
    exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) htend

private theorem integral_potentialSubI_mul_fubini {lam : ℝ} (ξ : L²) {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℂ} (hcd : ContDiff ℝ (⊤ : ℕ∞) f) (hout : ∀ x : ℝ, x ∉ Set.Ioo a b → f x = 0) :
    (∫ x : ℝ, potentialSubI lam x * (ξ : ℝ → ℂ) x * f x) =
      -∫ x : ℝ, Phi lam ξ x * deriv f x := by
  have hf_bdy := compactlySupported_boundary_vals hcd hout
  let w : ℝ → ℂ := fun t => potentialSubI lam t * (ξ : ℝ → ℂ) t
  have hw_int : IntegrableOn w (Set.Icc a b) volume :=
    (((MeasureTheory.Lp.memLp ξ).locallyIntegrable one_le_two).integrableOn_isCompact
      isCompact_Icc).continuousOn_mul (continuous_potentialSubI lam).continuousOn isCompact_Icc
  have hfd_cont : Continuous (deriv f) := (contDiff_infty_iff_deriv.mp hcd).2.continuous
  have hfd_int : IntegrableOn (deriv f) (Set.Icc a b) volume :=
    hfd_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hL : (∫ x : ℝ, w x * f x) = ∫ t in Set.Icc a b, w t * f t := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    rw [hout x (fun h => hx (Set.Ioo_subset_Icc_self h)), mul_zero]
  have hR : (∫ x : ℝ, Phi lam ξ x * deriv f x) = ∫ s in Set.Icc a b, Phi lam ξ s * deriv f s := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    rw [compactlySupported_deriv_out hout hx, mul_zero]
  have hf_ftc : ∀ t ∈ Set.Icc a b, f t = -∫ s in Set.Icc a b, (if t ≤ s then deriv f s else 0) := by
    intro t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2
      (hcd.continuous.continuousOn)
      (fun s _ => (hcd.differentiable (by norm_num) s).hasDerivAt)
      (hfd_cont.continuousOn.intervalIntegrable_of_Icc ht.2)
    rw [hf_bdy.2.1, zero_sub, intervalIntegral.integral_of_le ht.2,
      ← integral_Icc_eq_integral_Ioc] at hftc
    have hI : (∫ s in Set.Icc t b, deriv f s) =
        ∫ s in Set.Icc a b, (if t ≤ s then deriv f s else 0) := by
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      by_cases hs1 : s ∈ Set.Icc a b
      · simp only [Set.indicator_of_mem hs1]
        by_cases hts : t ≤ s
        · simp [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hts, hs1.2⟩), hts]
        · simp [hts]
      · have hs2 : s ∉ Set.Icc t b := fun h => hs1 ⟨ht.1.trans h.1, h.2⟩
        simp [hs1, hs2]
    rw [← hI, hftc, neg_neg]
  have hswap_int : Integrable (fun p : ℝ × ℝ => if p.1 ≤ p.2 then w p.1 * deriv f p.2 else 0)
      ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc a b))) := by
    have hprod := hw_int.norm.mul_prod hfd_int.norm
    refine hprod.mono ?_ ?_
    · have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => w p.1 * deriv f p.2)
          ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc a b))) :=
        (hw_int.aestronglyMeasurable.comp_fst).mul (hfd_int.aestronglyMeasurable.comp_snd)
      exact (hm.indicator (measurableSet_le measurable_fst measurable_snd)).congr (by
        filter_upwards with p
        by_cases hp : p.1 ≤ p.2 <;> simp [Set.indicator, hp])
    · filter_upwards with p
      by_cases hp : p.1 ≤ p.2 <;> simp [hp, norm_mul]
      positivity
  have hFub : (∫ t in Set.Icc a b, w t * f t) =
      -∫ s in Set.Icc a b, (∫ t in Set.Icc a s, w t) * deriv f s := by
    calc
      (∫ t in Set.Icc a b, w t * f t)
        = ∫ t in Set.Icc a b, w t * (-∫ s in Set.Icc a b, if t ≤ s then deriv f s else 0) := by
            refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
            rw [hf_ftc t ht]
      _ = -∫ t in Set.Icc a b, ∫ s in Set.Icc a b, if t ≤ s then w t * deriv f s else 0 := by
            rw [← integral_neg]
            refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
            rw [mul_neg, ← integral_const_mul]
            refine congrArg Neg.neg (integral_congr_ae (Filter.Eventually.of_forall fun s => ?_))
            by_cases hts : t ≤ s <;> simp [hts]
      _ = -∫ s in Set.Icc a b, ∫ t in Set.Icc a b, if t ≤ s then w t * deriv f s else 0 := by
            congr 1
            exact MeasureTheory.integral_integral_swap hswap_int
      _ = -∫ s in Set.Icc a b, (∫ t in Set.Icc a s, w t) * deriv f s := by
            congr 1
            refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
            rw [← integral_mul_const]
            change (∫ t in Set.Icc a b, if t ≤ s then w t * deriv f s else 0) =
              ∫ t in Set.Icc a s, w t * deriv f s
            rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
            congr 1
            ext t
            by_cases hts : t ≤ s
            · simp only [Set.indicator, hts, ↓reduceIte]
              have htb : t ≤ b := hts.trans hs.2
              by_cases hta : a ≤ t <;> simp [Set.mem_Icc, hta, hts, htb]
            · simp [Set.indicator, hts, Set.mem_Icc]
  have hPhi_diff : ∀ s ∈ Set.Icc a b, (∫ t in Set.Icc a s, w t) = Phi lam ξ s - Phi lam ξ a := by
    intro s hs
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.1, ← Phi_sub]
  have hconst_zero : (∫ s in Set.Icc a b, Phi lam ξ a * deriv f s) = 0 := by
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcd.continuous.continuousOn
        (fun s _ => (hcd.differentiable (by norm_num) s).hasDerivAt)
        (hfd_cont.continuousOn.intervalIntegrable_of_Icc hab),
      hf_bdy.1, hf_bdy.2.1, sub_self, mul_zero]
  rw [hL, hFub, hR]
  congr 1
  have hsplit : (∫ s in Set.Icc a b, (∫ t in Set.Icc a s, w t) * deriv f s) =
      (∫ s in Set.Icc a b, Phi lam ξ s * deriv f s) -
        (∫ s in Set.Icc a b, Phi lam ξ a * deriv f s) := by
    have h1 : IntegrableOn (fun s => Phi lam ξ s * deriv f s) (Set.Icc a b) volume :=
      ((Phi_continuous lam ξ).mul hfd_cont).continuousOn.integrableOn_compact isCompact_Icc
    have h2 : IntegrableOn (fun s => Phi lam ξ a * deriv f s) (Set.Icc a b) volume :=
      (continuous_const.mul hfd_cont).continuousOn.integrableOn_compact isCompact_Icc
    rw [← integral_sub h1 h2]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    rw [hPhi_diff s hs, sub_mul]
  rw [hsplit, hconst_zero, sub_zero]

private theorem weak_ibp_identity {lam : ℝ}
    (ξ : deficiencyPlus (prolateWMin lam)) {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (hcd : ContDiff ℝ (⊤ : ℕ∞) f) (hout : ∀ x : ℝ, x ∉ Set.Ioo a b → f x = 0) :
    (∫ x : ℝ, ((ξ.1 : L²) : ℝ → ℂ) x * deriv (fun y : ℝ => (principalCoeff lam y : ℂ) * deriv f y) x +
      Phi lam (ξ.1 : L²) x * deriv f x) = 0 := by
  let fS : 𝓢 := (compactlySupported_toSchwartz hout).toSchwartzMap hcd
  have hfS : ∀ x, fS x = f x := fun _ => rfl
  have hweak := deficiencyPlus_weak_schwartz ξ fS
  have hint_main : ∀ x : ℝ, ((ξ.1 : L²) : ℝ → ℂ) x * (prolateSchwartz lam fS x - Complex.I * fS x) =
      -((ξ.1 : L²) : ℝ → ℂ) x * deriv (fun y => (principalCoeff lam y : ℂ) * deriv f y) x +
        potentialSubI lam x * ((ξ.1 : L²) : ℝ → ℂ) x * f x := by
    intro x
    rw [prolateSchwartz_apply, hfS]
    have hderiv_eq : deriv (fun y => (principalCoeff lam y : ℂ) * deriv fS y) x =
        deriv (fun y => (principalCoeff lam y : ℂ) * deriv f y) x := rfl
    rw [hderiv_eq]
    unfold potentialSubI
    ring
  have h1 : Integrable (fun x : ℝ =>
      -((ξ.1 : L²) : ℝ → ℂ) x * deriv (fun y => (principalCoeff lam y : ℂ) * deriv f y) x) volume := by
    have hc : Continuous (fun y => deriv (fun z => (principalCoeff lam z : ℂ) * deriv f z) y) := by
      have hp : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ => (principalCoeff lam z : ℂ)) := by
        change ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ (fun z : ℝ => lam ^ 2 - z ^ 2))
        exact Complex.ofRealCLM.contDiff.comp (by fun_prop)
      have hdf := (contDiff_infty_iff_deriv.mp hcd).2
      exact (contDiff_infty_iff_deriv.mp (hp.mul hdf)).2.continuous
    have hsub : (fun x : ℝ =>
        -((ξ.1 : L²) : ℝ → ℂ) x * deriv (fun y => (principalCoeff lam y : ℂ) * deriv f y) x) =
        (Set.Icc a b).indicator (fun x : ℝ =>
          -((ξ.1 : L²) : ℝ → ℂ) x * deriv (fun y => (principalCoeff lam y : ℂ) * deriv f y) x) := by
      ext x
      by_cases hx : x ∈ Set.Icc a b
      · simp [Set.indicator_of_mem hx]
      · have hopen : (Set.Icc a b)ᶜ ∈ 𝓝 x := isClosed_Icc.isOpen_compl.mem_nhds hx
        have hev : (fun y => (principalCoeff lam y : ℂ) * deriv f y) =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [hopen] with y hy
          rw [compactlySupported_deriv_out hout hy, mul_zero]
        have hdz : deriv (fun _ : ℝ => (0 : ℂ)) x = 0 := deriv_const x 0
        rw [hev.deriv_eq, hdz, mul_zero, Set.indicator_of_notMem hx]
    rw [hsub, integrable_indicator_iff measurableSet_Icc]
    have hw : IntegrableOn ((ξ.1 : L²) : ℝ → ℂ) (Set.Icc a b) volume :=
      ((MeasureTheory.Lp.memLp (ξ.1 : L²)).locallyIntegrable one_le_two).integrableOn_isCompact isCompact_Icc
    have hmul := hw.neg.mul_continuousOn hc.continuousOn isCompact_Icc
    refine hmul.congr_fun (fun x _ => by simp only [Pi.neg_apply, neg_mul]) measurableSet_Icc
  have h2 : Integrable (fun x : ℝ => potentialSubI lam x * ((ξ.1 : L²) : ℝ → ℂ) x * f x) volume := by
    have hsub : (fun x : ℝ => potentialSubI lam x * ((ξ.1 : L²) : ℝ → ℂ) x * f x) =
        (Set.Icc a b).indicator (fun x : ℝ => potentialSubI lam x * ((ξ.1 : L²) : ℝ → ℂ) x * f x) := by
      ext x
      by_cases hx : x ∈ Set.Icc a b
      · simp [Set.indicator_of_mem hx]
      · rw [hout x (fun h => hx (Set.Ioo_subset_Icc_self h)), mul_zero,
          Set.indicator_of_notMem hx]
    rw [hsub, integrable_indicator_iff measurableSet_Icc]
    have hw : IntegrableOn (fun x => potentialSubI lam x * ((ξ.1 : L²) : ℝ → ℂ) x) (Set.Icc a b) volume :=
      (((MeasureTheory.Lp.memLp (ξ.1 : L²)).locallyIntegrable one_le_two).integrableOn_isCompact
        isCompact_Icc).continuousOn_mul (continuous_potentialSubI lam).continuousOn isCompact_Icc
    exact hw.mul_continuousOn hcd.continuous.continuousOn isCompact_Icc
  have h3 : Integrable (fun x : ℝ => Phi lam (ξ.1 : L²) x * deriv f x) volume := by
    have hsub : (fun x : ℝ => Phi lam (ξ.1 : L²) x * deriv f x) =
        (Set.Icc a b).indicator (fun x : ℝ => Phi lam (ξ.1 : L²) x * deriv f x) := by
      ext x
      by_cases hx : x ∈ Set.Icc a b
      · simp [Set.indicator_of_mem hx]
      · rw [compactlySupported_deriv_out hout hx, mul_zero, Set.indicator_of_notMem hx]
    rw [hsub, integrable_indicator_iff measurableSet_Icc]
    have hfd_cont : Continuous (deriv f) := (contDiff_infty_iff_deriv.mp hcd).2.continuous
    exact ((Phi_continuous lam (ξ.1 : L²)).mul hfd_cont).continuousOn.integrableOn_compact isCompact_Icc
  have hfub := integral_potentialSubI_mul_fubini (lam := lam) (ξ.1 : L²) hab hcd hout
  have hsplit : (∫ x : ℝ, ((ξ.1 : L²) : ℝ → ℂ) x * (prolateSchwartz lam fS x - Complex.I * fS x)) =
      (∫ x : ℝ, -((ξ.1 : L²) : ℝ → ℂ) x * deriv (fun y => (principalCoeff lam y : ℂ) * deriv f y) x) +
        (∫ x : ℝ, potentialSubI lam x * ((ξ.1 : L²) : ℝ → ℂ) x * f x) := by
    rw [← integral_add h1 h2]
    exact integral_congr_ae (Filter.Eventually.of_forall hint_main)
  rw [hweak, hfub] at hsplit
  have hneg1 : (∫ x : ℝ, -((ξ.1 : L²) : ℝ → ℂ) x * deriv (fun y => (principalCoeff lam y : ℂ) * deriv f y) x) =
      -∫ x : ℝ, ((ξ.1 : L²) : ℝ → ℂ) x * deriv (fun y => (principalCoeff lam y : ℂ) * deriv f y) x := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  have heq : (∫ x : ℝ, ((ξ.1 : L²) : ℝ → ℂ) x * deriv (fun y => (principalCoeff lam y : ℂ) * deriv f y) x) +
      (∫ x : ℝ, Phi lam (ξ.1 : L²) x * deriv f x) = 0 := by
    rw [hneg1] at hsplit
    calc (∫ x : ℝ, ((ξ.1 : L²) : ℝ → ℂ) x * deriv (fun y => (principalCoeff lam y : ℂ) * deriv f y) x) +
          (∫ x : ℝ, Phi lam (ξ.1 : L²) x * deriv f x)
        = -((-∫ x : ℝ, ((ξ.1 : L²) : ℝ → ℂ) x * deriv (fun y => (principalCoeff lam y : ℂ) * deriv f y) x) +
            (-∫ x : ℝ, Phi lam (ξ.1 : L²) x * deriv f x)) := by ring
      _ = -0 := by rw [← hsplit]
      _ = 0 := neg_zero
  have h1pos : Integrable (fun x : ℝ => ((ξ.1 : L²) : ℝ → ℂ) x * deriv (fun y => (principalCoeff lam y : ℂ) * deriv f y) x) volume :=
    h1.neg.congr (Filter.Eventually.of_forall fun x => by dsimp [Pi.neg_apply]; ring)
  rw [← integral_add h1pos h3] at heq
  exact heq

/-! ## 3. 1D Du Bois–Reymond and ODE regularity on intervals avoiding `±λ` -/

private theorem duBoisReymond_Ioo {u : ℝ → ℂ} (hu : LocallyIntegrable u volume)
    {a b : ℝ} (hab : a < b)
    (hvanish : ∀ h : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) h → (∀ x, x ∉ Set.Ioo a b → h x = 0) →
      ∫ x : ℝ, u x * deriv h x = 0)
    (ψ : ℝ → ℂ) (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_out : ∀ x, x ∉ Set.Ioo a b → ψ x = 0)
    (hψ_int : ∫ x : ℝ, ψ x = 1) :
    u =ᵐ[volume.restrict (Set.Ioo a b)] fun _ => (∫ x : ℝ, u x * ψ x) := by
  let c : ℂ := ∫ x : ℝ, u x * ψ x
  have horth : ∀ φ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → (∀ x, x ∉ Set.Ioo a b → φ x = 0) →
      ∫ x : ℝ, (u x - c) * φ x = 0 := by
    intro φ hφ_cd hφ_out
    let μ : ℂ := ∫ x : ℝ, φ x
    let g : ℝ → ℂ := fun x => φ x - μ * ψ x
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := hφ_cd.sub (contDiff_const.mul hψ_cd)
    have hg_out : ∀ x, x ∉ Set.Ioo a b → g x = 0 := fun x hx => by
      simp [g, hφ_out x hx, hψ_out x hx]
    have hg_int_zero : ∫ x in a..b, g x = 0 := by
      have hφ_i : Integrable φ volume :=
        hφ_cd.continuous.integrable_of_hasCompactSupport (compactlySupported_toSchwartz hφ_out)
      have hψ_i : Integrable ψ volume :=
        hψ_cd.continuous.integrable_of_hasCompactSupport (compactlySupported_toSchwartz hψ_out)
      have hg_all : ∫ x : ℝ, g x = 0 := by
        rw [integral_sub hφ_i (hψ_i.const_mul μ), integral_const_mul, hψ_int, mul_one, sub_self]
      rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => hg_out x (fun h => hx (Set.Ioo_subset_Icc_self h)))]
      exact hg_all
    let h : ℝ → ℂ := fun x => ∫ t in a..x, g t
    have hh_deriv : ∀ x : ℝ, HasDerivAt h (g x) x := fun x =>
      intervalIntegral.integral_hasDerivAt_right (hg_cd.continuous.intervalIntegrable _ _)
        (hg_cd.continuous.stronglyMeasurableAtFilter _ _) hg_cd.continuous.continuousAt
    have hdh : deriv h = g := funext fun x => (hh_deriv x).deriv
    have hh_diff : Differentiable ℝ h := fun x => (hh_deriv x).differentiableAt
    have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h := contDiff_infty_iff_deriv.mpr ⟨hh_diff, by rw [hdh]; exact hg_cd⟩
    have hh_out : ∀ x, x ∉ Set.Ioo a b → h x = 0 := by
      intro x hx
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
      rcases hx with hxa | hbx
      · dsimp only [h]
        rw [show (∫ t in a..x, g t) = ∫ _ in a..x, (0 : ℂ) from
          intervalIntegral.integral_congr fun t ht => by
            rw [Set.uIcc_comm, Set.uIcc_of_le hxa] at ht
            exact hg_out t (fun hmem => not_lt.mpr ht.2 hmem.1),
          intervalIntegral.integral_zero]
      · have hint1 : IntervalIntegrable g volume a b := hg_cd.continuous.intervalIntegrable a b
        have hint2 : IntervalIntegrable g volume b x := hg_cd.continuous.intervalIntegrable b x
        have hzero2 : ∫ t in b..x, g t = 0 := by
          rw [show (∫ t in b..x, g t) = ∫ _ in b..x, (0 : ℂ) from
            intervalIntegral.integral_congr fun t ht => by
              rw [Set.uIcc_of_le hbx] at ht
              exact hg_out t (fun hmem => not_lt.mpr ht.1 hmem.2),
            intervalIntegral.integral_zero]
        change ∫ t in a..x, g t = 0
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hg_int_zero, hzero2, zero_add]
    have h0 := hvanish h hh_cd hh_out
    have hu_φ : Integrable (fun x => u x * φ x) volume := by
      have hs : (fun x => u x * φ x) = (Set.Icc a b).indicator (fun x => u x * φ x) := by
        ext x
        by_cases hx : x ∈ Set.Icc a b
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx, hφ_out x (fun hmem => hx (Set.Ioo_subset_Icc_self hmem))]
      rw [hs, integrable_indicator_iff measurableSet_Icc]
      exact (hu.integrableOn_isCompact isCompact_Icc).mul_continuousOn hφ_cd.continuous.continuousOn
        isCompact_Icc
    have hu_ψ : Integrable (fun x => u x * ψ x) volume := by
      have hs : (fun x => u x * ψ x) = (Set.Icc a b).indicator (fun x => u x * ψ x) := by
        ext x
        by_cases hx : x ∈ Set.Icc a b
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx, hψ_out x (fun hmem => hx (Set.Ioo_subset_Icc_self hmem))]
      rw [hs, integrable_indicator_iff measurableSet_Icc]
      exact (hu.integrableOn_isCompact isCompact_Icc).mul_continuousOn hψ_cd.continuous.continuousOn
        isCompact_Icc
    have hc_φ : Integrable (fun x => c * φ x) volume :=
      (hφ_cd.continuous.integrable_of_hasCompactSupport
        (compactlySupported_toSchwartz hφ_out)).const_mul c
    rw [hdh] at h0
    have h0' : (∫ x : ℝ, u x * φ x) - μ * (∫ x : ℝ, u x * ψ x) = 0 := by
      have hsub : (fun x : ℝ => u x * g x) = fun x => u x * φ x - μ * (u x * ψ x) :=
        funext fun x => by dsimp [g]; ring
      rw [hsub, integral_sub hu_φ (hu_ψ.const_mul μ), integral_const_mul] at h0
      exact h0
    have htarget : (∫ x : ℝ, (u x - c) * φ x) = (∫ x : ℝ, u x * φ x) - c * μ := by
      have hsub : (fun x : ℝ => (u x - c) * φ x) = fun x => u x * φ x - c * φ x :=
        funext fun x => by ring
      rw [hsub, integral_sub hu_φ hc_φ, integral_const_mul]
    rw [htarget, mul_comm c μ]
    exact h0'
  have hae_sub : ∀ a' b', a < a' → a' < b' → b' < b →
      u =ᵐ[volume.restrict (Set.Icc a' b')] fun _ => c := by
    intro a' b' haa' ha'b' hb'b
    have hK_zero : ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Icc a' b' →
        ∫ x in K, (u x - c) = 0 := by
      intro K hK hKsub
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · simp
      let m : ℝ := (a' + b') / 2
      let rIn : ℝ := (b' - a') / 2
      let rMax : ℝ := min (m - a) (b - m)
      let rOut : ℝ := (rIn + rMax) / 2
      have hrIn : 0 < rIn := by dsimp [rIn]; linarith
      have hrOut_gt : rIn < rOut := by
        have hma : rIn < m - a := by dsimp [m, rIn]; linarith
        have hbm : rIn < b - m := by dsimp [m, rIn]; linarith
        have hrMax : rIn < rMax := lt_min hma hbm
        dsimp [rOut]; linarith
      have hrOut_lt : rOut < rMax := by
        have hrMax : rIn < rMax := lt_min (by dsimp [m, rIn]; linarith) (by dsimp [m, rIn]; linarith)
        dsimp [rOut]; linarith
      let bump : ContDiffBump m := ⟨rIn, rOut, hrIn, hrOut_gt⟩
      have hB_one : ∀ x ∈ Set.Icc a' b', bump x = 1 := fun x hx => by
        refine bump.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        dsimp [bump, m, rIn]
        constructor <;> linarith [hx.1, hx.2]
      have hB_out : ∀ x, x ∉ Set.Ioo a b → bump x = 0 := fun x hx => by
        refine bump.zero_of_le_dist ?_
        rw [Real.dist_eq]
        dsimp [bump]
        have h1 : m - rOut > a := by
          have : rOut < m - a := lt_of_lt_of_le hrOut_lt (min_le_left _ _)
          linarith
        have h2 : m + rOut < b := by
          have : rOut < b - m := lt_of_lt_of_le hrOut_lt (min_le_right _ _)
          linarith
        by_contra hlt
        rw [not_le, abs_lt] at hlt
        exact hx ⟨by linarith, by linarith⟩
      let τ : ℕ → ℝ → ℝ := fun n x => max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x K)
      have hτ_uc : ∀ n : ℕ, UniformContinuous (τ n) := by
        intro n
        have hcont : Continuous (τ n) :=
          continuous_const.max (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt K)))
        obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall m
        have hsupp : HasCompactSupport (τ n) := by
          refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall m (R + 2)) ?_
          intro x hx
          by_contra hnot
          apply hx
          have hdist : R + 2 < dist x m := by simpa [Metric.mem_closedBall] using hnot
          have hinf : 1 ≤ Metric.infDist x K := by
            refine (Metric.le_infDist hKne).mpr fun y hy => ?_
            have hym : dist y m ≤ R := hKR hy
            have htri := dist_triangle x y m
            linarith
          have hle0 : 1 - ((n : ℝ) + 1) * Metric.infDist x K ≤ 0 := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            nlinarith
          simp [τ, hle0]
        exact hsupp.uniformContinuous_of_continuous hcont
      let s : ℕ → ℝ → ℝ := fun n =>
        ((hτ_uc n).exists_contDiff_dist_le
          (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).choose
      have hs_cd : ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (s n) := fun n =>
        ((hτ_uc n).exists_contDiff_dist_le
          (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).choose_spec.1
      have hs_dist : ∀ n : ℕ, ∀ x : ℝ, dist (s n x) (τ n x) < 1 / ((n : ℝ) + 1) := fun n x =>
        ((hτ_uc n).exists_contDiff_dist_le
          (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).choose_spec.2 x
      let χ : ℕ → ℝ → ℂ := fun n x => ((s n x * bump x : ℝ) : ℂ)
      have hχ_zero : ∀ n : ℕ, ∫ x : ℝ, (u x - c) * χ n x = 0 := by
        intro n
        refine horth (χ n) (Complex.ofRealCLM.contDiff.comp ((hs_cd n).mul bump.contDiff)) ?_
        intro x hx
        simp [χ, hB_out x hx]
      let bound : ℝ → ℝ := (Set.Icc a b).indicator (fun x => 2 * ‖u x - c‖)
      have hbound_int : Integrable bound volume := by
        rw [integrable_indicator_iff measurableSet_Icc]
        exact ((hu.sub (locallyIntegrable_const c)).integrableOn_isCompact isCompact_Icc).norm.const_mul 2
      have hlim : Tendsto (fun n => ∫ x : ℝ, (u x - c) * χ n x) atTop
          (𝓝 (∫ x : ℝ, (u x - c) * K.indicator 1 x)) := by
        refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
        · intro n
          have hcd_χ : ContDiff ℝ (⊤ : ℕ∞) (χ n) :=
            Complex.ofRealCLM.contDiff.comp ((hs_cd n).mul bump.contDiff)
          exact ((hu.sub (locallyIntegrable_const c)).aestronglyMeasurable.mul
            hcd_χ.continuous.aestronglyMeasurable)
        · intro n
          filter_upwards with x
          by_cases hx : x ∈ Set.Icc a b
          · simp only [bound, Set.indicator_of_mem hx, norm_mul, χ, Complex.norm_real]
            have hs_le : |s n x| ≤ 2 := by
              have hτ_bd : 0 ≤ τ n x ∧ τ n x ≤ 1 := by
                refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
                have : 0 ≤ ((n : ℝ) + 1) * Metric.infDist x K :=
                  mul_nonneg (by positivity) Metric.infDist_nonneg
                linarith
              have hd := (hs_dist n x).le
              rw [Real.dist_eq] at hd
              have hinv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
                div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
              rw [abs_le]
              constructor <;> linarith [abs_le.mp hd, hτ_bd.1, hτ_bd.2]
            have hB_bd : |bump x| ≤ 1 := by
              rw [abs_of_nonneg bump.nonneg]
              exact bump.le_one
            have hprod_le : ‖s n x‖ * ‖bump x‖ ≤ 2 := by
              rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]
              rw [abs_mul]
              calc |s n x| * |bump x| ≤ 2 * 1 := mul_le_mul hs_le hB_bd (abs_nonneg _) (by positivity)
              _ = 2 := mul_one _
            rw [mul_comm (2 : ℝ)]
            exact mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
          · have hxoo : x ∉ Set.Ioo a b := fun h => hx (Set.Ioo_subset_Icc_self h)
            simp [bound, Set.indicator_of_notMem hx, χ, hB_out x hxoo]
        · filter_upwards with x
          refine Tendsto.const_mul _ ?_
          have hτ_tend : Tendsto (fun n : ℕ => τ n x) atTop (𝓝 (K.indicator (1 : ℝ → ℝ) x)) := by
            by_cases hxK : x ∈ K
            · have hinf0 : Metric.infDist x K = 0 := (hK.isClosed.mem_iff_infDist_zero hKne).mp hxK
              simp [τ, hinf0, Set.indicator_of_mem hxK]
            · have hinfpos : 0 < Metric.infDist x K := by
                refine lt_of_le_of_ne Metric.infDist_nonneg ?_
                intro heq
                exact hxK ((hK.isClosed.mem_iff_infDist_zero hKne).mpr heq.symm)
              simp only [Set.indicator_of_notMem hxK]
              obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x K)
              refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
              have hge : 1 ≤ ((n : ℝ) + 1) * Metric.infDist x K := by
                have hnR : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
                have hgt : 1 / Metric.infDist x K < (n : ℝ) + 1 := by linarith
                exact (div_lt_iff₀ hinfpos).mp hgt |>.le
              simp [τ, hge]
          have hs_tend : Tendsto (fun n : ℕ => s n x) atTop (𝓝 (K.indicator (1 : ℝ → ℝ) x)) := by
            rw [Metric.tendsto_atTop] at hτ_tend ⊢
            intro ε hε
            obtain ⟨N₁, hN₁⟩ := hτ_tend (ε / 2) (half_pos hε)
            obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
            refine ⟨max N₁ N₂, fun n hn => ?_⟩
            have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
            have h2 := hs_dist n x
            have hn2 : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
            have hsmall : 1 / ((n : ℝ) + 1) < ε / 2 := by
              rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
              have : 2 / ε < (n : ℝ) + 1 := by linarith
              rw [div_lt_iff₀ hε] at this
              linarith
            exact lt_of_le_of_lt (dist_triangle (s n x) (τ n x) _) (by linarith)
          have hlim_real : Tendsto (fun n : ℕ => s n x * bump x) atTop
              (𝓝 (K.indicator (1 : ℝ → ℝ) x)) := by
            by_cases hxK : x ∈ K
            · simpa [Set.indicator_of_mem hxK, hB_one x (hKsub hxK)] using
                hs_tend.mul (tendsto_const_nhds (x := (bump x : ℝ)))
            · simpa [Set.indicator_of_notMem hxK] using
                hs_tend.mul (tendsto_const_nhds (x := (bump x : ℝ)))
          have hlimC := (Complex.continuous_ofReal.continuousAt.tendsto).comp hlim_real
          have hind : ((K.indicator (1 : ℝ → ℝ) x : ℝ) : ℂ) = K.indicator (1 : ℝ → ℂ) x := by
            by_cases hxK : x ∈ K
            · simp only [Set.indicator_of_mem hxK, Pi.one_apply, Complex.ofReal_one]
            · simp only [Set.indicator_of_notMem hxK, Complex.ofReal_zero]
          rw [hind] at hlimC
          simpa [χ, Function.comp_def, Complex.ofReal_mul] using hlimC
      have hzero_lim : (∫ x : ℝ, (u x - c) * K.indicator 1 x) = 0 :=
        tendsto_nhds_unique hlim (tendsto_const_nhds.congr (fun n => (hχ_zero n).symm))
      rw [← integral_indicator hK.measurableSet]
      calc (∫ x : ℝ, K.indicator (fun x => u x - c) x)
          = ∫ x : ℝ, (u x - c) * K.indicator 1 x := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
              by_cases hx : x ∈ K <;> simp [hx]
        _ = 0 := hzero_lim
    let w : ℝ → ℂ := (Set.Icc a' b').indicator (fun x => u x - c)
    have hw_int : LocallyIntegrable w volume :=
      (hu.sub (locallyIntegrable_const c)).indicator measurableSet_Icc
    have hw_K : ∀ K : Set ℝ, IsCompact K → ∫ x in K, w x = 0 := by
      intro K hK
      have hK' : IsCompact (K ∩ Set.Icc a' b') := hK.inter_right isClosed_Icc
      have heq : (∫ x in K, w x) = ∫ x in K ∩ Set.Icc a' b', (u x - c) := by
        rw [← integral_indicator hK.measurableSet, ← integral_indicator hK'.measurableSet]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        by_cases hxK : x ∈ K <;> by_cases hxI : x ∈ Set.Icc a' b' <;>
          simp [w, hxK, hxI, Set.mem_inter_iff]
      rw [heq]
      exact hK_zero (K ∩ Set.Icc a' b') hK' Set.inter_subset_right
    have hwae := MeasureTheory.ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero' hw_int hw_K
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hwae] with x hx hmem
    have hthis := hx
    simp only [w, Set.indicator_of_mem hmem, Pi.zero_apply, sub_eq_zero] at hthis
    exact hthis
  let m0 : ℝ := (a + b) / 2
  let d0 : ℝ := (b - a) / 2
  have hd0 : 0 < d0 := by dsimp [d0]; linarith
  let an : ℕ → ℝ := fun n => m0 - d0 * ((n : ℝ) + 1) / ((n : ℝ) + 2)
  let bn : ℕ → ℝ := fun n => m0 + d0 * ((n : ℝ) + 1) / ((n : ℝ) + 2)
  have hcov : Set.Ioo a b ⊆ ⋃ n : ℕ, Set.Icc (an n) (bn n) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    have hxm : |x - m0| < d0 := by
      rw [abs_lt]
      dsimp [m0, d0]
      constructor <;> linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (d0 / (d0 - |x - m0|))
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    have hratio : |x - m0| ≤ d0 * ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
      have hpos : 0 < d0 - |x - m0| := sub_pos.mpr hxm
      have hn1 : d0 / (d0 - |x - m0|) < (n : ℝ) + 2 := by linarith
      rw [div_lt_iff₀ hpos] at hn1
      have : |x - m0| * ((n : ℝ) + 2) ≤ d0 * ((n : ℝ) + 1) := by nlinarith
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr this
    rw [abs_le] at hratio
    exact ⟨by dsimp [an]; linarith, by dsimp [bn]; linarith⟩
  have hae_union : ∀ᵐ x ∂volume, ∀ n : ℕ, x ∈ Set.Icc (an n) (bn n) → u x = c := by
    rw [ae_all_iff]
    intro n
    have ha1 : a < an n := by
      dsimp [an, m0, d0]
      have hlt1 : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      rw [mul_div_assoc]
      nlinarith
    have hb1 : bn n < b := by
      dsimp [bn, m0, d0]
      have hlt1 : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      rw [mul_div_assoc]
      nlinarith
    have hab1 : an n < bn n := by
      dsimp [an, bn]
      have : 0 < d0 * ((n : ℝ) + 1) / ((n : ℝ) + 2) := by positivity
      linarith
    exact (ae_restrict_iff' measurableSet_Icc).mp (hae_sub (an n) (bn n) ha1 hab1 hb1)
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae_union] with x hx hxoo
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hcov hxoo)
  exact hx n hn

private theorem principalCoeff_ne_zero_of_lt {lam x : ℝ}
    (hx : x ≠ lam ∧ x ≠ -lam) :
    principalCoeff lam x ≠ 0 := by
  unfold principalCoeff
  intro h
  have hfac : (lam - x) * (lam + x) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact hx.1 (by linarith)
  · exact hx.2 (by linarith)

private theorem continuous_ofReal_principalCoeff (lam : ℝ) :
    Continuous (fun x : ℝ => (principalCoeff lam x : ℂ)) :=
  Complex.continuous_ofReal.comp (by unfold principalCoeff; fun_prop)

private theorem contDiff_ofReal_principalCoeff (lam : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (principalCoeff lam x : ℂ)) := by
  change ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ (fun x : ℝ => lam ^ 2 - x ^ 2))
  exact Complex.ofRealCLM.contDiff.comp (by fun_prop)

/-- Normalized smooth bump data supported in `(x₀ - r0, x₀ + r0)` where `p` never vanishes. -/
private def IntervalBumpData (lam x₀ : ℝ) : Type :=
  { p : ℝ × (ℝ → ℂ) × (ℝ → ℂ) //
    0 < p.1 ∧
    (∀ x ∈ Set.Icc (x₀ - p.1) (x₀ + p.1), principalCoeff lam x ≠ 0) ∧
    ContDiff ℝ (⊤ : ℕ∞) p.2.1 ∧
    (∀ x, x ∉ Set.Ioo (x₀ - p.1) (x₀ + p.1) → p.2.1 x = 0) ∧
    (∫ x : ℝ, p.2.1 x / (principalCoeff lam x : ℂ) = 1) ∧
    ContDiff ℝ (⊤ : ℕ∞) p.2.2 ∧
    (∀ x, x ∉ Set.Ioo (x₀ - p.1) (x₀ + p.1) → p.2.2 x = 0) ∧
    (∫ x : ℝ, p.2.2 x = 1) }

private def IntervalBumpData.r0 {lam x₀ : ℝ} (d : IntervalBumpData lam x₀) : ℝ := d.1.1
private theorem IntervalBumpData.hr0 {lam x₀ : ℝ} (d : IntervalBumpData lam x₀) :
    0 < d.r0 := d.2.1
private theorem IntervalBumpData.hp {lam x₀ : ℝ} (d : IntervalBumpData lam x₀) :
    ∀ x ∈ Set.Icc (x₀ - d.r0) (x₀ + d.r0), principalCoeff lam x ≠ 0 := d.2.2.1
private def IntervalBumpData.θ {lam x₀ : ℝ} (d : IntervalBumpData lam x₀) : ℝ → ℂ := d.1.2.1
private theorem IntervalBumpData.θ_cd {lam x₀ : ℝ} (d : IntervalBumpData lam x₀) :
    ContDiff ℝ (⊤ : ℕ∞) d.θ := d.2.2.2.1
private theorem IntervalBumpData.θ_out {lam x₀ : ℝ} (d : IntervalBumpData lam x₀) :
    ∀ x, x ∉ Set.Ioo (x₀ - d.r0) (x₀ + d.r0) → d.θ x = 0 := d.2.2.2.2.1
private theorem IntervalBumpData.θ_int {lam x₀ : ℝ} (d : IntervalBumpData lam x₀) :
    ∫ x : ℝ, d.θ x / (principalCoeff lam x : ℂ) = 1 := d.2.2.2.2.2.1
private def IntervalBumpData.ψ {lam x₀ : ℝ} (d : IntervalBumpData lam x₀) : ℝ → ℂ := d.1.2.2
private theorem IntervalBumpData.ψ_cd {lam x₀ : ℝ} (d : IntervalBumpData lam x₀) :
    ContDiff ℝ (⊤ : ℕ∞) d.ψ := d.2.2.2.2.2.2.1
private theorem IntervalBumpData.ψ_out {lam x₀ : ℝ} (d : IntervalBumpData lam x₀) :
    ∀ x, x ∉ Set.Ioo (x₀ - d.r0) (x₀ + d.r0) → d.ψ x = 0 := d.2.2.2.2.2.2.2.1
private theorem IntervalBumpData.ψ_int {lam x₀ : ℝ} (d : IntervalBumpData lam x₀) :
    ∫ x : ℝ, d.ψ x = 1 := d.2.2.2.2.2.2.2.2

private def mkIntervalBumpData {lam x₀ r0 : ℝ} (hr0 : 0 < r0)
    (hp : ∀ x ∈ Set.Icc (x₀ - r0) (x₀ + r0), principalCoeff lam x ≠ 0) :
    IntervalBumpData lam x₀ := by
  let b : ContDiffBump x₀ := ⟨r0 / 3, r0 / 2, by linarith, by linarith⟩
  have hb_out : ∀ x : ℝ, x ∉ Set.Ioo (x₀ - r0) (x₀ + r0) → b x = 0 := fun x hx => by
    refine b.zero_of_le_dist ?_
    rw [Real.dist_eq]
    dsimp [b]
    by_contra hlt
    rw [not_le, abs_lt] at hlt
    exact hx ⟨by linarith, by linarith⟩
  have hb_pos : 0 < ∫ x : ℝ, b x := by
    have hcont : Continuous (fun x : ℝ => b x) := b.continuous
    have h0 : 0 < b x₀ := by
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]
      norm_num
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (x₀ - r0) (x₀ + r0))
      (fun x hx => hb_out x (fun h => hx (Set.Ioo_subset_Icc_self h)))]
    refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ => b.nonneg)
      (hcont.continuousOn.integrableOn_compact isCompact_Icc)).mpr ?_
    have hopen : IsOpen (Function.support b ∩ Set.Ioo (x₀ - r0) (x₀ + r0)) :=
      (isOpen_ne_fun hcont continuous_const).inter isOpen_Ioo
    have hne : (Function.support b ∩ Set.Ioo (x₀ - r0) (x₀ + r0)).Nonempty :=
      ⟨x₀, Function.mem_support.mpr h0.ne', by linarith, by linarith⟩
    refine lt_of_lt_of_le (hopen.measure_pos volume hne) (measure_mono ?_)
    exact Set.inter_subset_inter_right _ Set.Ioo_subset_Icc_self
  let I_ψ : ℂ := ((∫ x : ℝ, b x : ℝ) : ℂ)
  have hIψ_ne : I_ψ ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
  let ψ : ℝ → ℂ := fun x => I_ψ⁻¹ * (b x : ℂ)
  let θ : ℝ → ℂ := fun x => I_ψ⁻¹ * ((principalCoeff lam x : ℂ) * (b x : ℂ))
  have hb_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (b x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  have hp_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (principalCoeff lam x : ℂ)) :=
    contDiff_ofReal_principalCoeff lam
  have hθ_int : ∫ x : ℝ, θ x / (principalCoeff lam x : ℂ) = 1 := by
    have hcongr : (fun x : ℝ => θ x / (principalCoeff lam x : ℂ)) = ψ := by
      ext x
      by_cases hx : x ∈ Set.Icc (x₀ - r0) (x₀ + r0)
      · have hpx : (principalCoeff lam x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp x hx)
        dsimp [θ, ψ]
        field_simp [hpx]
      · have hxoo : x ∉ Set.Ioo (x₀ - r0) (x₀ + r0) := fun h => hx (Set.Ioo_subset_Icc_self h)
        simp [θ, ψ, hb_out x hxoo]
    rw [hcongr]
    dsimp [ψ]
    rw [integral_const_mul]
    have hbc : (∫ x : ℝ, (b x : ℂ)) = I_ψ := by
      change (∫ x : ℝ, Complex.ofRealCLM (b x)) = _
      rw [Complex.ofRealCLM.integral_comp_comm
        (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport)]
      rfl
    rw [hbc, inv_mul_cancel₀ hIψ_ne]
  have hψ_int : ∫ x : ℝ, ψ x = 1 := by
    dsimp [ψ]
    rw [integral_const_mul]
    have hbc : (∫ x : ℝ, (b x : ℂ)) = I_ψ := by
      change (∫ x : ℝ, Complex.ofRealCLM (b x)) = _
      rw [Complex.ofRealCLM.integral_comp_comm
        (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport)]
      rfl
    rw [hbc, inv_mul_cancel₀ hIψ_ne]
  exact
    ⟨⟨r0, θ, ψ⟩,
      hr0,
      hp,
      contDiff_const.mul (hp_cd.mul hb_cd),
      fun x hx => by simp [θ, hb_out x hx],
      hθ_int,
      contDiff_const.mul hb_cd,
      fun x hx => by simp [ψ, hb_out x hx],
      hψ_int⟩

private def Psi (lam : ℝ) (ξ : L²) (x₀ x : ℝ) : ℂ :=
  ∫ t in x₀..x, Phi lam ξ t / (principalCoeff lam t : ℂ)

private def Pinv (lam x₀ x : ℝ) : ℂ :=
  ∫ t in x₀..x, ((principalCoeff lam t : ℂ))⁻¹

private def B_coeff (lam : ℝ) (ξ : L²) (x₀ : ℝ) (θ : ℝ → ℂ) : ℂ :=
  ∫ t : ℝ, ((ξ : ℝ → ℂ) t - Psi lam ξ x₀ t) * deriv θ t

private def c_coeff (lam : ℝ) (ξ : L²) (x₀ : ℝ) (θ ψ : ℝ → ℂ) : ℂ :=
  ∫ t : ℝ, ((ξ : ℝ → ℂ) t - Psi lam ξ x₀ t + B_coeff lam ξ x₀ θ * Pinv lam x₀ t) * ψ t

private def u_sol (lam : ℝ) (ξ : L²) (x₀ : ℝ) (θ ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  Psi lam ξ x₀ x - B_coeff lam ξ x₀ θ * Pinv lam x₀ x + c_coeff lam ξ x₀ θ ψ

private theorem continuousOn_Psi {lam x₀ a b : ℝ} (ξ : L²)
    (hx₀ : x₀ ∈ Set.Icc a b) (hp : ∀ t ∈ Set.Icc a b, principalCoeff lam t ≠ 0) :
    ContinuousOn (Psi lam ξ x₀) (Set.Icc a b) := by
  have hint : IntervalIntegrable (fun t => Phi lam ξ t / (principalCoeff lam t : ℂ)) volume a b := by
    refine ContinuousOn.intervalIntegrable_of_Icc (hx₀.1.trans hx₀.2) ?_
    refine (Phi_continuous lam ξ).continuousOn.div ?_ ?_
    · exact (continuous_ofReal_principalCoeff lam).continuousOn
    · exact fun t ht => Complex.ofReal_ne_zero.mpr (hp t ht)
  rw [← Set.uIcc_of_le (hx₀.1.trans hx₀.2)]
  exact intervalIntegral.continuousOn_primitive_interval' hint (Set.uIcc_of_le (hx₀.1.trans hx₀.2) ▸ hx₀)

private theorem hasDerivAt_Psi {lam x₀ a b x : ℝ} (ξ : L²)
    (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Ioo a b)
    (hp : ∀ t ∈ Set.Icc a b, principalCoeff lam t ≠ 0) :
    HasDerivAt (Psi lam ξ x₀) (Phi lam ξ x / (principalCoeff lam x : ℂ)) x := by
  have hcont : ContinuousOn (fun t => Phi lam ξ t / (principalCoeff lam t : ℂ)) (Set.Icc a b) :=
    (Phi_continuous lam ξ).continuousOn.div (continuous_ofReal_principalCoeff lam).continuousOn
      (fun t ht => Complex.ofReal_ne_zero.mpr (hp t ht))
  have hint1 : IntervalIntegrable (fun t => Phi lam ξ t / (principalCoeff lam t : ℂ)) volume x₀ x :=
    (hcont.mono (Set.uIcc_subset_Icc hx₀ ⟨hx.1.le, hx.2.le⟩)).intervalIntegrable
  have hmem : Set.Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hca : ContinuousAt (fun t => Phi lam ξ t / (principalCoeff lam t : ℂ)) x :=
    (hcont x (Set.Ioo_subset_Icc_self hx)).continuousAt hmem
  have hmeas : Measurable (fun t => Phi lam ξ t / (principalCoeff lam t : ℂ)) :=
    (Phi_continuous lam ξ).measurable.div (continuous_ofReal_principalCoeff lam).measurable
  exact intervalIntegral.integral_hasDerivAt_right hint1
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hca

private theorem continuousOn_Pinv {lam x₀ a b : ℝ}
    (hx₀ : x₀ ∈ Set.Icc a b) (hp : ∀ t ∈ Set.Icc a b, principalCoeff lam t ≠ 0) :
    ContinuousOn (Pinv lam x₀) (Set.Icc a b) := by
  have hint : IntervalIntegrable (fun t => ((principalCoeff lam t : ℂ))⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable_of_Icc (hx₀.1.trans hx₀.2) ?_
    refine ContinuousOn.inv₀ (continuous_ofReal_principalCoeff lam).continuousOn
      (fun t ht => Complex.ofReal_ne_zero.mpr (hp t ht))
  rw [← Set.uIcc_of_le (hx₀.1.trans hx₀.2)]
  exact intervalIntegral.continuousOn_primitive_interval' hint (Set.uIcc_of_le (hx₀.1.trans hx₀.2) ▸ hx₀)

private theorem hasDerivAt_Pinv {lam x₀ a b x : ℝ}
    (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Ioo a b)
    (hp : ∀ t ∈ Set.Icc a b, principalCoeff lam t ≠ 0) :
    HasDerivAt (Pinv lam x₀) ((principalCoeff lam x : ℂ))⁻¹ x := by
  have hcont : ContinuousOn (fun t => ((principalCoeff lam t : ℂ))⁻¹) (Set.Icc a b) :=
    ContinuousOn.inv₀ (continuous_ofReal_principalCoeff lam).continuousOn
      (fun t ht => Complex.ofReal_ne_zero.mpr (hp t ht))
  have hint1 : IntervalIntegrable (fun t => ((principalCoeff lam t : ℂ))⁻¹) volume x₀ x :=
    (hcont.mono (Set.uIcc_subset_Icc hx₀ ⟨hx.1.le, hx.2.le⟩)).intervalIntegrable
  have hmem : Set.Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hca : ContinuousAt (fun t => ((principalCoeff lam t : ℂ))⁻¹) x :=
    (hcont x (Set.Ioo_subset_Icc_self hx)).continuousAt hmem
  have hmeas : Measurable (fun t => ((principalCoeff lam t : ℂ))⁻¹) :=
    (continuous_ofReal_principalCoeff lam).measurable.inv
  exact intervalIntegral.integral_hasDerivAt_right hint1
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hca

private theorem Psi_add_at {lam x₀ a b x : ℝ} (ξ₁ ξ₂ : L²)
    (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
    (hp : ∀ t ∈ Set.Icc a b, principalCoeff lam t ≠ 0) :
    Psi lam (ξ₁ + ξ₂) x₀ x = Psi lam ξ₁ x₀ x + Psi lam ξ₂ x₀ x := by
  unfold Psi
  have hcongr : (∫ t in x₀..x, Phi lam (ξ₁ + ξ₂) t / (principalCoeff lam t : ℂ)) =
      ∫ t in x₀..x, (Phi lam ξ₁ t / (principalCoeff lam t : ℂ) +
        Phi lam ξ₂ t / (principalCoeff lam t : ℂ)) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Phi_add, add_div]
  have hi1 : IntervalIntegrable (fun t => Phi lam ξ₁ t / (principalCoeff lam t : ℂ)) volume x₀ x := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ((Phi_continuous lam ξ₁).continuousOn.div
      (continuous_ofReal_principalCoeff lam).continuousOn
      (fun t ht => Complex.ofReal_ne_zero.mpr (hp t (Set.uIcc_subset_Icc hx₀ hx ht))))
  have hi2 : IntervalIntegrable (fun t => Phi lam ξ₂ t / (principalCoeff lam t : ℂ)) volume x₀ x := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ((Phi_continuous lam ξ₂).continuousOn.div
      (continuous_ofReal_principalCoeff lam).continuousOn
      (fun t ht => Complex.ofReal_ne_zero.mpr (hp t (Set.uIcc_subset_Icc hx₀ hx ht))))
  rw [hcongr, intervalIntegral.integral_add hi1 hi2]

private theorem Psi_smul_at {lam x₀ : ℝ} (c : ℂ) (ξ : L²) (x : ℝ) :
    Psi lam (c • ξ) x₀ x = c * Psi lam ξ x₀ x := by
  unfold Psi
  have hcongr : (∫ t in x₀..x, Phi lam (c • ξ) t / (principalCoeff lam t : ℂ)) =
      ∫ t in x₀..x, c * (Phi lam ξ t / (principalCoeff lam t : ℂ)) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Phi_smul, mul_div_assoc]
  rw [hcongr, intervalIntegral.integral_const_mul]

private theorem integrableOn_sub_Psi {lam x₀ a b : ℝ} (ξ : L²)
    (hx₀ : x₀ ∈ Set.Icc a b) (hp : ∀ t ∈ Set.Icc a b, principalCoeff lam t ≠ 0) :
    IntegrableOn (fun t : ℝ => (ξ : ℝ → ℂ) t - Psi lam ξ x₀ t) (Set.Icc a b) volume := by
  have h1 : IntegrableOn (ξ : ℝ → ℂ) (Set.Icc a b) volume :=
    ((MeasureTheory.Lp.memLp ξ).locallyIntegrable one_le_two).integrableOn_isCompact isCompact_Icc
  have h2 : IntegrableOn (Psi lam ξ x₀) (Set.Icc a b) volume :=
    (continuousOn_Psi ξ hx₀ hp).integrableOn_compact isCompact_Icc
  exact h1.sub h2

private theorem integrable_B_coeff_integrand {lam x₀ : ℝ} (d : IntervalBumpData lam x₀) (ξ : L²) :
    Integrable (fun t : ℝ => ((ξ : ℝ → ℂ) t - Psi lam ξ x₀ t) * deriv d.θ t) volume := by
  have hsub : (fun t : ℝ => ((ξ : ℝ → ℂ) t - Psi lam ξ x₀ t) * deriv d.θ t) =
      (Set.Icc (x₀ - d.r0) (x₀ + d.r0)).indicator
        (fun t : ℝ => ((ξ : ℝ → ℂ) t - Psi lam ξ x₀ t) * deriv d.θ t) := by
    ext t
    by_cases ht : t ∈ Set.Icc (x₀ - d.r0) (x₀ + d.r0)
    · simp [Set.indicator_of_mem ht]
    · simp [Set.indicator_of_notMem ht, compactlySupported_deriv_out d.θ_out ht]
  rw [hsub, integrable_indicator_iff measurableSet_Icc]
  have hcont : Continuous (deriv d.θ) := (contDiff_infty_iff_deriv.mp d.θ_cd).2.continuous
  exact (integrableOn_sub_Psi ξ ⟨by linarith [d.hr0], by linarith [d.hr0]⟩ d.hp).mul_continuousOn
    hcont.continuousOn isCompact_Icc

private theorem integrable_c_coeff_integrand {lam x₀ : ℝ} (d : IntervalBumpData lam x₀) (ξ : L²) :
    Integrable (fun t : ℝ =>
      ((ξ : ℝ → ℂ) t - Psi lam ξ x₀ t + B_coeff lam ξ x₀ d.θ * Pinv lam x₀ t) * d.ψ t) volume := by
  have hsub : (fun t : ℝ =>
      ((ξ : ℝ → ℂ) t - Psi lam ξ x₀ t + B_coeff lam ξ x₀ d.θ * Pinv lam x₀ t) * d.ψ t) =
      (Set.Icc (x₀ - d.r0) (x₀ + d.r0)).indicator (fun t : ℝ =>
        ((ξ : ℝ → ℂ) t - Psi lam ξ x₀ t + B_coeff lam ξ x₀ d.θ * Pinv lam x₀ t) * d.ψ t) := by
    ext t
    by_cases ht : t ∈ Set.Icc (x₀ - d.r0) (x₀ + d.r0)
    · simp [Set.indicator_of_mem ht]
    · have htoo : t ∉ Set.Ioo (x₀ - d.r0) (x₀ + d.r0) := fun h => ht (Set.Ioo_subset_Icc_self h)
      simp [Set.indicator_of_notMem ht, d.ψ_out t htoo]
  rw [hsub, integrable_indicator_iff measurableSet_Icc]
  have hx₀ : x₀ ∈ Set.Icc (x₀ - d.r0) (x₀ + d.r0) := ⟨by linarith [d.hr0], by linarith [d.hr0]⟩
  have hP : IntegrableOn (fun t => B_coeff lam ξ x₀ d.θ * Pinv lam x₀ t)
      (Set.Icc (x₀ - d.r0) (x₀ + d.r0)) volume :=
    (continuousOn_const.mul (continuousOn_Pinv hx₀ d.hp)).integrableOn_compact isCompact_Icc
  exact ((integrableOn_sub_Psi ξ hx₀ d.hp).add hP).mul_continuousOn
    d.ψ_cd.continuous.continuousOn isCompact_Icc

private theorem B_coeff_add {lam x₀ : ℝ} (d : IntervalBumpData lam x₀) (ξ₁ ξ₂ : L²) :
    B_coeff lam (ξ₁ + ξ₂) x₀ d.θ = B_coeff lam ξ₁ x₀ d.θ + B_coeff lam ξ₂ x₀ d.θ := by
  unfold B_coeff
  have hcoe := Lp.coeFn_add ξ₁ ξ₂
  rw [← integral_add (integrable_B_coeff_integrand d ξ₁) (integrable_B_coeff_integrand d ξ₂)]
  apply integral_congr_ae
  filter_upwards [hcoe] with t ht
  by_cases hmem : t ∈ Set.Icc (x₀ - d.r0) (x₀ + d.r0)
  · have hx₀ : x₀ ∈ Set.Icc (x₀ - d.r0) (x₀ + d.r0) := ⟨by linarith [d.hr0], by linarith [d.hr0]⟩
    rw [ht, Pi.add_apply, Psi_add_at ξ₁ ξ₂ hx₀ hmem d.hp]
    ring
  · simp [compactlySupported_deriv_out d.θ_out hmem]

private theorem B_coeff_smul {lam x₀ : ℝ} (d : IntervalBumpData lam x₀) (c : ℂ) (ξ : L²) :
    B_coeff lam (c • ξ) x₀ d.θ = c * B_coeff lam ξ x₀ d.θ := by
  unfold B_coeff
  have hcoe := Lp.coeFn_smul c ξ
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hcoe] with t ht
  rw [ht, Pi.smul_apply, smul_eq_mul, Psi_smul_at]
  ring

private theorem c_coeff_add {lam x₀ : ℝ} (d : IntervalBumpData lam x₀) (ξ₁ ξ₂ : L²) :
    c_coeff lam (ξ₁ + ξ₂) x₀ d.θ d.ψ =
      c_coeff lam ξ₁ x₀ d.θ d.ψ + c_coeff lam ξ₂ x₀ d.θ d.ψ := by
  unfold c_coeff
  have hcoe := Lp.coeFn_add ξ₁ ξ₂
  rw [← integral_add (integrable_c_coeff_integrand d ξ₁) (integrable_c_coeff_integrand d ξ₂)]
  apply integral_congr_ae
  filter_upwards [hcoe] with t ht
  by_cases hmem : t ∈ Set.Icc (x₀ - d.r0) (x₀ + d.r0)
  · have hx₀ : x₀ ∈ Set.Icc (x₀ - d.r0) (x₀ + d.r0) := ⟨by linarith [d.hr0], by linarith [d.hr0]⟩
    rw [ht, Pi.add_apply, Psi_add_at ξ₁ ξ₂ hx₀ hmem d.hp, B_coeff_add]
    ring
  · have htoo : t ∉ Set.Ioo (x₀ - d.r0) (x₀ + d.r0) := fun h => hmem (Set.Ioo_subset_Icc_self h)
    simp [d.ψ_out t htoo]

private theorem c_coeff_smul {lam x₀ : ℝ} (d : IntervalBumpData lam x₀) (c : ℂ) (ξ : L²) :
    c_coeff lam (c • ξ) x₀ d.θ d.ψ = c * c_coeff lam ξ x₀ d.θ d.ψ := by
  unfold c_coeff
  have hcoe := Lp.coeFn_smul c ξ
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hcoe] with t ht
  rw [ht, Pi.smul_apply, smul_eq_mul, Psi_smul_at, B_coeff_smul]
  ring

private theorem u_sol_add {lam x₀ a b x : ℝ} (d : IntervalBumpData lam x₀) (ξ₁ ξ₂ : L²)
    (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
    (hp : ∀ t ∈ Set.Icc a b, principalCoeff lam t ≠ 0) :
    u_sol lam (ξ₁ + ξ₂) x₀ d.θ d.ψ x =
      u_sol lam ξ₁ x₀ d.θ d.ψ x + u_sol lam ξ₂ x₀ d.θ d.ψ x := by
  unfold u_sol
  rw [Psi_add_at ξ₁ ξ₂ hx₀ hx hp, B_coeff_add d ξ₁ ξ₂, c_coeff_add d ξ₁ ξ₂]
  ring

private theorem u_sol_smul {lam x₀ : ℝ} (d : IntervalBumpData lam x₀) (c : ℂ) (ξ : L²) (x : ℝ) :
    u_sol lam (c • ξ) x₀ d.θ d.ψ x = c * u_sol lam ξ x₀ d.θ d.ψ x := by
  unfold u_sol
  rw [Psi_smul_at, B_coeff_smul d c ξ, c_coeff_smul d c ξ]
  ring

private theorem interval_duBoisReymond_Icc {lam x₀ : ℝ} (d : IntervalBumpData lam x₀)
    (ξ : deficiencyPlus (prolateWMin lam))
    {a b : ℝ} (hab : a < b) (hsub : Set.Icc (x₀ - d.r0) (x₀ + d.r0) ⊆ Set.Ioo a b)
    (hp : ∀ x ∈ Set.Icc a b, principalCoeff lam x ≠ 0) :
    ((ξ.1 : L²) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)] u_sol lam (ξ.1 : L²) x₀ d.θ d.ψ := by
  have hx₀ : x₀ ∈ Set.Icc a b :=
    Set.Ioo_subset_Icc_self (hsub ⟨by linarith [d.hr0], by linarith [d.hr0]⟩)
  let u : ℝ → ℂ := fun x =>
    ((ξ.1 : L²) : ℝ → ℂ) x - Psi lam (ξ.1 : L²) x₀ x + B_coeff lam (ξ.1 : L²) x₀ d.θ * Pinv lam x₀ x
  have hd_θ_out : ∀ x, x ∉ Set.Ioo a b → d.θ x = 0 := fun x hx =>
    d.θ_out x (fun h => hx (hsub (Set.Ioo_subset_Icc_self h)))
  have hd_ψ_out : ∀ x, x ∉ Set.Ioo a b → d.ψ x = 0 := fun x hx =>
    d.ψ_out x (fun h => hx (hsub (Set.Ioo_subset_Icc_self h)))
  have hu_loc : LocallyIntegrable (Set.indicator (Set.Icc a b) u) volume := by
    have hP : ContinuousOn (Pinv lam x₀) (Set.Icc a b) := continuousOn_Pinv hx₀ hp
    have hu_int : IntegrableOn u (Set.Icc a b) volume :=
      (integrableOn_sub_Psi (ξ.1 : L²) hx₀ hp).add
        ((continuousOn_const.mul hP).integrableOn_compact isCompact_Icc)
    exact (hu_int.integrable_indicator measurableSet_Icc).locallyIntegrable
  have hvanish : ∀ h : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) h → (∀ x, x ∉ Set.Ioo a b → h x = 0) →
      ∫ x : ℝ, (Set.indicator (Set.Icc a b) u x) * deriv h x = 0 := by
    intro h hh_cd hh_out
    have hh_div_cd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => h t / (principalCoeff lam t : ℂ)) := by
      rw [contDiff_iff_contDiffAt]
      intro t
      by_cases ht : t ∈ Set.Icc a b
      · have hp_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => (principalCoeff lam s : ℂ)) t :=
          (contDiff_ofReal_principalCoeff lam).contDiffAt
        have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => ((principalCoeff lam s : ℂ))⁻¹) t :=
          hp_cd.inv (Complex.ofReal_ne_zero.mpr (hp t ht))
        simpa only [div_eq_mul_inv] using (hh_cd.contDiffAt).mul hinv
      · have hev : (fun s : ℝ => h s / (principalCoeff lam s : ℂ)) =ᶠ[𝓝 t] 0 := by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs
          simp [hh_out s (fun hmem => hs (Set.Ioo_subset_Icc_self hmem))]
        exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev
    have hh_int : Integrable (fun t : ℝ => h t / (principalCoeff lam t : ℂ)) volume :=
      hh_div_cd.continuous.integrable_of_hasCompactSupport
        (compactlySupported_toSchwartz (a := a) (b := b) (fun t ht => by simp [hh_out t ht]))
    let α : ℂ := ∫ t : ℝ, h t / (principalCoeff lam t : ℂ)
    let g : ℝ → ℂ := fun t => (h t - α * d.θ t) / (principalCoeff lam t : ℂ)
    have hg_out : ∀ t, t ∉ Set.Ioo a b → g t = 0 := fun t ht => by
      simp [g, hh_out t ht, hd_θ_out t ht]
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := by
      rw [contDiff_iff_contDiffAt]
      intro t
      by_cases ht : t ∈ Set.Icc a b
      · have hp_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => (principalCoeff lam s : ℂ)) t :=
          (contDiff_ofReal_principalCoeff lam).contDiffAt
        have hp_inv : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => ((principalCoeff lam s : ℂ))⁻¹) t :=
          hp_cd.inv (Complex.ofReal_ne_zero.mpr (hp t ht))
        have hgt : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => (h s - α * d.θ s) / (principalCoeff lam s : ℂ)) t := by
          simpa only [div_eq_mul_inv] using (hh_cd.sub (contDiff_const.mul d.θ_cd)).contDiffAt.mul hp_inv
        exact hgt
      · have hev : g =ᶠ[𝓝 t] 0 := by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs
          exact hg_out s (fun hmem => hs (Set.Ioo_subset_Icc_self hmem))
        exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev
    have hg_int_zero : ∫ t in a..b, g t = 0 := by
      have hg_i : Integrable g volume :=
        hg_cd.continuous.integrable_of_hasCompactSupport (compactlySupported_toSchwartz hg_out)
      have hθdiv_cd : ContDiff ℝ (⊤ : ℕ∞) (fun t => d.θ t / (principalCoeff lam t : ℂ)) := by
        rw [contDiff_iff_contDiffAt]
        intro t
        by_cases ht : t ∈ Set.Icc a b
        · have hp_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => (principalCoeff lam s : ℂ)) t :=
            (contDiff_ofReal_principalCoeff lam).contDiffAt
          have hp_inv : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => ((principalCoeff lam s : ℂ))⁻¹) t :=
            hp_cd.inv (Complex.ofReal_ne_zero.mpr (hp t ht))
          simpa only [div_eq_mul_inv] using d.θ_cd.contDiffAt.mul hp_inv
        · have hev : (fun s => d.θ s / (principalCoeff lam s : ℂ)) =ᶠ[𝓝 t] 0 := by
            filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs
            simp [hd_θ_out s (fun hmem => hs (Set.Ioo_subset_Icc_self hmem))]
          exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev
      have hsub_i : Integrable (fun t => α * (d.θ t / (principalCoeff lam t : ℂ))) volume :=
        (hθdiv_cd.continuous.integrable_of_hasCompactSupport
          (compactlySupported_toSchwartz (a := a) (b := b) (fun t ht => by simp [hd_θ_out t ht]))).const_mul α
      have hg_all : ∫ t : ℝ, g t = 0 := by
        have heq_g : g = fun t => h t / (principalCoeff lam t : ℂ) -
            α * (d.θ t / (principalCoeff lam t : ℂ)) := funext fun t => by dsimp [g]; ring
        rw [heq_g, integral_sub hh_int hsub_i, integral_const_mul, d.θ_int, mul_one, sub_self]
      rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc a b)
          (fun t ht => hg_out t (fun hmem => ht (Set.Ioo_subset_Icc_self hmem)))]
      exact hg_all
    let f : ℝ → ℂ := fun x => ∫ t in a..x, g t
    have hf_deriv : ∀ x : ℝ, HasDerivAt f (g x) x := fun x =>
      intervalIntegral.integral_hasDerivAt_right (hg_cd.continuous.intervalIntegrable _ _)
        (hg_cd.continuous.stronglyMeasurableAtFilter _ _) hg_cd.continuous.continuousAt
    have hdf : deriv f = g := funext fun x => (hf_deriv x).deriv
    have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_infty_iff_deriv.mpr
      ⟨fun x => (hf_deriv x).differentiableAt, by rw [hdf]; exact hg_cd⟩
    have hf_out : ∀ x, x ∉ Set.Ioo a b → f x = 0 := by
      intro x hx
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
      rcases hx with hxa | hbx
      · dsimp only [f]
        rw [show (∫ t in a..x, g t) = ∫ _ in a..x, (0 : ℂ) from
          intervalIntegral.integral_congr fun t ht => by
            rw [Set.uIcc_comm, Set.uIcc_of_le hxa] at ht
            exact hg_out t (fun hmem => not_lt.mpr ht.2 hmem.1),
          intervalIntegral.integral_zero]
      · have hint1 : IntervalIntegrable g volume a b := hg_cd.continuous.intervalIntegrable a b
        have hint2 : IntervalIntegrable g volume b x := hg_cd.continuous.intervalIntegrable b x
        have hzero2 : ∫ t in b..x, g t = 0 := by
          rw [show (∫ t in b..x, g t) = ∫ _ in b..x, (0 : ℂ) from
            intervalIntegral.integral_congr fun t ht => by
              rw [Set.uIcc_of_le hbx] at ht
              exact hg_out t (fun hmem => not_lt.mpr ht.1 hmem.2),
            intervalIntegral.integral_zero]
        change ∫ t in a..x, g t = 0
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hg_int_zero, hzero2, zero_add]
    have hweak := weak_ibp_identity ξ hab.le hf_cd hf_out
    have hp_df_eq : (fun y : ℝ => (principalCoeff lam y : ℂ) * deriv f y) =
        fun y : ℝ => h y - α * d.θ y := by
      funext y
      rw [hdf]
      by_cases hy : y ∈ Set.Icc a b
      · have hpy : (principalCoeff lam y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp y hy)
        dsimp [g]
        field_simp [hpy]
      · have hyoo : y ∉ Set.Ioo a b := fun hmem => hy (Set.Ioo_subset_Icc_self hmem)
        simp [g, hh_out y hyoo, hd_θ_out y hyoo]
    rw [hp_df_eq] at hweak
    have hPhi_ibp : (∫ x : ℝ, Phi lam (ξ.1 : L²) x * deriv f x) =
        -∫ x : ℝ, Psi lam (ξ.1 : L²) x₀ x * (deriv h x - α * deriv d.θ x) := by
      have hfd_cont : Continuous (deriv h - fun t => α * deriv d.θ t) :=
        (contDiff_infty_iff_deriv.mp hh_cd).2.continuous.sub
          (continuous_const.mul (contDiff_infty_iff_deriv.mp d.θ_cd).2.continuous)
      have hL_eq : (∫ x : ℝ, Phi lam (ξ.1 : L²) x * deriv f x) =
          ∫ x in a..b, (Phi lam (ξ.1 : L²) x / (principalCoeff lam x : ℂ)) * (h x - α * d.θ x) := by
        rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
          ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc a b)]
        · refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
          rw [hdf]; dsimp [g]
          have hpx : (principalCoeff lam x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp x hx)
          field_simp [hpx]
        · intro x hx
          rw [compactlySupported_deriv_out hf_out hx, mul_zero]
      have hR_eq : (∫ x : ℝ, Psi lam (ξ.1 : L²) x₀ x * (deriv h x - α * deriv d.θ x)) =
          ∫ x in a..b, Psi lam (ξ.1 : L²) x₀ x * (deriv h x - α * deriv d.θ x) := by
        rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
          ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc a b)]
        intro x hx
        rw [compactlySupported_deriv_out hh_out hx, compactlySupported_deriv_out hd_θ_out hx,
          mul_zero, sub_self, mul_zero]
      have hPsi_ibp_ab : (∫ x in a..b, (Phi lam (ξ.1 : L²) x / (principalCoeff lam x : ℂ)) * (h x - α * d.θ x)) =
          -∫ x in a..b, Psi lam (ξ.1 : L²) x₀ x * (deriv h x - α * deriv d.θ x) := by
        have hcont1 : ContinuousOn (fun x => Phi lam (ξ.1 : L²) x / (principalCoeff lam x : ℂ)) (Set.Icc a b) :=
          (Phi_continuous lam (ξ.1 : L²)).continuousOn.div
            (continuous_ofReal_principalCoeff lam).continuousOn
            (fun t ht => Complex.ofReal_ne_zero.mpr (hp t ht))
        have hint1 : IntervalIntegrable
            (fun x => (Phi lam (ξ.1 : L²) x / (principalCoeff lam x : ℂ)) * (h x - α * d.θ x)) volume a b :=
          (hcont1.mul (hh_cd.continuous.sub (continuous_const.mul d.θ_cd.continuous)).continuousOn).intervalIntegrable_of_Icc hab.le
        have hint2 : IntervalIntegrable
            (fun x => Psi lam (ξ.1 : L²) x₀ x * (deriv h x - α * deriv d.θ x)) volume a b :=
          ((continuousOn_Psi (ξ.1 : L²) hx₀ hp).mul hfd_cont.continuousOn).intervalIntegrable_of_Icc hab.le
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
          ((continuousOn_Psi (ξ.1 : L²) hx₀ hp).mul
            (hh_cd.continuous.sub (continuous_const.mul d.θ_cd.continuous)).continuousOn)
          (fun x hx => by
            have hd1 := hasDerivAt_Psi (ξ.1 : L²) hx₀ hx hp
            have hd2 := ((hh_cd.differentiable (by norm_num) x).hasDerivAt).fun_sub
              ((d.θ_cd.differentiable (by norm_num) x).hasDerivAt.const_mul α)
            have hd3 : HasDerivAt (fun y => h y - α * d.θ y) (deriv h x - α * deriv d.θ x) x :=
              hd2.congr_deriv (by
                rw [(hh_cd.differentiable (by norm_num) x).hasDerivAt.deriv,
                  (d.θ_cd.differentiable (by norm_num) x).hasDerivAt.deriv])
            exact hd1.mul hd3)
          (hint1.add hint2)
        dsimp only [Pi.mul_apply, Pi.sub_apply] at hftc
        rw [hh_out a (by simp), hd_θ_out a (by simp), hh_out b (by simp), hd_θ_out b (by simp)] at hftc
        simp only [mul_zero, sub_self, intervalIntegral.integral_add hint1 hint2] at hftc
        exact eq_neg_of_add_eq_zero_left hftc
      rw [hL_eq, hR_eq, hPsi_ibp_ab]
    have hPinv_ibp : α = -∫ x : ℝ, Pinv lam x₀ x * deriv h x := by
      have hL_eq : α = ∫ x in a..b, ((principalCoeff lam x : ℂ))⁻¹ * h x := by
        dsimp [α]
        rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
          ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc a b)]
        · refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_; ring
        · intro x hx; rw [hh_out x (fun hmem => hx (Set.Ioo_subset_Icc_self hmem)), zero_div]
      have hR_eq : (∫ x : ℝ, Pinv lam x₀ x * deriv h x) = ∫ x in a..b, Pinv lam x₀ x * deriv h x := by
        rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
          ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc a b)]
        intro x hx; rw [compactlySupported_deriv_out hh_out hx, mul_zero]
      have hcont_inv : ContinuousOn (fun x => ((principalCoeff lam x : ℂ))⁻¹) (Set.Icc a b) :=
        ContinuousOn.inv₀ (continuous_ofReal_principalCoeff lam).continuousOn
          (fun t ht => Complex.ofReal_ne_zero.mpr (hp t ht))
      have hint1 : IntervalIntegrable (fun x => ((principalCoeff lam x : ℂ))⁻¹ * h x) volume a b :=
        (hcont_inv.mul hh_cd.continuous.continuousOn).intervalIntegrable_of_Icc hab.le
      have hint2 : IntervalIntegrable (fun x => Pinv lam x₀ x * deriv h x) volume a b :=
        ((continuousOn_Pinv hx₀ hp).mul
          (contDiff_infty_iff_deriv.mp hh_cd).2.continuous.continuousOn).intervalIntegrable_of_Icc hab.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
        ((continuousOn_Pinv hx₀ hp).mul hh_cd.continuous.continuousOn)
        (fun x hx => (hasDerivAt_Pinv hx₀ hx hp).mul (hh_cd.differentiable (by norm_num) x).hasDerivAt)
        (hint1.add hint2)
      have ha0 : (Pinv lam x₀ * h) a = 0 := by simp [hh_out a (by simp)]
      have hb0 : (Pinv lam x₀ * h) b = 0 := by simp [hh_out b (by simp)]
      rw [ha0, hb0, sub_self, intervalIntegral.integral_add hint1 hint2] at hftc
      rw [hL_eq, hR_eq]
      exact eq_neg_of_add_eq_zero_left hftc
    have hsplit_weak : (∫ x : ℝ, ((ξ.1 : L²) : ℝ → ℂ) x * deriv (fun y => h y - α * d.θ y) x) +
        (∫ x : ℝ, Phi lam (ξ.1 : L²) x * deriv f x) = 0 := by
      have hiA : Integrable (fun x => ((ξ.1 : L²) : ℝ → ℂ) x * deriv (fun y => h y - α * d.θ y) x) volume := by
        have hsub : (fun x => ((ξ.1 : L²) : ℝ → ℂ) x * deriv (fun y => h y - α * d.θ y) x) =
            (Set.Icc a b).indicator (fun x => ((ξ.1 : L²) : ℝ → ℂ) x * deriv (fun y => h y - α * d.θ y) x) := by
          ext x
          by_cases hx : x ∈ Set.Icc a b
          · simp [Set.indicator_of_mem hx]
          · simp only [Set.indicator_of_notMem hx]
            have hopen : (Set.Icc a b)ᶜ ∈ 𝓝 x := isClosed_Icc.isOpen_compl.mem_nhds hx
            have hev : (fun y => h y - α * d.θ y) =ᶠ[𝓝 x] 0 := by
              filter_upwards [hopen] with y hy
              simp [hh_out y (fun hm => hy (Set.Ioo_subset_Icc_self hm)),
                hd_θ_out y (fun hm => hy (Set.Ioo_subset_Icc_self hm))]
            have hzero : deriv (0 : ℝ → ℂ) x = 0 := deriv_const x (0 : ℂ)
            rw [hev.deriv_eq, hzero, mul_zero]
        rw [hsub, integrable_indicator_iff measurableSet_Icc]
        have hw : IntegrableOn ((ξ.1 : L²) : ℝ → ℂ) (Set.Icc a b) volume :=
          ((MeasureTheory.Lp.memLp (ξ.1 : L²)).locallyIntegrable one_le_two).integrableOn_isCompact isCompact_Icc
        have hc : Continuous (deriv (fun y => h y - α * d.θ y)) :=
          (contDiff_infty_iff_deriv.mp (hh_cd.sub (contDiff_const.mul d.θ_cd))).2.continuous
        exact hw.mul_continuousOn hc.continuousOn isCompact_Icc
      have hiB : Integrable (fun x => Phi lam (ξ.1 : L²) x * deriv f x) volume := by
        have hsub : (fun x => Phi lam (ξ.1 : L²) x * deriv f x) =
            (Set.Icc a b).indicator (fun x => Phi lam (ξ.1 : L²) x * deriv f x) := by
          ext x
          by_cases hx : x ∈ Set.Icc a b
          · simp [Set.indicator_of_mem hx]
          · simp [Set.indicator_of_notMem hx, compactlySupported_deriv_out hf_out hx]
        rw [hsub, integrable_indicator_iff measurableSet_Icc]
        exact ((Phi_continuous lam (ξ.1 : L²)).mul
          (contDiff_infty_iff_deriv.mp hf_cd).2.continuous).continuousOn.integrableOn_compact
          isCompact_Icc
      rw [← integral_add hiA hiB]
      exact hweak
    rw [hPhi_ibp] at hsplit_weak
    have hderiv_at : ∀ y : ℝ, deriv (fun z => h z - α * d.θ z) y = deriv h y - α * deriv d.θ y := by
      intro y
      exact (deriv_sub (hh_cd.differentiable (by norm_num) y)
        ((d.θ_cd.differentiable (by norm_num) y).const_mul α)).trans (by
          rw [deriv_const_mul _ (d.θ_cd.differentiable (by norm_num) y)])
    simp_rw [hderiv_at] at hsplit_weak
    have hi_h : Integrable (fun x => (((ξ.1 : L²) : ℝ → ℂ) x - Psi lam (ξ.1 : L²) x₀ x) * deriv h x) volume := by
      have hsub : (fun x => (((ξ.1 : L²) : ℝ → ℂ) x - Psi lam (ξ.1 : L²) x₀ x) * deriv h x) =
          (Set.Icc a b).indicator (fun x => (((ξ.1 : L²) : ℝ → ℂ) x - Psi lam (ξ.1 : L²) x₀ x) * deriv h x) := by
        ext x
        by_cases hx : x ∈ Set.Icc a b
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx, compactlySupported_deriv_out hh_out hx]
      rw [hsub, integrable_indicator_iff measurableSet_Icc]
      exact (integrableOn_sub_Psi (ξ.1 : L²) hx₀ hp).mul_continuousOn
        (contDiff_infty_iff_deriv.mp hh_cd).2.continuous.continuousOn isCompact_Icc
    have hi_θ : Integrable (fun x => (((ξ.1 : L²) : ℝ → ℂ) x - Psi lam (ξ.1 : L²) x₀ x) * deriv d.θ x) volume :=
      integrable_B_coeff_integrand d (ξ.1 : L²)
    have hred1 : (∫ x : ℝ, (((ξ.1 : L²) : ℝ → ℂ) x - Psi lam (ξ.1 : L²) x₀ x) * (deriv h x - α * deriv d.θ x)) = 0 := by
      have h1 : Integrable (fun x => ((ξ.1 : L²) : ℝ → ℂ) x * (deriv h x - α * deriv d.θ x)) volume := by
        have hsub : (fun x => ((ξ.1 : L²) : ℝ → ℂ) x * (deriv h x - α * deriv d.θ x)) =
            (Set.Icc a b).indicator (fun x => ((ξ.1 : L²) : ℝ → ℂ) x * (deriv h x - α * deriv d.θ x)) := by
          ext x
          by_cases hx : x ∈ Set.Icc a b
          · simp [Set.indicator_of_mem hx]
          · simp [Set.indicator_of_notMem hx, compactlySupported_deriv_out hh_out hx,
              compactlySupported_deriv_out hd_θ_out hx]
        rw [hsub, integrable_indicator_iff measurableSet_Icc]
        have hw : IntegrableOn ((ξ.1 : L²) : ℝ → ℂ) (Set.Icc a b) volume :=
          ((MeasureTheory.Lp.memLp (ξ.1 : L²)).locallyIntegrable one_le_two).integrableOn_isCompact isCompact_Icc
        have hc : Continuous (fun x => deriv h x - α * deriv d.θ x) :=
          (contDiff_infty_iff_deriv.mp hh_cd).2.continuous.sub
            (continuous_const.mul (contDiff_infty_iff_deriv.mp d.θ_cd).2.continuous)
        exact hw.mul_continuousOn hc.continuousOn isCompact_Icc
      have h2 : Integrable (fun x => Psi lam (ξ.1 : L²) x₀ x * (deriv h x - α * deriv d.θ x)) volume := by
        have hsub : (fun x => Psi lam (ξ.1 : L²) x₀ x * (deriv h x - α * deriv d.θ x)) =
            (Set.Icc a b).indicator (fun x => Psi lam (ξ.1 : L²) x₀ x * (deriv h x - α * deriv d.θ x)) := by
          ext x
          by_cases hx : x ∈ Set.Icc a b
          · simp [Set.indicator_of_mem hx]
          · simp [Set.indicator_of_notMem hx, compactlySupported_deriv_out hh_out hx,
              compactlySupported_deriv_out hd_θ_out hx]
        rw [hsub, integrable_indicator_iff measurableSet_Icc]
        have hc : Continuous (fun x => deriv h x - α * deriv d.θ x) :=
          (contDiff_infty_iff_deriv.mp hh_cd).2.continuous.sub
            (continuous_const.mul (contDiff_infty_iff_deriv.mp d.θ_cd).2.continuous)
        exact ((continuousOn_Psi (ξ.1 : L²) hx₀ hp).mul hc.continuousOn).integrableOn_compact isCompact_Icc
      have hzero : (∫ x : ℝ, ((ξ.1 : L²) : ℝ → ℂ) x * (deriv h x - α * deriv d.θ x)) -
          (∫ x : ℝ, Psi lam (ξ.1 : L²) x₀ x * (deriv h x - α * deriv d.θ x)) = 0 := by
        rw [sub_eq_add_neg]
        exact hsplit_weak
      rw [← hzero, ← integral_sub h1 h2]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    have hred2 : (∫ x : ℝ, (((ξ.1 : L²) : ℝ → ℂ) x - Psi lam (ξ.1 : L²) x₀ x) * deriv h x) -
        α * B_coeff lam (ξ.1 : L²) x₀ d.θ = 0 := by
      have hsub : (fun x => (((ξ.1 : L²) : ℝ → ℂ) x - Psi lam (ξ.1 : L²) x₀ x) * (deriv h x - α * deriv d.θ x)) =
          fun x => (((ξ.1 : L²) : ℝ → ℂ) x - Psi lam (ξ.1 : L²) x₀ x) * deriv h x -
            α * ((((ξ.1 : L²) : ℝ → ℂ) x - Psi lam (ξ.1 : L²) x₀ x) * deriv d.θ x) := funext fun x => by ring
      rw [hsub, integral_sub hi_h (hi_θ.const_mul α), integral_const_mul] at hred1
      exact hred1
    rw [hPinv_ibp] at hred2
    have hi_P : Integrable (fun x => (B_coeff lam (ξ.1 : L²) x₀ d.θ * Pinv lam x₀ x) * deriv h x) volume := by
      have hsub : (fun x => (B_coeff lam (ξ.1 : L²) x₀ d.θ * Pinv lam x₀ x) * deriv h x) =
          (Set.Icc a b).indicator (fun x => (B_coeff lam (ξ.1 : L²) x₀ d.θ * Pinv lam x₀ x) * deriv h x) := by
        ext x
        by_cases hx : x ∈ Set.Icc a b
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx, compactlySupported_deriv_out hh_out hx]
      rw [hsub, integrable_indicator_iff measurableSet_Icc]
      exact ((continuousOn_const.mul (continuousOn_Pinv hx₀ hp)).mul
        (contDiff_infty_iff_deriv.mp hh_cd).2.continuous.continuousOn).integrableOn_compact
        isCompact_Icc
    have htarget : (∫ x : ℝ, Set.indicator (Set.Icc a b) u x * deriv h x) =
        (∫ x : ℝ, (((ξ.1 : L²) : ℝ → ℂ) x - Psi lam (ξ.1 : L²) x₀ x) * deriv h x) +
          B_coeff lam (ξ.1 : L²) x₀ d.θ * ∫ x : ℝ, Pinv lam x₀ x * deriv h x := by
      have hind : (fun x => Set.indicator (Set.Icc a b) u x * deriv h x) =
          fun x => (((ξ.1 : L²) : ℝ → ℂ) x - Psi lam (ξ.1 : L²) x₀ x) * deriv h x +
            (B_coeff lam (ξ.1 : L²) x₀ d.θ * Pinv lam x₀ x) * deriv h x := by
        ext x; by_cases hx : x ∈ Set.Icc a b
        · simp [u, Set.indicator_of_mem hx]; ring
        · simp [Set.indicator_of_notMem hx, compactlySupported_deriv_out hh_out hx]
      rw [hind, integral_add hi_h hi_P]
      congr 1
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    rw [htarget]
    linear_combination hred2
  have hdr := duBoisReymond_Ioo hu_loc hab hvanish d.ψ d.ψ_cd hd_ψ_out d.ψ_int
  have hc_eq : (∫ x : ℝ, Set.indicator (Set.Icc a b) u x * d.ψ x) =
      c_coeff lam (ξ.1 : L²) x₀ d.θ d.ψ := by
    unfold c_coeff
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Set.Icc a b
    · simp [u, Set.indicator_of_mem hx]
    · have hxoo : x ∉ Set.Ioo a b := fun hmem => hx (Set.Ioo_subset_Icc_self hmem)
      simp [Set.indicator_of_notMem hx, hd_ψ_out x hxoo]
  rw [hc_eq] at hdr
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hdr ⊢
  filter_upwards [hdr] with x hx hmem
  have hthis := hx hmem
  simp only [u, Set.indicator_of_mem (Set.Ioo_subset_Icc_self hmem)] at hthis
  unfold u_sol
  linear_combination hthis

private theorem region_right_ae_eq {lam : ℝ} (hl : 0 < lam)
    (d : IntervalBumpData lam (2 * lam)) (hr : d.r0 = lam / 2)
    (ξ : deficiencyPlus (prolateWMin lam)) :
    ((ξ.1 : L²) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioi lam)] u_sol lam (ξ.1 : L²) (2 * lam) d.θ d.ψ := by
  let a_n : ℕ → ℝ := fun n => lam + lam / (2 * ((n : ℝ) + 2))
  let b_n : ℕ → ℝ := fun n => ((n : ℝ) + 3) * lam
  have hcov : Set.Ioi lam ⊆ ⋃ n : ℕ, Set.Ioo (a_n n) (b_n n) := by
    intro x hx
    rw [Set.mem_Ioi] at hx
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (lam / (2 * (x - lam)))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (x / lam)
    let n := max N₁ N₂
    refine Set.mem_iUnion.mpr ⟨n, ?_, ?_⟩
    · dsimp [a_n]
      have hn1 : lam / (2 * (x - lam)) < (n : ℝ) + 2 := by
        have : (N₁ : ℝ) ≤ n := Nat.cast_le.mpr (le_max_left _ _); linarith
      have hxpos : 0 < x - lam := sub_pos.mpr hx
      rw [div_lt_iff₀ (by positivity)] at hn1
      have hdiv : lam / (2 * ((n : ℝ) + 2)) < x - lam := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    · dsimp [b_n]
      have hn2 : x / lam < (n : ℝ) + 3 := by
        have : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr (le_max_right _ _); linarith
      rw [div_lt_iff₀ hl] at hn2
      linarith
  have hae : ∀ᵐ x ∂volume, ∀ n : ℕ, x ∈ Set.Ioo (a_n n) (b_n n) →
      ((ξ.1 : L²) : ℝ → ℂ) x = u_sol lam (ξ.1 : L²) (2 * lam) d.θ d.ψ x := by
    rw [ae_all_iff]
    intro n
    have ha_lt : a_n n < 2 * lam - d.r0 := by
      rw [hr]; dsimp [a_n]
      have hdiv : lam / (2 * ((n : ℝ) + 2)) ≤ lam / 4 :=
        div_le_div_of_nonneg_left hl.le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    have hb_gt : 2 * lam + d.r0 < b_n n := by
      rw [hr]; dsimp [b_n]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hab : a_n n < b_n n := lt_trans ha_lt (lt_trans (by rw [hr]; linarith) hb_gt)
    have hsub : Set.Icc (2 * lam - d.r0) (2 * lam + d.r0) ⊆ Set.Ioo (a_n n) (b_n n) :=
      fun t ht => ⟨lt_of_lt_of_le ha_lt ht.1, lt_of_le_of_lt ht.2 hb_gt⟩
    have hp : ∀ t ∈ Set.Icc (a_n n) (b_n n), principalCoeff lam t ≠ 0 := fun t ht => by
      have ha_lam : lam < a_n n := by
        dsimp [a_n]; have hpos : 0 < lam / (2 * ((n : ℝ) + 2)) := by positivity
        linarith
      have hgt : lam < t := lt_of_lt_of_le ha_lam ht.1
      exact principalCoeff_ne_zero_of_lt ⟨hgt.ne', by linarith⟩
    exact (ae_restrict_iff' measurableSet_Ioo).mp
      (interval_duBoisReymond_Icc d ξ hab hsub hp)
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hae] with x hx hmem
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hcov hmem)
  exact hx n hn

private theorem region_left_ae_eq {lam : ℝ} (hl : 0 < lam)
    (d : IntervalBumpData lam (-(2 * lam))) (hr : d.r0 = lam / 2)
    (ξ : deficiencyPlus (prolateWMin lam)) :
    ((ξ.1 : L²) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Iio (-lam))]
      u_sol lam (ξ.1 : L²) (-(2 * lam)) d.θ d.ψ := by
  let a_n : ℕ → ℝ := fun n => -(((n : ℝ) + 3) * lam)
  let b_n : ℕ → ℝ := fun n => -lam - lam / (2 * ((n : ℝ) + 2))
  have hcov : Set.Iio (-lam) ⊆ ⋃ n : ℕ, Set.Ioo (a_n n) (b_n n) := by
    intro x hx
    rw [Set.mem_Iio] at hx
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (lam / (2 * (-lam - x)))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((-x) / lam)
    let n := max N₁ N₂
    refine Set.mem_iUnion.mpr ⟨n, ?_, ?_⟩
    · dsimp [a_n]
      have hn2 : (-x) / lam < (n : ℝ) + 3 := by
        have : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr (le_max_right _ _); linarith
      rw [div_lt_iff₀ hl] at hn2; linarith
    · dsimp [b_n]
      have hn1 : lam / (2 * (-lam - x)) < (n : ℝ) + 2 := by
        have : (N₁ : ℝ) ≤ n := Nat.cast_le.mpr (le_max_left _ _); linarith
      have hxpos : 0 < -lam - x := sub_pos.mpr hx
      rw [div_lt_iff₀ (by positivity)] at hn1
      have hdiv : lam / (2 * ((n : ℝ) + 2)) < -lam - x := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
  have hae : ∀ᵐ x ∂volume, ∀ n : ℕ, x ∈ Set.Ioo (a_n n) (b_n n) →
      ((ξ.1 : L²) : ℝ → ℂ) x = u_sol lam (ξ.1 : L²) (-(2 * lam)) d.θ d.ψ x := by
    rw [ae_all_iff]
    intro n
    have ha_lt : a_n n < -(2 * lam) - d.r0 := by
      rw [hr]; dsimp [a_n]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hb_gt : -(2 * lam) + d.r0 < b_n n := by
      rw [hr]; dsimp [b_n]
      have hdiv : lam / (2 * ((n : ℝ) + 2)) ≤ lam / 4 :=
        div_le_div_of_nonneg_left hl.le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    have hab : a_n n < b_n n := lt_trans ha_lt (lt_trans (by rw [hr]; linarith) hb_gt)
    have hsub : Set.Icc (-(2 * lam) - d.r0) (-(2 * lam) + d.r0) ⊆ Set.Ioo (a_n n) (b_n n) :=
      fun t ht => ⟨lt_of_lt_of_le ha_lt ht.1, lt_of_le_of_lt ht.2 hb_gt⟩
    have hp : ∀ t ∈ Set.Icc (a_n n) (b_n n), principalCoeff lam t ≠ 0 := fun t ht => by
      have hb_lam : b_n n < -lam := by
        dsimp [b_n]
        have : 0 < lam / (2 * ((n : ℝ) + 2)) := by positivity
        linarith
      have hlt : t < -lam := lt_of_le_of_lt ht.2 hb_lam
      exact principalCoeff_ne_zero_of_lt ⟨by linarith, hlt.ne⟩
    exact (ae_restrict_iff' measurableSet_Ioo).mp
      (interval_duBoisReymond_Icc d ξ hab hsub hp)
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Iio]
  filter_upwards [hae] with x hx hmem
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hcov hmem)
  exact hx n hn

private theorem region_mid_ae_eq {lam : ℝ} (hl : 0 < lam)
    (d : IntervalBumpData lam 0) (hr : d.r0 = lam / 4)
    (ξ : deficiencyPlus (prolateWMin lam)) :
    ((ξ.1 : L²) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-lam) lam)]
      u_sol lam (ξ.1 : L²) 0 d.θ d.ψ := by
  let a_n : ℕ → ℝ := fun n => -lam + lam / ((n : ℝ) + 4)
  let b_n : ℕ → ℝ := fun n => lam - lam / ((n : ℝ) + 4)
  have hcov : Set.Ioo (-lam) lam ⊆ ⋃ n : ℕ, Set.Ioo (a_n n) (b_n n) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (lam / (x + lam))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (lam / (lam - x))
    let n := max N₁ N₂
    refine Set.mem_iUnion.mpr ⟨n, ?_, ?_⟩
    · dsimp [a_n]
      have hn1 : lam / (x + lam) < (n : ℝ) + 4 := by
        have : (N₁ : ℝ) ≤ n := Nat.cast_le.mpr (le_max_left _ _); linarith
      have hp1 : 0 < x + lam := by linarith
      rw [div_lt_iff₀ hp1] at hn1
      have hdiv : lam / ((n : ℝ) + 4) < x + lam := by rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    · dsimp [b_n]
      have hn2 : lam / (lam - x) < (n : ℝ) + 4 := by
        have : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr (le_max_right _ _); linarith
      have hp2 : 0 < lam - x := by linarith
      rw [div_lt_iff₀ hp2] at hn2
      have hdiv : lam / ((n : ℝ) + 4) < lam - x := by rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
  have hae : ∀ᵐ x ∂volume, ∀ n : ℕ, x ∈ Set.Ioo (a_n n) (b_n n) →
      ((ξ.1 : L²) : ℝ → ℂ) x = u_sol lam (ξ.1 : L²) 0 d.θ d.ψ x := by
    rw [ae_all_iff]
    intro n
    have ha_lt : a_n n < 0 - d.r0 := by
      rw [hr]; dsimp [a_n]
      have hdiv : lam / ((n : ℝ) + 4) ≤ lam / 4 :=
        div_le_div_of_nonneg_left hl.le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    have hb_gt : 0 + d.r0 < b_n n := by
      rw [hr]; dsimp [b_n]
      have hdiv : lam / ((n : ℝ) + 4) ≤ lam / 4 :=
        div_le_div_of_nonneg_left hl.le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    have hab : a_n n < b_n n := lt_trans ha_lt (lt_trans (by rw [hr]; linarith) hb_gt)
    have hsub : Set.Icc (0 - d.r0) (0 + d.r0) ⊆ Set.Ioo (a_n n) (b_n n) :=
      fun t ht => ⟨lt_of_lt_of_le ha_lt ht.1, lt_of_le_of_lt ht.2 hb_gt⟩
    have hp : ∀ t ∈ Set.Icc (a_n n) (b_n n), principalCoeff lam t ≠ 0 := fun t ht => by
      have ha_neg : -lam < a_n n := by
        dsimp [a_n]
        have hpos : 0 < lam / ((n : ℝ) + 4) := by positivity
        linarith
      have hb_pos : b_n n < lam := by
        dsimp [b_n]
        have : 0 < lam / ((n : ℝ) + 4) := by positivity
        linarith
      exact principalCoeff_ne_zero_of_lt ⟨(lt_of_le_of_lt ht.2 hb_pos).ne, (lt_of_lt_of_le ha_neg ht.1).ne'⟩
    exact (ae_restrict_iff' measurableSet_Ioo).mp
      (interval_duBoisReymond_Icc d ξ hab hsub hp)
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae] with x hx hmem
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hcov hmem)
  exact hx n hn

private theorem hasDerivAt_u_sol {lam x₀ : ℝ} (d : IntervalBumpData lam x₀)
    (ξ : L²) {a b x : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Ioo a b)
    (hp : ∀ t ∈ Set.Icc a b, principalCoeff lam t ≠ 0) :
    HasDerivAt (u_sol lam ξ x₀ d.θ d.ψ)
      ((Phi lam ξ x - B_coeff lam ξ x₀ d.θ) / (principalCoeff lam x : ℂ)) x := by
  have hd1 := hasDerivAt_Psi ξ hx₀ hx hp
  have hd2 := (hasDerivAt_Pinv hx₀ hx hp).const_mul (B_coeff lam ξ x₀ d.θ)
  have hd := (hd1.sub hd2).add (hasDerivAt_const x (c_coeff lam ξ x₀ d.θ d.ψ))
  refine hd.congr_deriv ?_
  have hpx : (principalCoeff lam x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp x (Set.Ioo_subset_Icc_self hx))
  field_simp [hpx]
  ring

private theorem continuousOn_u_sol {lam x₀ : ℝ} (d : IntervalBumpData lam x₀)
    (ξ : L²) {a b : ℝ} (hx₀ : x₀ ∈ Set.Icc a b)
    (hp : ∀ t ∈ Set.Icc a b, principalCoeff lam t ≠ 0) :
    ContinuousOn (u_sol lam ξ x₀ d.θ d.ψ) (Set.Icc a b) :=
  ((continuousOn_Psi ξ hx₀ hp).sub
    (continuousOn_const.mul (continuousOn_Pinv hx₀ hp))).add continuousOn_const

/-! ## 4. Distributional flux continuity across `x = ±λ` -/

private theorem contDiffBump_flat_ibp {lam : ℝ} (ξ : deficiencyPlus (prolateWMin lam))
    {c rIn rOut a1 b1 a2 b2 : ℝ} (hrIn : 0 < rIn) (hrOut : rIn < rOut)
    (ha1 : c - rOut = a1) (hb1 : c - rIn = b1) (ha2 : c + rIn = a2) (hb2 : c + rOut = b2)
    {x₀1 x₀2 : ℝ} (d1 : IntervalBumpData lam x₀1) (d2 : IntervalBumpData lam x₀2)
    (hx₀1 : x₀1 ∈ Set.Icc a1 b1) (hx₀2 : x₀2 ∈ Set.Icc a2 b2)
    (hp1 : ∀ t ∈ Set.Icc a1 b1, principalCoeff lam t ≠ 0)
    (hp2 : ∀ t ∈ Set.Icc a2 b2, principalCoeff lam t ≠ 0)
    (hae1 : ((ξ.1 : L²) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a1 b1)] u_sol lam (ξ.1 : L²) x₀1 d1.θ d1.ψ)
    (hae2 : ((ξ.1 : L²) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a2 b2)] u_sol lam (ξ.1 : L²) x₀2 d2.θ d2.ψ) :
    B_coeff lam (ξ.1 : L²) x₀1 d1.θ = B_coeff lam (ξ.1 : L²) x₀2 d2.θ := by
  let fBump : ContDiffBump c := ⟨rIn, rOut, hrIn, hrOut⟩
  let f : ℝ → ℂ := fun x => (fBump x : ℂ)
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := Complex.ofRealCLM.contDiff.comp fBump.contDiff
  have hf_out : ∀ x, x ∉ Set.Ioo a1 b2 → f x = 0 := fun x hx => by
    have hzero : fBump x = 0 := fBump.zero_of_le_dist (by
      rw [Real.dist_eq]; dsimp [fBump]
      by_contra hlt; rw [not_le, abs_lt] at hlt
      exact hx ⟨by linarith [ha1], by linarith [hb2]⟩)
    simp [f, hzero]
  have hf_one : ∀ x ∈ Set.Icc b1 a2, f x = 1 := fun x hx => by
    have hone : fBump x = 1 := fBump.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; dsimp [fBump]
      constructor <;> linarith [hx.1, hx.2, hb1, ha2])
    simp [f, hone]
  have hf_fd_cont : Continuous (deriv f) := (contDiff_infty_iff_deriv.mp hf_cd).2.continuous
  have hf_deriv_mid : ∀ x ∈ Set.Ioo b1 a2, deriv f x = 0 := fun x hx => by
    have hev : f =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact hf_one y (Set.Ioo_subset_Icc_self hy)
    have hdz : deriv (fun _ : ℝ => (1 : ℂ)) x = 0 := deriv_const x 1
    rw [hev.deriv_eq, hdz]
  have hb1_deriv : deriv f b1 = 0 := by
    have ht : Tendsto (deriv f) (𝓝[>] b1) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        have hmem : Set.Ioo b1 a2 ∈ 𝓝[>] b1 := Ioo_mem_nhdsGT (by linarith)
        filter_upwards [hmem] with y hy
        exact (hf_deriv_mid y hy).symm)
    exact tendsto_nhds_unique (hf_fd_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ht
  have ha2_deriv : deriv f a2 = 0 := by
    have ht : Tendsto (deriv f) (𝓝[<] a2) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        have hmem : Set.Ioo b1 a2 ∈ 𝓝[<] a2 := Ioo_mem_nhdsLT (by linarith)
        filter_upwards [hmem] with y hy
        exact (hf_deriv_mid y hy).symm)
    exact tendsto_nhds_unique (hf_fd_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ht
  have bdy := compactlySupported_boundary_vals hf_cd hf_out
  have ha1b2 : a1 ≤ b2 := by linarith
  have hweak := weak_ibp_identity ξ ha1b2 hf_cd hf_out
  let g : ℝ → ℂ := fun x =>
    ((ξ.1 : L²) : ℝ → ℂ) x * deriv (fun y => (principalCoeff lam y : ℂ) * deriv f y) x +
      Phi lam (ξ.1 : L²) x * deriv f x
  have hg_zero_out : ∀ x, x ∉ Set.Icc a1 b2 → g x = 0 := fun x hx => by
    have hopen : (Set.Icc a1 b2)ᶜ ∈ 𝓝 x := isClosed_Icc.isOpen_compl.mem_nhds hx
    have hev : (fun y => (principalCoeff lam y : ℂ) * deriv f y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hopen] with y hy
      rw [compactlySupported_deriv_out hf_out hy, mul_zero]
    have hdz : deriv (fun _ : ℝ => (0 : ℂ)) x = 0 := deriv_const x 0
    simp [g, compactlySupported_deriv_out hf_out hx, hev.deriv_eq, hdz]
  have hg_zero_mid : ∀ x ∈ Set.Ioo b1 a2, g x = 0 := fun x hx => by
    have hopen := Ioo_mem_nhds hx.1 hx.2
    have hev : (fun y => (principalCoeff lam y : ℂ) * deriv f y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hopen] with y hy
      rw [hf_deriv_mid y hy, mul_zero]
    have hdz : deriv (fun _ : ℝ => (0 : ℂ)) x = 0 := deriv_const x 0
    simp [g, hf_deriv_mid x hx, hev.deriv_eq, hdz]
  -- Helper IBP on `[α, β]` where `p ≠ 0` and `deriv f α = 0`, `deriv f β = 0`
  have hibp_seg : ∀ {α β x₀} (hαβ : α < β) (d : IntervalBumpData lam x₀)
      (hx₀ : x₀ ∈ Set.Icc α β) (hp : ∀ t ∈ Set.Icc α β, principalCoeff lam t ≠ 0)
      (hae : ((ξ.1 : L²) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo α β)] u_sol lam (ξ.1 : L²) x₀ d.θ d.ψ)
      (hd_α : deriv f α = 0) (hd_β : deriv f β = 0),
      (∫ x in α..β, g x) = B_coeff lam (ξ.1 : L²) x₀ d.θ * (f β - f α) := by
    intro α β x₀ hαβ d hx₀ hp hae hd_α hd_β
    let u := u_sol lam (ξ.1 : L²) x₀ d.θ d.ψ
    have hcongr_ae : (∫ x in α..β, g x) =
        ∫ x in α..β, u x * deriv (fun y => (principalCoeff lam y : ℂ) * deriv f y) x +
          Phi lam (ξ.1 : L²) x * deriv f x := by
      rw [intervalIntegral.integral_of_le hαβ.le, intervalIntegral.integral_of_le hαβ.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae] with x hx hxoo
      simp [g, u, hx hxoo]
    rw [hcongr_ae]
    let H : ℝ → ℂ := fun t => u t * ((principalCoeff lam t : ℂ) * deriv f t)
    have hH_cont : ContinuousOn H (Set.Icc α β) :=
      (continuousOn_u_sol d (ξ.1 : L²) hx₀ hp).mul
        ((continuous_ofReal_principalCoeff lam).continuousOn.mul hf_fd_cont.continuousOn)
    have hp_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => (principalCoeff lam y : ℂ)) :=
      contDiff_ofReal_principalCoeff lam
    have hpf_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => (principalCoeff lam y : ℂ) * deriv f y) :=
      hp_cd.mul (contDiff_infty_iff_deriv.mp hf_cd).2
    have hpf_d_cont : Continuous (deriv (fun y : ℝ => (principalCoeff lam y : ℂ) * deriv f y)) :=
      (contDiff_infty_iff_deriv.mp hpf_cd).2.continuous
    have hint_all : IntervalIntegrable
        (fun x => u x * deriv (fun y => (principalCoeff lam y : ℂ) * deriv f y) x +
          (Phi lam (ξ.1 : L²) x - B_coeff lam (ξ.1 : L²) x₀ d.θ) * deriv f x) volume α β := by
      have hi1 : IntervalIntegrable _ volume α β :=
        ((continuousOn_u_sol d (ξ.1 : L²) hx₀ hp).mul hpf_d_cont.continuousOn).intervalIntegrable_of_Icc hαβ.le
      have hi2 : IntervalIntegrable
          (fun x => (Phi lam (ξ.1 : L²) x - B_coeff lam (ξ.1 : L²) x₀ d.θ) * deriv f x) volume α β :=
        (((Phi_continuous lam (ξ.1 : L²)).sub continuous_const).mul hf_fd_cont).continuousOn.intervalIntegrable_of_Icc hαβ.le
      exact hi1.add hi2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hαβ.le hH_cont
      (fun x hx => by
        have hd_u := hasDerivAt_u_sol d (ξ.1 : L²) hx₀ hx hp
        have hd_pf := (hpf_cd.differentiable (by norm_num) x).hasDerivAt
        have hd_mul := hd_u.mul hd_pf
        refine hd_mul.congr_deriv ?_
        have hpx : (principalCoeff lam x : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (hp x (Set.Ioo_subset_Icc_self hx))
        field_simp [hpx]
        ring)
      hint_all
    have hHα : H α = 0 := by simp [H, hd_α]
    have hHβ : H β = 0 := by simp [H, hd_β]
    rw [hHα, hHβ, sub_self] at hftc
    have hi_deriv : IntervalIntegrable (deriv f) volume α β :=
      hf_fd_cont.continuousOn.intervalIntegrable_of_Icc hαβ.le
    have hftc_f := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hαβ.le
      hf_cd.continuous.continuousOn
      (fun x _ => (hf_cd.differentiable (by norm_num) x).hasDerivAt)
      hi_deriv
    have hiA : IntervalIntegrable
        (fun x => u x * deriv (fun y => (principalCoeff lam y : ℂ) * deriv f y) x) volume α β :=
      ((continuousOn_u_sol d (ξ.1 : L²) hx₀ hp).mul hpf_d_cont.continuousOn).intervalIntegrable_of_Icc hαβ.le
    have hiB : IntervalIntegrable (fun x => Phi lam (ξ.1 : L²) x * deriv f x) volume α β :=
      ((Phi_continuous lam (ξ.1 : L²)).mul hf_fd_cont).continuousOn.intervalIntegrable_of_Icc hαβ.le
    have hiC : IntervalIntegrable (fun x => B_coeff lam (ξ.1 : L²) x₀ d.θ * deriv f x) volume α β :=
      (continuous_const.mul hf_fd_cont).continuousOn.intervalIntegrable_of_Icc hαβ.le
    have hcongr2 : (∫ x in α..β, u x * deriv (fun y => (principalCoeff lam y : ℂ) * deriv f y) x +
          (Phi lam (ξ.1 : L²) x - B_coeff lam (ξ.1 : L²) x₀ d.θ) * deriv f x) =
        (∫ x in α..β, u x * deriv (fun y => (principalCoeff lam y : ℂ) * deriv f y) x +
          Phi lam (ξ.1 : L²) x * deriv f x) -
          B_coeff lam (ξ.1 : L²) x₀ d.θ * ∫ x in α..β, deriv f x := by
      have heq_sub : (fun x => u x * deriv (fun y => (principalCoeff lam y : ℂ) * deriv f y) x +
          (Phi lam (ξ.1 : L²) x - B_coeff lam (ξ.1 : L²) x₀ d.θ) * deriv f x) =
          fun x => (u x * deriv (fun y => (principalCoeff lam y : ℂ) * deriv f y) x +
            Phi lam (ξ.1 : L²) x * deriv f x) - B_coeff lam (ξ.1 : L²) x₀ d.θ * deriv f x := funext fun x => by ring
      rw [heq_sub, intervalIntegral.integral_sub (hiA.add hiB) hiC, intervalIntegral.integral_const_mul]
    rw [hcongr2, hftc_f] at hftc
    linear_combination hftc
  have hg_total : (∫ x in a1..b2, g x) = 0 := by
    rw [intervalIntegral.integral_of_le ha1b2, ← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero hg_zero_out]
    exact hweak
  have hg_split : (∫ x in a1..b2, g x) =
      (∫ x in a1..b1, g x) + (∫ x in b1..a2, g x) + (∫ x in a2..b2, g x) := by
    have hg_all : Integrable g volume := by
      have hg_sub : g = (Set.Icc a1 b2).indicator g := by
        ext x; by_cases hx : x ∈ Set.Icc a1 b2 <;> simp [hx, hg_zero_out]
      have hw : IntegrableOn ((ξ.1 : L²) : ℝ → ℂ) (Set.Icc a1 b2) volume :=
        ((MeasureTheory.Lp.memLp (ξ.1 : L²)).locallyIntegrable one_le_two).integrableOn_isCompact isCompact_Icc
      have hp_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => (principalCoeff lam y : ℂ)) :=
        contDiff_ofReal_principalCoeff lam
      have hpf_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => (principalCoeff lam y : ℂ) * deriv f y) :=
        hp_cd.mul (contDiff_infty_iff_deriv.mp hf_cd).2
      rw [hg_sub, integrable_indicator_iff measurableSet_Icc]
      exact (hw.mul_continuousOn (contDiff_infty_iff_deriv.mp hpf_cd).2.continuous.continuousOn
        isCompact_Icc).add
        (((Phi_continuous lam (ξ.1 : L²)).mul hf_fd_cont).continuousOn.integrableOn_compact isCompact_Icc)
    have hg1 : IntervalIntegrable g volume a1 b1 := hg_all.intervalIntegrable
    have hg2 : IntervalIntegrable g volume b1 a2 := hg_all.intervalIntegrable
    have hg3 : IntervalIntegrable g volume a2 b2 := hg_all.intervalIntegrable
    have h12 := intervalIntegral.integral_add_adjacent_intervals hg1 hg2
    have h123 := intervalIntegral.integral_add_adjacent_intervals (hg1.trans hg2) hg3
    linear_combination -h12 - h123
  have hmid_zero : (∫ x in b1..a2, g x) = 0 := by
    have hb1a2 : b1 ≤ a2 := by linarith
    rw [intervalIntegral.integral_of_le hb1a2, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => hg_zero_mid x hx
  have hseg1 := hibp_seg (by linarith : a1 < b1) d1 hx₀1 hp1 hae1 bdy.2.2.1 hb1_deriv
  have hseg2 := hibp_seg (by linarith : a2 < b2) d2 hx₀2 hp2 hae2 ha2_deriv bdy.2.2.2
  have hf_val1 : f b1 - f a1 = 1 := by
    rw [hf_one b1 ⟨le_rfl, by linarith⟩, bdy.1, sub_zero]
  have hf_val2 : f b2 - f a2 = -1 := by
    rw [bdy.2.1, hf_one a2 ⟨by linarith, le_rfl⟩, zero_sub]
  rw [hf_val1, mul_one] at hseg1
  rw [hf_val2, mul_neg_one] at hseg2
  rw [hg_total, hmid_zero, add_zero, hseg1, hseg2] at hg_split
  linear_combination -hg_split

private theorem flux_continuity_right {lam : ℝ} (hl : 0 < lam)
    (dMid : IntervalBumpData lam 0) (dRight : IntervalBumpData lam (2 * lam))
    (hMid_r0 : dMid.r0 = lam / 4) (hRight_r0 : dRight.r0 = lam / 2)
    (ξ : deficiencyPlus (prolateWMin lam)) :
    B_coeff lam (ξ.1 : L²) 0 dMid.θ = B_coeff lam (ξ.1 : L²) (2 * lam) dRight.θ := by
  have haeMid := region_mid_ae_eq hl dMid hMid_r0 ξ
  have haeRight := region_right_ae_eq hl dRight hRight_r0 ξ
  have hae1 : ((ξ.1 : L²) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-lam / 2) (lam / 2))]
      u_sol lam (ξ.1 : L²) 0 dMid.θ dMid.ψ :=
    ae_restrict_of_ae_restrict_of_subset
      (show Set.Ioo (-lam / 2) (lam / 2) ⊆ Set.Ioo (-lam) lam from
        fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) haeMid
  have hae2 : ((ξ.1 : L²) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (3 * lam / 2) (5 * lam / 2))]
      u_sol lam (ξ.1 : L²) (2 * lam) dRight.θ dRight.ψ :=
    ae_restrict_of_ae_restrict_of_subset
      (show Set.Ioo (3 * lam / 2) (5 * lam / 2) ⊆ Set.Ioi lam from
        fun _ hx => by rw [Set.mem_Ioi]; linarith [hx.1]) haeRight
  exact contDiffBump_flat_ibp ξ (c := lam) (rIn := lam / 2) (rOut := 3 * lam / 2)
    (a1 := -lam / 2) (b1 := lam / 2) (a2 := 3 * lam / 2) (b2 := 5 * lam / 2)
    (by positivity) (by linarith) (by ring) (by ring) (by ring) (by ring) dMid dRight
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (fun t ht => principalCoeff_ne_zero_of_lt ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun t ht => principalCoeff_ne_zero_of_lt ⟨by linarith [ht.1], by linarith [ht.1]⟩)
    hae1 hae2

private theorem flux_continuity_left {lam : ℝ} (hl : 0 < lam)
    (dLeft : IntervalBumpData lam (-(2 * lam))) (dMid : IntervalBumpData lam 0)
    (hLeft_r0 : dLeft.r0 = lam / 2) (hMid_r0 : dMid.r0 = lam / 4)
    (ξ : deficiencyPlus (prolateWMin lam)) :
    B_coeff lam (ξ.1 : L²) (-(2 * lam)) dLeft.θ = B_coeff lam (ξ.1 : L²) 0 dMid.θ := by
  have haeLeft := region_left_ae_eq hl dLeft hLeft_r0 ξ
  have haeMid := region_mid_ae_eq hl dMid hMid_r0 ξ
  have hae1 : ((ξ.1 : L²) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-(5 * lam / 2)) (-(3 * lam / 2)))]
      u_sol lam (ξ.1 : L²) (-(2 * lam)) dLeft.θ dLeft.ψ :=
    ae_restrict_of_ae_restrict_of_subset
      (show Set.Ioo (-(5 * lam / 2)) (-(3 * lam / 2)) ⊆ Set.Iio (-lam) from
        fun _ hx => by rw [Set.mem_Iio]; linarith [hx.2]) haeLeft
  have hae2 : ((ξ.1 : L²) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-lam / 2) (lam / 2))]
      u_sol lam (ξ.1 : L²) 0 dMid.θ dMid.ψ :=
    ae_restrict_of_ae_restrict_of_subset
      (show Set.Ioo (-lam / 2) (lam / 2) ⊆ Set.Ioo (-lam) lam from
        fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) haeMid
  exact contDiffBump_flat_ibp ξ (c := -lam) (rIn := lam / 2) (rOut := 3 * lam / 2)
    (a1 := -(5 * lam / 2)) (b1 := -(3 * lam / 2)) (a2 := -lam / 2) (b2 := lam / 2)
    (by positivity) (by linarith) (by ring) (by ring) (by ring) (by ring) dLeft dMid
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (fun t ht => principalCoeff_ne_zero_of_lt ⟨by linarith [ht.2], by linarith [ht.2]⟩)
    (fun t ht => principalCoeff_ne_zero_of_lt ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    hae1 hae2

/-! ## 5. Linear ODE uniqueness, regular endpoint contraction, and `dim ≤ 4` -/

private theorem Phi_hasDerivAt_of_ae_eq {lam : ℝ} (ξ : L²) {a b x : ℝ}
    (hx : x ∈ Set.Ioo a b) {u : ℝ → ℂ} (hu_cont : ContinuousOn u (Set.Icc a b))
    (hae : (ξ : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)] u) :
    HasDerivAt (Phi lam ξ) (potentialSubI lam x * u x) x := by
  let v : ℝ → ℂ := fun t => Phi lam ξ a + ∫ s in a..t, potentialSubI lam s * u s
  have hv_eq : ∀ t ∈ Set.Ioo a b, v t = Phi lam ξ t := by
    intro t ht
    dsimp [v]
    have hcongr : (∫ s in a..t, potentialSubI lam s * (ξ : ℝ → ℂ) s) =
        ∫ s in a..t, potentialSubI lam s * u s := by
      rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae] with s hs hsoo
      have hsub : s ∈ Set.Ioo a b := ⟨hsoo.1, hsoo.2.trans_le ht.2.le⟩
      rw [hs hsub]
    rw [← hcongr, ← Phi_sub]
    ring
  have hv_deriv : HasDerivAt v (potentialSubI lam x * u x) x := by
    have hcont : ContinuousOn (fun s => potentialSubI lam s * u s) (Set.Icc a b) :=
      (continuous_potentialSubI lam).continuousOn.mul hu_cont
    have hint1 : IntervalIntegrable (fun s => potentialSubI lam s * u s) volume a x :=
      (hcont.mono (Set.Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le
    have hca : ContinuousAt (fun s => potentialSubI lam s * u s) x :=
      (hcont x (Set.Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hsm : StronglyMeasurableAtFilter (fun s => potentialSubI lam s * u s) (𝓝 x) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hcont.mono Set.Ioo_subset_Icc_self) x hx
    exact (intervalIntegral.integral_hasDerivAt_right hint1 hsm hca).const_add _
  exact hv_deriv.congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact (hv_eq t ht).symm)

private theorem linear_ode_zero_on_Ioo {lam a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo a b) (hp : ∀ t ∈ Set.Icc a b, principalCoeff lam t ≠ 0)
    {u v : ℝ → ℂ}
    (hdu : ∀ t ∈ Set.Ioo a b, HasDerivAt u (v t / (principalCoeff lam t : ℂ)) t)
    (hdv : ∀ t ∈ Set.Ioo a b, HasDerivAt v (potentialSubI lam t * u t) t)
    (hu₀ : u t₀ = 0) (hv₀ : v t₀ = 0) :
    ∀ t ∈ Set.Ioo a b, u t = 0 ∧ v t = 0 := by
  have hp_inv_cont : ContinuousOn (fun t => ((principalCoeff lam t : ℂ))⁻¹) (Set.Icc a b) :=
    ContinuousOn.inv₀ (continuous_ofReal_principalCoeff lam).continuousOn
      (fun t ht => Complex.ofReal_ne_zero.mpr (hp t ht))
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc : IsCompact (Set.Icc a b)).exists_bound_of_continuousOn hp_inv_cont
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc : IsCompact (Set.Icc a b)).exists_bound_of_continuousOn
    (continuous_potentialSubI lam).continuousOn
  let K_real : ℝ := max 0 (max M₁ M₂)
  let K : ℝ≥0 := ⟨K_real, by dsimp [K_real]; positivity⟩
  have hK1 : ∀ t ∈ Set.Icc a b, ‖((principalCoeff lam t : ℂ))⁻¹‖ ≤ (K : ℝ) := fun t ht =>
    le_trans (hM₁ t ht) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hK2 : ∀ t ∈ Set.Icc a b, ‖potentialSubI lam t‖ ≤ (K : ℝ) := fun t ht =>
    le_trans (hM₂ t ht) (le_trans (le_max_right _ _) (le_max_right _ _))
  let F : ℝ → ℂ × ℂ → ℂ × ℂ := fun t p => (p.2 / (principalCoeff lam t : ℂ), potentialSubI lam t * p.1)
  have hLip : ∀ t ∈ Set.Icc a b, LipschitzOnWith K (F t) Set.univ := by
    intro t ht p _ q _
    have h1 : ‖p.2 / (principalCoeff lam t : ℂ) - q.2 / (principalCoeff lam t : ℂ)‖ ≤
        (K : ℝ) * max ‖p.1 - q.1‖ ‖p.2 - q.2‖ := by
      have heq : p.2 / (principalCoeff lam t : ℂ) - q.2 / (principalCoeff lam t : ℂ) =
          ((principalCoeff lam t : ℂ))⁻¹ * (p.2 - q.2) := by ring
      rw [heq, norm_mul]
      calc ‖((principalCoeff lam t : ℂ))⁻¹‖ * ‖p.2 - q.2‖
          ≤ (K : ℝ) * ‖p.2 - q.2‖ := mul_le_mul_of_nonneg_right (hK1 t ht) (norm_nonneg _)
        _ ≤ (K : ℝ) * max ‖p.1 - q.1‖ ‖p.2 - q.2‖ :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) K.coe_nonneg
    have h2 : ‖potentialSubI lam t * p.1 - potentialSubI lam t * q.1‖ ≤
        (K : ℝ) * max ‖p.1 - q.1‖ ‖p.2 - q.2‖ := by
      have heq : potentialSubI lam t * p.1 - potentialSubI lam t * q.1 =
          potentialSubI lam t * (p.1 - q.1) := by ring
      rw [heq, norm_mul]
      calc ‖potentialSubI lam t‖ * ‖p.1 - q.1‖
          ≤ (K : ℝ) * ‖p.1 - q.1‖ := mul_le_mul_of_nonneg_right (hK2 t ht) (norm_nonneg _)
        _ ≤ (K : ℝ) * max ‖p.1 - q.1‖ ‖p.2 - q.2‖ :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) K.coe_nonneg
    have hdist : dist (F t p) (F t q) ≤ (K : ℝ) * dist p q := by
      rw [Prod.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm]
      exact max_le h1 h2
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hdist
  let z : ℝ → ℂ × ℂ := fun t => (u t, v t)
  let z₀ : ℝ → ℂ × ℂ := fun _ => (0, 0)
  have hz_eq := ODE_solution_unique_of_mem_Ioo (f := z) (g := z₀)
    (fun t ht => hLip t (Set.Ioo_subset_Icc_self ht))
    ht₀
    (fun t ht => ⟨(hdu t ht).prodMk (hdv t ht), Set.mem_univ _⟩)
    (fun t _ => ⟨(hasDerivAt_const t (0 : ℂ × ℂ)).congr_deriv (by ext <;> simp [F, z₀]), Set.mem_univ _⟩)
    (show z t₀ = z₀ t₀ by ext <;> simp [z, z₀, hu₀, hv₀])
  intro t ht
  exact Prod.ext_iff.mp (hz_eq ht)

private theorem mid_zero_of_ker {lam : ℝ} (hl : 0 < lam)
    (dMid : IntervalBumpData lam 0) (hdMid : dMid.r0 = lam / 4)
    (ξ : deficiencyPlus (prolateWMin lam))
    (hc : c_coeff lam (ξ.1 : L²) 0 dMid.θ dMid.ψ = 0)
    (hB : B_coeff lam (ξ.1 : L²) 0 dMid.θ = 0) :
    (∀ t ∈ Set.Ioo (-lam) lam, u_sol lam (ξ.1 : L²) 0 dMid.θ dMid.ψ t = 0 ∧ Phi lam (ξ.1 : L²) t = 0) ∧
      Phi lam (ξ.1 : L²) (-lam) = 0 ∧ Phi lam (ξ.1 : L²) lam = 0 := by
  have haeMid := region_mid_ae_eq hl dMid hdMid ξ
  let u := u_sol lam (ξ.1 : L²) 0 dMid.θ dMid.ψ
  have hu0 : u 0 = 0 := by
    simp [u, u_sol, Psi, Pinv, intervalIntegral.integral_same, hB, hc]
  have hv0 : Phi lam (ξ.1 : L²) 0 - B_coeff lam (ξ.1 : L²) 0 dMid.θ = 0 := by
    rw [Phi_zero, hB, sub_zero]
  have hmain : ∀ t ∈ Set.Ioo (-lam) lam, u t = 0 ∧ Phi lam (ξ.1 : L²) t = 0 := by
    intro t ht
    let a' : ℝ := (-lam + min 0 t) / 2
    let b' : ℝ := (max 0 t + lam) / 2
    have ha'_gt : -lam < a' := by dsimp [a']; linarith [lt_min (neg_lt_zero.mpr hl) ht.1]
    have hb'_lt : b' < lam := by dsimp [b']; linarith [max_lt hl ht.2]
    have ha'0 : a' < 0 := by dsimp [a']; linarith [lt_min (neg_lt_zero.mpr hl) ht.1, min_le_left 0 t]
    have hb'0 : 0 < b' := by dsimp [b']; linarith [max_lt hl ht.2, le_max_left 0 t]
    have ha't : a' < t := by dsimp [a']; linarith [lt_min (neg_lt_zero.mpr hl) ht.1, min_le_right 0 t]
    have htb' : t < b' := by dsimp [b']; linarith [max_lt hl ht.2, le_max_right 0 t]
    have hp' : ∀ s ∈ Set.Icc a' b', principalCoeff lam s ≠ 0 := fun s hs =>
      principalCoeff_ne_zero_of_lt ⟨(lt_of_le_of_lt hs.2 hb'_lt).ne, (lt_of_lt_of_le ha'_gt hs.1).ne'⟩
    have hae' : ((ξ.1 : L²) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a' b')] u :=
      ae_restrict_of_ae_restrict_of_subset
        (show Set.Ioo a' b' ⊆ Set.Ioo (-lam) lam from
          fun s hs => ⟨lt_trans ha'_gt hs.1, lt_trans hs.2 hb'_lt⟩) haeMid
    have hx₀ : (0 : ℝ) ∈ Set.Icc a' b' := ⟨ha'0.le, hb'0.le⟩
    have hu_cont : ContinuousOn u (Set.Icc a' b') := continuousOn_u_sol dMid (ξ.1 : L²) hx₀ hp'
    have hode := linear_ode_zero_on_Ioo (a := a') (b := b') (t₀ := 0) ⟨ha'0, hb'0⟩ hp'
      (fun s hs => hasDerivAt_u_sol dMid (ξ.1 : L²) hx₀ hs hp')
      (fun s hs => by
        simpa [hB] using Phi_hasDerivAt_of_ae_eq (ξ.1 : L²) hs hu_cont hae')
      hu0 hv0 t ⟨ha't, htb'⟩
    simpa [hB] using hode
  refine ⟨hmain, ?_, ?_⟩
  · have htend_l : Tendsto (Phi lam (ξ.1 : L²)) (𝓝[>] (-lam)) (𝓝 (Phi lam (ξ.1 : L²) (-lam))) :=
      (Phi_continuous lam (ξ.1 : L²)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hzero_l : Tendsto (Phi lam (ξ.1 : L²)) (𝓝[>] (-lam)) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [Ioo_mem_nhdsGT (by linarith : -lam < lam)] with s hs
        exact (hmain s hs).2.symm)
    exact tendsto_nhds_unique htend_l hzero_l
  · have htend_r : Tendsto (Phi lam (ξ.1 : L²)) (𝓝[<] lam) (𝓝 (Phi lam (ξ.1 : L²) lam)) :=
      (Phi_continuous lam (ξ.1 : L²)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hzero_r : Tendsto (Phi lam (ξ.1 : L²)) (𝓝[<] lam) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [Ioo_mem_nhdsLT (by linarith : -lam < lam)] with s hs
        exact (hmain s hs).2.symm)
    exact tendsto_nhds_unique htend_r hzero_r

private theorem cauchy_schwarz_sub_sqrt (u : ℝ → ℂ) (a b : ℝ) (hab : a ≤ b)
    (hu2 : IntervalIntegrable (fun t => ‖u t‖ ^ 2) volume a b)
    (hu1 : IntervalIntegrable (fun t => ‖u t‖) volume a b) :
    ∀ t ∈ Set.Ioc a b,
      (∫ s in a..t, ‖u s‖) ≤
        Real.sqrt ((∫ s in a..b, ‖u s‖ ^ 2) + 1) * Real.sqrt (t - a) := by
  intro t ht
  let E : ℝ := ∫ s in a..b, ‖u s‖ ^ 2
  have hE0 : 0 ≤ E := intervalIntegral.integral_nonneg hab fun s _ => sq_nonneg _
  have hpos_r : 0 < (E + 1) / (t - a) := div_pos (by linarith) (sub_pos.mpr ht.1)
  let r : ℝ := Real.sqrt ((E + 1) / (t - a))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos_r
  have hr_sq : r ^ 2 * (t - a) = E + 1 := by
    dsimp [r]
    rw [Real.sq_sqrt hpos_r.le, div_mul_cancel₀ _ (sub_pos.mpr ht.1).ne']
  have hpt : ∀ s : ℝ, 2 * r * ‖u s‖ ≤ r ^ 2 + ‖u s‖ ^ 2 := fun s => two_mul_le_add_sq r ‖u s‖
  have hint1 : IntervalIntegrable (fun s => 2 * r * ‖u s‖) volume a t :=
    (hu1.mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ⟨ht.1.le, ht.2⟩))).const_mul (2 * r)
  have hint2 : IntervalIntegrable (fun s => r ^ 2 + ‖u s‖ ^ 2) volume a t :=
    intervalIntegrable_const.add (hu2.mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ⟨ht.1.le, ht.2⟩)))
  have hmono := intervalIntegral.integral_mono ht.1.le hint1 hint2 (fun s => hpt s)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
    (hu2.mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ⟨ht.1.le, ht.2⟩))), intervalIntegral.integral_const,
    smul_eq_mul, mul_comm (t - a), hr_sq] at hmono
  have hEt : (∫ s in a..t, ‖u s‖ ^ 2) ≤ E :=
    intervalIntegral.integral_mono_interval le_rfl ht.1.le ht.2
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hu2
  have h2 : 2 * r * (∫ s in a..t, ‖u s‖) ≤ 2 * (E + 1) := by linarith
  have hle : (∫ s in a..t, ‖u s‖) ≤ (E + 1) / r := by
    rw [le_div_iff₀ hr_pos]; linarith
  have hsqrt_eq : (E + 1) / r = Real.sqrt (E + 1) * Real.sqrt (t - a) := by
    dsimp [r]
    rw [Real.sqrt_div (by linarith), div_div_eq_mul_div, div_eq_iff (Real.sqrt_ne_zero'.mpr (by linarith))]
    calc (E + 1) * Real.sqrt (t - a) = (Real.sqrt (E + 1) ^ 2) * Real.sqrt (t - a) := by
            rw [Real.sq_sqrt (by linarith)]
      _ = Real.sqrt (E + 1) * Real.sqrt (t - a) * Real.sqrt (E + 1) := by ring
  rw [← hsqrt_eq]
  exact hle

private theorem integrableOn_Phi_div_right {lam : ℝ} (hl : 0 < lam) (ξ : L²)
    (hPhi : Phi lam ξ lam = 0) :
    IntervalIntegrable (fun t => Phi lam ξ t / (principalCoeff lam t : ℂ)) volume lam (lam + 1) := by
  obtain ⟨M_V, hMV⟩ := (isCompact_Icc : IsCompact (Set.Icc lam (lam + 1))).exists_bound_of_continuousOn
    (continuous_potentialSubI lam).continuousOn
  have hM0 : 0 ≤ M_V := le_trans (norm_nonneg _) (hMV lam ⟨le_rfl, by linarith⟩)
  have hu2 : IntervalIntegrable (fun t => ‖(ξ : ℝ → ℂ) t‖ ^ 2) volume lam (lam + 1) := by
    have h2 : Integrable (fun t => ‖(ξ : ℝ → ℂ) t‖ ^ 2) volume :=
      (MeasureTheory.Lp.memLp ξ).integrable_norm_pow (by norm_num)
    exact h2.intervalIntegrable
  have hu1 : IntervalIntegrable (fun t => ‖(ξ : ℝ → ℂ) t‖) volume lam (lam + 1) :=
    (intervalIntegrable_L2 ξ lam (lam + 1)).norm
  have hcs := cauchy_schwarz_sub_sqrt (ξ : ℝ → ℂ) lam (lam + 1) (by linarith) hu2 hu1
  let C : ℝ := M_V * Real.sqrt ((∫ s in lam..(lam + 1), ‖(ξ : ℝ → ℂ) s‖ ^ 2) + 1) / (2 * lam)
  have hrpow : IntervalIntegrable (fun t : ℝ => C * (t - lam) ^ (-(1 / 2 : ℝ))) volume lam (lam + 1) := by
    have hr := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 / 2 : ℝ)) (by norm_num)
    have hcomp := (hr.comp_sub_right lam).const_mul C
    rw [zero_add, add_comm 1 lam] at hcomp
    exact hcomp
  refine IntervalIntegrable.mono_fun' hrpow ?_ ?_
  · have hm_num : AEStronglyMeasurable (Phi lam ξ) (volume.restrict (Set.uIoc lam (lam + 1))) :=
      (Phi_continuous lam ξ).aestronglyMeasurable
    have hm_inv : AEStronglyMeasurable (fun t : ℝ => ((principalCoeff lam t : ℂ))⁻¹)
        (volume.restrict (Set.uIoc lam (lam + 1))) :=
      (Measurable.inv (Complex.continuous_ofReal.comp (by unfold principalCoeff; fun_prop)).measurable).aestronglyMeasurable
    exact (hm_num.mul hm_inv).congr (Filter.Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm)
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le (by linarith : lam ≤ lam + 1)] at ht
    have hPhi_bd : ‖Phi lam ξ t‖ ≤ M_V * (∫ s in lam..t, ‖(ξ : ℝ → ℂ) s‖) := by
      have hsub : Phi lam ξ t = ∫ s in lam..t, potentialSubI lam s * (ξ : ℝ → ℂ) s := by
        rw [← Phi_sub, hPhi, sub_zero]
      rw [hsub]
      calc ‖∫ s in lam..t, potentialSubI lam s * (ξ : ℝ → ℂ) s‖
          ≤ ∫ s in lam..t, ‖potentialSubI lam s * (ξ : ℝ → ℂ) s‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht.1.le
        _ ≤ ∫ s in lam..t, M_V * ‖(ξ : ℝ → ℂ) s‖ := by
            refine intervalIntegral.integral_mono_on ht.1.le
              ((intervalIntegrable_potentialSubI_mul lam ξ lam t).norm)
              ((hu1.mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ⟨ht.1.le, ht.2⟩))).const_mul M_V) fun s hs => ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hMV s ⟨hs.1, hs.2.trans ht.2⟩) (norm_nonneg _)
        _ = M_V * ∫ s in lam..t, ‖(ξ : ℝ → ℂ) s‖ := intervalIntegral.integral_const_mul _ _
    have hp_lb : 2 * lam * (t - lam) ≤ ‖(principalCoeff lam t : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, principalCoeff]
      have hfac : |lam ^ 2 - t ^ 2| = (t - lam) * (t + lam) := by
        rw [show lam ^ 2 - t ^ 2 = -((t - lam) * (t + lam)) by ring, abs_neg,
          abs_of_pos (mul_pos (sub_pos.mpr ht.1) (by linarith [ht.1]))]
      rw [hfac]
      nlinarith [ht.1]
    have hsqrt_inv : Real.sqrt (t - lam) / (t - lam) = (t - lam) ^ (-(1 / 2 : ℝ)) := by
      have hp : 0 < t - lam := sub_pos.mpr ht.1
      rw [Real.sqrt_eq_rpow]
      nth_rw 2 [← Real.rpow_one (t - lam)]
      rw [← Real.rpow_sub hp]
      norm_num
    rw [norm_div]
    calc ‖Phi lam ξ t‖ / ‖(principalCoeff lam t : ℂ)‖
        ≤ (M_V * (Real.sqrt ((∫ s in lam..(lam + 1), ‖(ξ : ℝ → ℂ) s‖ ^ 2) + 1) * Real.sqrt (t - lam))) /
            (2 * lam * (t - lam)) := by
          refine div_le_div₀ (by positivity) (hPhi_bd.trans (mul_le_mul_of_nonneg_left (hcs t ht) hM0))
            (mul_pos (mul_pos (by norm_num) hl) (sub_pos.mpr ht.1)) hp_lb
      _ = C * (t - lam) ^ (-(1 / 2 : ℝ)) := by
          dsimp [C]; rw [← hsqrt_inv]
          have htl : t - lam ≠ 0 := (sub_pos.mpr ht.1).ne'
          field_simp [hl.ne', htl]

private theorem integrableOn_Phi_div_left {lam : ℝ} (hl : 0 < lam) (ξ : L²)
    (hPhi : Phi lam ξ (-lam) = 0) :
    IntervalIntegrable (fun t => Phi lam ξ t / (principalCoeff lam t : ℂ)) volume (-lam - 1) (-lam) := by
  obtain ⟨M_V, hMV⟩ := (isCompact_Icc : IsCompact (Set.Icc (-lam - 1) (-lam))).exists_bound_of_continuousOn
    (continuous_potentialSubI lam).continuousOn
  have hM0 : 0 ≤ M_V := le_trans (norm_nonneg _) (hMV (-lam) ⟨by linarith, le_rfl⟩)
  have hu2 : IntervalIntegrable (fun t => ‖(ξ : ℝ → ℂ) t‖ ^ 2) volume (-lam - 1) (-lam) :=
    ((MeasureTheory.Lp.memLp ξ).integrable_norm_pow (by norm_num)).intervalIntegrable
  have hu1 : IntervalIntegrable (fun t => ‖(ξ : ℝ → ℂ) t‖) volume (-lam - 1) (-lam) :=
    (intervalIntegrable_L2 ξ _ _).norm
  let C : ℝ := M_V * Real.sqrt ((∫ s in (-lam - 1)..(-lam), ‖(ξ : ℝ → ℂ) s‖ ^ 2) + 1) / (2 * lam)
  have hrpow : IntervalIntegrable (fun t : ℝ => C * (-lam - t) ^ (-(1 / 2 : ℝ))) volume (-lam - 1) (-lam) := by
    have hr := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 / 2 : ℝ)) (by norm_num)
    have hcomp := (hr.comp_sub_left (-lam)).symm.const_mul C
    rw [sub_zero] at hcomp
    exact hcomp
  refine IntervalIntegrable.mono_fun' hrpow ?_ ?_
  · have hm_num : AEStronglyMeasurable (Phi lam ξ) (volume.restrict (Set.uIoc (-lam - 1) (-lam))) :=
      (Phi_continuous lam ξ).aestronglyMeasurable
    have hm_inv : AEStronglyMeasurable (fun t : ℝ => ((principalCoeff lam t : ℂ))⁻¹)
        (volume.restrict (Set.uIoc (-lam - 1) (-lam))) :=
      (Measurable.inv (Complex.continuous_ofReal.comp (by unfold principalCoeff; fun_prop)).measurable).aestronglyMeasurable
    exact (hm_num.mul hm_inv).congr (Filter.Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm)
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le (by linarith : -lam - 1 ≤ -lam)] at ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt_neg_lam
    · simp [hPhi]
    have hrev_u2 : IntervalIntegrable (fun s => ‖(ξ : ℝ → ℂ) (-s)‖ ^ 2) volume lam (lam + 1) := by
      rw [show lam + 1 = -(-lam - 1) by ring]
      nth_rw 1 [show lam = -(-lam) by ring]
      exact (IntervalIntegrable.iff_comp_neg (f := fun t => ‖(ξ : ℝ → ℂ) t‖ ^ 2)).mp hu2.symm
    have hrev_u1 : IntervalIntegrable (fun s => ‖(ξ : ℝ → ℂ) (-s)‖) volume lam (lam + 1) := by
      rw [show lam + 1 = -(-lam - 1) by ring]
      nth_rw 1 [show lam = -(-lam) by ring]
      exact (IntervalIntegrable.iff_comp_neg (f := fun t => ‖(ξ : ℝ → ℂ) t‖)).mp hu1.symm
    have hcs_r := cauchy_schwarz_sub_sqrt (fun s => (ξ : ℝ → ℂ) (-s)) lam (lam + 1) (by linarith)
      hrev_u2 hrev_u1 (-t) ⟨by linarith [hlt_neg_lam], by linarith [ht.1]⟩
    have hE_eq : (∫ s in lam..(lam + 1), ‖(ξ : ℝ → ℂ) (-s)‖ ^ 2) =
        ∫ s in (-lam - 1)..(-lam), ‖(ξ : ℝ → ℂ) s‖ ^ 2 := by
      simpa [show -(lam + 1) = -lam - 1 by ring] using
        intervalIntegral.integral_comp_neg (fun s => ‖(ξ : ℝ → ℂ) s‖ ^ 2) (a := lam) (b := lam + 1)
    have ht_int_eq : (∫ s in t..(-lam), ‖(ξ : ℝ → ℂ) s‖) =
        ∫ s in lam..(-t), ‖(ξ : ℝ → ℂ) (-s)‖ := by
      simpa [neg_neg] using
        (intervalIntegral.integral_comp_neg (fun s => ‖(ξ : ℝ → ℂ) s‖) (a := lam) (b := -t)).symm
    have hPhi_bd : ‖Phi lam ξ t‖ ≤ M_V * (∫ s in t..(-lam), ‖(ξ : ℝ → ℂ) s‖) := by
      have hsub : Phi lam ξ t = -∫ s in t..(-lam), potentialSubI lam s * (ξ : ℝ → ℂ) s := by
        have hp := Phi_sub lam ξ t (-lam)
        rw [hPhi, zero_sub] at hp
        calc Phi lam ξ t = -(-Phi lam ξ t) := (neg_neg _).symm
          _ = -∫ s in t..(-lam), potentialSubI lam s * (ξ : ℝ → ℂ) s := congrArg Neg.neg hp
      rw [hsub, norm_neg]
      calc ‖∫ s in t..(-lam), potentialSubI lam s * (ξ : ℝ → ℂ) s‖
          ≤ ∫ s in t..(-lam), ‖potentialSubI lam s * (ξ : ℝ → ℂ) s‖ :=
            intervalIntegral.norm_integral_le_integral_norm hlt_neg_lam.le
        _ ≤ ∫ s in t..(-lam), M_V * ‖(ξ : ℝ → ℂ) s‖ := by
            refine intervalIntegral.integral_mono_on hlt_neg_lam.le
              ((intervalIntegrable_potentialSubI_mul lam ξ t (-lam)).norm)
              ((hu1.mono_set (Set.uIcc_subset_uIcc_right (Set.Icc_subset_uIcc ⟨ht.1.le, hlt_neg_lam.le⟩))).const_mul M_V) fun s hs => ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hMV s ⟨ht.1.le.trans hs.1, hs.2⟩) (norm_nonneg _)
        _ = M_V * ∫ s in t..(-lam), ‖(ξ : ℝ → ℂ) s‖ := intervalIntegral.integral_const_mul _ _
    have hp_lb : 2 * lam * (-lam - t) ≤ ‖(principalCoeff lam t : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, principalCoeff]
      have hfac : |lam ^ 2 - t ^ 2| = (-lam - t) * (lam - t) := by
        rw [show lam ^ 2 - t ^ 2 = -((-lam - t) * (lam - t)) by ring, abs_neg,
          abs_of_pos (mul_pos (by linarith [hlt_neg_lam]) (by linarith [hlt_neg_lam]))]
      rw [hfac]
      nlinarith [hlt_neg_lam]
    have hsqrt_inv : Real.sqrt (-lam - t) / (-lam - t) = (-lam - t) ^ (-(1 / 2 : ℝ)) := by
      have hp : 0 < -lam - t := by linarith [hlt_neg_lam]
      rw [Real.sqrt_eq_rpow]
      nth_rw 2 [← Real.rpow_one (-lam - t)]
      rw [← Real.rpow_sub hp]
      norm_num
    rw [norm_div]
    have hcs_bd : (∫ s in t..(-lam), ‖(ξ : ℝ → ℂ) s‖) ≤
        Real.sqrt ((∫ s in (-lam - 1)..(-lam), ‖(ξ : ℝ → ℂ) s‖ ^ 2) + 1) * Real.sqrt (-lam - t) := by
      rw [ht_int_eq, ← hE_eq]
      simpa [show -t - lam = -lam - t by ring] using hcs_r
    calc ‖Phi lam ξ t‖ / ‖(principalCoeff lam t : ℂ)‖
        ≤ (M_V * (Real.sqrt ((∫ s in (-lam - 1)..(-lam), ‖(ξ : ℝ → ℂ) s‖ ^ 2) + 1) *
              Real.sqrt (-lam - t))) / (2 * lam * (-lam - t)) := by
          refine div_le_div₀ (by positivity) (hPhi_bd.trans (mul_le_mul_of_nonneg_left hcs_bd hM0))
            (mul_pos (mul_pos (by norm_num) hl) (by linarith [hlt_neg_lam])) hp_lb
      _ = C * (-lam - t) ^ (-(1 / 2 : ℝ)) := by
          dsimp [C]; rw [← hsqrt_inv]
          have hnt : -lam - t ≠ 0 := by linarith [hlt_neg_lam]
          field_simp [hl.ne', hnt]

private theorem right_zero_of_limit {lam : ℝ} (hl : 0 < lam)
    (dRight : IntervalBumpData lam (2 * lam)) (hdRight : dRight.r0 = lam / 2)
    (ξ : deficiencyPlus (prolateWMin lam))
    (hB : B_coeff lam (ξ.1 : L²) (2 * lam) dRight.θ = 0)
    (hPhi : Phi lam (ξ.1 : L²) lam = 0)
    (hL : u_sol lam (ξ.1 : L²) (2 * lam) dRight.θ dRight.ψ (lam + 1) -
        ∫ s in lam..(lam + 1), Phi lam (ξ.1 : L²) s / (principalCoeff lam s : ℂ) = 0) :
    ∀ t ∈ Set.Ioi lam, u_sol lam (ξ.1 : L²) (2 * lam) dRight.θ dRight.ψ t = 0 := by
  have hae := region_right_ae_eq hl dRight hdRight ξ
  let u := u_sol lam (ξ.1 : L²) (2 * lam) dRight.θ dRight.ψ
  have hint_all := integrableOn_Phi_div_right hl (ξ.1 : L²) hPhi
  let F : ℝ → ℂ := fun t => u (lam + 1) - ∫ s in t..(lam + 1), Phi lam (ξ.1 : L²) s / (principalCoeff lam s : ℂ)
  have hF_cont : ContinuousOn F (Set.Icc lam (lam + 1)) := by
    refine continuousOn_const.sub ?_
    have hsym : (fun t => ∫ s in t..(lam + 1), Phi lam (ξ.1 : L²) s / (principalCoeff lam s : ℂ)) =
        fun t => -∫ s in (lam + 1)..t, Phi lam (ξ.1 : L²) s / (principalCoeff lam s : ℂ) :=
      funext fun t => intervalIntegral.integral_symm _ _
    rw [hsym, ← Set.uIcc_of_le (by linarith : lam ≤ lam + 1)]
    exact (intervalIntegral.continuousOn_primitive_interval' hint_all
      (by rw [Set.uIcc_of_le (by linarith : lam ≤ lam + 1)]; exact ⟨by linarith, le_rfl⟩)).neg
  have hF_lam : F lam = 0 := hL
  have hF_eq_u : ∀ t ∈ Set.Ioc lam (lam + 1), F t = u t := by
    intro t ht
    have ha' : (lam + min t (2 * lam)) / 2 < t := by
      have hmin : min t (2 * lam) ≤ t := min_le_left _ _
      have hlam : lam < min t (2 * lam) := lt_min ht.1 (by linarith)
      linarith
    have hb' : lam + 1 < max (lam + 1) (2 * lam) + 1 := by linarith [le_max_left (lam + 1) (2 * lam)]
    have hx₀ : (2 * lam : ℝ) ∈ Set.Icc ((lam + min t (2 * lam)) / 2) (max (lam + 1) (2 * lam) + 1) := by
      constructor
      · have hmin : min t (2 * lam) ≤ 2 * lam := min_le_right _ _
        have hlam : lam < min t (2 * lam) := lt_min ht.1 (by linarith)
        linarith
      · linarith [le_max_right (lam + 1) (2 * lam)]
    have hp' : ∀ s ∈ Set.Icc ((lam + min t (2 * lam)) / 2) (max (lam + 1) (2 * lam) + 1),
        principalCoeff lam s ≠ 0 := fun s hs => by
      have hlam : lam < (lam + min t (2 * lam)) / 2 := by
        linarith [lt_min ht.1 (by linarith : lam < 2 * lam)]
      exact principalCoeff_ne_zero_of_lt ⟨(lt_of_lt_of_le hlam hs.1).ne', by linarith [lt_of_lt_of_le hlam hs.1]⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2
      ((continuousOn_u_sol dRight (ξ.1 : L²) hx₀ hp').mono (Set.Icc_subset_Icc ha'.le hb'.le))
      (fun s hs => by
        simpa [hB] using hasDerivAt_u_sol dRight (ξ.1 : L²) hx₀
          ⟨lt_of_lt_of_le ha' hs.1.le, lt_of_le_of_lt hs.2.le hb'⟩ hp')
      (hint_all.mono_set (Set.uIcc_subset_uIcc_right (Set.Icc_subset_uIcc ⟨ht.1.le, ht.2⟩)))
    dsimp [F]
    rw [hftc]
    ring
  have hF_prim : ∀ t ∈ Set.Icc lam (lam + 1),
      F t = ∫ s in lam..t, Phi lam (ξ.1 : L²) s / (principalCoeff lam s : ℂ) := by
    intro t ht
    have h1 := hint_all.mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ⟨ht.1, ht.2⟩))
    have h2 := hint_all.mono_set (Set.uIcc_subset_uIcc_right (Set.Icc_subset_uIcc ⟨ht.1, ht.2⟩))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
    dsimp [F]
    linear_combination hF_lam - hsplit
  obtain ⟨M_V, hMV⟩ := (isCompact_Icc : IsCompact (Set.Icc lam (lam + 1))).exists_bound_of_continuousOn
    (continuous_potentialSubI lam).continuousOn
  have hMV0 : 0 ≤ M_V := le_trans (norm_nonneg _) (hMV lam ⟨le_rfl, by linarith⟩)
  let r : ℝ := min 1 (lam / (M_V + 1))
  have hr_pos : 0 < r := lt_min zero_lt_one (div_pos hl (by positivity))
  have hr_le1 : r ≤ 1 := min_le_left _ _
  have hcontr : ∀ t ∈ Set.Icc lam (lam + r), F t = 0 := by
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
      (isCompact_Icc : IsCompact (Set.Icc lam (lam + r))).exists_isMaxOn
        ⟨lam, le_rfl, by linarith⟩
        (hF_cont.norm.mono (Set.Icc_subset_Icc le_rfl (by linarith)))
    let M : ℝ := ‖F t₀‖
    have hM_bd : ∀ t ∈ Set.Icc lam (lam + r), ‖F t‖ ≤ M := fun t ht => ht₀_max ht
    have hM_le : M ≤ (1 / 2 : ℝ) * M := by
      rcases eq_or_lt_of_le ht₀_mem.1 with ht₀_eq | ht₀_gt
      · simp [M, ← ht₀_eq, hF_lam]
      · have hF_int_bd : ‖F t₀‖ ≤ ∫ s in lam..t₀, ‖Phi lam (ξ.1 : L²) s / (principalCoeff lam s : ℂ)‖ := by
          rw [hF_prim t₀ ⟨ht₀_mem.1, ht₀_mem.2.trans (by linarith)⟩]
          exact intervalIntegral.norm_integral_le_integral_norm ht₀_mem.1
        have hPhi_eq : ∀ s ∈ Set.Ioc lam (lam + r),
            Phi lam (ξ.1 : L²) s = ∫ τ in lam..s, potentialSubI lam τ * F τ := by
          intro s hs
          have hsub := Phi_sub lam (ξ.1 : L²) lam s
          rw [hPhi, sub_zero] at hsub
          rw [hsub, intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_of_le hs.1.le,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_ae measurableSet_Ioo ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hae] with τ hτ hτoo
          have hτ_right : τ ∈ Set.Ioi lam := hτoo.1
          have hτ_ioc : τ ∈ Set.Ioc lam (lam + 1) := ⟨hτoo.1, hτoo.2.le.trans (hs.2.trans (by linarith))⟩
          rw [hτ hτ_right]
          change potentialSubI lam τ * u τ = potentialSubI lam τ * F τ
          rw [← hF_eq_u τ hτ_ioc]
        have hseg_bd : ∀ s ∈ Set.Ioc lam t₀,
            ‖Phi lam (ξ.1 : L²) s / (principalCoeff lam s : ℂ)‖ ≤ (M_V / (2 * lam)) * M := by
          intro s hs
          have hs_r : s ∈ Set.Ioc lam (lam + r) := ⟨hs.1, hs.2.trans ht₀_mem.2⟩
          have hPhi_s : ‖Phi lam (ξ.1 : L²) s‖ ≤ (s - lam) * (M_V * M) := by
            rw [hPhi_eq s hs_r]
            calc ‖∫ τ in lam..s, potentialSubI lam τ * F τ‖
                ≤ ∫ τ in lam..s, ‖potentialSubI lam τ * F τ‖ :=
                  intervalIntegral.norm_integral_le_integral_norm hs.1.le
              _ ≤ ∫ τ in lam..s, M_V * M := by
                  refine intervalIntegral.integral_mono_on hs.1.le
                    (((continuous_potentialSubI lam).continuousOn.mul
                      (hF_cont.mono (Set.Icc_subset_Icc le_rfl (hs_r.2.trans (by linarith))))).norm.intervalIntegrable_of_Icc hs.1.le)
                    intervalIntegrable_const fun τ hτ => ?_
                  rw [norm_mul]
                  exact mul_le_mul (hMV τ ⟨hτ.1, hτ.2.trans (hs_r.2.trans (by linarith))⟩)
                    (hM_bd τ ⟨hτ.1, hτ.2.trans hs_r.2⟩) (norm_nonneg _) hMV0
              _ = (s - lam) * (M_V * M) := by simp [smul_eq_mul]; ring
          have hp_lb : 2 * lam * (s - lam) ≤ ‖(principalCoeff lam s : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, principalCoeff,
              show lam ^ 2 - s ^ 2 = -((s - lam) * (s + lam)) by ring, abs_neg,
              abs_of_pos (mul_pos (sub_pos.mpr hs.1) (by linarith [hs.1]))]
            nlinarith [hs.1]
          rw [norm_div]
          calc ‖Phi lam (ξ.1 : L²) s‖ / ‖(principalCoeff lam s : ℂ)‖
              ≤ ((s - lam) * (M_V * M)) / (2 * lam * (s - lam)) :=
                div_le_div₀ (mul_nonneg (sub_nonneg.mpr hs.1.le) (mul_nonneg hMV0 (norm_nonneg _))) hPhi_s
                  (mul_pos (mul_pos (by norm_num) hl) (sub_pos.mpr hs.1)) hp_lb
            _ = (M_V / (2 * lam)) * M := by
                have hsl : s - lam ≠ 0 := (sub_pos.mpr hs.1).ne'
                field_simp [hsl]
        have hint_sub := hint_all.mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ⟨ht₀_mem.1, ht₀_mem.2.trans (by linarith)⟩))
        have hF_bd2 : (∫ s in lam..t₀, ‖Phi lam (ξ.1 : L²) s / (principalCoeff lam s : ℂ)‖) ≤
            (t₀ - lam) * ((M_V / (2 * lam)) * M) := by
          calc (∫ s in lam..t₀, ‖Phi lam (ξ.1 : L²) s / (principalCoeff lam s : ℂ)‖)
              ≤ ∫ _ in lam..t₀, (M_V / (2 * lam)) * M := by
                refine intervalIntegral.integral_mono_on ht₀_mem.1 hint_sub.norm
                  intervalIntegrable_const fun s hs => ?_
                rcases eq_or_lt_of_le hs.1 with rfl | hsl
                · simp only [hPhi, zero_div, norm_zero]
                  exact mul_nonneg (div_nonneg hMV0 (by linarith)) (norm_nonneg _)
                · exact hseg_bd s ⟨hsl, hs.2⟩
            _ = (t₀ - lam) * ((M_V / (2 * lam)) * M) := by simp [smul_eq_mul]; ring
        have hr_bound : (t₀ - lam) * (M_V / (2 * lam)) ≤ 1 / 2 := by
          have ht_le : t₀ - lam ≤ lam / (M_V + 1) := by
            have : t₀ - lam ≤ r := by linarith [ht₀_mem.2]
            exact this.trans (min_le_right _ _)
          calc (t₀ - lam) * (M_V / (2 * lam))
              ≤ (lam / (M_V + 1)) * (M_V / (2 * lam)) :=
                mul_le_mul_of_nonneg_right ht_le (by positivity)
            _ = (M_V / (M_V + 1)) * (1 / 2) := by
                have hl0 : lam ≠ 0 := hl.ne'
                field_simp [hl0]
            _ ≤ 1 * (1 / 2) := by
                refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
                exact (div_le_one (by positivity)).mpr (by linarith)
            _ = 1 / 2 := one_mul _
        calc M = ‖F t₀‖ := rfl
          _ ≤ (t₀ - lam) * ((M_V / (2 * lam)) * M) := hF_int_bd.trans hF_bd2
          _ = ((t₀ - lam) * (M_V / (2 * lam))) * M := by ring
          _ ≤ (1 / 2 : ℝ) * M := mul_le_mul_of_nonneg_right hr_bound (norm_nonneg _)
    have hM0 : M = 0 := le_antisymm (by linarith) (norm_nonneg _)
    intro t ht
    exact norm_eq_zero.mp (le_antisymm ((hM_bd t ht).trans hM0.le) (norm_nonneg _))
  let t₁ : ℝ := lam + r / 2
  have ht₁_r : t₁ ∈ Set.Ioc lam (lam + r) := ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩
  have ht₁_1 : t₁ ∈ Set.Ioc lam (lam + 1) := ⟨ht₁_r.1, ht₁_r.2.trans (by linarith)⟩
  have hu_t1 : u t₁ = 0 := by
    rw [← hF_eq_u t₁ ht₁_1]
    exact hcontr t₁ ⟨ht₁_r.1.le, ht₁_r.2⟩
  have hPhi_t1 : Phi lam (ξ.1 : L²) t₁ = 0 := by
    have hsub := Phi_sub lam (ξ.1 : L²) lam t₁
    rw [hPhi, sub_zero] at hsub
    rw [hsub, intervalIntegral.integral_of_le ht₁_r.1.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hae] with τ hτ hτoo
    have hτ_icc : τ ∈ Set.Icc lam (lam + r) := ⟨hτoo.1.le, hτoo.2.le.trans ht₁_r.2⟩
    have hτ_ioc : τ ∈ Set.Ioc lam (lam + 1) := ⟨hτoo.1, hτoo.2.le.trans ht₁_1.2⟩
    rw [hτ hτoo.1]
    change potentialSubI lam τ * u τ = 0
    rw [← hF_eq_u τ hτ_ioc, hcontr τ hτ_icc, mul_zero]
  intro t ht
  rw [Set.mem_Ioi] at ht
  let a' : ℝ := (lam + min t₁ (min t (2 * lam))) / 2
  let b' : ℝ := max t₁ (max t (2 * lam)) + 1
  have ha'_gt : lam < a' := by
    dsimp [a']; linarith [lt_min ht₁_r.1 (lt_min ht (by linarith : lam < 2 * lam))]
  have hle_min1 : a' < t₁ := by
    dsimp [a']; linarith [lt_min ht₁_r.1 (lt_min ht (by linarith : lam < 2 * lam)), min_le_left t₁ (min t (2 * lam))]
  have hle_min2 : a' < t := by
    dsimp [a']; linarith [lt_min ht₁_r.1 (lt_min ht (by linarith : lam < 2 * lam)),
      min_le_right t₁ (min t (2 * lam)), min_le_left t (2 * lam)]
  have hle_min3 : a' ≤ 2 * lam := by
    dsimp [a']; linarith [lt_min ht₁_r.1 (lt_min ht (by linarith : lam < 2 * lam)),
      min_le_right t₁ (min t (2 * lam)), min_le_right t (2 * lam)]
  have hb'_gt1 : t₁ < b' := by dsimp [b']; linarith [le_max_left t₁ (max t (2 * lam))]
  have hb'_gt2 : t < b' := by
    dsimp [b']; linarith [le_max_right t₁ (max t (2 * lam)), le_max_left t (2 * lam)]
  have hb'_gt3 : 2 * lam ≤ b' := by
    dsimp [b']; linarith [le_max_right t₁ (max t (2 * lam)), le_max_right t (2 * lam)]
  have hx₀ : (2 * lam : ℝ) ∈ Set.Icc a' b' := ⟨hle_min3, hb'_gt3⟩
  have hp' : ∀ s ∈ Set.Icc a' b', principalCoeff lam s ≠ 0 := fun s hs =>
    principalCoeff_ne_zero_of_lt ⟨(lt_of_lt_of_le ha'_gt hs.1).ne', by linarith [lt_of_lt_of_le ha'_gt hs.1]⟩
  have hae' : ((ξ.1 : L²) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a' b')] u :=
    ae_restrict_of_ae_restrict_of_subset
      (show Set.Ioo a' b' ⊆ Set.Ioi lam from fun s hs => lt_trans ha'_gt hs.1) hae
  have hu_cont : ContinuousOn u (Set.Icc a' b') := continuousOn_u_sol dRight (ξ.1 : L²) hx₀ hp'
  have hode := linear_ode_zero_on_Ioo (a := a') (b := b') (t₀ := t₁) ⟨hle_min1, hb'_gt1⟩ hp'
    (fun s hs => hasDerivAt_u_sol dRight (ξ.1 : L²) hx₀ hs hp')
    (fun s hs => by
      simpa [hB] using Phi_hasDerivAt_of_ae_eq (ξ.1 : L²) hs hu_cont hae')
    hu_t1 (by simpa [hB] using hPhi_t1) t ⟨hle_min2, hb'_gt2⟩
  exact hode.1

private theorem left_zero_of_limit {lam : ℝ} (hl : 0 < lam)
    (dLeft : IntervalBumpData lam (-(2 * lam))) (hdLeft : dLeft.r0 = lam / 2)
    (ξ : deficiencyPlus (prolateWMin lam))
    (hB : B_coeff lam (ξ.1 : L²) (-(2 * lam)) dLeft.θ = 0)
    (hPhi : Phi lam (ξ.1 : L²) (-lam) = 0)
    (hL : u_sol lam (ξ.1 : L²) (-(2 * lam)) dLeft.θ dLeft.ψ (-lam - 1) +
        ∫ s in (-lam - 1)..(-lam), Phi lam (ξ.1 : L²) s / (principalCoeff lam s : ℂ) = 0) :
    ∀ t ∈ Set.Iio (-lam), u_sol lam (ξ.1 : L²) (-(2 * lam)) dLeft.θ dLeft.ψ t = 0 := by
  have hae := region_left_ae_eq hl dLeft hdLeft ξ
  let u := u_sol lam (ξ.1 : L²) (-(2 * lam)) dLeft.θ dLeft.ψ
  have hint_all := integrableOn_Phi_div_left hl (ξ.1 : L²) hPhi
  let F : ℝ → ℂ := fun t => u (-lam - 1) + ∫ s in (-lam - 1)..t, Phi lam (ξ.1 : L²) s / (principalCoeff lam s : ℂ)
  have hF_cont : ContinuousOn F (Set.Icc (-lam - 1) (-lam)) := by
    refine continuousOn_const.add ?_
    rw [← Set.uIcc_of_le (by linarith : -lam - 1 ≤ -lam)]
    exact intervalIntegral.continuousOn_primitive_interval' hint_all (by
      rw [Set.uIcc_of_le (by linarith : -lam - 1 ≤ -lam)]
      exact ⟨le_rfl, by linarith⟩)
  have hF_lam : F (-lam) = 0 := hL
  have hF_eq_u : ∀ t ∈ Set.Ico (-lam - 1) (-lam), F t = u t := by
    intro t ht
    have ha' : min (-lam - 1) (-(2 * lam)) - 1 < -lam - 1 := by
      linarith [min_le_left (-lam - 1) (-(2 * lam))]
    have hb' : t < (max t (-(2 * lam)) + (-lam)) / 2 := by
      have hmax : t ≤ max t (-(2 * lam)) := le_max_left _ _
      have hlam : max t (-(2 * lam)) < -lam := max_lt ht.2 (by linarith)
      linarith
    have hx₀ : -(2 * lam) ∈ Set.Icc (min (-lam - 1) (-(2 * lam)) - 1) ((max t (-(2 * lam)) + (-lam)) / 2) := by
      constructor
      · linarith [min_le_right (-lam - 1) (-(2 * lam))]
      · have hmax : -(2 * lam) ≤ max t (-(2 * lam)) := le_max_right _ _
        have hlam : max t (-(2 * lam)) < -lam := max_lt ht.2 (by linarith)
        linarith
    have hp' : ∀ s ∈ Set.Icc (min (-lam - 1) (-(2 * lam)) - 1) ((max t (-(2 * lam)) + (-lam)) / 2),
        principalCoeff lam s ≠ 0 := fun s hs => by
      have hlt : (max t (-(2 * lam)) + (-lam)) / 2 < -lam := by
        linarith [max_lt ht.2 (by linarith : -(2 * lam) < -lam)]
      exact principalCoeff_ne_zero_of_lt ⟨by linarith [lt_of_le_of_lt hs.2 hlt], (lt_of_le_of_lt hs.2 hlt).ne⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((continuousOn_u_sol dLeft (ξ.1 : L²) hx₀ hp').mono (Set.Icc_subset_Icc ha'.le hb'.le))
      (fun s hs => by
        simpa [hB] using hasDerivAt_u_sol dLeft (ξ.1 : L²) hx₀
          ⟨lt_of_lt_of_le ha' hs.1.le, lt_of_le_of_lt hs.2.le hb'⟩ hp')
      (hint_all.mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ⟨ht.1, ht.2.le⟩)))
    dsimp [F]
    rw [hftc]
    ring
  have hF_prim : ∀ t ∈ Set.Icc (-lam - 1) (-lam),
      F t = -∫ s in t..(-lam), Phi lam (ξ.1 : L²) s / (principalCoeff lam s : ℂ) := by
    intro t ht
    have h1 := hint_all.mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ⟨ht.1, ht.2⟩))
    have h2 := hint_all.mono_set (Set.uIcc_subset_uIcc_right (Set.Icc_subset_uIcc ⟨ht.1, ht.2⟩))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
    dsimp [F]
    linear_combination hF_lam + hsplit
  obtain ⟨M_V, hMV⟩ := (isCompact_Icc : IsCompact (Set.Icc (-lam - 1) (-lam))).exists_bound_of_continuousOn
    (continuous_potentialSubI lam).continuousOn
  have hMV0 : 0 ≤ M_V := le_trans (norm_nonneg _) (hMV (-lam) ⟨by linarith, le_rfl⟩)
  let r : ℝ := min 1 (lam / (M_V + 1))
  have hr_pos : 0 < r := lt_min zero_lt_one (div_pos hl (by positivity))
  have hr_le1 : r ≤ 1 := min_le_left _ _
  have hcontr : ∀ t ∈ Set.Icc (-lam - r) (-lam), F t = 0 := by
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
      (isCompact_Icc : IsCompact (Set.Icc (-lam - r) (-lam))).exists_isMaxOn
        ⟨-lam, by linarith, le_rfl⟩
        (hF_cont.norm.mono (Set.Icc_subset_Icc (by linarith) le_rfl))
    let M : ℝ := ‖F t₀‖
    have hM_bd : ∀ t ∈ Set.Icc (-lam - r) (-lam), ‖F t‖ ≤ M := fun t ht => ht₀_max ht
    have hM_le : M ≤ (1 / 2 : ℝ) * M := by
      rcases eq_or_lt_of_le ht₀_mem.2 with ht₀_eq | ht₀_lt
      · simp [M, ht₀_eq, hF_lam]
      · have hF_int_bd : ‖F t₀‖ ≤ ∫ s in t₀..(-lam), ‖Phi lam (ξ.1 : L²) s / (principalCoeff lam s : ℂ)‖ := by
          rw [hF_prim t₀ ⟨by linarith [ht₀_mem.1], ht₀_mem.2⟩, norm_neg]
          exact intervalIntegral.norm_integral_le_integral_norm ht₀_mem.2
        have hPhi_eq : ∀ s ∈ Set.Ico (-lam - r) (-lam),
            Phi lam (ξ.1 : L²) s = -∫ τ in s..(-lam), potentialSubI lam τ * F τ := by
          intro s hs
          have hsub := Phi_sub lam (ξ.1 : L²) s (-lam)
          rw [hPhi] at hsub
          have hneg : Phi lam (ξ.1 : L²) s =
              -∫ τ in s..(-lam), potentialSubI lam τ * ((ξ.1 : L²) : ℝ → ℂ) τ := by
            linear_combination -hsub
          rw [hneg, intervalIntegral.integral_of_le hs.2.le, intervalIntegral.integral_of_le hs.2.le,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          congr 1
          refine setIntegral_congr_ae measurableSet_Ioo ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Iio).mp hae] with τ hτ hτoo
          have hτ_left : τ ∈ Set.Iio (-lam) := hτoo.2
          have hτ_ico : τ ∈ Set.Ico (-lam - 1) (-lam) :=
            ⟨by linarith [hs.1, hτoo.1], hτoo.2⟩
          rw [hτ hτ_left]
          change potentialSubI lam τ * u τ = potentialSubI lam τ * F τ
          rw [← hF_eq_u τ hτ_ico]
        have hseg_bd : ∀ s ∈ Set.Ico t₀ (-lam),
            ‖Phi lam (ξ.1 : L²) s / (principalCoeff lam s : ℂ)‖ ≤ (M_V / (2 * lam)) * M := by
          intro s hs
          have hs_r : s ∈ Set.Ico (-lam - r) (-lam) := ⟨ht₀_mem.1.trans hs.1, hs.2⟩
          have hPhi_s : ‖Phi lam (ξ.1 : L²) s‖ ≤ (-lam - s) * (M_V * M) := by
            rw [hPhi_eq s hs_r, norm_neg]
            calc ‖∫ τ in s..(-lam), potentialSubI lam τ * F τ‖
                ≤ ∫ τ in s..(-lam), ‖potentialSubI lam τ * F τ‖ :=
                  intervalIntegral.norm_integral_le_integral_norm hs.2.le
              _ ≤ ∫ τ in s..(-lam), M_V * M := by
                  refine intervalIntegral.integral_mono_on hs.2.le
                    (((continuous_potentialSubI lam).continuousOn.mul
                      (hF_cont.mono (Set.Icc_subset_Icc (by linarith [hs_r.1]) le_rfl))).norm.intervalIntegrable_of_Icc hs.2.le)
                    intervalIntegrable_const fun τ hτ => ?_
                  rw [norm_mul]
                  exact mul_le_mul (hMV τ ⟨by linarith [hs_r.1, hτ.1], hτ.2⟩)
                    (hM_bd τ ⟨hs_r.1.trans hτ.1, hτ.2⟩) (norm_nonneg _) hMV0
              _ = (-lam - s) * (M_V * M) := by simp [smul_eq_mul]; ring
          have hp_lb : 2 * lam * (-lam - s) ≤ ‖(principalCoeff lam s : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, principalCoeff,
              show lam ^ 2 - s ^ 2 = -((-lam - s) * (lam - s)) by ring, abs_neg,
              abs_of_pos (mul_pos (by linarith [hs.2]) (by linarith [hs.2]))]
            nlinarith [hs.2]
          rw [norm_div]
          calc ‖Phi lam (ξ.1 : L²) s‖ / ‖(principalCoeff lam s : ℂ)‖
              ≤ ((-lam - s) * (M_V * M)) / (2 * lam * (-lam - s)) :=
                div_le_div₀ (mul_nonneg (by linarith [hs.2]) (mul_nonneg hMV0 (norm_nonneg _))) hPhi_s
                  (mul_pos (mul_pos (by norm_num) hl) (by linarith [hs.2])) hp_lb
            _ = (M_V / (2 * lam)) * M := by
                have hsl : -lam - s ≠ 0 := by linarith [hs.2]
                field_simp [hsl]
        have hint_sub := hint_all.mono_set (Set.uIcc_subset_uIcc_right (Set.Icc_subset_uIcc ⟨by linarith [ht₀_mem.1, hr_le1], ht₀_mem.2⟩))
        have hF_bd2 : (∫ s in t₀..(-lam), ‖Phi lam (ξ.1 : L²) s / (principalCoeff lam s : ℂ)‖) ≤
            (-lam - t₀) * ((M_V / (2 * lam)) * M) := by
          calc (∫ s in t₀..(-lam), ‖Phi lam (ξ.1 : L²) s / (principalCoeff lam s : ℂ)‖)
              ≤ ∫ _ in t₀..(-lam), (M_V / (2 * lam)) * M := by
                refine intervalIntegral.integral_mono_on ht₀_mem.2 hint_sub.norm
                  intervalIntegrable_const fun s hs => ?_
                rcases eq_or_lt_of_le hs.2 with rfl | hsl
                · simp only [hPhi, zero_div, norm_zero]
                  exact mul_nonneg (div_nonneg hMV0 (by linarith)) (norm_nonneg _)
                · exact hseg_bd s ⟨hs.1, hsl⟩
            _ = (-lam - t₀) * ((M_V / (2 * lam)) * M) := by simp [smul_eq_mul]; ring
        have hr_bound : (-lam - t₀) * (M_V / (2 * lam)) ≤ 1 / 2 := by
          have ht_le : -lam - t₀ ≤ lam / (M_V + 1) := by
            have : -lam - t₀ ≤ r := by linarith [ht₀_mem.1]
            exact this.trans (min_le_right _ _)
          calc (-lam - t₀) * (M_V / (2 * lam))
              ≤ (lam / (M_V + 1)) * (M_V / (2 * lam)) :=
                mul_le_mul_of_nonneg_right ht_le (by positivity)
            _ = (M_V / (M_V + 1)) * (1 / 2) := by
                have hl0 : lam ≠ 0 := hl.ne'
                field_simp [hl0]
            _ ≤ 1 * (1 / 2) := by
                refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
                exact (div_le_one (by positivity)).mpr (by linarith)
            _ = 1 / 2 := one_mul _
        calc M = ‖F t₀‖ := rfl
          _ ≤ (-lam - t₀) * ((M_V / (2 * lam)) * M) := hF_int_bd.trans hF_bd2
          _ = ((-lam - t₀) * (M_V / (2 * lam))) * M := by ring
          _ ≤ (1 / 2 : ℝ) * M := mul_le_mul_of_nonneg_right hr_bound (norm_nonneg _)
    have hM0 : M = 0 := le_antisymm (by linarith) (norm_nonneg _)
    intro t ht
    exact norm_eq_zero.mp (le_antisymm ((hM_bd t ht).trans hM0.le) (norm_nonneg _))
  let t₁ : ℝ := -lam - r / 2
  have ht₁_r : t₁ ∈ Set.Ico (-lam - r) (-lam) := ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩
  have ht₁_1 : t₁ ∈ Set.Ico (-lam - 1) (-lam) := ⟨by linarith [ht₁_r.1], ht₁_r.2⟩
  have hu_t1 : u t₁ = 0 := by
    rw [← hF_eq_u t₁ ht₁_1]
    exact hcontr t₁ ⟨ht₁_r.1, ht₁_r.2.le⟩
  have hPhi_t1 : Phi lam (ξ.1 : L²) t₁ = 0 := by
    have hsub := Phi_sub lam (ξ.1 : L²) t₁ (-lam)
    rw [hPhi] at hsub
    have hneg : Phi lam (ξ.1 : L²) t₁ = -∫ s in t₁..(-lam), potentialSubI lam s * ((ξ.1 : L²) : ℝ → ℂ) s := by
      linear_combination -hsub
    rw [hneg, intervalIntegral.integral_of_le ht₁_r.2.le, integral_Ioc_eq_integral_Ioo, neg_eq_zero]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Iio).mp hae] with τ hτ hτoo
    have hτ_icc : τ ∈ Set.Icc (-lam - r) (-lam) := ⟨ht₁_r.1.trans hτoo.1.le, hτoo.2.le⟩
    have hτ_ico : τ ∈ Set.Ico (-lam - 1) (-lam) := ⟨by linarith [ht₁_1.1, hτoo.1], hτoo.2⟩
    rw [hτ hτoo.2]
    change potentialSubI lam τ * u τ = 0
    rw [← hF_eq_u τ hτ_ico, hcontr τ hτ_icc, mul_zero]
  intro t ht
  rw [Set.mem_Iio] at ht
  let a' : ℝ := min t₁ (min t (-(2 * lam))) - 1
  let b' : ℝ := (max t₁ (max t (-(2 * lam))) + (-lam)) / 2
  have hb'_lt : b' < -lam := by
    dsimp [b']; linarith [max_lt ht₁_r.2 (max_lt ht (by linarith : -(2 * lam) < -lam))]
  have ha'_lt1 : a' < t₁ := by
    dsimp [a']; linarith [min_le_left t₁ (min t (-(2 * lam)))]
  have ha'_lt2 : a' < t := by
    dsimp [a']; linarith [min_le_right t₁ (min t (-(2 * lam))), min_le_left t (-(2 * lam))]
  have ha'_lt3 : a' ≤ -(2 * lam) := by
    dsimp [a']; linarith [min_le_right t₁ (min t (-(2 * lam))), min_le_right t (-(2 * lam))]
  have hb'_gt1 : t₁ < b' := by
    dsimp [b']; linarith [max_lt ht₁_r.2 (max_lt ht (by linarith : -(2 * lam) < -lam)),
      le_max_left t₁ (max t (-(2 * lam)))]
  have hb'_gt2 : t < b' := by
    dsimp [b']; linarith [max_lt ht₁_r.2 (max_lt ht (by linarith : -(2 * lam) < -lam)),
      le_max_right t₁ (max t (-(2 * lam))), le_max_left t (-(2 * lam))]
  have hb'_gt3 : -(2 * lam) ≤ b' := by
    dsimp [b']; linarith [max_lt ht₁_r.2 (max_lt ht (by linarith : -(2 * lam) < -lam)),
      le_max_right t₁ (max t (-(2 * lam))), le_max_right t (-(2 * lam))]
  have hx₀ : -(2 * lam) ∈ Set.Icc a' b' := ⟨ha'_lt3, hb'_gt3⟩
  have hp' : ∀ s ∈ Set.Icc a' b', principalCoeff lam s ≠ 0 := fun s hs =>
    principalCoeff_ne_zero_of_lt ⟨by linarith [lt_of_le_of_lt hs.2 hb'_lt], (lt_of_le_of_lt hs.2 hb'_lt).ne⟩
  have hae' : ((ξ.1 : L²) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a' b')] u :=
    ae_restrict_of_ae_restrict_of_subset
      (show Set.Ioo a' b' ⊆ Set.Iio (-lam) from fun s hs => lt_trans hs.2 hb'_lt) hae
  have hu_cont : ContinuousOn u (Set.Icc a' b') := continuousOn_u_sol dLeft (ξ.1 : L²) hx₀ hp'
  have hode := linear_ode_zero_on_Ioo (a := a') (b := b') (t₀ := t₁) ⟨ha'_lt1, hb'_gt1⟩ hp'
    (fun s hs => hasDerivAt_u_sol dLeft (ξ.1 : L²) hx₀ hs hp')
    (fun s hs => by
      simpa [hB] using Phi_hasDerivAt_of_ae_eq (ξ.1 : L²) hs hu_cont hae')
    hu_t1 (by simpa [hB] using hPhi_t1) t ⟨ha'_lt2, hb'_gt2⟩
  exact hode.1

private theorem exists_intervalBumpData {lam x₀ r0 : ℝ} (hr0 : 0 < r0)
    (hp : ∀ x ∈ Set.Icc (x₀ - r0) (x₀ + r0), principalCoeff lam x ≠ 0) :
    ∃ d : IntervalBumpData lam x₀, d.r0 = r0 :=
  ⟨mkIntervalBumpData hr0 hp, rfl⟩

private noncomputable def midProjMap (lam : ℝ) (dMid : IntervalBumpData lam 0) :
    deficiencyPlus (prolateWMin lam) →ₗ[ℂ] ℂ × ℂ where
  toFun ξ := (c_coeff lam (ξ.1 : L²) 0 dMid.θ dMid.ψ, B_coeff lam (ξ.1 : L²) 0 dMid.θ)
  map_add' ξ₁ ξ₂ := by ext <;> simp [c_coeff_add dMid, B_coeff_add dMid]
  map_smul' c ξ := by ext <;> simp [c_coeff_smul dMid, B_coeff_smul dMid]

private noncomputable def endProjFunR (lam : ℝ) (dRight : IntervalBumpData lam (2 * lam))
    (ξ : L²) : ℂ :=
  u_sol lam ξ (2 * lam) dRight.θ dRight.ψ (lam + 1) -
    ∫ s in lam..(lam + 1), Phi lam ξ s / (principalCoeff lam s : ℂ)

private noncomputable def endProjFunL (lam : ℝ) (dLeft : IntervalBumpData lam (-(2 * lam)))
    (ξ : L²) : ℂ :=
  u_sol lam ξ (-(2 * lam)) dLeft.θ dLeft.ψ (-lam - 1) +
    ∫ s in (-lam - 1)..(-lam), Phi lam ξ s / (principalCoeff lam s : ℂ)

private theorem endProjFunR_add {lam : ℝ} (hl : 0 < lam)
    (dRight : IntervalBumpData lam (2 * lam)) (ξ₁ ξ₂ : L²)
    (hPhi₁ : Phi lam ξ₁ lam = 0) (hPhi₂ : Phi lam ξ₂ lam = 0) :
    endProjFunR lam dRight (ξ₁ + ξ₂) =
      endProjFunR lam dRight ξ₁ + endProjFunR lam dRight ξ₂ := by
  have hint₁ := integrableOn_Phi_div_right hl ξ₁ hPhi₁
  have hint₂ := integrableOn_Phi_div_right hl ξ₂ hPhi₂
  have hu := u_sol_add (a := (lam + min (lam + 1) (2 * lam)) / 2) (b := max (lam + 1) (2 * lam) + 1)
    (x := lam + 1) dRight ξ₁ ξ₂
    ⟨by linarith [min_le_right (lam + 1) (2 * lam), lt_min (by linarith : lam < lam + 1) (by linarith : lam < 2 * lam)],
     by linarith [le_max_right (lam + 1) (2 * lam)]⟩
    ⟨by linarith [min_le_left (lam + 1) (2 * lam), lt_min (by linarith : lam < lam + 1) (by linarith : lam < 2 * lam)],
     by linarith [le_max_left (lam + 1) (2 * lam)]⟩
    (fun t ht => by
      have hlam : lam < (lam + min (lam + 1) (2 * lam)) / 2 := by
        linarith [lt_min (by linarith : lam < lam + 1) (by linarith : lam < 2 * lam)]
      exact principalCoeff_ne_zero_of_lt ⟨(lt_of_lt_of_le hlam ht.1).ne', by linarith [lt_of_lt_of_le hlam ht.1]⟩)
  have hInt : (∫ s in lam..(lam + 1), Phi lam (ξ₁ + ξ₂) s / (principalCoeff lam s : ℂ)) =
      (∫ s in lam..(lam + 1), Phi lam ξ₁ s / (principalCoeff lam s : ℂ)) +
        (∫ s in lam..(lam + 1), Phi lam ξ₂ s / (principalCoeff lam s : ℂ)) := by
    rw [← intervalIntegral.integral_add hint₁ hint₂]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [Phi_add, add_div]
  dsimp only [endProjFunR]
  rw [hu, hInt]
  ring

private theorem endProjFunL_add {lam : ℝ} (hl : 0 < lam)
    (dLeft : IntervalBumpData lam (-(2 * lam))) (ξ₁ ξ₂ : L²)
    (hPhi₁ : Phi lam ξ₁ (-lam) = 0) (hPhi₂ : Phi lam ξ₂ (-lam) = 0) :
    endProjFunL lam dLeft (ξ₁ + ξ₂) =
      endProjFunL lam dLeft ξ₁ + endProjFunL lam dLeft ξ₂ := by
  have hint₁ := integrableOn_Phi_div_left hl ξ₁ hPhi₁
  have hint₂ := integrableOn_Phi_div_left hl ξ₂ hPhi₂
  have hu := u_sol_add (a := min (-lam - 1) (-(2 * lam)) - 1) (b := (max (-lam - 1) (-(2 * lam)) + (-lam)) / 2)
    (x := -lam - 1) dLeft ξ₁ ξ₂
    ⟨by linarith [min_le_right (-lam - 1) (-(2 * lam))],
     by linarith [le_max_right (-lam - 1) (-(2 * lam)), max_lt (by linarith : -lam - 1 < -lam) (by linarith : -(2 * lam) < -lam)]⟩
    ⟨by linarith [min_le_left (-lam - 1) (-(2 * lam))],
     by linarith [le_max_left (-lam - 1) (-(2 * lam)), max_lt (by linarith : -lam - 1 < -lam) (by linarith : -(2 * lam) < -lam)]⟩
    (fun t ht => by
      have hlt : (max (-lam - 1) (-(2 * lam)) + (-lam)) / 2 < -lam := by
        linarith [max_lt (by linarith : -lam - 1 < -lam) (by linarith : -(2 * lam) < -lam)]
      exact principalCoeff_ne_zero_of_lt ⟨by linarith [lt_of_le_of_lt ht.2 hlt], (lt_of_le_of_lt ht.2 hlt).ne⟩)
  have hInt : (∫ s in (-lam - 1)..(-lam), Phi lam (ξ₁ + ξ₂) s / (principalCoeff lam s : ℂ)) =
      (∫ s in (-lam - 1)..(-lam), Phi lam ξ₁ s / (principalCoeff lam s : ℂ)) +
        (∫ s in (-lam - 1)..(-lam), Phi lam ξ₂ s / (principalCoeff lam s : ℂ)) := by
    rw [← intervalIntegral.integral_add hint₁ hint₂]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [Phi_add, add_div]
  dsimp only [endProjFunL]
  rw [hu, hInt]
  ring

private theorem endProjFunR_smul {lam : ℝ} (dRight : IntervalBumpData lam (2 * lam))
    (c : ℂ) (ξ : L²) :
    endProjFunR lam dRight (c • ξ) = c * endProjFunR lam dRight ξ := by
  have hu := u_sol_smul dRight c ξ (lam + 1)
  have hInt : (∫ s in lam..(lam + 1), Phi lam (c • ξ) s / (principalCoeff lam s : ℂ)) =
      c * (∫ s in lam..(lam + 1), Phi lam ξ s / (principalCoeff lam s : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [Phi_smul, mul_div_assoc]
  dsimp only [endProjFunR]
  rw [hu, hInt]
  ring

private theorem endProjFunL_smul {lam : ℝ} (dLeft : IntervalBumpData lam (-(2 * lam)))
    (c : ℂ) (ξ : L²) :
    endProjFunL lam dLeft (c • ξ) = c * endProjFunL lam dLeft ξ := by
  have hu := u_sol_smul dLeft c ξ (-lam - 1)
  have hInt : (∫ s in (-lam - 1)..(-lam), Phi lam (c • ξ) s / (principalCoeff lam s : ℂ)) =
      c * (∫ s in (-lam - 1)..(-lam), Phi lam ξ s / (principalCoeff lam s : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [Phi_smul, mul_div_assoc]
  dsimp only [endProjFunL]
  rw [hu, hInt]
  ring

private noncomputable def endProjMap {lam : ℝ} (hl : 0 < lam)
    (dMid : IntervalBumpData lam 0) (hdMid : dMid.r0 = lam / 4)
    (dRight : IntervalBumpData lam (2 * lam))
    (dLeft : IntervalBumpData lam (-(2 * lam))) :
    LinearMap.ker (midProjMap lam dMid) →ₗ[ℂ] ℂ × ℂ where
  toFun ξ := (endProjFunR lam dRight (ξ.1.1 : L²), endProjFunL lam dLeft (ξ.1.1 : L²))
  map_add' ξ₁ ξ₂ := by
    have hadd : ((ξ₁ + ξ₂ : LinearMap.ker (midProjMap lam dMid)).1.1 : L²) =
        (ξ₁.1.1 : L²) + (ξ₂.1.1 : L²) := rfl
    have hmid₁ := mid_zero_of_ker hl dMid hdMid ξ₁.1
      (Prod.ext_iff.mp ξ₁.2).1 (Prod.ext_iff.mp ξ₁.2).2
    have hmid₂ := mid_zero_of_ker hl dMid hdMid ξ₂.1
      (Prod.ext_iff.mp ξ₂.2).1 (Prod.ext_iff.mp ξ₂.2).2
    refine Prod.ext ?_ ?_
    · change endProjFunR lam dRight ((ξ₁ + ξ₂ : LinearMap.ker (midProjMap lam dMid)).1.1 : L²) =
          endProjFunR lam dRight (ξ₁.1.1 : L²) + endProjFunR lam dRight (ξ₂.1.1 : L²)
      rw [hadd]
      exact endProjFunR_add hl dRight _ _ hmid₁.2.2 hmid₂.2.2
    · change endProjFunL lam dLeft ((ξ₁ + ξ₂ : LinearMap.ker (midProjMap lam dMid)).1.1 : L²) =
          endProjFunL lam dLeft (ξ₁.1.1 : L²) + endProjFunL lam dLeft (ξ₂.1.1 : L²)
      rw [hadd]
      exact endProjFunL_add hl dLeft _ _ hmid₁.2.1 hmid₂.2.1
  map_smul' c ξ := by
    have hsmul : ((c • ξ : LinearMap.ker (midProjMap lam dMid)).1.1 : L²) = c • (ξ.1.1 : L²) := rfl
    refine Prod.ext ?_ ?_
    · change endProjFunR lam dRight ((c • ξ : LinearMap.ker (midProjMap lam dMid)).1.1 : L²) =
          c * endProjFunR lam dRight (ξ.1.1 : L²)
      rw [hsmul, endProjFunR_smul]
    · change endProjFunL lam dLeft ((c • ξ : LinearMap.ker (midProjMap lam dMid)).1.1 : L²) =
          c * endProjFunL lam dLeft (ξ.1.1 : L²)
      rw [hsmul, endProjFunL_smul]

theorem deficiencyPlus_finiteDimensional_and_finrank_le (lam : ℝ) (hl : 0 < lam) :
    FiniteDimensional ℂ (deficiencyPlus (prolateWMin lam)) ∧
      Module.finrank ℂ (deficiencyPlus (prolateWMin lam)) ≤ 4 := by
  obtain ⟨dMid, hdMid⟩ := exists_intervalBumpData (lam := lam) (x₀ := 0) (r0 := lam / 4) (by positivity)
    (fun x hx => principalCoeff_ne_zero_of_lt ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  obtain ⟨dRight, hdRight⟩ := exists_intervalBumpData (lam := lam) (x₀ := 2 * lam) (r0 := lam / 2) (by positivity)
    (fun x hx => principalCoeff_ne_zero_of_lt ⟨by linarith [hx.1], by linarith [hx.1]⟩)
  obtain ⟨dLeft, hdLeft⟩ := exists_intervalBumpData (lam := lam) (x₀ := -(2 * lam)) (r0 := lam / 2) (by positivity)
    (fun x hx => principalCoeff_ne_zero_of_lt ⟨by linarith [hx.2], by linarith [hx.2]⟩)
  let T₂ := midProjMap lam dMid
  let L_end := endProjMap hl dMid hdMid dRight dLeft
  have hL_inj : Function.Injective L_end := by
    rw [injective_iff_map_eq_zero]
    intro ξ hξ0
    have hker : T₂ ξ.1 = 0 := ξ.2
    have hc2 : c_coeff lam (ξ.1.1 : L²) 0 dMid.θ dMid.ψ = 0 := (Prod.ext_iff.mp hker).1
    have hB2 : B_coeff lam (ξ.1.1 : L²) 0 dMid.θ = 0 := (Prod.ext_iff.mp hker).2
    have hmid := mid_zero_of_ker hl dMid hdMid ξ.1 hc2 hB2
    have hBR : B_coeff lam (ξ.1.1 : L²) (2 * lam) dRight.θ = 0 := by
      rw [← flux_continuity_right hl dMid dRight hdMid hdRight ξ.1, hB2]
    have hBL : B_coeff lam (ξ.1.1 : L²) (-(2 * lam)) dLeft.θ = 0 := by
      rw [flux_continuity_left hl dLeft dMid hdLeft hdMid ξ.1, hB2]
    have hR := right_zero_of_limit hl dRight hdRight ξ.1 hBR hmid.2.2 (Prod.ext_iff.mp hξ0).1
    have hL := left_zero_of_limit hl dLeft hdLeft ξ.1 hBL hmid.2.1 (Prod.ext_iff.mp hξ0).2
    have haeMid := region_mid_ae_eq hl dMid hdMid ξ.1
    have haeRight := region_right_ae_eq hl dRight hdRight ξ.1
    have haeLeft := region_left_ae_eq hl dLeft hdLeft ξ.1
    have hae0 : ((ξ.1.1 : L²) : ℝ → ℂ) =ᵐ[volume] 0 := by
      have h1 : ∀ᵐ x ∂volume, x ∈ Set.Ioo (-lam) lam → ((ξ.1.1 : L²) : ℝ → ℂ) x = 0 := by
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at haeMid
        filter_upwards [haeMid] with x hx hmem
        rw [hx hmem, (hmid.1 x hmem).1]
      have h2 : ∀ᵐ x ∂volume, x ∈ Set.Ioi lam → ((ξ.1.1 : L²) : ℝ → ℂ) x = 0 := by
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at haeRight
        filter_upwards [haeRight] with x hx hmem
        rw [hx hmem, hR x hmem]
      have h3 : ∀ᵐ x ∂volume, x ∈ Set.Iio (-lam) → ((ξ.1.1 : L²) : ℝ → ℂ) x = 0 := by
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Iio] at haeLeft
        filter_upwards [haeLeft] with x hx hmem
        rw [hx hmem, hL x hmem]
      have h4 : ∀ᵐ x : ℝ ∂volume, x ≠ lam ∧ x ≠ -lam := by
        simp only [ae_iff, not_and_or, not_ne_iff]
        have hU : {x : ℝ | x = lam ∨ x = -lam} = ({lam} : Set ℝ) ∪ {-lam} := rfl
        rw [hU, measure_union_null (measure_singleton lam) (measure_singleton (-lam))]
      filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
      rcases lt_trichotomy x (-lam) with hlt | h_eq | hgt
      · exact hx3 hlt
      · exact False.elim (hx4.2 h_eq)
      · rcases lt_trichotomy x lam with hlt2 | h_eq2 | hgt2
        · exact hx1 ⟨hgt, hlt2⟩
        · exact False.elim (hx4.1 h_eq2)
        · exact hx2 hgt2
    exact Subtype.ext (Subtype.ext (Subtype.ext (MeasureTheory.Lp.ext (hae0.trans (MeasureTheory.Lp.coeFn_zero ℂ 2 volume).symm))))
  have hKerFin : FiniteDimensional ℂ (LinearMap.ker T₂) :=
    FiniteDimensional.of_injective L_end hL_inj
  have hRangeFin : FiniteDimensional ℂ (LinearMap.range T₂) := inferInstance
  have hQuotFin : FiniteDimensional ℂ (deficiencyPlus (prolateWMin lam) ⧸ LinearMap.ker T₂) :=
    Module.Finite.equiv (T₂.quotKerEquivRange).symm
  have hTotFin : FiniteDimensional ℂ (deficiencyPlus (prolateWMin lam)) :=
    Module.Finite.of_submodule_quotient (LinearMap.ker T₂)
  refine ⟨hTotFin, ?_⟩
  have hker_le : Module.finrank ℂ (LinearMap.ker T₂) ≤ 2 := by
    have hle := LinearMap.finrank_le_finrank_of_injective hL_inj
    simpa [Module.finrank_prod] using hle
  have hquot_le : Module.finrank ℂ (deficiencyPlus (prolateWMin lam) ⧸ LinearMap.ker T₂) ≤ 2 := by
    rw [(T₂.quotKerEquivRange).finrank_eq]
    have hle := Submodule.finrank_le (LinearMap.range T₂)
    simpa [Module.finrank_prod] using hle
  rw [← (LinearMap.ker T₂).finrank_quotient_add_finrank]
  omega

/-! ## 6. Exact `(4, 4)` deficiency dimensions and unconditional uniqueness -/

theorem prolate_deficiency_dimensions (lam : ℝ) (hl : 0 < lam) :
    FiniteDimensional ℂ (deficiencyPlus (prolateWMin lam)) ∧
    FiniteDimensional ℂ (deficiencyMinus (prolateWMin lam)) ∧
    FiniteDimensional ℂ (BoundarySpace (prolateWMin lam)) ∧
    Module.finrank ℂ (deficiencyPlus (prolateWMin lam)) = 4 ∧
    Module.finrank ℂ (deficiencyMinus (prolateWMin lam)) = 4 ∧
    Module.finrank ℂ (BoundarySpace (prolateWMin lam)) = 8 := by
  have ⟨hPlusFin, hPlusLe⟩ := deficiencyPlus_finiteDimensional_and_finrank_le lam hl
  have _ := hPlusFin
  have hMinusFin : FiniteDimensional ℂ (deficiencyMinus (prolateWMin lam)) :=
    finiteDimensional_deficiencyMinus_of_deficiencyPlus lam
  have hsym := prolateWMin_isSymmetric lam
  have hd := prolateWMin_hasDenseDomain lam
  have hcl := prolateWMin_isClosed lam
  have hBdyFin : FiniteDimensional ℂ (BoundarySpace (prolateWMin lam)) :=
    finiteDimensional_boundarySpace_of_deficiency hsym hd hcl
  have hMinusEq : Module.finrank ℂ (deficiencyMinus (prolateWMin lam)) =
      Module.finrank ℂ (deficiencyPlus (prolateWMin lam)) :=
    finrank_deficiencyMinus_eq_deficiencyPlus lam
  have hAdd : Module.finrank ℂ (BoundarySpace (prolateWMin lam)) =
      Module.finrank ℂ (deficiencyPlus (prolateWMin lam)) +
        Module.finrank ℂ (deficiencyMinus (prolateWMin lam)) :=
    finrank_boundarySpace_eq_add hsym hd hcl
  have hBdyRealFin : FiniteDimensional ℝ (BoundarySpace (prolateWMin lam)) :=
    FiniteDimensional.trans ℝ ℂ (BoundarySpace (prolateWMin lam))
  have hNondeg := boundaryRealForm_nondeg hsym hd hcl
  have hIso := L0_analytic_isIsotropic lam hl
  have hDimReal := finrank_add_finrank_orthogonal (boundaryRealForm (prolateWMin lam) hsym hd)
    hNondeg ((L0_analytic lam hl).restrictScalars ℝ)
  have hLeOrth : Module.finrank ℝ ((L0_analytic lam hl).restrictScalars ℝ) ≤
      Module.finrank ℝ (orthogonal (boundaryRealForm (prolateWMin lam) hsym hd)
        ((L0_analytic lam hl).restrictScalars ℝ)) :=
    LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hIso)
  have hRestrEq : Module.finrank ℝ ((L0_analytic lam hl).restrictScalars ℝ) =
      Module.finrank ℝ (L0_analytic lam hl) := by
    let e : ((L0_analytic lam hl).restrictScalars ℝ) ≃ₗ[ℝ] (L0_analytic lam hl) :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have h1 := Module.finrank_mul_finrank ℝ ℂ (L0_analytic lam hl)
  have h2 := Module.finrank_mul_finrank ℝ ℂ (BoundarySpace (prolateWMin lam))
  rw [Complex.finrank_real_complex] at h1 h2
  have hL04 : Module.finrank ℂ (L0_analytic lam hl) = 4 := L0_analytic_finrank lam hl
  have hBdyGe : 8 ≤ Module.finrank ℂ (BoundarySpace (prolateWMin lam)) := by
    rw [← hRestrEq, hL04] at h1
    erw [← h1] at hDimReal hLeOrth
    erw [← h2] at hDimReal
    linarith
  refine ⟨hPlusFin, hMinusFin, hBdyFin, ?_, ?_, ?_⟩ <;> omega

theorem prolate_unique_selfAdjoint_extension_of_L0_le (lam : ℝ) (hl : 0 < lam)
    {S : L² →ₗ.[ℂ] L²}
    (hWS : prolateWMin lam ≤ S) (hS_sa : IsSelfAdjoint S)
    (hcontain : L0_analytic lam hl ≤ extensionBoundarySubmodule (prolateWMin lam) S) :
    S = boundaryExtension (prolateWMin lam) (L0_analytic lam hl) := by
  have ⟨_, _, _, _, _, hBdy8⟩ := prolate_deficiency_dimensions lam hl
  have hdim : 2 * Module.finrank ℂ (L0_analytic lam hl) =
      Module.finrank ℂ (BoundarySpace (prolateWMin lam)) := by
    rw [L0_analytic_finrank lam hl, hBdy8]
  exact unique_selfAdjoint_extension_of_isotropic_half_dim
    (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam) (prolateWMin_isClosed lam)
    (L0_analytic lam hl) (L0_analytic_isIsotropic lam hl) hdim hWS hS_sa hcontain

theorem prolate_unique_selfAdjoint_extension_of_vectors (lam : ℝ) (hl : 0 < lam)
    {S : L² →ₗ.[ℂ] L²}
    (hWS : prolateWMin lam ≤ S) (hS_sa : IsSelfAdjoint S)
    (hbp : betaPlusL2 lam ∈ S.domain)
    (hbph : betaPlusHatL2 lam ∈ S.domain)
    (hbm : betaMinusL2 lam ∈ S.domain)
    (hbmh : betaMinusHatL2 lam ∈ S.domain) :
    S = boundaryExtension (prolateWMin lam) (L0_analytic lam hl) := by
  have hcontain : L0_analytic lam hl ≤ extensionBoundarySubmodule (prolateWMin lam) S := by
    rw [L0_analytic, Submodule.span_le]
    rintro _ (rfl | rfl | rfl | rfl)
    · exact ⟨⟨betaPlusL2 lam, mem_wminAdjoint_of_wmax (betaPlusL2_mem_WMax lam hl)⟩,
        hbp, rfl⟩
    · exact ⟨⟨betaPlusHatL2 lam, mem_wminAdjoint_of_wmax (betaPlusHatL2_mem_WMax lam hl)⟩,
        hbph, rfl⟩
    · exact ⟨⟨betaMinusL2 lam, mem_wminAdjoint_of_wmax (betaMinusL2_mem_WMax lam hl)⟩,
        hbm, rfl⟩
    · exact ⟨⟨betaMinusHatL2 lam, mem_wminAdjoint_of_wmax (betaMinusHatL2_mem_WMax lam hl)⟩,
        hbmh, rfl⟩
  exact prolate_unique_selfAdjoint_extension_of_L0_le lam hl hWS hS_sa hcontain

private theorem prolateTimeProj_memLp (lam : ℝ) (u : L²) :
    MemLp ((Set.Icc (-lam) lam).indicator (u : ℝ → ℂ)) 2 volume :=
  (MeasureTheory.Lp.memLp u).mono
    ((MeasureTheory.Lp.memLp u).aestronglyMeasurable.indicator measurableSet_Icc)
    (Filter.Eventually.of_forall fun _ => norm_indicator_le_norm_self _ _)

/-- Time-limiting projection `P_λ : u ↦ 1_{[-λ, λ]} u` on `L²(ℝ)`. -/
def prolateTimeProj (lam : ℝ) (u : L²) : L² :=
  MemLp.toLp ((Set.Icc (-lam) lam).indicator (u : ℝ → ℂ))
    (prolateTimeProj_memLp lam u)

theorem prolateTimeProj_coeFn (lam : ℝ) (u : L²) :
    (prolateTimeProj lam u : ℝ → ℂ) =ᵐ[volume]
      (Set.Icc (-lam) lam).indicator (u : ℝ → ℂ) := by
  unfold prolateTimeProj
  exact MemLp.coeFn_toLp (prolateTimeProj_memLp lam u)

/-- Band-limiting projection `P̂_λ = 𝓕 ∘ P_λ ∘ 𝓕⁻¹` on `L²(ℝ)`. -/
def prolateBandProj (lam : ℝ) (u : L²) : L² :=
  𝓕 (prolateTimeProj lam (𝓕⁻ u))

theorem prolate_unique_selfAdjoint_extension_of_commuting_projections (lam : ℝ) (hl : 0 < lam)
    {S : L² →ₗ.[ℂ] L²}
    (hWS : prolateWMin lam ≤ S) (hS_sa : IsSelfAdjoint S)
    (hP_dom : ∀ u ∈ S.domain, prolateTimeProj lam u ∈ S.domain)
    (hPhat_dom : ∀ u ∈ S.domain, prolateBandProj lam u ∈ S.domain) :
    S = boundaryExtension (prolateWMin lam) (L0_analytic lam hl) := by
  let b : ContDiffBump (0 : ℝ) := ⟨lam, 2 * lam, hl, by linarith⟩
  let f1_fun : ℝ → ℂ := fun x => (b x : ℂ)
  have hf1_cd : ContDiff ℝ (⊤ : ℕ∞) f1_fun := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hf1_supp : HasCompactSupport f1_fun := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (2 * lam)) ?_
    intro x hx
    by_contra hnot
    apply hx
    have hdist : 2 * lam ≤ dist x 0 := by
      rw [Metric.mem_closedBall, not_le] at hnot
      exact hnot.le
    simp [f1_fun, b.zero_of_le_dist hdist]
  let f1 : 𝓢 := hf1_supp.toSchwartzMap hf1_cd
  let xMulCLM : 𝓢 →L[ℂ] 𝓢 := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ))
  have hxMul_apply : ∀ (f : 𝓢) (x : ℝ), xMulCLM f x = (x : ℂ) * f x := by
    intro f x
    have ht : (fun y : ℝ => (y : ℂ)).HasTemperateGrowth := by fun_prop
    change (SchwartzMap.smulLeftCLM ℂ (fun y : ℝ => (y : ℂ)) f) x = (x : ℂ) * f x
    rw [SchwartzMap.smulLeftCLM_apply_apply ht]
    simp [smul_eq_mul]
  let f2 : 𝓢 := xMulCLM f1
  have hf1_mem : schwartzToL2 f1 ∈ S.domain := by
    apply hWS.1; apply (prolateCore_le_WMin lam).1
    rw [prolateCore_domain_eq]; exact LinearMap.mem_range.mpr ⟨f1, rfl⟩
  have hf2_mem : schwartzToL2 f2 ∈ S.domain := by
    apply hWS.1; apply (prolateCore_le_WMin lam).1
    rw [prolateCore_domain_eq]; exact LinearMap.mem_range.mpr ⟨f2, rfl⟩
  have hf1_fourier_mem : schwartzToL2 (𝓕 f1) ∈ S.domain := by
    apply hWS.1; apply (prolateCore_le_WMin lam).1
    rw [prolateCore_domain_eq]; exact LinearMap.mem_range.mpr ⟨𝓕 f1, rfl⟩
  have hf2_fourier_mem : schwartzToL2 (𝓕 f2) ∈ S.domain := by
    apply hWS.1; apply (prolateCore_le_WMin lam).1
    rw [prolateCore_domain_eq]; exact LinearMap.mem_range.mpr ⟨𝓕 f2, rfl⟩
  have hP_f1 : prolateTimeProj lam (schwartzToL2 f1) = betaPlusL2 lam := by
    apply MeasureTheory.Lp.ext
    have h1 := prolateTimeProj_coeFn lam (schwartzToL2 f1)
    have h2 : (schwartzToL2 f1 : ℝ → ℂ) =ᵐ[volume] fun x => f1 x := f1.coeFn_toLp 2 volume
    have h3 : (betaPlusL2 lam : ℝ → ℂ) =ᵐ[volume]
        (Set.Icc (-lam) lam).indicator (fun _ => (1 : ℂ)) := betaPlusL2_coeFn lam
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx1, hx3]
    by_cases hx : x ∈ Set.Icc (-lam) lam
    · simp only [Set.indicator_of_mem hx, hx2]
      have hball : x ∈ Metric.closedBall (0 : ℝ) b.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]; exact hx
      have hone : b x = 1 := b.one_of_mem_closedBall hball
      change f1_fun x = 1
      simp [f1_fun, hone]
    · simp [Set.indicator_of_notMem hx]
  have hP_f2 : prolateTimeProj lam (schwartzToL2 f2) = betaMinusL2 lam := by
    apply MeasureTheory.Lp.ext
    have h1 := prolateTimeProj_coeFn lam (schwartzToL2 f2)
    have h2 : (schwartzToL2 f2 : ℝ → ℂ) =ᵐ[volume] fun x => f2 x := f2.coeFn_toLp 2 volume
    have h3 : (betaMinusL2 lam : ℝ → ℂ) =ᵐ[volume]
        (Set.Icc (-lam) lam).indicator (fun x : ℝ => (x : ℂ)) := betaMinusL2_coeFn lam
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx1, hx3]
    by_cases hx : x ∈ Set.Icc (-lam) lam
    · simp only [Set.indicator_of_mem hx, hx2]
      have hball : x ∈ Metric.closedBall (0 : ℝ) b.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]; exact hx
      have hone : b x = 1 := b.one_of_mem_closedBall hball
      rw [hxMul_apply]
      change (x : ℂ) * f1_fun x = (x : ℂ)
      simp [f1_fun, hone]
    · simp [Set.indicator_of_notMem hx]
  have hPhat_f1 : prolateBandProj lam (schwartzToL2 (𝓕 f1)) = betaPlusHatL2 lam := by
    unfold prolateBandProj betaPlusHatL2
    have hinv : 𝓕⁻ (schwartzToL2 (𝓕 f1)) = schwartzToL2 f1 := by
      change 𝓕⁻ ((𝓕 f1).toLp 2 volume) = f1.toLp 2 volume
      rw [← SchwartzMap.toLp_fourier_eq]
      exact FourierTransform.fourierInv_fourier_eq (f1.toLp 2 volume)
    rw [hinv, hP_f1]
  have hPhat_f2 : prolateBandProj lam (schwartzToL2 (𝓕 f2)) = betaMinusHatL2 lam := by
    unfold prolateBandProj betaMinusHatL2
    have hinv : 𝓕⁻ (schwartzToL2 (𝓕 f2)) = schwartzToL2 f2 := by
      change 𝓕⁻ ((𝓕 f2).toLp 2 volume) = f2.toLp 2 volume
      rw [← SchwartzMap.toLp_fourier_eq]
      exact FourierTransform.fourierInv_fourier_eq (f2.toLp 2 volume)
    rw [hinv, hP_f2]
  exact prolate_unique_selfAdjoint_extension_of_vectors lam hl hWS hS_sa
    (hP_f1 ▸ hP_dom _ hf1_mem) (hPhat_f1 ▸ hPhat_dom _ hf1_fourier_mem)
    (hP_f2 ▸ hP_dom _ hf2_mem) (hPhat_f2 ▸ hPhat_dom _ hf2_fourier_mem)

end InfoGeometry.Canonical.ProlateDeficiencyDimension

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.MeasureTheory.Measure.Complex
import InfoGeometry.OperatorAlgebra.LinearPMapClosureAndPolar
import InfoGeometry.OperatorAlgebra.UnboundedHilbertResolventAndC0GroupWitness
import InfoGeometry.OperatorAlgebra.UnboundedHilbertStrongGenerator

set_option autoImplicit false

/-!
# Strongly Continuous 1-Parameter Unitary Groups and Stone Generator Theory

1. **Real `H_lp` Witness Bridge:** connects `unboundedStrongGenerator` / `R_unb` to `LinearPMap`.
2. **Hille–Yosida Bochner Resolvent & Forward Stone Theorem:** for any strongly continuous
   1-parameter unitary group `IsC0UnitaryGroup U`, constructs `resolvent U hU lam hlam`,
   proves `‖resolvent U hU lam hlam‖ ≤ λ⁻¹`, left/right inverse laws on `coreDomain`,
   the resolvent identity, density of `coreDomain`, and `IsSelfAdjoint (generator U hU)`.
3. **`BUCKET 3` Stone PVM Converse Contract:** `IsRealSpectralPVM`, `pvmDiagonalMeasure`,
   and `StoneTheoremPVMBoundary`.
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.UnitaryGroupStoneGenerator

open scoped InnerProductSpace ComplexConjugate Topology
open Filter MeasureTheory Set
open InfoGeometry.OperatorAlgebra.LinearPMapClosureAndPolar

section RealWitnessBridge

open InfoGeometry.OperatorAlgebra.UnboundedHilbertResolventAndC0GroupWitness
open InfoGeometry.OperatorAlgebra.TripotentUnboundedResolventFlow

/-- Convert a real `C0GroupGenerator H` into `H →ₗ.[ℝ] H`. -/
def realGeneratorToLinearPMap {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (G : C0GroupGenerator H) : H →ₗ.[ℝ] H := ⟨G.D_K, G.K⟩

theorem unboundedStrongGenerator_hasDenseDomain :
    HasDenseDomain (realGeneratorToLinearPMap unboundedStrongGenerator) := D_max_dense

theorem unboundedStrongGenerator_skewFormalAdjoint :
    (-(realGeneratorToLinearPMap unboundedStrongGenerator)).IsFormalAdjoint
      (realGeneratorToLinearPMap unboundedStrongGenerator) := by
  intro ⟨x, hx⟩ ⟨y, hy⟩
  change ⟪-(K_max ⟨x, hx⟩), y⟫_ℝ = ⟪x, K_max ⟨y, hy⟩⟫_ℝ
  rw [inner_neg_left]
  linarith [K_max_skew_symmetric ⟨x, hx⟩ ⟨y, hy⟩]

theorem unboundedStrongGenerator_isClosable :
    (realGeneratorToLinearPMap unboundedStrongGenerator).IsClosable :=
  isClosable_of_exists_dense_formalAdjoint unboundedStrongGenerator_hasDenseDomain
    ⟨-(realGeneratorToLinearPMap unboundedStrongGenerator),
      unboundedStrongGenerator_hasDenseDomain, unboundedStrongGenerator_skewFormalAdjoint⟩

theorem unboundedResolvent_inverse_laws (x : H_lp) :
    (R_unb x : H_lp) - K_max ⟨R_unb x, R_unb_in_D_max x⟩ = x ∧
      (∀ hx0 : x ∈ D_max, R_unb (x - K_max ⟨x, hx0⟩) = x) :=
  ⟨R_unb_sub_K_apply x, fun hx0 => R_unb_sub_K_apply' x hx0⟩

end RealWitnessBridge

section C0UnitaryAndGenerator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Strongly continuous 1-parameter unitary group `U : ℝ → (H ≃ₗᵢ[ℂ] H)`. -/
def IsC0UnitaryGroup (U : ℝ → (H ≃ₗᵢ[ℂ] H)) : Prop :=
  U 0 = LinearIsometryEquiv.refl ℂ H ∧
    (∀ s t : ℝ, U (s + t) = (U s).trans (U t)) ∧
    (∀ x : H, Continuous (fun t : ℝ => U t x))

lemma U_zero_apply {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsC0UnitaryGroup U) (x : H) : U 0 x = x := by rw [hU.1]; rfl

lemma U_add_apply {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsC0UnitaryGroup U) (s t : ℝ) (x : H) :
    U (s + t) x = U s (U t x) := by have h := congrArg (fun e : H ≃ₗᵢ[ℂ] H => e x) (hU.2.1 t s); rwa [add_comm] at h

lemma U_neg_apply {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsC0UnitaryGroup U) (t : ℝ) (x : H) :
    U (-t) (U t x) = x := by rw [← U_add_apply hU (-t) t x, neg_add_cancel, U_zero_apply hU]

lemma U_isometry (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (t : ℝ) (x : H) : ‖U t x‖ = ‖x‖ := (U t).norm_map x

lemma U_adjoint_eq_symm [CompleteSpace H] {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsC0UnitaryGroup U) (t : ℝ) :
    ContinuousLinearMap.adjoint (U t).toLinearIsometry.toContinuousLinearMap =
      (U (-t)).toLinearIsometry.toContinuousLinearMap := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y; change ⟪U (-t) x, y⟫_ℂ = ⟪x, U t y⟫_ℂ
  calc ⟪U (-t) x, y⟫_ℂ = ⟪U t (U (-t) x), U t y⟫_ℂ := ((U t).inner_map_map _ _).symm
    _ = ⟪x, U t y⟫_ℂ := by rw [← U_add_apply hU t (-t) x, add_neg_cancel, U_zero_apply hU]

lemma isC0UnitaryGroup_rev {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsC0UnitaryGroup U) :
    IsC0UnitaryGroup (fun t => U (-t)) := by
  refine ⟨by simpa using hU.1, fun s t => ?_, fun x => (hU.2.2 x).comp continuous_neg⟩
  ext x; change U (-(s + t)) x = U (-t) (U (-s) x); rw [neg_add, add_comm (-s) (-t), U_add_apply hU]

/-- Differentiable core domain of `U`: vectors `x` where `t ↦ U t x` is differentiable at `0`. -/
def coreDomain (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (hU : IsC0UnitaryGroup U) : Submodule ℂ H where
  carrier := {x | ∃ v : H, HasDerivAt (fun t : ℝ => U t x) v 0}
  zero_mem' := ⟨0, (hasDerivAt_const (0 : ℝ) ((U 0) (0 : H))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => show U t 0 = U 0 0 by rw [map_zero, hU.1]; rfl)⟩
  add_mem' := fun ⟨vx, hx⟩ ⟨vy, hy⟩ => ⟨vx + vy, by
    convert hx.add hy using 1; ext t; simp only [Pi.add_apply, map_add]⟩
  smul_mem' := fun c _ ⟨vx, hx⟩ => ⟨c • vx, by
    convert hx.const_smul c using 1; ext t; simp only [Pi.smul_apply, map_smul]⟩

/-- Skew-adjoint infinitesimal generator `K` on `coreDomain U hU`. -/
def skewGenerator (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (hU : IsC0UnitaryGroup U) : H →ₗ.[ℂ] H where
  domain := coreDomain U hU
  toFun :=
    { toFun := fun x => Classical.choose x.2
      map_add' := fun x y => (Classical.choose_spec (x + y).2).unique (by
        convert (Classical.choose_spec x.2).add (Classical.choose_spec y.2) using 1
        ext t; simp only [Pi.add_apply, Submodule.coe_add, map_add])
      map_smul' := fun c x => (Classical.choose_spec (c • x).2).unique (by
        convert (Classical.choose_spec x.2).const_smul c using 1
        ext t; simp only [Pi.smul_apply, Submodule.coe_smul, map_smul]) }

lemma hasDerivAt_skewGenerator (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (hU : IsC0UnitaryGroup U) (x : coreDomain U hU) :
    HasDerivAt (fun t : ℝ => U t x.1) (skewGenerator U hU x) 0 := Classical.choose_spec x.2

lemma hasDerivAt_orbit_of_mem_core {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsC0UnitaryGroup U)
    (x : coreDomain U hU) (t : ℝ) : HasDerivAt (fun s : ℝ => U s x.1) (U t (skewGenerator U hU x)) t := by
  have hcomp := (((U t).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt 0
    (hasDerivAt_skewGenerator U hU x)
  have hshift := hcomp.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
  rw [one_smul] at hshift
  refine hshift.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  change U s x.1 = U t (U (id s - t) x.1)
  rw [id_eq, ← U_add_apply hU t (s - t) x.1, add_sub_cancel]

theorem skewGenerator_skewSymmetric {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsC0UnitaryGroup U) (x y : coreDomain U hU) :
    ⟪skewGenerator U hU x, (y : H)⟫_ℂ + ⟪(x : H), skewGenerator U hU y⟫_ℂ = 0 := by
  have hderiv := (hasDerivAt_skewGenerator U hU x).inner ℂ (hasDerivAt_skewGenerator U hU y)
  have hconst : (fun t : ℝ => ⟪U t x.1, U t y.1⟫_ℂ) = fun _ => ⟪(x : H), (y : H)⟫_ℂ := funext fun t => (U t).inner_map_map x.1 y.1
  rw [hconst] at hderiv; have hzero := hderiv.unique (hasDerivAt_const (0 : ℝ) ⟪(x : H), (y : H)⟫_ℂ)
  rw [U_zero_apply hU, U_zero_apply hU, add_comm] at hzero; exact hzero

/-- Self-adjoint Stone generator `A := (-I) • K` satisfying `U(t) = exp (i t A)`. -/
def generator (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (hU : IsC0UnitaryGroup U) : H →ₗ.[ℂ] H := (-Complex.I) • skewGenerator U hU

theorem isSymmetric_generator {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsC0UnitaryGroup U) : IsSymmetric (generator U hU) := by
  intro x y; change ⟪(-Complex.I) • skewGenerator U hU x, (y : H)⟫_ℂ = ⟪(x : H), (-Complex.I) • skewGenerator U hU y⟫_ℂ
  rw [inner_smul_left, inner_smul_right, map_neg, Complex.conj_I, neg_neg,
    eq_neg_of_add_eq_zero_left (skewGenerator_skewSymmetric hU x y)]; ring

end C0UnitaryAndGenerator

section HilleYosidaResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma integrableOn_exp_smul_U {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsC0UnitaryGroup U)
    {lam : ℝ} (hlam : 0 < lam) (x : H) :
    IntegrableOn (fun t : ℝ => Real.exp (-lam * t) • U t x) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).mul_const ‖x‖).mono' ?_ ?_
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (hU.2.2 x)).aestronglyMeasurable
  · exact ae_of_all _ fun t => by rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, U_isometry]

/-- Bochner Hille–Yosida resolvent `R(λ) x = ∫₀^∞ e^{-λ t} U(t) x dt` for `λ > 0`. -/
def resolvent (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (hU : IsC0UnitaryGroup U) (lam : ℝ) (hlam : 0 < lam) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ t in Ioi 0, Real.exp (-lam * t) • U t x
      map_add' := fun x y => by
        simp only [map_add, smul_add]; exact integral_add (integrableOn_exp_smul_U hU hlam x) (integrableOn_exp_smul_U hU hlam y)
      map_smul' := fun c x => by
        have hc : (fun t : ℝ => Real.exp (-lam * t) • U t (c • x)) = fun t : ℝ => c • (Real.exp (-lam * t) • U t x) := by
          ext t; rw [map_smul, smul_comm]
        rw [RingHom.id_apply, hc, integral_smul] }
    lam⁻¹
    (fun x => by
      calc ‖∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) • U t x‖
          ≤ ∫ t in Ioi (0 : ℝ), ‖Real.exp (-lam * t) • U t x‖ := norm_integral_le_integral_norm _
        _ = ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * ‖x‖ := setIntegral_congr_fun measurableSet_Ioi
          fun t _ => by rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, U_isometry]
        _ = lam⁻¹ * ‖x‖ := by rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0]; simp [div_eq_mul_inv])

omit [CompleteSpace H] in
theorem norm_resolvent_le {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsC0UnitaryGroup U)
    {lam : ℝ} (hlam : 0 < lam) : ‖resolvent U hU lam hlam‖ ≤ lam⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr hlam.le) _

private lemma setIntegral_Ioi_zero_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (s : ℝ) : ∫ t in Ioi (0 : ℝ), f (s + t) = ∫ u in Ioi s, f u := by
  have h1 : (fun t => Set.indicator (Ioi (0 : ℝ)) (fun r => f (s + r)) t) =
      fun t => Set.indicator (Ioi s) f (s + t) := by
    ext t; by_cases ht : 0 < t <;> simp [Set.indicator, ht, lt_add_iff_pos_right]
  rw [← integral_indicator measurableSet_Ioi, h1, integral_add_left_eq_self,
    integral_indicator measurableSet_Ioi]

lemma U_apply_resolvent {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsC0UnitaryGroup U)
    {lam : ℝ} (hlam : 0 < lam) (x : H) (s : ℝ) :
    U s (resolvent U hU lam hlam x) =
      Real.exp (lam * s) • ∫ u in Ioi s, Real.exp (-lam * u) • U u x := by
  have hcomm := (U s).toLinearIsometry.integral_comp_comm
    (μ := volume.restrict (Ioi 0)) (fun t => Real.exp (-lam * t) • U t x)
  change U s (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) • U t x) = _
  change ∫ t in Ioi (0 : ℝ), U s (Real.exp (-lam * t) • U t x) =
    U s (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) • U t x) at hcomm
  rw [← hcomm]
  have hfun : (fun t : ℝ => U s (Real.exp (-lam * t) • U t x)) =
      fun t : ℝ => Real.exp (lam * s) • (Real.exp (-lam * (s + t)) • U (s + t) x) := by
    ext t
    change (U s).toLinearIsometry.toContinuousLinearMap (Real.exp (-lam * t) • U t x) = _
    rw [ContinuousLinearMap.map_smul_of_tower]
    change Real.exp (-lam * t) • U s (U t x) = _
    rw [← U_add_apply hU s t x, smul_smul, ← Real.exp_add]; congr 2; ring
  rw [hfun, integral_smul]
  congr 1
  exact setIntegral_Ioi_zero_shift (fun u => Real.exp (-lam * u) • U u x) s

lemma resolvent_mem_coreDomain_and_eq {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsC0UnitaryGroup U)
    {lam : ℝ} (hlam : 0 < lam) (x : H) :
    ∃ hx : resolvent U hU lam hlam x ∈ coreDomain U hU,
      lam • (resolvent U hU lam hlam x) -
        skewGenerator U hU ⟨resolvent U hU lam hlam x, hx⟩ = x := by
  let g : ℝ → H := fun u => Real.exp (-lam * u) • U u x
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul (hU.2.2 x)
  have hg_int_s : ∀ s : ℝ, IntegrableOn g (Ioi s) := fun s =>
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) s).mul_const ‖x‖).mono'
      hg_cont.aestronglyMeasurable (ae_of_all _ fun u => by
        dsimp [g]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, U_isometry])
  let F : ℝ → H := fun s => ∫ u in Ioi s, g u
  have hF_eq : ∀ s : ℝ, F s = resolvent U hU lam hlam x - ∫ u in (0 : ℝ)..s, g u := fun s => by
    have hsub := intervalIntegral.integral_Ioi_sub_Ioi' (hg_int_s 0) (hg_int_s s)
    exact eq_sub_of_add_eq' (eq_add_of_sub_eq hsub).symm
  have hIntDeriv := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 0)
    (hg_cont.stronglyMeasurableAtFilter volume (𝓝 0)) hg_cont.continuousAt
  have hF_deriv : HasDerivAt F (-x) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (resolvent U hU lam hlam x)).sub hIntDeriv
    rw [zero_sub, show g 0 = x by simp [g, U_zero_apply hU]] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall hF_eq)
  have hexp_deriv : HasDerivAt (fun s : ℝ => Real.exp (lam * s)) lam 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul lam).exp
  have hprod_deriv : HasDerivAt (fun s : ℝ => U s (resolvent U hU lam hlam x))
      (lam • resolvent U hU lam hlam x - x) 0 := by
    have h : HasDerivAt (fun s : ℝ => Real.exp (lam * s) • F s)
        (lam • resolvent U hU lam hlam x - x) 0 := by
      refine (hexp_deriv.smul hF_deriv).congr_deriv ?_
      simp only [mul_zero, Real.exp_zero, one_smul, sub_eq_add_neg]
      change -x + lam • resolvent U hU lam hlam x = lam • resolvent U hU lam hlam x + -x
      abel
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (U_apply_resolvent hU hlam x))
  have hx : resolvent U hU lam hlam x ∈ coreDomain U hU := ⟨_, hprod_deriv⟩
  refine ⟨hx, ?_⟩
  have hgen : (skewGenerator U hU ⟨resolvent U hU lam hlam x, hx⟩ : H) =
      lam • resolvent U hU lam hlam x - x :=
    (hasDerivAt_skewGenerator U hU ⟨resolvent U hU lam hlam x, hx⟩).unique hprod_deriv
  erw [hgen]
  abel

theorem resolvent_mem_coreDomain {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsC0UnitaryGroup U)
    {lam : ℝ} (hlam : 0 < lam) (x : H) : resolvent U hU lam hlam x ∈ coreDomain U hU :=
  (resolvent_mem_coreDomain_and_eq hU hlam x).1

theorem sub_skewGenerator_resolvent {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsC0UnitaryGroup U)
    {lam : ℝ} (hlam : 0 < lam) (x : H) :
    lam • (resolvent U hU lam hlam x) -
        skewGenerator U hU ⟨resolvent U hU lam hlam x, resolvent_mem_coreDomain hU hlam x⟩ = x :=
  (resolvent_mem_coreDomain_and_eq hU hlam x).2

theorem resolvent_sub_skewGenerator {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsC0UnitaryGroup U)
    {lam : ℝ} (hlam : 0 < lam) (y : coreDomain U hU) :
    resolvent U hU lam hlam (lam • (y : H) - skewGenerator U hU y) = y := by
  let h : ℝ → H := fun t => Real.exp (-lam * t) • U t y.1
  let h' : ℝ → H := fun t => -(Real.exp (-lam * t) • U t (lam • y.1 - skewGenerator U hU y))
  have h_cont : ContinuousWithinAt h (Ici 0) 0 :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (hU.2.2 y.1)).continuousWithinAt
  have h_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h (h' t) t := fun t _ => by
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-lam * s)) (-lam * Real.exp (-lam * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-lam)).exp
    refine (hexp.smul (hasDerivAt_orbit_of_mem_core hU y t)).congr_deriv ?_
    dsimp [h']; let v : H := skewGenerator U hU y
    change Real.exp (-lam * t) • U t v + (-lam * Real.exp (-lam * t)) • U t y.1 =
      -(Real.exp (-lam * t) • (U t).toLinearIsometry.toContinuousLinearMap (lam • y.1 - v))
    rw [map_sub, ContinuousLinearMap.map_smul_of_tower]
    change Real.exp (-lam * t) • U t v + (-lam * Real.exp (-lam * t)) • U t y.1 =
      -(Real.exp (-lam * t) • (lam • U t y.1 - U t v))
    rw [smul_sub, smul_smul, mul_comm (Real.exp (-lam * t)) lam, neg_sub, sub_eq_add_neg,
      ← neg_smul, show -lam * Real.exp (-lam * t) = -(lam * Real.exp (-lam * t)) by ring]
  have h_tendsto : Tendsto h atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun t : ℝ => ‖h t‖) = fun t => Real.exp (-lam * t) * ‖y.1‖ := by
      ext t; dsimp [h]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, U_isometry]
    rw [hnorm]
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hlam) tendsto_id)).mul_const ‖y.1‖
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto h_cont h_deriv
    (MeasureTheory.Integrable.neg (integrableOn_exp_smul_U hU hlam (lam • y.1 - skewGenerator U hU y))) h_tendsto
  rw [show h 0 = y.1 by simp [h, U_zero_apply hU], zero_sub] at hint
  have hneg : ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) • U t (lam • y.1 - skewGenerator U hU y) =
      -(∫ t in Ioi (0 : ℝ), h' t) := by dsimp [h']; rw [integral_neg, neg_neg]
  change ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) • U t (lam • y.1 - skewGenerator U hU y) = y.1
  rw [hneg, hint, neg_neg]

theorem resolvent_identity {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsC0UnitaryGroup U)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    (mu - lam) • (resolvent U hU mu hmu ∘L resolvent U hU lam hlam) =
      resolvent U hU lam hlam - resolvent U hU mu hmu := by
  ext x
  let y : coreDomain U hU := ⟨resolvent U hU lam hlam x, resolvent_mem_coreDomain hU hlam x⟩
  have hy_mu := resolvent_sub_skewGenerator hU hmu y
  have hsplit : mu • (y : H) - skewGenerator U hU y = x + (mu - lam) • (y : H) := by
    rw [← sub_skewGenerator_resolvent hU hlam x, sub_smul]; abel
  rw [hsplit, map_add, ContinuousLinearMap.map_smul_of_tower] at hy_mu
  exact eq_sub_of_add_eq' hy_mu

theorem tendsto_smul_resolvent {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsC0UnitaryGroup U) (x : H) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) • resolvent U hU ((n : ℝ) + 1) (by positivity) x)
      atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.continuousAt_iff.mp (hU.2.2 x).continuousAt) (ε / 2) (by linarith)
  let δ₂ : ℝ := δ / 2
  have hδ₂_pos : 0 < δ₂ := half_pos hδ_pos
  have hev : ∀ᶠ n : ℕ in atTop, 2 * ‖x‖ * Real.exp (-(((n : ℝ) + 1) * δ₂)) < ε / 2 := by
    have harg : Tendsto (fun n : ℕ => (-δ₂) * ((n : ℝ) + 1)) atTop atBot :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg (neg_lt_zero.mpr hδ₂_pos)
    have hexp : Tendsto (fun n : ℕ => 2 * ‖x‖ * Real.exp (-(((n : ℝ) + 1) * δ₂))) atTop (𝓝 0) := by
      simpa [mul_comm] using (Real.tendsto_exp_atBot.comp harg).const_mul (2 * ‖x‖)
    exact hexp.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun n hn => ?_⟩
  let lam : ℝ := (n : ℝ) + 1
  have hlam : 0 < lam := by positivity
  have hint_exp := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).const_mul lam
  have hunit_sc : ∫ t in Ioi (0 : ℝ), lam * Real.exp (-lam * t) = 1 := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0, mul_zero, Real.exp_zero]
    field_simp [hlam.ne']
  have hint_diff : IntegrableOn (fun t : ℝ => (lam * Real.exp (-lam * t)) • (U t x - x)) (Ioi 0) :=
    ((MeasureTheory.Integrable.smul lam (integrableOn_exp_smul_U hU hlam x)).sub
      (MeasureTheory.Integrable.smul_const hint_exp x)).congr
      (ae_of_all _ fun t => by dsimp; simp only [smul_sub, mul_smul])
  have hdiff_eq : lam • resolvent U hU lam hlam x - x =
      ∫ t in Ioi (0 : ℝ), (lam * Real.exp (-lam * t)) • (U t x - x) := by
    have hsmul : lam • resolvent U hU lam hlam x =
        ∫ t in Ioi (0 : ℝ), (lam • fun s => Real.exp (-lam * s) • U s x) t := by
      change lam • (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) • U t x) = _
      exact (integral_smul lam _).symm
    have hx_int : x = ∫ t in Ioi (0 : ℝ), (lam * Real.exp (-lam * t)) • x := by
      rw [integral_smul_const, hunit_sc, one_smul]
    rw [hsmul]; nth_rw 2 [hx_int]
    rw [← integral_sub (MeasureTheory.Integrable.smul lam (integrableOn_exp_smul_U hU hlam x))
      (MeasureTheory.Integrable.smul_const hint_exp x)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by dsimp; simp only [smul_sub, mul_smul]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hdiff_eq,
    ← Ioc_union_Ioi_eq_Ioi hδ₂_pos.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (MeasureTheory.IntegrableOn.mono_set hint_diff Ioc_subset_Ioi_self)
      (MeasureTheory.IntegrableOn.mono_set hint_diff (Ioi_subset_Ioi hδ₂_pos.le))]
  have hbound1 : ‖∫ t in Ioc 0 δ₂, (lam * Real.exp (-lam * t)) • (U t x - x)‖ ≤ ε / 2 := by
    calc ‖∫ t in Ioc 0 δ₂, (lam * Real.exp (-lam * t)) • (U t x - x)‖
        ≤ ∫ t in Ioc 0 δ₂, ‖(lam * Real.exp (-lam * t)) • (U t x - x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioc 0 δ₂, (lam * Real.exp (-lam * t)) * (ε / 2) := by
        refine setIntegral_mono_on
          (MeasureTheory.IntegrableOn.mono_set hint_diff Ioc_subset_Ioi_self).norm
          ((MeasureTheory.IntegrableOn.mono_set hint_exp Ioc_subset_Ioi_self).mul_const (ε / 2))
          measurableSet_Ioc fun t ht => ?_
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hlam.le (Real.exp_pos _).le)]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hlam.le (Real.exp_pos _).le)
        have hux := hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans_lt (half_lt_self hδ_pos))
        rw [U_zero_apply hU, dist_eq_norm] at hux; exact hux.le
      _ ≤ ε / 2 := by
        rw [integral_mul_const]
        have hsub : ∫ t in Ioc 0 δ₂, lam * Real.exp (-lam * t) ≤ ∫ t in Ioi (0 : ℝ), lam * Real.exp (-lam * t) :=
          setIntegral_mono_set hint_exp (ae_of_all _ fun t => mul_nonneg hlam.le (Real.exp_pos _).le)
            (LE.le.eventuallySubset Ioc_subset_Ioi_self)
        nlinarith [hsub, hunit_sc]
  have hbound2 : ‖∫ t in Ioi δ₂, (lam * Real.exp (-lam * t)) • (U t x - x)‖ < ε / 2 := by
    have hle : ‖∫ t in Ioi δ₂, (lam * Real.exp (-lam * t)) • (U t x - x)‖ ≤
        ∫ t in Ioi δ₂, (lam * Real.exp (-lam * t)) * (2 * ‖x‖) := by
      calc ‖∫ t in Ioi δ₂, (lam * Real.exp (-lam * t)) • (U t x - x)‖
          ≤ ∫ t in Ioi δ₂, ‖(lam * Real.exp (-lam * t)) • (U t x - x)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioi δ₂, (lam * Real.exp (-lam * t)) * (2 * ‖x‖) := by
          refine setIntegral_mono_on
            (MeasureTheory.IntegrableOn.mono_set hint_diff (Ioi_subset_Ioi hδ₂_pos.le)).norm
            (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) δ₂).const_mul lam).mul_const (2 * ‖x‖))
            measurableSet_Ioi fun t _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hlam.le (Real.exp_pos _).le)]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hlam.le (Real.exp_pos _).le)
          calc ‖U t x - x‖ ≤ ‖U t x‖ + ‖x‖ := norm_sub_le _ _
            _ = 2 * ‖x‖ := by rw [U_isometry]; ring
    rw [integral_mul_const, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) δ₂] at hle
    have heval : lam * (-Real.exp (-lam * δ₂) / -lam) * (2 * ‖x‖) = 2 * ‖x‖ * Real.exp (-(lam * δ₂)) := by
      rw [neg_mul]; field_simp [hlam.ne']
    rw [heval] at hle; exact hle.trans_lt (hN n hn)
  have hsum_le := norm_add_le (∫ t in Ioc 0 δ₂, (lam * Real.exp (-lam * t)) • (U t x - x))
    (∫ t in Ioi δ₂, (lam * Real.exp (-lam * t)) • (U t x - x))
  linarith [hsum_le, hbound1, hbound2]

theorem dense_coreDomain {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsC0UnitaryGroup U) :
    HasDenseDomain (generator U hU) := by
  rw [HasDenseDomain, Metric.dense_iff]; intro x r hr
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_smul_resolvent hU x) r hr
  exact ⟨((N : ℝ) + 1) • resolvent U hU ((N : ℝ) + 1) (by positivity) x, hN N le_rfl,
    Submodule.smul_mem _ _ (resolvent_mem_coreDomain hU (by positivity) x)⟩

/-- Forward Stone's Theorem: `generator U hU` is densely defined and self-adjoint. -/
theorem isSelfAdjoint_generator {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsC0UnitaryGroup U) :
    IsSelfAdjoint (generator U hU) := by
  refine isSelfAdjoint_of_surjective_add_sub_I (isSymmetric_generator hU) (dense_coreDomain hU)
    (fun φ => ?_) (fun φ => ?_)
  · let ψ := resolvent U hU 1 zero_lt_one ((-Complex.I) • φ)
    have hψ := resolvent_mem_coreDomain hU zero_lt_one ((-Complex.I) • φ)
    refine ⟨⟨ψ, hψ⟩, ?_⟩
    have hsub := sub_skewGenerator_resolvent hU zero_lt_one ((-Complex.I) • φ); rw [one_smul] at hsub
    change (-Complex.I) • skewGenerator U hU ⟨ψ, hψ⟩ + Complex.I • ψ = φ
    have halg : (-Complex.I) • (skewGenerator U hU ⟨ψ, hψ⟩ : H) + Complex.I • ψ =
        Complex.I • (ψ - skewGenerator U hU ⟨ψ, hψ⟩) := by rw [smul_sub, neg_smul]; abel
    erw [halg, hsub, smul_smul]; simp
  · have hrev := isC0UnitaryGroup_rev hU
    let ψ := resolvent (fun t => U (-t)) hrev 1 zero_lt_one (Complex.I • φ)
    have hψ_rev := resolvent_mem_coreDomain hrev zero_lt_one (Complex.I • φ)
    have hderiv : HasDerivAt (fun t : ℝ => U t ψ) (-skewGenerator (fun t => U (-t)) hrev ⟨ψ, hψ_rev⟩) 0 := by
      have hc := (hasDerivAt_skewGenerator (fun t => U (-t)) hrev ⟨ψ, hψ_rev⟩).scomp_of_eq
        (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) neg_zero.symm
      rw [neg_one_smul] at hc; exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)
    have hψ : ψ ∈ coreDomain U hU := ⟨_, hderiv⟩
    have hK_eq := (hasDerivAt_skewGenerator U hU ⟨ψ, hψ⟩).unique hderiv
    have hsub := sub_skewGenerator_resolvent hrev zero_lt_one (Complex.I • φ); rw [one_smul] at hsub
    refine ⟨⟨ψ, hψ⟩, ?_⟩
    change (-Complex.I) • skewGenerator U hU ⟨ψ, hψ⟩ - Complex.I • ψ = φ
    have halg : (-Complex.I) • (skewGenerator U hU ⟨ψ, hψ⟩ : H) - Complex.I • ψ =
        (-Complex.I) • (ψ - skewGenerator (fun t => U (-t)) hrev ⟨ψ, hψ_rev⟩) := by
      erw [hK_eq]
      simp only [smul_neg, smul_sub, neg_smul, neg_neg, sub_neg_eq_add]; rw [sub_eq_add_neg, add_comm]
    rw [halg, hsub, smul_smul]; simp

theorem isClosed_generator {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsC0UnitaryGroup U) :
    (generator U hU).IsClosed :=
  (isSelfAdjoint_generator hU).isClosed

end HilleYosidaResolvent

section Bucket3StoneConverse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Predicate characterizing a projection-valued measure (PVM) on `ℝ` valued in `H →WOT[ℂ] H`. -/
def IsRealSpectralPVM (E : MeasureTheory.VectorMeasure ℝ (H →WOT[ℂ] H)) : Prop :=
  (∀ w : Set ℝ, IsStarProjection (E w).toCLM) ∧
    (∀ ⦃w₁ w₂ : Set ℝ⦄, MeasurableSet w₁ → MeasurableSet w₂ → E (w₁ ∩ w₂) = E w₁ * E w₂) ∧
    E Set.univ = 1

private lemma pvm_inner_self_eq_norm_sq {E : MeasureTheory.VectorMeasure ℝ (H →WOT[ℂ] H)}
    (hE : IsRealSpectralPVM E) (w : Set ℝ) (x : H) :
    ⟪x, (E w).toCLM x⟫_ℂ = ((‖(E w).toCLM x‖ ^ 2 : ℝ) : ℂ) := by
  have hp : IsStarProjection (E w).toCLM := hE.1 w
  have hsa : ContinuousLinearMap.adjoint (E w).toCLM = (E w).toCLM := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact hp.isSelfAdjoint.star_eq
  calc ⟪x, (E w).toCLM x⟫_ℂ = ⟪x, ((E w).toCLM * (E w).toCLM) x⟫_ℂ := by rw [hp.isIdempotentElem]
    _ = ⟪ContinuousLinearMap.adjoint (E w).toCLM x, (E w).toCLM x⟫_ℂ := by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_left]
    _ = ((‖(E w).toCLM x‖ ^ 2 : ℝ) : ℂ) := by
      rw [hsa, inner_self_eq_norm_sq_to_K]; simp

/-- Diagonal spectral measure `w ↦ ‖E(w) x‖²` induced by a `RealSpectralPVM`. -/
def pvmDiagonalMeasure (E : MeasureTheory.VectorMeasure ℝ (H →WOT[ℂ] H))
    (hE : IsRealSpectralPVM E) (x : H) : MeasureTheory.Measure ℝ :=
  MeasureTheory.Measure.ofMeasurable
    (fun w _ => ENNReal.ofReal (‖(E w).toCLM x‖ ^ 2))
    (by simp [MeasureTheory.VectorMeasure.empty])
    (fun f hf hd => by
      let diagHom : (H →WOT[ℂ] H) →+ ℂ :=
        { toFun := fun T => ⟪x, T x⟫_ℂ, map_zero' := by simp
          map_add' := fun A B => by change ⟪x, A x + B x⟫_ℂ = ⟪x, A x⟫_ℂ + ⟪x, B x⟫_ℂ; rw [inner_add_right] }
      have hsum_wot : HasSum (fun i => ⟪x, (E (f i)).toCLM x⟫_ℂ) ⟪x, (E (⋃ i, f i)).toCLM x⟫_ℂ :=
        (E.hasSum_of_disjoint_iUnion hf hd).map diagHom (ContinuousLinearMapWOT.continuous_inner_apply continuous_id x x)
      have hsum_c : HasSum (fun i => ((‖(E (f i)).toCLM x‖ ^ 2 : ℝ) : ℂ)) ((‖(E (⋃ i, f i)).toCLM x‖ ^ 2 : ℝ) : ℂ) := by
        simpa only [pvm_inner_self_eq_norm_sq hE] using hsum_wot
      have hsum_r : HasSum (fun i => ‖(E (f i)).toCLM x‖ ^ 2) (‖(E (⋃ i, f i)).toCLM x‖ ^ 2) := by
        convert hsum_c.map Complex.reAddGroupHom Complex.continuous_re using 1
        · ext i; rfl
        · rfl
      rw [← hsum_r.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum_r.summable])

/-- `BUCKET 3` boundary contract: converse of Stone's theorem via PVM spectral measures on `ℝ`. -/
def StoneTheoremPVMBoundary (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] : Prop :=
  ∀ A : H →ₗ.[ℂ] H, IsSelfAdjoint A →
    ∃ (E : MeasureTheory.VectorMeasure ℝ (H →WOT[ℂ] H)) (hE : IsRealSpectralPVM E)
      (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (hU : IsC0UnitaryGroup U), generator U hU = A ∧ ∀ (t : ℝ) (x : H),
        ⟪x, U t x⟫_ℂ = ∫ lam : ℝ, Complex.exp (Complex.I * (t : ℂ) * (lam : ℂ)) ∂(pvmDiagonalMeasure E hE x)

end Bucket3StoneConverse

end InfoGeometry.OperatorAlgebra.UnitaryGroupStoneGenerator

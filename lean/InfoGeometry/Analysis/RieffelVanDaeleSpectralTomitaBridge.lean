/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Modular.RieffelVanDaeleLongoCuttingGraph
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option autoImplicit false

/-!
# Spectral Construction of Tomita's `Δ` and `Δ^{it}` from `B = P + Q - 1`

This module provides the spectral / continuous-functional-calculus construction of the positive
self-adjoint modular operator `Δ = (1 - B)(1 + B)⁻¹` and its strongly continuous unitary
one-parameter modular group `Δ^{it}` (`modularFlow`) from any self-adjoint contraction
`B : H →L[ℂ] H` (`IsSelfAdjoint B`, `‖B‖ ≤ 1`, `Function.Injective (1 + B)`,
`Function.Injective (1 - B)`), **without any spectral-gap assumption** on `B` or
`R = (2⁻¹ : ℝ) • (1 + B)`.

## Main Contents

1. **Resolvent & Spectral Bounds (`resolventFromB`):**
   - `spectrum ℝ B ⊆ Set.Icc (-1) 1` and `spectrum ℝ R ⊆ Set.Icc 0 1` where
     `R = (2⁻¹ : ℝ) • (1 + B)`.
   - `0 ≤ R ≤ 1`, injectivity and dense range of `1 + B`, `1 - B`, `R`, `1 - R`, and
     `coreA = R * (1 - R)`.

2. **Closed Densely Defined Positive Symmetric Operator `Δ = (1 - B)(1 + B)⁻¹`:**
   - Dense domain `modularDom B = range (1 + B)` and linear action `modularFun`.
   - Resolvent identity `Δ (R x) + R x = x`, symmetry, strict positivity, and closedness of the
     graph `{(x, z) | (1 + B) (x + z) = (2 : ℂ) • x}`.
   - Exact agreement with `RieffelVanDaeleLongoCuttingGraph.modularRatio` when `IsUnit (1 + B)`.
   - Explicit `cfc` formulas for `(1 + Δ²)⁻¹` and `Δ (1 + Δ²)⁻¹` on `[0, 1]` without spectral gap.

3. **Unitary Strongly Continuous Modular Flow `Δ^{it}` (`modularFlow`):**
   - Constructed via `cfc` for `φCos t r = r (1 - r) cos(t log((1 - r)/r))` and
     `φSin t r = r (1 - r) sin(t log((1 - r)/r))` extended along `DenseRange (R * (1 - R))` using
     `LinearMap.extendOfNorm`.
   - One-parameter unitary group laws (`modularFlow_zero`, `modularFlow_add`,
     `modularFlow_isometry`, `modularFlow_adjoint`), uniform-in-spectrum Lipschitz continuity
     yielding `modularFlow_strongContinuous`, commutation with `B`, `R`, and `cfc f R`, and
     domain/graph invariance `modularFlow_preserves_dom` and `modularFlow_comm_modularFun`.
-/

noncomputable section

namespace InfoGeometry.Analysis.RieffelVanDaeleSpectralTomitaBridge

open scoped ComplexOrder InnerProductSpace
open InfoGeometry.Modular.RieffelVanDaeleLongoCuttingGraph

section BasicSpectrumAndResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Spectrum of a self-adjoint contraction `B : H →L[ℂ] H` lies in `[-1, 1]`. -/
theorem spectrum_subset_Icc_of_isSelfAdjoint_norm_le_one
    (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1) :
    spectrum ℝ B ⊆ Set.Icc (-1) 1 := by
  intro r hr
  have hrC : (r : ℂ) ∈ spectrum ℂ B := by
    change algebraMap ℝ ℂ r ∈ spectrum ℂ B
    rw [← hSA.spectrumRestricts.algebraMap_image]
    exact ⟨r, hr, rfl⟩
  have hBound : ‖(r : ℂ)‖ ≤ ‖B‖ * ‖(1 : H →L[ℂ] H)‖ :=
    spectrum.norm_le_norm_mul_of_mem hrC
  have hOne : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hAbs : |r| ≤ 1 := by
    have h1 : ‖(r : ℂ)‖ = |r| := by simp
    have h2 : ‖B‖ * ‖(1 : H →L[ℂ] H)‖ ≤ 1 * 1 :=
      mul_le_mul hNorm hOne (norm_nonneg _) zero_le_one
    linarith
  exact abs_le.mp hAbs

/-- Bounded resolvent operator `R = ½ (1 + B)` associated with a contraction `B`. -/
def resolventFromB (B : H →L[ℂ] H) : H →L[ℂ] H :=
  (2⁻¹ : ℝ) • ((1 : H →L[ℂ] H) + B)

omit [CompleteSpace H] in
theorem resolventFromB_apply (B : H →L[ℂ] H) (x : H) :
    resolventFromB B x = (2⁻¹ : ℝ) • (x + B x) :=
  rfl

theorem resolventFromB_isSelfAdjoint {B : H →L[ℂ] H} (hSA : IsSelfAdjoint B) :
    IsSelfAdjoint (resolventFromB B) := by
  unfold resolventFromB
  rw [IsSelfAdjoint, star_smul, star_trivial, star_add, star_one, hSA.star_eq]

omit [CompleteSpace H] in
theorem two_smul_resolventFromB (B : H →L[ℂ] H) :
    (2 : ℝ) • resolventFromB B = (1 : H →L[ℂ] H) + B := by
  unfold resolventFromB
  rw [smul_smul]
  norm_num

omit [CompleteSpace H] in
theorem two_smul_resolventFromB_sub_one (B : H →L[ℂ] H) :
    (2 : ℝ) • resolventFromB B - (1 : H →L[ℂ] H) = B := by
  rw [two_smul_resolventFromB, add_sub_cancel_left]

omit [CompleteSpace H] in
theorem one_sub_resolventFromB_eq (B : H →L[ℂ] H) :
    (1 : H →L[ℂ] H) - resolventFromB B = (2⁻¹ : ℝ) • ((1 : H →L[ℂ] H) - B) := by
  ext x
  change x - (2⁻¹ : ℝ) • (x + B x) = (2⁻¹ : ℝ) • (x - B x)
  rw [smul_add, smul_sub]
  have hx : x = (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • x := by
    rw [← add_smul]
    norm_num
  nth_rw 1 [hx]
  abel

theorem one_add_nonneg_of_isSelfAdjoint_norm_le_one
    {B : H →L[ℂ] H} (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1) :
    0 ≤ (1 : H →L[ℂ] H) + B := by
  have hId : (1 : H →L[ℂ] H) + B = cfc (fun b : ℝ => 1 + b) B := by
    rw [cfc_add (a := B) (fun _ : ℝ => (1 : ℝ)) (fun b : ℝ => b) continuousOn_const
      continuous_id.continuousOn, cfc_const_one ℝ B, cfc_id' ℝ B]
  rw [hId]
  refine cfc_nonneg fun b hb => ?_
  have hbIcc := spectrum_subset_Icc_of_isSelfAdjoint_norm_le_one B hSA hNorm hb
  linarith [hbIcc.1]

theorem one_sub_nonneg_of_isSelfAdjoint_norm_le_one
    {B : H →L[ℂ] H} (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1) :
    0 ≤ (1 : H →L[ℂ] H) - B := by
  have hId : (1 : H →L[ℂ] H) - B = cfc (fun b : ℝ => 1 - b) B := by
    rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun b : ℝ => b) B continuousOn_const
      continuous_id.continuousOn, cfc_const_one ℝ B, cfc_id' ℝ B]
  rw [hId]
  refine cfc_nonneg fun b hb => ?_
  have hbIcc := spectrum_subset_Icc_of_isSelfAdjoint_norm_le_one B hSA hNorm hb
  linarith [hbIcc.2]

theorem one_sub_sq_nonneg_of_isSelfAdjoint_norm_le_one
    {B : H →L[ℂ] H} (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1) :
    0 ≤ (1 : H →L[ℂ] H) - B * B := by
  have hId : (1 : H →L[ℂ] H) - B * B = cfc (fun b : ℝ => 1 - b * b) B := by
    have hCId : ContinuousOn (fun b : ℝ => b) (spectrum ℝ B) := continuous_id.continuousOn
    rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun b : ℝ => b * b) B continuousOn_const
      (hCId.mul hCId), cfc_const_one ℝ B, cfc_mul _ _ B hCId hCId, cfc_id' ℝ B]
  rw [hId]
  refine cfc_nonneg fun b hb => ?_
  have hbIcc := spectrum_subset_Icc_of_isSelfAdjoint_norm_le_one B hSA hNorm hb
  nlinarith [hbIcc.1, hbIcc.2]

theorem resolventFromB_nonneg {B : H →L[ℂ] H} (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1) :
    0 ≤ resolventFromB B := by
  unfold resolventFromB
  exact smul_nonneg (by norm_num) (one_add_nonneg_of_isSelfAdjoint_norm_le_one hSA hNorm)

theorem resolventFromB_le_one {B : H →L[ℂ] H} (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1) :
    resolventFromB B ≤ 1 := by
  rw [← sub_nonneg, one_sub_resolventFromB_eq]
  exact smul_nonneg (by norm_num) (one_sub_nonneg_of_isSelfAdjoint_norm_le_one hSA hNorm)

theorem resolventFromB_isPositive {B : H →L[ℂ] H} (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1) :
    (resolventFromB B).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (resolventFromB_nonneg hSA hNorm)

theorem one_sub_resolventFromB_isPositive
    {B : H →L[ℂ] H} (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1) :
    ((1 : H →L[ℂ] H) - resolventFromB B).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr (resolventFromB_le_one hSA hNorm))

theorem spectrum_resolventFromB_subset_Icc
    {B : H →L[ℂ] H} (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1) :
    spectrum ℝ (resolventFromB B) ⊆ Set.Icc 0 1 := by
  intro r hr
  refine ⟨spectrum_nonneg_of_nonneg (resolventFromB_nonneg hSA hNorm) hr, ?_⟩
  have hOneSub : 0 ≤ (1 : H →L[ℂ] H) - resolventFromB B :=
    sub_nonneg.mpr (resolventFromB_le_one hSA hNorm)
  have hMemSub : 1 - r ∈ spectrum ℝ ((1 : H →L[ℂ] H) - resolventFromB B) := by
    rw [spectrum.mem_iff] at hr ⊢
    intro hUnit
    apply hr
    have hEq :
        algebraMap ℝ (H →L[ℂ] H) r - resolventFromB B =
          -(algebraMap ℝ (H →L[ℂ] H) (1 - r) - ((1 : H →L[ℂ] H) - resolventFromB B)) := by
      simp only [map_sub, map_one]
      abel
    rw [hEq]
    exact hUnit.neg
  have hPos : 0 ≤ 1 - r := spectrum_nonneg_of_nonneg hOneSub hMemSub
  linarith

omit [CompleteSpace H] in
theorem resolventFromB_injective {B : H →L[ℂ] H}
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B)) :
    Function.Injective (resolventFromB B) := by
  intro x y hxy
  apply hInjPlus
  have h := congrArg ((2 : ℝ) • ·) hxy
  change ((2 : ℝ) • resolventFromB B) x = ((2 : ℝ) • resolventFromB B) y at h
  rwa [two_smul_resolventFromB] at h

omit [CompleteSpace H] in
theorem one_sub_resolventFromB_injective {B : H →L[ℂ] H}
    (hInjMinus : Function.Injective ((1 : H →L[ℂ] H) - B)) :
    Function.Injective ((1 : H →L[ℂ] H) - resolventFromB B) := by
  intro x y hxy
  apply hInjMinus
  rw [one_sub_resolventFromB_eq] at hxy
  have h := congrArg ((2 : ℝ) • ·) hxy
  change ((2 : ℝ) • ((2⁻¹ : ℝ) • ((1 : H →L[ℂ] H) - B))) x =
    ((2 : ℝ) • ((2⁻¹ : ℝ) • ((1 : H →L[ℂ] H) - B))) y at h
  rwa [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul] at h

/-- Any self-adjoint injective bounded operator on a complex Hilbert space has dense range. -/
theorem denseRange_of_isSelfAdjoint_injective_complex (A : H →L[ℂ] H)
    (hSA : IsSelfAdjoint A) (hInj : Function.Injective A) :
    DenseRange A := by
  change Dense (A.range : Set H)
  rw [dense_iff_closure_eq]
  have hker : A.adjoint.ker = ⊥ := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hSA.star_eq, Submodule.eq_bot_iff]
    intro x hx
    exact hInj (by simpa using hx)
  have htop : A.range.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, ContinuousLinearMap.orthogonal_range]
    exact hker
  exact congrArg (fun S : Submodule ℂ H => (S : Set H)) htop

theorem denseRange_one_add_B {B : H →L[ℂ] H} (hSA : IsSelfAdjoint B)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B)) :
    DenseRange ((1 : H →L[ℂ] H) + B) :=
  denseRange_of_isSelfAdjoint_injective_complex _ ((IsSelfAdjoint.one _).add hSA) hInjPlus

theorem denseRange_one_sub_B {B : H →L[ℂ] H} (hSA : IsSelfAdjoint B)
    (hInjMinus : Function.Injective ((1 : H →L[ℂ] H) - B)) :
    DenseRange ((1 : H →L[ℂ] H) - B) :=
  denseRange_of_isSelfAdjoint_injective_complex _ ((IsSelfAdjoint.one _).sub hSA) hInjMinus

theorem denseRange_resolventFromB {B : H →L[ℂ] H} (hSA : IsSelfAdjoint B)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B)) :
    DenseRange (resolventFromB B) :=
  denseRange_of_isSelfAdjoint_injective_complex _ (resolventFromB_isSelfAdjoint hSA)
    (resolventFromB_injective hInjPlus)

theorem denseRange_one_sub_resolventFromB {B : H →L[ℂ] H} (hSA : IsSelfAdjoint B)
    (hInjMinus : Function.Injective ((1 : H →L[ℂ] H) - B)) :
    DenseRange ((1 : H →L[ℂ] H) - resolventFromB B) :=
  denseRange_of_isSelfAdjoint_injective_complex _
    ((IsSelfAdjoint.one _).sub (resolventFromB_isSelfAdjoint hSA))
    (one_sub_resolventFromB_injective hInjMinus)

/-- Symmetric injective dense-range core `A = R (1 - R)` used for spectral flow extension. -/
def coreA (B : H →L[ℂ] H) : H →L[ℂ] H :=
  resolventFromB B * ((1 : H →L[ℂ] H) - resolventFromB B)

theorem coreA_eq_cfc (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) :
    coreA B = cfc (fun r : ℝ => r * (1 - r)) (resolventFromB B) := by
  have hSAR : IsSelfAdjoint (resolventFromB B) := resolventFromB_isSelfAdjoint hSA
  have hC1 : ContinuousOn (fun r : ℝ => r) (spectrum ℝ (resolventFromB B)) :=
    continuous_id.continuousOn
  have hC2 : ContinuousOn (fun r : ℝ => 1 - r) (spectrum ℝ (resolventFromB B)) :=
    (continuous_const.sub continuous_id).continuousOn
  unfold coreA
  rw [cfc_mul _ _ (resolventFromB B) hC1 hC2, cfc_id' ℝ (resolventFromB B),
    cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun r : ℝ => r) (resolventFromB B) continuousOn_const hC1,
    cfc_const_one ℝ (resolventFromB B), cfc_id' ℝ (resolventFromB B)]

theorem coreA_isSelfAdjoint {B : H →L[ℂ] H} (hSA : IsSelfAdjoint B) :
    IsSelfAdjoint (coreA B) := by
  rw [coreA_eq_cfc B hSA]
  exact cfc_predicate (fun r : ℝ => r * (1 - r)) (resolventFromB B)

omit [CompleteSpace H] in
theorem coreA_injective {B : H →L[ℂ] H}
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B))
    (hInjMinus : Function.Injective ((1 : H →L[ℂ] H) - B)) :
    Function.Injective (coreA B) := by
  intro x y hxy
  apply one_sub_resolventFromB_injective hInjMinus
  apply resolventFromB_injective hInjPlus
  exact hxy

theorem denseRange_coreA {B : H →L[ℂ] H} (hSA : IsSelfAdjoint B)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B))
    (hInjMinus : Function.Injective ((1 : H →L[ℂ] H) - B)) :
    DenseRange (coreA B) :=
  denseRange_of_isSelfAdjoint_injective_complex _ (coreA_isSelfAdjoint hSA)
    (coreA_injective hInjPlus hInjMinus)

end BasicSpectrumAndResolvent

section UnboundedModularDelta

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Dense domain `D(Δ) = range (1 + B)` of `Δ = (1 - B)(1 + B)⁻¹`. -/
def modularDom (B : H →L[ℂ] H) : Submodule ℂ H :=
  LinearMap.range ((1 : H →L[ℂ] H) + B).toLinearMap

omit [CompleteSpace H] in
theorem mem_modularDom_iff (B : H →L[ℂ] H) (u : H) :
    u ∈ modularDom B ↔ ∃ x : H, ((1 : H →L[ℂ] H) + B) x = u :=
  Iff.rfl

omit [CompleteSpace H] in
theorem resolventFromB_mem_modularDom (B : H →L[ℂ] H) (x : H) :
    resolventFromB B x ∈ modularDom B := by
  refine ⟨(2⁻¹ : ℝ) • x, ?_⟩
  change ((1 : H →L[ℂ] H) + B) (((2⁻¹ : ℝ) : ℂ) • x) = (2⁻¹ : ℝ) • (x + B x)
  rw [map_smul]
  rfl

omit [CompleteSpace H] in
theorem modularDom_eq_range_resolventFromB (B : H →L[ℂ] H) :
    modularDom B = LinearMap.range (resolventFromB B).toLinearMap := by
  ext u
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(2 : ℝ) • x, ?_⟩
    change resolventFromB B (((2 : ℝ) : ℂ) • x) = ((1 : H →L[ℂ] H) + B) x
    rw [map_smul]
    exact congrArg (fun F : H →L[ℂ] H => F x) (two_smul_resolventFromB B)
  · rintro ⟨x, rfl⟩
    exact resolventFromB_mem_modularDom B x

theorem dense_modularDom {B : H →L[ℂ] H} (hSA : IsSelfAdjoint B)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B)) :
    Dense (modularDom B : Set H) :=
  denseRange_one_add_B hSA hInjPlus

/-- Unbounded modular action `Δ ((1 + B) x) = (1 - B) x` on `modularDom B`. -/
def modularFun (B : H →L[ℂ] H) (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B)) :
    modularDom B →ₗ[ℂ] H where
  toFun u := ((1 : H →L[ℂ] H) - B) (Classical.choose u.2)
  map_add' u v := by
    let xu := Classical.choose u.2
    let xv := Classical.choose v.2
    let xuv := Classical.choose (u + v).2
    have hxu : ((1 : H →L[ℂ] H) + B) xu = u.1 := Classical.choose_spec u.2
    have hxv : ((1 : H →L[ℂ] H) + B) xv = v.1 := Classical.choose_spec v.2
    have hxuv : ((1 : H →L[ℂ] H) + B) xuv = u.1 + v.1 := Classical.choose_spec (u + v).2
    have hxEq : xuv = xu + xv := by
      apply hInjPlus
      rw [map_add, hxu, hxv, hxuv]
    change ((1 : H →L[ℂ] H) - B) xuv =
      ((1 : H →L[ℂ] H) - B) xu + ((1 : H →L[ℂ] H) - B) xv
    rw [hxEq, map_add]
  map_smul' c u := by
    let xu := Classical.choose u.2
    let xcu := Classical.choose (c • u).2
    have hxu : ((1 : H →L[ℂ] H) + B) xu = u.1 := Classical.choose_spec u.2
    have hxcu : ((1 : H →L[ℂ] H) + B) xcu = c • u.1 := Classical.choose_spec (c • u).2
    have hxEq : xcu = c • xu := by
      apply hInjPlus
      rw [map_smul, hxu, hxcu]
    change ((1 : H →L[ℂ] H) - B) xcu = c • ((1 : H →L[ℂ] H) - B) xu
    rw [hxEq, map_smul]

omit [CompleteSpace H] in
theorem modularFun_one_add_apply (B : H →L[ℂ] H)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B)) (x : H)
    (hx : ((1 : H →L[ℂ] H) + B) x ∈ modularDom B := ⟨x, rfl⟩) :
    modularFun B hInjPlus ⟨((1 : H →L[ℂ] H) + B) x, hx⟩ = ((1 : H →L[ℂ] H) - B) x := by
  dsimp only [modularFun, LinearMap.coe_mk, AddHom.coe_mk]
  have hspec : ((1 : H →L[ℂ] H) + B) (Classical.choose hx) = ((1 : H →L[ℂ] H) + B) x :=
    Classical.choose_spec hx
  rw [hInjPlus hspec]

omit [CompleteSpace H] in
theorem modularFun_resolventFromB (B : H →L[ℂ] H)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B)) (x : H)
    (hx : resolventFromB B x ∈ modularDom B := resolventFromB_mem_modularDom B x) :
    modularFun B hInjPlus ⟨resolventFromB B x, hx⟩ =
      ((1 : H →L[ℂ] H) - resolventFromB B) x := by
  have h1 : ((1 : H →L[ℂ] H) + B) ((2⁻¹ : ℝ) • x) = resolventFromB B x := by
    change ((1 : H →L[ℂ] H) + B) (((2⁻¹ : ℝ) : ℂ) • x) = (2⁻¹ : ℝ) • (x + B x)
    rw [map_smul]
    rfl
  have hSub :
      (⟨resolventFromB B x, hx⟩ : modularDom B) =
        ⟨((1 : H →L[ℂ] H) + B) ((2⁻¹ : ℝ) • x), ⟨(2⁻¹ : ℝ) • x, rfl⟩⟩ := by
    ext
    exact h1.symm
  rw [hSub, modularFun_one_add_apply, one_sub_resolventFromB_eq]
  change ((1 : H →L[ℂ] H) - B) (((2⁻¹ : ℝ) : ℂ) • x) = (2⁻¹ : ℝ) • (((1 : H →L[ℂ] H) - B) x)
  rw [map_smul]
  rfl

omit [CompleteSpace H] in
/-- Exact unbounded resolvent identity: `Δ (R x) + R x = x`. -/
theorem modularFun_resolvent_identity (B : H →L[ℂ] H)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B)) (x : H)
    (hx : resolventFromB B x ∈ modularDom B := resolventFromB_mem_modularDom B x) :
    modularFun B hInjPlus ⟨resolventFromB B x, hx⟩ + resolventFromB B x = x := by
  rw [modularFun_resolventFromB B hInjPlus x hx]
  simp [sub_add_cancel]

/-- Symmetry of `Δ = (1 - B)(1 + B)⁻¹` on `modularDom B`. -/
theorem modularFun_symmetric (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B)) (u v : modularDom B) :
    ⟪modularFun B hInjPlus u, (v : H)⟫_ℂ = ⟪(u : H), modularFun B hInjPlus v⟫_ℂ := by
  rcases u.2 with ⟨x, hx⟩
  rcases v.2 with ⟨y, hy⟩
  have hu : u = ⟨((1 : H →L[ℂ] H) + B) x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
  have hv : v = ⟨((1 : H →L[ℂ] H) + B) y, ⟨y, rfl⟩⟩ := Subtype.ext hy.symm
  rw [hu, hv, modularFun_one_add_apply, modularFun_one_add_apply]
  have hAdjPlus : ContinuousLinearMap.adjoint ((1 : H →L[ℂ] H) + B) = 1 + B := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact ((IsSelfAdjoint.one _).add hSA).star_eq
  have hAdjMinus : ContinuousLinearMap.adjoint ((1 : H →L[ℂ] H) - B) = 1 - B := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact ((IsSelfAdjoint.one _).sub hSA).star_eq
  calc
    ⟪((1 : H →L[ℂ] H) - B) x, ((1 : H →L[ℂ] H) + B) y⟫_ℂ
        = ⟪x, ((1 : H →L[ℂ] H) - B) (((1 : H →L[ℂ] H) + B) y)⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right ((1 : H →L[ℂ] H) - B), hAdjMinus]
    _ = ⟪x, ((1 : H →L[ℂ] H) + B) (((1 : H →L[ℂ] H) - B) y)⟫_ℂ := by
          congr 1
          change (y + B y) - B (y + B y) = (y - B y) + B (y - B y)
          rw [map_add, map_sub]
          abel
    _ = ⟪((1 : H →L[ℂ] H) + B) x, ((1 : H →L[ℂ] H) - B) y⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left ((1 : H →L[ℂ] H) + B), hAdjPlus]

/-- Positivity of `Δ = (1 - B)(1 + B)⁻¹` on `modularDom B`. -/
theorem modularFun_nonneg (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B)) (u : modularDom B) :
    0 ≤ (⟪(u : H), modularFun B hInjPlus u⟫_ℂ).re := by
  rcases u.2 with ⟨x, hx⟩
  have hu : u = ⟨((1 : H →L[ℂ] H) + B) x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
  rw [hu, modularFun_one_add_apply]
  have hAdjPlus : ContinuousLinearMap.adjoint ((1 : H →L[ℂ] H) + B) = 1 + B := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact ((IsSelfAdjoint.one _).add hSA).star_eq
  have hEq :
      ⟪((1 : H →L[ℂ] H) + B) x, ((1 : H →L[ℂ] H) - B) x⟫_ℂ =
        ⟪x, ((1 : H →L[ℂ] H) - B * B) x⟫_ℂ := by
    calc
      ⟪((1 : H →L[ℂ] H) + B) x, ((1 : H →L[ℂ] H) - B) x⟫_ℂ
          = ⟪x, ((1 : H →L[ℂ] H) + B) (((1 : H →L[ℂ] H) - B) x)⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_right ((1 : H →L[ℂ] H) + B), hAdjPlus]
      _ = ⟪x, ((1 : H →L[ℂ] H) - B * B) x⟫_ℂ := by
            congr 1
            change (x - B x) + B (x - B x) = x - B (B x)
            rw [map_sub]
            abel
  rw [hEq]
  have hPos := ContinuousLinearMap.nonneg_iff_isPositive.mp
    (one_sub_sq_nonneg_of_isSelfAdjoint_norm_le_one hSA hNorm)
  have hSymm := ((ContinuousLinearMap.isPositive_iff _).mp hPos).1 x x
  have hSymm' : ⟪((1 : H →L[ℂ] H) - B * B) x, x⟫_ℂ =
      ⟪x, ((1 : H →L[ℂ] H) - B * B) x⟫_ℂ := hSymm
  rw [← hSymm']
  exact ((ContinuousLinearMap.isPositive_iff_complex _).mp hPos x).2

/-- Strict positivity of `Δ = (1 - B)(1 + B)⁻¹` when `ker(1 - B) = {0}` (no spectral gap). -/
theorem modularFun_strictPos (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B))
    (hInjMinus : Function.Injective ((1 : H →L[ℂ] H) - B))
    {u : modularDom B} (hu : u ≠ 0) :
    0 < (⟪(u : H), modularFun B hInjPlus u⟫_ℂ).re := by
  refine lt_of_le_of_ne (modularFun_nonneg B hSA hNorm hInjPlus u) ?_
  intro hZero
  apply hu
  rcases u.2 with ⟨x, hx⟩
  have huEq : u = ⟨((1 : H →L[ℂ] H) + B) x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
  rw [huEq, modularFun_one_add_apply] at hZero
  have hAdjPlus : ContinuousLinearMap.adjoint ((1 : H →L[ℂ] H) + B) = 1 + B := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact ((IsSelfAdjoint.one _).add hSA).star_eq
  have hEq :
      ⟪((1 : H →L[ℂ] H) + B) x, ((1 : H →L[ℂ] H) - B) x⟫_ℂ =
        ⟪x, ((1 : H →L[ℂ] H) - B * B) x⟫_ℂ := by
    calc
      ⟪((1 : H →L[ℂ] H) + B) x, ((1 : H →L[ℂ] H) - B) x⟫_ℂ
          = ⟪x, ((1 : H →L[ℂ] H) + B) (((1 : H →L[ℂ] H) - B) x)⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_right ((1 : H →L[ℂ] H) + B), hAdjPlus]
      _ = ⟪x, ((1 : H →L[ℂ] H) - B * B) x⟫_ℂ := by
            congr 1
            change (x - B x) + B (x - B x) = x - B (B x)
            rw [map_sub]
            abel
  rw [hEq] at hZero
  let S := CFC.sqrt ((1 : H →L[ℂ] H) - B * B)
  have hNonneg : 0 ≤ (1 : H →L[ℂ] H) - B * B :=
    one_sub_sq_nonneg_of_isSelfAdjoint_norm_le_one hSA hNorm
  have hSSq : S * S = (1 : H →L[ℂ] H) - B * B := CFC.sqrt_mul_sqrt_self _ hNonneg
  have hSSA : IsSelfAdjoint S := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hAdjS : ContinuousLinearMap.adjoint S = S := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hSSA.star_eq
  have hNormSq : ‖S x‖ ^ 2 = 0 := by
    have hIn : (⟪x, (S * S) x⟫_ℂ).re = ‖S x‖ ^ 2 := by
      calc
        (⟪x, (S * S) x⟫_ℂ).re
            = (⟪x, ContinuousLinearMap.adjoint S (S x)⟫_ℂ).re := by
              rw [hAdjS]
              rfl
        _ = (⟪S x, S x⟫_ℂ).re := by rw [ContinuousLinearMap.adjoint_inner_right]
        _ = ‖S x‖ ^ 2 := by
              have hS : ⟪S x, S x⟫_ℂ = ((‖S x‖ ^ 2 : ℝ) : ℂ) := by
                rw [inner_self_eq_norm_sq_to_K]
                simp
              rw [hS, Complex.ofReal_re]
    rw [← hIn, hSSq]
    exact hZero.symm
  have hSx0 : S x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hNormSq)
  have hProd0 : ((1 : H →L[ℂ] H) - B * B) x = 0 := by
    rw [← hSSq]
    change S (S x) = 0
    rw [hSx0, map_zero]
  have hFactor : ((1 : H →L[ℂ] H) - B) (((1 : H →L[ℂ] H) + B) x) = 0 := by
    have hEq2 :
        ((1 : H →L[ℂ] H) - B) (((1 : H →L[ℂ] H) + B) x) =
          ((1 : H →L[ℂ] H) - B * B) x := by
      change (x + B x) - B (x + B x) = x - B (B x)
      rw [map_add]
      abel
    rw [hEq2, hProd0]
  have hPlus0 : ((1 : H →L[ℂ] H) + B) x = 0 :=
    (injective_iff_map_eq_zero _).mp hInjMinus _ hFactor
  ext
  exact hx.symm.trans hPlus0

omit [CompleteSpace H] in
/-- Exact closed equation characterizing the graph of `Δ = (1 - B)(1 + B)⁻¹`. -/
theorem mem_modularGraph_iff (B : H →L[ℂ] H)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B)) (p : WithLp 2 (H × H)) :
    (∃ hx : (WithLp.ofLp p).1 ∈ modularDom B,
        modularFun B hInjPlus ⟨(WithLp.ofLp p).1, hx⟩ = (WithLp.ofLp p).2) ↔
      ((1 : H →L[ℂ] H) + B) ((WithLp.ofLp p).1 + (WithLp.ofLp p).2) =
        (2 : ℂ) • (WithLp.ofLp p).1 := by
  constructor
  · rintro ⟨⟨x, hx⟩, hEq⟩
    have hSub :
        (⟨(WithLp.ofLp p).1, ⟨x, hx⟩⟩ : modularDom B) =
          ⟨((1 : H →L[ℂ] H) + B) x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
    rw [hSub, modularFun_one_add_apply] at hEq
    have hSum : (WithLp.ofLp p).1 + (WithLp.ofLp p).2 = (2 : ℂ) • x := by
      rw [← hx, ← hEq]
      change (x + B x) + (x - B x) = (2 : ℂ) • x
      rw [two_smul]
      abel
    have hx' : ((1 : H →L[ℂ] H) + B) x = (WithLp.ofLp p).1 := hx
    rw [hSum, map_smul, hx']
  · intro hEq
    let x : H := (2⁻¹ : ℂ) • ((WithLp.ofLp p).1 + (WithLp.ofLp p).2)
    have hx : ((1 : H →L[ℂ] H) + B) x = (WithLp.ofLp p).1 := by
      dsimp only [x]
      rw [map_smul, hEq, smul_smul]
      norm_num
    refine ⟨⟨x, hx⟩, ?_⟩
    have hSub :
        (⟨(WithLp.ofLp p).1, ⟨x, hx⟩⟩ : modularDom B) =
          ⟨((1 : H →L[ℂ] H) + B) x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
    rw [hSub, modularFun_one_add_apply]
    have h2x : ((1 : H →L[ℂ] H) + B) x + ((1 : H →L[ℂ] H) - B) x =
        (WithLp.ofLp p).1 + (WithLp.ofLp p).2 := by
      have hSum : ((1 : H →L[ℂ] H) + B) x + ((1 : H →L[ℂ] H) - B) x = (2 : ℂ) • x := by
        change (x + B x) + (x - B x) = (2 : ℂ) • x
        rw [two_smul]
        abel
      rw [hSum]
      dsimp only [x]
      rw [smul_smul]
      norm_num
    rw [hx] at h2x
    exact add_left_cancel h2x

omit [CompleteSpace H] in
/-- Closedness of the graph of `Δ = (1 - B)(1 + B)⁻¹` in `WithLp 2 (H × H)`. -/
theorem isClosed_modularGraph (B : H →L[ℂ] H)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B)) :
    IsClosed {p : WithLp 2 (H × H) |
      ∃ hx : (WithLp.ofLp p).1 ∈ modularDom B,
        modularFun B hInjPlus ⟨(WithLp.ofLp p).1, hx⟩ = (WithLp.ofLp p).2} := by
  have hSet :
      {p : WithLp 2 (H × H) |
        ∃ hx : (WithLp.ofLp p).1 ∈ modularDom B,
          modularFun B hInjPlus ⟨(WithLp.ofLp p).1, hx⟩ = (WithLp.ofLp p).2} =
      {p : WithLp 2 (H × H) |
        ((1 : H →L[ℂ] H) + B) ((WithLp.ofLp p).1 + (WithLp.ofLp p).2) =
          (2 : ℂ) • (WithLp.ofLp p).1} := by
    ext p
    exact mem_modularGraph_iff B hInjPlus p
  rw [hSet]
  have hFst : Continuous (fun p : WithLp 2 (H × H) => (WithLp.ofLp p).1) :=
    continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℂ H H).continuous
  have hSnd : Continuous (fun p : WithLp 2 (H × H) => (WithLp.ofLp p).2) :=
    continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℂ H H).continuous
  exact isClosed_eq (((1 : H →L[ℂ] H) + B).continuous.comp (hFst.add hSnd))
    (continuous_const_smul (2 : ℂ) |>.comp hFst)

omit [CompleteSpace H] in
/-- When `1 + B` has a two-sided inverse `Ri`, `Δ` is everywhere defined and agrees with
`RieffelVanDaeleLongoCuttingGraph.modularRatio B Ri`. -/
theorem modularFun_eq_modularRatio (B Ri : H →L[ℂ] H)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B))
    (hR : ((1 : H →L[ℂ] H) + B) * Ri = 1) (u : H) :
    ∃ hu : u ∈ modularDom B,
      modularFun B hInjPlus ⟨u, hu⟩ = modularRatio B Ri u := by
  have hu : u ∈ modularDom B := by
    refine ⟨Ri u, ?_⟩
    exact congrArg (fun F : H →L[ℂ] H => F u) hR
  refine ⟨hu, ?_⟩
  have hSub : (⟨u, hu⟩ : modularDom B) =
      ⟨((1 : H →L[ℂ] H) + B) (Ri u), ⟨Ri u, rfl⟩⟩ := by
    ext
    exact (congrArg (fun F : H →L[ℂ] H => F u) hR).symm
  rw [hSub, modularFun_one_add_apply]
  rfl

omit [CompleteSpace H] in
/-- Unit-certificate form of `modularFun_eq_modularRatio`. -/
theorem modularFun_eq_modularRatio_of_isUnit (B : H →L[ℂ] H)
    (hUnit : IsUnit ((1 : H →L[ℂ] H) + B)) (u : H) :
    let hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B) := by
      intro x y hxy
      have h := congrArg (fun z => (↑(hUnit.unit⁻¹) : H →L[ℂ] H) z) hxy
      have hL : (↑(hUnit.unit⁻¹) : H →L[ℂ] H) * ((1 : H →L[ℂ] H) + B) = 1 :=
        calc
          (↑(hUnit.unit⁻¹) : H →L[ℂ] H) * ((1 : H →L[ℂ] H) + B)
              = (↑(hUnit.unit⁻¹) : H →L[ℂ] H) * (↑hUnit.unit : H →L[ℂ] H) := by
                rw [hUnit.unit_spec]
          _ = 1 := Units.inv_mul hUnit.unit
      have hx := congrArg (fun F : H →L[ℂ] H => F x) hL
      have hy := congrArg (fun F : H →L[ℂ] H => F y) hL
      simpa using hx.symm.trans (h.trans hy)
    ∃ hu : u ∈ modularDom B,
      modularFun B hInjPlus ⟨u, hu⟩ =
        modularRatio B (↑(hUnit.unit⁻¹) : H →L[ℂ] H) u := by
  intro hInjPlus
  refine modularFun_eq_modularRatio B (↑(hUnit.unit⁻¹) : H →L[ℂ] H) hInjPlus ?_ u
  calc
    ((1 : H →L[ℂ] H) + B) * (↑(hUnit.unit⁻¹) : H →L[ℂ] H)
        = (↑hUnit.unit : H →L[ℂ] H) * (↑(hUnit.unit⁻¹) : H →L[ℂ] H) := by
          rw [hUnit.unit_spec]
    _ = 1 := Units.mul_inv hUnit.unit

omit [CompleteSpace H] in
/-- Connection between `RieffelVanDaeleLongoCuttingGraph.antiBalance` and the modular graph
relation: `antiBalance P Q (x + z) = x - z` whenever `(x, z)` lies in the graph of `Δ`. -/
theorem modularGraph_antiBalance_balance {P Q : H →L[ℂ] H}
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + antiBalance P Q))
    {x z : H} (hx : x ∈ modularDom (antiBalance P Q))
    (hz : modularFun (antiBalance P Q) hInjPlus ⟨x, hx⟩ = z) :
    antiBalance P Q (x + z) = x - z := by
  have hGraph := (mem_modularGraph_iff (antiBalance P Q) hInjPlus (WithLp.toLp 2 (x, z))).mp
    ⟨hx, hz⟩
  change (x + z) + antiBalance P Q (x + z) = (2 : ℂ) • x at hGraph
  have hEq : antiBalance P Q (x + z) = (2 : ℂ) • x - (x + z) := eq_sub_of_add_eq' hGraph
  rw [hEq, two_smul]
  abel

/-- Bounded CFC operator representing `(1 + Δ²)⁻¹ = R² / (R² + (1 - R)²)`. -/
def cfcResolventR (B : H →L[ℂ] H) : H →L[ℂ] H :=
  cfc (fun r : ℝ => r ^ 2 / (r ^ 2 + (1 - r) ^ 2)) (resolventFromB B)

/-- Bounded CFC operator representing `Δ (1 + Δ²)⁻¹ = R (1 - R) / (R² + (1 - R)²)`. -/
def cfcBoundedOpB (B : H →L[ℂ] H) : H →L[ℂ] H :=
  cfc (fun r : ℝ => r * (1 - r) / (r ^ 2 + (1 - r) ^ 2)) (resolventFromB B)

private lemma sq_add_one_sub_sq_pos (r : ℝ) : 0 < r ^ 2 + (1 - r) ^ 2 := by
  have h : 0 < (1 : ℝ) / 2 := by norm_num
  have hId : r ^ 2 + (1 - r) ^ 2 = 2 * (r - 1 / 2) ^ 2 + 1 / 2 := by ring
  nlinarith [sq_nonneg (r - 1 / 2)]

private lemma continuousOn_cfcG (s : Set ℝ) :
    ContinuousOn (fun r : ℝ => r / (r ^ 2 + (1 - r) ^ 2)) s :=
  (continuous_id.div
    ((continuous_id.pow 2).add ((continuous_const.sub continuous_id).pow 2))
    fun r => (sq_add_one_sub_sq_pos r).ne').continuousOn

theorem cfcResolventR_eq_resolvent_mul_cfcG (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) :
    cfcResolventR B =
      resolventFromB B * cfc (fun r : ℝ => r / (r ^ 2 + (1 - r) ^ 2)) (resolventFromB B) := by
  have hSAR : IsSelfAdjoint (resolventFromB B) := resolventFromB_isSelfAdjoint hSA
  have hC1 : ContinuousOn (fun r : ℝ => r) (spectrum ℝ (resolventFromB B)) :=
    continuous_id.continuousOn
  have hC2 := continuousOn_cfcG (spectrum ℝ (resolventFromB B))
  calc
    cfcResolventR B
        = cfc (fun r : ℝ => r * (r / (r ^ 2 + (1 - r) ^ 2))) (resolventFromB B) := by
          unfold cfcResolventR
          refine cfc_congr fun r _ => ?_
          ring
    _ = cfc (fun r : ℝ => r) (resolventFromB B) *
          cfc (fun r : ℝ => r / (r ^ 2 + (1 - r) ^ 2)) (resolventFromB B) :=
          cfc_mul _ _ (resolventFromB B) hC1 hC2
    _ = resolventFromB B *
          cfc (fun r : ℝ => r / (r ^ 2 + (1 - r) ^ 2)) (resolventFromB B) := by
          rw [cfc_id' ℝ (resolventFromB B)]

theorem cfcBoundedOpB_eq_one_sub_resolvent_mul_cfcG (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) :
    cfcBoundedOpB B =
      ((1 : H →L[ℂ] H) - resolventFromB B) *
        cfc (fun r : ℝ => r / (r ^ 2 + (1 - r) ^ 2)) (resolventFromB B) := by
  have hSAR : IsSelfAdjoint (resolventFromB B) := resolventFromB_isSelfAdjoint hSA
  have hC1 : ContinuousOn (fun r : ℝ => 1 - r) (spectrum ℝ (resolventFromB B)) :=
    (continuous_const.sub continuous_id).continuousOn
  have hC2 := continuousOn_cfcG (spectrum ℝ (resolventFromB B))
  have hOneSub :
      ((1 : H →L[ℂ] H) - resolventFromB B) =
        cfc (fun r : ℝ => 1 - r) (resolventFromB B) := by
    rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun r : ℝ => r) (resolventFromB B) continuousOn_const
      continuous_id.continuousOn, cfc_const_one ℝ (resolventFromB B), cfc_id' ℝ (resolventFromB B)]
  unfold cfcBoundedOpB
  rw [hOneSub, ← cfc_mul _ _ (resolventFromB B) hC1 hC2]
  refine cfc_congr fun r _ => ?_
  ring

theorem cfcResolventR_mem_modularDom (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (x : H) :
    cfcResolventR B x ∈ modularDom B := by
  rw [cfcResolventR_eq_resolvent_mul_cfcG B hSA]
  exact resolventFromB_mem_modularDom B _

theorem modularFun_cfcResolventR_eq_cfcBoundedOpB (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B)) (x : H) :
    modularFun B hInjPlus ⟨cfcResolventR B x, cfcResolventR_mem_modularDom B hSA x⟩ =
      cfcBoundedOpB B x := by
  let g := cfc (fun r : ℝ => r / (r ^ 2 + (1 - r) ^ 2)) (resolventFromB B)
  have hEq : cfcResolventR B x = resolventFromB B (g x) := by
    rw [cfcResolventR_eq_resolvent_mul_cfcG B hSA]
    rfl
  have hSub :
      (⟨cfcResolventR B x, cfcResolventR_mem_modularDom B hSA x⟩ : modularDom B) =
        ⟨resolventFromB B (g x), resolventFromB_mem_modularDom B (g x)⟩ := by
    ext
    exact hEq
  rw [hSub, modularFun_resolventFromB B hInjPlus (g x)]
  rw [cfcBoundedOpB_eq_one_sub_resolvent_mul_cfcG B hSA]
  rfl

theorem cfc_graphProj_orth (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B)) (x : H)
    {u : H} (hu : u ∈ modularDom B) :
    ⟪x - cfcResolventR B x, u⟫_ℂ +
      ⟪-(cfcBoundedOpB B x), modularFun B hInjPlus ⟨u, hu⟩⟫_ℂ = 0 := by
  have hSAR : IsSelfAdjoint (resolventFromB B) := resolventFromB_isSelfAdjoint hSA
  have huR : u ∈ LinearMap.range (resolventFromB B).toLinearMap :=
    (modularDom_eq_range_resolventFromB B) ▸ hu
  rcases huR with ⟨z, hz⟩
  have hSub :
      (⟨u, hu⟩ : modularDom B) =
        ⟨resolventFromB B z, resolventFromB_mem_modularDom B z⟩ :=
    Subtype.ext hz.symm
  rw [hSub, modularFun_resolventFromB B hInjPlus z, ← hz]
  have hAdjR : ContinuousLinearMap.adjoint (resolventFromB B) = resolventFromB B := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hSAR.star_eq
  have hAdjOneSubR : ContinuousLinearMap.adjoint ((1 : H →L[ℂ] H) - resolventFromB B) =
      1 - resolventFromB B := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact ((IsSelfAdjoint.one _).sub hSAR).star_eq
  have h1 :
      ⟪x - cfcResolventR B x, resolventFromB B z⟫_ℂ =
        ⟪(resolventFromB B * ((1 : H →L[ℂ] H) - cfcResolventR B)) x, z⟫_ℂ := by
    calc
      ⟪x - cfcResolventR B x, resolventFromB B z⟫_ℂ
          = ⟪ContinuousLinearMap.adjoint (resolventFromB B) (x - cfcResolventR B x), z⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪(resolventFromB B * ((1 : H →L[ℂ] H) - cfcResolventR B)) x, z⟫_ℂ := by
            rw [hAdjR]
            rfl
  have h2 :
      ⟪-(cfcBoundedOpB B x), ((1 : H →L[ℂ] H) - resolventFromB B) z⟫_ℂ =
        ⟪-((((1 : H →L[ℂ] H) - resolventFromB B) * cfcBoundedOpB B) x), z⟫_ℂ := by
    calc
      ⟪-(cfcBoundedOpB B x), ((1 : H →L[ℂ] H) - resolventFromB B) z⟫_ℂ
          = ⟪ContinuousLinearMap.adjoint ((1 : H →L[ℂ] H) - resolventFromB B)
              (-(cfcBoundedOpB B x)), z⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪-((((1 : H →L[ℂ] H) - resolventFromB B) * cfcBoundedOpB B) x), z⟫_ℂ := by
            rw [hAdjOneSubR, map_neg]
            rfl
  change ⟪x - cfcResolventR B x, resolventFromB B z⟫_ℂ +
    ⟪-(cfcBoundedOpB B x), ((1 : H →L[ℂ] H) - resolventFromB B) z⟫_ℂ = 0
  rw [h1, h2, ← inner_add_left]
  have hOp :
      resolventFromB B * ((1 : H →L[ℂ] H) - cfcResolventR B) -
        ((1 : H →L[ℂ] H) - resolventFromB B) * cfcBoundedOpB B = 0 := by
    have hCR : ContinuousOn (fun r : ℝ => r) (spectrum ℝ (resolventFromB B)) :=
      continuous_id.continuousOn
    have hC1R : ContinuousOn (fun r : ℝ => 1 - r) (spectrum ℝ (resolventFromB B)) :=
      (continuous_const.sub continuous_id).continuousOn
    have hCF1 :
        ContinuousOn (fun r : ℝ => r ^ 2 / (r ^ 2 + (1 - r) ^ 2))
          (spectrum ℝ (resolventFromB B)) :=
      ((continuous_id.pow 2).div
        ((continuous_id.pow 2).add ((continuous_const.sub continuous_id).pow 2))
        fun r => (sq_add_one_sub_sq_pos r).ne').continuousOn
    have hCF2 :
        ContinuousOn (fun r : ℝ => r * (1 - r) / (r ^ 2 + (1 - r) ^ 2))
          (spectrum ℝ (resolventFromB B)) :=
      ((continuous_id.mul (continuous_const.sub continuous_id)).div
        ((continuous_id.pow 2).add ((continuous_const.sub continuous_id).pow 2))
        fun r => (sq_add_one_sub_sq_pos r).ne').continuousOn
    have hOneSub :
        (1 : H →L[ℂ] H) - cfcResolventR B =
          cfc (fun r : ℝ => 1 - r ^ 2 / (r ^ 2 + (1 - r) ^ 2)) (resolventFromB B) := by
      unfold cfcResolventR
      rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) _ (resolventFromB B) continuousOn_const hCF1,
        cfc_const_one ℝ (resolventFromB B)]
    have hOneSubR :
        (1 : H →L[ℂ] H) - resolventFromB B =
          cfc (fun r : ℝ => 1 - r) (resolventFromB B) := by
      rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun r : ℝ => r) (resolventFromB B) continuousOn_const
        hCR, cfc_const_one ℝ (resolventFromB B), cfc_id' ℝ (resolventFromB B)]
    have hC1F1 : ContinuousOn (fun r : ℝ => 1 - r ^ 2 / (r ^ 2 + (1 - r) ^ 2))
        (spectrum ℝ (resolventFromB B)) :=
      continuousOn_const.sub hCF1
    have hLeft :
        resolventFromB B * ((1 : H →L[ℂ] H) - cfcResolventR B) =
          cfc (fun r : ℝ => r * (1 - r ^ 2 / (r ^ 2 + (1 - r) ^ 2))) (resolventFromB B) := by
      rw [hOneSub]
      conv_lhs =>
        arg 1
        rw [← cfc_id' ℝ (resolventFromB B)]
      exact (cfc_mul (fun r : ℝ => r) (fun r : ℝ => 1 - r ^ 2 / (r ^ 2 + (1 - r) ^ 2))
        (resolventFromB B) hCR hC1F1).symm
    have hRight :
        ((1 : H →L[ℂ] H) - resolventFromB B) * cfcBoundedOpB B =
          cfc (fun r : ℝ => (1 - r) * (r * (1 - r) / (r ^ 2 + (1 - r) ^ 2)))
            (resolventFromB B) := by
      rw [hOneSubR]
      unfold cfcBoundedOpB
      exact (cfc_mul (fun r : ℝ => 1 - r) (fun r : ℝ => r * (1 - r) / (r ^ 2 + (1 - r) ^ 2))
        (resolventFromB B) hC1R hCF2).symm
    rw [hLeft, hRight,
      ← cfc_sub (fun r : ℝ => r * (1 - r ^ 2 / (r ^ 2 + (1 - r) ^ 2)))
        (fun r : ℝ => (1 - r) * (r * (1 - r) / (r ^ 2 + (1 - r) ^ 2)))
        (resolventFromB B) (hCR.mul hC1F1) (hC1R.mul hCF2)]
    have hZero :
        cfc (fun r : ℝ => r * (1 - r ^ 2 / (r ^ 2 + (1 - r) ^ 2)) -
            (1 - r) * (r * (1 - r) / (r ^ 2 + (1 - r) ^ 2))) (resolventFromB B) =
          cfc (fun _ : ℝ => (0 : ℝ)) (resolventFromB B) := by
      refine cfc_congr fun r _ => ?_
      have hPos := (sq_add_one_sub_sq_pos r).ne'
      field_simp [hPos]
      ring
    rw [hZero]
    exact cfc_zero ℝ (resolventFromB B)
  have hVec :
      (resolventFromB B * ((1 : H →L[ℂ] H) - cfcResolventR B)) x +
        -((((1 : H →L[ℂ] H) - resolventFromB B) * cfcBoundedOpB B) x) = 0 := by
    have h := congrArg (fun F : H →L[ℂ] H => F x) hOp
    simpa [sub_eq_add_neg] using h
  rw [hVec, inner_zero_left]

end UnboundedModularDelta

section ModularFlowConstruction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Regularized cosine factor `r (1 - r) cos(t log((1 - r) / r))` vanishing at `0` and `1`. -/
def φCos (t r : ℝ) : ℝ :=
  r * (1 - r) * Real.cos (t * Real.log ((1 - r) / r))

/-- Regularized sine factor `r (1 - r) sin(t log((1 - r) / r))` vanishing at `0` and `1`. -/
def φSin (t r : ℝ) : ℝ :=
  r * (1 - r) * Real.sin (t * Real.log ((1 - r) / r))

@[simp]
theorem φCos_zero_left (r : ℝ) : φCos 0 r = r * (1 - r) := by
  simp [φCos]

@[simp]
theorem φSin_zero_left (r : ℝ) : φSin 0 r = 0 := by
  simp [φSin]

@[simp]
theorem φCos_at_zero (t : ℝ) : φCos t 0 = 0 := by
  simp [φCos]

@[simp]
theorem φCos_at_one (t : ℝ) : φCos t 1 = 0 := by
  simp [φCos]

@[simp]
theorem φSin_at_zero (t : ℝ) : φSin t 0 = 0 := by
  simp [φSin]

@[simp]
theorem φSin_at_one (t : ℝ) : φSin t 1 = 0 := by
  simp [φSin]

theorem φCos_one_sub (t r : ℝ) : φCos t (1 - r) = φCos t r := by
  unfold φCos
  by_cases hr0 : r = 0
  · subst hr0; simp
  by_cases hr1 : r = 1
  · subst hr1; simp
  have hInv : r / (1 - r) = ((1 - r) / r)⁻¹ := by
    field_simp [hr0, sub_ne_zero.mpr hr1]
  rw [sub_sub_cancel, hInv, Real.log_inv, mul_neg, Real.cos_neg, mul_comm (1 - r) r]

theorem φSin_one_sub (t r : ℝ) : φSin t (1 - r) = -φSin t r := by
  unfold φSin
  by_cases hr0 : r = 0
  · subst hr0; simp
  by_cases hr1 : r = 1
  · subst hr1; simp
  have hInv : r / (1 - r) = ((1 - r) / r)⁻¹ := by
    field_simp [hr0, sub_ne_zero.mpr hr1]
  rw [sub_sub_cancel, hInv, Real.log_inv, mul_neg, Real.sin_neg, mul_comm (1 - r) r, mul_neg]

private lemma tendsto_r_mul_one_sub_at_zero :
    Filter.Tendsto (fun r : ℝ => r * (1 - r)) (nhds 0) (nhds 0) := by
  have hCont : Continuous (fun r : ℝ => r * (1 - r)) :=
    continuous_id.mul (continuous_const.sub continuous_id)
  simpa using hCont.tendsto 0

private lemma tendsto_r_mul_one_sub_at_one :
    Filter.Tendsto (fun r : ℝ => r * (1 - r)) (nhds 1) (nhds 0) := by
  have hCont : Continuous (fun r : ℝ => r * (1 - r)) :=
    continuous_id.mul (continuous_const.sub continuous_id)
  simpa using hCont.tendsto 1

theorem continuousOn_φCos (t : ℝ) : ContinuousOn (φCos t) (Set.Icc 0 1) := by
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · rw [ContinuousWithinAt, φCos_at_zero]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [(tendsto_r_mul_one_sub_at_zero.mono_left nhdsWithin_le_nhds)
      (Metric.ball_mem_nhds 0 hε)] with s hs
    simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at hs ⊢
    calc
      |φCos t s| = |s * (1 - s)| * |Real.cos (t * Real.log ((1 - s) / s))| := by
            unfold φCos; rw [abs_mul]
      _ ≤ |s * (1 - s)| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ < ε := by simpa using hs
  rcases eq_or_lt_of_le hr.2 with rfl | hr1
  · rw [ContinuousWithinAt, φCos_at_one]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [(tendsto_r_mul_one_sub_at_one.mono_left nhdsWithin_le_nhds)
      (Metric.ball_mem_nhds 0 hε)] with s hs
    simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at hs ⊢
    calc
      |φCos t s| = |s * (1 - s)| * |Real.cos (t * Real.log ((1 - s) / s))| := by
            unfold φCos; rw [abs_mul]
      _ ≤ |s * (1 - s)| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ < ε := by simpa using hs
  have hDivPos : (1 - r) / r ≠ 0 := (div_pos (sub_pos.mpr hr1) hr0).ne'
  refine ContinuousAt.continuousWithinAt ?_
  have hDiv : ContinuousAt (fun s : ℝ => (1 - s) / s) r :=
    (continuousAt_const.sub continuousAt_id).div continuousAt_id hr0.ne'
  have hLog : ContinuousAt (fun s : ℝ => Real.log ((1 - s) / s)) r :=
    (Real.continuousAt_log hDivPos).comp (f := fun s : ℝ => (1 - s) / s) hDiv
  exact (continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).mul
    (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul hLog))

theorem continuousOn_φSin (t : ℝ) : ContinuousOn (φSin t) (Set.Icc 0 1) := by
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · rw [ContinuousWithinAt, φSin_at_zero]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [(tendsto_r_mul_one_sub_at_zero.mono_left nhdsWithin_le_nhds)
      (Metric.ball_mem_nhds 0 hε)] with s hs
    simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at hs ⊢
    calc
      |φSin t s| = |s * (1 - s)| * |Real.sin (t * Real.log ((1 - s) / s))| := by
            unfold φSin; rw [abs_mul]
      _ ≤ |s * (1 - s)| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ < ε := by simpa using hs
  rcases eq_or_lt_of_le hr.2 with rfl | hr1
  · rw [ContinuousWithinAt, φSin_at_one]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [(tendsto_r_mul_one_sub_at_one.mono_left nhdsWithin_le_nhds)
      (Metric.ball_mem_nhds 0 hε)] with s hs
    simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at hs ⊢
    calc
      |φSin t s| = |s * (1 - s)| * |Real.sin (t * Real.log ((1 - s) / s))| := by
            unfold φSin; rw [abs_mul]
      _ ≤ |s * (1 - s)| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ < ε := by simpa using hs
  have hDivPos : (1 - r) / r ≠ 0 := (div_pos (sub_pos.mpr hr1) hr0).ne'
  refine ContinuousAt.continuousWithinAt ?_
  have hDiv : ContinuousAt (fun s : ℝ => (1 - s) / s) r :=
    (continuousAt_const.sub continuousAt_id).div continuousAt_id hr0.ne'
  have hLog : ContinuousAt (fun s : ℝ => Real.log ((1 - s) / s)) r :=
    (Real.continuousAt_log hDivPos).comp (f := fun s : ℝ => (1 - s) / s) hDiv
  exact (continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).mul
    (Real.continuous_sin.continuousAt.comp (continuousAt_const.mul hLog))

private lemma abs_u_mul_log_le_one {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    |u * Real.log u| ≤ 1 := by
  have hLogLe0 : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
  have hLogInv : Real.log u⁻¹ ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu0)
  rw [Real.log_inv] at hLogInv
  have hNegLog : u * (-Real.log u) ≤ 1 - u := by
    calc
      u * (-Real.log u) ≤ u * (u⁻¹ - 1) := mul_le_mul_of_nonneg_left hLogInv hu0.le
      _ = 1 - u := by field_simp [hu0.ne']
  rw [abs_mul, abs_of_pos hu0, abs_of_nonpos hLogLe0]
  linarith

private lemma abs_r_mul_one_sub_mul_log_le_two {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    |r * (1 - r) * Real.log ((1 - r) / r)| ≤ 2 := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · simp
  rcases eq_or_lt_of_le hr.2 with rfl | hr1
  · simp
  have h1r0 : 0 < 1 - r := sub_pos.mpr hr1
  have h1r1 : 1 - r ≤ 1 := by linarith
  have hr1le : r ≤ 1 := hr.2
  rw [Real.log_div h1r0.ne' hr0.ne']
  have hSplit :
      r * (1 - r) * (Real.log (1 - r) - Real.log r) =
        r * ((1 - r) * Real.log (1 - r)) - (1 - r) * (r * Real.log r) := by ring
  rw [hSplit]
  calc
    |r * ((1 - r) * Real.log (1 - r)) - (1 - r) * (r * Real.log r)|
        ≤ |r * ((1 - r) * Real.log (1 - r))| + |(1 - r) * (r * Real.log r)| :=
          abs_sub _ _
    _ = |r| * |(1 - r) * Real.log (1 - r)| + |1 - r| * |r * Real.log r| := by
          rw [abs_mul r ((1 - r) * Real.log (1 - r)), abs_mul (1 - r) (r * Real.log r)]
    _ ≤ 1 * 1 + 1 * 1 := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul (by rw [abs_of_pos hr0]; exact hr1le)
              (abs_u_mul_log_le_one h1r0 h1r1) (abs_nonneg _) zero_le_one
          · exact mul_le_mul (by rw [abs_of_pos h1r0]; exact h1r1)
              (abs_u_mul_log_le_one hr0 hr1le) (abs_nonneg _) zero_le_one
    _ = 2 := by norm_num

private lemma abs_φCos_sub_le (t₁ t₂ : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    |φCos t₁ r - φCos t₂ r| ≤ 2 * |t₁ - t₂| := by
  unfold φCos
  have hr0 : 0 ≤ r * (1 - r) := mul_nonneg hr.1 (sub_nonneg.mpr hr.2)
  have hFactor :
      r * (1 - r) * Real.cos (t₁ * Real.log ((1 - r) / r)) -
          r * (1 - r) * Real.cos (t₂ * Real.log ((1 - r) / r)) =
        (r * (1 - r)) *
          (Real.cos (t₁ * Real.log ((1 - r) / r)) - Real.cos (t₂ * Real.log ((1 - r) / r))) := by
    ring
  rw [hFactor, abs_mul, abs_of_nonneg hr0]
  calc
    r * (1 - r) *
        |Real.cos (t₁ * Real.log ((1 - r) / r)) - Real.cos (t₂ * Real.log ((1 - r) / r))|
        ≤ r * (1 - r) * |t₁ * Real.log ((1 - r) / r) - t₂ * Real.log ((1 - r) / r)| :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) hr0
    _ = |r * (1 - r) * Real.log ((1 - r) / r)| * |t₁ - t₂| := by
          have hArg :
              t₁ * Real.log ((1 - r) / r) - t₂ * Real.log ((1 - r) / r) =
                Real.log ((1 - r) / r) * (t₁ - t₂) := by ring
          rw [hArg, abs_mul, ← mul_assoc, ← abs_of_nonneg hr0,
            ← abs_mul (r * (1 - r)), abs_of_nonneg hr0]
    _ ≤ 2 * |t₁ - t₂| :=
          mul_le_mul_of_nonneg_right (abs_r_mul_one_sub_mul_log_le_two hr) (abs_nonneg _)

private lemma abs_φSin_sub_le (t₁ t₂ : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    |φSin t₁ r - φSin t₂ r| ≤ 2 * |t₁ - t₂| := by
  unfold φSin
  have hr0 : 0 ≤ r * (1 - r) := mul_nonneg hr.1 (sub_nonneg.mpr hr.2)
  have hFactor :
      r * (1 - r) * Real.sin (t₁ * Real.log ((1 - r) / r)) -
          r * (1 - r) * Real.sin (t₂ * Real.log ((1 - r) / r)) =
        (r * (1 - r)) *
          (Real.sin (t₁ * Real.log ((1 - r) / r)) - Real.sin (t₂ * Real.log ((1 - r) / r))) := by
    ring
  rw [hFactor, abs_mul, abs_of_nonneg hr0]
  calc
    r * (1 - r) *
        |Real.sin (t₁ * Real.log ((1 - r) / r)) - Real.sin (t₂ * Real.log ((1 - r) / r))|
        ≤ r * (1 - r) * |t₁ * Real.log ((1 - r) / r) - t₂ * Real.log ((1 - r) / r)| :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) hr0
    _ = |r * (1 - r) * Real.log ((1 - r) / r)| * |t₁ - t₂| := by
          have hArg :
              t₁ * Real.log ((1 - r) / r) - t₂ * Real.log ((1 - r) / r) =
                Real.log ((1 - r) / r) * (t₁ - t₂) := by ring
          rw [hArg, abs_mul, ← mul_assoc, ← abs_of_nonneg hr0,
            ← abs_mul (r * (1 - r)), abs_of_nonneg hr0]
    _ ≤ 2 * |t₁ - t₂| :=
          mul_le_mul_of_nonneg_right (abs_r_mul_one_sub_mul_log_le_two hr) (abs_nonneg _)

/-- Core spectral operator `coreFlow B t = Δ^{it} R (1 - R)` via real `cfc` on `R`. -/
def coreFlow (B : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  cfc (φCos t) (resolventFromB B) + Complex.I • cfc (φSin t) (resolventFromB B)

theorem coreFlow_zero (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) :
    coreFlow B 0 = coreA B := by
  have hSAR : IsSelfAdjoint (resolventFromB B) := resolventFromB_isSelfAdjoint hSA
  unfold coreFlow
  have hCos : cfc (φCos 0) (resolventFromB B) = coreA B := by
    rw [coreA_eq_cfc B hSA]
    exact cfc_congr fun r _ => φCos_zero_left r
  have hSin : cfc (φSin 0) (resolventFromB B) = 0 := by
    have hZ : cfc (φSin 0) (resolventFromB B) = cfc (fun _ : ℝ => (0 : ℝ)) (resolventFromB B) :=
      cfc_congr fun r _ => φSin_zero_left r
    rw [hZ]
    exact cfc_zero ℝ (resolventFromB B)
  rw [hCos, hSin, smul_zero, add_zero]

theorem coreFlow_neg (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (t : ℝ) :
    coreFlow B (-t) = ContinuousLinearMap.adjoint (coreFlow B t) := by
  have hSAR : IsSelfAdjoint (resolventFromB B) := resolventFromB_isSelfAdjoint hSA
  have hCosAdj : ContinuousLinearMap.adjoint (cfc (φCos t) (resolventFromB B)) =
      cfc (φCos t) (resolventFromB B) := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (cfc_predicate (φCos t) (resolventFromB B)).star_eq
  have hSinAdj : ContinuousLinearMap.adjoint (cfc (φSin t) (resolventFromB B)) =
      cfc (φSin t) (resolventFromB B) := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (cfc_predicate (φSin t) (resolventFromB B)).star_eq
  have hCosNeg : cfc (φCos (-t)) (resolventFromB B) = cfc (φCos t) (resolventFromB B) :=
    cfc_congr fun r _ => by simp [φCos]
  have hSinNeg : cfc (φSin (-t)) (resolventFromB B) = -cfc (φSin t) (resolventFromB B) := by
    have hEq : cfc (φSin (-t)) (resolventFromB B) =
        cfc (fun r => -φSin t r) (resolventFromB B) :=
      cfc_congr fun r _ => by simp [φSin]
    rw [hEq, cfc_neg _ (resolventFromB B)]
  unfold coreFlow
  rw [← ContinuousLinearMap.star_eq_adjoint, star_add, star_smul,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    hCosAdj, hSinAdj, Complex.star_def, Complex.conj_I, hCosNeg, hSinNeg,
    neg_smul, smul_neg]

theorem adjoint_coreFlow_mul_coreFlow (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1)
    (t : ℝ) :
    ContinuousLinearMap.adjoint (coreFlow B t) * coreFlow B t = coreA B * coreA B := by
  have hSAR : IsSelfAdjoint (resolventFromB B) := resolventFromB_isSelfAdjoint hSA
  have hSpec := spectrum_resolventFromB_subset_Icc hSA hNorm
  have hCCos : ContinuousOn (φCos t) (spectrum ℝ (resolventFromB B)) :=
    (continuousOn_φCos t).mono hSpec
  have hCSin : ContinuousOn (φSin t) (spectrum ℝ (resolventFromB B)) :=
    (continuousOn_φSin t).mono hSpec
  have hCosAdj : ContinuousLinearMap.adjoint (cfc (φCos t) (resolventFromB B)) =
      cfc (φCos t) (resolventFromB B) := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (cfc_predicate (φCos t) (resolventFromB B)).star_eq
  have hSinAdj : ContinuousLinearMap.adjoint (cfc (φSin t) (resolventFromB B)) =
      cfc (φSin t) (resolventFromB B) := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (cfc_predicate (φSin t) (resolventFromB B)).star_eq
  let C := cfc (φCos t) (resolventFromB B)
  let S := cfc (φSin t) (resolventFromB B)
  have hComm : C * S = S * C := by
    dsimp only [C, S]
    rw [← cfc_mul _ _ (resolventFromB B) hCCos hCSin,
      ← cfc_mul _ _ (resolventFromB B) hCSin hCCos]
    exact cfc_congr fun r _ => mul_comm _ _
  have hAdj : ContinuousLinearMap.adjoint (coreFlow B t) = C - Complex.I • S := by
    change ContinuousLinearMap.adjoint (C + Complex.I • S) = C - Complex.I • S
    rw [← ContinuousLinearMap.star_eq_adjoint, star_add, star_smul,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      hCosAdj, hSinAdj, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hProd : ContinuousLinearMap.adjoint (coreFlow B t) * coreFlow B t = C * C + S * S := by
    rw [hAdj]
    change (C - Complex.I • S) * (C + Complex.I • S) = C * C + S * S
    rw [sub_mul, mul_add, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Complex.I_mul_I,
      neg_one_smul, hComm]
    abel
  rw [hProd]
  dsimp only [C, S]
  rw [← cfc_mul (φCos t) (φCos t) (resolventFromB B) hCCos hCCos,
    ← cfc_mul (φSin t) (φSin t) (resolventFromB B) hCSin hCSin,
    ← cfc_add (a := resolventFromB B) (fun r => φCos t r * φCos t r)
      (fun r => φSin t r * φSin t r) (hCCos.mul hCCos) (hCSin.mul hCSin)]
  have hSqSum :
      cfc (fun r : ℝ => φCos t r * φCos t r + φSin t r * φSin t r) (resolventFromB B) =
        cfc (fun r : ℝ => (r * (1 - r)) * (r * (1 - r))) (resolventFromB B) := by
    refine cfc_congr fun r _ => ?_
    unfold φCos φSin
    have hTrig := Real.cos_sq_add_sin_sq (t * Real.log ((1 - r) / r))
    calc
      r * (1 - r) * Real.cos (t * Real.log ((1 - r) / r)) *
            (r * (1 - r) * Real.cos (t * Real.log ((1 - r) / r))) +
          r * (1 - r) * Real.sin (t * Real.log ((1 - r) / r)) *
            (r * (1 - r) * Real.sin (t * Real.log ((1 - r) / r)))
          = (r * (1 - r)) * (r * (1 - r)) *
              (Real.cos (t * Real.log ((1 - r) / r)) ^ 2 +
                Real.sin (t * Real.log ((1 - r) / r)) ^ 2) := by ring
      _ = (r * (1 - r)) * (r * (1 - r)) * 1 := by rw [hTrig]
      _ = (r * (1 - r)) * (r * (1 - r)) := mul_one _
  have hCA : ContinuousOn (fun r : ℝ => r * (1 - r)) (spectrum ℝ (resolventFromB B)) :=
    (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  rw [hSqSum, cfc_mul _ _ (resolventFromB B) hCA hCA, ← coreA_eq_cfc B hSA]

theorem inner_coreFlow_apply (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1)
    (t : ℝ) (u v : H) :
    ⟪coreFlow B t u, coreFlow B t v⟫_ℂ = ⟪coreA B u, coreA B v⟫_ℂ := by
  have hAdjA : ContinuousLinearMap.adjoint (coreA B) = coreA B := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (coreA_isSelfAdjoint hSA).star_eq
  calc
    ⟪coreFlow B t u, coreFlow B t v⟫_ℂ
        = ⟪u, ContinuousLinearMap.adjoint (coreFlow B t) (coreFlow B t v)⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = ⟪u, (ContinuousLinearMap.adjoint (coreFlow B t) * coreFlow B t) v⟫_ℂ := rfl
    _ = ⟪u, (coreA B * coreA B) v⟫_ℂ := by rw [adjoint_coreFlow_mul_coreFlow B hSA hNorm t]
    _ = ⟪u, coreA B (coreA B v)⟫_ℂ := rfl
    _ = ⟪coreA B u, coreA B v⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left (coreA B), hAdjA]

theorem norm_coreFlow_apply (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1)
    (t : ℝ) (y : H) :
    ‖coreFlow B t y‖ = ‖coreA B y‖ := by
  have h1 : ⟪coreFlow B t y, coreFlow B t y⟫_ℂ = ((‖coreFlow B t y‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  have h2 : ⟪coreA B y, coreA B y⟫_ℂ = ((‖coreA B y‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj, ← h1, ← h2]
  exact inner_coreFlow_apply B hSA hNorm t y y

theorem coreFlow_mul_coreFlow (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1)
    (s t : ℝ) :
    coreFlow B s * coreFlow B t = coreFlow B (s + t) * coreA B := by
  have hSAR : IsSelfAdjoint (resolventFromB B) := resolventFromB_isSelfAdjoint hSA
  have hSpec := spectrum_resolventFromB_subset_Icc hSA hNorm
  have hCS1 := (continuousOn_φCos s).mono hSpec
  have hSS1 := (continuousOn_φSin s).mono hSpec
  have hCT1 := (continuousOn_φCos t).mono hSpec
  have hST1 := (continuousOn_φSin t).mono hSpec
  have hCST := (continuousOn_φCos (s + t)).mono hSpec
  have hSST := (continuousOn_φSin (s + t)).mono hSpec
  have hCA : ContinuousOn (fun r : ℝ => r * (1 - r)) (spectrum ℝ (resolventFromB B)) :=
    (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  unfold coreFlow
  rw [add_mul, mul_add, mul_add,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [coreA_eq_cfc B hSA, add_mul, Algebra.smul_mul_assoc]
  have hReal :
      cfc (φCos s) (resolventFromB B) * cfc (φCos t) (resolventFromB B) +
          -(cfc (φSin s) (resolventFromB B) * cfc (φSin t) (resolventFromB B)) =
        cfc (φCos (s + t)) (resolventFromB B) *
          cfc (fun r : ℝ => r * (1 - r)) (resolventFromB B) := by
    rw [← cfc_mul (φCos s) (φCos t) (resolventFromB B) hCS1 hCT1,
      ← cfc_mul (φSin s) (φSin t) (resolventFromB B) hSS1 hST1,
      ← sub_eq_add_neg,
      ← cfc_sub (fun r => φCos s r * φCos t r) (fun r => φSin s r * φSin t r)
        (resolventFromB B) (hCS1.mul hCT1) (hSS1.mul hST1),
      ← cfc_mul (φCos (s + t)) (fun r : ℝ => r * (1 - r)) (resolventFromB B) hCST hCA]
    refine cfc_congr fun r _ => ?_
    unfold φCos φSin
    have hAddCos := Real.cos_add (s * Real.log ((1 - r) / r)) (t * Real.log ((1 - r) / r))
    rw [← add_mul] at hAddCos
    rw [hAddCos]
    ring
  have hImag :
      cfc (φCos s) (resolventFromB B) * cfc (φSin t) (resolventFromB B) +
          cfc (φSin s) (resolventFromB B) * cfc (φCos t) (resolventFromB B) =
        cfc (φSin (s + t)) (resolventFromB B) *
          cfc (fun r : ℝ => r * (1 - r)) (resolventFromB B) := by
    rw [← cfc_mul (φCos s) (φSin t) (resolventFromB B) hCS1 hST1,
      ← cfc_mul (φSin s) (φCos t) (resolventFromB B) hSS1 hCT1,
      ← cfc_add (a := resolventFromB B) (fun r => φCos s r * φSin t r)
        (fun r => φSin s r * φCos t r) (hCS1.mul hST1) (hSS1.mul hCT1),
      ← cfc_mul (φSin (s + t)) (fun r : ℝ => r * (1 - r)) (resolventFromB B) hSST hCA]
    refine cfc_congr fun r _ => ?_
    unfold φCos φSin
    have hAddSin := Real.sin_add (s * Real.log ((1 - r) / r)) (t * Real.log ((1 - r) / r))
    rw [← add_mul] at hAddSin
    rw [hAddSin]
    ring
  calc
    cfc (φCos s) (resolventFromB B) * cfc (φCos t) (resolventFromB B) +
        Complex.I • (cfc (φCos s) (resolventFromB B) * cfc (φSin t) (resolventFromB B)) +
      (Complex.I • (cfc (φSin s) (resolventFromB B) * cfc (φCos t) (resolventFromB B)) +
        -(cfc (φSin s) (resolventFromB B) * cfc (φSin t) (resolventFromB B)))
        = (cfc (φCos s) (resolventFromB B) * cfc (φCos t) (resolventFromB B) +
            -(cfc (φSin s) (resolventFromB B) * cfc (φSin t) (resolventFromB B))) +
          Complex.I • (cfc (φCos s) (resolventFromB B) * cfc (φSin t) (resolventFromB B) +
            cfc (φSin s) (resolventFromB B) * cfc (φCos t) (resolventFromB B)) := by
          rw [smul_add]
          abel
    _ = cfc (φCos (s + t)) (resolventFromB B) *
            cfc (fun r : ℝ => r * (1 - r)) (resolventFromB B) +
          Complex.I • (cfc (φSin (s + t)) (resolventFromB B) *
            cfc (fun r : ℝ => r * (1 - r)) (resolventFromB B)) := by
          rw [hReal, hImag]

theorem coreFlow_comm_cfc (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1)
    (t : ℝ) (f : ℝ → ℝ) (hf : ContinuousOn f (spectrum ℝ (resolventFromB B))) :
    coreFlow B t * cfc f (resolventFromB B) = cfc f (resolventFromB B) * coreFlow B t := by
  have hSAR : IsSelfAdjoint (resolventFromB B) := resolventFromB_isSelfAdjoint hSA
  have hSpec := spectrum_resolventFromB_subset_Icc hSA hNorm
  have hCCos := (continuousOn_φCos t).mono hSpec
  have hCSin := (continuousOn_φSin t).mono hSpec
  have hC1 :
      cfc (φCos t) (resolventFromB B) * cfc f (resolventFromB B) =
        cfc f (resolventFromB B) * cfc (φCos t) (resolventFromB B) := by
    rw [← cfc_mul _ _ (resolventFromB B) hCCos hf, ← cfc_mul _ _ (resolventFromB B) hf hCCos]
    exact cfc_congr fun r _ => mul_comm _ _
  have hC2 :
      cfc (φSin t) (resolventFromB B) * cfc f (resolventFromB B) =
        cfc f (resolventFromB B) * cfc (φSin t) (resolventFromB B) := by
    rw [← cfc_mul _ _ (resolventFromB B) hCSin hf, ← cfc_mul _ _ (resolventFromB B) hf hCSin]
    exact cfc_congr fun r _ => mul_comm _ _
  unfold coreFlow
  rw [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hC1, hC2]

theorem coreFlow_comm_coreA (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1) (t : ℝ) :
    coreFlow B t * coreA B = coreA B * coreFlow B t := by
  rw [coreA_eq_cfc B hSA]
  exact coreFlow_comm_cfc B hSA hNorm t (fun r : ℝ => r * (1 - r))
    ((continuous_id.mul (continuous_const.sub continuous_id)).continuousOn)

theorem norm_coreFlow_sub_coreFlow_le (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1)
    (t₁ t₂ : ℝ) :
    ‖coreFlow B t₁ - coreFlow B t₂‖ ≤ 4 * |t₁ - t₂| := by
  have hSAR : IsSelfAdjoint (resolventFromB B) := resolventFromB_isSelfAdjoint hSA
  have hSpec := spectrum_resolventFromB_subset_Icc hSA hNorm
  have hDiff :
      coreFlow B t₁ - coreFlow B t₂ =
        cfc (fun r => φCos t₁ r - φCos t₂ r) (resolventFromB B) +
          Complex.I • cfc (fun r => φSin t₁ r - φSin t₂ r) (resolventFromB B) := by
    unfold coreFlow
    rw [cfc_sub _ _ (resolventFromB B) ((continuousOn_φCos t₁).mono hSpec)
        ((continuousOn_φCos t₂).mono hSpec),
      cfc_sub _ _ (resolventFromB B) ((continuousOn_φSin t₁).mono hSpec)
        ((continuousOn_φSin t₂).mono hSpec),
      smul_sub]
    abel
  rw [hDiff]
  have hCosNorm :
      ‖cfc (fun r => φCos t₁ r - φCos t₂ r) (resolventFromB B)‖ ≤ 2 * |t₁ - t₂| :=
    norm_cfc_le (mul_nonneg (by norm_num) (abs_nonneg _)) fun r hr =>
      abs_φCos_sub_le t₁ t₂ (hSpec hr)
  have hSinNorm :
      ‖cfc (fun r => φSin t₁ r - φSin t₂ r) (resolventFromB B)‖ ≤ 2 * |t₁ - t₂| :=
    norm_cfc_le (mul_nonneg (by norm_num) (abs_nonneg _)) fun r hr =>
      abs_φSin_sub_le t₁ t₂ (hSpec hr)
  calc
    ‖cfc (fun r => φCos t₁ r - φCos t₂ r) (resolventFromB B) +
        Complex.I • cfc (fun r => φSin t₁ r - φSin t₂ r) (resolventFromB B)‖
        ≤ ‖cfc (fun r => φCos t₁ r - φCos t₂ r) (resolventFromB B)‖ +
            ‖Complex.I • cfc (fun r => φSin t₁ r - φSin t₂ r) (resolventFromB B)‖ :=
          norm_add_le _ _
    _ = ‖cfc (fun r => φCos t₁ r - φCos t₂ r) (resolventFromB B)‖ +
          ‖cfc (fun r => φSin t₁ r - φSin t₂ r) (resolventFromB B)‖ := by
          rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ 2 * |t₁ - t₂| + 2 * |t₁ - t₂| := add_le_add hCosNorm hSinNorm
    _ = 4 * |t₁ - t₂| := by ring

/-- Unitary modular flow `Δ^{it} : H →L[ℂ] H` constructed via `cfc` and
`LinearMap.extendOfNorm` along `DenseRange (R (1 - R))` without any spectral gap. -/
def modularFlow (B : H →L[ℂ] H) (_hSA : IsSelfAdjoint B) (_hNorm : ‖B‖ ≤ 1)
    (_hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B))
    (_hInjMinus : Function.Injective ((1 : H →L[ℂ] H) - B)) (t : ℝ) : H →L[ℂ] H :=
  (coreFlow B t).toLinearMap.extendOfNorm (coreA B).toLinearMap

theorem modularFlow_apply_coreA (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B))
    (hInjMinus : Function.Injective ((1 : H →L[ℂ] H) - B)) (t : ℝ) (y : H) :
    modularFlow B hSA hNorm hInjPlus hInjMinus t (coreA B y) = coreFlow B t y := by
  unfold modularFlow
  refine LinearMap.extendOfNorm_eq (denseRange_coreA hSA hInjPlus hInjMinus) ?_ y
  refine ⟨1, fun z => ?_⟩
  change ‖coreFlow B t z‖ ≤ 1 * ‖coreA B z‖
  rw [one_mul, norm_coreFlow_apply B hSA hNorm t z]

theorem modularFlow_comp_coreA (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B))
    (hInjMinus : Function.Injective ((1 : H →L[ℂ] H) - B)) (t : ℝ) :
    modularFlow B hSA hNorm hInjPlus hInjMinus t * coreA B = coreFlow B t := by
  ext y
  exact modularFlow_apply_coreA B hSA hNorm hInjPlus hInjMinus t y

theorem modularFlow_zero (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B))
    (hInjMinus : Function.Injective ((1 : H →L[ℂ] H) - B)) :
    modularFlow B hSA hNorm hInjPlus hInjMinus 0 = 1 := by
  refine DFunLike.coe_injective
    ((denseRange_coreA hSA hInjPlus hInjMinus).equalizer
      (modularFlow B hSA hNorm hInjPlus hInjMinus 0).continuous continuous_id ?_)
  funext y
  change modularFlow B hSA hNorm hInjPlus hInjMinus 0 (coreA B y) = coreA B y
  rw [modularFlow_apply_coreA, coreFlow_zero B hSA]

theorem modularFlow_isometry (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B))
    (hInjMinus : Function.Injective ((1 : H →L[ℂ] H) - B)) (t : ℝ) (x : H) :
    ‖modularFlow B hSA hNorm hInjPlus hInjMinus t x‖ = ‖x‖ := by
  refine (denseRange_coreA hSA hInjPlus hInjMinus).induction ?_
    (isClosed_eq (modularFlow B hSA hNorm hInjPlus hInjMinus t).continuous.norm continuous_norm) x
  rintro _ ⟨y, rfl⟩
  rw [modularFlow_apply_coreA, norm_coreFlow_apply B hSA hNorm t y]

theorem modularFlow_inner (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B))
    (hInjMinus : Function.Injective ((1 : H →L[ℂ] H) - B)) (t : ℝ) (x y : H) :
    ⟪modularFlow B hSA hNorm hInjPlus hInjMinus t x,
      modularFlow B hSA hNorm hInjPlus hInjMinus t y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have hDense := denseRange_coreA hSA hInjPlus hInjMinus
  have hLeft : ∀ u : H,
      ⟪modularFlow B hSA hNorm hInjPlus hInjMinus t (coreA B u),
        modularFlow B hSA hNorm hInjPlus hInjMinus t y⟫_ℂ = ⟪coreA B u, y⟫_ℂ := by
    intro u
    refine hDense.induction ?_ (isClosed_eq
      (continuous_const.inner (modularFlow B hSA hNorm hInjPlus hInjMinus t).continuous)
      (continuous_const.inner continuous_id)) y
    rintro _ ⟨v, rfl⟩
    rw [modularFlow_apply_coreA, modularFlow_apply_coreA]
    exact inner_coreFlow_apply B hSA hNorm t u v
  refine hDense.induction ?_ (isClosed_eq
    ((modularFlow B hSA hNorm hInjPlus hInjMinus t).continuous.inner continuous_const)
    (continuous_id.inner continuous_const)) x
  rintro _ ⟨u, rfl⟩
  exact hLeft u

theorem modularFlow_add (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B))
    (hInjMinus : Function.Injective ((1 : H →L[ℂ] H) - B)) (s t : ℝ) :
    modularFlow B hSA hNorm hInjPlus hInjMinus (s + t) =
      modularFlow B hSA hNorm hInjPlus hInjMinus s *
        modularFlow B hSA hNorm hInjPlus hInjMinus t := by
  have hDense := denseRange_coreA hSA hInjPlus hInjMinus
  have hDense2 : DenseRange (coreA B * coreA B) := hDense.comp hDense (coreA B).continuous
  refine DFunLike.coe_injective (hDense2.equalizer
    (modularFlow B hSA hNorm hInjPlus hInjMinus (s + t)).continuous
    ((modularFlow B hSA hNorm hInjPlus hInjMinus s *
      modularFlow B hSA hNorm hInjPlus hInjMinus t).continuous) ?_)
  funext y
  change modularFlow B hSA hNorm hInjPlus hInjMinus (s + t) (coreA B (coreA B y)) =
    modularFlow B hSA hNorm hInjPlus hInjMinus s
      (modularFlow B hSA hNorm hInjPlus hInjMinus t (coreA B (coreA B y)))
  rw [modularFlow_apply_coreA, modularFlow_apply_coreA]
  have hComm : coreFlow B t (coreA B y) = coreA B (coreFlow B t y) :=
    congrArg (fun F : H →L[ℂ] H => F y) (coreFlow_comm_coreA B hSA hNorm t)
  rw [hComm, modularFlow_apply_coreA]
  exact (congrArg (fun F : H →L[ℂ] H => F y) (coreFlow_mul_coreFlow B hSA hNorm s t)).symm

theorem modularFlow_adjoint (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B))
    (hInjMinus : Function.Injective ((1 : H →L[ℂ] H) - B)) (t : ℝ) :
    ContinuousLinearMap.adjoint (modularFlow B hSA hNorm hInjPlus hInjMinus t) =
      modularFlow B hSA hNorm hInjPlus hInjMinus (-t) := by
  have hAdjLeft :
      ContinuousLinearMap.adjoint (modularFlow B hSA hNorm hInjPlus hInjMinus t) *
        modularFlow B hSA hNorm hInjPlus hInjMinus t = 1 := by
    ext x
    refine ext_inner_left ℂ fun y => ?_
    change ⟪y, ContinuousLinearMap.adjoint (modularFlow B hSA hNorm hInjPlus hInjMinus t)
        (modularFlow B hSA hNorm hInjPlus hInjMinus t x)⟫_ℂ = ⟪y, x⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact modularFlow_inner B hSA hNorm hInjPlus hInjMinus t y x
  have hMulNeg :
      modularFlow B hSA hNorm hInjPlus hInjMinus t *
        modularFlow B hSA hNorm hInjPlus hInjMinus (-t) = 1 := by
    rw [← modularFlow_add, add_neg_cancel, modularFlow_zero]
  calc
    ContinuousLinearMap.adjoint (modularFlow B hSA hNorm hInjPlus hInjMinus t)
        = ContinuousLinearMap.adjoint (modularFlow B hSA hNorm hInjPlus hInjMinus t) *
            (modularFlow B hSA hNorm hInjPlus hInjMinus t *
              modularFlow B hSA hNorm hInjPlus hInjMinus (-t)) := by
          rw [hMulNeg, mul_one]
    _ = (ContinuousLinearMap.adjoint (modularFlow B hSA hNorm hInjPlus hInjMinus t) *
            modularFlow B hSA hNorm hInjPlus hInjMinus t) *
          modularFlow B hSA hNorm hInjPlus hInjMinus (-t) := (mul_assoc _ _ _).symm
    _ = modularFlow B hSA hNorm hInjPlus hInjMinus (-t) := by
          rw [hAdjLeft, one_mul]

theorem modularFlow_unitary_left (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B))
    (hInjMinus : Function.Injective ((1 : H →L[ℂ] H) - B)) (t : ℝ) :
    ContinuousLinearMap.adjoint (modularFlow B hSA hNorm hInjPlus hInjMinus t) *
      modularFlow B hSA hNorm hInjPlus hInjMinus t = 1 := by
  rw [modularFlow_adjoint, ← modularFlow_add, neg_add_cancel, modularFlow_zero]

theorem modularFlow_unitary_right (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B))
    (hInjMinus : Function.Injective ((1 : H →L[ℂ] H) - B)) (t : ℝ) :
    modularFlow B hSA hNorm hInjPlus hInjMinus t *
      ContinuousLinearMap.adjoint (modularFlow B hSA hNorm hInjPlus hInjMinus t) = 1 := by
  rw [modularFlow_adjoint, ← modularFlow_add, add_neg_cancel, modularFlow_zero]

/-- Strong continuity `t ↦ Δ^{it} x` for every `x : H`, without spectral gap. -/
theorem modularFlow_strongContinuous (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B))
    (hInjMinus : Function.Injective ((1 : H →L[ℂ] H) - B)) (x : H) :
    Continuous (fun t : ℝ => modularFlow B hSA hNorm hInjPlus hInjMinus t x) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hDense := denseRange_coreA hSA hInjPlus hInjMinus
  have hxMem : x ∈ closure (Set.range (coreA B)) := by
    rw [hDense.closure_eq]
    exact Set.mem_univ x
  rcases Metric.mem_closure_iff.mp hxMem (ε / 3) (by linarith) with ⟨_, ⟨y, rfl⟩, hyDist⟩
  have hyNorm : ‖x - coreA B y‖ < ε / 3 := by
    simpa [dist_eq_norm] using hyDist
  let δ : ℝ := ε / (12 * (‖y‖ + 1))
  have hδPos : 0 < δ := by
    have hDen : 0 < 12 * (‖y‖ + 1) := by positivity
    exact div_pos hε hDen
  refine ⟨δ, hδPos, fun {t} ht => ?_⟩
  rw [Real.dist_eq] at ht
  rw [dist_eq_norm]
  have hTri :
      ‖modularFlow B hSA hNorm hInjPlus hInjMinus t x -
          modularFlow B hSA hNorm hInjPlus hInjMinus t₀ x‖
        ≤ ‖modularFlow B hSA hNorm hInjPlus hInjMinus t (x - coreA B y)‖ +
          ‖coreFlow B t y - coreFlow B t₀ y‖ +
          ‖modularFlow B hSA hNorm hInjPlus hInjMinus t₀ (coreA B y - x)‖ := by
    have hSplit :
        modularFlow B hSA hNorm hInjPlus hInjMinus t x -
            modularFlow B hSA hNorm hInjPlus hInjMinus t₀ x =
          modularFlow B hSA hNorm hInjPlus hInjMinus t (x - coreA B y) +
            (coreFlow B t y - coreFlow B t₀ y) +
            modularFlow B hSA hNorm hInjPlus hInjMinus t₀ (coreA B y - x) := by
      rw [map_sub, map_sub, modularFlow_apply_coreA, modularFlow_apply_coreA]
      abel
    rw [hSplit]
    have hN1 := norm_add_le
      (modularFlow B hSA hNorm hInjPlus hInjMinus t (x - coreA B y) +
        (coreFlow B t y - coreFlow B t₀ y))
      (modularFlow B hSA hNorm hInjPlus hInjMinus t₀ (coreA B y - x))
    have hN2 := norm_add_le
      (modularFlow B hSA hNorm hInjPlus hInjMinus t (x - coreA B y))
      (coreFlow B t y - coreFlow B t₀ y)
    linarith
  have h1 : ‖modularFlow B hSA hNorm hInjPlus hInjMinus t (x - coreA B y)‖ < ε / 3 := by
    rw [modularFlow_isometry]
    exact hyNorm
  have h3 : ‖modularFlow B hSA hNorm hInjPlus hInjMinus t₀ (coreA B y - x)‖ < ε / 3 := by
    rw [modularFlow_isometry, norm_sub_rev]
    exact hyNorm
  have h2 : ‖coreFlow B t y - coreFlow B t₀ y‖ < ε / 3 := by
    have hOp : ‖coreFlow B t y - coreFlow B t₀ y‖ ≤ 4 * |t - t₀| * ‖y‖ := by
      calc
        ‖coreFlow B t y - coreFlow B t₀ y‖
            = ‖(coreFlow B t - coreFlow B t₀) y‖ := rfl
        _ ≤ ‖coreFlow B t - coreFlow B t₀‖ * ‖y‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ (4 * |t - t₀|) * ‖y‖ :=
              mul_le_mul_of_nonneg_right
                (norm_coreFlow_sub_coreFlow_le B hSA hNorm t t₀) (norm_nonneg y)
    have hBound : 4 * |t - t₀| * ‖y‖ < ε / 3 := by
      have hMul : 4 * |t - t₀| * ‖y‖ ≤ 4 * |t - t₀| * (‖y‖ + 1) := by
        gcongr
        linarith
      have hStrict : 4 * |t - t₀| * (‖y‖ + 1) < 4 * δ * (‖y‖ + 1) := by
        gcongr
      have hEqEps : 4 * δ * (‖y‖ + 1) = ε / 3 := by
        dsimp only [δ]
        have hDen : ‖y‖ + 1 ≠ 0 := by positivity
        field_simp [hDen]
        norm_num
      linarith
    exact hOp.trans_lt hBound
  linarith

theorem modularFlow_comm_cfc (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B))
    (hInjMinus : Function.Injective ((1 : H →L[ℂ] H) - B)) (t : ℝ)
    (f : ℝ → ℝ) (hf : ContinuousOn f (spectrum ℝ (resolventFromB B))) :
    modularFlow B hSA hNorm hInjPlus hInjMinus t * cfc f (resolventFromB B) =
      cfc f (resolventFromB B) * modularFlow B hSA hNorm hInjPlus hInjMinus t := by
  have hDense := denseRange_coreA hSA hInjPlus hInjMinus
  refine DFunLike.coe_injective (hDense.equalizer
    (modularFlow B hSA hNorm hInjPlus hInjMinus t * cfc f (resolventFromB B)).continuous
    (cfc f (resolventFromB B) * modularFlow B hSA hNorm hInjPlus hInjMinus t).continuous ?_)
  funext y
  change modularFlow B hSA hNorm hInjPlus hInjMinus t (cfc f (resolventFromB B) (coreA B y)) =
    cfc f (resolventFromB B) (modularFlow B hSA hNorm hInjPlus hInjMinus t (coreA B y))
  have hSAR : IsSelfAdjoint (resolventFromB B) := resolventFromB_isSelfAdjoint hSA
  have hCA : ContinuousOn (fun r : ℝ => r * (1 - r)) (spectrum ℝ (resolventFromB B)) :=
    (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  have hCommA : cfc f (resolventFromB B) * coreA B = coreA B * cfc f (resolventFromB B) := by
    rw [coreA_eq_cfc B hSA, ← cfc_mul _ _ (resolventFromB B) hf hCA,
      ← cfc_mul _ _ (resolventFromB B) hCA hf]
    exact cfc_congr fun r _ => mul_comm _ _
  have h1 : cfc f (resolventFromB B) (coreA B y) = coreA B (cfc f (resolventFromB B) y) :=
    congrArg (fun F : H →L[ℂ] H => F y) hCommA
  rw [h1, modularFlow_apply_coreA, modularFlow_apply_coreA]
  exact congrArg (fun F : H →L[ℂ] H => F y) (coreFlow_comm_cfc B hSA hNorm t f hf)

theorem modularFlow_comm_resolventFromB (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B)
    (hNorm : ‖B‖ ≤ 1) (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B))
    (hInjMinus : Function.Injective ((1 : H →L[ℂ] H) - B)) (t : ℝ) :
    modularFlow B hSA hNorm hInjPlus hInjMinus t * resolventFromB B =
      resolventFromB B * modularFlow B hSA hNorm hInjPlus hInjMinus t := by
  have hSAR : IsSelfAdjoint (resolventFromB B) := resolventFromB_isSelfAdjoint hSA
  have h := modularFlow_comm_cfc B hSA hNorm hInjPlus hInjMinus t (fun r : ℝ => r)
    continuous_id.continuousOn
  rwa [cfc_id' ℝ (resolventFromB B)] at h

theorem modularFlow_comm_B (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B))
    (hInjMinus : Function.Injective ((1 : H →L[ℂ] H) - B)) (t : ℝ) :
    modularFlow B hSA hNorm hInjPlus hInjMinus t * B =
      B * modularFlow B hSA hNorm hInjPlus hInjMinus t := by
  calc
    modularFlow B hSA hNorm hInjPlus hInjMinus t * B
        = modularFlow B hSA hNorm hInjPlus hInjMinus t *
            ((2 : ℝ) • resolventFromB B - 1) := by rw [two_smul_resolventFromB_sub_one]
    _ = (2 : ℝ) • (modularFlow B hSA hNorm hInjPlus hInjMinus t * resolventFromB B) -
          modularFlow B hSA hNorm hInjPlus hInjMinus t := by
          rw [mul_sub, mul_one, Algebra.mul_smul_comm]
    _ = (2 : ℝ) • (resolventFromB B * modularFlow B hSA hNorm hInjPlus hInjMinus t) -
          modularFlow B hSA hNorm hInjPlus hInjMinus t := by
          rw [modularFlow_comm_resolventFromB]
    _ = ((2 : ℝ) • resolventFromB B - 1) *
          modularFlow B hSA hNorm hInjPlus hInjMinus t := by
          rw [sub_mul, one_mul, Algebra.smul_mul_assoc]
    _ = B * modularFlow B hSA hNorm hInjPlus hInjMinus t := by
          rw [two_smul_resolventFromB_sub_one]

theorem modularFlow_preserves_dom (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B))
    (hInjMinus : Function.Injective ((1 : H →L[ℂ] H) - B)) (t : ℝ)
    {x : H} (hx : x ∈ modularDom B) :
    modularFlow B hSA hNorm hInjPlus hInjMinus t x ∈ modularDom B := by
  rcases hx with ⟨z, rfl⟩
  refine ⟨modularFlow B hSA hNorm hInjPlus hInjMinus t z, ?_⟩
  have hComm :
      modularFlow B hSA hNorm hInjPlus hInjMinus t * ((1 : H →L[ℂ] H) + B) =
        ((1 : H →L[ℂ] H) + B) * modularFlow B hSA hNorm hInjPlus hInjMinus t := by
    rw [mul_add, add_mul, mul_one, one_mul,
      modularFlow_comm_B B hSA hNorm hInjPlus hInjMinus t]
  exact (congrArg (fun F : H →L[ℂ] H => F z) hComm).symm

theorem modularFlow_comm_modularFun (B : H →L[ℂ] H) (hSA : IsSelfAdjoint B) (hNorm : ‖B‖ ≤ 1)
    (hInjPlus : Function.Injective ((1 : H →L[ℂ] H) + B))
    (hInjMinus : Function.Injective ((1 : H →L[ℂ] H) - B)) (t : ℝ)
    {x : H} (hx : x ∈ modularDom B) :
    modularFun B hInjPlus
        ⟨modularFlow B hSA hNorm hInjPlus hInjMinus t x,
          modularFlow_preserves_dom B hSA hNorm hInjPlus hInjMinus t hx⟩ =
      modularFlow B hSA hNorm hInjPlus hInjMinus t (modularFun B hInjPlus ⟨x, hx⟩) := by
  rcases hx with ⟨z, rfl⟩
  have hCommPlus :
      modularFlow B hSA hNorm hInjPlus hInjMinus t (((1 : H →L[ℂ] H) + B) z) =
        ((1 : H →L[ℂ] H) + B) (modularFlow B hSA hNorm hInjPlus hInjMinus t z) := by
    exact congrArg (fun F : H →L[ℂ] H => F z)
      (by
        rw [mul_add, add_mul, mul_one, one_mul,
          modularFlow_comm_B B hSA hNorm hInjPlus hInjMinus t] :
        modularFlow B hSA hNorm hInjPlus hInjMinus t * ((1 : H →L[ℂ] H) + B) =
          ((1 : H →L[ℂ] H) + B) * modularFlow B hSA hNorm hInjPlus hInjMinus t)
  have hCommMinus :
      modularFlow B hSA hNorm hInjPlus hInjMinus t (((1 : H →L[ℂ] H) - B) z) =
        ((1 : H →L[ℂ] H) - B) (modularFlow B hSA hNorm hInjPlus hInjMinus t z) := by
    exact congrArg (fun F : H →L[ℂ] H => F z)
      (by
        rw [mul_sub, sub_mul, mul_one, one_mul,
          modularFlow_comm_B B hSA hNorm hInjPlus hInjMinus t] :
        modularFlow B hSA hNorm hInjPlus hInjMinus t * ((1 : H →L[ℂ] H) - B) =
          ((1 : H →L[ℂ] H) - B) * modularFlow B hSA hNorm hInjPlus hInjMinus t)
  have hSubL :
      (⟨modularFlow B hSA hNorm hInjPlus hInjMinus t (((1 : H →L[ℂ] H) + B).toLinearMap z),
          modularFlow_preserves_dom B hSA hNorm hInjPlus hInjMinus t ⟨z, rfl⟩⟩ : modularDom B) =
        ⟨((1 : H →L[ℂ] H) + B) (modularFlow B hSA hNorm hInjPlus hInjMinus t z),
          ⟨modularFlow B hSA hNorm hInjPlus hInjMinus t z, rfl⟩⟩ :=
    Subtype.ext hCommPlus
  have hSubR :
      (⟨((1 : H →L[ℂ] H) + B).toLinearMap z, ⟨z, rfl⟩⟩ : modularDom B) =
        ⟨((1 : H →L[ℂ] H) + B) z, ⟨z, rfl⟩⟩ := rfl
  rw [hSubL, modularFun_one_add_apply, hSubR, modularFun_one_add_apply, hCommMinus]

end ModularFlowConstruction

end InfoGeometry.Analysis.RieffelVanDaeleSpectralTomitaBridge

end

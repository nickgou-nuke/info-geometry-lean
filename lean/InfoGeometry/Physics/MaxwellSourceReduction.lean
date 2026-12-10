/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.SolderingSpinConnectionBogoliubov
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.BilinearForm
set_option autoImplicit false

/-!
# Real Maxwell source reduction at a nonzero null momentum

This file uses the existing `eta4` matrix with signature `(+---)` on
`Fin 4 → ℝ`. At momentum `(ω, 0, 0, ω)` with `ω ≠ 0`, the Ward constraint
is `J 0 = J 3`. Its source space is explicitly parametrized by three real
coordinates. The restriction of `eta4.toBilin'` has the longitudinal line
as its radical, and its native quotient is linearly equivalent to `Fin 2 → ℝ`.

The source is Carlo Marzo, *Kummitus: a light-weight toolbox for counting DOF
in perturbative QFT*, arXiv:2603.22451v1, equation (10), page 4 and the Maxwell
source solution and Figure 1, page 6. These are finite real linear-algebra
statements. They do not derive the Maxwell kinetic operator, an analytic
propagator or a Laurent expansion, nor a quantum interpretation of the quotient.
-/

noncomputable section

namespace InfoGeometry.Physics.MaxwellSourceReduction

open SolderingSpinConnectionBogoliubov
open scoped Matrix

/-- The Ward hyperplane, formed as the kernel of the difference of two
native coordinate projections. -/
def sourceSpace : Submodule ℝ (Fin 4 → ℝ) :=
  LinearMap.ker ((LinearMap.proj 0 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj 3)

@[simp] theorem mem_sourceSpace (J : Fin 4 → ℝ) :
    J ∈ sourceSpace ↔ J 0 = J 3 := by
  simp [sourceSpace, LinearMap.mem_ker, sub_eq_zero]

/-- Coordinate readout of the existing Lorentz matrix, without defining a
second Minkowski form. -/
theorem eta4_toBilin'_apply (J K : Fin 4 → ℝ) :
    eta4.toBilin' J K =
      J 0 * K 0 - J 1 * K 1 - J 2 * K 2 - J 3 * K 3 := by
  simp [Matrix.toBilin'_apply, eta4, Fin.sum_univ_four, Matrix.diagonal]
  ring

/-- The momentum used in the reduction is genuinely nonzero and null. -/
theorem momentum_nonzero_and_null (ω : ℝ) (hω : ω ≠ 0) :
    (![ω, 0, 0, ω] : Fin 4 → ℝ) ≠ 0 ∧
      eta4.toBilin' ![ω, 0, 0, ω] ![ω, 0, 0, ω] = 0 := by
  constructor
  · intro h
    apply hω
    simpa using congrFun h 0
  · rw [eta4_toBilin'_apply]
    simp

/-- At a nonzero null momentum, the Lorentz Ward equation is exactly the
coordinate hyperplane used below. -/
theorem ward_iff_mem_sourceSpace (ω : ℝ) (hω : ω ≠ 0) (J : Fin 4 → ℝ) :
    eta4.toBilin' ![ω, 0, 0, ω] J = 0 ↔ J ∈ sourceSpace := by
  have hpair : eta4.toBilin' ![ω, 0, 0, ω] J = ω * (J 0 - J 3) := by
    rw [eta4_toBilin'_apply]
    simp
    ring
  rw [hpair, mem_sourceSpace, mul_eq_zero]
  simp [hω, sub_eq_zero]

/-- Every constrained source is represented exactly once by the three
coordinates `(J 0, J 1, J 2)`. -/
def sourceParam : (Fin 3 → ℝ) ≃ₗ[ℝ] sourceSpace where
  toFun u := ⟨![u 0, u 1, u 2, u 0], by simp⟩
  invFun J := ![(J : Fin 4 → ℝ) 0, (J : Fin 4 → ℝ) 1, (J : Fin 4 → ℝ) 2]
  left_inv u := by
    funext i
    fin_cases i <;> rfl
  right_inv J := by
    apply Subtype.ext
    funext i
    have hJ := (mem_sourceSpace (J : Fin 4 → ℝ)).mp J.property
    fin_cases i <;> simp [hJ]
  map_add' u v := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  map_smul' r u := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl

theorem sourceSpace_finrank : Module.finrank ℝ sourceSpace = 3 := by
  simpa using sourceParam.symm.finrank_eq

/-- Restriction of the existing metric by Mathlib's native bilinear-form API. -/
def sourceForm : LinearMap.BilinForm ℝ sourceSpace :=
  eta4.toBilin'.restrict sourceSpace

/-- Temporal and longitudinal terms cancel for every pair of Ward sources. -/
@[simp] theorem sourceForm_apply (J K : sourceSpace) :
    sourceForm J K =
      -((J : Fin 4 → ℝ) 1 * (K : Fin 4 → ℝ) 1 +
        (J : Fin 4 → ℝ) 2 * (K : Fin 4 → ℝ) 2) := by
  change eta4.toBilin' (J : Fin 4 → ℝ) (K : Fin 4 → ℝ) = _
  rw [eta4_toBilin'_apply]
  rw [(mem_sourceSpace (J : Fin 4 → ℝ)).mp J.property,
    (mem_sourceSpace (K : Fin 4 → ℝ)).mp K.property]
  ring

theorem sourceForm_swap (J K : sourceSpace) :
    sourceForm J K = sourceForm K J := by
  simp only [sourceForm_apply]
  ring

/-- The two transverse source coordinates. -/
def transverse : sourceSpace →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun J := ![(J : Fin 4 → ℝ) 1, (J : Fin 4 → ℝ) 2]
  map_add' J K := by
    funext i
    fin_cases i <;> rfl
  map_smul' r J := by
    funext i
    fin_cases i <;> rfl

theorem transverse_surjective : Function.Surjective transverse := by
  intro v
  refine ⟨sourceParam ![0, v 0, v 1], ?_⟩
  funext i
  fin_cases i <;> rfl

/-- The radical of the restricted form is exactly the kernel of transverse
readout; both sides are native Mathlib linear-map kernels. -/
theorem sourceForm_ker_eq_transverse_ker :
    LinearMap.ker sourceForm = LinearMap.ker transverse := by
  ext J
  simp only [LinearMap.mem_ker]
  constructor
  · intro h
    have h₁ := congrArg
      (fun f : sourceSpace →ₗ[ℝ] ℝ => f (sourceParam ![0, 1, 0])) h
    have h₂ := congrArg
      (fun f : sourceSpace →ₗ[ℝ] ℝ => f (sourceParam ![0, 0, 1])) h
    have hJ₁ : (J : Fin 4 → ℝ) 1 = 0 := by
      simpa [sourceParam] using h₁
    have hJ₂ : (J : Fin 4 → ℝ) 2 = 0 := by
      simpa [sourceParam] using h₂
    funext i
    fin_cases i
    · exact hJ₁
    · exact hJ₂
  · intro h
    have hJ₁ : (J : Fin 4 → ℝ) 1 = 0 := congrFun h 0
    have hJ₂ : (J : Fin 4 → ℝ) 2 = 0 := congrFun h 1
    ext K
    simp [hJ₁, hJ₂]

/-- Longitudinal sources are the scalar multiples of `(1, 0, 0, 1)`. -/
def longitudinal : ℝ →ₗ[ℝ] sourceSpace where
  toFun t := sourceParam ![t, 0, 0]
  map_add' s t := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [sourceParam]
  map_smul' r t := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [sourceParam]

theorem longitudinal_injective : Function.Injective longitudinal := by
  intro s t h
  have h₀ := congrArg (fun J : sourceSpace => (J : Fin 4 → ℝ) 0) h
  simpa [longitudinal, sourceParam] using h₀

/-- The radical consists of the entire longitudinal line and no other sources. -/
theorem longitudinal_range_eq_radical :
    LinearMap.range longitudinal = LinearMap.ker sourceForm := by
  rw [sourceForm_ker_eq_transverse_ker]
  ext J
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨t, rfl⟩
    funext i
    fin_cases i <;> rfl
  · intro h
    have hJ₁ : (J : Fin 4 → ℝ) 1 = 0 := congrFun h 0
    have hJ₂ : (J : Fin 4 → ℝ) 2 = 0 := congrFun h 1
    have hJ := (mem_sourceSpace (J : Fin 4 → ℝ)).mp J.property
    refine ⟨(J : Fin 4 → ℝ) 0, ?_⟩
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [longitudinal, sourceParam, hJ₁, hJ₂, hJ]

/-- A constructed linear equivalence identifies the radical with one real
coordinate; its dimension is not supplied as an assumption. -/
def longitudinalEquivRadical : ℝ ≃ₗ[ℝ] LinearMap.ker sourceForm :=
  (LinearEquiv.ofInjective longitudinal longitudinal_injective).trans
    (LinearEquiv.ofEq _ _ longitudinal_range_eq_radical)

theorem radical_finrank : Module.finrank ℝ (LinearMap.ker sourceForm) = 1 := by
  rw [← longitudinalEquivRadical.finrank_eq]
  exact CommSemiring.finrank_self ℝ

/-- The genuine quotient by the metric radical has precisely the two
transverse coordinates, by Mathlib's first isomorphism theorem. -/
def quotientEquivTransverse :
    (sourceSpace ⧸ LinearMap.ker sourceForm) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  (Submodule.quotEquivOfEq _ _ sourceForm_ker_eq_transverse_ker).trans
    (transverse.quotKerEquivOfSurjective transverse_surjective)

@[simp] theorem quotientEquivTransverse_mk (J : sourceSpace) :
    quotientEquivTransverse (Submodule.Quotient.mk J) = transverse J := by
  simp [quotientEquivTransverse]

theorem quotient_finrank :
    Module.finrank ℝ (sourceSpace ⧸ LinearMap.ker sourceForm) = 2 := by
  simpa using quotientEquivTransverse.finrank_eq

/-- The quotient coordinate map also preserves the descended pairing, with
the minus sign imposed by the existing `(+---)` convention. -/
theorem sourceForm_eq_quotient_pairing (J K : sourceSpace) :
    sourceForm J K =
      -dotProduct (quotientEquivTransverse (Submodule.Quotient.mk J))
        (quotientEquivTransverse (Submodule.Quotient.mk K)) := by
  simp [dotProduct, Fin.sum_univ_two, transverse]

theorem neg_sourceForm_self_nonneg (J : sourceSpace) :
    0 ≤ -sourceForm J J := by
  rw [sourceForm_apply]
  nlinarith [sq_nonneg ((J : Fin 4 → ℝ) 1),
    sq_nonneg ((J : Fin 4 → ℝ) 2)]

theorem sourceForm_self_eq_zero_iff (J : sourceSpace) :
    sourceForm J J = 0 ↔ J ∈ LinearMap.ker sourceForm := by
  rw [sourceForm_ker_eq_transverse_ker, LinearMap.mem_ker]
  constructor
  · intro h
    rw [sourceForm_apply] at h
    have hJ₁ : (J : Fin 4 → ℝ) 1 = 0 := by
      apply sq_eq_zero_iff.mp
      nlinarith [sq_nonneg ((J : Fin 4 → ℝ) 1),
        sq_nonneg ((J : Fin 4 → ℝ) 2)]
    have hJ₂ : (J : Fin 4 → ℝ) 2 = 0 := by
      apply sq_eq_zero_iff.mp
      nlinarith [sq_nonneg ((J : Fin 4 → ℝ) 1),
        sq_nonneg ((J : Fin 4 → ℝ) 2)]
    funext i
    fin_cases i
    · exact hJ₁
    · exact hJ₂
  · intro h
    have hJ₁ : (J : Fin 4 → ℝ) 1 = 0 := congrFun h 0
    have hJ₂ : (J : Fin 4 → ℝ) 2 = 0 := congrFun h 1
    simp [hJ₁, hJ₂]

end InfoGeometry.Physics.MaxwellSourceReduction

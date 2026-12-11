/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.NegativeCliffordForm
import InfoGeometry.Clifford.Clifford55
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.RingTheory.Flat.Basic
set_option autoImplicit false

/-!
# The negative five-dimensional Clifford sector inside `Cl(5,5)`

The coordinate inclusion `v ↦ (0,v)` preserves the existing negative coordinate
form and `Q55`. Its native Clifford algebra map is injective: the orthogonal
product decomposition sends it to the right-factor inclusion in the graded
tensor product. The ordered five-generator word maps to the existing `R_T`.

This owner establishes an actual Clifford subalgebra and its generator
readbacks. It does not assert a complex matrix classification, a compact
special-unitary Lie equivalence, or a homogeneous-space identification.
-/

noncomputable section

namespace InfoGeometry.Clifford.Cl55NegativeFiveEmbedding

open scoped TensorProduct
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Clifford.CliffordExtensiveRotorsAndBiquaternions

/-- The negative coordinate subspace of the native split quadratic carrier. -/
def negativeFiveIsometry : cliffordNegSqForm ℝ 5 →qᵢ Q55 where
  toLinearMap := LinearMap.inr ℝ (Fin 5 → ℝ) (Fin 5 → ℝ)
  map_app' v := by
    simp [Q55_apply, cliffordNegSqForm_apply, pow_two]

@[simp] theorem negativeFiveIsometry_apply (v : Fin 5 → ℝ) :
    negativeFiveIsometry v = (0, v) := rfl

theorem negativeFiveIsometry_injective : Function.Injective negativeFiveIsometry := by
  intro v w h
  exact congrArg Prod.snd h

/-- The native Clifford algebra homomorphism induced by the negative inclusion. -/
def negativeFiveCliffordMap :
    CliffordAlgebra (cliffordNegSqForm ℝ 5) →ₐ[ℝ] Cl55 :=
  CliffordAlgebra.map negativeFiveIsometry

@[simp] theorem negativeFiveCliffordMap_ι (v : Fin 5 → ℝ) :
    negativeFiveCliffordMap (CliffordAlgebra.ι (cliffordNegSqForm ℝ 5) v) =
      ι55 (0, v) :=
  CliffordAlgebra.map_apply_ι negativeFiveIsometry v

@[simp] theorem negativeFiveCliffordMap_cGen (i : Fin 5) :
    negativeFiveCliffordMap (cGen ℝ 5 i) = ι55 (f_neg i) := by
  rw [cGen, negativeFiveCliffordMap_ι]
  congr 1
  apply Prod.ext
  · rfl
  · funext j
    simp [f_neg, Pi.single_apply, eq_comm]

private def q55ProductIsometry :
    Q55.IsometryEquiv (Q5.prod (cliffordNegSqForm ℝ 5)) where
  toLinearEquiv := LinearEquiv.refl ℝ V55
  map_app' v := by
    simp [QuadraticMap.prod_apply, Q5_apply, Q55_apply,
      cliffordNegSqForm_apply, pow_two, sub_eq_add_neg]

private def positiveNegativeProductReadback :
    Cl55 →ₐ[ℝ]
      (CliffordAlgebra.evenOdd Q5 ᵍ⊗[ℝ]
        CliffordAlgebra.evenOdd (cliffordNegSqForm ℝ 5)) :=
  (CliffordAlgebra.ofProd Q5 (cliffordNegSqForm ℝ 5)).comp
    (CliffordAlgebra.map q55ProductIsometry.toIsometry)

private theorem positiveNegativeProductReadback_comp :
    positiveNegativeProductReadback.comp negativeFiveCliffordMap =
      GradedTensorProduct.includeRight (CliffordAlgebra.evenOdd Q5)
        (CliffordAlgebra.evenOdd (cliffordNegSqForm ℝ 5)) := by
  apply CliffordAlgebra.hom_ext
  apply LinearMap.ext
  intro v
  dsimp [positiveNegativeProductReadback]
  rw [negativeFiveCliffordMap_ι]
  change CliffordAlgebra.ofProd Q5 (cliffordNegSqForm ℝ 5)
      (CliffordAlgebra.map q55ProductIsometry.toIsometry
        (CliffordAlgebra.ι Q55 (0, v))) = _
  rw [CliffordAlgebra.map_apply_ι]
  change CliffordAlgebra.ofProd Q5 (cliffordNegSqForm ℝ 5)
      (CliffordAlgebra.ι (Q5.prod (cliffordNegSqForm ℝ 5)) (0, v)) = _
  rw [CliffordAlgebra.ofProd_ι_mk]
  simp only [map_zero, GradedTensorProduct.tmul, TensorProduct.zero_tmul,
    map_zero, zero_add, GradedTensorProduct.includeRight_apply]

/-- Injectivity follows from the actual orthogonal-product factor inclusion. -/
theorem negativeFiveCliffordMap_injective :
    Function.Injective negativeFiveCliffordMap := by
  have hscalar : Function.Injective (algebraMap ℝ (CliffordAlgebra Q5)) :=
    FaithfulSMul.algebraMap_injective ℝ (CliffordAlgebra Q5)
  have hright : Function.Injective
      (Algebra.TensorProduct.includeRight :
        CliffordAlgebra (cliffordNegSqForm ℝ 5) →ₐ[ℝ]
          CliffordAlgebra Q5 ⊗[ℝ] CliffordAlgebra (cliffordNegSqForm ℝ 5)) :=
    Algebra.TensorProduct.includeRight_injective hscalar
  have hgraded : Function.Injective
      (GradedTensorProduct.includeRight (CliffordAlgebra.evenOdd Q5)
        (CliffordAlgebra.evenOdd (cliffordNegSqForm ℝ 5))) := by
    intro x y h
    apply hright
    exact congrArg
      (GradedTensorProduct.of ℝ (CliffordAlgebra.evenOdd Q5)
        (CliffordAlgebra.evenOdd (cliffordNegSqForm ℝ 5))).symm h
  intro x y h
  apply hgraded
  have hread := congrArg positiveNegativeProductReadback h
  change (positiveNegativeProductReadback.comp negativeFiveCliffordMap) x =
    (positiveNegativeProductReadback.comp negativeFiveCliffordMap) y at hread
  simpa only [positiveNegativeProductReadback_comp] using hread

/-- Identification with the concrete image subalgebra of the inclusion. -/
def negativeFiveRangeEquiv :
    CliffordAlgebra (cliffordNegSqForm ℝ 5) ≃ₐ[ℝ] negativeFiveCliffordMap.range :=
  AlgEquiv.ofInjective negativeFiveCliffordMap negativeFiveCliffordMap_injective

/-- The five-negative volume has the repository's existing `R_T` readback. -/
theorem negativeFiveCliffordMap_volume :
    negativeFiveCliffordMap
      (cGen ℝ 5 0 * cGen ℝ 5 1 * cGen ℝ 5 2 * cGen ℝ 5 3 * cGen ℝ 5 4) =
      R_T := by
  simp only [map_mul, negativeFiveCliffordMap_cGen, R_T]

end InfoGeometry.Clifford.Cl55NegativeFiveEmbedding

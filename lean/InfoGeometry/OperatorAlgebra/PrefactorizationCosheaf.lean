/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.Algebra.DirectSum.Module
import InfoGeometry.Algebra.Z2GradedKoszulTensor
import InfoGeometry.OperatorAlgebra.BimoduleCorrespondence

/-! # Prefactorization Cosheaves, AQFT Causal Nets, and the `(∞,2)`-Category Boundary -/

set_option autoImplicit false
noncomputable section
open CategoryTheory TopologicalSpace
open scoped TensorProduct GradedTensorProduct CategoryTheory.Bicategory
namespace InfoGeometry.OperatorAlgebra.PrefactorizationCosheaf
universe u v
private lemma zmod2_cases (i : ZMod 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨n, hn⟩; rcases n with _ | _ | k
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hn (Nat.not_lt_of_le (Nat.le_add_left 2 k))

/-! ## §1. Covariant `OpensPrefactorizationAlg` and Variance Separation -/

/-- Covariant prefactorization algebra on `Opens X` valued in unital `ℂ`-algebras. -/
def OpensPrefactorizationAlg (X : Type u) [TopologicalSpace X] : Type (max u (v + 1)) :=
  { d : Σ (alg : Opens X → AlgCat.{v} ℂ) (_ : ∀ {U V : Opens X}, U ≤ V → ((alg U : Type v) →ₐ[ℂ] (alg V : Type v))),
          (∀ {U₁ U₂ V : Opens X}, U₁ ≤ V → U₂ ≤ V → Disjoint U₁ U₂ → (((alg U₁ : Type v) ⊗[ℂ] (alg U₂ : Type v)) →ₐ[ℂ] (alg V : Type v))) //
    (∀ U : Opens X, d.2.1 (le_refl U) = AlgHom.id ℂ (d.1 U : Type v)) ∧
    (∀ {U V W : Opens X} (h₁ : U ≤ V) (h₂ : V ≤ W), (d.2.1 h₂).comp (d.2.1 h₁) = d.2.1 (h₁.trans h₂)) ∧
    (∀ {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂), (d.2.2 h₁ h₂ hd).comp Algebra.TensorProduct.includeLeft = d.2.1 h₁) ∧
    (∀ {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂), (d.2.2 h₁ h₂ hd).comp Algebra.TensorProduct.includeRight = d.2.1 h₂) }

namespace OpensPrefactorizationAlg
variable {X : Type u} [TopologicalSpace X]
@[reducible] def obj (P : OpensPrefactorizationAlg.{u, v} X) (U : Opens X) : Type v := P.1.1 U
@[instance_reducible, instance] def instRing (P : OpensPrefactorizationAlg.{u, v} X) (U : Opens X) : Ring (P.obj U) := (P.1.1 U).isRing
@[instance_reducible, instance] def instAlgebra (P : OpensPrefactorizationAlg.{u, v} X) (U : Opens X) : Algebra ℂ (P.obj U) := (P.1.1 U).isAlgebra
@[reducible] def map (P : OpensPrefactorizationAlg.{u, v} X) {U V : Opens X} (h : U ≤ V) : P.obj U →ₐ[ℂ] P.obj V := P.1.2.1 h
@[reducible] def factorMul (P : OpensPrefactorizationAlg.{u, v} X) {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂) :
    (P.obj U₁ ⊗[ℂ] P.obj U₂) →ₐ[ℂ] P.obj V := P.1.2.2 h₁ h₂ hd
theorem map_id (P : OpensPrefactorizationAlg.{u, v} X) (U : Opens X) : P.map (le_refl U) = AlgHom.id ℂ (P.obj U) := P.2.1 U
theorem map_comp (P : OpensPrefactorizationAlg.{u, v} X) {U V W : Opens X} (h₁ : U ≤ V) (h₂ : V ≤ W) : (P.map h₂).comp (P.map h₁) = P.map (h₁.trans h₂) := P.2.2.1 h₁ h₂
@[simp] theorem map_comp_apply (P : OpensPrefactorizationAlg.{u, v} X) {U V W : Opens X} (h₁ : U ≤ V) (h₂ : V ≤ W) (x : P.obj U) : P.map h₂ (P.map h₁ x) = P.map (h₁.trans h₂) x := AlgHom.congr_fun (P.map_comp h₁ h₂) x
theorem factorMul_includeLeft (P : OpensPrefactorizationAlg.{u, v} X) {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂) : (P.factorMul h₁ h₂ hd).comp Algebra.TensorProduct.includeLeft = P.map h₁ := P.2.2.2.1 h₁ h₂ hd
theorem factorMul_includeRight (P : OpensPrefactorizationAlg.{u, v} X) {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂) : (P.factorMul h₁ h₂ hd).comp Algebra.TensorProduct.includeRight = P.map h₂ := P.2.2.2.2 h₁ h₂ hd
@[simp] theorem factorMul_includeLeft_apply (P : OpensPrefactorizationAlg.{u, v} X) {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂) (a : P.obj U₁) : P.factorMul h₁ h₂ hd (Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ) a) = P.map h₁ a := AlgHom.congr_fun (P.factorMul_includeLeft h₁ h₂ hd) a
@[simp] theorem factorMul_includeRight_apply (P : OpensPrefactorizationAlg.{u, v} X) {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂) (b : P.obj U₂) : P.factorMul h₁ h₂ hd (Algebra.TensorProduct.includeRight (R := ℂ) b) = P.map h₂ b := AlgHom.congr_fun (P.factorMul_includeRight h₁ h₂ hd) b
@[reducible] def mk (obj : Opens X → Type v) [∀ U, Ring (obj U)] [∀ U, Algebra ℂ (obj U)]
    (map : ∀ {U V : Opens X}, U ≤ V → (obj U →ₐ[ℂ] obj V)) (factorMul : ∀ {U₁ U₂ V : Opens X}, U₁ ≤ V → U₂ ≤ V → Disjoint U₁ U₂ → ((obj U₁ ⊗[ℂ] obj U₂) →ₐ[ℂ] obj V))
    (map_id : ∀ U : Opens X, map (le_refl U) = AlgHom.id ℂ (obj U)) (map_comp : ∀ {U V W : Opens X} (h₁ : U ≤ V) (h₂ : V ≤ W), (map h₂).comp (map h₁) = map (h₁.trans h₂))
    (factorMul_includeLeft : ∀ {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂), (factorMul h₁ h₂ hd).comp Algebra.TensorProduct.includeLeft = map h₁)
    (factorMul_includeRight : ∀ {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂), (factorMul h₁ h₂ hd).comp Algebra.TensorProduct.includeRight = map h₂) :
    OpensPrefactorizationAlg.{u, v} X := ⟨⟨fun U => AlgCat.of ℂ (obj U), map, factorMul⟩, map_id, map_comp, factorMul_includeLeft, factorMul_includeRight⟩

section Derived
variable (P : OpensPrefactorizationAlg.{u, v} X)
@[simp] theorem factorMul_tmul {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂) (a : P.obj U₁) (b : P.obj U₂) :
    P.factorMul h₁ h₂ hd (a ⊗ₜ[ℂ] b) = P.map h₁ a * P.map h₂ b := by
  rw [show (a ⊗ₜ[ℂ] b : P.obj U₁ ⊗[ℂ] P.obj U₂) = Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ) a * Algebra.TensorProduct.includeRight (R := ℂ) b by
    simp [Algebra.TensorProduct.tmul_mul_tmul], map_mul, P.factorMul_includeLeft_apply, P.factorMul_includeRight_apply]
theorem factorMul_precomp {U₁' U₁ U₂' U₂ V : Opens X} (h₁' : U₁' ≤ U₁) (h₂' : U₂' ≤ U₂) (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂) :
    (P.factorMul h₁ h₂ hd).comp (Algebra.TensorProduct.map (P.map h₁') (P.map h₂')) = P.factorMul (h₁'.trans h₁) (h₂'.trans h₂) (hd.mono h₁' h₂') := by ext x <;> simp
theorem factorMul_naturality {U₁ U₂ V W : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hVW : V ≤ W) (hd : Disjoint U₁ U₂) :
    (P.map hVW).comp (P.factorMul h₁ h₂ hd) = P.factorMul (h₁.trans hVW) (h₂.trans hVW) hd := by ext x <;> simp
theorem factorMul_comm {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂) :
    (P.factorMul h₂ h₁ hd.symm).comp (Algebra.TensorProduct.comm ℂ (P.obj U₁) (P.obj U₂)).toAlgHom = P.factorMul h₁ h₂ hd := by ext x <;> simp
theorem factorMul_assoc {U₁ U₂ U₃ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (h₃ : U₃ ≤ V) (hd₁₂ : Disjoint U₁ U₂) (hd₁₃ : Disjoint U₁ U₃) (hd₂₃ : Disjoint U₂ U₃) :
    (P.factorMul (sup_le h₁ h₂) h₃ (hd₁₃.sup_left hd₂₃)).comp (Algebra.TensorProduct.map (P.factorMul le_sup_left le_sup_right hd₁₂) (AlgHom.id ℂ _)) =
      ((P.factorMul h₁ (sup_le h₂ h₃) (hd₁₂.sup_right hd₁₃)).comp (Algebra.TensorProduct.map (AlgHom.id ℂ _) (P.factorMul le_sup_left le_sup_right hd₂₃))).comp
        (Algebra.TensorProduct.assoc ℂ ℂ ℂ (P.obj U₁) (P.obj U₂) (P.obj U₃)).toAlgHom := by
  apply Algebra.TensorProduct.ext
  · apply Algebra.TensorProduct.ext <;> (apply AlgHom.ext; intro x; dsimp; simp)
  · apply AlgHom.ext; intro c
    change P.factorMul (sup_le h₁ h₂) h₃ _ ((Algebra.TensorProduct.map (P.factorMul le_sup_left le_sup_right hd₁₂) (AlgHom.id ℂ _)) (1 ⊗ₜ[ℂ] c)) =
      P.factorMul h₁ (sup_le h₂ h₃) _ ((Algebra.TensorProduct.map (AlgHom.id ℂ _) (P.factorMul le_sup_left le_sup_right hd₂₃)) ((Algebra.TensorProduct.assoc ℂ ℂ ℂ _ _ _) (1 ⊗ₜ[ℂ] c)))
    rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, P.factorMul_tmul, map_one, one_mul, Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, P.factorMul_tmul, P.factorMul_tmul, map_one, map_one, one_mul, one_mul, P.map_comp_apply]
/-- Covariant functor `Opens X ⥤ AlgCat.{v} ℂ` underlying a prefactorization precosheaf. -/
def toCovariantFunctor : Opens X ⥤ AlgCat.{v} ℂ where
  obj U := AlgCat.of ℂ (P.obj U); map f := AlgCat.ofHom (P.map f.le)
  map_id _ := by apply AlgCat.hom_ext; simp [P.map_id]
  map_comp _ _ := by apply AlgCat.hom_ext; simp [P.map_comp]
/-- Variance separation: `toCovariantFunctor` is covariant on `Opens X`, whereas Mathlib's `TopCat.Presheaf` is contravariant on `(Opens (TopCat.of X))ᵒᵖ`. -/
theorem variance_separation_from_presheaf :
    (TopCat.Presheaf (AlgCat.{v} ℂ) (TopCat.of X) = ((Opens (TopCat.of X))ᵒᵖ ⥤ AlgCat.{v} ℂ)) ∧
    (∀ {U V : Opens X} (h : U ≤ V), (P.toCovariantFunctor.map (homOfLE h)).hom = P.map h) := ⟨rfl, fun _ => rfl⟩
end Derived
end OpensPrefactorizationAlg

/-! ## §2. `ℤ₂`-Graded Koszul Prefactorization (`GradedOpensPrefactorization`) -/
open InfoGeometry.Algebra.Z2GradedKoszulTensor
section GradedTensorMap
variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {𝒜 : ZMod 2 → Submodule R A} [GradedAlgebra 𝒜]
variable {B : Type*} [Ring B] [Algebra R B] {ℬ : ZMod 2 → Submodule R B} [GradedAlgebra ℬ]
variable {C : Type*} [Ring C] [Algebra R C] {𝒞 : ZMod 2 → Submodule R C} [GradedAlgebra 𝒞]
variable {D : Type*} [Ring D] [Algebra R D] {𝒟 : ZMod 2 → Submodule R D} [GradedAlgebra 𝒟]
/-- Functorial map `(𝒜 ᵍ⊗[R] ℬ) →ₐ[R] (𝒞 ᵍ⊗[R] 𝒟)` induced by grading-preserving algebra maps. -/
def gradedTensorMap (f : A →ₐ[R] C) (g : B →ₐ[R] D) (hf : ∀ i : ZMod 2, ∀ {a : A}, a ∈ 𝒜 i → f a ∈ 𝒞 i)
    (hg : ∀ j : ZMod 2, ∀ {b : B}, b ∈ ℬ j → g b ∈ 𝒟 j) : (𝒜 ᵍ⊗[R] ℬ) →ₐ[R] (𝒞 ᵍ⊗[R] 𝒟) :=
  GradedTensorProduct.lift 𝒜 ℬ ((GradedTensorProduct.includeLeft 𝒞 𝒟).comp f) ((GradedTensorProduct.includeRight 𝒞 𝒟).comp g)
    (fun ⦃i j⦄ (a : 𝒜 i) (b : ℬ j) => by simpa using includeLeft_mul_includeRight_supercommute (𝒜 := 𝒞) (ℬ := 𝒟) (hf i a.2) (hg j b.2))
@[simp] theorem gradedTensorMap_tmul (f : A →ₐ[R] C) (g : B →ₐ[R] D) (hf : ∀ i : ZMod 2, ∀ {a : A}, a ∈ 𝒜 i → f a ∈ 𝒞 i)
    (hg : ∀ j : ZMod 2, ∀ {b : B}, b ∈ ℬ j → g b ∈ 𝒟 j) (a : A) (b : B) :
    gradedTensorMap (𝒜 := 𝒜) (ℬ := ℬ) (𝒞 := 𝒞) (𝒟 := 𝒟) f g hf hg (a ᵍ⊗ₜ[R] b) = f a ᵍ⊗ₜ[R] g b := by
  simp [gradedTensorMap, GradedTensorProduct.tmul_one_mul_one_tmul]
theorem gradedTensorMap_mem_totalGrading (f : A →ₐ[R] C) (g : B →ₐ[R] D) (hf : ∀ i : ZMod 2, ∀ {a : A}, a ∈ 𝒜 i → f a ∈ 𝒞 i)
    (hg : ∀ j : ZMod 2, ∀ {b : B}, b ∈ ℬ j → g b ∈ 𝒟 j) (k : ZMod 2) {z : 𝒜 ᵍ⊗[R] ℬ} (hz : z ∈ totalGrading 𝒜 ℬ k) :
    gradedTensorMap (𝒜 := 𝒜) (ℬ := ℬ) (𝒞 := 𝒞) (𝒟 := 𝒟) f g hf hg z ∈ totalGrading 𝒞 𝒟 k := by
  induction hz using Submodule.span_induction with
  | zero => simp | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂ | smul r _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih
  | mem w hw => rcases hw with ⟨i, j, rfl, a, ha, b, hb, rfl⟩; rw [gradedTensorMap_tmul]; exact tmul_mem_totalGrading (hf i ha) (hg j hb) rfl
end GradedTensorMap

/-- `ℤ₂`-graded Koszul prefactorization algebra over `Z2GradedAlgebra.{0, v} ℂ`. -/
def GradedOpensPrefactorization (X : Type u) [TopologicalSpace X] : Type (max u (v + 1)) :=
  { d : Σ (alg : Opens X → Z2GradedAlgebra.{0, v} ℂ) (_ : ∀ {U V : Opens X}, U ≤ V → ((alg U).Carrier →ₐ[ℂ] (alg V).Carrier)),
          (∀ {U₁ U₂ V : Opens X}, U₁ ≤ V → U₂ ≤ V → Disjoint U₁ U₂ → (((alg U₁).grading ᵍ⊗[ℂ] (alg U₂).grading) →ₐ[ℂ] (alg V).Carrier)) //
    (∀ U : Opens X, d.2.1 (le_refl U) = AlgHom.id ℂ (d.1 U).Carrier) ∧
    (∀ {U V W : Opens X} (h₁ : U ≤ V) (h₂ : V ≤ W), (d.2.1 h₂).comp (d.2.1 h₁) = d.2.1 (h₁.trans h₂)) ∧
    (∀ {U V : Opens X} (h : U ≤ V) (k : ZMod 2) {x : (d.1 U).Carrier}, x ∈ (d.1 U).grading k → d.2.1 h x ∈ (d.1 V).grading k) ∧
    (∀ {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂), (d.2.2 h₁ h₂ hd).comp (GradedTensorProduct.includeLeft (d.1 U₁).grading (d.1 U₂).grading) = d.2.1 h₁) ∧
    (∀ {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂), (d.2.2 h₁ h₂ hd).comp (GradedTensorProduct.includeRight (d.1 U₁).grading (d.1 U₂).grading) = d.2.1 h₂) ∧
    (∀ {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂) (k : ZMod 2)
        {z : (d.1 U₁).grading ᵍ⊗[ℂ] (d.1 U₂).grading}, z ∈ totalGrading (d.1 U₁).grading (d.1 U₂).grading k → d.2.2 h₁ h₂ hd z ∈ (d.1 V).grading k) }

namespace GradedOpensPrefactorization
variable {X : Type u} [TopologicalSpace X]
@[reducible] def alg (G : GradedOpensPrefactorization.{u, v} X) : Opens X → Z2GradedAlgebra.{0, v} ℂ := G.1.1
@[reducible] def map (G : GradedOpensPrefactorization.{u, v} X) {U V : Opens X} (h : U ≤ V) : (G.alg U).Carrier →ₐ[ℂ] (G.alg V).Carrier := G.1.2.1 h
@[reducible] def factorMul (G : GradedOpensPrefactorization.{u, v} X) {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂) : ((G.alg U₁).grading ᵍ⊗[ℂ] (G.alg U₂).grading) →ₐ[ℂ] (G.alg V).Carrier := G.1.2.2 h₁ h₂ hd
theorem map_id (G : GradedOpensPrefactorization.{u, v} X) (U : Opens X) : G.map (le_refl U) = AlgHom.id ℂ (G.alg U).Carrier := G.2.1 U
theorem map_comp (G : GradedOpensPrefactorization.{u, v} X) {U V W : Opens X} (h₁ : U ≤ V) (h₂ : V ≤ W) : (G.map h₂).comp (G.map h₁) = G.map (h₁.trans h₂) := G.2.2.1 h₁ h₂
@[simp] theorem map_comp_apply (G : GradedOpensPrefactorization.{u, v} X) {U V W : Opens X} (h₁ : U ≤ V) (h₂ : V ≤ W) (x : (G.alg U).Carrier) : G.map h₂ (G.map h₁ x) = G.map (h₁.trans h₂) x := AlgHom.congr_fun (G.map_comp h₁ h₂) x
theorem map_grade (G : GradedOpensPrefactorization.{u, v} X) {U V : Opens X} (h : U ≤ V) (k : ZMod 2) {x : (G.alg U).Carrier} (hx : x ∈ (G.alg U).grading k) : G.map h x ∈ (G.alg V).grading k := G.2.2.2.1 h k hx
theorem factorMul_includeLeft (G : GradedOpensPrefactorization.{u, v} X) {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂) : (G.factorMul h₁ h₂ hd).comp (GradedTensorProduct.includeLeft (G.alg U₁).grading (G.alg U₂).grading) = G.map h₁ := G.2.2.2.2.1 h₁ h₂ hd
theorem factorMul_includeRight (G : GradedOpensPrefactorization.{u, v} X) {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂) : (G.factorMul h₁ h₂ hd).comp (GradedTensorProduct.includeRight (G.alg U₁).grading (G.alg U₂).grading) = G.map h₂ := G.2.2.2.2.2.1 h₁ h₂ hd
@[simp] theorem factorMul_includeLeft_apply (G : GradedOpensPrefactorization.{u, v} X) {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂) (a : (G.alg U₁).Carrier) : G.factorMul h₁ h₂ hd (GradedTensorProduct.includeLeft (G.alg U₁).grading (G.alg U₂).grading a) = G.map h₁ a := AlgHom.congr_fun (G.factorMul_includeLeft h₁ h₂ hd) a
@[simp] theorem factorMul_includeRight_apply (G : GradedOpensPrefactorization.{u, v} X) {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂) (b : (G.alg U₂).Carrier) : G.factorMul h₁ h₂ hd (GradedTensorProduct.includeRight (G.alg U₁).grading (G.alg U₂).grading b) = G.map h₂ b := AlgHom.congr_fun (G.factorMul_includeRight h₁ h₂ hd) b
theorem factorMul_grade (G : GradedOpensPrefactorization.{u, v} X) {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂) (k : ZMod 2) {z : (G.alg U₁).grading ᵍ⊗[ℂ] (G.alg U₂).grading} (hz : z ∈ totalGrading (G.alg U₁).grading (G.alg U₂).grading k) : G.factorMul h₁ h₂ hd z ∈ (G.alg V).grading k := G.2.2.2.2.2.2 h₁ h₂ hd k hz
@[reducible] def mk (alg : Opens X → Z2GradedAlgebra.{0, v} ℂ) (map : ∀ {U V : Opens X}, U ≤ V → ((alg U).Carrier →ₐ[ℂ] (alg V).Carrier))
    (factorMul : ∀ {U₁ U₂ V : Opens X}, U₁ ≤ V → U₂ ≤ V → Disjoint U₁ U₂ → (((alg U₁).grading ᵍ⊗[ℂ] (alg U₂).grading) →ₐ[ℂ] (alg V).Carrier))
    (map_id : ∀ U : Opens X, map (le_refl U) = AlgHom.id ℂ (alg U).Carrier) (map_comp : ∀ {U V W : Opens X} (h₁ : U ≤ V) (h₂ : V ≤ W), (map h₂).comp (map h₁) = map (h₁.trans h₂))
    (map_grade : ∀ {U V : Opens X} (h : U ≤ V) (k : ZMod 2) {x : (alg U).Carrier}, x ∈ (alg U).grading k → map h x ∈ (alg V).grading k)
    (factorMul_includeLeft : ∀ {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂), (factorMul h₁ h₂ hd).comp (GradedTensorProduct.includeLeft (alg U₁).grading (alg U₂).grading) = map h₁)
    (factorMul_includeRight : ∀ {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂), (factorMul h₁ h₂ hd).comp (GradedTensorProduct.includeRight (alg U₁).grading (alg U₂).grading) = map h₂)
    (factorMul_grade : ∀ {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂) (k : ZMod 2) {z : (alg U₁).grading ᵍ⊗[ℂ] (alg U₂).grading}, z ∈ totalGrading (alg U₁).grading (alg U₂).grading k → factorMul h₁ h₂ hd z ∈ (alg V).grading k) :
    GradedOpensPrefactorization.{u, v} X := ⟨⟨alg, map, factorMul⟩, map_id, map_comp, map_grade, factorMul_includeLeft, factorMul_includeRight, factorMul_grade⟩
@[simp] theorem gradedFactorMul_tmul (G : GradedOpensPrefactorization.{u, v} X) {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂)
    (a : (G.alg U₁).Carrier) (b : (G.alg U₂).Carrier) : G.factorMul h₁ h₂ hd (a ᵍ⊗ₜ[ℂ] b) = G.map h₁ a * G.map h₂ b := by
  rw [← GradedTensorProduct.tmul_one_mul_one_tmul (G.alg U₁).grading (G.alg U₂).grading a b, map_mul]
  exact congrArg₂ (· * ·) (G.factorMul_includeLeft_apply h₁ h₂ hd a) (G.factorMul_includeRight_apply h₁ h₂ hd b)
theorem gradedFactorMul_supercommute (G : GradedOpensPrefactorization.{u, v} X) {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂)
    {i j : ZMod 2} {a : (G.alg U₁).Carrier} (ha : a ∈ (G.alg U₁).grading i) {b : (G.alg U₂).Carrier} (hb : b ∈ (G.alg U₂).grading j) :
    G.map h₁ a * G.map h₂ b = (-1 : ℤˣ) ^ (j * i) • (G.map h₂ b * G.map h₁ a) := by
  have hmap := congrArg (G.factorMul h₁ h₂ hd) (includeLeft_mul_includeRight_supercommute (𝒜 := (G.alg U₁).grading) (ℬ := (G.alg U₂).grading) ha hb)
  simp only [map_mul, AlgHom.map_smul_of_tower] at hmap; rwa [G.factorMul_includeLeft_apply h₁ h₂ hd a, G.factorMul_includeRight_apply h₁ h₂ hd b] at hmap
theorem gradedFactorMul_naturality (G : GradedOpensPrefactorization.{u, v} X) {U₁ U₂ V W : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hVW : V ≤ W) (hd : Disjoint U₁ U₂) :
    (G.map hVW).comp (G.factorMul h₁ h₂ hd) = G.factorMul (h₁.trans hVW) (h₂.trans hVW) hd := by
  apply GradedTensorProduct.algHom_ext <;> simp [AlgHom.comp_assoc, G.factorMul_includeLeft, G.factorMul_includeRight, G.map_comp]
theorem gradedFactorMul_comm (G : GradedOpensPrefactorization.{u, v} X) {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂) :
    (G.factorMul h₂ h₁ hd.symm).comp (GradedTensorProduct.comm (G.alg U₁).grading (G.alg U₂).grading).toAlgHom = G.factorMul h₁ h₂ hd := by
  apply GradedTensorProduct.algHom_ext <;> simp [AlgHom.comp_assoc, comm_comp_includeLeft, comm_comp_includeRight, G.factorMul_includeLeft, G.factorMul_includeRight]
theorem gradedFactorMul_assoc (G : GradedOpensPrefactorization.{u, v} X) {U₁ U₂ U₃ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (h₃ : U₃ ≤ V)
    (hd₁₂ : Disjoint U₁ U₂) (hd₁₃ : Disjoint U₁ U₃) (hd₂₃ : Disjoint U₂ U₃) :
    (G.factorMul (sup_le h₁ h₂) h₃ (hd₁₃.sup_left hd₂₃)).comp (gradedTensorMap (G.factorMul le_sup_left le_sup_right hd₁₂) (AlgHom.id ℂ _)
      (fun k _ hz => G.factorMul_grade le_sup_left le_sup_right hd₁₂ k hz) (fun _ _ hz => by rw [AlgHom.id_apply]; exact hz)) =
      ((G.factorMul h₁ (sup_le h₂ h₃) (hd₁₂.sup_right hd₁₃)).comp (gradedTensorMap (AlgHom.id ℂ _) (G.factorMul le_sup_left le_sup_right hd₂₃)
        (fun _ _ hz => by rw [AlgHom.id_apply]; exact hz) (fun k _ hz => G.factorMul_grade le_sup_left le_sup_right hd₂₃ k hz))).comp
        (gradedTensorAssoc (G.alg U₁).grading (G.alg U₂).grading (G.alg U₃).grading).toAlgHom := by
  apply GradedTensorProduct.algHom_ext
  · apply GradedTensorProduct.algHom_ext
    · apply AlgHom.ext; intro a; simp only [AlgHom.comp_apply, GradedTensorProduct.includeLeft_apply]
      change (G.factorMul _ _ _) (gradedTensorMap _ _ _ _ ((a ᵍ⊗ₜ[ℂ] 1) ᵍ⊗ₜ[ℂ] 1)) = (G.factorMul _ _ _) (gradedTensorMap _ _ _ _ (gradedTensorAssoc _ _ _ ((a ᵍ⊗ₜ[ℂ] 1) ᵍ⊗ₜ[ℂ] 1)))
      rw [gradedTensorMap_tmul, G.gradedFactorMul_tmul, G.gradedFactorMul_tmul, gradedTensorAssoc_tmul, gradedTensorMap_tmul, G.gradedFactorMul_tmul, G.gradedFactorMul_tmul]
      simp only [AlgHom.id_apply, map_one, mul_one, G.map_comp_apply]
    · apply AlgHom.ext; intro b; simp only [AlgHom.comp_apply, GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply]
      change (G.factorMul _ _ _) (gradedTensorMap _ _ _ _ ((1 ᵍ⊗ₜ[ℂ] b) ᵍ⊗ₜ[ℂ] 1)) = (G.factorMul _ _ _) (gradedTensorMap _ _ _ _ (gradedTensorAssoc _ _ _ ((1 ᵍ⊗ₜ[ℂ] b) ᵍ⊗ₜ[ℂ] 1)))
      rw [gradedTensorMap_tmul, G.gradedFactorMul_tmul, G.gradedFactorMul_tmul, gradedTensorAssoc_tmul, gradedTensorMap_tmul, G.gradedFactorMul_tmul, G.gradedFactorMul_tmul]
      simp only [map_one, one_mul, mul_one, G.map_comp_apply]
  · apply AlgHom.ext; intro c; simp only [AlgHom.comp_apply, GradedTensorProduct.includeRight_apply]
    change (G.factorMul _ _ _) (gradedTensorMap _ _ _ _ ((1 ᵍ⊗ₜ[ℂ] 1) ᵍ⊗ₜ[ℂ] c)) = (G.factorMul _ _ _) (gradedTensorMap _ _ _ _ (gradedTensorAssoc _ _ _ ((1 ᵍ⊗ₜ[ℂ] 1) ᵍ⊗ₜ[ℂ] c)))
    rw [gradedTensorMap_tmul, G.gradedFactorMul_tmul, G.gradedFactorMul_tmul, gradedTensorAssoc_tmul, gradedTensorMap_tmul, G.gradedFactorMul_tmul, G.gradedFactorMul_tmul]
    simp only [AlgHom.id_apply, map_one, one_mul, mul_one, G.map_comp_apply]
end GradedOpensPrefactorization

/-! ## §3. Canonical AQFT / Haag–Kastler Causal Net Constructors -/

/-- Haag–Kastler isotone net of `ℂ`-subalgebras in `M` obeying Einstein causality. -/
def CausalSubalgebraNet (X : Type u) [TopologicalSpace X] (M : Type v) [Ring M] [Algebra ℂ M] : Type (max u v) :=
  { d : Opens X → Subalgebra ℂ M // (∀ {U V : Opens X}, U ≤ V → d U ≤ d V) ∧ (∀ {U₁ U₂ : Opens X}, Disjoint U₁ U₂ → ∀ x ∈ d U₁, ∀ y ∈ d U₂, Commute x y) }

namespace CausalSubalgebraNet
variable {X : Type u} [TopologicalSpace X] {M : Type v} [Ring M] [Algebra ℂ M]
@[reducible] def subalg (N : CausalSubalgebraNet.{u, v} X M) : Opens X → Subalgebra ℂ M := N.1
theorem isotone (N : CausalSubalgebraNet.{u, v} X M) {U V : Opens X} (h : U ≤ V) : N.subalg U ≤ N.subalg V := N.2.1 h
theorem causal (N : CausalSubalgebraNet.{u, v} X M) {U₁ U₂ : Opens X} (hd : Disjoint U₁ U₂) {x y : M} (hx : x ∈ N.subalg U₁) (hy : y ∈ N.subalg U₂) : Commute x y := N.2.2 hd x hx y hy
@[reducible] def mk (𝒜 : Opens X → Subalgebra ℂ M) (isotone : ∀ {U V : Opens X}, U ≤ V → 𝒜 U ≤ 𝒜 V)
    (causal : ∀ {U₁ U₂ : Opens X}, Disjoint U₁ U₂ → ∀ x ∈ 𝒜 U₁, ∀ y ∈ 𝒜 U₂, Commute x y) : CausalSubalgebraNet.{u, v} X M := ⟨𝒜, isotone, causal⟩
/-- Construct an `OpensPrefactorizationAlg` from any Haag–Kastler causal net. -/
@[reducible] def toOpensPrefactorizationAlg (N : CausalSubalgebraNet.{u, v} X M) : OpensPrefactorizationAlg.{u, v} X :=
  OpensPrefactorizationAlg.mk (fun U => N.subalg U) (fun h => Subalgebra.inclusion (N.isotone h))
    (fun h₁ h₂ hd => Algebra.TensorProduct.lift (Subalgebra.inclusion (N.isotone h₁)) (Subalgebra.inclusion (N.isotone h₂))
      (fun x y => by rw [Commute, SemiconjBy]; exact Subtype.ext (N.causal hd x.2 y.2).eq))
    (fun _ => by ext x; rfl) (fun _ _ => by ext x; rfl)
    (fun _ _ _ => by ext a; simp) (fun _ _ _ => by ext b; simp)
/-- Concrete inhabited witness: constant `ℂ`-net on any topological space. -/
def constantScalar (X : Type u) [TopologicalSpace X] : CausalSubalgebraNet.{u, 0} X ℂ :=
  CausalSubalgebraNet.mk (fun _ => ⊤) (fun _ => le_rfl) (fun _ x _ y _ => Commute.all x y)
end CausalSubalgebraNet

/-- `ℤ₂`-graded AQFT causal net in `M` with supercommuting disjoint local subalgebras. -/
def GradedCausalSubalgebraNet (X : Type u) [TopologicalSpace X] (M : Type v) [Ring M] [Algebra ℂ M] : Type (max u v) :=
  { d : Σ (subalg : Opens X → Subalgebra ℂ M) (grading : ∀ U : Opens X, ZMod 2 → Submodule ℂ (subalg U)), ∀ U : Opens X, GradedAlgebra (grading U) //
    (∀ {U V : Opens X}, U ≤ V → d.1 U ≤ d.1 V) ∧
    (∀ {U V : Opens X} (hle : d.1 U ≤ d.1 V) (k : ZMod 2) {x : d.1 U}, x ∈ d.2.1 U k → Subalgebra.inclusion hle x ∈ d.2.1 V k) ∧
    (∀ {U₁ U₂ : Opens X}, Disjoint U₁ U₂ → ∀ ⦃i j : ZMod 2⦄ (x : d.2.1 U₁ i) (y : d.2.1 U₂ j),
      ((x : d.1 U₁) : M) * ((y : d.1 U₂) : M) = (-1 : ℤˣ) ^ (j * i) • (((y : d.1 U₂) : M) * ((x : d.1 U₁) : M))) }

namespace GradedCausalSubalgebraNet
variable {X : Type u} [TopologicalSpace X] {M : Type v} [Ring M] [Algebra ℂ M]
@[reducible] def subalg (N : GradedCausalSubalgebraNet.{u, v} X M) : Opens X → Subalgebra ℂ M := N.1.1
@[reducible] def grading (N : GradedCausalSubalgebraNet.{u, v} X M) (U : Opens X) : ZMod 2 → Submodule ℂ (N.subalg U) := N.1.2.1 U
@[instance_reducible, instance] def instGraded (N : GradedCausalSubalgebraNet.{u, v} X M) (U : Opens X) : GradedAlgebra (N.grading U) := N.1.2.2 U
/-- Construct a `GradedCausalSubalgebraNet` from an involutive parity automorphism `σ : M ≃ₐ[ℂ] M`. -/
def ofInvolution (σ : M ≃ₐ[ℂ] M) (hσ : Function.Involutive σ) (𝒜 : Opens X → Subalgebra ℂ M) (isotone : ∀ {U V : Opens X}, U ≤ V → 𝒜 U ≤ 𝒜 V)
    (σ_mem : ∀ U : Opens X, ∀ {x : M}, x ∈ 𝒜 U → σ x ∈ 𝒜 U)
    (supercausal : ∀ {U₁ U₂ : Opens X}, Disjoint U₁ U₂ → ∀ ⦃i j : ZMod 2⦄ {x y : M},
      x ∈ 𝒜 U₁ → y ∈ 𝒜 U₂ → x ∈ involutionGrading σ i → y ∈ involutionGrading σ j → x * y = (-1 : ℤˣ) ^ (j * i) • (y * x)) :
    GradedCausalSubalgebraNet.{u, v} X M :=
  let σSub (U : Opens X) : (𝒜 U) ≃ₐ[ℂ] (𝒜 U) :=
    { toFun := fun x => ⟨σ (x : M), σ_mem U x.2⟩, invFun := fun x => ⟨σ (x : M), σ_mem U x.2⟩, left_inv := fun x => Subtype.ext (hσ x),
      right_inv := fun x => Subtype.ext (hσ x), map_mul' := fun x y => Subtype.ext (map_mul σ (x : M) y), map_add' := fun x y => Subtype.ext (map_add σ (x : M) y), commutes' := fun c => Subtype.ext (σ.commutes c) }
  ⟨⟨𝒜, fun U => involutionGrading (σSub U), fun U => instGradedAlgebraInvolutionGrading (σSub U) (fun x => Subtype.ext (hσ x))⟩,
    isotone, fun {U V} hle k {x} hx => by
      rcases zmod2_cases k with rfl | rfl
      · have hv : σ (x : M) = (x : M) := congrArg Subtype.val (show σSub U x = x from hx)
        exact Subtype.ext hv
      · have hv : σ (x : M) = -(x : M) := congrArg Subtype.val (show σSub U x = -x from hx)
        exact Subtype.ext hv,
    fun hd i j x y => supercausal hd x.1.2 y.1.2
      (by rcases zmod2_cases i with rfl | rfl; exact congrArg Subtype.val (show σSub _ x.1 = x.1 from x.2); exact congrArg Subtype.val (show σSub _ x.1 = -x.1 from x.2))
      (by rcases zmod2_cases j with rfl | rfl; exact congrArg Subtype.val (show σSub _ y.1 = y.1 from y.2); exact congrArg Subtype.val (show σSub _ y.1 = -y.1 from y.2))⟩
private theorem gradedLift_comp_includeLeft {A B C : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] [Ring C] [Algebra ℂ C] (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜] (ℬ : ZMod 2 → Submodule ℂ B) [GradedAlgebra ℬ] (f : A →ₐ[ℂ] C) (g : B →ₐ[ℂ] C)
    (h : ∀ ⦃i j⦄ (a : 𝒜 i) (b : ℬ j), f a * g b = (-1 : ℤˣ) ^ (j * i) • (g b * f a)) : (GradedTensorProduct.lift 𝒜 ℬ f g h).comp (GradedTensorProduct.includeLeft 𝒜 ℬ) = f := by ext a; dsimp; rw [GradedTensorProduct.includeLeft_apply, GradedTensorProduct.lift_tmul, map_one, mul_one]
private theorem gradedLift_comp_includeRight {A B C : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] [Ring C] [Algebra ℂ C] (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜] (ℬ : ZMod 2 → Submodule ℂ B) [GradedAlgebra ℬ] (f : A →ₐ[ℂ] C) (g : B →ₐ[ℂ] C)
    (h : ∀ ⦃i j⦄ (a : 𝒜 i) (b : ℬ j), f a * g b = (-1 : ℤˣ) ^ (j * i) • (g b * f a)) : (GradedTensorProduct.lift 𝒜 ℬ f g h).comp (GradedTensorProduct.includeRight 𝒜 ℬ) = g := by ext b; dsimp; rw [GradedTensorProduct.includeRight_apply, GradedTensorProduct.lift_tmul, map_one, one_mul]
private theorem gradedLift_grade {A B C : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] [Ring C] [Algebra ℂ C] (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜] (ℬ : ZMod 2 → Submodule ℂ B) [GradedAlgebra ℬ] (𝒞 : ZMod 2 → Submodule ℂ C) [GradedAlgebra 𝒞]
    (f : A →ₐ[ℂ] C) (g : B →ₐ[ℂ] C) (h : ∀ ⦃i j⦄ (a : 𝒜 i) (b : ℬ j), f a * g b = (-1 : ℤˣ) ^ (j * i) • (g b * f a)) (hf : ∀ i {a}, a ∈ 𝒜 i → f a ∈ 𝒞 i) (hg : ∀ j {b}, b ∈ ℬ j → g b ∈ 𝒞 j) {k : ZMod 2} {z : 𝒜 ᵍ⊗[ℂ] ℬ} (hz : z ∈ totalGrading 𝒜 ℬ k) : GradedTensorProduct.lift 𝒜 ℬ f g h z ∈ 𝒞 k := by
  induction hz using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _ | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂ | smul r _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih
  | mem w hw => rcases hw with ⟨i, j, rfl, a, ha, b, hb, rfl⟩; rw [GradedTensorProduct.lift_tmul]; exact SetLike.GradedMul.mul_mem (hf i ha) (hg j hb)
/-- Construct a `GradedOpensPrefactorization` from a `GradedCausalSubalgebraNet`. -/
def toGradedOpensPrefactorization (N : GradedCausalSubalgebraNet.{u, v} X M) : GradedOpensPrefactorization.{u, v} X :=
  let alg : Opens X → Z2GradedAlgebra.{0, v} ℂ := fun U => Z2GradedAlgebra.mk (N.subalg U) (N.grading U)
  let mp {U V : Opens X} (h : U ≤ V) : (alg U).Carrier →ₐ[ℂ] (alg V).Carrier := Subalgebra.inclusion (N.2.1 h)
  let mul {U₁ U₂ V : Opens X} (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) (hd : Disjoint U₁ U₂) : ((alg U₁).grading ᵍ⊗[ℂ] (alg U₂).grading) →ₐ[ℂ] (alg V).Carrier :=
    GradedTensorProduct.lift (alg U₁).grading (alg U₂).grading (mp h₁) (mp h₂) (fun _ _ a b => Subtype.ext (N.2.2.2 hd a b))
  GradedOpensPrefactorization.mk alg mp mul (fun _ => by ext x; rfl) (fun _ _ => by ext x; rfl) (fun h k _ hx => N.2.2.1 (N.2.1 h) k hx)
    (fun _ _ _ => gradedLift_comp_includeLeft _ _ _ _ _) (fun _ _ _ => gradedLift_comp_includeRight _ _ _ _ _)
    (fun h₁ h₂ _ _ _ hz => gradedLift_grade (alg _).grading (alg _).grading (alg _).grading (mp h₁) (mp h₂) _ (fun i _ ha => N.2.2.1 (N.2.1 h₁) i ha) (fun j _ hb => N.2.2.1 (N.2.1 h₂) j hb) hz)
end GradedCausalSubalgebraNet

section ConcreteGradedWitness
private theorem parityAut_comp_gradedHom {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    {𝒜 : ZMod 2 → Submodule ℂ A} [GradedAlgebra 𝒜] {ℬ : ZMod 2 → Submodule ℂ B} [GradedAlgebra ℬ]
    (f : A →ₐ[ℂ] B) (hf : ∀ i : ZMod 2, ∀ {a : A}, a ∈ 𝒜 i → f a ∈ ℬ i) (a : A) : parityAut ℬ (f a) = f (parityAut 𝒜 a) := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp | add x y hx hy => simp only [map_add, hx, hy]
  | homogeneous x => rename_i i; rcases zmod2_cases i with rfl | rfl
                     · rw [parityAut_even 𝒜 x.2]; exact parityAut_even ℬ (hf 0 x.2)
                     · rw [parityAut_odd 𝒜 x.2, map_neg]; exact parityAut_odd ℬ (hf 1 x.2)
private theorem even_odd_proj_mem {A : Type*} [Ring A] [Algebra ℂ A] (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜]
    (a : A) : (2 : ℂ)⁻¹ • (a + parityAut 𝒜 a) ∈ 𝒜 0 ∧ (2 : ℂ)⁻¹ • (a - parityAut 𝒜 a) ∈ 𝒜 1 := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact ⟨by rw [add_add_add_comm, smul_add]; exact Submodule.add_mem _ hx.1 hy.1, by rw [add_sub_add_comm, smul_add]; exact Submodule.add_mem _ hx.2 hy.2⟩
  | homogeneous x => rename_i i; rcases zmod2_cases i with rfl | rfl
                     · rw [parityAut_even 𝒜 x.2, ← two_smul ℂ, sub_self, smul_zero, smul_smul, show (2 : ℂ)⁻¹ * 2 = 1 by norm_num, one_smul]; exact ⟨x.2, Submodule.zero_mem _⟩
                     · rw [parityAut_odd 𝒜 x.2, add_neg_cancel, sub_neg_eq_add, ← two_smul ℂ, smul_zero, smul_smul, show (2 : ℂ)⁻¹ * 2 = 1 by norm_num, one_smul]; exact ⟨Submodule.zero_mem _, x.2⟩
private theorem gradedHom_involutionGrading_split {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    {𝒜 : ZMod 2 → Submodule ℂ A} [GradedAlgebra 𝒜] {ℬ : ZMod 2 → Submodule ℂ B} [GradedAlgebra ℬ]
    (f : A →ₐ[ℂ] B) (hf : ∀ i : ZMod 2, ∀ {a : A}, a ∈ 𝒜 i → f a ∈ ℬ i) (k : ZMod 2) (a : A)
    (ha : f a ∈ involutionGrading (parityAut ℬ) k) : ∃ a' ∈ 𝒜 k, f a = f a' := by
  let a₀ : A := (2 : ℂ)⁻¹ • (a + parityAut 𝒜 a); let a₁ : A := (2 : ℂ)⁻¹ • (a - parityAut 𝒜 a)
  have hsum : a = a₀ + a₁ := by dsimp [a₀, a₁]; rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ a, smul_smul]; norm_num
  have hp := even_odd_proj_mem 𝒜 a
  have cancel2 : ∀ z : B, z + z = 0 → z = 0 := fun z hz => by
    have h2 : (2 : ℂ) • z = 0 := by rwa [two_smul]
    have h := congrArg (fun w => (2 : ℂ)⁻¹ • w) h2; simpa [smul_smul] using h
  rcases zmod2_cases k with rfl | rfl
  · have hσ : parityAut ℬ (f a) = f a := ha; rw [hsum, map_add, map_add, parityAut_even ℬ (hf 0 hp.1), parityAut_odd ℬ (hf 1 hp.2)] at hσ
    exact ⟨a₀, hp.1, by rw [hsum, map_add, cancel2 (f a₁) (eq_neg_iff_add_eq_zero.mp (add_left_cancel hσ).symm), add_zero]⟩
  · have hσ : parityAut ℬ (f a) = -(f a) := ha; rw [hsum, map_add, map_add, parityAut_even ℬ (hf 0 hp.1), parityAut_odd ℬ (hf 1 hp.2), neg_add] at hσ
    exact ⟨a₁, hp.2, by rw [hsum, map_add, cancel2 (f a₀) (eq_neg_iff_add_eq_zero.mp (add_right_cancel hσ)), zero_add]⟩
private theorem bot_involutionGrading_odd_zero {A : Type*} [Ring A] [Algebra ℂ A] (σ : A ≃ₐ[ℂ] A) {x : A}
    (hx : x ∈ (⊥ : Subalgebra ℂ A)) (hx1 : x ∈ involutionGrading σ 1) : x = 0 := by
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
  have hσ : σ (algebraMap ℂ A c) = -(algebraMap ℂ A c) := hx1; rw [σ.commutes] at hσ
  have h2 : (2 : ℂ) • algebraMap ℂ A c = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hσ
  have := congrArg (fun z => ((2 : ℂ)⁻¹) • z) h2; simpa [smul_smul] using this
private theorem bot_left_supercomm {A : Type*} [Ring A] [Algebra ℂ A] (σ : A ≃ₐ[ℂ] A) {i j : ZMod 2} {x y : A}
    (hx : x ∈ (⊥ : Subalgebra ℂ A)) (hxi : x ∈ involutionGrading σ i) : x * y = (-1 : ℤˣ) ^ (j * i) • (y * x) := by
  rcases zmod2_cases i with rfl | rfl
  · obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx; simp [Algebra.commutes]
  · simp [bot_involutionGrading_odd_zero σ hx hxi]
private theorem bot_right_supercomm {A : Type*} [Ring A] [Algebra ℂ A] (σ : A ≃ₐ[ℂ] A) {i j : ZMod 2} {x y : A}
    (hy : y ∈ (⊥ : Subalgebra ℂ A)) (hyj : y ∈ involutionGrading σ j) : x * y = (-1 : ℤˣ) ^ (j * i) • (y * x) := by
  rcases zmod2_cases j with rfl | rfl
  · obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hy; simp [Algebra.commutes]
  · simp [bot_involutionGrading_odd_zero σ hy hyj]
open Classical in
/-- Concrete 2-point `Bool` graded causal net into `Cl(1,ℂ) ᵍ⊗[ℂ] Cl(1,ℂ)`. -/
def cl1KoszulBoolNet : GradedCausalSubalgebraNet.{0, 0} Bool
    ((CliffordAlgebra.evenOdd (QuadraticMap.sq (R := ℂ))) ᵍ⊗[ℂ] (CliffordAlgebra.evenOdd (QuadraticMap.sq (R := ℂ)))) :=
  let C₁ := CliffordAlgebra.evenOdd (QuadraticMap.sq (R := ℂ)); let A := C₁ ᵍ⊗[ℂ] C₁; let σ : A ≃ₐ[ℂ] A := parityAut (totalGrading C₁ C₁)
  let L := GradedTensorProduct.includeLeft C₁ C₁; let R := GradedTensorProduct.includeRight C₁ C₁
  let net : Opens Bool → Subalgebra ℂ A := fun U =>
    if false ∈ U then (if true ∈ U then ⊤ else L.range) else (if true ∈ U then R.range else ⊥)
  GradedCausalSubalgebraNet.ofInvolution σ (parityAut_involutive (totalGrading C₁ C₁)) net
    (fun {U V} hUV x hx => by
      by_cases hUf : false ∈ U <;> by_cases hUt : true ∈ U <;> by_cases hVf : false ∈ V <;> by_cases hVt : true ∈ V
      all_goals simp only [net, *] at hx ⊢
      all_goals first | exact Algebra.mem_top | exact (bot_le : (⊥ : Subalgebra ℂ A) ≤ _) hx | exact hx | exact absurd (hUV hUf) hVf | exact absurd (hUV hUt) hVt)
    (fun U {x} hx => by
      by_cases hUf : false ∈ U <;> by_cases hUt : true ∈ U
      all_goals simp only [net, *] at hx ⊢
      · exact Algebra.mem_top
      · rcases hx with ⟨a, rfl⟩
        exact ⟨parityAut C₁ a, (parityAut_comp_gradedHom (𝒜 := C₁) (ℬ := totalGrading C₁ C₁) L (fun _ {_} ha => includeLeft_mem_totalGrading (𝒜 := C₁) (ℬ := C₁) ha) a).symm⟩
      · rcases hx with ⟨b, rfl⟩
        exact ⟨parityAut C₁ b, (parityAut_comp_gradedHom (𝒜 := C₁) (ℬ := totalGrading C₁ C₁) R (fun _ {_} hb => includeRight_mem_totalGrading (𝒜 := C₁) (ℬ := C₁) hb) b).symm⟩
      · obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx; rw [σ.commutes]; exact Subalgebra.algebraMap_mem ⊥ c)
    (fun {U₁ U₂} hd i j x y hx hy hxi hyj => by
      by_cases h1f : false ∈ U₁ <;> by_cases h1t : true ∈ U₁
      · have h2f : false ∉ U₂ := fun h2 => (Opens.coe_disjoint.mpr hd).notMem_of_mem_left h1f h2; have h2t : true ∉ U₂ := fun h2 => (Opens.coe_disjoint.mpr hd).notMem_of_mem_left h1t h2
        simp only [net, h2f, h2t] at hy; exact bot_right_supercomm σ hy hyj
      · have h2f : false ∉ U₂ := fun h2 => (Opens.coe_disjoint.mpr hd).notMem_of_mem_left h1f h2
        by_cases h2t : true ∈ U₂ <;> simp only [net, h1f, h1t, h2f, h2t] at hx hy
        · rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
          rcases gradedHom_involutionGrading_split (𝒜 := C₁) (ℬ := totalGrading C₁ C₁) L (fun _ {_} ha => includeLeft_mem_totalGrading (𝒜 := C₁) (ℬ := C₁) ha) i a hxi with ⟨a', ha', haeq⟩
          rcases gradedHom_involutionGrading_split (𝒜 := C₁) (ℬ := totalGrading C₁ C₁) R (fun _ {_} hb => includeRight_mem_totalGrading (𝒜 := C₁) (ℬ := C₁) hb) j b hyj with ⟨b', hb', hbeq⟩
          change L a * R b = (-1 : ℤˣ) ^ (j * i) • (R b * L a); rw [haeq, hbeq]; exact includeLeft_mul_includeRight_supercommute (𝒜 := C₁) (ℬ := C₁) ha' hb'
        · exact bot_right_supercomm σ hy hyj
      · have h2t : true ∉ U₂ := fun h2 => (Opens.coe_disjoint.mpr hd).notMem_of_mem_left h1t h2
        by_cases h2f : false ∈ U₂ <;> simp only [net, h1f, h1t, h2f, h2t] at hx hy
        · rcases hx with ⟨b, rfl⟩; rcases hy with ⟨a, rfl⟩
          rcases gradedHom_involutionGrading_split (𝒜 := C₁) (ℬ := totalGrading C₁ C₁) R (fun _ {_} hb => includeRight_mem_totalGrading (𝒜 := C₁) (ℬ := C₁) hb) i b hxi with ⟨b', hb', hbeq⟩
          rcases gradedHom_involutionGrading_split (𝒜 := C₁) (ℬ := totalGrading C₁ C₁) L (fun _ {_} ha => includeLeft_mem_totalGrading (𝒜 := C₁) (ℬ := C₁) ha) j a hyj with ⟨a', ha', haeq⟩
          change R b * L a = (-1 : ℤˣ) ^ (j * i) • (L a * R b); rw [hbeq, haeq]
          have hsc := congrArg (fun z => (-1 : ℤˣ) ^ (i * j) • z) (includeLeft_mul_includeRight_supercommute (𝒜 := C₁) (ℬ := C₁) ha' hb'); rw [smul_smul, Int.units_mul_self, one_smul, mul_comm i j] at hsc; exact hsc.symm
        · exact bot_right_supercomm σ hy hyj
      · simp only [net, h1f, h1t] at hx; exact bot_left_supercomm σ hx hxi)
/-- Explicit anticommutation and non-commutativity witness for `cl1KoszulBoolNet` (Trap T16). -/
theorem cl1KoszulBoolNet_odd_anticommute_and_noncommute :
    let C₁ := CliffordAlgebra.evenOdd (QuadraticMap.sq (R := ℂ)); let e₁ : C₁ ᵍ⊗[ℂ] C₁ := GradedTensorProduct.includeLeft C₁ C₁ (CliffordAlgebra.ι _ 1)
    let e₂ : C₁ ᵍ⊗[ℂ] C₁ := GradedTensorProduct.includeRight C₁ C₁ (CliffordAlgebra.ι _ 1); e₁ * e₂ + e₂ * e₁ = 0 ∧ e₁ * e₂ ≠ e₂ * e₁ := by
  intro C₁ e₁ e₂
  have hanti : e₁ * e₂ + e₂ * e₁ = 0 := includeLeft_mul_includeRight_anticommute (CliffordAlgebra.ι_mem_evenOdd_one (QuadraticMap.sq (R := ℂ)) 1) (CliffordAlgebra.ι_mem_evenOdd_one (QuadraticMap.sq (R := ℂ)) 1)
  refine ⟨hanti, fun hcomm => ?_⟩
  have h2 : (2 : ℂ) • (e₁ * e₂) = 0 := by rw [two_smul]; calc e₁ * e₂ + e₁ * e₂ = e₁ * e₂ + e₂ * e₁ := by rw [← hcomm]
    _ = 0 := hanti
  have hz : e₁ * e₂ = 0 := by have := congrArg (fun z => ((2 : ℂ)⁻¹) • z) h2; simpa [smul_smul] using this
  have he1 : e₁ * e₁ = 1 := by change GradedTensorProduct.includeLeft C₁ C₁ _ * GradedTensorProduct.includeLeft C₁ C₁ _ = 1; rw [← map_mul, CliffordAlgebra.ι_sq_scalar]; simp [QuadraticMap.sq_apply, map_one]
  have he2 : e₂ * e₂ = 1 := by change GradedTensorProduct.includeRight C₁ C₁ _ * GradedTensorProduct.includeRight C₁ C₁ _ = 1; rw [← map_mul, CliffordAlgebra.ι_sq_scalar]; simp [QuadraticMap.sq_apply, map_one]
  have h10 : (1 : C₁ ᵍ⊗[ℂ] C₁) = 0 := by calc (1 : C₁ ᵍ⊗[ℂ] C₁) = (e₁ * e₁) * (e₂ * e₂) := by rw [he1, he2, mul_one]
    _ = e₁ * (e₁ * e₂) * e₂ := by simp only [mul_assoc]
    _ = 0 := by rw [hz, mul_zero, zero_mul]
  let eps : CliffordAlgebra (QuadraticMap.sq (R := ℂ)) →ₐ[ℂ] ℂ := CliffordAlgebra.lift (QuadraticMap.sq (R := ℂ)) ⟨LinearMap.id, fun v => by simp [QuadraticMap.sq_apply]⟩
  let φ : (C₁ ᵍ⊗[ℂ] C₁) →ₗ[ℂ] ℂ := (Algebra.TensorProduct.lift eps eps (fun _ _ => Commute.all _ _)).toLinearMap.comp (GradedTensorProduct.of ℂ C₁ C₁).symm.toLinearMap
  have hφ1 : φ (1 : C₁ ᵍ⊗[ℂ] C₁) = 1 := by change Algebra.TensorProduct.lift eps eps (fun _ _ => Commute.all _ _) (1 ⊗ₜ[ℂ] 1) = 1; simp
  rw [h10, map_zero] at hφ1; exact zero_ne_one hφ1
end ConcreteGradedWitness

/-! ## §4. Bicategory Link (`BimoduleCorrespondence.instBicategoryStarAlgObj`) -/
section BicategoryCorrespondenceLink
open InfoGeometry.OperatorAlgebra.BimoduleCorrespondence
/-- Promote `φ : A →ₐ[ℂ] B` to a 1-morphism `StarAlgObj.mk A ⟶ StarAlgObj.mk B`. -/
@[reducible] def correspondenceOfAlgHom {A B : Type v} [Ring A] [Algebra ℂ A] [StarRing A] [Ring B] [Algebra ℂ B] [StarRing B] (φ : A →ₐ[ℂ] B) :
    StarAlgCorrespondence.{v, v, v} B A :=
  StarAlgCorrespondence.mk B (Algebra.lmul ℂ B)
    { toFun := fun a => { toFun := fun y => y * φ a.unop, map_add' := fun _ _ => add_mul _ _ _, map_smul' := fun _ _ => by simp }
      map_one' := by ext y; simp, map_mul' := fun _ _ => by ext y; simp [mul_assoc], map_zero' := by ext y; simp
      map_add' := fun _ _ => by ext y; simp [mul_add], commutes' := fun _ => by ext y; simp [Algebra.algebraMap_eq_smul_one] }
    (fun b a => by ext y; exact (mul_assoc b y (φ a)).symm)
/-- Promote `φ : A →⋆ₐ[ℂ] B` to a 1-morphism `StarAlgObj.mk A ⟶ StarAlgObj.mk B`. -/
@[reducible] def correspondenceOfStarAlgHom {A B : Type v} [Ring A] [Algebra ℂ A] [StarRing A] [Ring B] [Algebra ℂ B] [StarRing B] (φ : A →⋆ₐ[ℂ] B) :
    StarAlgCorrespondence.{v, v, v} B A := correspondenceOfAlgHom φ.toAlgHom
private theorem correspondenceOfAlgHom_lAct {A B : Type v} [Ring A] [Algebra ℂ A] [StarRing A] [Ring B] [Algebra ℂ B] [StarRing B] (φ : A →ₐ[ℂ] B) (b y : B) : (correspondenceOfAlgHom φ).lAct b y = b * y := rfl
private theorem correspondenceOfAlgHom_rAct {A B : Type v} [Ring A] [Algebra ℂ A] [StarRing A] [Ring B] [Algebra ℂ B] [StarRing B] (φ : A →ₐ[ℂ] B) (y : B) (a : A) : (correspondenceOfAlgHom φ).rAct y a = y * φ a := rfl
/-- Identity equivalence `correspondenceOfAlgHom (AlgHom.id ℂ A) ≃ identity A`. -/
def correspondenceOfAlgHom_id_equiv (A : Type v) [Ring A] [Algebra ℂ A] [StarRing A] :
    StarAlgCorrespondenceEquiv (correspondenceOfAlgHom (AlgHom.id ℂ A)) (StarAlgCorrespondence.identity A) :=
  StarAlgCorrespondenceEquiv.mk (StarAlgCorrespondenceHom.mk LinearMap.id (fun _ _ => rfl) (fun _ _ => rfl))
    (StarAlgCorrespondenceHom.mk LinearMap.id (fun _ _ => rfl) (fun _ _ => rfl)) (by ext x; rfl) (by ext x; rfl)
private def compEquivInner {B C : Type v} [Ring B] [Algebra ℂ B] [Ring C] [Algebra ℂ C] (ψ : B →ₐ[ℂ] C) : C →ₗ[ℂ] B →ₗ[ℂ] C where
  toFun c := { toFun := fun b => c * ψ b, map_add' := fun _ _ => by rw [map_add, mul_add], map_smul' := fun _ _ => by simp }
  map_add' _ _ := by ext b; simp [add_mul]
  map_smul' _ _ := by ext b; simp
private theorem compEquivInner_bal {A B C : Type v} [Ring A] [Algebra ℂ A] [StarRing A] [Ring B] [Algebra ℂ B] [StarRing B] [Ring C] [Algebra ℂ C] [StarRing C]
    (φ : A →ₐ[ℂ] B) (ψ : B →ₐ[ℂ] C) (x : (correspondenceOfAlgHom ψ).H) (b : B) (y : (correspondenceOfAlgHom φ).H) :
    compEquivInner ψ ((correspondenceOfAlgHom ψ).rAct x b) y = compEquivInner ψ x ((correspondenceOfAlgHom φ).lAct b y) := by change (x * ψ b) * ψ y = x * ψ (b * y); rw [map_mul, mul_assoc]
private def compEquivFwd {A B C : Type v} [Ring A] [Algebra ℂ A] [StarRing A] [Ring B] [Algebra ℂ B] [StarRing B] [Ring C] [Algebra ℂ C] [StarRing C] (φ : A →ₐ[ℂ] B) (ψ : B →ₐ[ℂ] C) :
    RelativeTensorAlgebraic (correspondenceOfAlgHom ψ) (correspondenceOfAlgHom φ) →ₗ[ℂ] C := RelativeTensor.lift (compEquivInner ψ) (compEquivInner_bal φ ψ)
private theorem compEquivFwd_rtmul {A B C : Type v} [Ring A] [Algebra ℂ A] [StarRing A] [Ring B] [Algebra ℂ B] [StarRing B] [Ring C] [Algebra ℂ C] [StarRing C] (φ : A →ₐ[ℂ] B) (ψ : B →ₐ[ℂ] C) (c : C) (b : B) :
    compEquivFwd φ ψ (rtmul (correspondenceOfAlgHom ψ) (correspondenceOfAlgHom φ) c b) = c * ψ b := by dsimp only [compEquivFwd]; rw [RelativeTensor.lift_rtmul]; rfl
/-- Relative-tensor composition equivalence `relTensor (corr ψ) (corr φ) ≃ corr (ψ.comp φ)`. -/
def correspondenceOfAlgHom_comp_equiv {A B C : Type v} [Ring A] [Algebra ℂ A] [StarRing A] [Ring B] [Algebra ℂ B] [StarRing B] [Ring C] [Algebra ℂ C] [StarRing C]
    (φ : A →ₐ[ℂ] B) (ψ : B →ₐ[ℂ] C) : StarAlgCorrespondenceEquiv (relTensor (correspondenceOfAlgHom ψ) (correspondenceOfAlgHom φ)) (correspondenceOfAlgHom (ψ.comp φ)) :=
  let Cψ := correspondenceOfAlgHom ψ; let Cφ := correspondenceOfAlgHom φ; let fwdLM := compEquivFwd φ ψ
  let bwdLM : C →ₗ[ℂ] RelativeTensorAlgebraic Cψ Cφ := { toFun := fun c => rtmul Cψ Cφ c (1 : B), map_add' := fun c₁ c₂ => rtmul_add_left Cψ Cφ c₁ c₂ 1, map_smul' := fun s c => rtmul_smul_left Cψ Cφ s c 1 }
  StarAlgCorrespondenceEquiv.mk
    (StarAlgCorrespondenceHom.mk fwdLM
      (fun c₀ q => by suffices h : fwdLM.comp (relTensorLeftMap Cψ Cφ c₀) = ((correspondenceOfAlgHom (ψ.comp φ)).lAction c₀).comp fwdLM from LinearMap.congr_fun h q
                      apply RelativeTensor.ext; intro c b; change compEquivFwd φ ψ (rtmul Cψ Cφ (c₀ * c) b) = c₀ * compEquivFwd φ ψ (rtmul Cψ Cφ c b); rw [compEquivFwd_rtmul, compEquivFwd_rtmul, mul_assoc])
      (fun q a => by suffices h : fwdLM.comp (relTensorRightMap Cψ Cφ a) = ((correspondenceOfAlgHom (ψ.comp φ)).rAction (MulOpposite.op a)).comp fwdLM from LinearMap.congr_fun h q
                     apply RelativeTensor.ext; intro c b; change compEquivFwd φ ψ (rtmul Cψ Cφ c (b * φ a)) = compEquivFwd φ ψ (rtmul Cψ Cφ c b) * ψ (φ a); rw [compEquivFwd_rtmul, compEquivFwd_rtmul, map_mul, mul_assoc]))
    (StarAlgCorrespondenceHom.mk bwdLM (fun _ _ => rfl) (fun c a => by have h := rtmul_balanced Cψ Cφ c (φ a) (1 : B); rw [correspondenceOfAlgHom_rAct, correspondenceOfAlgHom_lAct, mul_one] at h; change rtmul Cψ Cφ (c * ψ (φ a)) 1 = rtmul Cψ Cφ c (1 * φ a); rw [one_mul]; exact h))
    (by apply StarAlgCorrespondenceHom.ext; intro q; suffices h : bwdLM.comp fwdLM = LinearMap.id from LinearMap.congr_fun h q
        apply RelativeTensor.ext; intro c b; have h := rtmul_balanced Cψ Cφ c b (1 : B); rw [correspondenceOfAlgHom_rAct, correspondenceOfAlgHom_lAct, mul_one] at h; change rtmul Cψ Cφ (compEquivFwd φ ψ (rtmul Cψ Cφ c b)) 1 = rtmul Cψ Cφ c b; rw [compEquivFwd_rtmul]; exact h)
    (by apply StarAlgCorrespondenceHom.ext; intro c; change compEquivFwd φ ψ (rtmul Cψ Cφ c (1 : B)) = c; rw [compEquivFwd_rtmul, map_one, mul_one])
private def correspondenceOfAlgHom_eq_equiv {A B : Type v} [Ring A] [Algebra ℂ A] [StarRing A] [Ring B] [Algebra ℂ B] [StarRing B] {φ₁ φ₂ : A →ₐ[ℂ] B} (h : φ₁ = φ₂) :
    StarAlgCorrespondenceEquiv (correspondenceOfAlgHom φ₁) (correspondenceOfAlgHom φ₂) := by subst h; exact StarAlgCorrespondenceEquiv.refl _
private theorem corrComp_toHom {A B C : Type v} [Ring A] [Algebra ℂ A] [StarRing A] [Ring B] [Algebra ℂ B] [StarRing B] [Ring C] [Algebra ℂ C] [StarRing C] (φ : A →ₐ[ℂ] B) (ψ : B →ₐ[ℂ] C) (c : C) (b : B) :
    (correspondenceOfAlgHom_comp_equiv φ ψ).toHom (rtmul (correspondenceOfAlgHom ψ) (correspondenceOfAlgHom φ) c b) = c * ψ b := compEquivFwd_rtmul φ ψ c b
private theorem corrEq_toHom {A B : Type v} [Ring A] [Algebra ℂ A] [StarRing A] [Ring B] [Algebra ℂ B] [StarRing B] {φ₁ φ₂ : A →ₐ[ℂ] B} (h : φ₁ = φ₂) (x : B) : (correspondenceOfAlgHom_eq_equiv h).toHom x = x := by subst h; rfl
private theorem corrEq_invHom {A B : Type v} [Ring A] [Algebra ℂ A] [StarRing A] [Ring B] [Algebra ℂ B] [StarRing B] {φ₁ φ₂ : A →ₐ[ℂ] B} (h : φ₁ = φ₂) (x : B) : (correspondenceOfAlgHom_eq_equiv h).invHom x = x := by subst h; rfl
private def corrIdEquiv {X : Type u} [TopologicalSpace X] (P : OpensPrefactorizationAlg.{u, v} X) [∀ U : Opens X, StarRing (P.obj U)] (U : LocallyDiscrete (Opens X)) :
    StarAlgCorrespondenceEquiv (correspondenceOfAlgHom (P.map (𝟙 U : U ⟶ U).as.le)) (StarAlgCorrespondence.identity (P.obj U.as)) := StarAlgCorrespondenceEquiv.trans (correspondenceOfAlgHom_eq_equiv (P.map_id U.as)) (correspondenceOfAlgHom_id_equiv (P.obj U.as))
private theorem corrIdEquiv_toHom {X : Type u} [TopologicalSpace X] (P : OpensPrefactorizationAlg.{u, v} X) [∀ U : Opens X, StarRing (P.obj U)] (U : LocallyDiscrete (Opens X)) (x : P.obj U.as) :
    (corrIdEquiv P U).toHom x = x := by have h1 : (corrIdEquiv P U).toHom x = (correspondenceOfAlgHom_id_equiv (P.obj U.as)).toHom ((correspondenceOfAlgHom_eq_equiv (P.map_id U.as)).toHom x) := rfl; rw [h1, corrEq_toHom]; rfl
private def corrCompEquiv {X : Type u} [TopologicalSpace X] (P : OpensPrefactorizationAlg.{u, v} X) [∀ U : Opens X, StarRing (P.obj U)] {U V W : LocallyDiscrete (Opens X)} (f : U ⟶ V) (g : V ⟶ W) :
    StarAlgCorrespondenceEquiv (correspondenceOfAlgHom (P.map (f ≫ g).as.le)) (relTensor (correspondenceOfAlgHom (P.map g.as.le)) (correspondenceOfAlgHom (P.map f.as.le))) := StarAlgCorrespondenceEquiv.trans (correspondenceOfAlgHom_eq_equiv (P.map_comp f.as.le g.as.le).symm) (correspondenceOfAlgHom_comp_equiv (P.map f.as.le) (P.map g.as.le)).symm
private theorem corrCompEquiv_toHom {X : Type u} [TopologicalSpace X] (P : OpensPrefactorizationAlg.{u, v} X) [∀ U : Opens X, StarRing (P.obj U)] {U V W : LocallyDiscrete (Opens X)} (f : U ⟶ V) (g : V ⟶ W) (z : P.obj W.as) :
    (corrCompEquiv P f g).toHom z = rtmul (correspondenceOfAlgHom (P.map g.as.le)) (correspondenceOfAlgHom (P.map f.as.le)) z (1 : P.obj V.as) := by have h1 : (corrCompEquiv P f g).toHom z = (correspondenceOfAlgHom_comp_equiv _ _).invHom ((correspondenceOfAlgHom_eq_equiv _).toHom z) := rfl; rw [h1, corrEq_toHom]; rfl
private theorem corrCompEquiv_invHom {X : Type u} [TopologicalSpace X] (P : OpensPrefactorizationAlg.{u, v} X) [∀ U : Opens X, StarRing (P.obj U)] {U V W : LocallyDiscrete (Opens X)} (f : U ⟶ V) (g : V ⟶ W) (c : P.obj W.as) (b : P.obj V.as) :
    (corrCompEquiv P f g).invHom (rtmul (correspondenceOfAlgHom (P.map g.as.le)) (correspondenceOfAlgHom (P.map f.as.le)) c b) = c * P.map g.as.le b := by have h1 : (corrCompEquiv P f g).invHom (rtmul (correspondenceOfAlgHom (P.map g.as.le)) (correspondenceOfAlgHom (P.map f.as.le)) c b) = (correspondenceOfAlgHom_eq_equiv _).invHom ((correspondenceOfAlgHom_comp_equiv _ _).toHom (rtmul _ _ c b)) := rfl; rw [h1, corrComp_toHom, corrEq_invHom]
/-- Lift an `OpensPrefactorizationAlg` with `StarRing` fibers to a `Pseudofunctor` into `BimoduleCorrespondence.instBicategoryStarAlgObj`. -/
def OpensPrefactorizationAlg.toPseudofunctor {X : Type u} [TopologicalSpace X] (P : OpensPrefactorizationAlg.{u, v} X) [∀ U : Opens X, StarRing (P.obj U)] :
    LocallyDiscrete (Opens X) ⥤ᵖ StarAlgObj.{v} where
  obj U := StarAlgObj.mk (P.obj U.as)
  map {U V} f := correspondenceOfAlgHom (P.map f.as.le)
  map₂ φ := eqToHom (by obtain rfl := LocallyDiscrete.eq_of_hom φ; dsimp)
  mapId U := StarAlgCorrespondenceEquiv.toIso (X := StarAlgObj.mk (P.obj U.as)) (Y := StarAlgObj.mk (P.obj U.as)) (corrIdEquiv P U)
  mapComp {U V W} f g := StarAlgCorrespondenceEquiv.toIso (X := StarAlgObj.mk (P.obj U.as)) (Y := StarAlgObj.mk (P.obj W.as)) (corrCompEquiv P f g)
  map₂_whisker_left _ _ _ η := by obtain rfl := LocallyDiscrete.eq_of_hom η; simp
  map₂_whisker_right η _ := by obtain rfl := LocallyDiscrete.eq_of_hom η; simp
  map₂_associator {U V W Z} f g h := by
    refine Eq.symm (Eq.trans ?_ (eqToHom_refl _ _).symm); apply StarAlgCorrespondenceHom.ext; intro (z : P.obj Z.as)
    change (corrCompEquiv P f (g ≫ h)).invHom (relTensorMap (corrCompEquiv P g h).invHom (StarAlgCorrespondenceHom.id _) ((relTensor_assoc _ _ _).invHom (relTensorMap (StarAlgCorrespondenceHom.id _) (corrCompEquiv P f g).toHom ((corrCompEquiv P (f ≫ g) h).toHom z)))) = z; rw [corrCompEquiv_toHom, relTensorMap_rtmul, StarAlgCorrespondenceHom.id_apply, corrCompEquiv_toHom, relTensor_assoc_symm_rtmul, relTensorMap_rtmul, StarAlgCorrespondenceHom.id_apply, corrCompEquiv_invHom, corrCompEquiv_invHom, map_one, mul_one, map_one, mul_one]
  map₂_left_unitor {U V} f := by
    refine Eq.symm (Eq.trans ?_ (eqToHom_refl _ _).symm); apply StarAlgCorrespondenceHom.ext; intro (y : P.obj V.as)
    change (relTensor_rid _).toHom (relTensorMap (StarAlgCorrespondenceHom.id _) (corrIdEquiv P U).toHom ((corrCompEquiv P (𝟙 U) f).toHom y)) = y; rw [corrCompEquiv_toHom, relTensorMap_rtmul, StarAlgCorrespondenceHom.id_apply, corrIdEquiv_toHom, relTensor_rid_rtmul, correspondenceOfAlgHom_rAct, map_one, mul_one]
  map₂_right_unitor {U V} f := by
    refine Eq.symm (Eq.trans ?_ (eqToHom_refl _ _).symm); apply StarAlgCorrespondenceHom.ext; intro (y : P.obj V.as)
    change (relTensor_lid _).toHom (relTensorMap (corrIdEquiv P V).toHom (StarAlgCorrespondenceHom.id _) ((corrCompEquiv P f (𝟙 V)).toHom y)) = y; rw [corrCompEquiv_toHom, relTensorMap_rtmul, StarAlgCorrespondenceHom.id_apply, corrIdEquiv_toHom, relTensor_lid_rtmul, correspondenceOfAlgHom_lAct, mul_one]
end BicategoryCorrespondenceLink
/-! ## §5. Explicit `BUCKET 3` Boundary Package -/
section Bucket3Boundaries
open InfoGeometry.OperatorAlgebra.BimoduleCorrespondence
/-- Costello–Gwilliam Weiss cover of `U` (`arXiv:2310.06137` Def. 2). -/
def WeissCover (X : Type u) [TopologicalSpace X] (U : Opens X) : Type (u + 1) :=
  { d : Σ (ι : Type u), ι → Opens X // (∀ i, d.2 i ≤ U) ∧ (∀ (S : Finset X), (∀ x ∈ S, x ∈ U) → ∃ i : d.1, ∀ x ∈ S, x ∈ d.2 i) }
namespace WeissCover
variable {X : Type u} [TopologicalSpace X] {U : Opens X}
@[reducible] def ι (W : WeissCover.{u} X U) : Type u := W.1.1
@[reducible] def V (W : WeissCover.{u} X U) : W.ι → Opens X := W.1.2
theorem le (W : WeissCover.{u} X U) (i : W.ι) : W.V i ≤ U := W.2.1 i
theorem covers_finset (W : WeissCover.{u} X U) (S : Finset X) (hS : ∀ x ∈ S, x ∈ U) : ∃ i : W.ι, ∀ x ∈ S, x ∈ W.V i := W.2.2 S hS
end WeissCover
/-- `BUCKET 3` boundary: Costello–Gwilliam (`2310.06137` Def. 3) factorization-algebra axioms (disjoint tensor iso + Weiss cosheaf Čech exactness via `DirectSum.toModule`). -/
def WeissCosheafDescentBoundary (X : Type u) [TopologicalSpace X] (P : OpensPrefactorizationAlg.{u, v} X) : Prop :=
  (∀ {U₁ U₂ : Opens X} (hd : Disjoint U₁ U₂), Function.Bijective (P.factorMul le_sup_left le_sup_right hd)) ∧
  (∀ (U : Opens X) (W : WeissCover.{u} X U), letI : DecidableEq W.ι := Classical.decEq W.ι
    let assemble : DirectSum W.ι (fun i => P.obj (W.V i)) →ₗ[ℂ] P.obj U := DirectSum.toModule ℂ W.ι (P.obj U) (fun i => (P.map (W.le i)).toLinearMap)
    let diff : DirectSum (W.ι × W.ι) (fun p => P.obj (W.V p.1 ⊓ W.V p.2)) →ₗ[ℂ] DirectSum W.ι (fun i => P.obj (W.V i)) :=
      DirectSum.toModule ℂ (W.ι × W.ι) (DirectSum W.ι (fun i => P.obj (W.V i))) fun p =>
        (DirectSum.lof ℂ W.ι (fun k => P.obj (W.V k)) p.1).comp (P.map (inf_le_left : W.V p.1 ⊓ W.V p.2 ≤ W.V p.1)).toLinearMap - (DirectSum.lof ℂ W.ι (fun k => P.obj (W.V k)) p.2).comp (P.map (inf_le_right : W.V p.1 ⊓ W.V p.2 ≤ W.V p.2)).toLinearMap
    LinearMap.range assemble = ⊤ ∧ LinearMap.ker assemble = LinearMap.range diff)
/-- `BUCKET 3` boundary: Ayala–Francis (`1206.5522`, `1903.10961`) topological factorization homology `∫_M 𝒜` and BDH/AFR symmetric monoidal `(∞,2)`-categories of `W*`-algebras. -/
def FactorizationHomologyAndInfty2Boundary (X : Type u) [TopologicalSpace X] : Type (max u (v + 1)) :=
  { d : Σ (diskAlg : Type v) (_ : Ring diskAlg) (_ : Algebra ℂ diskAlg) (_ : StarRing diskAlg) (integralObj : Opens X → StarAlgObj.{v}) (_ : ∀ {U V : Opens X}, U ≤ V → (integralObj U ⟶ integralObj V)), ∀ {U₁ U₂ : Opens X}, Disjoint U₁ U₂ → ((integralObj U₁).carrier ⊗[ℂ] (integralObj U₂).carrier) →ₐ[ℂ] (integralObj (U₁ ⊔ U₂)).carrier //
    (∀ U : Opens X, Nonempty (StarAlgCorrespondenceEquiv (d.2.2.2.2.2.1 (le_refl U)) (𝟙 (d.2.2.2.2.1 U)))) ∧ (∀ {U V W : Opens X} (h₁ : U ≤ V) (h₂ : V ≤ W), Nonempty (StarAlgCorrespondenceEquiv (d.2.2.2.2.2.1 (h₁.trans h₂)) (d.2.2.2.2.2.1 h₁ ≫ d.2.2.2.2.2.1 h₂))) ∧ (∀ {U₁ U₂ : Opens X} (hd : Disjoint U₁ U₂), Function.Bijective (d.2.2.2.2.2.2 hd)) }
/-- The `BUCKET 1/2` constructors (`CausalSubalgebraNet.toOpensPrefactorizationAlg` and `OpensPrefactorizationAlg.toPseudofunctor`) are unconditional without `BUCKET 3` witnesses. -/
theorem bucket12_constructors_unconditional {X : Type u} [TopologicalSpace X] {M : Type v} [Ring M] [Algebra ℂ M] (N : CausalSubalgebraNet.{u, v} X M) [∀ U : Opens X, StarRing (N.subalg U)] :
    ∃ (P : OpensPrefactorizationAlg.{u, v} X) (_ : LocallyDiscrete (Opens X) ⥤ᵖ StarAlgObj.{v}), P = N.toOpensPrefactorizationAlg :=
  letI : ∀ U : Opens X, StarRing (N.toOpensPrefactorizationAlg.obj U) := fun U => show StarRing (N.subalg U) from inferInstance; ⟨N.toOpensPrefactorizationAlg, N.toOpensPrefactorizationAlg.toPseudofunctor, rfl⟩
end Bucket3Boundaries
end InfoGeometry.OperatorAlgebra.PrefactorizationCosheaf

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.Free
set_option autoImplicit false

/-!
# The algebraic trace of finite-rank endomorphisms

The ambient `LinearMap.trace` is zero on an infinite-dimensional vector space.
Here finite-rank operators are the actual image of the tensor-to-endomorphism
map `V* ⊗ V → End(V)`.  Injectivity makes tensor contraction a well-defined
linear trace on this image.  Left and right multiplication are transported
through that equivalence and proved to be the actual operator compositions.
No finite-dimensionality assumption is imposed on the ambient vector space.
-/

noncomputable section

open scoped BigOperators
open TensorProduct LinearMap Module

namespace InfoGeometry.Algebra.FiniteRankTrace

variable (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Over a field, tensor-to-Hom is injective even when its source space is infinite. -/
theorem dualTensorHom_injective : Function.Injective (dualTensorHom K V W) := by
  classical
  let b := Basis.ofVectorSpace K W
  have hscalar : Function.Bijective (dualTensorHom K V K) := by
    rw [dualTensorHom_self_right]
    exact (TensorProduct.rid K (Module.Dual K V)).bijective
  have hfinsupp : Function.Injective
      (dualTensorHom K V (Basis.ofVectorSpaceIndex K W →₀ K)) := by
    rw [dualTensorHom_finsupp, LinearMap.coe_comp]
    exact (LinearMap.finsuppLinearMap_injective (R := K) (M := V) (N := K)
      (ι := Basis.ofVectorSpaceIndex K W) (S := K)).comp
      ((Finsupp.mapRange_bijective _ (map_zero _) hscalar).1.comp
        (TensorProduct.finsuppRight K K (Module.Dual K V) K _).injective)
  apply Function.Injective.of_comp (f := b.repr.toLinearMap.compRight K)
  rw [← LinearMap.coe_comp, ← dualTensorHom_comp_lTensor, LinearMap.coe_comp]
  apply hfinsupp.comp
  apply injective_of_comp_eq_id _ (b.repr.symm.toLinearMap.lTensor _)
  rw [← LinearMap.lTensor_comp]
  have hcomp : b.repr.symm.toLinearMap ∘ₗ b.repr.toLinearMap = LinearMap.id := by
    ext x
    exact b.repr.symm_apply_apply x
  rw [hcomp, LinearMap.lTensor_id]

/-- The native submodule of endomorphisms represented by a finite tensor sum. -/
def finiteRankEnd : Submodule K (Module.End K V) :=
  LinearMap.range (dualTensorHom K V V)

/-- Tensor-represented operators have finite-dimensional range. -/
theorem finiteDimensional_range_of_mem {f : Module.End K V}
    (hf : f ∈ finiteRankEnd K V) : FiniteDimensional K (LinearMap.range f) := by
  classical
  obtain ⟨t, rfl⟩ := hf
  induction t using TensorProduct.induction_on with
  | zero =>
      exact Submodule.finiteDimensional_of_le (S₂ := ⊥) (by simp)
  | tmul φ v =>
      apply Submodule.finiteDimensional_of_le
        (S₂ := Submodule.span K ({v} : Set V))
      rintro _ ⟨x, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  | add t u ht hu =>
      letI := ht
      letI := hu
      rw [map_add]
      exact Submodule.finiteDimensional_of_le (LinearMap.range_add_le _ _)

/-- Every operator with finite-dimensional range is represented by a finite tensor. -/
theorem mem_of_finiteDimensional_range (f : Module.End K V)
    [FiniteDimensional K (LinearMap.range f)] : f ∈ finiteRankEnd K V := by
  obtain ⟨t, ht⟩ :=
    (dualTensorHom_bijective_of_finite_projective_right
      (R := K) (M := V) (N := LinearMap.range f)).2
      f.rangeRestrict
  refine ⟨(LinearMap.range f).subtype.lTensor (Module.Dual K V) t, ?_⟩
  have h := LinearMap.congr_fun
    (dualTensorHom_comp_lTensor (R := K) (M := V) (LinearMap.range f).subtype) t
  change dualTensorHom K V V ((LinearMap.range f).subtype.lTensor _ t) =
    (LinearMap.range f).subtype ∘ₗ dualTensorHom K V (LinearMap.range f) t at h
  rw [h, ht]
  rfl

theorem mem_iff_finiteDimensional_range (f : Module.End K V) :
    f ∈ finiteRankEnd K V ↔ FiniteDimensional K (LinearMap.range f) := by
  constructor
  · exact finiteDimensional_range_of_mem K V
  · intro h
    letI := h
    exact mem_of_finiteDimensional_range K V f

/-- Finite-rank operators have unique tensor representatives. -/
def tensorEquiv : Module.Dual K V ⊗[K] V ≃ₗ[K] finiteRankEnd K V :=
  LinearEquiv.ofInjective (dualTensorHom K V V) (dualTensorHom_injective K V V)

@[simp] theorem tensorEquiv_coe (t : Module.Dual K V ⊗[K] V) :
    (tensorEquiv K V t : Module.End K V) = dualTensorHom K V V t := rfl

/-- Algebraic finite-rank trace, defined by contraction of the unique tensor. -/
def trace : finiteRankEnd K V →ₗ[K] K :=
  contractLeft K V ∘ₗ (tensorEquiv K V).symm.toLinearMap

@[simp] theorem trace_tensorEquiv (t : Module.Dual K V ⊗[K] V) :
    trace K V (tensorEquiv K V t) = contractLeft K V t := by
  simp [trace]

@[simp] theorem trace_rankOne (f : Module.Dual K V) (v : V) :
    trace K V (tensorEquiv K V (f ⊗ₜ[K] v)) = f v := by
  simp

/-- Left multiplication by an arbitrary ambient endomorphism. -/
def mulLeft (g : Module.End K V) : finiteRankEnd K V →ₗ[K] finiteRankEnd K V :=
  (tensorEquiv K V).toLinearMap ∘ₗ g.lTensor (Module.Dual K V) ∘ₗ
    (tensorEquiv K V).symm.toLinearMap

/-- Right multiplication by an arbitrary ambient endomorphism. -/
def mulRight (g : Module.End K V) : finiteRankEnd K V →ₗ[K] finiteRankEnd K V :=
  (tensorEquiv K V).toLinearMap ∘ₗ g.dualMap.rTensor V ∘ₗ
    (tensorEquiv K V).symm.toLinearMap

@[simp] theorem mulLeft_tensorEquiv (g : Module.End K V)
    (t : Module.Dual K V ⊗[K] V) :
    mulLeft K V g (tensorEquiv K V t) = tensorEquiv K V (g.lTensor _ t) := by
  simp [mulLeft]

@[simp] theorem mulRight_tensorEquiv (g : Module.End K V)
    (t : Module.Dual K V ⊗[K] V) :
    mulRight K V g (tensorEquiv K V t) = tensorEquiv K V (g.dualMap.rTensor _ t) := by
  simp [mulRight]

@[simp] theorem mulLeft_coe (g : Module.End K V) (f : finiteRankEnd K V) :
    (mulLeft K V g f : Module.End K V) = g * (f : Module.End K V) := by
  obtain ⟨t, rfl⟩ := (tensorEquiv K V).surjective f
  simp only [mulLeft_tensorEquiv, tensorEquiv_coe]
  exact LinearMap.congr_fun (dualTensorHom_comp_lTensor (R := K) (M := V) g) t

@[simp] theorem mulRight_coe (g : Module.End K V) (f : finiteRankEnd K V) :
    (mulRight K V g f : Module.End K V) = (f : Module.End K V) * g := by
  obtain ⟨t, rfl⟩ := (tensorEquiv K V).surjective f
  simp only [mulRight_tensorEquiv, tensorEquiv_coe]
  exact LinearMap.congr_fun (dualTensorHom_comp_rTensor_dualMap (R := K) (P := V) g) t

/-- The finite-rank operators form a two-sided ideal in the ambient endomorphisms. -/
theorem mul_mem_left (g : Module.End K V) {f : Module.End K V}
    (hf : f ∈ finiteRankEnd K V) : g * f ∈ finiteRankEnd K V := by
  simpa only [mulLeft_coe] using (mulLeft K V g ⟨f, hf⟩).property

theorem mul_mem_right (g : Module.End K V) {f : Module.End K V}
    (hf : f ∈ finiteRankEnd K V) : f * g ∈ finiteRankEnd K V := by
  simpa only [mulRight_coe] using (mulRight K V g ⟨f, hf⟩).property

/-- Cyclicity needs only one factor to have finite rank. -/
theorem trace_mul_comm (g : Module.End K V) (f : finiteRankEnd K V) :
    trace K V (mulLeft K V g f) = trace K V (mulRight K V g f) := by
  obtain ⟨t, rfl⟩ := (tensorEquiv K V).surjective f
  simp only [mulLeft_tensorEquiv, mulRight_tensorEquiv, trace_tensorEquiv]
  have h : contractLeft K V ∘ₗ g.lTensor (Module.Dual K V) =
      contractLeft K V ∘ₗ g.dualMap.rTensor V := by
    ext φ v
    rfl
  exact LinearMap.congr_fun h t

/-- The trace of a commutator with one finite-rank factor is zero. -/
theorem trace_commutator (g : Module.End K V) (f : finiteRankEnd K V) :
    trace K V (mulLeft K V g f - mulRight K V g f) = 0 := by
  rw [map_sub, trace_mul_comm, sub_self]

/-- In a finite-dimensional ambient space this is the usual native trace. -/
theorem trace_eq_native [FiniteDimensional K V] (f : finiteRankEnd K V) :
    trace K V f = LinearMap.trace K V (f : Module.End K V) := by
  obtain ⟨t, rfl⟩ := (tensorEquiv K V).surjective f
  rw [trace_tensorEquiv, tensorEquiv_coe, LinearMap.trace_eq_contract_apply]

/-- The algebraic trace of a finite-rank idempotent is the dimension of its
image, even when the ambient vector space is infinite-dimensional. The tensor
representative is constructed from a basis of the actual finite image. -/
theorem trace_eq_finrank_range_of_idempotent (P : finiteRankEnd K V)
    (hP : IsIdempotentElem (P : Module.End K V)) :
    trace K V P = (Module.finrank K (LinearMap.range (P : Module.End K V)) : K) := by
  classical
  let R : Submodule K V := LinearMap.range (P : Module.End K V)
  letI : FiniteDimensional K R := finiteDimensional_range_of_mem K V P.property
  let b : Basis (Fin (Module.finrank K R)) K R := Module.finBasis K R
  let q : V →ₗ[K] R := (P : Module.End K V).rangeRestrict
  let t : Module.Dual K V ⊗[K] V :=
    ∑ i, ((b.coord i).comp q) ⊗ₜ[K] (b i : V)
  have hq (y : R) : q (y : V) = y := by
    apply Subtype.ext
    exact hP.mem_range_iff.mp y.property
  have ht : dualTensorHom K V V t = (P : Module.End K V) := by
    ext x
    calc
      dualTensorHom K V V t x =
          ∑ i, b.repr (q x) i • (b i : V) := by
        simp only [t, map_sum, LinearMap.sum_apply, dualTensorHom_apply,
          LinearMap.comp_apply, Basis.coord_apply]
      _ = (q x : V) := by
        calc
          (∑ i, b.repr (q x) i • (b i : V)) =
              ∑ i, R.subtype (b.repr (q x) i • b i) := by
                apply Finset.sum_congr rfl
                intro i hi
                simp
          _ = R.subtype (∑ i, b.repr (q x) i • b i) := (map_sum _ _ _).symm
          _ = (q x : V) :=
            congrArg (fun y : R => (y : V)) (b.sum_repr (q x))
      _ = (P : Module.End K V) x := rfl
  have hTensor : P = tensorEquiv K V t := by
    apply Subtype.ext
    rw [tensorEquiv_coe, ht]
  change trace K V P = (Module.finrank K R : K)
  calc
    trace K V P = trace K V (tensorEquiv K V t) := congrArg (trace K V) hTensor
    _ = contractLeft K V t := trace_tensorEquiv K V t
    _ = (Module.finrank K R : K) := by
      simp [t, hq]

/-- The same trace formula for a native projection onto a specified subspace.
Finite-dimensionality of that subspace follows from the finite-rank input. -/
theorem trace_eq_finrank_of_isProj {S : Submodule K V} (P : finiteRankEnd K V)
    (hP : LinearMap.IsProj S (P : Module.End K V)) :
    trace K V P = (Module.finrank K S : K) := by
  rw [trace_eq_finrank_range_of_idempotent K V P hP.isIdempotentElem, hP.range]


end InfoGeometry.Algebra.FiniteRankTrace

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.RepresentationTheory.Irreducible

/-!
# Wigner–Eckart factorization

An equivariant map on the tensor product of the input and tensor-operator
representations encodes all tensor components at once. For group representations,
Mathlib's `Rep.tensorHomEquiv` identifies this map with a covariant tensor operator.
Given an equivariant Clebsch–Gordan decomposition, Schur's lemma determines
this map on each summand.
The scalar is measured relative to the projection specified by that
decomposition. In orthonormal magnetic bases, the entries of this projection
are the Clebsch–Gordan coefficients in the input-spin-first convention.
-/

open scoped DirectSum

namespace InfoGeometry.Physics.NuclearWignerEckart

open Representation

variable {G 𝕜 ι U V : Type*} [Monoid G] [Field 𝕜] [DecidableEq ι]
  [AddCommGroup U] [Module 𝕜 U] [AddCommGroup V] [Module 𝕜 V]
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module 𝕜 (W i)]
  (ρ : ∀ i, Representation 𝕜 G (W i))
  {input : Representation 𝕜 G U} {rank : Representation 𝕜 G V}

private noncomputable def summandInclusion (i : ι) :
    IntertwiningMap (ρ i) (directSum ρ) where
  toLinearMap := DirectSum.lof 𝕜 ι W i
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    exact (DirectSum.lmap_lof (fun j => ρ j g) i x).symm

/-- The tensor operator is a unique scalar times the Clebsch–Gordan projection
onto the target summand when that irreducible occurs with multiplicity one. -/
theorem wigner_eckart_factorization [IsAlgClosed 𝕜] [∀ i, IsIrreducible (ρ i)] (j : ι)
    [FiniteDimensional 𝕜 (W j)] (cg : Representation.Equiv (input.tprod rank) (directSum ρ))
    (distinct : ∀ i, i ≠ j → IsEmpty (Representation.Equiv (ρ i) (ρ j)))
    (T : IntertwiningMap (input.tprod rank) (ρ j)) :
    ∃! c : 𝕜, T.toLinearMap =
      c • (DirectSum.component 𝕜 ι W j).comp cg.toIntertwiningMap.toLinearMap := by
  let F := T.comp cg.symm.toIntertwiningMap
  let S := F.comp (summandInclusion ρ j)
  have scalarMap := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (k := 𝕜) (ρ := ρ j)
  obtain ⟨c, hc⟩ := scalarMap.surjective S
  have hS : S = c • 1 := by
    simpa only [IntertwiningMap.algebraMap_apply] using hc.symm
  have hF : F.toLinearMap = c • DirectSum.component 𝕜 ι W j := by
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro x
    change F (summandInclusion ρ i x) =
      c • DirectSum.component 𝕜 ι W j (DirectSum.lof 𝕜 ι W i x)
    by_cases hij : i = j
    · subst i
      rw [DirectSum.component.lof_self]
      change S x = c • x
      rw [hS]
      rfl
    · let _ : IsEmpty (Representation.Equiv (ρ i) (ρ j)) := distinct i hij
      have hz : F.comp (summandInclusion ρ i) = 0 := Subsingleton.elim _ _
      rw [DirectSum.component.of, dite_eq_right hij, smul_zero]
      exact DFunLike.congr_fun hz x
  refine ⟨c, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    have hx := DFunLike.congr_fun hF (cg x)
    change T (cg.symm (cg x)) = c • DirectSum.component 𝕜 ι W j (cg x) at hx
    rw [cg.symm_apply_apply] at hx
    exact hx
  · intro d hd
    apply scalarMap.injective
    rw [hc, IntertwiningMap.algebraMap_apply]
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    have hx := DFunLike.congr_fun hd (cg.symm (DirectSum.lof 𝕜 ι W j x))
    change S x = d • DirectSum.component 𝕜 ι W j
      (cg (cg.symm (DirectSum.lof 𝕜 ι W j x))) at hx
    rw [cg.apply_symm_apply, DirectSum.component.lof_self] at hx
    exact hx.symm

/-- The entire tensor operator vanishes when the target irreducible is absent
from the Clebsch–Gordan decomposition. -/
theorem wigner_eckart_forbidden_channel {A : Type*} [AddCommGroup A] [Module 𝕜 A]
    {output : Representation 𝕜 G A} [IsIrreducible output] [∀ i, IsIrreducible (ρ i)]
    (cg : Representation.Equiv (input.tprod rank) (directSum ρ))
    (absent : ∀ i, IsEmpty (Representation.Equiv (ρ i) output))
    (T : IntertwiningMap (input.tprod rank) output) : T = 0 := by
  let F := T.comp cg.symm.toIntertwiningMap
  have hF : F.toLinearMap = 0 := by
    apply DirectSum.linearMap_ext
    intro i
    let _ : IsEmpty (Representation.Equiv (ρ i) output) := absent i
    have hz : F.comp (summandInclusion ρ i) = 0 := Subsingleton.elim _ _
    simpa [summandInclusion] using congrArg IntertwiningMap.toLinearMap hz
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  have hx := DFunLike.congr_fun hF (cg x)
  change T (cg.symm (cg x)) = 0 at hx
  change T x = 0
  simpa only [cg.symm_apply_apply] using hx

end InfoGeometry.Physics.NuclearWignerEckart

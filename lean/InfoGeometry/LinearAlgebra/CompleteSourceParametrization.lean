/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank
set_option autoImplicit false

/-!
# Complete parametrization of a linear source constraint

An invertible pivot block gives a complete, nonredundant parametrization of
the kernel of a block linear constraint. The construction uses the native
kernel and an actual linear equivalence, whose inverse reads the free block.
It therefore proves more than checking that one proposed solution satisfies
the constraint. No pivot-search algorithm or parameter regularity is assumed
to follow from this fixed-parameter algebraic result.
-/

namespace InfoGeometry.LinearAlgebra.CompleteSourceParametrization

section Ring

variable {R D F W : Type*} [Ring R]
  [AddCommGroup D] [AddCommGroup F] [AddCommGroup W]
  [Module R D] [Module R F] [Module R W]

/-- Read the dependent block from the free block using the inverse pivot. -/
def sourceMap (d : D ≃ₗ[R] W) (f : F →ₗ[R] W) : F →ₗ[R] D × F :=
  (-(d.symm.toLinearMap.comp f)).prod LinearMap.id

@[simp] theorem sourceMap_apply (d : D ≃ₗ[R] W) (f : F →ₗ[R] W) (y : F) :
    sourceMap d f y = (-d.symm (f y), y) := rfl

/-- The constraint determines the dependent coordinate uniquely. -/
theorem mem_constraint_ker_iff (d : D ≃ₗ[R] W) (f : F →ₗ[R] W) (x : D) (y : F) :
    (x, y) ∈ LinearMap.ker (d.toLinearMap.coprod f) ↔ x = -d.symm (f y) := by
  change d x + f y = 0 ↔ x = -d.symm (f y)
  rw [add_eq_zero_iff_eq_neg]
  constructor
  · intro h
    simpa using congrArg d.symm h
  · intro h
    simpa using congrArg d h

/-- Soundness and completeness hold as equality of native submodules. -/
theorem range_sourceMap (d : D ≃ₗ[R] W) (f : F →ₗ[R] W) :
    LinearMap.range (sourceMap d f) = LinearMap.ker (d.toLinearMap.coprod f) := by
  ext p
  rcases p with ⟨x, y⟩
  rw [mem_constraint_ker_iff]
  constructor
  · rintro ⟨z, hz⟩
    have hsecond : z = y := congrArg Prod.snd hz
    subst z
    exact (congrArg Prod.fst hz).symm
  · intro h
    exact ⟨y, by simp only [sourceMap_apply, h]⟩

/-- No two free parameter vectors encode the same constrained source. -/
theorem sourceMap_injective (d : D ≃ₗ[R] W) (f : F →ₗ[R] W) :
    Function.Injective (sourceMap d f) := by
  intro x y h
  exact congrArg Prod.snd h

/-- The full source space is linearly equivalent to the free block. The
inverse is the actual second projection, not an existence witness. -/
def sourceEquiv (d : D ≃ₗ[R] W) (f : F →ₗ[R] W) :
    F ≃ₗ[R] LinearMap.ker (d.toLinearMap.coprod f) where
  toFun y := ⟨sourceMap d f y,
    (mem_constraint_ker_iff d f _ y).mpr rfl⟩
  invFun z := z.val.2
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · exact ((mem_constraint_ker_iff d f z.val.1 z.val.2).mp z.property).symm
    · rfl
  map_add' x y := by
    apply Subtype.ext
    exact (sourceMap d f).map_add x y
  map_smul' c y := by
    apply Subtype.ext
    exact (sourceMap d f).map_smul c y

@[simp] theorem sourceEquiv_symm_apply (d : D ≃ₗ[R] W) (f : F →ₗ[R] W)
    (z : LinearMap.ker (d.toLinearMap.coprod f)) :
    (sourceEquiv d f).symm z = z.val.2 := rfl

end Ring

section DivisionRing

variable {K D F W : Type*} [DivisionRing K]
  [AddCommGroup D] [AddCommGroup F] [AddCommGroup W]
  [Module K D] [Module K F] [Module K W]

/-- Native finrank is preserved by the constructed equivalence. For finite-dimensional
`F`, this is the ordinary equality of dimensions; no finiteness is asserted here. -/
theorem finrank_constraint_ker (d : D ≃ₗ[K] W) (f : F →ₗ[K] W) :
    Module.finrank K (LinearMap.ker (d.toLinearMap.coprod f)) =
      Module.finrank K F :=
  (sourceEquiv d f).symm.finrank_eq

end DivisionRing

end InfoGeometry.LinearAlgebra.CompleteSourceParametrization

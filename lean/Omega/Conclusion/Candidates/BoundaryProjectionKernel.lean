/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Omega.GU.Window6AbelianizedParityChargeRootCartanSplitting
set_option autoImplicit false

/-!
Candidate repair for the numerical compression claims on the actual Window6
parity-charge carrier.  The theorem identifies the kernel of the existing
boundary/Cartan projection with the 18 root-coordinate functions.  It makes
no claim about Lie-group centers or Spin(10) representations.
-/

namespace Omega.Conclusion.Candidates

open Omega.GU

abbrev Window6RootCoordinate := Window6ShortRootParityBlock ⊕ Window6LongRootParityBlock

def window6BoundaryProjectionLinear :
    Window6AbelianizedParityCharge →ₗ[Window6F2] Window6BoundaryParityLattice where
  toFun := window6BoundaryCartanProjection
  map_add' f g := by
    funext k
    rfl
  map_smul' c f := by
    funext k
    rfl

def window6RootKernelExtend :
    (Window6RootCoordinate → Window6F2) →ₗ[Window6F2]
      Window6AbelianizedParityCharge where
  toFun f x :=
    match x with
    | .inl (.inl i) => f (.inl i)
    | .inl (.inr j) => f (.inr j)
    | .inr _ => 0
  map_add' f g := by
    funext x
    cases x with
    | inl x => cases x <;> rfl
    | inr k => simp
  map_smul' c f := by
    funext x
    cases x with
    | inl x => cases x <;> rfl
    | inr k => simp

def window6RootKernelRestrict :
    LinearMap.ker window6BoundaryProjectionLinear →ₗ[Window6F2]
      (Window6RootCoordinate → Window6F2) where
  toFun z x := z.1 (Sum.inl x)
  map_add' z w := by funext x; rfl
  map_smul' c z := by funext x; rfl

theorem window6RootKernelExtend_mem_ker (f : Window6RootCoordinate → Window6F2) :
    window6RootKernelExtend f ∈ LinearMap.ker window6BoundaryProjectionLinear := by
  rw [LinearMap.mem_ker]
  funext k
  rfl

/-- The boundary/Cartan projection has kernel of dimension 18 on the actual
Window6 abelianized parity-charge lattice. -/
theorem window6_boundary_projection_kernel_finrank :
    Module.finrank Window6F2 (LinearMap.ker window6BoundaryProjectionLinear) = 18 := by
  let toRoot : (Window6RootCoordinate → Window6F2) ≃ₗ[Window6F2]
      LinearMap.ker window6BoundaryProjectionLinear :=
    { toFun := fun f => ⟨window6RootKernelExtend f, window6RootKernelExtend_mem_ker f⟩
      invFun := window6RootKernelRestrict
      left_inv := by
        intro f
        funext x
        cases x <;> rfl
      right_inv := by
        intro z
        apply Subtype.ext
        funext x
        cases x with
        | inl root =>
            cases root <;> rfl
        | inr k =>
            have hk : window6BoundaryProjectionLinear z.1 = 0 := z.2
            have hval := congrFun hk k
            change 0 = z.1 (.inr k)
            exact hval.symm
      map_add' f g := by
        apply Subtype.ext
        funext x
        cases x with
        | inl root => cases root <;> rfl
        | inr k => simp [window6RootKernelExtend]
      map_smul' c f := by
        apply Subtype.ext
        funext x
        cases x with
        | inl root => cases root <;> rfl
        | inr k => simp [window6RootKernelExtend] }
  rw [← toRoot.finrank_eq]
  simp [Window6RootCoordinate, Window6F2]

end Omega.Conclusion.Candidates

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.UHFInductiveColimitBoundary
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.CategoryTheory.Category.Preorder
set_option autoImplicit false

open InfoGeometry.Canonical.UHFInductiveColimitBoundary
open CategoryTheory
open CategoryTheory.Limits

namespace InfoGeometry.Canonical.UHFDiagonalCylinderRingColimit

/-- The categorical diagram of finite diagonal cylinder stages. -/
def diagonalRingDiagram : ℕ ⥤ RingCat where
  obj n := RingCat.of (DiagAlg n)
  map f := RingCat.ofHom (diagRingMapLE (leOfHom f))
  map_id n := by
    apply RingCat.hom_ext
    exact diagRingMapLE_refl n
  map_comp f g := by
    apply RingCat.hom_ext
    exact diagRingMapLE_comp (leOfHom f) (leOfHom g)

/-- The categorical colimit in `RingCat` of the finite diagonal cylinder
stages. Its ring structure is supplied by Mathlib's colimit construction. -/
noncomputable def diagonalRingColimit : RingCat :=
  colimit diagonalRingDiagram

/-- Canonical stage homomorphism into the categorical ring colimit. -/
noncomputable def diagonalStageToRingColimit (n : ℕ) :
    DiagAlg n →+* (diagonalRingColimit : Type) :=
  (colimit.ι diagonalRingDiagram n).hom

theorem diagonalStageToRingColimit_transition {i j : ℕ} (hij : i ≤ j)
    (f : DiagAlg i) :
    diagonalStageToRingColimit j (diagRingMapLE hij f) =
      diagonalStageToRingColimit i f := by
  have h := (colimit.cocone diagonalRingDiagram).w (homOfLE hij)
  exact ConcreteCategory.congr_hom h f

/-- Each finite-stage diagonal cylinder function is represented by a ring
homomorphism into the Cantor-boundary function ring. -/
def diagonalCylinderRingHom (n : ℕ) :
    DiagAlg n →+* (CantorBoundary → ℂ) where
  toFun := cylinder n
  map_zero' := by
    ext b
    rfl
  map_one' := cylinder_one n
  map_add' := cylinder_add n
  map_mul' := cylinder_mul n

/-- The cylinder homomorphisms respect every successor-stage transition. -/
theorem diagonalCylinderRingHom_transition {i j : ℕ} (hij : i ≤ j) :
    (diagonalCylinderRingHom j).comp (diagRingMapLE hij) =
      diagonalCylinderRingHom i := by
  apply RingHom.ext
  intro f
  ext b
  exact congrFun (cylinder_compatible_le hij f) b

/-- The finite-cylinder realization is a cocone over the actual ring diagram. -/
def diagonalCylinderCocone : Cocone diagonalRingDiagram where
  pt := RingCat.of (CantorBoundary → ℂ)
  ι :=
    { app := fun n => RingCat.ofHom (diagonalCylinderRingHom n)
      naturality := by
        intro i j f
        apply RingCat.hom_ext
        exact diagonalCylinderRingHom_transition (leOfHom f) }

/-- The finite-stage cylinder homomorphisms induce a ring homomorphism from
the categorical colimit into the Cantor-boundary function ring. -/
noncomputable def diagonalRingColimitCylinderMap :
    diagonalRingColimit ⟶ RingCat.of (CantorBoundary → ℂ) :=
  colimit.desc diagonalRingDiagram diagonalCylinderCocone

/-- On every finite diagonal stage, the descended map is the concrete
finite-cylinder function. -/
theorem diagonalRingColimitCylinderMap_stage (n : ℕ) (f : DiagAlg n) :
    (diagonalRingColimitCylinderMap).hom (diagonalStageToRingColimit n f) = cylinder n f := by
  have h := congrArg (fun g => g.hom f)
    (colimit.ι_desc diagonalCylinderCocone n)
  exact h

end InfoGeometry.Canonical.UHFDiagonalCylinderRingColimit

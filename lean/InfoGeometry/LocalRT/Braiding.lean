/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Double braiding
The monodromy appearing in balancing structures is a natural automorphism
of the tensor product. In a symmetric category it is the identity.
-/
namespace InfoGeometry.LocalRT
open CategoryTheory Category MonoidalCategory

universe v u
section Braided
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

def monodromy (X Y : C) : X ⊗ Y ≅ X ⊗ Y :=
  (β_ X Y).trans (β_ Y X)

theorem monodromy_naturality {X X' Y Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (f ⊗ₘ g) ≫ (monodromy Y Y').hom =
      (monodromy X X').hom ≫ (f ⊗ₘ g) := by
  dsimp only [monodromy, Iso.trans_hom]
  rw [← Category.assoc, BraidedCategory.braiding_naturality,
    Category.assoc, BraidedCategory.braiding_naturality]
  simp only [Category.assoc]

end Braided

section Symmetric
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

theorem monodromy_symmetric (X Y : C) :
    (monodromy X Y).hom = 𝟙 (X ⊗ Y) := by
  exact SymmetricCategory.symmetry X Y

end Symmetric

end InfoGeometry.LocalRT

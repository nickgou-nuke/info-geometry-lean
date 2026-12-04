/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.CategoryTheory.Action
import InfoGeometry.Core.IdempotentGraphGrassmannian

/-!
# The action groupoid of the algebraic idempotent locus

The unit group acts on the algebraic idempotent locus by the existing
conjugation action. Mathlib's category of elements of that action is therefore
a groupoid whose arrows record actual unit conjugacies. This owner makes the
arrow criterion explicit; it does not assert a topology, manifold structure,
or quotient by a topological group.
-/

namespace InfoGeometry.Core.IdempotentGraphGrassmannian

section UnitConjugation

variable {B : Type*} [Ring B]

instance unitConjugateIdempotentMulAction :
    MulAction Bˣ {p : B // p ∈ idempotentGrassmannian B} where
  smul u p := ⟨(u : B) * (p : B) * (↑(u⁻¹) : B), by
    change ((u : B) * (p : B) * (↑(u⁻¹) : B)) * ((u : B) * (p : B) * (↑(u⁻¹) : B)) =
      (u : B) * (p : B) * (↑(u⁻¹) : B)
    have hinv : (↑(u⁻¹) : B) * (u : B) = 1 := Units.inv_mul u
    have hp : (p : B) * (p : B) = (p : B) := p.2
    calc ((u : B) * (p : B) * (↑(u⁻¹) : B)) * ((u : B) * (p : B) * (↑(u⁻¹) : B))
        = (u : B) * (p : B) * ((↑(u⁻¹) : B) * (u : B)) * (p : B) * (↑(u⁻¹) : B) := by noncomm_ring
      _ = (u : B) * ((p : B) * (p : B)) * (↑(u⁻¹) : B) := by
        rw [hinv, mul_one]; noncomm_ring
      _ = (u : B) * (p : B) * (↑(u⁻¹) : B) := by rw [hp]⟩
  one_smul p := by
    apply Subtype.ext
    change (1 : B) * (p : B) * (↑((1 : Bˣ)⁻¹) : B) = (p : B)
    simp
  mul_smul u v p := by
    apply Subtype.ext
    change (↑(u * v) : B) * (p : B) * (↑((u * v)⁻¹) : B) =
      (u : B) * ((v : B) * (p : B) * (↑(v⁻¹) : B)) * (↑(u⁻¹) : B)
    simp only [Units.val_mul, mul_inv_rev]
    noncomm_ring

def idempotentUnitCentralizer
    (p : {p : B // p ∈ idempotentGrassmannian B}) : Subgroup Bˣ where
  carrier := {u : Bˣ | (u : B) * (p : B) = (p : B) * (u : B)}
  mul_mem' {a b} ha hb := by
    change (a : B) * (b : B) * (p : B) = (p : B) * ((a : B) * (b : B))
    calc (a : B) * (b : B) * (p : B) = (a : B) * ((b : B) * (p : B)) := by rw [mul_assoc]
      _ = (a : B) * ((p : B) * (b : B)) := by rw [hb]
      _ = ((a : B) * (p : B)) * (b : B) := by rw [← mul_assoc]
      _ = ((p : B) * (a : B)) * (b : B) := by rw [ha]
      _ = (p : B) * ((a : B) * (b : B)) := by rw [mul_assoc]
  one_mem' := by simp
  inv_mem' {u} hu := by
    change (↑(u⁻¹) : B) * (p : B) = (p : B) * (↑(u⁻¹) : B)
    calc (↑(u⁻¹) : B) * (p : B)
        = (↑(u⁻¹) : B) * (p : B) * ((u : B) * (↑(u⁻¹) : B)) := by rw [Units.mul_inv, mul_one]
      _ = (↑(u⁻¹) : B) * ((p : B) * (u : B)) * (↑(u⁻¹) : B) := by noncomm_ring
      _ = (↑(u⁻¹) : B) * ((u : B) * (p : B)) * (↑(u⁻¹) : B) := by rw [← hu]
      _ = ((↑(u⁻¹) : B) * (u : B)) * (p : B) * (↑(u⁻¹) : B) := by noncomm_ring
      _ = (p : B) * (↑(u⁻¹) : B) := by rw [Units.inv_mul, one_mul]

theorem unitConjugateIdempotent_eq_self_iff_commute
    (u : Bˣ) (p : {p : B // p ∈ idempotentGrassmannian B}) :
    u • p = p ↔ (u : B) * (p : B) = (p : B) * (u : B) := by
  rw [Subtype.ext_iff]
  change (u : B) * (p : B) * (↑(u⁻¹) : B) = (p : B) ↔ (u : B) * (p : B) = (p : B) * (u : B)
  constructor
  · intro h
    calc (u : B) * (p : B) = (u : B) * (p : B) * ((↑(u⁻¹) : B) * (u : B)) := by
          rw [Units.inv_mul, mul_one]
      _ = ((u : B) * (p : B) * (↑(u⁻¹) : B)) * (u : B) := by noncomm_ring
      _ = (p : B) * (u : B) := by rw [h]
  · intro h
    calc (u : B) * (p : B) * (↑(u⁻¹) : B) = (p : B) * (u : B) * (↑(u⁻¹) : B) := by rw [h]
      _ = (p : B) * ((u : B) * (↑(u⁻¹) : B)) := by rw [mul_assoc]
      _ = (p : B) := by rw [Units.mul_inv, mul_one]

end UnitConjugation

end InfoGeometry.Core.IdempotentGraphGrassmannian

namespace InfoGeometry.Categorical.IdempotentGrassmannianActionGroupoid

open CategoryTheory

variable (B : Type*) [Ring B]

/-- Points of the algebraic Grassmannian are the idempotents of `B`. -/
abbrev Point :=
  {p : B // p ∈ InfoGeometry.Core.IdempotentGraphGrassmannian.idempotentGrassmannian B}

/-- Mathlib's category of elements for unit conjugation on idempotents. -/
abbrev ActionGroupoid := CategoryTheory.ActionCategory Bˣ (Point B)

/-- The action-groupoid object represented by an idempotent. -/
abbrev object (p : Point B) : ActionGroupoid B :=
  p

/-- The arrow induced by conjugating an idempotent by a unit. -/
def arrow (u : Bˣ) (p : Point B) :
    object B p ⟶ object B (u • p) :=
  Functor.Elements.homMk u rfl

@[simp] theorem arrow_label (u : Bˣ) (p : Point B) :
    (arrow B u p).hom = u := rfl

/-- A morphism in this groupoid exists exactly when a unit conjugates the
source idempotent to the target. The existential is the actual group element
label of the action-groupoid arrow. -/
theorem nonempty_hom_iff_unit_conjugate (p q : Point B) :
    Nonempty (object B p ⟶ object B q) ↔ ∃ u : Bˣ, u • p = q := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f.hom, f.map_val⟩
  · rintro ⟨u, hu⟩
    exact ⟨Functor.Elements.homMk u hu⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- The isotropy monoid at an idempotent is the multiplicative monoid of
units commuting with that idempotent. This is the action-category isotropy
equivalence specialized to the existing ring-theoretic centralizer theorem. -/
def endIsoIdempotentCentralizer (p : Point B) :
    End (object B p) ≃*
      (InfoGeometry.Core.IdempotentGraphGrassmannian.idempotentUnitCentralizer
        p).toSubmonoid := by
  have hstab : MulAction.stabilizerSubmonoid Bˣ p =
      (InfoGeometry.Core.IdempotentGraphGrassmannian.idempotentUnitCentralizer
        p).toSubmonoid := by
    ext u
    change u • p = p ↔
      (u : B) * (p : B) = (p : B) * (u : B)
    exact
      InfoGeometry.Core.IdempotentGraphGrassmannian.unitConjugateIdempotent_eq_self_iff_commute
        u p
  rw [← hstab]
  simpa [object] using
    (CategoryTheory.ActionCategory.stabilizerIsoEnd
      (M := Bˣ) (X := Point B) p).symm

end InfoGeometry.Categorical.IdempotentGrassmannianActionGroupoid

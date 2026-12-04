/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.Algebra.Star.Unitary
import InfoGeometry.Categorical.IdempotentGrassmannianActionGroupoid
import InfoGeometry.Algebraic.CoadjointActionGroupoid

/-!
# The unitary action groupoid of star projections

The algebraic idempotent groupoid uses all ring units.  The orthogonal
projection locus instead carries the conjugation action of Mathlib's unitary
group.  This file formalizes that distinct action and its isotropy condition;
it makes no topological or homogeneous-manifold claim.
-/

namespace InfoGeometry.Categorical.StarProjectionUnitaryActionGroupoid

open CategoryTheory

variable (B : Type*) [Ring B] [StarRing B]

/-- Points in the orthogonal Grassmannian, using Mathlib's star-projection
predicate rather than an ad hoc idempotent condition. -/
abbrev Point := {p : B // IsStarProjection p}

/-- Unitary conjugation preserves the star-projection locus. -/
def conjugate (u : unitary B) (p : Point B) : Point B :=
  ⟨(u : B) * (p : B) * star (u : B), by
    constructor
    · change ((u : B) * (p : B) * star (u : B)) *
        ((u : B) * (p : B) * star (u : B)) = _
      calc
        ((u : B) * (p : B) * star (u : B)) *
            ((u : B) * (p : B) * star (u : B)) =
            (u : B) * (p : B) * (star (u : B) * (u : B)) *
              (p : B) * star (u : B) := by noncomm_ring
        _ = (u : B) * (p : B) * 1 * (p : B) * star (u : B) := by
          rw [Unitary.coe_star_mul_self]
        _ = (u : B) * (p : B) * star (u : B) := by
          simp only [mul_one]
          calc
            (u : B) * (p : B) * (p : B) * star (u : B) =
                (u : B) * ((p : B) * (p : B)) * star (u : B) := by noncomm_ring
            _ = (u : B) * (p : B) * star (u : B) := by
              rw [p.2.isIdempotentElem.eq]
    · change star ((u : B) * (p : B) * star (u : B)) = _
      rw [star_mul, star_mul, star_star, p.2.isSelfAdjoint]
      noncomm_ring⟩

private instance projectionConjugationMulAction : MulAction (unitary B) (Point B) where
  smul := conjugate B
  one_smul p := by
    apply Subtype.ext
    change (1 : B) * (p : B) * star (1 : B) = (p : B)
    simp
  mul_smul u v p := by
    apply Subtype.ext
    change ((u * v : unitary B) : B) * (p : B) *
      star (((u * v : unitary B) : B)) =
      (u : B) * ((v : B) * (p : B) * star (v : B)) * star (u : B)
    simp only [Submonoid.coe_mul, star_mul]
    noncomm_ring

/-- The action groupoid of unitary conjugations on orthogonal projections. -/
abbrev ActionGroupoid := CategoryTheory.ActionCategory (unitary B) (Point B)

/-- The groupoid object associated to a star projection. -/
abbrev object (p : Point B) : ActionGroupoid B := p

/-- The arrow induced by conjugating a projection by a unitary. -/
def arrow (u : unitary B) (p : Point B) :
    object B p ⟶ object B (u • p) :=
  Functor.Elements.homMk u rfl

@[simp] theorem arrow_label (u : unitary B) (p : Point B) :
    (arrow B u p).hom = u := rfl

/-- Two projection objects are isomorphic exactly when a unitary conjugates
one to the other. -/
theorem nonempty_hom_iff_unitary_conjugate (p q : Point B) :
    Nonempty (object B p ⟶ object B q) ↔ ∃ u : unitary B, u • p = q := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f.hom, f.map_val⟩
  · rintro ⟨u, hu⟩
    exact ⟨Functor.Elements.homMk u hu⟩

/-- A unitary fixes a star projection under conjugation exactly when it
commutes with it in the ambient noncommutative ring. -/
theorem unitary_stabilizer_iff_commutes (u : unitary B) (p : Point B) :
    u • p = p ↔ (u : B) * (p : B) = (p : B) * (u : B) := by
  change conjugate B u p = p ↔ _
  rw [Subtype.ext_iff]
  change (u : B) * (p : B) * star (u : B) = (p : B) ↔ _
  constructor
  · intro h
    have hunit : star (u : B) * (u : B) = 1 := Unitary.coe_star_mul_self u
    calc
      (u : B) * (p : B) = (u : B) * (p : B) * (star (u : B) * (u : B)) := by
        rw [hunit, mul_one]
      _ = ((u : B) * (p : B) * star (u : B)) * (u : B) := by noncomm_ring
      _ = (p : B) * (u : B) := by rw [h]
  · intro h
    have hunit : (u : B) * star (u : B) = 1 := Unitary.coe_mul_star_self u
    calc
      (u : B) * (p : B) * star (u : B) = (p : B) * (u : B) * star (u : B) := by
        rw [h]
      _ = (p : B) := by rw [mul_assoc, hunit, mul_one]

/-- Forgetting self-adjointness sends an orthogonal projection to the
repository's algebraic idempotent point. -/
def forgetProjection (p : Point B) :
    InfoGeometry.Categorical.IdempotentGrassmannianActionGroupoid.Point B :=
  ⟨p.1, p.2.isIdempotentElem⟩

/-- This forgetful map intertwines unitary conjugation with the restriction
of the full unit-group conjugation action along `unitary.toUnits`. -/
theorem forgetProjection_equivariant (u : unitary B) (p : Point B) :
    forgetProjection B (u • p) =
      Unitary.toUnits u • forgetProjection B p := by
  apply Subtype.ext
  change (u : B) * (p : B) * star (u : B) =
    ((Unitary.toUnits u : Bˣ) : B) * (p : B) *
      (↑((Unitary.toUnits u)⁻¹) : B)
  simp [Unitary.toUnits, ← Unitary.star_eq_inv u]

/-- The unitary projection action groupoid maps functorially into the
idempotent action groupoid. The functor is induced by the actual group
homomorphism `unitary.toUnits` and the forgetful map above. -/
def projectionToIdempotentFunctor :
    ActionGroupoid B ⥤
      InfoGeometry.Categorical.IdempotentGrassmannianActionGroupoid.ActionGroupoid B :=
  InfoGeometry.Algebraic.CoadjointActionGroupoid.actionFunctor
    (Unitary.toUnits : unitary B →* Bˣ) (forgetProjection B)
    (forgetProjection_equivariant B)

@[simp] theorem projectionToIdempotentFunctor_map_hom
    {p q : ActionGroupoid B} (f : p ⟶ q) :
    (projectionToIdempotentFunctor B).map f =
      Functor.Elements.homMk (Unitary.toUnits f.hom)
        ((forgetProjection_equivariant B f.hom p.back).symm.trans
          (congrArg (forgetProjection B) f.map_val)) := rfl

/-- The comparison functor retains all unitary arrows: the group embedding
`unitary.toUnits` is injective, so distinct projection-groupoid morphisms do
not become equal after forgetting self-adjointness. -/
instance projectionToIdempotentFunctorFaithful :
    Functor.Faithful (projectionToIdempotentFunctor B) where
  map_injective := by
    intro X Y f g h
    apply Functor.Elements.hom_ext
    exact Unitary.toUnits_injective (congrArg (fun a => a.hom) h)

/-- A nonunitary unit in the algebraic stabilizer cannot come from the
unitary projection groupoid.  Consequently, whenever such a stabilizer
element exists, the faithful comparison functor is not full. -/
theorem projectionToIdempotentFunctor_not_full_of_nonunitary_stabilizer
    (p : Point B) (g : Bˣ)
    (hcomm : (g : B) * (p : B) = (p : B) * (g : B))
    (hnotUnitary : star (g : B) * (g : B) ≠ 1) :
    ¬ Functor.Full (projectionToIdempotentFunctor B) := by
  intro hfull
  let F := projectionToIdempotentFunctor B
  let x := object B p
  let q := forgetProjection B p
  have hgfix : g • q = q := by
    change (g : B) * (p : B) = (p : B) * (g : B) at hcomm
    exact (InfoGeometry.Core.IdempotentGraphGrassmannian.unitConjugateIdempotent_eq_self_iff_commute
      g q).2 hcomm
  let f : F.obj x ⟶ F.obj x := by
    change InfoGeometry.Categorical.IdempotentGrassmannianActionGroupoid.object B q ⟶
      InfoGeometry.Categorical.IdempotentGrassmannianActionGroupoid.object B q
    exact Functor.Elements.homMk g hgfix
  obtain ⟨f', hf'⟩ := hfull.map_surjective f
  have hlabel : Unitary.toUnits f'.hom = g := by
    have h := congrArg (fun a => a.hom) hf'
    change (Unitary.toUnits f'.hom : Bˣ) = g
    exact h
  have hunit : star ((Unitary.toUnits f'.hom : Bˣ) : B) *
      ((Unitary.toUnits f'.hom : Bˣ) : B) = 1 := by
    exact Unitary.coe_star_mul_self f'.hom
  apply hnotUnitary
  rw [← hlabel]
  exact hunit

end InfoGeometry.Categorical.StarProjectionUnitaryActionGroupoid

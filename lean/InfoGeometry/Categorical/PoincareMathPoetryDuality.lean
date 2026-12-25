/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Relation

@[expose] public section

set_option autoImplicit false

/-!
# Corrected Poincaré Duality: Mathematics vs. Poetry

This module repairs the broken `CategoryTheory` Poincaré duality snippet and
establishes a universe-polymorphic, kernel-checked formalization of Henri
Poincaré's distinction between mathematics and poetry:

1. **Corrected `IsMath` and `MathClasses`**:
   Using `Mathlib.CategoryTheory.Iso` and `Mathlib.CategoryTheory.IsomorphismClasses`
   (never the nonexistent `Mathlib.CategoryTheory.Isomorphism`), `IsMath x y` is
   defined as `Nonempty (x ≅ y)`, proven equivalent to `∃ f : x ⟶ y, IsIso f`,
   shown to form an equivalence relation (`isMathSetoid`), quotiented into
   `MathClasses C : Type u`, and preserved by functors.

2. **Corrected `IsPoetry` and `PoetryQuotient`**:
   `IsPoetry rel` is the equivalence closure `Relation.EqvGen rel` of a synonym
   relation on `S`, yielding `PoetryQuotient S rel : Type u` with soundness and
   the quotient universal property.

3. **Repaired `PoincareStructure` and Concrete Non-Vacuous Witnesses**:
   Replaces the contradictory `math : things ≃ things` (an equivalence is
   injective, forcing skeletal collapse) with an isomorphism-invariant
   classification map `mathName : Things → Names` factoring through
   `MathClasses Things`, paired with a coherent poetic denotation relation
   `poetryRel : Names → Things → Prop`. Provides concrete non-vacuous
   instances on the indiscrete groupoid on `Fin 2` (and `Fin 3 → Fin 2` for
   `IsProperMathAbstraction`) together with a contrast theorem showing why
   `math : Things ≃ Things` forces skeletal collapse.
-/

universe u v v' w

namespace InfoGeometry.Categorical.PoincareMathPoetryDuality

open CategoryTheory hiding Quotient

section CorrectedIsMath

variable {C : Type u} [Category.{v} C]

/-- Mathematical sameness of objects in a category: existence of an isomorphism. -/
def IsMath {C : Type u} [Category.{v} C] (x y : C) : Prop :=
  Nonempty (x ≅ y)

/-- `IsMath` agrees definitionally with Mathlib's `CategoryTheory.IsIsomorphic`. -/
theorem is_math_eq_is_isomorphic (x y : C) :
    IsMath x y = IsIsomorphic x y :=
  rfl

/-- Reflexivity of `IsMath`. -/
theorem is_math_refl (x : C) : IsMath x x :=
  ⟨Iso.refl x⟩

/-- Symmetry of `IsMath`. -/
theorem is_math_symm {x y : C} (h : IsMath x y) : IsMath y x :=
  ⟨h.some.symm⟩

/-- Transitivity of `IsMath`. -/
theorem is_math_trans {x y z : C} (hxy : IsMath x y) (hyz : IsMath y z) :
    IsMath x z :=
  ⟨hxy.some.trans hyz.some⟩

/-- `IsMath` is an equivalence relation on the objects of `C`. -/
theorem is_math_equivalence (C : Type u) [Category.{v} C] :
    Equivalence (@IsMath C _) where
  refl := is_math_refl
  symm := is_math_symm
  trans := is_math_trans

/-- Setoid of isomorphic objects in a category `C`. -/
def isMathSetoid (C : Type u) [Category.{v} C] : Setoid C where
  r := IsMath
  iseqv := is_math_equivalence C

/-- Characterization of `IsMath` via an invertible morphism, without vacuous conjuncts. -/
theorem is_math_iff_exists_is_iso (x y : C) :
    IsMath x y ↔ ∃ f : x ⟶ y, IsIso f := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.hom, inferInstance⟩
  · rintro ⟨f, hf⟩
    exact ⟨@asIso C _ x y f hf⟩

/-- The type of isomorphism classes of objects in `C`. -/
def MathClasses (C : Type u) [Category.{v} C] : Type u :=
  _root_.Quotient (isMathSetoid C)

/-- Canonical projection from objects of `C` to their isomorphism classes. -/
def mathClassMk {C : Type u} [Category.{v} C] : C → MathClasses C :=
  _root_.Quotient.mk (isMathSetoid C)

/-- Two objects represent the same isomorphism class iff they satisfy `IsMath`. -/
theorem math_class_mk_eq_iff {x y : C} :
    mathClassMk x = mathClassMk y ↔ IsMath x y :=
  ⟨fun h => @_root_.Quotient.exact C (isMathSetoid C) x y h,
   fun h => @_root_.Quotient.sound C (isMathSetoid C) x y h⟩

/-- Any functor preserves `IsMath` (isomorphism of objects). -/
theorem functor_preserves_is_math {D : Type w} [Category.{v'} D]
    (F : C ⥤ D) {x y : C} (h : IsMath x y) :
    IsMath (F.obj x) (F.obj y) :=
  ⟨F.mapIso h.some⟩

/-- Induced map on isomorphism classes from a functor `F : C ⥤ D`. -/
def functorMathClassesMap {D : Type w} [Category.{v'} D]
    (F : C ⥤ D) : MathClasses C → MathClasses D :=
  _root_.Quotient.map F.obj (fun _ _ h => functor_preserves_is_math F h)

/-- Naturality of `functorMathClassesMap` with respect to `mathClassMk`. -/
theorem functor_math_classes_map_mk {D : Type w} [Category.{v'} D]
    (F : C ⥤ D) (x : C) :
    functorMathClassesMap F (mathClassMk x) = mathClassMk (F.obj x) :=
  rfl

end CorrectedIsMath

section CorrectedIsPoetry

/-- Poetic equivalence on names/expressions generated by a synonym relation `rel`. -/
def IsPoetry {S : Type u} (rel : S → S → Prop) (x y : S) : Prop :=
  Relation.EqvGen rel x y

/-- `IsPoetry rel` is an equivalence relation on `S`. -/
theorem is_poetry_equivalence {S : Type u} (rel : S → S → Prop) :
    Equivalence (IsPoetry rel) :=
  Relation.EqvGen.is_equivalence rel

/-- Setoid induced by the equivalence closure of `rel`. -/
def poetrySetoid {S : Type u} (rel : S → S → Prop) : Setoid S where
  r := IsPoetry rel
  iseqv := is_poetry_equivalence rel

/-- Quotient of `S` modulo poetic equivalence `IsPoetry rel`. -/
def PoetryQuotient (S : Type u) (rel : S → S → Prop) : Type u :=
  _root_.Quotient (poetrySetoid rel)

/-- Canonical projection from `S` into `PoetryQuotient S rel`. -/
def poetryQuotientMk {S : Type u} (rel : S → S → Prop) : S → PoetryQuotient S rel :=
  _root_.Quotient.mk (poetrySetoid rel)

/-- Directly related elements become equal in `PoetryQuotient`. -/
theorem poetry_quotient_mk_eq_of_rel {S : Type u} {rel : S → S → Prop} {x y : S}
    (h : rel x y) :
    poetryQuotientMk rel x = poetryQuotientMk rel y :=
  _root_.Quotient.sound (Relation.EqvGen.rel x y h)

/-- Universal lift out of `PoetryQuotient S rel` for maps constant on `rel`-edges. -/
def poetryQuotientLift {S : Type u} {rel : S → S → Prop} {α : Type w}
    (f : S → α) (hf : ∀ x y, rel x y → f x = f y) :
    PoetryQuotient S rel → α :=
  _root_.Quotient.lift f (fun _ _ h => by
    induction h with
    | rel a b hab => exact hf a b hab
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

/-- Universal factorization property of `poetryQuotientLift`. -/
theorem poetry_quotient_lift_comp {S : Type u} {rel : S → S → Prop} {α : Type w}
    (f : S → α) (hf : ∀ x y, rel x y → f x = f y) :
    poetryQuotientLift f hf ∘ poetryQuotientMk rel = f :=
  rfl

end CorrectedIsPoetry

section RepairedPoincareStructure

/-- Repaired Poincaré duality structure linking a category of `Things` and a
type of `Names`.

Unlike the broken `math : things ≃ things` (which enforces injectivity and
collapses isomorphic objects to equality), `mathName` is an isomorphism-invariant
classification `Things → Names` that may identify distinct isomorphic objects,
while `poetryRel` relates names to the things they denote coherently with
`mathName`. -/
structure PoincareStructure (Things : Type u) (Names : Type w) [Category.{v} Things] where
  /-- Mathematical naming/classification map: assigns a shared name to isomorphic things. -/
  mathName : Things → Names
  /-- Isomorphic objects receive the same mathematical name. -/
  math_iso_invariant : ∀ {x y : Things}, Nonempty (x ≅ y) → mathName x = mathName y
  /-- Poetic denotation relation: associates names to things they denote. -/
  poetryRel : Names → Things → Prop
  /-- Things sharing a poetic name fall under the same mathematical classification. -/
  poetry_coherent : ∀ {n : Names} {x y : Things},
    poetryRel n x → poetryRel n y → mathName x = mathName y

/-- A mathematical naming map is a proper abstraction when every name is used
(surjectivity) and distinct things share a name (non-injectivity). -/
def IsProperMathAbstraction {Things : Type u} {Names : Type w} [Category.{v} Things]
    (p : PoincareStructure Things Names) : Prop :=
  Function.Surjective p.mathName ∧ ¬ Function.Injective p.mathName

/-- Descent of `p.mathName` to the isomorphism-class quotient `MathClasses Things`. -/
def mathNameOnClasses {Things : Type u} {Names : Type w} [Category.{v} Things]
    (p : PoincareStructure Things Names) : MathClasses Things → Names :=
  _root_.Quotient.lift p.mathName (fun _ _ h => p.math_iso_invariant h)

/-- Factorization of `p.mathName` through the category's isomorphism classes. -/
theorem math_name_factors_through_math_classes {Things : Type u} {Names : Type w}
    [Category.{v} Things] (p : PoincareStructure Things Names) :
    mathNameOnClasses p ∘ mathClassMk = p.mathName :=
  rfl

/-- Transpose of a naming relation `Names → Things → Prop`. -/
def transposeNamingRel {Names : Type w} {Things : Type u}
    (R : Names → Things → Prop) : Things → Names → Prop :=
  fun t n => R n t

/-- A relation is poetic if two distinct names denote the same thing. -/
def IsPoeticRel {Names : Type w} {Things : Type u}
    (R : Names → Things → Prop) : Prop :=
  ∃ t : Things, ∃ n₁ n₂ : Names, n₁ ≠ n₂ ∧ R n₁ t ∧ R n₂ t

/-- A relation is mathematical if a single name applies to two distinct things. -/
def IsMathRel {Names : Type w} {Things : Type u}
    (R : Names → Things → Prop) : Prop :=
  ∃ n : Names, ∃ t₁ t₂ : Things, t₁ ≠ t₂ ∧ R n t₁ ∧ R n t₂

/-- Relational Poincaré duality: transposing a naming relation exchanges poetic
synonymity (different names for the same thing) and mathematical homonymity
(same name for different things). -/
theorem poincare_relational_duality {Names : Type w} {Things : Type u}
    (R : Names → Things → Prop) :
    (IsPoeticRel R ↔ IsMathRel (transposeNamingRel R)) ∧
    (IsMathRel R ↔ IsPoeticRel (transposeNamingRel R)) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- Applied to a `PoincareStructure`, transposing `p.poetryRel` swaps poetic
synonyms with mathematical collisions, and any mathematical collision in
`p.poetryRel` witnesses non-injectivity of `p.mathName`. -/
theorem poincare_structure_duality_and_collision {Things : Type u} {Names : Type w}
    [Category.{v} Things] (p : PoincareStructure Things Names) :
    (IsPoeticRel p.poetryRel ↔ IsMathRel (transposeNamingRel p.poetryRel)) ∧
    (IsMathRel p.poetryRel → ¬ Function.Injective p.mathName) := by
  refine ⟨Iff.rfl, ?_⟩
  rintro ⟨n, t₁, t₂, hne, h₁, h₂⟩ hinj
  exact hne (hinj (p.poetry_coherent h₁ h₂))

end RepairedPoincareStructure

section ConcreteInstancesAndContrast

/-- Finite indiscrete groupoid on `Fin 2`: every pair of objects has a unique morphism. -/
instance fin2IndiscreteCategory : Category.{0} (Fin 2) where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- `0` and `1` are distinct objects in `Fin 2`. -/
theorem fin2_zero_ne_one : (0 : Fin 2) ≠ 1 := by
  decide

/-- `0` and `1` are isomorphic in the indiscrete groupoid on `Fin 2`. -/
theorem fin2_zero_iso_one : IsMath (0 : Fin 2) 1 :=
  ⟨{ hom := PUnit.unit, inv := PUnit.unit }⟩

/-- Poetic synonym relation on `String` identifying `"morning_star"` and
`"evening_star"` as names of Venus (`0 : Fin 2`). -/
def venusSynonymRel (n₁ n₂ : String) : Prop :=
  (n₁ = "morning_star" ∧ n₂ = "evening_star") ∨
  (n₁ = "evening_star" ∧ n₂ = "morning_star")

/-- Concrete non-vacuous `PoincareStructure` on the indiscrete groupoid `Fin 2`
with `String` names: `mathName` collapses isomorphic `0 ≠ 1` to `"binary_object"`,
while `poetryRel` assigns `"morning_star"` and `"evening_star"` to `0`. -/
def fin2PoincareStructure : PoincareStructure (Fin 2) String where
  mathName _ := "binary_object"
  math_iso_invariant _ := rfl
  poetryRel n t := (n = "morning_star" ∨ n = "evening_star") ∧ t = 0
  poetry_coherent _ _ := rfl

/-- In `fin2PoincareStructure`, distinct isomorphic objects `0 ≠ 1` share the
same mathematical name. -/
theorem fin2_poincare_math_witness :
    (0 : Fin 2) ≠ 1 ∧
    IsMath (0 : Fin 2) 1 ∧
    fin2PoincareStructure.mathName 0 = fin2PoincareStructure.mathName 1 ∧
    ¬ Function.Injective fin2PoincareStructure.mathName := by
  refine ⟨fin2_zero_ne_one, fin2_zero_iso_one, rfl, ?_⟩
  intro hinj
  exact fin2_zero_ne_one (hinj rfl)

/-- In `fin2PoincareStructure`, `"morning_star"` and `"evening_star"` are distinct
poetic synonyms for the same object `0`, and become equal in `PoetryQuotient`. -/
theorem fin2_poincare_poetry_witness :
    IsPoeticRel fin2PoincareStructure.poetryRel ∧
    poetryQuotientMk venusSynonymRel "morning_star" =
      poetryQuotientMk venusSynonymRel "evening_star" := by
  refine ⟨⟨0, "morning_star", "evening_star", by decide, ?_, ?_⟩, ?_⟩
  · exact ⟨Or.inl rfl, rfl⟩
  · exact ⟨Or.inr rfl, rfl⟩
  · exact poetry_quotient_mk_eq_of_rel (Or.inl ⟨rfl, rfl⟩)

/-- Finite 3-object type where `venusMorning ≅ venusEvening` and `mars` is isolated. -/
inductive ThreeThing : Type
  | venusMorning
  | venusEvening
  | mars
  deriving DecidableEq

/-- Category structure on `ThreeThing` with `venusMorning ≅ venusEvening` and `mars` isolated. -/
instance threeThingCategory : Category.{0} ThreeThing where
  Hom x y := PLift (x = y ∨ (x = .venusMorning ∧ y = .venusEvening) ∨
    (x = .venusEvening ∧ y = .venusMorning))
  id x := PLift.up (Or.inl rfl)
  comp {x y z} f g := PLift.up (by
    rcases f.down with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact g.down
    · rcases g.down with rfl | ⟨h, _⟩ | ⟨_, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · cases h
      · exact Or.inl rfl
    · rcases g.down with rfl | ⟨_, rfl⟩ | ⟨h, _⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl rfl
      · cases h)

/-- Two-element name type distinguishing `"venus"` and `"mars"`. -/
inductive TwoLabel : Type
  | venus
  | mars
  deriving DecidableEq

/-- Concrete `PoincareStructure` witnessing `IsProperMathAbstraction`
(both surjective and non-injective `mathName`) together with poetic synonyms
in `TwoLabel`. -/
def threeThingPoincareStructure : PoincareStructure ThreeThing TwoLabel where
  mathName
    | .venusMorning => TwoLabel.venus
    | .venusEvening => TwoLabel.venus
    | .mars => TwoLabel.mars
  math_iso_invariant := by
    intro x y ⟨e⟩
    rcases e.hom.down with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  poetryRel _ t := t = ThreeThing.venusMorning
  poetry_coherent := by
    intro _ _ _ hx hy
    rw [hx, hy]

/-- `threeThingPoincareStructure` satisfies both `IsProperMathAbstraction` and
`IsPoeticRel` simultaneously. -/
theorem three_thing_poincare_proper_abstraction_and_poetry :
    IsProperMathAbstraction threeThingPoincareStructure ∧
    IsPoeticRel threeThingPoincareStructure.poetryRel := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro n
    cases n with
    | venus => exact ⟨ThreeThing.venusMorning, rfl⟩
    | mars => exact ⟨ThreeThing.mars, rfl⟩
  · intro hinj
    have h01 : ThreeThing.venusMorning = ThreeThing.venusEvening := hinj rfl
    cases h01
  · refine ⟨ThreeThing.venusMorning, TwoLabel.venus, TwoLabel.mars, by decide, rfl, rfl⟩

/-- Contrast theorem: requiring `math : Things ≃ Things` to be isomorphism-invariant
(as in the broken snippet) forces skeletal collapse, so every pair of isomorphic
objects must be strictly equal. -/
theorem equiv_math_forces_skeletal_collapse {Things : Type u} [Category.{v} Things]
    (math : Things ≃ Things)
    (h_iso : ∀ {x y : Things}, Nonempty (x ≅ y) → math x = math y) :
    ∀ x y : Things, Nonempty (x ≅ y) → x = y := by
  intro x y hxy
  exact math.injective (h_iso hxy)

/-- Concrete refutation of the broken `math : Things ≃ Things` design on `Fin 2`:
no equivalence `Fin 2 ≃ Fin 2` can be invariant under isomorphism in the
indiscrete groupoid on `Fin 2`. -/
theorem no_iso_invariant_equiv_on_fin2 :
    ¬ ∃ math : Fin 2 ≃ Fin 2,
      ∀ {x y : Fin 2}, Nonempty (x ≅ y) → math x = math y := by
  rintro ⟨math, h_iso⟩
  exact fin2_zero_ne_one
    (equiv_math_forces_skeletal_collapse math h_iso 0 1 fin2_zero_iso_one)

end ConcreteInstancesAndContrast

end InfoGeometry.Categorical.PoincareMathPoetryDuality

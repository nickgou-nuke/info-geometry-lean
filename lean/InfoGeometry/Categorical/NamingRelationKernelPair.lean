/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Setoid.Basic

set_option autoImplicit false

/-!
# Naming relations, fibers, quotients, and kernel pairs

This file gives precise set-theoretic and `Type`-categorical meanings to two
informal descriptions of naming. Transposing a relation exchanges the two
collision conditions. For a function, a poetic collision is exactly a
nontrivial fiber, while a mathematical collision is exactly failure of
injectivity. A surjective mathematical map is an epimorphism in `Type` and
strictly contracts finite cardinality.

The quotient by the kernel of a function and the kernel-pair pullback are the
standard first-isomorphism and pullback constructions. These statements do
not assert topological Poincare duality. The generic sigma-fiber equivalence in
Mathlib is set-theoretic and does not define a fiber bundle.
-/

universe u v

namespace InfoGeometry.Categorical.NamingRelationKernelPair

open CategoryTheory CategoryTheory.Limits

section Relational

variable {Names : Type u} {Things : Type v}

/-- A binary naming relation, with names as the first coordinate. -/
abbrev NamingRelation (Names : Type u) (Things : Type v) :=
  Names → Things → Prop

/-- The transpose relation, with the two carrier types exchanged. -/
def transposeRelation (R : NamingRelation Names Things) :
    NamingRelation Things Names :=
  fun t n => R n t

/-- A relation has a poetic collision if two distinct names relate to one thing. -/
def IsPoeticRelation (R : NamingRelation Names Things) : Prop :=
  ∃ t : Things, ∃ n₁ n₂ : Names, n₁ ≠ n₂ ∧ R n₁ t ∧ R n₂ t

/-- A relation has a mathematical collision if one name relates to two things. -/
def IsMathematicalRelation (R : NamingRelation Names Things) : Prop :=
  ∃ n : Names, ∃ t₁ t₂ : Things, t₁ ≠ t₂ ∧ R n t₁ ∧ R n t₂

/-- Transposition exchanges the two explicitly defined collision predicates. -/
theorem poetic_iff_mathematical_transpose (R : NamingRelation Names Things) :
    IsPoeticRelation R ↔ IsMathematicalRelation (transposeRelation R) :=
  Iff.rfl

/-- Transposition exchanges the two explicitly defined collision predicates. -/
theorem mathematical_iff_poetic_transpose (R : NamingRelation Names Things) :
    IsMathematicalRelation R ↔ IsPoeticRelation (transposeRelation R) :=
  Iff.rfl

/-- Transposing twice returns the original relation. -/
theorem transpose_involutive (R : NamingRelation Names Things) :
    transposeRelation (transposeRelation R) = R :=
  rfl

end Relational

section FibersAndFunctions

variable {Names : Type u} {Things : Type v}

/-- A function has a poetic collision when distinct names have equal denotation. -/
def IsPoetic (denote : Names → Things) : Prop :=
  ∃ t : Things, ∃ n₁ n₂ : Names,
    n₁ ≠ n₂ ∧ denote n₁ = t ∧ denote n₂ = t

/-- The fiber over `t` of a denotation function. -/
def PoeticFiber (denote : Names → Things) (t : Things) :=
  {n : Names // denote n = t}

/-- A poetic collision gives two distinct elements in one fiber. -/
theorem poetic_fiber_nontrivial (denote : Names → Things) (h : IsPoetic denote) :
    ∃ t : Things, ∃ n₁ n₂ : PoeticFiber denote t, n₁ ≠ n₂ := by
  obtain ⟨t, n₁, n₂, hne, h₁, h₂⟩ := h
  refine ⟨t, ⟨n₁, h₁⟩, ⟨n₂, h₂⟩, ?_⟩
  intro heq
  exact hne (congrArg Subtype.val heq)

/-- A fiber with two distinct names gives a poetic collision. -/
theorem poetic_of_fiber_nontrivial (denote : Names → Things)
    (h : ∃ t : Things, ∃ n₁ n₂ : PoeticFiber denote t, n₁ ≠ n₂) :
    IsPoetic denote := by
  obtain ⟨t, n₁, n₂, hne⟩ := h
  refine ⟨t, n₁.val, n₂.val, ?_, n₁.property, n₂.property⟩
  intro hval
  exact hne (Subtype.ext hval)

/-- Exact equivalence between poetic collisions and nontrivial fibers. -/
theorem isPoetic_iff_nontrivial_fiber (denote : Names → Things) :
    IsPoetic denote ↔
      ∃ t : Things, ∃ n₁ n₂ : PoeticFiber denote t, n₁ ≠ n₂ := by
  constructor
  · exact poetic_fiber_nontrivial denote
  · rintro ⟨t, n₁, n₂, hne⟩
    exact poetic_of_fiber_nontrivial denote ⟨t, n₁, n₂, hne⟩

/-- A mathematical collision is one name shared by two distinct things. -/
def IsMathematical {Things : Type u} {Names : Type v}
    (nameOf : Things → Names) : Prop :=
  ∃ n : Names, ∃ t₁ t₂ : Things,
    t₁ ≠ t₂ ∧ nameOf t₁ = n ∧ nameOf t₂ = n

/-- A surjective, noninjective function is the precise functional abstraction model. -/
def IsMathAbstraction {Things : Type u} {Names : Type v}
    (nameOf : Things → Names) : Prop :=
  Function.Surjective nameOf ∧ ¬ Function.Injective nameOf

/-- A mathematical collision is equivalent to failure of injectivity. -/
theorem mathematical_iff_not_injective {Things : Type u} {Names : Type v}
    (nameOf : Things → Names) :
    IsMathematical nameOf ↔ ¬ Function.Injective nameOf := by
  constructor
  · rintro ⟨n, t₁, t₂, hne, h₁, h₂⟩ hinj
    exact hne (hinj (h₁.trans h₂.symm))
  · intro hnot
    classical
    by_contra h
    apply hnot
    intro t₁ t₂ hEq
    by_contra hne
    exact h ⟨nameOf t₁, t₁, t₂, hne, rfl, hEq.symm⟩

/-- The collision-based and surjective/noninjective formulations of mathematical
abstraction agree. -/
theorem math_abstraction_iff_surjective_and_collision
    {Things : Type u} {Names : Type v} (nameOf : Things → Names) :
    IsMathAbstraction nameOf ↔
      Function.Surjective nameOf ∧ IsMathematical nameOf := by
  change Function.Surjective nameOf ∧ ¬ Function.Injective nameOf ↔
    Function.Surjective nameOf ∧ IsMathematical nameOf
  rw [← mathematical_iff_not_injective nameOf]

end FibersAndFunctions

section TypeCategory

variable {X Y : Type u}

/-- In `Type`, a surjective map is epi and a noninjective map is not mono. -/
theorem math_abstraction_iff_epi_not_mono (f : X → Y) :
    IsMathAbstraction f ↔
      Epi (TypeCat.ofHom f) ∧ ¬ Mono (TypeCat.ofHom f) := by
  rw [IsMathAbstraction, CategoryTheory.ofHom_epi_iff_surjective,
    CategoryTheory.ofHom_mono_iff_injective]

/-- The quotient projection is injective exactly when the original map is.
The quotient equivalence with `Set.range f` is already provided by
`Setoid.quotientKerEquivRange`. -/
theorem kernel_quotient_projection_injective_iff (f : X → Y) :
    Function.Injective (Quotient.mk (Setoid.ker f)) ↔ Function.Injective f := by
  constructor
  · intro hq x y hxy
    exact hq (Quotient.sound hxy)
  · intro hf x y hxy
    exact hf (Quotient.exact hxy)

/-- A finite surjective map with a collision strictly decreases cardinality. -/
theorem math_abstraction_cardinality_decrease [Fintype X] [Fintype Y]
    (f : X → Y) (h : IsMathAbstraction f) :
    Fintype.card Y < Fintype.card X :=
  Fintype.card_lt_of_surjective_not_injective f h.1 h.2

end TypeCategory

section KernelPair

variable {A B : Type u}

/-- The set-theoretic kernel pair of `f`, equipped with its equality proof. -/
def KernelPairObj (f : A → B) : Type u :=
  {p : A × A // f p.1 = f p.2}

/-- First projection of the kernel pair in the category `Type`. -/
def kpFst (f : A → B) : KernelPairObj f ⟶ A :=
  TypeCat.ofHom fun p => p.1.1

/-- Second projection of the kernel pair in the category `Type`. -/
def kpSnd (f : A → B) : KernelPairObj f ⟶ A :=
  TypeCat.ofHom fun p => p.1.2

/-- The two composites to the codomain agree. -/
theorem kp_commutes (f : A → B) :
    CommSq (kpFst f) (kpSnd f) (TypeCat.ofHom f) (TypeCat.ofHom f) := by
  refine ⟨?_⟩
  apply ConcreteCategory.hom_ext
  intro p
  exact p.2

/-- The displayed kernel pair square is a pullback in `Type`. -/
theorem kp_isPullback (f : A → B) :
    IsPullback (kpFst f) (kpSnd f) (TypeCat.ofHom f) (TypeCat.ofHom f) := by
  refine IsPullback.of_isLimit' (kp_commutes f) ?_
  refine PullbackCone.IsLimit.mk (kp_commutes f).w
    (fun s => TypeCat.ofHom fun z =>
      ⟨(s.fst z, s.snd z), ConcreteCategory.congr_hom s.condition z⟩)
    (fun s => by
      apply ConcreteCategory.hom_ext
      intro z
      rfl)
    (fun s => by
      apply ConcreteCategory.hom_ext
      intro z
      rfl)
    (fun s m h₁ h₂ => by
      apply ConcreteCategory.hom_ext
      intro z
      apply Subtype.ext
      apply Prod.ext
      · exact ConcreteCategory.congr_hom h₁ z
      · exact ConcreteCategory.congr_hom h₂ z)

/-- The kernel-pair projections agree exactly when `f` is injective. -/
theorem kp_projections_eq_iff_injective (f : A → B) :
    kpFst f = kpSnd f ↔ Function.Injective f := by
  constructor
  · intro h a₁ a₂ ha
    have hp := ConcreteCategory.congr_hom h ⟨(a₁, a₂), ha⟩
    exact hp
  · intro hinj
    apply ConcreteCategory.hom_ext
    intro p
    exact hinj p.2

/-- The kernel-pair projections are distinct exactly when `f` is not mono. -/
theorem kp_projections_ne_iff_not_mono (f : A → B) :
    kpFst f ≠ kpSnd f ↔ ¬ Mono (TypeCat.ofHom f) := by
  rw [CategoryTheory.mono_iff_injective]
  exact not_congr (kp_projections_eq_iff_injective f)

/-- A poetic collision is a non-diagonal point of the kernel pair. -/
theorem poetic_iff_kernel_pair_non_diagonal {Names Things : Type u}
    (denote : Names → Things) :
    IsPoetic denote ↔
      ∃ p : KernelPairObj denote, kpFst denote p ≠ kpSnd denote p := by
  constructor
  · rintro ⟨t, n₁, n₂, hne, h₁, h₂⟩
    refine ⟨⟨(n₁, n₂), h₁.trans h₂.symm⟩, ?_⟩
    intro heq
    exact hne heq
  · rintro ⟨⟨⟨n₁, n₂⟩, hden⟩, hne⟩
    exact ⟨denote n₁, n₁, n₂, hne, rfl, hden.symm⟩

end KernelPair

end InfoGeometry.Categorical.NamingRelationKernelPair

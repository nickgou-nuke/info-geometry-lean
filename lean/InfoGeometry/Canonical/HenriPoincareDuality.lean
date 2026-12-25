/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Order.Setoid.Basic
import Mathlib.Logic.Equiv.Basic

set_option autoImplicit false

universe u v w

namespace HenriPoincare

-- ============================================================================
-- Section 1: Relational Formalization & Exact Poincaré Duality
-- ============================================================================

section RelationalDuality

variable {Names : Type u} {Things : Type v}

/-- A naming relation between Names and Things. -/
def NamingRelation (Names : Type u) (Things : Type v) := Names → Things → Prop

/-- The dual (transposed) relation obtained by reversing direction. -/
def transposeRelation (R : NamingRelation Names Things) : NamingRelation Things Names :=
  fun t n => R n t

/-- "Poetry is the art of giving different names to the same thing."
    There exists a single thing associated with at least two distinct names. -/
def IsPoeticRelation (R : NamingRelation Names Things) : Prop :=
  ∃ t : Things, ∃ n₁ n₂ : Names, n₁ ≠ n₂ ∧ R n₁ t ∧ R n₂ t

/-- "Mathematics is the art of giving the same name to different things."
    There exists a single name associated with at least two distinct things. -/
def IsMathematicalRelation (R : NamingRelation Names Things) : Prop :=
  ∃ n : Names, ∃ t₁ t₂ : Things, t₁ ≠ t₂ ∧ R n t₁ ∧ R n t₂

/-- Exact Poincaré Duality: Transposing a poetic naming relation yields a mathematical naming relation. -/
theorem poincare_duality_poetry_to_math (R : NamingRelation Names Things) :
    IsPoeticRelation R ↔ IsMathematicalRelation (transposeRelation R) := by
  constructor
  · rintro ⟨t, n₁, n₂, hne, hr1, hr2⟩
    exact ⟨t, n₁, n₂, hne, hr1, hr2⟩
  · rintro ⟨t, n₁, n₂, hne, hr1, hr2⟩
    exact ⟨t, n₁, n₂, hne, hr1, hr2⟩

/-- Exact Poincaré Duality: Transposing a mathematical naming relation yields a poetic naming relation. -/
theorem poincare_duality_math_to_poetry (R : NamingRelation Names Things) :
    IsMathematicalRelation R ↔ IsPoeticRelation (transposeRelation R) := by
  constructor
  · rintro ⟨n, t₁, t₂, hne, hr1, hr2⟩
    exact ⟨n, t₁, t₂, hne, hr1, hr2⟩
  · rintro ⟨n, t₁, t₂, hne, hr1, hr2⟩
    exact ⟨n, t₁, t₂, hne, hr1, hr2⟩

/-- Transposition is an involutive operation on naming relations. -/
theorem transpose_involutive (R : NamingRelation Names Things) :
    transposeRelation (transposeRelation R) = R := by
  rfl

end RelationalDuality

-- ============================================================================
-- Section 2: Functional Poetry, Fibers & Quotient Bundle Factorization
-- ============================================================================

section PoetryStructure

variable {Names : Type u} {Things : Type v}

/-- A deterministic poetic assignment: every name denotes a unique thing. -/
def IsPoetic (denote : Names → Things) : Prop :=
  ∃ t : Things, ∃ n₁ n₂ : Names, n₁ ≠ n₂ ∧ denote n₁ = t ∧ denote n₂ = t

/-- The fiber of a thing under the denotation map. -/
def PoeticFiber (denote : Names → Things) (t : Things) : Type u :=
  { n : Names // denote n = t }

/-- Non-triviality of the poetic fiber: witnessed by two distinct points in the subtype. -/
theorem poetic_fiber_nontrivial (denote : Names → Things) (h : IsPoetic denote) :
    ∃ t : Things, ∃ n₁ n₂ : PoeticFiber denote t, n₁ ≠ n₂ := by
  obtain ⟨t, n₁, n₂, hne, h1, h2⟩ := h
  refine ⟨t, ⟨n₁, h1⟩, ⟨n₂, h2⟩, ?_⟩
  intro heq
  injection heq with hval
  exact hne hval

/-- Equivalence relation on Names identifying names that denote the same thing. -/
def denotationSetoid (denote : Names → Things) : Setoid Names where
  r n₁ n₂ := denote n₁ = denote n₂
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun h1 h2 => h1.trans h2
  }

/-- The quotient space of Names modulo denotational equivalence. -/
def PoeticQuotient (denote : Names → Things) : Type u :=
  Quotient (denotationSetoid denote)

/-- Canonical projection from names to their equivalence class. -/
def canonicalProj (denote : Names → Things) : Names → PoeticQuotient denote :=
  Quotient.mk (denotationSetoid denote)

/-- Canonical lift of denotation to the quotient space. -/
def denoteLift (denote : Names → Things) : PoeticQuotient denote → Things :=
  Quotient.lift denote (fun _ _ h => h)

/-- Factorization theorem: denotation factors through the canonical projection. -/
theorem denote_factorization (denote : Names → Things) :
    denoteLift denote ∘ canonicalProj denote = denote := by
  ext n
  rfl

/-- Invariant core: the induced map on the quotient is strictly injective. -/
theorem denoteLift_injective (denote : Names → Things) :
    Function.Injective (denoteLift denote) := by
  intro q₁ q₂ h
  induction q₁ using Quotient.ind
  induction q₂ using Quotient.ind
  exact Quotient.sound h

/-- Fiber bundle decomposition: Names is isomorphic to the sigma-type of its fibers over its image. -/
def namesEquivSigmaFibers (denote : Names → Things) :
    Names ≃ Σ (t : {t : Things // ∃ n : Names, denote n = t}), PoeticFiber denote t.val where
  toFun n := ⟨⟨denote n, ⟨n, rfl⟩⟩, ⟨n, rfl⟩⟩
  invFun p := p.2.val
  left_inv n := rfl
  right_inv := by
    rintro ⟨⟨t, ⟨n₀, rfl⟩⟩, ⟨n, hn⟩⟩
    dsimp
    rw [Sigma.ext_iff]
    refine ⟨Subtype.ext hn, ?_⟩
    unfold PoeticFiber
    exact (Subtype.heq_iff_coe_eq (fun x => by dsimp; rw [hn])).mpr rfl

end PoetryStructure

-- ============================================================================
-- Section 3: Functional Mathematics, Epimorphism & Cardinality Contraction
-- ============================================================================

section MathematicsStructure

variable {Things : Type u} {Names : Type v}

/-- A mathematical classification: different things are mapped to the same name. -/
def IsMathematical (nameOf : Things → Names) : Prop :=
  ∃ n : Names, ∃ t₁ t₂ : Things, t₁ ≠ t₂ ∧ nameOf t₁ = n ∧ nameOf t₂ = n

/-- Mathematics as an Epimorphism: a surjective naming map is right-cancellative in Type. -/
theorem math_is_epi (nameOf : Things → Names) (h_surj : Function.Surjective nameOf) :
    ∀ (Z : Type w) (g₁ g₂ : Names → Z), g₁ ∘ nameOf = g₂ ∘ nameOf → g₁ = g₂ := by
  intro Z g₁ g₂ hcomp
  ext n
  obtain ⟨t, rfl⟩ := h_surj n
  have h := congrFun hcomp t
  exact h

/-- Strict cardinality contraction: mathematical abstraction strictly reduces the number of entities. -/
theorem math_cardinality_decrease [Fintype Things] [Fintype Names]
    (nameOf : Things → Names)
    (h_surj : Function.Surjective nameOf)
    (h_math : IsMathematical nameOf) :
    Fintype.card Names < Fintype.card Things := by
  classical
  obtain ⟨_, t₁, t₂, hne, ht1, ht2⟩ := h_math
  have heq : nameOf t₁ = nameOf t₂ := ht1.trans ht2.symm
  have h_two_things : 2 ≤ Fintype.card Things := by
    have h_sub : {t₁, t₂} ⊆ (Finset.univ : Finset Things) := fun x _ => Finset.mem_univ x
    have h_card_pair : ({t₁, t₂} : Finset Things).card = 2 := Finset.card_pair hne
    rw [← h_card_pair]
    exact Finset.card_le_card h_sub
  have h_subset : (Finset.univ : Finset Names) ⊆ (Finset.univ.erase t₂).image nameOf := by
    intro m _
    obtain ⟨t, rfl⟩ := h_surj m
    by_cases ht : t = t₂
    · subst ht
      rw [← heq]
      exact Finset.mem_image_of_mem nameOf (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ t₁⟩)
    · exact Finset.mem_image_of_mem nameOf (Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩)
  have h_card_le : (Finset.univ : Finset Names).card ≤ ((Finset.univ.erase t₂).image nameOf).card :=
    Finset.card_le_card h_subset
  have h_image_le : ((Finset.univ.erase t₂).image nameOf).card ≤ (Finset.univ.erase t₂).card :=
    Finset.card_image_le
  have h_erase : (Finset.univ.erase t₂).card = Fintype.card Things - 1 :=
    Finset.card_erase_of_mem (Finset.mem_univ t₂)
  have h_bound : Fintype.card Names ≤ Fintype.card Things - 1 :=
    h_card_le.trans (h_image_le.trans (le_of_eq h_erase))
  omega

end MathematicsStructure

-- ============================================================================
-- Section 4: Categorical Kernel Pair Construction & Duality Characterization
-- ============================================================================

section KernelPairDuality

variable {A : Type u} {B : Type v}

/-- The explicit pullback object representing the categorical Kernel Pair of a morphism `f : A → B`. -/
def KernelPairObj (f : A → B) : Type u :=
  { p : A × A // f p.1 = f p.2 }

/-- First canonical projection morphism of the kernel pair. -/
def kpFst (f : A → B) (p : KernelPairObj f) : A :=
  p.val.1

/-- Second canonical projection morphism of the kernel pair. -/
def kpSnd (f : A → B) (p : KernelPairObj f) : A :=
  p.val.2

/-- Commutativity of the kernel pair square: `f ∘ fst = f ∘ snd`. -/
theorem kp_commutes (f : A → B) (p : KernelPairObj f) :
    f (kpFst f p) = f (kpSnd f p) :=
  p.property

/-- Universal property of the kernel pair pullback: existence of unique mediating morphism. -/
def kpLift (f : A → B) {Z : Type w} (g₁ g₂ : Z → A) (h : ∀ z : Z, f (g₁ z) = f (g₂ z)) :
    Z → KernelPairObj f :=
  fun z => ⟨(g₁ z, g₂ z), h z⟩

theorem kpLift_fst (f : A → B) {Z : Type w} (g₁ g₂ : Z → A) (h : ∀ z : Z, f (g₁ z) = f (g₂ z)) :
    kpFst f ∘ kpLift f g₁ g₂ h = g₁ :=
  rfl

theorem kpLift_snd (f : A → B) {Z : Type w} (g₁ g₂ : Z → A) (h : ∀ z : Z, f (g₁ z) = f (g₂ z)) :
    kpSnd f ∘ kpLift f g₁ g₂ h = g₂ :=
  rfl

theorem kpLift_unique (f : A → B) {Z : Type w} (g₁ g₂ : Z → A) (h : ∀ z : Z, f (g₁ z) = f (g₂ z))
    (u : Z → KernelPairObj f)
    (hu1 : kpFst f ∘ u = g₁) (hu2 : kpSnd f ∘ u = g₂) :
    u = kpLift f g₁ g₂ h := by
  ext z
  apply Subtype.ext
  apply Prod.ext
  · exact congrFun hu1 z
  · exact congrFun hu2 z

/-- Exact characterization of injectivity: `f` is injective iff the kernel pair projections coincide. -/
theorem injective_iff_kp_projections_eq (f : A → B) :
    Function.Injective f ↔ ∀ p : KernelPairObj f, kpFst f p = kpSnd f p := by
  constructor
  · intro hinj p
    exact hinj p.property
  · intro heq a₁ a₂ h
    exact heq ⟨(a₁, a₂), h⟩

/-- Witness theorem: Failure of injectivity is constructively equivalent to a non-diagonal kernel pair element. -/
theorem not_injective_iff_kp_projections_ne (f : A → B) :
    (∃ a₁ a₂ : A, a₁ ≠ a₂ ∧ f a₁ = f a₂) ↔ ∃ p : KernelPairObj f, kpFst f p ≠ kpSnd f p := by
  constructor
  · rintro ⟨a₁, a₂, hne, heq⟩
    exact ⟨⟨(a₁, a₂), heq⟩, hne⟩
  · rintro ⟨p, hne⟩
    exact ⟨kpFst f p, kpSnd f p, hne, p.property⟩

/-- Categorical Poincaré Theorem:
    A naming model is poetic (resp. mathematical) if and only if its categorical kernel pair
    possesses distinct parallel projections. -/
theorem poincare_categorical_characterization {Names : Type u} {Things : Type v}
    (denote : Names → Things) (nameOf : Things → Names) :
    (IsPoetic denote ↔ ∃ p : KernelPairObj denote, kpFst denote p ≠ kpSnd denote p) ∧
    (IsMathematical nameOf ↔ ∃ p : KernelPairObj nameOf, kpFst nameOf p ≠ kpSnd nameOf p) := by
  constructor
  · constructor
    · rintro ⟨t, n₁, n₂, hne, h1, h2⟩
      have heq : denote n₁ = denote n₂ := h1.trans h2.symm
      exact ⟨⟨(n₁, n₂), heq⟩, hne⟩
    · rintro ⟨p, hne⟩
      exact ⟨denote (kpFst denote p), kpFst denote p, kpSnd denote p, hne, rfl, p.property.symm⟩
  · constructor
    · rintro ⟨n, t₁, t₂, hne, h1, h2⟩
      have heq : nameOf t₁ = nameOf t₂ := h1.trans h2.symm
      exact ⟨⟨(t₁, t₂), heq⟩, hne⟩
    · rintro ⟨p, hne⟩
      exact ⟨nameOf (kpFst nameOf p), kpFst nameOf p, kpSnd nameOf p, hne, rfl, p.property.symm⟩

end KernelPairDuality

end HenriPoincare

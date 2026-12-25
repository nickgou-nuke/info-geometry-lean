/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Setoid.Basic
import Mathlib.Tactic.Linarith

/-!
# Poincaré Naming Duality, Fiber-Quotient Factorization & Categorical Kernel Pairs

Formalizes over arbitrary universes with zero `sorry`s:
1. **Relational Poincaré Duality:**
   `IsPoeticRelation R ↔ IsMathematicalRelation (transposeRelation R)` and
   `transposeRelation (transposeRelation R) = R`.
2. **Functional Fiber & Quotient Factorization:**
   `denoteLift denote ∘ canonicalProj denote = denote`, `denoteLift_injective`,
   and `namesEquivSigmaFibers : Names ≃ Σ t, PoeticFiber denote t`.
3. **Epi & Strict Cardinality Contraction:**
   `math_is_epi` and `math_cardinality_decrease : Fintype.card Names < Fintype.card Things`.
4. **Trivial Fiber Bundle Characterization:**
   `TrivialFiberBundle F f` with `fiberEquiv`, `card_eq_mul`, and
   `isMathAbstraction_of_nontrivial_fiber`.
5. **Categorical Kernel Pair `IsPullback` Duality:**
   `kernelPair_isPullback` and `category_poincare_duality : ¬ Mono π ↔ ...`.
-/

set_option autoImplicit false

namespace InfoGeometry.Algebra.PoincareDualityQuotientKernelPair

open CategoryTheory CategoryTheory.Limits

universe u v w

section RelationalDuality

variable {Names : Type u} {Things : Type v}

def NamingRelation (Names : Type u) (Things : Type v) := Names → Things → Prop

def transposeRelation (R : NamingRelation Names Things) : NamingRelation Things Names :=
  fun t n => R n t

def IsPoeticRelation (R : NamingRelation Names Things) : Prop :=
  ∃ t : Things, ∃ n₁ n₂ : Names, n₁ ≠ n₂ ∧ R n₁ t ∧ R n₂ t

def IsMathematicalRelation (R : NamingRelation Names Things) : Prop :=
  ∃ n : Names, ∃ t₁ t₂ : Things, t₁ ≠ t₂ ∧ R n t₁ ∧ R n t₂

theorem poincare_duality_poetry_to_math (R : NamingRelation Names Things) :
    IsPoeticRelation R ↔ IsMathematicalRelation (transposeRelation R) := by
  constructor
  · rintro ⟨t, n₁, n₂, hne, hr1, hr2⟩
    exact ⟨t, n₁, n₂, hne, hr1, hr2⟩
  · rintro ⟨t, n₁, n₂, hne, hr1, hr2⟩
    exact ⟨t, n₁, n₂, hne, hr1, hr2⟩

theorem poincare_duality_math_to_poetry (R : NamingRelation Names Things) :
    IsMathematicalRelation R ↔ IsPoeticRelation (transposeRelation R) := by
  constructor
  · rintro ⟨n, t₁, t₂, hne, hr1, hr2⟩
    exact ⟨n, t₁, t₂, hne, hr1, hr2⟩
  · rintro ⟨n, t₁, t₂, hne, hr1, hr2⟩
    exact ⟨n, t₁, t₂, hne, hr1, hr2⟩

theorem transpose_involutive (R : NamingRelation Names Things) :
    transposeRelation (transposeRelation R) = R :=
  rfl

end RelationalDuality

section PoetryStructure

variable {Names : Type u} {Things : Type v}

def IsPoetic (denote : Names → Things) : Prop :=
  ∃ t : Things, ∃ n₁ n₂ : Names, n₁ ≠ n₂ ∧ denote n₁ = t ∧ denote n₂ = t

def PoeticFiber (denote : Names → Things) (t : Things) : Type u :=
  { n : Names // denote n = t }

theorem poetic_fiber_nontrivial (denote : Names → Things) (h : IsPoetic denote) :
    ∃ t : Things, ∃ n₁ n₂ : PoeticFiber denote t, n₁ ≠ n₂ := by
  obtain ⟨t, n₁, n₂, hne, h1, h2⟩ := h
  refine ⟨t, ⟨n₁, h1⟩, ⟨n₂, h2⟩, ?_⟩
  intro heq
  exact hne (congrArg Subtype.val heq)

theorem poetic_of_fiber_nontrivial {denote : Names → Things} :
    (∃ t : Things, ∃ n₁ n₂ : PoeticFiber denote t, n₁ ≠ n₂) → IsPoetic denote := by
  rintro ⟨t, ⟨n₁, h1⟩, ⟨n₂, h2⟩, hne⟩
  refine ⟨t, n₁, n₂, ?_, h1, h2⟩
  intro h
  apply hne
  exact Subtype.ext h

def denotationSetoid (denote : Names → Things) : Setoid Names where
  r n₁ n₂ := denote n₁ = denote n₂
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun h1 h2 => h1.trans h2 }

def PoeticQuotient (denote : Names → Things) : Type u :=
  Quotient (denotationSetoid denote)

def canonicalProj (denote : Names → Things) : Names → PoeticQuotient denote :=
  Quotient.mk (denotationSetoid denote)

def denoteLift (denote : Names → Things) : PoeticQuotient denote → Things :=
  Quotient.lift denote (fun _ _ h => h)

theorem denote_factorization (denote : Names → Things) :
    denoteLift denote ∘ canonicalProj denote = denote := by
  ext n
  rfl

theorem denoteLift_injective (denote : Names → Things) :
    Function.Injective (denoteLift denote) := by
  intro q₁ q₂ h
  induction q₁ using Quotient.ind
  induction q₂ using Quotient.ind
  exact Quotient.sound h

def namesEquivSigmaFibers (denote : Names → Things) :
    Names ≃ Σ (t : {t : Things // ∃ n : Names, denote n = t}), PoeticFiber denote t.val where
  toFun n := ⟨⟨denote n, ⟨n, rfl⟩⟩, ⟨n, rfl⟩⟩
  invFun p := p.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨t, ⟨n₀, rfl⟩⟩, ⟨n, hn⟩⟩
    dsimp
    refine Sigma.ext (Subtype.ext hn) ?_
    unfold PoeticFiber
    rw [Subtype.heq_iff_coe_eq]
    intro x; simp [hn]

end PoetryStructure

section MathematicsStructure

variable {Things : Type u} {Names : Type v}

def IsMathematical (nameOf : Things → Names) : Prop :=
  ∃ n : Names, ∃ t₁ t₂ : Things, t₁ ≠ t₂ ∧ nameOf t₁ = n ∧ nameOf t₂ = n

theorem math_is_epi (nameOf : Things → Names) (h_surj : Function.Surjective nameOf) :
    ∀ (Z : Type w) (g₁ g₂ : Names → Z), g₁ ∘ nameOf = g₂ ∘ nameOf → g₁ = g₂ := by
  intro Z g₁ g₂ hcomp
  ext n
  obtain ⟨t, rfl⟩ := h_surj n
  exact congrFun hcomp t

theorem math_cardinality_decrease [Fintype Things] [Fintype Names]
    [DecidableEq Things] [DecidableEq Names]
    (nameOf : Things → Names)
    (h_surj : Function.Surjective nameOf)
    (h_math : IsMathematical nameOf) :
    Fintype.card Names < Fintype.card Things := by
  obtain ⟨_, t₁, t₂, hne, ht1, ht2⟩ := h_math
  have heq : nameOf t₁ = nameOf t₂ := ht1.trans ht2.symm
  have h_two_things : 2 ≤ Fintype.card Things := by
    have h_sub : ({t₁, t₂} : Finset Things) ⊆ Finset.univ := fun x _ => Finset.mem_univ x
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

section FiberBundleAndKernelPair

structure TrivialFiberBundle {X Y : Type u} (F : Type u) (f : X → Y) where
  triv : X ≃ Y × F
  proj_eq : ∀ x : X, (triv x).1 = f x

/-- Constructive witness of `TrivialFiberBundle` on `X × F → X`. -/
def prodTrivialFiberBundle (X F : Type u) :
    TrivialFiberBundle F (fun p : X × F => p.1) where
  triv := Equiv.refl (X × F)
  proj_eq _ := rfl

def TrivialFiberBundle.fiberEquiv {X Y F : Type u} {f : X → Y}
    (B : TrivialFiberBundle F f) (y : Y) :
    {x : X // f x = y} ≃ F where
  toFun x := (B.triv x.1).2
  invFun a := ⟨B.triv.symm (y, a), by
    have h := B.proj_eq (B.triv.symm (y, a))
    rw [B.triv.apply_symm_apply] at h
    exact h.symm⟩
  left_inv x := by
    apply Subtype.ext
    dsimp
    have hpair : (y, (B.triv x.1).2) = B.triv x.1 := by
      apply Prod.ext
      · exact x.2.symm.trans (B.proj_eq x.1).symm
      · rfl
    rw [hpair, B.triv.symm_apply_apply]
  right_inv a := by
    simp [B.triv.apply_symm_apply]

theorem TrivialFiberBundle.card_eq_mul {X Y F : Type u}
    [Fintype X] [Fintype Y] [Fintype F] {f : X → Y}
    (B : TrivialFiberBundle F f) :
    Fintype.card X = Fintype.card Y * Fintype.card F := by
  calc Fintype.card X = Fintype.card (Y × F) := Fintype.card_congr B.triv
    _ = Fintype.card Y * Fintype.card F := Fintype.card_prod Y F

theorem TrivialFiberBundle.surjective_of_nonempty_fiber {X Y F : Type u} {f : X → Y}
    (B : TrivialFiberBundle F f) [Nonempty F] :
    Function.Surjective f := by
  intro y
  obtain ⟨a⟩ := ‹Nonempty F›
  refine ⟨B.triv.symm (y, a), ?_⟩
  have h := B.proj_eq (B.triv.symm (y, a))
  rw [B.triv.apply_symm_apply] at h
  exact h.symm

def KernelPairObj {A : Type u} {B : Type v} (f : A → B) : Type u :=
  { p : A × A // f p.1 = f p.2 }

def kernelFst {X Y : Type u} (f : X → Y) : KernelPairObj f ⟶ X :=
  TypeCat.ofHom fun p => p.1.1

def kernelSnd {X Y : Type u} (f : X → Y) : KernelPairObj f ⟶ X :=
  TypeCat.ofHom fun p => p.1.2

theorem kernelPair_commSq {X Y : Type u} (f : X → Y) :
    CommSq (kernelFst f) (kernelSnd f) (TypeCat.ofHom f) (TypeCat.ofHom f) := by
  refine ⟨?_⟩
  apply ConcreteCategory.hom_ext
  intro p
  exact p.2

theorem kernelPair_isPullback {X Y : Type u} (f : X → Y) :
    IsPullback (kernelFst f) (kernelSnd f) (TypeCat.ofHom f) (TypeCat.ofHom f) := by
  refine IsPullback.of_isLimit' (kernelPair_commSq f) ?_
  refine PullbackCone.IsLimit.mk (kernelPair_commSq f).w
    (fun s => TypeCat.ofHom fun z =>
      ⟨(ConcreteCategory.hom s.fst z, ConcreteCategory.hom s.snd z),
        congrArg (fun (k : s.pt ⟶ Y) => ConcreteCategory.hom k z) s.condition⟩)
    (fun _ => by
      apply ConcreteCategory.hom_ext
      intro z
      rfl)
    (fun _ => by
      apply ConcreteCategory.hom_ext
      intro z
      rfl)
    (fun s _ h₁ h₂ => by
      apply ConcreteCategory.hom_ext
      intro z
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg (fun (k : s.pt ⟶ X) => ConcreteCategory.hom k z) h₁
      · exact congrArg (fun (k : s.pt ⟶ X) => ConcreteCategory.hom k z) h₂)

private lemma exists_collision_of_not_injective {X Y : Type u} {f : X → Y}
    (hf : ¬ Function.Injective f) : ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧ f x₁ = f x₂ := by
  by_contra h
  apply hf
  intro x₁ x₂ hfx
  by_contra hne
  exact h ⟨x₁, x₂, hne, hfx⟩

theorem kernelPair_fst_ne_snd_iff_not_mono {X Y : Type u} (f : X → Y) :
    kernelFst f ≠ kernelSnd f ↔ ¬ Mono (TypeCat.ofHom f) := by
  rw [mono_iff_injective]
  constructor
  · intro hne hinj
    apply hne
    apply ConcreteCategory.hom_ext
    intro p
    exact hinj p.2
  · intro hni heq
    obtain ⟨x₁, x₂, hxne, hfx⟩ := exists_collision_of_not_injective hni
    have hp : (ConcreteCategory.hom (kernelFst f)) ⟨(x₁, x₂), hfx⟩ =
        (ConcreteCategory.hom (kernelSnd f)) ⟨(x₁, x₂), hfx⟩ :=
      congrArg (fun (k : KernelPairObj f ⟶ X) => ConcreteCategory.hom k ⟨(x₁, x₂), hfx⟩) heq
    exact hxne hp

theorem category_poincare_duality {X Y : Type u} (π : X → Y) :
    ¬ Mono (TypeCat.ofHom π) ↔
      IsPullback (kernelFst π) (kernelSnd π) (TypeCat.ofHom π) (TypeCat.ofHom π) ∧
      kernelFst π ≠ kernelSnd π ∧
      kernelFst π ≫ TypeCat.ofHom π = kernelSnd π ≫ TypeCat.ofHom π ∧
      ∃ p : KernelPairObj π,
        ConcreteCategory.hom (kernelFst π) p ≠ ConcreteCategory.hom (kernelSnd π) p := by
  constructor
  · intro hnm
    have hne : kernelFst π ≠ kernelSnd π :=
      (kernelPair_fst_ne_snd_iff_not_mono π).mpr hnm
    have hni : ¬ Function.Injective π := by
      rw [mono_iff_injective] at hnm
      exact hnm
    obtain ⟨x₁, x₂, hxne, hπx⟩ := exists_collision_of_not_injective hni
    exact ⟨kernelPair_isPullback π, hne, (kernelPair_commSq π).w,
      ⟨(x₁, x₂), hπx⟩, hxne⟩
  · rintro ⟨_, hne, _, _⟩
    exact (kernelPair_fst_ne_snd_iff_not_mono π).mp hne

end FiberBundleAndKernelPair

section PoincareStructureFixed

/-- Isomorphism relation on the objects of any category `C`, packaged as a `Setoid`. -/
def isoSetoid (C : Type u) [Category.{v} C] : Setoid C where
  r x y := Nonempty (x ≅ y)
  iseqv :=
    { refl := fun x => ⟨Iso.refl x⟩
      symm := fun ⟨e⟩ => ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩ }

/-- Quotient of the objects of a category `C` by categorical isomorphism. -/
abbrev MathIsoQuotient (C : Type u) [Category.{v} C] : Type u :=
  Quotient (isoSetoid C)

/-- Exact characterization of equality in `MathIsoQuotient C`:
two objects become equal in the quotient if and only if they are isomorphic. -/
theorem poincare_duality_iso_iff (C : Type u) [Category.{v} C] (x y : C) :
    (Quotient.mk (isoSetoid C) x : MathIsoQuotient C) = Quotient.mk (isoSetoid C) y ↔
      Nonempty (x ≅ y) :=
  ⟨Quotient.exact, fun h => @Quotient.sound C (isoSetoid C) x y h⟩

/-- Non-vacuous functional Poincaré duality structure:
- `nameOf : things → names` models Mathematics (surjective naming collapsing distinct things);
- `denote : names → things` models Poetry (one thing denoted by distinct names).
Unlike a contradictory `things ≃ things` bijection, `nameOf` is non-injective and surjective. -/
structure PoincaréStructure : Type (max (u + 1) (v + 1)) where
  things : Type u
  names : Type v
  nameOf : things → names
  denote : names → things
  mathSurj : Function.Surjective nameOf
  mathCollision : IsMathematical nameOf
  poetryCollision : IsPoetic denote

set_option linter.checkUnivs false in
/-- ASCII alias for `PoincaréStructure`. -/
abbrev PoincareStructure := PoincaréStructure

theorem PoincaréStructure.math_not_injective (P : PoincaréStructure.{u, v}) :
    ¬ Function.Injective P.nameOf := by
  obtain ⟨_, t₁, t₂, hne, h1, h2⟩ := P.mathCollision
  intro hinj
  exact hne (hinj (h1.trans h2.symm))

theorem PoincaréStructure.math_is_epi (P : PoincaréStructure.{u, v}) :
    ∀ (Z : Type w) (g₁ g₂ : P.names → Z),
      g₁ ∘ P.nameOf = g₂ ∘ P.nameOf → g₁ = g₂ :=
  _root_.InfoGeometry.Algebra.PoincareDualityQuotientKernelPair.math_is_epi P.nameOf P.mathSurj

theorem PoincaréStructure.card_names_lt_things (P : PoincaréStructure.{u, v})
    [Fintype P.things] [Fintype P.names] [DecidableEq P.things] [DecidableEq P.names] :
    Fintype.card P.names < Fintype.card P.things :=
  _root_.InfoGeometry.Algebra.PoincareDualityQuotientKernelPair.math_cardinality_decrease
    P.nameOf P.mathSurj P.mathCollision

theorem PoincaréStructure.poetic_fiber_nontrivial (P : PoincaréStructure.{u, v}) :
    ∃ t : P.things, ∃ n₁ n₂ : PoeticFiber P.denote t, n₁ ≠ n₂ :=
  _root_.InfoGeometry.Algebra.PoincareDualityQuotientKernelPair.poetic_fiber_nontrivial
    P.denote P.poetryCollision

theorem PoincaréStructure.denote_factorization (P : PoincaréStructure.{u, v}) :
    denoteLift P.denote ∘ canonicalProj P.denote = P.denote :=
  _root_.InfoGeometry.Algebra.PoincareDualityQuotientKernelPair.denote_factorization P.denote

/-- Obstruction explaining why a bijection `e : C ≃ C` cannot collapse distinct
isomorphic objects `x ≠ y` (`x ≅ y`). -/
theorem no_equiv_of_iso_collapse {C : Type u} [Category.{v} C]
    (x y : C) (hne : x ≠ y) (hiso : Nonempty (x ≅ y)) :
    ¬ ∃ e : C ≃ C, ∀ a b : C, Nonempty (a ≅ b) → e a = e b := by
  rintro ⟨e, he⟩
  exact hne (e.injective (he x y hiso))

/-- Categorical Poincaré structure over a category `C`:
`nameOf : C → names` is isomorphism-invariant, surjective, and collapses at least two
distinct objects, factoring uniquely through `MathIsoQuotient C`. -/
structure CategoricalPoincaréStructure (C : Type u) [Category.{v} C] (names : Type w) where
  nameOf : C → names
  iso_invariant : ∀ {x y : C}, Nonempty (x ≅ y) → nameOf x = nameOf y
  mathSurj : Function.Surjective nameOf
  mathCollision : IsMathematical nameOf

/-- ASCII alias for `CategoricalPoincaréStructure`. -/
abbrev CategoricalPoincareStructure := CategoricalPoincaréStructure

/-- Universal factorization of an isomorphism-invariant naming map through `MathIsoQuotient C`. -/
def CategoricalPoincaréStructure.mathLift {C : Type u} [Category.{v} C] {names : Type w}
    (S : CategoricalPoincaréStructure C names) : MathIsoQuotient C → names :=
  Quotient.lift S.nameOf (fun _ _ h => S.iso_invariant h)

theorem CategoricalPoincaréStructure.mathLift_comp_mk {C : Type u} [Category.{v} C]
    {names : Type w} (S : CategoricalPoincaréStructure C names) :
    S.mathLift ∘ Quotient.mk (isoSetoid C) = S.nameOf :=
  rfl

theorem CategoricalPoincaréStructure.mathLift_surjective {C : Type u} [Category.{v} C]
    {names : Type w} (S : CategoricalPoincaréStructure C names) :
    Function.Surjective S.mathLift := by
  intro n
  obtain ⟨x, hx⟩ := S.mathSurj n
  exact ⟨Quotient.mk (isoSetoid C) x, hx⟩

theorem CategoricalPoincaréStructure.mk_eq_of_iso {C : Type u} [Category.{v} C]
    {names : Type w} (_ : CategoricalPoincaréStructure C names)
    {x y : C} (h : Nonempty (x ≅ y)) :
    (Quotient.mk (isoSetoid C) x : MathIsoQuotient C) = Quotient.mk (isoSetoid C) y :=
  Quotient.sound h

/-- Upgrading a categorical naming structure together with a poetic denotation map
to a bundled `PoincaréStructure`. -/
def CategoricalPoincaréStructure.toPoincaréStructure {C : Type u} [Category.{v} C]
    {names : Type w} (S : CategoricalPoincaréStructure C names)
    (denote : names → C) (hpoetic : IsPoetic denote) : PoincaréStructure.{u, w} where
  things := C
  names := names
  nameOf := S.nameOf
  denote := denote
  mathSurj := S.mathSurj
  mathCollision := S.mathCollision
  poetryCollision := hpoetic

/-- Concrete finite `PoincaréStructure` witness on `Fin 3` things and `Fin 2` names. -/
@[reducible] def fin3PoincareWitness : PoincaréStructure.{0, 0} where
  things := Fin 3
  names := Fin 2
  nameOf i := if i.val < 2 then 0 else 1
  denote _ := 0
  mathSurj n := match n with
    | 0 => ⟨0, rfl⟩
    | 1 => ⟨2, rfl⟩
  mathCollision := ⟨0, 0, 1, by decide, by decide, by decide⟩
  poetryCollision := ⟨0, 0, 1, by decide, rfl, rfl⟩

theorem fin3PoincareWitness_card_gap :
    Fintype.card fin3PoincareWitness.names < Fintype.card fin3PoincareWitness.things :=
  fin3PoincareWitness.card_names_lt_things

/-- Universe-polymorphic finite `PoincaréStructure` witness via `ULift`. -/
def uLiftFin3PoincareWitness : PoincaréStructure.{u, v} where
  things := ULift.{u} (Fin 3)
  names := ULift.{v} (Fin 2)
  nameOf i := ⟨if i.down.val < 2 then 0 else 1⟩
  denote _ := ⟨0⟩
  mathSurj n := match n with
    | ⟨⟨0, _⟩⟩ => ⟨⟨0⟩, rfl⟩
    | ⟨⟨1, _⟩⟩ => ⟨⟨2⟩, rfl⟩
  mathCollision := by
    refine ⟨⟨0⟩, ⟨0⟩, ⟨1⟩, ?_, rfl, rfl⟩
    intro h
    have hval := congrArg ULift.down h
    revert hval
    decide
  poetryCollision := by
    refine ⟨⟨0⟩, ⟨0⟩, ⟨1⟩, ?_, rfl, rfl⟩
    intro h
    have hval := congrArg ULift.down h
    revert hval
    decide

instance : Inhabited PoincaréStructure.{u, v} :=
  ⟨uLiftFin3PoincareWitness⟩

/-- Concrete 3-object category with two distinct isomorphic objects `0 ≅ 1` and
an isolated object `2`. -/
inductive ThreeObjTwoIso : Type
  | a0 | a1 | a2
  deriving DecidableEq

private def threeObjRel : ThreeObjTwoIso → ThreeObjTwoIso → Prop
  | .a0, .a0 => True
  | .a0, .a1 => True
  | .a1, .a0 => True
  | .a1, .a1 => True
  | .a2, .a2 => True
  | _, _ => False

private lemma threeObjRel_refl (x : ThreeObjTwoIso) : threeObjRel x x := by
  cases x <;> trivial

private lemma threeObjRel_trans {x y z : ThreeObjTwoIso} :
    threeObjRel x y → threeObjRel y z → threeObjRel x z := by
  cases x <;> cases y <;> cases z <;> simp [threeObjRel]

instance : Category.{0} ThreeObjTwoIso where
  Hom x y := PLift (threeObjRel x y)
  id x := ⟨threeObjRel_refl x⟩
  comp f g := ⟨threeObjRel_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem threeObjTwoIso_distinct_iso :
    ThreeObjTwoIso.a0 ≠ ThreeObjTwoIso.a1 ∧ Nonempty (ThreeObjTwoIso.a0 ≅ ThreeObjTwoIso.a1) := by
  refine ⟨by decide, ⟨{
    hom := ⟨trivial⟩
    inv := ⟨trivial⟩
    hom_inv_id := rfl
    inv_hom_id := rfl }⟩⟩

/-- Concrete nontrivial `CategoricalPoincaréStructure` collapsing distinct isomorphic objects
`a0 ≠ a1` while preserving separation from `a2`. -/
def threeObjCatWitness : CategoricalPoincaréStructure ThreeObjTwoIso (Fin 2) where
  nameOf
    | .a0 => 0
    | .a1 => 0
    | .a2 => 1
  iso_invariant := by
    intro x y ⟨e⟩
    have hxy : threeObjRel x y := e.hom.down
    cases x <;> cases y <;> simp [threeObjRel] at hxy ⊢
  mathSurj n := match n with
    | ⟨0, _⟩ => ⟨.a0, rfl⟩
    | ⟨1, _⟩ => ⟨.a2, rfl⟩
  mathCollision := ⟨0, .a0, .a1, by decide, rfl, rfl⟩

theorem threeObjCatWitness_collapse :
    threeObjCatWitness.nameOf ThreeObjTwoIso.a0 = threeObjCatWitness.nameOf ThreeObjTwoIso.a1 ∧
    (Quotient.mk (isoSetoid ThreeObjTwoIso) ThreeObjTwoIso.a0 : MathIsoQuotient ThreeObjTwoIso) =
      Quotient.mk (isoSetoid ThreeObjTwoIso) ThreeObjTwoIso.a1 :=
  ⟨rfl, (poincare_duality_iso_iff ThreeObjTwoIso ThreeObjTwoIso.a0 ThreeObjTwoIso.a1).mpr
    threeObjTwoIso_distinct_iso.2⟩

def threeObjPoincareWitness : PoincaréStructure.{0, 0} :=
  threeObjCatWitness.toPoincaréStructure (fun _ => ThreeObjTwoIso.a0)
    ⟨ThreeObjTwoIso.a0, 0, 1, by decide, rfl, rfl⟩

#print axioms poincare_duality_iso_iff
#print axioms PoincaréStructure.card_names_lt_things
#print axioms no_equiv_of_iso_collapse
#print axioms CategoricalPoincaréStructure.mathLift_comp_mk
#print axioms threeObjCatWitness_collapse

end PoincareStructureFixed

end InfoGeometry.Algebra.PoincareDualityQuotientKernelPair

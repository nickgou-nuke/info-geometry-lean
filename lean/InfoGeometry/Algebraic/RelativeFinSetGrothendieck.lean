/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Relative Grothendieck Group of Finite Sets over a Base (`K₀(FinSet / A) ≃+ ℤ^A`)

Formalizes Priority 1 of the quotient-preserving structure programme:
upgrading the absolute Grothendieck group `K₀(FinSet) ≃+ ℤ` to the relative
Grothendieck group `K₀(FinSet / A) ≃+ (A → ℤ)` over an arbitrary base `A`,
together with the base-forgetting summation map `forgetBase : K₀(FinSet / A) →+ ℤ`
and an explicit separation witness showing that equal total cardinalities after
forgetting the base can come from distinct fiberwise excess distributions.
-/

namespace InfoGeometry.Algebraic.RelativeFinSetGrothendieck

open scoped BigOperators

/-- A finite family over a base type `A` consists of a finite total type `E`
equipped with a projection `π : E → A`. -/
structure FinFamily (A : Type*) where
  E : Type
  instFintype : Fintype E
  π : E → A

attribute [instance] FinFamily.instFintype

namespace FinFamily

/-- Fiber cardinality at `a : A` counted via finite-set indicator summation. -/
def fiberCard {A : Type*} [DecidableEq A] (X : FinFamily A) (a : A) : ℕ :=
  (Finset.univ.filter fun x : X.E => X.π x = a).card

theorem fiberCard_eq_sum {A : Type*} [DecidableEq A] (X : FinFamily A) (a : A) :
    X.fiberCard a = ∑ x : X.E, if X.π x = a then 1 else 0 := by
  simp only [fiberCard, Finset.card_filter]

/-- Disjoint union of two finite families over the same base `A`. -/
def sum {A : Type*} (X Y : FinFamily A) : FinFamily A where
  E := X.E ⊕ Y.E
  instFintype := inferInstance
  π := Sum.elim X.π Y.π

theorem fiberCard_sum {A : Type*} [DecidableEq A] (X Y : FinFamily A) (a : A) :
    (X.sum Y).fiberCard a = X.fiberCard a + Y.fiberCard a := by
  rw [fiberCard_eq_sum, fiberCard_eq_sum, fiberCard_eq_sum]
  exact Fintype.sum_sum_type fun x : X.E ⊕ Y.E => if Sum.elim X.π Y.π x = a then 1 else 0

theorem sum_fiberCard {A : Type*} [DecidableEq A] [Fintype A] (X : FinFamily A) :
    ∑ a : A, X.fiberCard a = Fintype.card X.E := by
  simp only [fiberCard_eq_sum]
  rw [Finset.sum_comm]
  have hx : ∀ x : X.E, (∑ a : A, if X.π x = a then 1 else 0) = 1 := fun x => by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, mul_one]

end FinFamily

/-- Grothendieck equivalence on pairs `(f, g) : (A → ℕ) × (A → ℕ)` representing
formal fiber differences `f - g`. -/
def relK0Setoid (A : Type*) : Setoid ((A → ℕ) × (A → ℕ)) where
  r p q := ∀ a, p.1 a + q.2 a = q.1 a + p.2 a
  iseqv :=
    { refl := fun _ _ => rfl
      symm := fun h a => (h a).symm
      trans := fun {p q r} hpq hqr a => by
        have h1 := hpq a
        have h2 := hqr a
        omega }

/-- The relative Grothendieck group `K₀(FinSet / A)`. -/
abbrev RelativeK0 (A : Type*) : Type _ :=
  Quotient (relK0Setoid A)

namespace RelativeK0

variable {A : Type*}

instance : Zero (RelativeK0 A) :=
  ⟨Quotient.mk (relK0Setoid A) (fun _ => 0, fun _ => 0)⟩

instance : Add (RelativeK0 A) :=
  ⟨fun x y => Quotient.liftOn₂ x y
    (fun p q => Quotient.mk (relK0Setoid A) (fun a => p.1 a + q.1 a, fun a => p.2 a + q.2 a))
    fun _ _ _ _ hp hq => Quotient.sound fun a => by
      have hp' := hp a
      have hq' := hq a
      dsimp only
      omega⟩

instance : Neg (RelativeK0 A) :=
  ⟨fun x => Quotient.liftOn x
    (fun p => Quotient.mk (relK0Setoid A) (p.2, p.1))
    fun _ _ h => Quotient.sound fun a => by
      have h' := h a
      dsimp only
      omega⟩

private theorem mk_zero :
    (0 : RelativeK0 A) = Quotient.mk (relK0Setoid A) (fun _ => 0, fun _ => 0) := rfl

private theorem mk_add (p q : (A → ℕ) × (A → ℕ)) :
    Quotient.mk (relK0Setoid A) p + Quotient.mk (relK0Setoid A) q =
      Quotient.mk (relK0Setoid A) (fun a => p.1 a + q.1 a, fun a => p.2 a + q.2 a) := rfl

private theorem mk_neg (p : (A → ℕ) × (A → ℕ)) :
    -(Quotient.mk (relK0Setoid A) p) = Quotient.mk (relK0Setoid A) (p.2, p.1) := rfl

instance : AddCommGroup (RelativeK0 A) where
  add := (· + ·)
  zero := 0
  neg := (- ·)
  sub x y := x + -y
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg _ _ := rfl
  add_assoc := by
    intro x y z
    induction x using Quotient.ind with
    | _ p =>
      induction y using Quotient.ind with
      | _ q =>
        induction z using Quotient.ind with
        | _ r =>
          apply Quotient.sound
          intro a
          dsimp only
          omega
  zero_add := by
    intro x
    induction x using Quotient.ind with
    | _ p =>
      apply Quotient.sound
      intro a
      dsimp only
      omega
  add_zero := by
    intro x
    induction x using Quotient.ind with
    | _ p =>
      apply Quotient.sound
      intro a
      dsimp only
      omega
  neg_add_cancel := by
    intro x
    induction x using Quotient.ind with
    | _ p =>
      apply Quotient.sound
      intro a
      dsimp only
      omega
  add_comm := by
    intro x y
    induction x using Quotient.ind with
    | _ p =>
      induction y using Quotient.ind with
      | _ q =>
        apply Quotient.sound
        intro a
        dsimp only
        omega

/-- Explicit additive isomorphism `K₀(FinSet / A) ≃+ (A → ℤ)` mapping `[f, g] ↦ f - g`. -/
def equivFunInt (A : Type*) : RelativeK0 A ≃+ (A → ℤ) where
  toFun := Quotient.lift (fun p a => (p.1 a : ℤ) - (p.2 a : ℤ)) fun p q h => by
    funext a
    have ha : (p.1 a : ℤ) + (q.2 a : ℤ) = (q.1 a : ℤ) + (p.2 a : ℤ) := by
      exact_mod_cast h a
    omega
  invFun f := Quotient.mk (relK0Setoid A) (fun a => (f a).toNat, fun a => (-f a).toNat)
  left_inv x := by
    induction x using Quotient.ind with
    | _ p =>
      apply Quotient.sound
      intro a
      dsimp only [Quotient.lift_mk]
      rcases le_total (p.2 a) (p.1 a) with hle | hlt
      · have hpos : 0 ≤ (p.1 a : ℤ) - (p.2 a : ℤ) := by omega
        have hneg : -((p.1 a : ℤ) - (p.2 a : ℤ)) ≤ 0 := by omega
        have h1 : (((p.1 a : ℤ) - (p.2 a : ℤ)).toNat : ℤ) = (p.1 a : ℤ) - (p.2 a : ℤ) :=
          Int.toNat_of_nonneg hpos
        have h2 : (-((p.1 a : ℤ) - (p.2 a : ℤ))).toNat = 0 := Int.toNat_of_nonpos hneg
        omega
      · have hpos : (p.1 a : ℤ) - (p.2 a : ℤ) ≤ 0 := by omega
        have hneg : 0 ≤ -((p.1 a : ℤ) - (p.2 a : ℤ)) := by omega
        have h1 : ((p.1 a : ℤ) - (p.2 a : ℤ)).toNat = 0 := Int.toNat_of_nonpos hpos
        have h2 : ((-((p.1 a : ℤ) - (p.2 a : ℤ))).toNat : ℤ) = -((p.1 a : ℤ) - (p.2 a : ℤ)) :=
          Int.toNat_of_nonneg hneg
        omega
  right_inv f := by
    funext a
    dsimp only [Quotient.lift_mk]
    rcases le_total 0 (f a) with hle | hge
    · have h1 : ((f a).toNat : ℤ) = f a := Int.toNat_of_nonneg hle
      have h2 : (-f a).toNat = 0 := Int.toNat_of_nonpos (by omega)
      omega
    · have h1 : (f a).toNat = 0 := Int.toNat_of_nonpos hge
      have h2 : ((-f a).toNat : ℤ) = -f a := Int.toNat_of_nonneg (by omega)
      omega
  map_add' x y := by
    induction x using Quotient.ind with
    | _ p =>
      induction y using Quotient.ind with
      | _ q =>
        funext a
        rw [mk_add]
        dsimp only [Quotient.lift_mk, Pi.add_apply]
        push_cast
        ring

/-- Canonical class `[E → A]` in `K₀(FinSet / A)`. -/
def classOf [DecidableEq A] (X : FinFamily A) : RelativeK0 A :=
  Quotient.mk (relK0Setoid A) (X.fiberCard, fun _ => 0)

theorem equivFunInt_classOf [DecidableEq A] (X : FinFamily A) (a : A) :
    equivFunInt A (classOf X) a = (X.fiberCard a : ℤ) := by
  simp only [classOf, equivFunInt, AddEquiv.coe_mk, Equiv.coe_fn_mk, Quotient.lift_mk,
    Nat.cast_zero, sub_zero]

theorem classOf_sum [DecidableEq A] (X Y : FinFamily A) :
    classOf (X.sum Y) = classOf X + classOf Y := by
  apply Quotient.sound
  intro a
  change (X.sum Y).fiberCard a + (0 + 0) = X.fiberCard a + Y.fiberCard a + 0
  rw [FinFamily.fiberCard_sum, add_zero, add_zero]

/-- Forgetting the base sums fiber multiplicities into `ℤ`. -/
def forgetBase [Fintype A] : RelativeK0 A →+ ℤ where
  toFun x := ∑ a : A, equivFunInt A x a
  map_zero' := by
    simp only [map_zero, Pi.zero_apply, Finset.sum_const_zero]
  map_add' x y := by
    simp only [map_add, Pi.add_apply, Finset.sum_add_distrib]

theorem forgetBase_classOf [DecidableEq A] [Fintype A] (X : FinFamily A) :
    forgetBase (classOf X) = (Fintype.card X.E : ℤ) := by
  dsimp only [forgetBase, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  simp_rw [equivFunInt_classOf]
  rw [show (∑ x, (X.fiberCard x : ℤ)) = ∑ x, Nat.castAddMonoidHom ℤ (X.fiberCard x) from rfl,
    ← map_sum (Nat.castAddMonoidHom ℤ), X.sum_fiberCard]
  rfl

section SeparationWitness

/-- The identity family over `Fin 2`, with one element in each fiber. -/
def baseTwo : FinFamily (Fin 2) where
  E := Fin 2
  instFintype := inferInstance
  π := id

/-- A four-element family over `Fin 2` with fibers of sizes `3` and `1`,
modeling non-constant fiberwise excess `(2, 0)` over `baseTwo`. -/
def excessTwo : FinFamily (Fin 2) where
  E := Fin 4
  instFintype := inferInstance
  π := fun i => if i.1 < 3 then 0 else 1

theorem fiberCard_baseTwo_zero : baseTwo.fiberCard 0 = 1 := by decide
theorem fiberCard_baseTwo_one : baseTwo.fiberCard 1 = 1 := by decide
theorem fiberCard_excessTwo_zero : excessTwo.fiberCard 0 = 3 := by decide
theorem fiberCard_excessTwo_one : excessTwo.fiberCard 1 = 1 := by decide

/-- Forgetting the base turns `[excessTwo] - [baseTwo]` into `2 = forgetBase [baseTwo]`,
even though the relative classes differ at fiber `0`. -/
theorem forgetBase_equal_yet_relative_distinct :
    forgetBase (classOf excessTwo - classOf baseTwo) = forgetBase (classOf baseTwo) ∧
      classOf excessTwo - classOf baseTwo ≠ classOf baseTwo := by
  constructor
  · have hE : Fintype.card excessTwo.E = 4 := Fintype.card_fin 4
    have hB : Fintype.card baseTwo.E = 2 := Fintype.card_fin 2
    rw [map_sub, forgetBase_classOf, forgetBase_classOf, hE, hB]
    norm_num
  · intro h
    have h0 := congrArg (fun x => equivFunInt (Fin 2) x 0) h
    rw [map_sub, Pi.sub_apply, equivFunInt_classOf, equivFunInt_classOf,
      fiberCard_excessTwo_zero, fiberCard_baseTwo_zero] at h0
    omega

end SeparationWitness

end RelativeK0

end InfoGeometry.Algebraic.RelativeFinSetGrothendieck

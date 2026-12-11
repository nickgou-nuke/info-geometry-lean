/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.CategoryTheory.Action

set_option autoImplicit false

/-!
# Lean semantics of the agent-category Python examples

BUCKET 1: the source's `MaybeMonad` operations and their Option bind laws.
BUCKET 2: the endpoint-only component check and a finite naturality-square
failure in the one-object action category.
BUCKET 3: Python object mutation and runtime exception behavior remain in the
execution implementation.

The pinned Python entrypoint defines `MaybeMonad` by `None` propagation,
`Some`-based `unit`, and a `map` derived from `bind` and `unit`. This owner
formalizes those operations directly over `Option` and proves their laws. It
also models the source natural-transformation endpoint validator and proves
that endpoint agreement does not imply naturality, using a concrete finite
category witness. The correspondence uses the conventional reading that
`None` means absence; the Python representation cannot distinguish an absent
value from `None` used as a payload. The separate
`SelfReference.AgentMemoryWriter` owner covers the script's append-only
memory log. These are bounded semantic models, not runtime refinement of
Python objects or exceptions.
-/

namespace SelfReference.AgentCategoryPythonPort

open CategoryTheory

universe u v w

/-- The source script's `unit`. -/
def maybeUnit {α : Type u} (value : α) : Option α := some value

/-- The source script's `bind`, including propagation of `None`. -/
def maybeBind {α : Type u} {β : Type v}
    (value : Option α) (continuation : α → Option β) : Option β :=
  match value with
  | none => none
  | some x => continuation x

/-- The source base-class `map`, expressed through `bind` and `unit`. -/
def maybeMap {α : Type u} {β : Type v}
    (value : Option α) (f : α → β) : Option β :=
  maybeBind value (fun x => maybeUnit (f x))

/-- `MaybeMonad.is_just`, as a Boolean observation. -/
def maybeIsJust {α : Type u} (value : Option α) : Bool :=
  decide value.isSome

/-- `MaybeMonad.is_nothing`, as a Boolean observation. -/
def maybeIsNothing {α : Type u} (value : Option α) : Bool :=
  decide value.isNone

/-- Binding a unit value applies the continuation to that value. -/
theorem maybeBind_unit_left {α : Type u} {β : Type v}
    (value : α) (continuation : α → Option β) :
    maybeBind (maybeUnit value) continuation = continuation value := by
  simp [maybeBind, maybeUnit]

/-- Binding unit on the right leaves an optional value unchanged. -/
theorem maybeBind_unit_right {α : Type u} (value : Option α) :
    maybeBind value maybeUnit = value := by
  cases value <;> rfl

/-- Sequential optional binds satisfy associativity. -/
theorem maybeBind_associative {α : Type u} {β : Type v} {γ : Type w}
    (value : Option α) (f : α → Option β) (g : β → Option γ) :
    maybeBind (maybeBind value f) g = maybeBind value (fun x => maybeBind (f x) g) := by
  cases value <;> rfl

/-- Mapping the identity function leaves every optional value unchanged. -/
theorem maybeMap_identity {α : Type u} (value : Option α) :
    maybeMap value id = value := by
  cases value <;> rfl

/-- Successive source `map` operations compose in function order. This follows
from associativity of the source bind and its left-unit law. -/
theorem maybeMap_composition {α : Type u} {β : Type v} {γ : Type w}
    (value : Option α) (f : α → β) (g : β → γ) :
    maybeMap (maybeMap value f) g = maybeMap value (g ∘ f) := by
  unfold maybeMap
  rw [maybeBind_associative]
  simp [maybeBind, maybeUnit]

/-- The `is_just` observation detects exactly `Option.isSome`. -/
theorem maybeIsJust_true_iff {α : Type u} (value : Option α) :
    maybeIsJust value = true ↔ value.isSome := by
  simp [maybeIsJust]

/-- The `is_nothing` observation detects exactly `Option.isNone`. -/
theorem maybeIsNothing_true_iff {α : Type u} (value : Option α) :
    maybeIsNothing value = true ↔ value.isNone := by
  simp [maybeIsNothing]

/-- An optional value cannot be both present and absent. -/
theorem maybeIsJust_isNothing_exclusive {α : Type u} (value : Option α) :
    ¬ (maybeIsJust value = true ∧ maybeIsNothing value = true) := by
  cases value <;> simp [maybeIsJust, maybeIsNothing]

/-- Every optional value is either present or absent. -/
theorem maybeIsJust_or_isNothing {α : Type u} (value : Option α) :
    maybeIsJust value = true ∨ maybeIsNothing value = true := by
  cases value <;> simp [maybeIsJust, maybeIsNothing]

/-! ### The endpoint-only natural-transformation validator

The upstream Python check compares source and target objects with functor
images. Its finite action-category example accepts those endpoints while the
corresponding naturality square fails.
-/

/-- The source script's endpoint check for one component. -/
noncomputable def pythonEndpointAccepts {C : Type*} [CategoryTheory.Category C]
    (F G : C ⥤ C) (object source target : C) : Bool := by
  classical
  exact decide (source = F.obj object ∧ target = G.obj object)

/-- The unique object of the one-object category with endomorphism monoid `S₃`. -/
def symmetryTestObject : CategoryTheory.SingleObj (Equiv.Perm (Fin 3)) :=
  CategoryTheory.SingleObj.star (Equiv.Perm (Fin 3))

/-- The first adjacent transposition in the S₃ test category. -/
def symmetryTransposition01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- The second adjacent transposition in the S₃ test category. -/
def symmetryTransposition12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- An endomorphism in the action groupoid labelled by a permutation. -/
def symmetryEnd (g : Equiv.Perm (Fin 3)) : symmetryTestObject ⟶ symmetryTestObject :=
  g

/-- The endpoint-matching component used by the naturality-square test. -/
def endpointAcceptedComponent : symmetryTestObject ⟶ symmetryTestObject :=
  symmetryEnd symmetryTransposition01

/-- The noncommuting arrow used in the naturality square. -/
def symmetryNaturalityTestArrow : symmetryTestObject ⟶ symmetryTestObject :=
  symmetryEnd symmetryTransposition12

/-- The two adjacent transpositions in S₃ have distinct products. -/
theorem symmetryTranspositions_do_not_commute :
    symmetryTransposition01 * symmetryTransposition12 ≠
      symmetryTransposition12 * symmetryTransposition01 := by
  intro h
  have hEval := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h
  have hEval' : (symmetryTransposition01 * symmetryTransposition12) 0 ≠
      (symmetryTransposition12 * symmetryTransposition01) 0 := by decide
  exact hEval' hEval

/-- The Python validator accepts this correctly typed, endpoint-matching
component, although it is not natural for the displayed test arrow. -/
theorem endpoint_validator_accepts_nonnatural_component :
    pythonEndpointAccepts (CategoryTheory.Functor.id
      (CategoryTheory.SingleObj (Equiv.Perm (Fin 3))))
      (CategoryTheory.Functor.id
        (CategoryTheory.SingleObj (Equiv.Perm (Fin 3))))
      symmetryTestObject symmetryTestObject symmetryTestObject = true ∧
  ¬ ((CategoryTheory.Functor.id
          (CategoryTheory.SingleObj (Equiv.Perm (Fin 3)))).map
            symmetryNaturalityTestArrow ≫ endpointAcceptedComponent =
        endpointAcceptedComponent ≫
          (CategoryTheory.Functor.id
            (CategoryTheory.SingleObj (Equiv.Perm (Fin 3)))).map
              symmetryNaturalityTestArrow) := by
  constructor
  · simp [pythonEndpointAccepts]
  · intro h
    apply symmetryTranspositions_do_not_commute
    simpa [symmetryNaturalityTestArrow, endpointAcceptedComponent,
      symmetryEnd, CategoryTheory.SingleObj.comp_as_mul,
      CategoryTheory.Functor.id_map] using h

end SelfReference.AgentCategoryPythonPort

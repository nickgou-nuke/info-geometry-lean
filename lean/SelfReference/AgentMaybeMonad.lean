/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Control.Basic

set_option autoImplicit false

/-!
# Exact option semantics for the Agent Category Theory example

The upstream `MaybeMonad` stores an optional value, maps `unit` to `Some`,
and maps `bind` to `None` when the stored value is absent. This file gives
that deterministic value-level behavior a Lean carrier and proves its
monad and observation laws.

The correspondence is restricted to payload types whose values, including
values returned by mapped functions, represent non-`None` Python objects.
Python `None` is reserved for the absent outer `Option`. Although the Python
annotations allow `None` as a payload, the runtime implementation then
identifies that payload with absence; this Lean monad model does not cover
that degenerate use. The definitions do not prove that Python executes,
serializes, or refines them. The equations describe returned values, not
whether an effectful continuation is evaluated by an external runtime.
-/

namespace SelfReference.AgentMaybeMonad

universe u v w

/-- Carrier of the non-`None` payload fragment of the upstream Python
`MaybeMonad`: either absence or a payload of type `α`. -/
local notation "PythonMaybe" => Option

/-- `MaybeMonad.unit`: a supplied value becomes present. -/
def maybePure {α : Type u} (value : α) : PythonMaybe α := some value

/-- `MaybeMonad.bind`: absence propagates; a present value is passed to the
continuation. -/
def maybeBind {α : Type u} {β : Type v}
    (computation : PythonMaybe α) (continuation : α → PythonMaybe β) :
    PythonMaybe β :=
  computation.elim none continuation

/-- The inherited base-class `map`, expressed through `bind` and `unit`. -/
def maybeMap {α : Type u} {β : Type v} (f : α → β)
    (computation : PythonMaybe α) : PythonMaybe β :=
  maybeBind computation (fun value => maybePure (f value))

/-- Python's `is_just`, preserving its Boolean return type. -/
def maybeIsJust {α : Type u} (computation : PythonMaybe α) : Bool :=
  computation.isSome

/-- Python's `is_nothing`, preserving its Boolean return type. -/
def maybeIsNothing {α : Type u} (computation : PythonMaybe α) : Bool :=
  computation.isNone

@[simp] theorem maybeBind_none {α : Type u} {β : Type v}
    (continuation : α → PythonMaybe β) :
    maybeBind (none : PythonMaybe α) continuation = none := rfl

@[simp] theorem maybeBind_some {α : Type u} {β : Type v}
    (value : α) (continuation : α → PythonMaybe β) :
    maybeBind (some value) continuation = continuation value := rfl

/-- Left identity for the concrete optional-value bind. -/
theorem maybeBind_pure_left {α : Type u} {β : Type v} (value : α)
    (continuation : α → PythonMaybe β) :
    maybeBind (maybePure value) continuation = continuation value := by
  rfl

/-- Right identity for the concrete optional-value bind. -/
theorem maybeBind_pure_right {α : Type u}
    (computation : PythonMaybe α) :
    maybeBind computation maybePure = computation := by
  cases computation <;> rfl

/-- Associativity for the concrete optional-value bind. -/
theorem maybeBind_assoc {α : Type u} {β : Type v} {γ : Type w}
    (computation : PythonMaybe α)
    (f : α → PythonMaybe β) (g : β → PythonMaybe γ) :
    maybeBind (maybeBind computation f) g =
      maybeBind computation (fun value => maybeBind (f value) g) := by
  cases computation <;> rfl

@[simp] theorem maybeMap_none {α : Type u} {β : Type v} (f : α → β) :
    maybeMap f (none : PythonMaybe α) = none := rfl

@[simp] theorem maybeMap_some {α : Type u} {β : Type v} (f : α → β)
    (value : α) : maybeMap f (some value) = some (f value) := rfl

/-- On this carrier, the two Python observations exactly classify the
constructors and are mutually exclusive and exhaustive. -/
theorem maybe_observation_partition {α : Type u}
    (computation : PythonMaybe α) :
    (maybeIsJust computation = true ∧ maybeIsNothing computation = false) ∨
      (maybeIsNothing computation = true ∧ maybeIsJust computation = false) := by
  cases computation <;> simp [maybeIsJust, maybeIsNothing]

end SelfReference.AgentMaybeMonad

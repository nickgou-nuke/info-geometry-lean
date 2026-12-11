/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Control.Monad.Writer
import Mathlib.Control.Basic
import Mathlib.Algebra.FreeMonoid.Basic

set_option autoImplicit false

/-!
# Agent memory as a lawful writer computation

The upstream `MemoryMonad` stores a result together with an append-only list
of memory entries. Its mathematical carrier is the writer monad over the free
monoid of lists. This file uses Mathlib's `Writer` and `LawfulMonad` instances
and proves the observable log equations used by that implementation.

The upstream category-theory Python example also defines a concrete
`MemoryMonad` as a value paired with a list log. The second section below
formalizes its deterministic `unit`, `bind`, `map`, `store`, and `recall`
semantics directly. It does not claim that Lean executes or refines Python.
-/

namespace SelfReference.AgentMemoryWriter

universe u

/-- Add an entry at the end of a computation's accumulated memory. -/
def remember {Entry α : Type u} (entry : Entry)
    (computation : Writer (FreeMonoid Entry) α) :
    Writer (FreeMonoid Entry) α :=
  WriterT.mk (computation.run.1, computation.run.2 * FreeMonoid.of entry)

/-- Recording two entries preserves their execution order in the list
representation of the free-monoid log. -/
theorem remember_order {Entry α : Type u} (first second : Entry)
    (computation : Writer (FreeMonoid Entry) α) :
    (remember second (remember first computation)).run =
      (computation.run.1,
        FreeMonoid.ofList (computation.run.2.toList ++ [first, second])) := by
  apply Prod.ext
  · rfl
  · exact mul_assoc _ _ _

/-! ## Exact list-log semantics of the Python `MemoryMonad` example -/

/-- Pure computation state used by the upstream Python example: a result and
an append-only memory list. -/
local notation "PythonMemory" Entry:arg α:arg => α × List Entry

/-- Python `MemoryMonad.unit`: introduce a value with an empty memory log. -/
def memoryPure {Entry α : Type u} (value : α) : PythonMemory Entry α :=
  (value, [])

/-- Python `MemoryMonad.bind`: run the continuation and append its log after
the log already accumulated by the source computation. -/
def memoryBind {Entry α β : Type u} (computation : PythonMemory Entry α)
    (continuation : α → PythonMemory Entry β) : PythonMemory Entry β :=
  let next := continuation computation.1
  (next.1, computation.2 ++ next.2)

/-- The `map` implementation inherited from the Python base class preserves
the existing log because `bind` appends the empty log from `unit`. -/
def memoryMap {Entry α β : Type u} (f : α → β)
    (computation : PythonMemory Entry α) : PythonMemory Entry β :=
  memoryBind computation (fun value => memoryPure (f value))

/-- `store` appends one memory item without changing the result value. -/
def memoryStore {Entry α : Type u} (item : Entry)
    (computation : PythonMemory Entry α) : PythonMemory Entry α :=
  (computation.1, computation.2 ++ [item])

/-- `recall` returns the complete accumulated log. -/
def memoryRecall {Entry α : Type u}
    (computation : PythonMemory Entry α) : List Entry := computation.2

/-- Left identity for the concrete Python list-log bind. -/
theorem memoryBind_pure_left {Entry α β : Type u} (value : α)
    (continuation : α → PythonMemory Entry β) :
    memoryBind (memoryPure value) continuation = continuation value := by
  simp [memoryBind, memoryPure]

/-- Right identity for the concrete Python list-log bind. -/
theorem memoryBind_pure_right {Entry α : Type u}
    (computation : PythonMemory Entry α) :
    memoryBind computation memoryPure = computation := by
  cases computation with
  | mk value log => simp [memoryBind, memoryPure]

/-- Associativity for the concrete Python list-log bind. -/
theorem memoryBind_assoc {Entry α β γ : Type u}
    (computation : PythonMemory Entry α)
    (f : α → PythonMemory Entry β) (g : β → PythonMemory Entry γ) :
    memoryBind (memoryBind computation f) g =
      memoryBind computation (fun value => memoryBind (f value) g) := by
  cases computation with
  | mk value log =>
      simp [memoryBind, List.append_assoc]

/-- Mapping changes the result while preserving all previously recorded
entries, matching the inherited Python `Monad.map` implementation. -/
theorem memoryMap_preserves_log {Entry α β : Type u} (f : α → β)
    (computation : PythonMemory Entry α) :
    (memoryMap f computation).2 = computation.2 := by
  cases computation with
  | mk value log => simp [memoryMap, memoryBind, memoryPure]

/-- Sequential stores retain their chronological order. -/
theorem memoryStore_order {Entry α : Type u} (first second : Entry)
    (computation : PythonMemory Entry α) :
    memoryStore second (memoryStore first computation) =
      (computation.1, computation.2 ++ [first, second]) := by
  cases computation with
  | mk value log => simp [memoryStore, List.append_assoc]

/-- Recall observes exactly the log produced by sequential stores. -/
theorem memoryRecall_stores {Entry α : Type u} (first second : Entry)
    (computation : PythonMemory Entry α) :
    memoryRecall (memoryStore second (memoryStore first computation)) =
      memoryRecall computation ++ [first, second] := by
  cases computation with
  | mk value log => simp [memoryRecall, memoryStore, List.append_assoc]

end SelfReference.AgentMemoryWriter

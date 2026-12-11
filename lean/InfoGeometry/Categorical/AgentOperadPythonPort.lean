/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Categorical.AgentOperad

set_option autoImplicit false

/-!
# Exact arity laws for finite operation metadata

`PythonOperation` stores a name, an arity, and a description. `compose` checks
that the number of inner records equals the outer arity and returns composed
metadata whose arity is the sum of the inner arities. The theorems characterize
the result branches and prove arity additivity under list concatenation.

This finite metadata model is distinct from typed grafting. The actual typed
grafting and symmetric-operad laws are owned separately by
`InfoGeometry.Categorical.AgentOperad`. Invalid arities produce an explicit
`Except` result; names and descriptions remain metadata strings.

The model uses natural-valued arities and explicit descriptions; an empty
description is represented by the empty string.
-/

namespace InfoGeometry.Categorical.AgentOperad.PythonPort

/-- Finite operation metadata `(name, arity, description)`. -/
local notation "PythonOperation" => String × ℕ × String

/-- Composition fails when the inner-record count differs from the outer arity `(expected, actual)`. -/
local notation "ComposeError" => ℕ × ℕ

/-- Metadata produced from an outer operation and an ordered list of inner
operations. -/
def composeMetadata (outer : PythonOperation)
    (inner : List PythonOperation) : PythonOperation :=
  let innerNames := String.intercalate "+" (inner.map Prod.fst)
  ( outer.1 ++ "∘(" ++ innerNames ++ ")"
  , (inner.map (fun x => x.2.1)).sum
  , "Composition of " ++ outer.1 ++ " with [" ++ innerNames ++ "]" )

/-- Arity-checked composition of finite operation metadata. -/
def compose (outer : PythonOperation) (inner : List PythonOperation) :
    Except ComposeError PythonOperation :=
  if inner.length = outer.2.1 then
    .ok (composeMetadata outer inner)
  else
    .error (outer.2.1, inner.length)

/-- An exact characterization of every successful composition result. -/
theorem compose_eq_ok_iff (outer : PythonOperation)
    (inner : List PythonOperation) (result : PythonOperation) :
    compose outer inner = .ok result ↔
      inner.length = outer.2.1 ∧ result = composeMetadata outer inner := by
  by_cases hcount : inner.length = outer.2.1 <;>
    simp [compose, hcount, eq_comm]

/-- Splitting a composition's inner operations into two lists adds their
resulting arities. -/
theorem composeMetadata_arity_append (outer : PythonOperation)
    (left right : List PythonOperation) :
    (composeMetadata outer (left ++ right)).2.1 =
      (composeMetadata outer left).2.1 +
        (composeMetadata outer right).2.1 := by
  simp [composeMetadata, List.map_append, List.sum_append]

/-- An exact characterization of every composition error. -/
theorem compose_eq_error_iff (outer : PythonOperation)
    (inner : List PythonOperation) (error : ComposeError) :
    compose outer inner = .error error ↔
      inner.length ≠ outer.2.1 ∧
        error = (outer.2.1, inner.length) := by
  by_cases hcount : inner.length = outer.2.1 <;>
    simp [compose, hcount, eq_comm]

end InfoGeometry.Categorical.AgentOperad.PythonPort

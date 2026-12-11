/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib

set_option autoImplicit false

/-!
# Deterministic data semantics of the pinned Python agent-TQFT script

BUCKET 1: the source's finite manifold and cobordism records, guarded union,
composition, tensor, reversal, and identity operations.
BUCKET 2: the column-vector composition law and a concrete rational
noncommuting-matrix calculation for the functoriality operand order.
BUCKET 3: smooth cobordisms, topological invariants, randomized maps, and
floating comparison belong to analytic and execution owners.

The Python method named `compose` checks `self.target = other.source` and
returns the source of `self` and target of `other`; the Lean operation keeps
that execution order explicit. The record carriers preserve source metadata
fields and structural equality.
-/

namespace InfoGeometry.Categorical.AgentTQFT.PythonPort

/-- Finite record for the Python script's manifold metadata `(name, dimension, components)`. -/
local notation "ManifoldRecord" => String × Int × Int

/-- Finite record for the Python script's cobordism metadata `(name, source, target, genus, dimension)`. -/
local notation "CobordismRecord" =>
  String × (String × Int × Int) × (String × Int × Int) × Int × Int

/-- Typed encoding of the source's dimension- and endpoint-mismatch error branches. -/
local notation "RecordError" =>
  Sum (Int × Int) ((String × Int × Int) × (String × Int × Int))

/-- Source-compatible disjoint union: dimensions must agree, names are
concatenated, and component counts are added. -/
def disjointUnion (left right : ManifoldRecord) : Except RecordError ManifoldRecord :=
  if left.2.1 = right.2.1 then
    .ok (left.1 ++ "⊔" ++ right.1, left.2.1, left.2.2 + right.2.2)
  else
    .error (.inl (left.2.1, right.2.1))

/-- Source-compatible sequential composition. Despite the Python spelling
`self∘other`, the boundary check and endpoints mean `self` is followed by
`other`. -/
def compose (first second : CobordismRecord) : Except RecordError CobordismRecord :=
  if first.2.2.1 = second.2.1 then
    .ok (first.1 ++ "∘" ++ second.1, first.2.1, second.2.2.1,
      first.2.2.2.1 + second.2.2.2.1, max first.2.2.2.2 second.2.2.2.2)
  else
    .error (.inr (first.2.2.1, second.2.1))

/-- Reverse orientation in the source record model: exchange endpoints and
append `*` to the name. -/
def reverse (cob : CobordismRecord) : CobordismRecord :=
  (cob.1 ++ "*", cob.2.2.1, cob.2.1, cob.2.2.2.1, cob.2.2.2.2)

/-- Tensoring is defined by the source's sequential calls to source and target
disjoint union. The first failing union determines the error. -/
def tensor (left right : CobordismRecord) : Except RecordError CobordismRecord := do
  let source ← disjointUnion left.2.1 right.2.1
  let target ← disjointUnion left.2.2.1 right.2.2.1
  pure (left.1 ++ "⊗" ++ right.1, source, target,
    left.2.2.2.1 + right.2.2.2.1, max left.2.2.2.2 right.2.2.2.2)

/-- Identity cylinder record from the Python constructor. -/
def identityCobordism (manifold : ManifoldRecord) : CobordismRecord :=
  ("id_" ++ manifold.1, manifold, manifold, 0, manifold.2.1 + 1)

/-- Source-compatible cup record for an arbitrary integer dimension input. -/
def cup (dimension : Int) : CobordismRecord :=
  let empty : ManifoldRecord := ("∅", dimension - 1, 0)
  let pair : ManifoldRecord := ("S⁰", dimension - 1, 2)
  ("cup", empty, pair, 0, dimension)

/-- Source-compatible cap record for an arbitrary integer dimension input. -/
def cap (dimension : Int) : CobordismRecord :=
  let empty : ManifoldRecord := ("∅", dimension - 1, 0)
  let pair : ManifoldRecord := ("S⁰", dimension - 1, 2)
  ("cap", pair, empty, 0, dimension)

/-- The source union succeeds exactly when its input dimensions agree. -/
theorem disjointUnion_success_iff (left right : ManifoldRecord) :
    (∃ result, disjointUnion left right = .ok result) ↔
      left.2.1 = right.2.1 := by
  simp only [disjointUnion]
  split
  · simp_all
  · simp_all

/-- Sequential cobordism composition succeeds exactly at matching endpoints.
-/
theorem compose_success_iff (first second : CobordismRecord) :
    (∃ result, compose first second = .ok result) ↔
      first.2.2.1 = second.2.1 := by
  simp only [compose]
  split
  · simp_all
  · simp_all

/-- Reversing twice restores endpoints and appends two source markers. -/
theorem reverse_twice (cob : CobordismRecord) :
    reverse (reverse cob) =
      (cob.1 ++ "**", cob.2.1, cob.2.2.1, cob.2.2.2.1, cob.2.2.2.2) := by
  rcases cob with ⟨n, s, t, g, d⟩
  simp [reverse, String.append_assoc]

/-- The state-array dimension used by the script's state-space constructor,
restricted to its natural-number exponent domain. This is shape arithmetic,
not a vector-space or functor assignment. -/
def arrayDimension (stateDim components : ℕ) : ℕ := stateDim ^ components

/-- State-space dimension is multiplicative under disjoint-union component
counts. -/
theorem arrayDimension_disjointUnion (stateDim leftComponents rightComponents : ℕ) :
    arrayDimension stateDim (leftComponents + rightComponents) =
      arrayDimension stateDim leftComponents *
        arrayDimension stateDim rightComponents := by
  simp [arrayDimension, pow_add]

/-! ### The source functoriality check's matrix operand order

`evaluate` applies a matrix to a column vector, and `compose first second`
represents `first` followed by `second`. Thus the corresponding sequential
linear map has matrix `second * first`. The Python checker instead forms
`z_w1 @ z_w2`. The lemmas prove the order law and exhibit explicit rational
matrices for which the two operand orders differ.
-/

/-- Applying `first` and then `second` to column vectors has matrix `N * M`.
This is the linear-map convention used by the source's `evaluate`. -/
theorem sequential_column_map_matrix (n : Type*) [Fintype n] [DecidableEq n]
    (M N : Matrix n n ℚ) :
    (Matrix.toLin' N).comp (Matrix.toLin' M) = Matrix.toLin' (N * M) := by
  simp [Matrix.toLin'_mul]

/-- The two explicit rational matrices have different operand orders. -/
theorem python_functoriality_operand_order_noncommuting :
    !![1, 1; 0, 1] * !![1, 0; 1, 1] ≠
      !![1, 0; 1, 1] * !![1, 1; 0, 1] := by
  norm_num [Matrix.ext_iff, Matrix.mul_apply]

/-- Source example manifold for the agent state. -/
def agentManifold : ManifoldRecord := ("Agent", 1, 1)
/-- Source example manifold for the environment state. -/
def environmentManifold : ManifoldRecord := ("Env", 1, 1)

/-- Source example transition for the agent's internal step. -/
def think : CobordismRecord := ("think", agentManifold, agentManifold, 0, 2)
/-- Source example transition from the agent manifold to the environment. -/
def act : CobordismRecord := ("act", agentManifold, environmentManifold, 0, 2)

/-- Exact data result of the Python sample's `act.compose(think)` call. -/
def agentLoop : Except RecordError CobordismRecord := compose act think

/-- The source sample's `act.compose(think)` call reaches the endpoint-error
branch with the environment and agent manifolds in that order. -/
theorem agentLoop_endpoint_error :
    agentLoop = .error (.inr (environmentManifold, agentManifold)) := by
  simp [agentLoop, compose, act, think, agentManifold, environmentManifold]

end InfoGeometry.Categorical.AgentTQFT.PythonPort

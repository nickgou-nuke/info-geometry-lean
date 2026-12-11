/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib

set_option autoImplicit false

/-!
# Exact finite semantics of the pinned agent-Wasserstein Python barycenter routine

BUCKET 1: exact rational semantics of default and validated explicit weights,
including normalization and rejection order.
BUCKET 2: stacked arithmetic means and the source's coordinatewise affine
path formula, with exact endpoints and algebraic laws.
BUCKET 3: optimal-transport optimality and floating-point runtime belong to
their corresponding analytic and execution owners.

The pinned Python implementation stacks the first `n_samples` positions from
each state, takes the coordinatewise arithmetic mean of the entire stack, and
returns the normalized input weights in the result field named `barycenter`.
This owner models that fixed-shape algorithm over `ℚ`; its theorems concern
these exact finite formulas.
-/

namespace InfoGeometry.Categorical.AgentWassersteinGeometry.PythonPort

/-- Uniform default weights returned by the source when no weights are given. -/
def defaultWeights (states : ℕ) : Fin (states + 2) → ℚ :=
  fun _ => 1 / (states + 2 : ℚ)

/-- The source's stacked coordinatewise arithmetic mean. The denominator is
the number of scalar coordinates contributing to one output coordinate:
number of states times the common truncated sample count. -/
def stackedPositionMean {states samples dimensions : ℕ}
    (data : Fin (states + 2) → Fin (samples + 1) → Fin dimensions → ℚ) :
    Fin dimensions → ℚ :=
  fun j =>
    (∑ s : Fin (states + 2), ∑ k : Fin (samples + 1), data s k j) /
      ((states + 2) * (samples + 1) : ℚ)

/-- The deterministic output fields of the Python barycenter routine in the
default-weight branch. The field called `barycenter` is the weight vector;
`positions` stores the stacked arithmetic mean. -/
def pythonDefaultBarycenter {states samples dimensions : ℕ}
    (data : Fin (states + 2) → Fin (samples + 1) → Fin dimensions → ℚ) :
    (Fin (states + 2) → ℚ) × (Fin dimensions → ℚ) :=
  ⟨defaultWeights states, stackedPositionMean data⟩

/-! ### The source's explicit-weight validation branch

The Python method validates an explicitly supplied weight vector in this
order: length, finiteness, nonnegativity, then positive total, and normalizes
by the total. Exact rationals are always finite; the model starts after
successful NumPy `float64` coercion. Conversion failures and Python exception
text belong to the runtime layer.
-/

/-- Exact-rational semantics of `_validate_weights`. Rationals rule out NaN
and infinities; list length and sign/total errors remain executable outcomes. -/
def pythonNormalizeWeights (expected : ℕ) (weights : List ℚ) :
    Except ℕ (List ℚ) :=
  if weights.length != expected then
    .error 0
  else if weights.any (fun weight => decide (weight < 0)) then
    .error 1
  else if weights.sum ≤ 0 then
    .error 2
  else
    .ok (weights.map fun weight => weight / weights.sum)

/-- Finite rational division distributes over the sum for a shared denominator.
-/
private theorem list_sum_map_div (weights : List ℚ) (denominator : ℚ) :
    (weights.map fun weight => weight / denominator).sum =
      weights.sum / denominator := by
  induction weights with
  | nil => simp
  | cons weight weights ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      ring

/-- The validator's complete result always either reports an explicit error
or returns normalized weights summing exactly to one. This theorem analyzes
the actual executable function; it has no validity-record premise. -/
theorem pythonNormalizeWeights_outcome (expected : ℕ) (weights : List ℚ) :
    match pythonNormalizeWeights expected weights with
    | .error _ => True
    | .ok normalized => normalized.sum = 1 := by
  cases hresult : pythonNormalizeWeights expected weights with
  | error err => trivial
  | ok normalized =>
      simp only [pythonNormalizeWeights] at hresult
      split at hresult
      · contradiction
      · split at hresult
        · contradiction
        · split at hresult
          · contradiction
          · injection hresult with hnormalized
            subst normalized
            simp only
            rw [list_sum_map_div]
            have hpositive : 0 < weights.sum := by linarith
            field_simp

/-- Concrete normalized nonuniform weights from the source's weighted branch. -/
theorem pythonNormalizeWeights_nonuniform_fixture :
    pythonNormalizeWeights 2 [2, 6] = .ok [1 / 4, 3 / 4] := by
  norm_num [pythonNormalizeWeights]

/-- Length validation is performed before the value checks, matching source
branch order even when the supplied entries are negative. -/
theorem pythonNormalizeWeights_length_error_precedes_value_error :
    pythonNormalizeWeights 3 [-1, 2] = .error 0 := by
  norm_num [pythonNormalizeWeights]

/-- Negative entries are rejected before total normalization. -/
theorem pythonNormalizeWeights_negative_fixture :
    pythonNormalizeWeights 2 [-1, 2] = .error 1 := by
  norm_num [pythonNormalizeWeights]

/-- A zero total is rejected rather than divided through. -/
theorem pythonNormalizeWeights_zero_total_fixture :
    pythonNormalizeWeights 2 [0, 0] = .error 2 := by
  norm_num [pythonNormalizeWeights]

/-! ### Coordinatewise interpolation used by the source's path methods

After input validation and transport-plan construction succeed, both source
methods discard the plan and linearly blend corresponding array entries. The
following finite rational model proves that implemented formula and its
endpoints; it does not assert optimal-transport geodesic or McCann properties.
-/

/-- Entrywise affine interpolation of two equally shaped finite states. -/
def pythonLinearInterpolation {rows columns : ℕ} (time : ℚ)
    (source target : Matrix (Fin rows) (Fin columns) ℚ) :
    Matrix (Fin rows) (Fin columns) ℚ :=
  fun i j => (1 - time) * source i j + time * target i j

/-- At time zero, the source interpolation formula returns its first state. -/
theorem pythonLinearInterpolation_at_zero {rows columns : ℕ}
    (source target : Matrix (Fin rows) (Fin columns) ℚ) :
    pythonLinearInterpolation 0 source target = source := by
  funext i j
  simp [pythonLinearInterpolation]

/-- At time one, the source interpolation formula returns its second state. -/
theorem pythonLinearInterpolation_at_one {rows columns : ℕ}
    (source target : Matrix (Fin rows) (Fin columns) ℚ) :
    pythonLinearInterpolation 1 source target = target := by
  funext i j
  simp [pythonLinearInterpolation]

/-- The source `geodesic` method's exact-rational sample at the indexed
`linspace` time. `Fin (steps + 2)` includes both endpoints. -/
def pythonGeodesicState {steps rows columns : ℕ}
    (index : Fin (steps + 2))
    (source target : Matrix (Fin rows) (Fin columns) ℚ) :
    Matrix (Fin rows) (Fin columns) ℚ :=
  pythonLinearInterpolation
    ((index.val : ℚ) / (steps + 1 : ℚ)) source target

/-- The first indexed path state is exactly the source state. -/
theorem pythonGeodesicState_start {steps rows columns : ℕ}
    (source target : Matrix (Fin rows) (Fin columns) ℚ) :
    pythonGeodesicState (steps := steps) (rows := rows) (columns := columns)
      ⟨0, by omega⟩ source target = source := by
  change pythonLinearInterpolation (0 / (steps + 1 : ℚ)) source target = source
  rw [zero_div]
  exact pythonLinearInterpolation_at_zero source target

/-- The final indexed path state is exactly the target state. -/
theorem pythonGeodesicState_end {steps rows columns : ℕ}
    (source target : Matrix (Fin rows) (Fin columns) ℚ) :
    pythonGeodesicState (steps := steps) (rows := rows) (columns := columns)
      ⟨steps + 1, by omega⟩ source target = target := by
  change pythonLinearInterpolation
    ((↑(steps + 1) : ℚ) / (steps + 1 : ℚ)) source target = target
  have hcast : (↑(steps + 1) : ℚ) = (steps : ℚ) + 1 := by
    norm_cast
  rw [hcast]
  have hdenom : (steps : ℚ) + 1 ≠ 0 := by positivity
  rw [div_self hdenom, pythonLinearInterpolation_at_one]

/-- Uniform default weights sum to one. -/
theorem defaultWeights_sum (states : ℕ) :
    (∑ i : Fin (states + 2), defaultWeights states i) = 1 := by
  simp [defaultWeights]
  field_simp

/-- Constant position arrays are fixed by the stacked averaging operation. -/
theorem stackedPositionMean_const {states samples dimensions : ℕ}
    (value : Fin dimensions → ℚ) :
    stackedPositionMean (states := states) (samples := samples)
      (dimensions := dimensions) (fun _ _ j => value j) = value := by
  funext j
  simp [stackedPositionMean]
  field_simp

/-- Stacked averaging preserves pointwise addition of position arrays. -/
theorem stackedPositionMean_add {states samples dimensions : ℕ}
    (left right : Fin (states + 2) → Fin (samples + 1) →
      Fin dimensions → ℚ) :
    stackedPositionMean (fun s k j => left s k j + right s k j) =
      fun j => stackedPositionMean left j + stackedPositionMean right j := by
  funext j
  simp only [stackedPositionMean, Finset.sum_add_distrib]
  ring

/-- The default algorithm's output weight vector has total mass one for every
input position array. -/
theorem pythonDefaultBarycenter_weight_mass {states samples dimensions : ℕ}
    (data : Fin (states + 2) → Fin (samples + 1) →
      Fin dimensions → ℚ) :
    (∑ i : Fin (states + 2), (pythonDefaultBarycenter data).1 i) = 1 := by
  simp [pythonDefaultBarycenter, defaultWeights]
  field_simp

/-- Exact one-dimensional instance from point states at 0 and 4. The Python
result's `barycenter` field is the normalized state-weight vector, while its
`positions` field is the arithmetic mean location 2. -/
def twoPointExample : Fin 2 → Fin 1 → Fin 1 → ℚ :=
  fun s _ _ => if s.val = 0 then 0 else 4

/-- The two-state array at positions zero and four returns equal weights and
the arithmetic mean position two. -/
theorem twoPointExample_output_fields :
    (pythonDefaultBarycenter twoPointExample).1 0 = 1 / 2 ∧
    (pythonDefaultBarycenter twoPointExample).1 1 = 1 / 2 ∧
    (pythonDefaultBarycenter twoPointExample).2 0 = 2 := by
  norm_num [pythonDefaultBarycenter, twoPointExample, defaultWeights,
    stackedPositionMean, Fin.sum_univ_succ]

/-- For the fixed-shape two-state example, the field named `barycenter` is
not the single arithmetic mean position returned separately by the routine. -/
theorem twoPointExample_field_mismatch :
    (pythonDefaultBarycenter twoPointExample).1 0 ≠
      (pythonDefaultBarycenter twoPointExample).2 0 := by
  norm_num [pythonDefaultBarycenter, twoPointExample, defaultWeights,
    stackedPositionMean, Fin.sum_univ_succ]

end InfoGeometry.Categorical.AgentWassersteinGeometry.PythonPort

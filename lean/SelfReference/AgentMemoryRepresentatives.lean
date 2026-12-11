/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import SelfReference.AgentMemoryPythonPort

set_option autoImplicit false

/-!
# Exact finite semantics for agent-memory representative indices

This owner models the pinned `_find_representative_indices` loop after an
analyzer has supplied its finite distance matrix and persistence coordinates.
The arithmetic carrier is `ℚ`; conversion from NumPy `float64`, Ripser's
diagrams, and SciPy's distance matrix is outside this owner. Empty clouds are
rejected explicitly, matching the public analyzer's nonempty-input check.
-/

namespace SelfReference.AgentMemoryPythonPort

/-- Stable first-occurrence deduplication, matching `list(dict.fromkeys(xs))`
for the finite integer candidate lists used by the H0 branch. -/
def pythonStableUnique {α : Type} [DecidableEq α] : List α → List α
  := List.eraseDups

/-- The pinned helper's exact-rational representative selector. The input
matrix is the distance table already computed by the analyzer; in H0 only the
upper-triangular entries are inspected, as in the Python nested loops. The
H2 threshold `outside > n * 0.3` is represented by its exact rational
inequality `10 * outside > 3 * n`. -/
private def pythonFindRepresentativeIndicesPositive (n dimension : ℕ)
    (birth death : ℚ) (distances : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) :
    List (Fin (n + 1)) :=
  let points : List (Fin (n + 1)) := List.finRange (n + 1)
  let first : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  if dimension = 0 then
    let candidates := points.flatMap fun i => points.flatMap fun j =>
      if i.val < j.val ∧ distances i j ≤ birth * (11 / 10 : ℚ) then
        [i, j]
      else []
    let unique := pythonStableUnique candidates
    if unique.isEmpty then [first] else unique.take 5
  else if dimension = 1 then
    let candidates := points.filter fun i =>
      2 ≤ (points.filter fun j =>
        decide (i ≠ j ∧ birth ≤ distances i j ∧ distances i j ≤ death)).length
    if candidates.isEmpty then [first] else candidates.take 8
  else if dimension = 2 then
    let candidates := points.filter fun i =>
      let outside := (points.filter fun j => decide (i ≠ j ∧ birth < distances i j)).length
      3 * (n + 1) < 10 * outside
    if candidates.isEmpty then [first] else candidates.take 6
  else points.take 3

/-- Exact-rational finite model of `_find_representative_indices`. The public
analyzer rejects empty clouds; the dependent result type makes all successful
indices valid `Fin n` values without caller-supplied bounds. -/
def pythonFindRepresentativeIndices {n : ℕ}
    (dimension : ℕ) (birth death : ℚ)
    (distances : Matrix (Fin n) (Fin n) ℚ) : Except Unit (List (Fin n)) :=
  match n with
  | 0 => .error ()
  | n + 1 => .ok (pythonFindRepresentativeIndicesPositive n dimension birth death distances)

private def representativeFixtureDistances : Matrix (Fin 4) (Fin 4) ℚ :=
  fun i j => if i = j then 0 else 2

/-- H0 fixture: every upper-triangular pair is within the `1.1 * birth`
threshold, so stable first-occurrence deduplication returns all four points. -/
theorem pythonFindRepresentativeIndices_h0_fixture :
    pythonFindRepresentativeIndices 0 2 3 representativeFixtureDistances =
      .ok [0, 1, 2, 3] := by
  norm_num [pythonFindRepresentativeIndices, pythonFindRepresentativeIndicesPositive,
    representativeFixtureDistances, pythonStableUnique, List.eraseDups,
    List.eraseDupsBy, List.eraseDupsBy.loop, List.finRange]

/-- H0 fallback: no pair lies below `1.1 * birth`, so the source helper
returns the first point. -/
theorem pythonFindRepresentativeIndices_h0_fallback_fixture :
    pythonFindRepresentativeIndices 0 1 1 representativeFixtureDistances =
      .ok [0] := by
  norm_num [pythonFindRepresentativeIndices, pythonFindRepresentativeIndicesPositive,
    representativeFixtureDistances, pythonStableUnique, List.eraseDups,
    List.eraseDupsBy, List.eraseDupsBy.loop, List.finRange]

/-- H1 fixture: every point has at least two other points in the closed
birth/death distance interval, so the first eight candidate slots are kept. -/
theorem pythonFindRepresentativeIndices_h1_fixture :
    pythonFindRepresentativeIndices 1 1 2 representativeFixtureDistances =
      .ok [0, 1, 2, 3] := by
  norm_num [pythonFindRepresentativeIndices, representativeFixtureDistances,
    pythonFindRepresentativeIndicesPositive, List.finRange]

/-- H1 fallback: no distance belongs to the closed persistence interval. -/
theorem pythonFindRepresentativeIndices_h1_fallback_fixture :
    pythonFindRepresentativeIndices 1 3 4 representativeFixtureDistances =
      .ok [0] := by
  norm_num [pythonFindRepresentativeIndices, representativeFixtureDistances,
    pythonFindRepresentativeIndicesPositive, List.finRange]

/-- H2 fixture: each point has three neighbors outside the birth radius, and
`10*3 > 3*4` is the exact-rational form of the source's `3 > 4*0.3` test. -/
theorem pythonFindRepresentativeIndices_h2_fixture :
    pythonFindRepresentativeIndices 2 1 3 representativeFixtureDistances =
      .ok [0, 1, 2, 3] := by
  norm_num [pythonFindRepresentativeIndices, representativeFixtureDistances,
    pythonFindRepresentativeIndicesPositive, List.finRange]

/-- H2 fallback: all off-diagonal distances are at or below birth, so no
point passes the strict outside-radius count. -/
theorem pythonFindRepresentativeIndices_h2_fallback_fixture :
    pythonFindRepresentativeIndices 2 3 4 representativeFixtureDistances =
      .ok [0] := by
  norm_num [pythonFindRepresentativeIndices, representativeFixtureDistances,
    pythonFindRepresentativeIndicesPositive, List.finRange]

/-- Higher-dimensional fallback: return the first at most three points. -/
theorem pythonFindRepresentativeIndices_higher_dimension_fixture :
    pythonFindRepresentativeIndices 3 1 2 representativeFixtureDistances =
      .ok [0, 1, 2] := by
  norm_num [pythonFindRepresentativeIndices, representativeFixtureDistances,
    pythonFindRepresentativeIndicesPositive, List.finRange]

/-- The selector returns a deterministic error for an empty cloud rather
than manufacturing the source helper's fallback index zero outside its
public analyzer's validated input domain. -/
theorem pythonFindRepresentativeIndices_empty_error
    (dimension : ℕ) (birth death : ℚ)
    (distances : Matrix (Fin 0) (Fin 0) ℚ) :
    pythonFindRepresentativeIndices dimension birth death distances = .error () := by
  simp [pythonFindRepresentativeIndices]

end SelfReference.AgentMemoryPythonPort

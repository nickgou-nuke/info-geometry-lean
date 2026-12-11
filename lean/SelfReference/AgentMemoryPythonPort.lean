/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Streaming.CausalMemory

set_option autoImplicit false

/-!
# Lean semantics for the agent-memory-topology Python API

This module ports bounded deterministic semantics of the public
`agent-memory-topology` Python API: relationship validation, bitemporal
visibility, predicate-filtered query, directional neighbor selection,
identity-token retraction semantics, feature validation and filters, plus the
exact-rational arithmetic core of the pinned persistence-diagram comparator.
The relationship and feature subset was initially transcribed from an external
v0.2.0 source copy with recorded SHA-256
`7150c9918ee2aa973889cc37d38f9e40ee55f7d940f8b5e1c345830887d1011b`; that copy
is not vendored here, so the digest is provenance metadata, not replayable
evidence. The comparator definitions below are separately aligned to commit
`0f6ffef0aadc20855f08ce16b6fe70d18446a368` at
`https://github.com/Kubo-cmd/agent-memory-topology/blob/0f6ffef0aadc20855f08ce16b6fe70d18446a368/agent_memory_topology.py`.

Timestamps here are discrete UTC instants (`Nat`). A Python `datetime` to
`Nat` codec, runtime assignment of identity tokens to Python object references,
arbitrary attribute freezing, NumPy/Ripser execution, floating-point
refinement of comparator and compression arithmetic, Mapper,
streaming/vector-store adapters, and package/runtime refinement are separate
interfaces and are not claimed by this module. The exact-rational
compression-index core mirrors the topological/diversity/hybrid branches after
analyzer outputs are supplied; it does not prove that the external numerical
outputs correspond to embedding rows. `SelfReference.AgentMemoryTopology` has a related stable-ID ledger
for agent transitions; this module does not claim a representation theorem
between that payload type and semantic relationships. Existing Rips and
homology owners remain the owners of those mathematical constructions.
-/

namespace SelfReference.AgentMemoryPythonPort

open InfoGeometry.Streaming.CausalMemory

/-- A finite birth/death pair returned in a persistence diagram. -/
local notation "PythonDiagramPoint" => ℚ × ℚ

/-- The source Python comparator first discards rows containing a non-finite
coordinate. `none` is the Lean adapter representation of such a discarded
row; decoding NumPy values into this carrier remains an external obligation. -/
local notation "PythonDiagramRow" => Option PythonDiagramPoint

/-- The exact rational analogue of the source's finite-row lifetime
extraction followed by ascending sort. -/
def pythonPersistenceLifetimes (diagram : List PythonDiagramRow) : List ℚ :=
  ((diagram.filterMap id).map fun point => point.2 - point.1).mergeSort
    (fun left right => decide (left ≤ right))

/-- Zero-pad two already sorted lifetime lists to their common maximum length
and compute their mean absolute coordinate difference. This models the
deterministic arithmetic core of the Python comparator over exact rationals. -/
def paddedLifetimeDistance (left right : List ℚ) : ℚ :=
  let length := max left.length right.length
  if length = 0 then 0 else
    (∑ index ∈ Finset.range length,
      |left[index]?.getD 0 - right[index]?.getD 0|) / (length : ℚ)

/-- One source comparator dimension contributes only when both raw diagrams
and both finite-row subdiagrams are nonempty. -/
def pythonDimensionDistance
    (left right : Option (List PythonDiagramRow)) : Option ℚ :=
  match left, right with
  | some leftDiagram, some rightDiagram =>
      if leftDiagram.isEmpty || rightDiagram.isEmpty then none else
      let leftLifetimes := pythonPersistenceLifetimes leftDiagram
      let rightLifetimes := pythonPersistenceLifetimes rightDiagram
      if leftLifetimes.isEmpty || rightLifetimes.isEmpty then none else
        some (paddedLifetimeDistance leftLifetimes rightLifetimes)
  | _, _ => none

/-- Aggregate dimension distances by the Python routine's arithmetic mean,
returning zero when no dimension contributes. Zipping models the source's
joint `dim < len(diagrams1) and dim < len(diagrams2)` guard. -/
def pythonMean (values : List ℚ) : ℚ :=
  if values.isEmpty then 0 else values.sum / (values.length : ℚ)

/-- Deterministic exact-rational core of `MemoryTopologyAnalyzer.compare`.
It starts from the per-dimension diagrams produced by the external analyzer;
it processes precisely dimensions `0` through `maxDimension`, as the Python
loop does. This definition does not model NumPy/Ripser or floating-point
rounding. -/
def pythonCompareDiagrams (maxDimension : Nat)
    (left right : List (Option (List PythonDiagramRow))) : ℚ :=
  pythonMean (((left.zip right).take (maxDimension + 1)).filterMap
    fun (leftDim, rightDim) =>
    pythonDimensionDistance leftDim rightDim)

/-- Mean absolute distance between the zero-padded lifetime samples is
nonnegative. -/
theorem paddedLifetimeDistance_nonneg (left right : List ℚ) :
    0 ≤ paddedLifetimeDistance left right := by
  unfold paddedLifetimeDistance
  by_cases hlength : max left.length right.length = 0
  · simp [hlength]
  · rw [if_neg hlength]
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro index hindex
      exact abs_nonneg _
    · exact Nat.cast_nonneg _

/-- Comparing a sorted lifetime list with itself has exact distance zero. -/
theorem paddedLifetimeDistance_self (values : List ℚ) :
    paddedLifetimeDistance values values = 0 := by
  unfold paddedLifetimeDistance
  by_cases hlength : values.length = 0
  · simp [hlength]
  · simp [hlength]

/-- Source-shaped fixture: the shorter persistence list is padded by zero,
so `mean(|2 - 1|, |3 - 0|) = 2`. -/
theorem paddedLifetimeDistance_zeroPadding_fixture :
    paddedLifetimeDistance [2, 3] [1] = 2 := by
  have h0 : (([2, 3] : List ℚ)[0]?.getD 0) = 2 := by rfl
  have h1 : (([2, 3] : List ℚ)[1]?.getD 0) = 3 := by rfl
  have h0' : (([1] : List ℚ)[0]?.getD 0) = 1 := by rfl
  have h1' : (([1] : List ℚ)[1]?.getD 0) = 0 := by rfl
  norm_num [paddedLifetimeDistance, Finset.sum_range_succ, h0, h1, h0', h1']

/-- Every dimension that contributes to a self-comparison contributes exactly
zero; dimensions rejected by the source guards remain absent. -/
theorem pythonDimensionDistance_self
    (diagram : Option (List PythonDiagramRow)) (distance : ℚ)
    (hcontributes : pythonDimensionDistance diagram diagram = some distance) :
    distance = 0 := by
  cases diagram with
  | none => simp [pythonDimensionDistance] at hcontributes
  | some rows =>
      by_cases hraw : rows.isEmpty
      · simp [pythonDimensionDistance, hraw] at hcontributes
      · by_cases hfinite : (pythonPersistenceLifetimes rows).isEmpty
        · simp [pythonDimensionDistance, hraw, hfinite] at hcontributes
        · simp [pythonDimensionDistance, hraw, hfinite,
            paddedLifetimeDistance_self] at hcontributes
          simpa using hcontributes.symm

/-- Every contributing dimension distance is nonnegative. -/
theorem pythonDimensionDistance_nonneg
    (left right : Option (List PythonDiagramRow)) (distance : ℚ)
    (h : pythonDimensionDistance left right = some distance) : 0 ≤ distance := by
  cases left with
  | none => simp [pythonDimensionDistance] at h
  | some leftRows =>
      cases right with
      | none => simp [pythonDimensionDistance] at h
      | some rightRows =>
          by_cases hraw : leftRows.isEmpty || rightRows.isEmpty
          · simp [pythonDimensionDistance, hraw] at h
          · by_cases hlife : (pythonPersistenceLifetimes leftRows).isEmpty ||
                (pythonPersistenceLifetimes rightRows).isEmpty
            · simp [pythonDimensionDistance, hraw, hlife] at h
            · simp [pythonDimensionDistance, hraw, hlife] at h
              rw [← h]
              exact paddedLifetimeDistance_nonneg _ _

/-- The exact-rational comparator core is nonnegative, regardless of which
dimensions are omitted by the source's finite-diagram guards. -/
theorem pythonCompareDiagrams_nonneg
    (maxDimension : Nat) (left right : List (Option (List PythonDiagramRow))) :
    0 ≤ pythonCompareDiagrams maxDimension left right := by
  unfold pythonCompareDiagrams pythonMean
  let values := (((left.zip right).take (maxDimension + 1)).filterMap
    fun (leftDim, rightDim) => pythonDimensionDistance leftDim rightDim)
  change 0 ≤ (if values.isEmpty then 0 else values.sum / (values.length : ℚ))
  by_cases hempty : values.isEmpty
  · simp [hempty]
  · rw [if_neg hempty]
    have hsum : 0 ≤ values.sum := by
      apply List.sum_nonneg
      intro value hvalue
      change value ∈ (((left.zip right).take (maxDimension + 1)).filterMap
        fun (leftDim, rightDim) => pythonDimensionDistance leftDim rightDim) at hvalue
      simp only [List.mem_filterMap] at hvalue
      rcases hvalue with ⟨pair, _, heq⟩
      cases pair with
      | mk leftDim rightDim =>
          exact pythonDimensionDistance_nonneg leftDim rightDim value heq
    exact div_nonneg hsum (Nat.cast_nonneg _)

/-- Finite persistence-feature data `(dimension, birth, death, persistence, indices, label)`
returned by the Python analyzer. Rational coordinates provide an exact mathematical
carrier; a NumPy `float64` decoder must separately certify its conversion before
this model can be called a runtime refinement. -/
local notation "TopologicalFeature" => Nat × ℚ × ℚ × ℚ × List Nat × String

private def featDimension (f : TopologicalFeature) : Nat := f.1
private def featBirth (f : TopologicalFeature) : ℚ := f.2.1
private def featDeath (f : TopologicalFeature) : ℚ := f.2.2.1
private def featPersistence (f : TopologicalFeature) : ℚ := f.2.2.2.1
private def featIndices (f : TopologicalFeature) : List Nat := f.2.2.2.2.1

/-- Accumulate a feature's persistence at an index, preserving the insertion
order used by Python dictionaries. If the key already exists, its score is
updated in place; otherwise it is appended. -/
def addPythonFeatureScore (scores : List (Nat × ℚ)) (index : Nat)
    (persistence : ℚ) : List (Nat × ℚ) :=
  match scores with
  | [] => [(index, persistence)]
  | (key, score) :: rest =>
      if key = index then (key, score + persistence) :: rest
      else (key, score) :: addPythonFeatureScore rest index persistence

/-- Updating a score changes no keys and inserts exactly the requested key. -/
theorem addPythonFeatureScore_mem_keys
    (scores : List (Nat × ℚ)) (index key : Nat) (persistence : ℚ) :
    key ∈ (addPythonFeatureScore scores index persistence).map Prod.fst ↔
      key ∈ scores.map Prod.fst ∨ key = index := by
  induction scores with
  | nil => simp [addPythonFeatureScore]
  | cons head rest ih =>
      rcases head with ⟨oldKey, oldScore⟩
      by_cases hkey : oldKey = index
      · subst oldKey
        simp [addPythonFeatureScore]
        tauto
      · simp [addPythonFeatureScore, hkey, ih, or_assoc]

/-- Score accumulation preserves uniqueness of dictionary keys. -/
theorem addPythonFeatureScore_preserves_nodup
    (scores : List (Nat × ℚ)) (index : Nat) (persistence : ℚ)
    (hnodup : scores.map Prod.fst |>.Nodup) :
    (addPythonFeatureScore scores index persistence).map Prod.fst |>.Nodup := by
  induction scores with
  | nil => simp [addPythonFeatureScore]
  | cons head rest ih =>
      rcases head with ⟨oldKey, oldScore⟩
      rcases List.nodup_cons.mp hnodup with ⟨hhead, htail⟩
      by_cases hkey : oldKey = index
      · subst oldKey
        dsimp [addPythonFeatureScore]
        split
        · change (index :: rest.map Prod.fst).Nodup
          exact List.nodup_cons.mpr ⟨hhead, htail⟩
        · simp_all
      · simp only [addPythonFeatureScore, if_neg hkey, List.map_cons]
        have hnot : oldKey ∉ (addPythonFeatureScore rest index persistence).map Prod.fst := by
          intro hmem
          have hmem' := (addPythonFeatureScore_mem_keys rest index oldKey persistence).mp hmem
          rcases hmem' with hmemRest | heq
          · exact hhead hmemRest
          · exact hkey heq
        change (oldKey :: (addPythonFeatureScore rest index persistence).map Prod.fst).Nodup
        exact List.nodup_cons.mpr ⟨hnot, ih htail⟩

/-- Folding the source score updates over a feature's index list preserves
unique score keys, starting from any key-unique accumulator. -/
theorem pythonFeatureIndexFold_preserves_nodup
    (indices : List Nat) (persistence : ℚ) (scores : List (Nat × ℚ))
    (hnodup : scores.map Prod.fst |>.Nodup) :
    (indices.foldl (fun scores index =>
      addPythonFeatureScore scores index persistence) scores).map Prod.fst |>.Nodup := by
  induction indices generalizing scores with
  | nil => simpa
  | cons index rest ih =>
      simp only [List.foldl_cons]
      apply ih
      exact addPythonFeatureScore_preserves_nodup scores index persistence hnodup

/-- Folding feature records preserves unique score keys, starting from any
key-unique accumulator. -/
theorem pythonFeatureFold_preserves_nodup
    (features : List TopologicalFeature) (scores : List (Nat × ℚ))
    (hnodup : scores.map Prod.fst |>.Nodup) :
    (features.foldl (fun scores feature =>
      (featIndices feature).foldl (fun scores index =>
        addPythonFeatureScore scores index (featPersistence feature)) scores) scores).map
        Prod.fst |>.Nodup := by
  induction features generalizing scores with
  | nil => simpa
  | cons feature rest ih =>
      simp only [List.foldl_cons]
      apply ih
      exact pythonFeatureIndexFold_preserves_nodup (featIndices feature)
        (featPersistence feature) scores hnodup

/-- The source `topological` compressor's exact-rational score table. Feature
indices are traversed in source order; repeated indices accumulate the
corresponding persistence values. -/
def pythonTopologicalScores (features : List TopologicalFeature) :
    List (Nat × ℚ) :=
  features.foldl (fun scores feature =>
    (featIndices feature).foldl (fun scores index =>
      addPythonFeatureScore scores index (featPersistence feature)) scores) []

/-- The pinned source's feature-score table has one row per distinct memory
index, proved constructively from the empty accumulator. -/
theorem pythonTopologicalScores_keys_nodup (features : List TopologicalFeature) :
    (pythonTopologicalScores features).map Prod.fst |>.Nodup := by
  unfold pythonTopologicalScores
  exact pythonFeatureFold_preserves_nodup features [] (by simp)

/-- Deterministic score ordering for the source's stable descending sort.
The list order in `pythonTopologicalScores` breaks equal-score ties. -/
def pythonTopologicalSelect (features : List TopologicalFeature)
    (nKeep : Nat) : List Nat :=
  if features.isEmpty then List.range nKeep else
    ((pythonTopologicalScores features).mergeSort
      (fun left right => decide (right.2 ≤ left.2))).map Prod.fst |>.take nKeep

local notation "PythonCompressionError" => Sum (Fin 3) (Sum Nat String)

private def errInvalidKeepRatio : PythonCompressionError := Sum.inl 0
private def errEmptyMemoryInput : PythonCompressionError := Sum.inl 1
private def errZeroDiversityKeepCount : PythonCompressionError := Sum.inl 2
private def errIndexOutOfBounds (index : Nat) : PythonCompressionError := Sum.inr (Sum.inl index)
private def errUnknownStrategy (name : String) : PythonCompressionError := Sum.inr (Sum.inr name)

/-- Source-level compression strategy tags (`0 = topological`, `1 = diversity`, `2 = hybrid`). -/
local notation "PythonCompressionStrategy" => Fin 3

private def stratTopological : PythonCompressionStrategy := 0
private def stratDiversity : PythonCompressionStrategy := 1
private def stratHybrid : PythonCompressionStrategy := 2

/-- Parse the three strategy strings accepted by the pinned Python method;
every other string produces its explicit `ValueError` semantic. -/
def parsePythonCompressionStrategy (name : String) :
    Except PythonCompressionError PythonCompressionStrategy :=
  if name = "topological" then .ok stratTopological
  else if name = "diversity" then .ok stratDiversity
  else if name = "hybrid" then .ok stratHybrid
  else .error (errUnknownStrategy name)

/-- Exact-rational analogue of the public Python `keep_ratio` check and
`max(1, int(n_memories * keep_ratio))` rule. The input adapter must establish
that a Python binary float decodes to this rational with the same branch and
floor result before claiming runtime correspondence. -/
noncomputable def pythonMemoryKeepCount (memoryCount : Nat) (keepRatio : ℚ) :
    Except PythonCompressionError Nat :=
  if 0 < keepRatio ∧ keepRatio ≤ 1 then
    .ok (max 1 (Int.toNat (Int.floor ((memoryCount : ℝ) * (keepRatio : ℝ)))))
  else .error errInvalidKeepRatio

/-- Every successful keep-count computation requests at least one entry,
matching the source's `max(1, ...)` even for an empty memory set. -/
theorem pythonMemoryKeepCount_pos (memoryCount : Nat) (keepRatio : ℚ)
    (nKeep : Nat) (hcount : pythonMemoryKeepCount memoryCount keepRatio = .ok nKeep) :
    0 < nKeep := by
  unfold pythonMemoryKeepCount at hcount
  split at hcount
  · cases hcount
    exact lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
  · simp at hcount

/-- Pure index selection after the Python helper's `n_keep > 0` division
boundary has been checked. Equal births use Lean's stable merge-sort order;
the pinned NumPy `argsort` call does not promise that same tie order. -/
private def pythonDiversitySelectCore (births0 : List ℚ) (stride nKeep : Nat) : List Nat :=
  if births0.isEmpty then List.range nKeep else
    let ordered := (births0.zipIdx).mergeSort
      (fun left right => decide (left.1 ≤ right.1)) |>.map Prod.snd
    (ordered.zipIdx.filterMap fun (index, position) =>
      if position % stride = 0 then some index else none).take nKeep

/-- The source helper returns the first `nKeep` indices for an empty H0
diagram. For a nonempty diagram it divides by `nKeep`; Python raises when that
count is zero, so the Lean semantics returns an explicit error instead of
silently inheriting natural-number division-by-zero behavior. -/
def pythonDiversitySelect (births0 : List ℚ) (nKeep : Nat) :
    Except PythonCompressionError (List Nat) :=
  if births0.isEmpty then .ok (List.range nKeep)
  else if nKeep = 0 then .error errZeroDiversityKeepCount
  else .ok (pythonDiversitySelectCore births0
    (max 1 (births0.length / nKeep)) nKeep)

/-- The source `hybrid` mode combines half the requested count from the
topological selector with the remainder from diversity, sorts the set of
indices in ascending order, and truncates to `nKeep`. -/
noncomputable def pythonHybridSelect (features : List TopologicalFeature)
    (births0 : List ℚ) (nKeep : Nat) : Except PythonCompressionError (List Nat) := do
  let topological := pythonTopologicalSelect features (nKeep / 2)
  let diverse ← pythonDiversitySelect births0 (nKeep - topological.length)
  pure (((topological ++ diverse).toFinset).toList.take nKeep)

/-- Public compression-index semantics after the external embedding analyzer
has produced exact-rational feature and H0-birth data. Full retention bypasses
both selectors exactly as the source does; this function returns indices only
and does not claim that the external numerical arrays are refined. -/
noncomputable def pythonCompressIndices (memoryCount : Nat) (keepRatio : ℚ)
    (strategyName : String) (features : List TopologicalFeature)
    (births0 : List ℚ) : Except PythonCompressionError (List Nat) :=
  match pythonMemoryKeepCount memoryCount keepRatio with
  | .error error => .error error
  | .ok nKeep =>
      if memoryCount = 0 then .error errEmptyMemoryInput
      else if nKeep ≥ memoryCount then .ok (List.range memoryCount)
      else
        match parsePythonCompressionStrategy strategyName with
        | .error error => .error error
        | .ok strat =>
            if strat = stratTopological then .ok (pythonTopologicalSelect features nKeep)
            else if strat = stratDiversity then pythonDiversitySelect births0 nKeep
            else pythonHybridSelect features births0 nKeep

/-- Resolve a Python-selected list of row indices against the actual memory
list. Invalid indices become an explicit error, matching the failure that the
outer Python method would raise while indexing its embedding/memory array. -/
def pythonGatherRows {α : Type} (rows : List α) : List Nat →
    Except PythonCompressionError (List α)
  | [] => .ok []
  | index :: indices =>
      match rows[index]? with
      | none => .error (errIndexOutOfBounds index)
      | some row =>
          match pythonGatherRows rows indices with
          | .error error => .error error
          | .ok selected => .ok (row :: selected)

/-- Every row-gather operation either returns rows or identifies an invalid
selected index. The first failing index is produced by induction, not assumed
as an input invariant. -/
theorem pythonGatherRows_outcome {α : Type} (rows : List α)
    (indices : List Nat) :
    (∃ index, pythonGatherRows rows indices = .error (errIndexOutOfBounds index)) ∨
    ∃ selected, pythonGatherRows rows indices = .ok selected := by
  induction indices with
  | nil => exact Or.inr ⟨[], rfl⟩
  | cons index rest ih =>
      cases hindex : rows[index]? with
      | none => exact Or.inl ⟨index, by simp [pythonGatherRows, hindex]⟩
      | some row =>
          rcases ih with ⟨bad, hbad⟩ | ⟨selected, hselected⟩
          · exact Or.inl ⟨bad, by simp [pythonGatherRows, hindex, hbad]⟩
          · exact Or.inr ⟨row :: selected, by
              simp [pythonGatherRows, hindex, hselected]⟩

/-- The upstream operation returns selected rows, not just the intermediate
indices. The count is derived from the actual list, so callers cannot pass a
separate count that disagrees with the memory carrier. -/
noncomputable def pythonCompressRows {α : Type} (rows : List α)
    (keepRatio : ℚ) (strategyName : String)
    (features : List TopologicalFeature) (births0 : List ℚ) :
    Except PythonCompressionError (List α) :=
  match pythonCompressIndices rows.length keepRatio strategyName features births0 with
  | .error error => .error error
  | .ok indices => pythonGatherRows rows indices

/-- A single out-of-range selection is reported exactly as an indexing error. -/
theorem pythonGatherRows_single_outOfBounds {α : Type} (rows : List α)
    (index : Nat) (hindex : rows[index]? = none) :
    pythonGatherRows rows [index] = .error (errIndexOutOfBounds index) := by
  simp [pythonGatherRows, hindex]

/-- Successful row gathering returns one row for every selected index. -/
theorem pythonGatherRows_success_length {α : Type} (rows : List α)
    (indices : List Nat) (selected : List α)
    (hselect : pythonGatherRows rows indices = .ok selected) :
    selected.length = indices.length := by
  induction indices generalizing selected with
  | nil =>
      simp [pythonGatherRows] at hselect
      subst selected
      rfl
  | cons index rest ih =>
      simp only [pythonGatherRows] at hselect
      cases hindex : rows[index]? with
      | none => simp [hindex] at hselect
      | some row =>
          simp only [hindex] at hselect
          cases htail : pythonGatherRows rows rest with
          | error error => simp [htail] at hselect
          | ok tail =>
              simp only [htail, Except.ok.injEq] at hselect
              cases hselect
              simp only [List.length_cons]
              exact congrArg Nat.succ (ih tail htail)

/-- A nonempty H0 diagram selector succeeds for every positive requested
count; the public count constructor supplies this positivity constructively. -/
theorem pythonDiversitySelect_succeeds_of_pos (births0 : List ℚ)
    (nKeep : Nat) (hn : 0 < nKeep) :
    ∃ indices, pythonDiversitySelect births0 nKeep = .ok indices := by
  unfold pythonDiversitySelect
  by_cases hempty : births0.isEmpty
  · simp [hempty]
  · simp [hempty, Nat.ne_of_gt hn]

/-- Topological compression never returns more than the requested number of
indices, including the no-feature fallback. -/
theorem pythonTopologicalSelect_length_le
    (features : List TopologicalFeature) (nKeep : Nat) :
    (pythonTopologicalSelect features nKeep).length ≤ nKeep := by
  unfold pythonTopologicalSelect
  split
  · simp
  · simp only [List.length_take]
    exact Nat.min_le_left _ _

/-- The hybrid split always leaves a positive count for its diversity half
when the public requested count is positive. -/
theorem pythonHybridDiversityCount_pos (features : List TopologicalFeature)
    (nKeep : Nat) (hn : 0 < nKeep) :
    0 < nKeep - (pythonTopologicalSelect features (nKeep / 2)).length := by
  have hdiv : nKeep / 2 < nKeep := Nat.div_lt_self hn (by omega)
  have hlength := pythonTopologicalSelect_length_le features (nKeep / 2)
  omega

/-- With a positive requested count, the hybrid selector returns successfully;
its internal diversity division is justified by the preceding constructive
count theorem rather than by a bundled well-formed-input structure. -/
theorem pythonHybridSelect_succeeds_of_pos (features : List TopologicalFeature)
    (births0 : List ℚ) (nKeep : Nat) (hn : 0 < nKeep) :
    ∃ indices, pythonHybridSelect features births0 nKeep = .ok indices := by
  unfold pythonHybridSelect
  obtain ⟨diverse, hdiverse⟩ := pythonDiversitySelect_succeeds_of_pos births0 _
    (pythonHybridDiversityCount_pos features nKeep hn)
  simp [hdiverse]

/-- The public selector has a constructive outcome for every input: invalid
ratios are rejected first, empty memories next, full retention bypasses
strategy parsing, and only an unrecognized strategy can otherwise fail. -/
theorem pythonCompressIndices_outcome
    (memoryCount : Nat) (keepRatio : ℚ)
    (strategyName : String) (features : List TopologicalFeature)
    (births0 : List ℚ) :
    pythonCompressIndices memoryCount keepRatio strategyName features births0 =
      .error errInvalidKeepRatio ∨
    pythonCompressIndices memoryCount keepRatio strategyName features births0 =
      .error errEmptyMemoryInput ∨
    pythonCompressIndices memoryCount keepRatio strategyName features births0 =
      .error (errUnknownStrategy strategyName) ∨
    ∃ indices, pythonCompressIndices memoryCount keepRatio strategyName features births0 =
      .ok indices := by
  by_cases hvalid : 0 < keepRatio ∧ keepRatio ≤ 1
  · right
    let nKeep := max 1 (Int.toNat (Int.floor ((memoryCount : ℝ) * (keepRatio : ℝ))))
    have hcount : pythonMemoryKeepCount memoryCount keepRatio = .ok nKeep := by
      simp [pythonMemoryKeepCount, nKeep, hvalid]
    have hn : 0 < nKeep := by
      dsimp [nKeep]
      omega
    unfold pythonCompressIndices
    rw [hcount]
    by_cases hempty : memoryCount = 0
    · left
      simp [hempty]
    · simp only [if_neg hempty]
      by_cases hfull : nKeep ≥ memoryCount
      · right
        right
        exact ⟨List.range memoryCount, by simp [hfull]⟩
      · by_cases htop : strategyName = "topological"
        · right
          right
          exact ⟨pythonTopologicalSelect features nKeep,
            by simp [hfull, htop, parsePythonCompressionStrategy, stratTopological]⟩
        · by_cases hdiv : strategyName = "diversity"
          · right
            right
            obtain ⟨indices, hselect⟩ :=
              pythonDiversitySelect_succeeds_of_pos births0 nKeep hn
            exact ⟨indices, by simp [hfull, hdiv, parsePythonCompressionStrategy,
              stratDiversity, stratTopological, hselect]⟩
          · by_cases hhybrid : strategyName = "hybrid"
            · right
              right
              obtain ⟨indices, hselect⟩ := pythonHybridSelect_succeeds_of_pos
                features births0 nKeep hn
              exact ⟨indices, by simp [hfull, hhybrid, parsePythonCompressionStrategy,
                stratHybrid, stratTopological, stratDiversity, hselect]⟩
            · right
              left
              simp [hfull, htop, hdiv, hhybrid, parsePythonCompressionStrategy]
  · left
    simp [pythonCompressIndices, pythonMemoryKeepCount, hvalid]

/-- Invalid `keep_ratio` input is rejected before any compression strategy is
examined, matching the first validation branch of the Python method. -/
theorem pythonCompressIndices_rejects_invalid_ratio
    (memoryCount : Nat) (keepRatio : ℚ)
    (strategyName : String) (features : List TopologicalFeature)
    (births0 : List ℚ)
    (hinvalid : ¬ (0 < keepRatio ∧ keepRatio ≤ 1)) :
    pythonCompressIndices memoryCount keepRatio strategyName features births0 =
      .error errInvalidKeepRatio := by
  simp [pythonCompressIndices, pythonMemoryKeepCount, hinvalid]

/-- End-to-end outcome classification for memory compression. It covers
ratio and empty-input errors, unknown strategies, invalid analyzer indices,
and successful returned rows. The diversity zero-count error is excluded by
the source-derived keep-count and hybrid-remainder proofs. -/
theorem pythonCompressRows_outcome {α : Type} (rows : List α)
    (keepRatio : ℚ) (strategyName : String)
    (features : List TopologicalFeature) (births0 : List ℚ) :
    pythonCompressRows rows keepRatio strategyName features births0 =
      .error errInvalidKeepRatio ∨
    pythonCompressRows rows keepRatio strategyName features births0 =
      .error errEmptyMemoryInput ∨
    pythonCompressRows rows keepRatio strategyName features births0 =
      .error (errUnknownStrategy strategyName) ∨
    (∃ index, pythonCompressRows rows keepRatio strategyName features births0 =
      .error (errIndexOutOfBounds index)) ∨
    ∃ selected, pythonCompressRows rows keepRatio strategyName features births0 =
      .ok selected := by
  rcases pythonCompressIndices_outcome rows.length keepRatio strategyName features births0 with
    hratio | hempty | hstrategy | ⟨indices, hindices⟩
  · exact Or.inl (by simp [pythonCompressRows, hratio])
  · exact Or.inr (Or.inl (by simp [pythonCompressRows, hempty]))
  · exact Or.inr (Or.inr (Or.inl (by simp [pythonCompressRows, hstrategy])))
  · rcases pythonGatherRows_outcome rows indices with ⟨index, hindex⟩ | ⟨selected, hselected⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨index, by
        simp [pythonCompressRows, hindices, hindex]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨selected, by
        simp [pythonCompressRows, hindices, hselected]⟩)))

/-- Diversity compression never returns more than the requested number of
indices whenever it succeeds, including the empty-diagram fallback. -/
theorem pythonDiversitySelect_length_le (births0 : List ℚ) (nKeep : Nat)
    (indices : List Nat) (hselect : pythonDiversitySelect births0 nKeep = .ok indices) :
    indices.length ≤ nKeep := by
  unfold pythonDiversitySelect at hselect
  split at hselect
  · cases hselect
    simp
  · split at hselect
    · simp at hselect
    · cases hselect
      unfold pythonDiversitySelectCore
      split
      · simp
      · simp only [List.length_take]
        exact Nat.min_le_left _ _

/-- Hybrid compression never returns more than the requested number of
indices. This is the actual truncation guarantee, not a claim that the two
selection modes preserve topology. -/
theorem pythonHybridSelect_length_le
    (features : List TopologicalFeature) (births0 : List ℚ) (nKeep : Nat)
    (indices : List Nat)
    (hselect : pythonHybridSelect features births0 nKeep = .ok indices) :
    indices.length ≤ nKeep := by
  unfold pythonHybridSelect at hselect
  cases hdiversity : pythonDiversitySelect births0
      (nKeep - (pythonTopologicalSelect features (nKeep / 2)).length) with
  | error error => simp [hdiversity] at hselect
  | ok diverse =>
      simp [hdiversity] at hselect
      subst indices
      simp only [List.length_take]
      exact Nat.min_le_left _ _

/-- The source evidence record `(sourceId, sourceType, observedAt, evidenceId)` used by the
Python memory-topology API. -/
local notation "ProvenanceRecord" => String × String × Nat × String

/-- Source labels after the input adapter's whitespace validation. Lean's
`trimAscii` is deliberately not claimed to implement Python's full Unicode
`str.strip`; the adapter must check that source condition before encoding. -/
def ProvenanceWellFormed (source : ProvenanceRecord) : Prop :=
  source.1.trimAscii.toString ≠ "" ∧
  source.2.1.trimAscii.toString ≠ ""

/-- A semantic edge `((subjectId, predicate, objectId), (validFrom, recordedAt, validUntil, retractedAt), (confidence, provenance))`
together with its two independent time intervals. -/
local notation "MemoryRelationship" =>
  (String × String × String) × (Nat × Nat × Option Nat × Option Nat) ×
    (ℚ × List ProvenanceRecord)

private def relSubjectId (edge : MemoryRelationship) : String := edge.1.1
private def relPredicate (edge : MemoryRelationship) : String := edge.1.2.1
private def relObjectId (edge : MemoryRelationship) : String := edge.1.2.2
private def relValidFrom (edge : MemoryRelationship) : Nat := edge.2.1.1
private def relRecordedAt (edge : MemoryRelationship) : Nat := edge.2.1.2.1
private def relValidUntil (edge : MemoryRelationship) : Option Nat := edge.2.1.2.2.1
private def relRetractedAt (edge : MemoryRelationship) : Option Nat := edge.2.1.2.2.2
private def relConfidence (edge : MemoryRelationship) : ℚ := edge.2.2.1
private def relProvenance (edge : MemoryRelationship) : List ProvenanceRecord := edge.2.2.2
private def relWithRetractedAt (edge : MemoryRelationship) (r : Option Nat) :
    MemoryRelationship :=
  (edge.1, (edge.2.1.1, edge.2.1.2.1, edge.2.1.2.2.1, r), edge.2.2)

/-- Core relationship invariants after decoding validated Python data.
Timezone-aware datetime parsing and Python's exact Unicode whitespace rule
remain obligations of the serialization adapter. -/
def WellFormed (edge : MemoryRelationship) : Prop :=
  (relSubjectId edge).trimAscii.toString ≠ "" ∧
  (relPredicate edge).trimAscii.toString ≠ "" ∧
  (relObjectId edge).trimAscii.toString ≠ "" ∧
  0 ≤ relConfidence edge ∧ relConfidence edge ≤ 1 ∧
  relProvenance edge ≠ [] ∧
  (∀ source, source ∈ relProvenance edge → ProvenanceWellFormed source) ∧
  (∀ stop, relValidUntil edge = some stop → relValidFrom edge < stop) ∧
  (∀ stop, relRetractedAt edge = some stop → relRecordedAt edge < stop)

/-- Half-open interval membership, with `none` denoting no upper endpoint. -/
def beforeEnd : Option Nat → Nat → Prop
  | none, _ => True
  | some stop, time => time < stop

/-- World-time validity is `[validFrom, validUntil)`. -/
def validAt (edge : MemoryRelationship) (worldTime : Nat) : Prop :=
  relValidFrom edge ≤ worldTime ∧ beforeEnd (relValidUntil edge) worldTime

/-- Knowledge-time visibility with the Python API's two modes.

When `knownAt = none`, the source implementation checks only that the edge is
unretracted; it does not compare `recordedAt` with a current clock. Thus this
branch models unretracted-only filtering, not a fully specified current-time
knowledge query. When `knownAt = some t`, it asks whether the edge had been
recorded and was not yet retracted at `t`. -/
def visibleAt (edge : MemoryRelationship) (worldTime : Nat)
    (knownAt : Option Nat) : Prop :=
  validAt edge worldTime ∧
    match knownAt with
    | none => relRetractedAt edge = none
    | some knowledgeTime =>
        relRecordedAt edge ≤ knowledgeTime ∧ beforeEnd (relRetractedAt edge) knowledgeTime

theorem visibleAt_without_knowledge_clock_iff (edge : MemoryRelationship)
    (worldTime : Nat) :
    visibleAt edge worldTime none ↔ validAt edge worldTime ∧ relRetractedAt edge = none := by
  rfl

/-- The source API's `relationships_at`: preserve graph order and retain each
edge satisfying temporal visibility and an optional predicate filter. -/
noncomputable def relationshipsAt (edges : List MemoryRelationship) (worldTime : Nat)
    (knownAt : Option Nat := none) (predicate : Option String := none) :
    List MemoryRelationship := by
  classical
  exact edges.filter fun edge => decide
    (visibleAt edge worldTime knownAt ∧
      (predicate = none ∨ predicate = some (relPredicate edge)))

/-- Query membership is exactly source membership plus the temporal and
predicate conditions; this is the central soundness/completeness contract for
the Python query method. -/
theorem mem_relationshipsAt_iff (edges : List MemoryRelationship)
    (worldTime : Nat) (knownAt : Option Nat) (predicate : Option String)
    (edge : MemoryRelationship) :
    edge ∈ relationshipsAt edges worldTime knownAt predicate ↔
      edge ∈ edges ∧ visibleAt edge worldTime knownAt ∧
        (predicate = none ∨ predicate = some (relPredicate edge)) := by
  classical
  simp [relationshipsAt]

/-- A record query at an explicit knowledge time excludes it at and after its
recorded retraction endpoint, matching the package's bitemporal semantics. -/
theorem not_visibleAt_after_retraction (edge : MemoryRelationship)
    (worldTime knowledgeTime retractionTime : Nat)
    (hretracted : relRetractedAt edge = some retractionTime)
    (hafter : retractionTime ≤ knowledgeTime) :
    ¬ visibleAt edge worldTime (some knowledgeTime) := by
  intro h
  have hbefore := h.2.2
  simp [hretracted, beforeEnd] at hbefore
  exact (not_lt_of_ge hafter) hbefore

/-- A record with no retraction endpoint remains knowledge-visible at every
explicit time no earlier than its recording time, provided it is world-valid. -/
theorem visibleAt_unretracted (edge : MemoryRelationship)
    (worldTime knowledgeTime : Nat) (hworld : validAt edge worldTime)
    (hrecorded : relRecordedAt edge ≤ knowledgeTime)
    (hunretracted : relRetractedAt edge = none) :
    visibleAt edge worldTime (some knowledgeTime) := by
  exact ⟨hworld, hrecorded, by simp [hunretracted, beforeEnd]⟩

/-- A Python relationship object is represented at this boundary by an
explicit identity token `(reference, relationship)`. -/
local notation "IdentifiedRelationship" => Nat × MemoryRelationship

/-! ### Constructive allocation for identity-preserving replacement -/

/-- The largest identity token already used in a relationship list. -/
def maxRelationshipReference : List IdentifiedRelationship → Nat
  | [] => 0
  | entry :: rest => max entry.1 (maxRelationshipReference rest)

/-- Every token stored in a list is bounded by its recursively computed
maximum. -/
theorem relationshipReference_le_max (entries : List IdentifiedRelationship)
    (entry : IdentifiedRelationship) (hentry : entry ∈ entries) :
    entry.1 ≤ maxRelationshipReference entries := by
  induction entries generalizing entry with
  | nil => simp at hentry
  | cons head rest ih =>
      simp only [List.mem_cons] at hentry
      rcases hentry with hhead | htail
      · subst entry
        exact Nat.le_max_left _ _
      · exact le_trans (ih entry htail) (Nat.le_max_right _ _)

/-- The next identity token is one greater than every token in the current
list. -/
def nextRelationshipReference (entries : List IdentifiedRelationship) : Nat :=
  maxRelationshipReference entries + 1

@[simp] theorem nextRelationshipReference_nil :
    nextRelationshipReference [] = 1 := rfl

@[simp] theorem nextRelationshipReference_single (entry : IdentifiedRelationship) :
    nextRelationshipReference [entry] = entry.1 + 1 := by
  simp [nextRelationshipReference, maxRelationshipReference]

/-- The allocator produces a token absent from the current relationship list. -/
theorem nextRelationshipReference_fresh (entries : List IdentifiedRelationship) :
    nextRelationshipReference entries ∉
      entries.map Prod.fst := by
  intro hmem
  rcases List.mem_map.mp hmem with ⟨entry, hentry, hreference⟩
  have hbound := relationshipReference_le_max entries entry hentry
  dsimp [nextRelationshipReference] at hreference
  omega

/-- Coherence of the external identity adapter: two list occurrences carrying
the same token must carry the same relationship value. Repeated occurrences
of one Python object are permitted; they share both token and payload. -/
def ReferenceCoherent (entries : List IdentifiedRelationship) : Prop :=
  ∀ left, left ∈ entries → ∀ right, right ∈ entries →
    left.1 = right.1 → left.2 = right.2

/-- Repeated list occurrences of the same Python object are allowed by the
identity model: they share both token and payload. -/
theorem referenceCoherent_duplicate_object (entry : IdentifiedRelationship) :
    ReferenceCoherent [entry, entry] := by
  simp [ReferenceCoherent]

/-- Statically typed failures (`0 = alreadyRetracted`, `1 = notPresent`, `2 = invalidRetractionTime`). -/
local notation "RetractionError" => Fin 3

private def retractErrAlready : RetractionError := 0
private def retractErrNotPresent : RetractionError := 1
private def retractErrInvalidTime : RetractionError := 2

/-- Functional semantics of `TemporalRelationshipGraph.retract`. The search
uses reference identity, updates only the first matching list entry, and
returns a fresh reference for the replacement object. -/
def retractRelationshipCore : List IdentifiedRelationship →
    (targetReference freshReference : Nat) → (retractionTime : Nat) →
    Except RetractionError (List IdentifiedRelationship × IdentifiedRelationship)
  | [], _, _, _ => .error retractErrNotPresent
  | entry :: rest, targetReference, freshReference, retractionTime =>
      if entry.1 = targetReference then
        if relRetractedAt entry.2 = none then
          if relRecordedAt entry.2 < retractionTime then
            let updatedRelationship :=
              relWithRetractedAt entry.2 (some retractionTime)
            let updatedEntry : IdentifiedRelationship :=
              (freshReference, updatedRelationship)
            .ok (updatedEntry :: rest, updatedEntry)
          else
            .error retractErrInvalidTime
        else
          .error retractErrAlready
      else
        match retractRelationshipCore rest targetReference freshReference retractionTime with
        | .ok (updatedRest, returnedEntry) =>
            .ok (entry :: updatedRest, returnedEntry)
        | .error error => .error error

/-- Public retraction operation. It allocates the replacement identity from the
current graph, then updates the first matching live relationship. -/
def retractRelationshipAt (entries : List IdentifiedRelationship)
    (targetReference retractionTime : Nat) :
    Except RetractionError (List IdentifiedRelationship × IdentifiedRelationship) :=
  retractRelationshipCore entries targetReference
    (nextRelationshipReference entries) retractionTime

/-- A successful retraction of a live head entry records the requested time,
keeps the tail in order, and returns the replacement relationship. -/
theorem retractRelationshipAt_head_live
    (entry : IdentifiedRelationship) (rest : List IdentifiedRelationship)
    (retractionTime : Nat)
    (hlive : relRetractedAt entry.2 = none)
    (hafter : relRecordedAt entry.2 < retractionTime) :
    retractRelationshipAt (entry :: rest) entry.1 retractionTime =
      .ok (((nextRelationshipReference (entry :: rest),
        relWithRetractedAt entry.2 (some retractionTime)) :: rest),
        (nextRelationshipReference (entry :: rest),
          relWithRetractedAt entry.2 (some retractionTime))) := by
  simp [retractRelationshipAt, retractRelationshipCore, hlive, hafter]

/-- Python reports an already-retracted object before attempting to validate
the replacement timestamp. -/
theorem retractRelationshipAt_head_already_retracted
    (entry : IdentifiedRelationship) (rest : List IdentifiedRelationship)
    (retractionTime : Nat)
    (hretracted : relRetractedAt entry.2 ≠ none) :
    retractRelationshipAt (entry :: rest) entry.1 retractionTime =
      .error retractErrAlready := by
  simp [retractRelationshipAt, retractRelationshipCore, hretracted]

/-- A live object is rejected when its proposed retraction time is not later
than its recording time, matching reconstruction validation in the Python
dataclass. -/
theorem retractRelationshipAt_head_invalid_time
    (entry : IdentifiedRelationship) (rest : List IdentifiedRelationship)
    (retractionTime : Nat)
    (hlive : relRetractedAt entry.2 = none)
    (hinvalid : ¬ relRecordedAt entry.2 < retractionTime) :
    retractRelationshipAt (entry :: rest) entry.1 retractionTime =
      .error retractErrInvalidTime := by
  simp [retractRelationshipAt, retractRelationshipCore, hlive, hinvalid]

/-- A failed lookup does not mutate the graph. -/
@[simp] theorem retractRelationshipCore_empty
    (targetReference freshReference retractionTime : Nat) :
    retractRelationshipCore [] targetReference freshReference retractionTime =
      .error retractErrNotPresent := rfl

/-- A token absent from the graph returns `retractErrNotPresent`, regardless of the
proposed numeric retraction time. -/
theorem retractRelationshipCore_not_present
    (entries : List IdentifiedRelationship)
    (targetReference freshReference retractionTime : Nat)
    (habsent : targetReference ∉ entries.map Prod.fst) :
    retractRelationshipCore entries targetReference freshReference retractionTime =
      .error retractErrNotPresent := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      have hhead : entry.1 ≠ targetReference := by
        intro heq
        apply habsent
        simp [heq]
      have htail : targetReference ∉ rest.map Prod.fst := by
        intro hmem
        apply habsent
        simp [hmem]
      simp [retractRelationshipCore, hhead, ih htail]

/-- Every output occurrence after successful retraction is either the freshly
identified replacement or an unchanged occurrence from the input list. -/
theorem retractRelationshipCore_success_members
    (entries updated : List IdentifiedRelationship)
    (returned : IdentifiedRelationship)
    (targetReference freshReference retractionTime : Nat)
    (hresult : retractRelationshipCore entries targetReference freshReference
      retractionTime = .ok (updated, returned)) :
    ∀ entry, entry ∈ updated → entry.1 = freshReference ∨ entry ∈ entries := by
  induction entries generalizing updated returned with
  | nil => simp [retractRelationshipCore] at hresult
  | cons head rest ih =>
      by_cases hmatch : head.1 = targetReference
      · simp [retractRelationshipCore, hmatch] at hresult
        split at hresult
        · split at hresult
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hresult
            rcases hresult with ⟨hupdated, _⟩
            intro entry hmem
            rw [← hupdated] at hmem
            simp only [List.mem_cons] at hmem
            rcases hmem with heq | hmem
            · subst entry
              left
              rfl
            · right
              exact List.mem_cons_of_mem _ hmem
          · simp at hresult
        · simp at hresult
      · simp [retractRelationshipCore, hmatch] at hresult
        cases hrec : retractRelationshipCore rest targetReference freshReference retractionTime with
        | error error => simp [hrec] at hresult
        | ok pair =>
            rcases pair with ⟨updatedRest, returnedEntry⟩
            simp [hrec] at hresult
            rcases hresult with ⟨rfl, rfl⟩
            intro entry hmem
            simp only [List.mem_cons] at hmem
            rcases hmem with heq | hmem
            · subst entry
              right
              exact List.mem_cons_self
            · obtain hfresh | hold := ih updatedRest returnedEntry hrec entry hmem
              · exact Or.inl hfresh
              · exact Or.inr (List.mem_cons_of_mem _ hold)

/-- A successful recursive lookup returns exactly the fresh identity token
allocated for its replacement, independent of how deep the match occurs. -/
theorem retractRelationshipCore_success_returned_reference
    (entries updated : List IdentifiedRelationship)
    (returned : IdentifiedRelationship)
    (targetReference freshReference retractionTime : Nat)
    (hresult : retractRelationshipCore entries targetReference freshReference
      retractionTime = .ok (updated, returned)) :
    returned.1 = freshReference := by
  induction entries generalizing updated returned with
  | nil => simp [retractRelationshipCore] at hresult
  | cons head rest ih =>
      by_cases hmatch : head.1 = targetReference
      · simp [retractRelationshipCore, hmatch] at hresult
        split at hresult
        · split at hresult
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hresult
            rcases hresult with ⟨_, rfl⟩
            rfl
          · simp at hresult
        · simp at hresult
      · simp [retractRelationshipCore, hmatch] at hresult
        cases hrec : retractRelationshipCore rest targetReference freshReference retractionTime with
        | error error => simp [hrec] at hresult
        | ok pair =>
            rcases pair with ⟨updatedRest, returnedEntry⟩
            simp [hrec] at hresult
            rcases hresult with ⟨_, rfl⟩
            exact ih updatedRest returnedEntry hrec

/-- Every successful retraction inserts the returned replacement into the
updated list, even when the matched reference is below an unchanged prefix. -/
theorem retractRelationshipCore_success_returned_mem
    (entries updated : List IdentifiedRelationship)
    (returned : IdentifiedRelationship)
    (targetReference freshReference retractionTime : Nat)
    (hresult : retractRelationshipCore entries targetReference freshReference
      retractionTime = .ok (updated, returned)) :
    returned ∈ updated := by
  induction entries generalizing updated returned with
  | nil => simp [retractRelationshipCore] at hresult
  | cons head rest ih =>
      by_cases hmatch : head.1 = targetReference
      · simp [retractRelationshipCore, hmatch] at hresult
        split at hresult
        · split at hresult
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hresult
            rcases hresult with ⟨hupdated, hreturned⟩
            rw [← hupdated, ← hreturned]
            exact List.mem_cons_self
          · simp at hresult
        · simp at hresult
      · simp [retractRelationshipCore, hmatch] at hresult
        cases hrec : retractRelationshipCore rest targetReference freshReference retractionTime with
        | error error => simp [hrec] at hresult
        | ok pair =>
            rcases pair with ⟨updatedRest, returnedEntry⟩
            simp [hrec] at hresult
            rcases hresult with ⟨rfl, rfl⟩
            exact List.mem_cons_of_mem _ (ih updatedRest returnedEntry hrec)

/-- With a fresh token, the replacement is the only output entry bearing that
token, and it is the value returned by the operation. -/
theorem retractRelationshipCore_success_fresh_entry
    (entries updated : List IdentifiedRelationship)
    (returned : IdentifiedRelationship)
    (targetReference freshReference retractionTime : Nat)
    (hfresh : freshReference ∉ entries.map Prod.fst)
    (hresult : retractRelationshipCore entries targetReference freshReference
      retractionTime = .ok (updated, returned))
    (entry : IdentifiedRelationship) (hmem : entry ∈ updated)
    (hentryFresh : entry.1 = freshReference) :
    entry = returned := by
  induction entries generalizing updated returned with
  | nil => simp [retractRelationshipCore] at hresult
  | cons head rest ih =>
      by_cases hmatch : head.1 = targetReference
      · simp [retractRelationshipCore, hmatch] at hresult
        split at hresult
        · split at hresult
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hresult
            rcases hresult with ⟨rfl, rfl⟩
            simp only [List.mem_cons] at hmem
            rcases hmem with heq | htail
            · exact heq
            · exfalso
              apply hfresh
              simp only [List.mem_map]
              exact ⟨entry, List.mem_cons_of_mem _ htail, hentryFresh⟩
          · simp at hresult
        · simp at hresult
      · simp [retractRelationshipCore, hmatch] at hresult
        cases hrec : retractRelationshipCore rest targetReference freshReference retractionTime with
        | error error => simp [hrec] at hresult
        | ok pair =>
            rcases pair with ⟨updatedRest, returnedEntry⟩
            simp [hrec] at hresult
            rcases hresult with ⟨rfl, rfl⟩
            simp only [List.mem_cons] at hmem
            rcases hmem with heq | htail
            · subst entry
              apply False.elim
              apply hfresh
              simp only [List.mem_map]
              exact ⟨head, List.mem_cons_self, hentryFresh⟩
            · have hfreshRest : freshReference ∉ rest.map Prod.fst := by
                intro hm
                apply hfresh
                simp only [List.mem_map] at hm ⊢
                rcases hm with ⟨old, hold, href⟩
                exact ⟨old, List.mem_cons_of_mem _ hold, href⟩
              exact ih updatedRest returnedEntry hfreshRest hrec htail

/-- Freshness plus an identity-coherent input implies that successful
retraction preserves token/payload coherence. -/
theorem retractRelationshipCore_success_preserves_coherence
    (entries updated : List IdentifiedRelationship)
    (returned : IdentifiedRelationship)
    (targetReference freshReference retractionTime : Nat)
    (hcoherent : ReferenceCoherent entries)
    (hfresh : freshReference ∉ entries.map Prod.fst)
    (hresult : retractRelationshipCore entries targetReference freshReference
      retractionTime = .ok (updated, returned)) :
    ReferenceCoherent updated := by
  intro left hleft right hright hsame
  have hleftOrigin := retractRelationshipCore_success_members
    entries updated returned targetReference freshReference retractionTime hresult
    left hleft
  have hrightOrigin := retractRelationshipCore_success_members
    entries updated returned targetReference freshReference retractionTime hresult
    right hright
  rcases hleftOrigin with hleftFresh | hleftOld
  · have hrightFresh : right.1 = freshReference := by
      rcases hrightOrigin with h | h
      · exact h
      · exfalso
        apply hfresh
        exact List.mem_map.mpr ⟨right, h, hsame ▸ hleftFresh⟩
    have hleftEq : left = returned := by
      exact retractRelationshipCore_success_fresh_entry entries updated returned
        targetReference freshReference retractionTime hfresh hresult left hleft hleftFresh
    have hrightEq := retractRelationshipCore_success_fresh_entry entries updated returned
      targetReference freshReference retractionTime hfresh hresult right hright hrightFresh
    rw [hleftEq]
    exact congrArg Prod.snd hrightEq.symm
  · rcases hrightOrigin with hrightFresh | hrightOld
    · have hleftFresh : left.1 = freshReference := by omega
      have hleftMem : left.1 ∈ entries.map Prod.fst := by
        exact List.mem_map.mpr ⟨left, hleftOld, rfl⟩
      exact False.elim (hfresh (hleftFresh ▸ hleftMem))
    · exact hcoherent left hleftOld right hrightOld hsame

/-- The public retraction preserves the adapter's identity coherence on every
successful result. -/
theorem retractRelationshipAt_success_preserves_coherence
    (entries updated : List IdentifiedRelationship)
    (returned : IdentifiedRelationship)
    (coherent : ReferenceCoherent entries)
    (targetReference retractionTime : Nat)
    (hresult : retractRelationshipAt entries targetReference retractionTime =
      .ok (updated, returned)) :
    ReferenceCoherent updated := by
  have hfresh := nextRelationshipReference_fresh entries
  apply retractRelationshipCore_success_preserves_coherence
    entries updated returned targetReference (nextRelationshipReference entries)
    retractionTime coherent hfresh
  exact hresult

/-- Every successful public retraction returns the identity token allocated
from the input graph. -/
theorem retractRelationshipAt_success_returned_reference
    (entries updated : List IdentifiedRelationship)
    (returned : IdentifiedRelationship)
    (targetReference retractionTime : Nat)
    (hresult : retractRelationshipAt entries targetReference retractionTime =
      .ok (updated, returned)) :
    returned.1 = nextRelationshipReference entries := by
  apply retractRelationshipCore_success_returned_reference
    entries updated returned targetReference (nextRelationshipReference entries)
    retractionTime
  exact hresult

/-- The public operation inserts the same tokenized replacement value it
returns. -/
theorem retractRelationshipAt_success_returned_mem
    (entries updated : List IdentifiedRelationship)
    (returned : IdentifiedRelationship)
    (targetReference retractionTime : Nat)
    (hresult : retractRelationshipAt entries targetReference retractionTime =
      .ok (updated, returned)) :
    returned ∈ updated := by
  apply retractRelationshipCore_success_returned_mem
    entries updated returned targetReference (nextRelationshipReference entries)
    retractionTime
  exact hresult

/-- The public operation reports `retractErrNotPresent` whenever its identity token is
absent, regardless of timestamp value. -/
theorem retractRelationshipAt_not_present
    (entries : List IdentifiedRelationship)
    (targetReference retractionTime : Nat)
    (habsent : targetReference ∉ entries.map Prod.fst) :
    retractRelationshipAt entries targetReference retractionTime =
      .error retractErrNotPresent := by
  exact retractRelationshipCore_not_present entries targetReference
    (nextRelationshipReference entries) retractionTime habsent

/-- Historical snapshot normalization forgets the one mutable field changed
by retraction. It preserves all relationship content supplied to the Python
API while intentionally discarding the current retraction endpoint. -/
def historicalRelationshipSnapshot (edge : MemoryRelationship) : MemoryRelationship :=
  relWithRetractedAt edge none

/-- Identity-tokenized graph entries projected to historical relationship
content, with retraction endpoints erased. -/
def relationshipSnapshots (entries : List IdentifiedRelationship) :
    List MemoryRelationship :=
  entries.map fun entry => historicalRelationshipSnapshot entry.2

/-- Successful retraction preserves the ordered list of historical snapshots:
it changes only the retraction endpoint of the first matching occurrence and
gives that replacement a new identity token. -/
theorem retractRelationshipCore_success_preserves_snapshots
    (entries updated : List IdentifiedRelationship)
    (returned : IdentifiedRelationship)
    (targetReference freshReference retractionTime : Nat)
    (hresult : retractRelationshipCore entries targetReference freshReference
      retractionTime = .ok (updated, returned)) :
    relationshipSnapshots updated =
      entries.map fun entry => historicalRelationshipSnapshot entry.2 := by
  induction entries generalizing updated returned with
  | nil => simp [retractRelationshipCore] at hresult
  | cons head rest ih =>
      by_cases hmatch : head.1 = targetReference
      · by_cases hlive : relRetractedAt head.2 = none
        · by_cases htime : relRecordedAt head.2 < retractionTime
          · simp [retractRelationshipCore, hmatch, hlive, htime] at hresult
            rcases hresult with ⟨hupdated, _⟩
            rw [← hupdated]
            simp [relationshipSnapshots, historicalRelationshipSnapshot, relWithRetractedAt]
          · simp [retractRelationshipCore, hmatch, hlive, htime] at hresult
        · simp [retractRelationshipCore, hmatch, hlive] at hresult
      · simp [retractRelationshipCore, hmatch] at hresult
        cases hrec : retractRelationshipCore rest targetReference freshReference retractionTime with
        | error error => simp [hrec] at hresult
        | ok pair =>
            rcases pair with ⟨updatedRest, returnedEntry⟩
            simp [hrec] at hresult
            rcases hresult with ⟨rfl, rfl⟩
            change historicalRelationshipSnapshot head.2 ::
              relationshipSnapshots updatedRest =
                historicalRelationshipSnapshot head.2 ::
                  rest.map (fun entry => historicalRelationshipSnapshot entry.2)
            exact congrArg (List.cons (historicalRelationshipSnapshot head.2))
              (ih updatedRest returnedEntry hrec)

/-- For one relationship value, the visibility predicate is unchanged at
knowledge times strictly before its retraction endpoint. -/
theorem visibleAt_retract_preserves_history (edge : MemoryRelationship)
    (worldTime knowledgeTime retractionTime : Nat)
    (hlive : relRetractedAt edge = none)
    (hbefore : knowledgeTime < retractionTime) :
    visibleAt (relWithRetractedAt edge (some retractionTime)) worldTime
        (some knowledgeTime) ↔ visibleAt edge worldTime (some knowledgeTime) := by
  have hlive' : edge.2.1.2.2.2 = none := hlive
  simp [visibleAt, validAt, relValidFrom, relValidUntil, relRecordedAt,
    relRetractedAt, relWithRetractedAt, beforeEnd, hlive', hbefore]

/-- At or after its retraction endpoint, the replacement object is no longer
visible at that knowledge time. -/
theorem not_visibleAt_retracted_object (edge : MemoryRelationship)
    (worldTime knowledgeTime retractionTime : Nat)
    (hafter : retractionTime ≤ knowledgeTime) :
    ¬ visibleAt (relWithRetractedAt edge (some retractionTime))
        worldTime (some knowledgeTime) := by
  exact not_visibleAt_after_retraction
    (relWithRetractedAt edge (some retractionTime))
    worldTime knowledgeTime retractionTime rfl hafter

/-- The three neighbor-query modes exposed by the Python API (`0 = incoming`, `1 = outgoing`, `2 = both`). -/
local notation "Direction" => Fin 3

private def dirIncoming : Direction := 0
private def dirOutgoing : Direction := 1
private def dirBoth : Direction := 2

/-- Whether an edge contributes its object or subject to a neighbor query. -/
def contributes (direction : Direction) (memoryId : String)
    (edge : MemoryRelationship) : Option String :=
  if direction = dirIncoming then
    if relObjectId edge = memoryId then some (relSubjectId edge) else none
  else if direction = dirOutgoing then
    if relSubjectId edge = memoryId then some (relObjectId edge) else none
  else
    if relSubjectId edge = memoryId then some (relObjectId edge)
    else if relObjectId edge = memoryId then some (relSubjectId edge)
    else none

/-- Deterministic neighbor collection with unique output, sorted by Lean's
lexicographic `String` order. Compatibility with Python's Unicode string
ordering is an adapter-level runtime obligation, not asserted here. -/
noncomputable def neighbors (edges : List MemoryRelationship) (memoryId : String)
    (worldTime : Nat) (knownAt : Option Nat := none)
    (direction : Direction := dirBoth) : List String :=
  ((((relationshipsAt edges worldTime knownAt).filterMap
    (contributes direction memoryId)).toFinset).toList).mergeSort
      (fun left right => decide (left ≤ right))

theorem neighbors_nodup (edges : List MemoryRelationship) (memoryId : String)
    (worldTime : Nat) (knownAt : Option Nat) (direction : Direction) :
    (neighbors edges memoryId worldTime knownAt direction).Nodup := by
  apply List.nodup_mergeSort.mpr
  exact Finset.nodup_toList _

/-- The result is ordered by the same lexicographic comparison used to sort
it. This states the Lean model's deterministic order, in addition to
uniqueness; equivalence with Python's ordering remains an adapter obligation. -/
theorem neighbors_sorted (edges : List MemoryRelationship) (memoryId : String)
    (worldTime : Nat) (knownAt : Option Nat) (direction : Direction) :
    (neighbors edges memoryId worldTime knownAt direction).Pairwise (· ≤ ·) := by
  unfold neighbors
  have htrans : ∀ a b c : String, decide (a ≤ b) = true →
      decide (b ≤ c) = true → decide (a ≤ c) = true := by
    intro a b c hab hbc
    exact decide_eq_true (String.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
  have htotal : ∀ a b : String, decide (a ≤ b) || decide (b ≤ a) := by
    intro a b
    rcases String.le_total a b with h | h
    · simp [h]
    · simp [h]
  simpa [decide_eq_true_eq] using
    (List.pairwise_mergeSort htrans htotal
      ((((relationshipsAt edges worldTime knownAt).filterMap
        (contributes direction memoryId)).toFinset).toList))

/-- Every returned neighbor is an endpoint of a temporally visible edge in
the selected direction. -/
theorem mem_neighbors_sound (edges : List MemoryRelationship)
    (memoryId neighbor : String) (worldTime : Nat) (knownAt : Option Nat)
    (direction : Direction)
    (hneighbor : neighbor ∈ neighbors edges memoryId worldTime knownAt direction) :
    ∃ edge ∈ edges, visibleAt edge worldTime knownAt ∧
      contributes direction memoryId edge = some neighbor := by
  simp only [neighbors, List.mem_mergeSort, Finset.mem_toList,
    List.mem_toFinset, List.mem_filterMap] at hneighbor
  rcases hneighbor with ⟨edge, hedge, hcontributes⟩
  have hselected := (mem_relationshipsAt_iff edges worldTime knownAt none edge).mp hedge
  exact ⟨edge, hselected.1, hselected.2.1, hcontributes⟩

/-- Completeness of neighbor collection: every endpoint contributed by a
visible source edge occurs in the deduplicated output list. -/
theorem mem_neighbors_complete (edges : List MemoryRelationship)
    (memoryId neighbor : String) (worldTime : Nat) (knownAt : Option Nat)
    (direction : Direction)
    (hedge : ∃ edge ∈ edges, visibleAt edge worldTime knownAt ∧
      contributes direction memoryId edge = some neighbor) :
    neighbor ∈ neighbors edges memoryId worldTime knownAt direction := by
  rcases hedge with ⟨edge, hedge, hvisible, hcontributes⟩
  simp only [neighbors, List.mem_mergeSort, Finset.mem_toList,
    List.mem_toFinset, List.mem_filterMap]
  refine ⟨edge, ?_, hcontributes⟩
  exact (mem_relationshipsAt_iff edges worldTime knownAt none edge).mpr
    ⟨hedge, hvisible, Or.inl rfl⟩

/-- The two inequalities checked by the Python feature dataclass. The Python
code does not enforce `persistence = death - birth`, so this port does not
silently add that condition. -/
def FeatureWellFormed (feature : TopologicalFeature) : Prop :=
  0 ≤ featPersistence feature ∧ featBirth feature ≤ featDeath feature

/-- The feature-list input contract induced by the Python feature dataclass:
every listed feature must satisfy the dataclass's two checked inequalities. -/
def FeatureListWellFormed (features : List TopologicalFeature) : Prop :=
  ∀ feature, feature ∈ features → FeatureWellFormed feature

/-- The analyzer's post-computation threshold filter. -/
noncomputable def significantFeatures (features : List TopologicalFeature)
    (threshold : ℚ) : List TopologicalFeature := by
  classical
  exact features.filter fun feature => decide (threshold ≤ featPersistence feature)

theorem significantFeatures_preserves_wellFormed
    (features : List TopologicalFeature) (threshold : ℚ)
    (hfeatures : FeatureListWellFormed features) :
    FeatureListWellFormed (significantFeatures features threshold) := by
  intro feature hfeature
  exact hfeatures feature ((List.mem_filter.mp hfeature).1)

/-- The post-analysis feature filter used by `detect_reasoning_loops`.
`analysisThreshold` is the analyzer's constructor threshold; `minPersistence`
is the detector method's separate argument. The maximum-dimension guard
matches `analyze(max_dimension=...)`. -/
noncomputable def reasoningLoops (features : List TopologicalFeature)
    (maxDimension : Nat) (analysisThreshold minPersistence : ℚ) :
    List TopologicalFeature := by
  classical
  if hdim : 1 ≤ maxDimension then
    exact (significantFeatures features analysisThreshold).filter
      fun feature => decide (featDimension feature = 1 ∧ minPersistence ≤ featPersistence feature)
  else
    exact []

/-- The post-analysis feature filter used by `detect_knowledge_gaps`, with
separate analyzer and method thresholds and the H2 dimension guard. -/
noncomputable def knowledgeGaps (features : List TopologicalFeature)
    (maxDimension : Nat) (analysisThreshold minPersistence : ℚ) :
    List TopologicalFeature := by
  classical
  if hdim : 2 ≤ maxDimension then
    exact (significantFeatures features analysisThreshold).filter
      fun feature => decide (featDimension feature = 2 ∧ minPersistence ≤ featPersistence feature)
  else
    exact []

theorem mem_reasoningLoops_iff (features : List TopologicalFeature)
    (maxDimension : Nat) (analysisThreshold minPersistence : ℚ)
    (feature : TopologicalFeature) :
    feature ∈ reasoningLoops features maxDimension analysisThreshold minPersistence ↔
      1 ≤ maxDimension ∧ feature ∈ features ∧
        analysisThreshold ≤ featPersistence feature ∧ minPersistence ≤ featPersistence feature ∧
        featDimension feature = 1 := by
  classical
  by_cases hdim : 1 ≤ maxDimension <;>
    simp [reasoningLoops, significantFeatures, hdim, and_left_comm, and_comm]

theorem reasoningLoops_preserves_wellFormed (features : List TopologicalFeature)
    (maxDimension : Nat) (analysisThreshold minPersistence : ℚ)
    (hfeatures : FeatureListWellFormed features) :
    FeatureListWellFormed
      (reasoningLoops features maxDimension analysisThreshold minPersistence) := by
  intro feature hfeature
  rcases (mem_reasoningLoops_iff features maxDimension analysisThreshold minPersistence
      feature).mp hfeature with ⟨_, hmem, _, _, _⟩
  exact hfeatures feature hmem

theorem mem_knowledgeGaps_iff (features : List TopologicalFeature)
    (maxDimension : Nat) (analysisThreshold minPersistence : ℚ)
    (feature : TopologicalFeature) :
    feature ∈ knowledgeGaps features maxDimension analysisThreshold minPersistence ↔
      2 ≤ maxDimension ∧ feature ∈ features ∧
        analysisThreshold ≤ featPersistence feature ∧ minPersistence ≤ featPersistence feature ∧
        featDimension feature = 2 := by
  classical
  by_cases hdim : 2 ≤ maxDimension <;>
    simp [knowledgeGaps, significantFeatures, hdim, and_left_comm, and_comm]

theorem knowledgeGaps_preserves_wellFormed (features : List TopologicalFeature)
    (maxDimension : Nat) (analysisThreshold minPersistence : ℚ)
    (hfeatures : FeatureListWellFormed features) :
    FeatureListWellFormed
      (knowledgeGaps features maxDimension analysisThreshold minPersistence) := by
  intro feature hfeature
  rcases (mem_knowledgeGaps_iff features maxDimension analysisThreshold minPersistence
      feature).mp hfeature with ⟨_, hmem, _, _, _⟩
  exact hfeatures feature hmem

theorem reasoningLoops_are_dimension_one (features : List TopologicalFeature)
    (maxDimension : Nat) (analysisThreshold minPersistence : ℚ)
    (feature : TopologicalFeature)
    (hfeature : feature ∈ reasoningLoops features maxDimension analysisThreshold minPersistence) :
    featDimension feature = 1 :=
  (mem_reasoningLoops_iff features maxDimension analysisThreshold minPersistence feature).mp
    hfeature |>.2.2.2.2

theorem knowledgeGaps_are_dimension_two (features : List TopologicalFeature)
    (maxDimension : Nat) (analysisThreshold minPersistence : ℚ)
    (feature : TopologicalFeature)
    (hfeature : feature ∈ knowledgeGaps features maxDimension analysisThreshold minPersistence) :
    featDimension feature = 2 :=
  (mem_knowledgeGaps_iff features maxDimension analysisThreshold minPersistence feature).mp
    hfeature |>.2.2.2.2

end SelfReference.AgentMemoryPythonPort

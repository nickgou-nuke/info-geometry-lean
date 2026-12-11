/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import SelfReference.AgentMemoryPythonPort

set_option autoImplicit false

/-!
# Deterministic stream-store semantics for agent memory

The upstream `StreamingMemoryTopology.upsert` stores entries in insertion
order, replaces an existing ID in place, appends a new ID, and evicts the
oldest ID when a positive capacity is full. Every successful update advances
the version while leaving the cached-version marker unchanged. This module
formalizes those pure state-transition facts. NumPy validation, mutable Python
object identity, the H₀ MST cache, eviction-side rebuilds, and runtime cache
reuse are not claimed as Lean refinements here.
-/

namespace SelfReference.AgentMemoryPythonPort

/-- One ordered record `(memoryId, payload)` in the streaming memory store. -/
local notation "StreamMemoryEntry" Payload:arg => String × Payload

/-- The store's key uniqueness invariant. -/
def StreamMemoryIdsUnique {Payload : Type*}
    (entries : List (StreamMemoryEntry Payload)) : Prop :=
  (entries.map Prod.fst).Nodup

/-- Replace the payload of the first matching ID, preserving entry order. -/
def replaceStreamPayload {Payload : Type*} (memoryId : String) (payload : Payload) :
    List (StreamMemoryEntry Payload) → List (StreamMemoryEntry Payload)
  | [] => []
  | entry :: rest =>
      if entry.1 = memoryId then
        (entry.1, payload) :: rest
      else
        entry :: replaceStreamPayload memoryId payload rest

/-- Insert a new entry at the end, dropping the oldest entry exactly when a
positive capacity is already full. The caller supplies the capacity invariant
when using the bounded branch. -/
def appendStreamEntry {Payload : Type*}
    (entries : List (StreamMemoryEntry Payload))
    (entry : StreamMemoryEntry Payload) (capacity : Option Nat) :
    List (StreamMemoryEntry Payload) :=
  match capacity with
  | none => entries ++ [entry]
  | some limit =>
      if entries.length < limit then entries ++ [entry]
      else entries.drop 1 ++ [entry]

/-- Pure upsert semantics: existing IDs retain their position; fresh IDs are
appended, with oldest-first eviction under a bounded capacity. -/
def streamUpsertEntries {Payload : Type*} (entries : List (StreamMemoryEntry Payload))
    (memoryId : String) (payload : Payload) (capacity : Option Nat) :
    List (StreamMemoryEntry Payload) :=
  if memoryId ∈ entries.map Prod.fst then
    replaceStreamPayload memoryId payload entries
  else
    appendStreamEntry entries (memoryId, payload) capacity

/-- Exact output when an upsert replaces an existing key. -/
theorem streamUpsertEntries_existing {Payload : Type*}
    (entries : List (StreamMemoryEntry Payload)) (memoryId : String)
    (payload : Payload) (capacity : Option Nat)
    (hexisting : memoryId ∈ entries.map Prod.fst) :
    streamUpsertEntries entries memoryId payload capacity =
      replaceStreamPayload memoryId payload entries := by
  simp [streamUpsertEntries, hexisting]

/-- Exact output for a fresh key in an unbounded store: append at the end. -/
theorem streamUpsertEntries_fresh_unbounded {Payload : Type*}
    (entries : List (StreamMemoryEntry Payload)) (memoryId : String)
    (payload : Payload)
    (hfresh : memoryId ∉ entries.map Prod.fst) :
    streamUpsertEntries entries memoryId payload none =
      entries ++ [(memoryId, payload)] := by
  simp [streamUpsertEntries, hfresh, appendStreamEntry]

/-- Exact output for a fresh key below the capacity: append without eviction. -/
theorem streamUpsertEntries_fresh_below_capacity {Payload : Type*}
    (entries : List (StreamMemoryEntry Payload)) (memoryId : String)
    (payload : Payload) (limit : Nat)
    (hfresh : memoryId ∉ entries.map Prod.fst)
    (hbelow : entries.length < limit) :
    streamUpsertEntries entries memoryId payload (some limit) =
      entries ++ [(memoryId, payload)] := by
  simp [streamUpsertEntries, hfresh, appendStreamEntry, hbelow]

/-- Exact output for a fresh key in a full bounded store: evict its oldest
entry and append the new entry. -/
theorem streamUpsertEntries_fresh_full_capacity {Payload : Type*}
    (entries : List (StreamMemoryEntry Payload)) (memoryId : String)
    (payload : Payload) (limit : Nat)
    (hfresh : memoryId ∉ entries.map Prod.fst)
    (hfull : entries.length = limit) :
    streamUpsertEntries entries memoryId payload (some limit) =
      entries.drop 1 ++ [(memoryId, payload)] := by
  simp [streamUpsertEntries, hfresh, appendStreamEntry, hfull]

/-- Replacing a payload leaves the ordered key sequence unchanged. -/
theorem replaceStreamPayload_ids {Payload : Type*}
    (memoryId : String) (payload : Payload)
    (entries : List (StreamMemoryEntry Payload)) :
    (replaceStreamPayload memoryId payload entries).map Prod.fst =
      entries.map Prod.fst := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      by_cases h : entry.1 = memoryId
      · simp [replaceStreamPayload, h]
      · simp [replaceStreamPayload, h, ih]

/-- Payload replacement never changes the number of ordered entries. -/
theorem replaceStreamPayload_length {Payload : Type*}
    (memoryId : String) (payload : Payload)
    (entries : List (StreamMemoryEntry Payload)) :
    (replaceStreamPayload memoryId payload entries).length = entries.length := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      by_cases h : entry.1 = memoryId <;>
        simp [replaceStreamPayload, h, ih]

/-- Upserting an existing ID keeps its original position in the ordered key
sequence, matching assignment to an existing Python dict key. -/
theorem streamUpsertEntries_existing_ids {Payload : Type*}
    (entries : List (StreamMemoryEntry Payload)) (memoryId : String)
    (payload : Payload) (capacity : Option Nat)
    (hexisting : memoryId ∈ entries.map Prod.fst) :
    (streamUpsertEntries entries memoryId payload capacity).map
      Prod.fst = entries.map Prod.fst := by
  classical
  simp [streamUpsertEntries, hexisting, replaceStreamPayload_ids]

/-- Replacing one payload preserves key uniqueness. -/
theorem replaceStreamPayload_ids_unique {Payload : Type*}
    (memoryId : String) (payload : Payload)
    (entries : List (StreamMemoryEntry Payload))
    (hunique : StreamMemoryIdsUnique entries) :
    StreamMemoryIdsUnique (replaceStreamPayload memoryId payload entries) := by
  unfold StreamMemoryIdsUnique at *
  rw [replaceStreamPayload_ids]
  exact hunique

/-- A successful stream upsert preserves unique memory IDs when its input is
unique, fresh IDs are actually fresh, and any supplied capacity is positive
and respected by the input store. -/
theorem streamUpsertEntries_ids_unique {Payload : Type*}
    (entries : List (StreamMemoryEntry Payload)) (memoryId : String)
    (payload : Payload) (capacity : Option Nat)
    (hunique : StreamMemoryIdsUnique entries)
    (hcapacity : ∀ limit, capacity = some limit → 0 < limit ∧ entries.length ≤ limit) :
    StreamMemoryIdsUnique (streamUpsertEntries entries memoryId payload capacity) := by
  classical
  unfold streamUpsertEntries
  split
  · exact replaceStreamPayload_ids_unique memoryId payload entries hunique
  · cases capacity with
    | none =>
        simp only [appendStreamEntry]
        have hfresh : memoryId ∉ entries.map Prod.fst := by
          simpa using ‹memoryId ∉ entries.map Prod.fst›
        simpa [StreamMemoryIdsUnique] using
          (List.nodup_append.mpr ⟨hunique, by simp, by
            intro key hkey value hvalue
            simp only [List.mem_singleton] at hvalue
            subst value
            intro heq
            subst key
            exact hfresh hkey⟩)
    | some limit =>
        have hcap := hcapacity limit rfl
        simp only [appendStreamEntry]
        split
        · have hfresh : memoryId ∉ entries.map Prod.fst := by
            simpa using ‹memoryId ∉ entries.map Prod.fst›
          simpa [StreamMemoryIdsUnique] using
            (List.nodup_append.mpr ⟨hunique, by simp, by
              intro key hkey value hvalue
              simp only [List.mem_singleton] at hvalue
              subst value
              intro heq
              subst key
              exact hfresh hkey⟩)
        · have hlen : entries.length = limit := by omega
          have hdrop : (entries.map Prod.fst).drop 1 |>.Nodup :=
            hunique.sublist (List.drop_sublist 1 _)
          have hfresh : memoryId ∉ (entries.map Prod.fst).drop 1 :=
            fun hmem => ‹memoryId ∉ entries.map Prod.fst›
              (List.mem_of_mem_drop hmem)
          simpa [StreamMemoryIdsUnique, List.map_drop] using
            (List.nodup_append.mpr ⟨hdrop, by simp, by
              intro key hkey value hvalue
              simp only [List.mem_singleton] at hvalue
              subst value
              intro heq
              subst key
              exact hfresh hkey⟩)

/-- A capacity-respecting store remains within the same positive capacity
after a successful upsert. -/
theorem streamUpsertEntries_length_le_capacity {Payload : Type*}
    (entries : List (StreamMemoryEntry Payload)) (memoryId : String)
    (payload : Payload) (limit : Nat)
    (hlimit : 0 < limit) (hlen : entries.length ≤ limit) :
    (streamUpsertEntries entries memoryId payload (some limit)).length ≤ limit := by
  classical
  unfold streamUpsertEntries
  split
  · rw [replaceStreamPayload_length]
    exact hlen
  · simp only [appendStreamEntry]
    split
    · simp only [List.length_append, List.length_singleton]
      omega
    · simp only [List.length_append, List.length_singleton, List.length_drop]
      have hpos : 0 < limit := hlimit
      have hdrop : entries.length - 1 + 1 ≤ limit := by omega
      simpa using hdrop

/-- The append-only revision counter `(current, cached)` used by the streaming wrapper. -/
local notation "StreamRevision" => Nat × Option Nat

/-- Every successful mutation advances the revision but preserves the old
cache marker, so a cache that was fresh becomes stale. -/
def advanceStreamRevision (revision : StreamRevision) : StreamRevision :=
  (revision.1 + 1, revision.2)

theorem advanceStreamRevision_current (revision : StreamRevision) :
    (advanceStreamRevision revision).1 = revision.1 + 1 := rfl

theorem advanceStreamRevision_cached (revision : StreamRevision) :
    (advanceStreamRevision revision).2 = revision.2 := rfl

theorem advanceStreamRevision_stales_fresh_cache (revision : StreamRevision)
    (hfresh : revision.2 = some revision.1) :
    (advanceStreamRevision revision).2 ≠
      some (advanceStreamRevision revision).1 := by
  rw [advanceStreamRevision_cached, advanceStreamRevision_current, hfresh]
  simp

/-- Pure state `(entries, revision)` carried by the streaming wrapper at the
store/revision boundary. -/
local notation "StreamingMemoryState" Payload:arg =>
  List (StreamMemoryEntry Payload) × StreamRevision

/-- Successful `upsert` transition on the abstract store state. -/
def applyStreamUpsert {Payload : Type*} (state : StreamingMemoryState Payload)
    (memoryId : String) (payload : Payload) (capacity : Option Nat) :
    StreamingMemoryState Payload :=
  (streamUpsertEntries state.1 memoryId payload capacity,
    advanceStreamRevision state.2)

/-- Every successful upsert advances the store version exactly once. -/
theorem applyStreamUpsert_revision {Payload : Type*}
    (state : StreamingMemoryState Payload) (memoryId : String)
    (payload : Payload) (capacity : Option Nat) :
    (applyStreamUpsert state memoryId payload capacity).2.1 =
      state.2.1 + 1 := rfl

/-- Upsert leaves the cached-version marker in place, so a previously fresh
snapshot is no longer fresh at the new store version. -/
theorem applyStreamUpsert_stales_fresh_cache {Payload : Type*}
    (state : StreamingMemoryState Payload) (memoryId : String)
    (payload : Payload) (capacity : Option Nat)
    (hfresh : state.2.2 = some state.2.1) :
    (applyStreamUpsert state memoryId payload capacity).2.2 ≠
      some (applyStreamUpsert state memoryId payload capacity).2.1 := by
  exact advanceStreamRevision_stales_fresh_cache state.2 hfresh

/-- Pure result type for the streaming wrapper's checked retraction: an
unknown ID fails without producing a new store state. -/
def streamRetractEntries {Payload : Type*} (entries : List (StreamMemoryEntry Payload))
    (memoryId : String) (_hunique : StreamMemoryIdsUnique entries) :
    Option (List (StreamMemoryEntry Payload)) :=
  if memoryId ∈ entries.map Prod.fst then
    some (entries.filter fun entry => entry.1 != memoryId)
  else none

/-- Retraction succeeds exactly when the requested ID is present. -/
theorem streamRetractEntries_isSome_iff {Payload : Type*}
    (entries : List (StreamMemoryEntry Payload)) (memoryId : String)
    (hunique : StreamMemoryIdsUnique entries) :
    (streamRetractEntries entries memoryId hunique).isSome ↔
      memoryId ∈ entries.map Prod.fst := by
  simp [streamRetractEntries]

/-- A successful retraction preserves the order of every surviving entry. -/
theorem streamRetractEntries_success_eq_filter {Payload : Type*}
    (entries : List (StreamMemoryEntry Payload)) (memoryId : String)
    (hunique : StreamMemoryIdsUnique entries)
    (hmemory : memoryId ∈ entries.map Prod.fst) :
    streamRetractEntries entries memoryId hunique =
      some (entries.filter fun entry => entry.1 != memoryId) := by
  simp [streamRetractEntries, hmemory]

/-- With unique store IDs, filtering a present key removes exactly one entry.
This is the list-level counterpart of deletion from the Python dictionary. -/
theorem streamRetractFilter_length {Payload : Type*}
    (entries : List (StreamMemoryEntry Payload)) (memoryId : String)
    (hunique : StreamMemoryIdsUnique entries)
    (hmemory : memoryId ∈ entries.map Prod.fst) :
    (entries.filter (fun entry => entry.1 != memoryId)).length + 1 =
      entries.length := by
  induction entries with
  | nil => simp at hmemory
  | cons entry entries ih =>
      simp only [StreamMemoryIdsUnique, List.map_cons, List.nodup_cons] at hunique
      rcases hunique with ⟨hhead, htail⟩
      by_cases heq : entry.1 = memoryId
      · have hnot : memoryId ∉ entries.map Prod.fst := by
          simpa [heq] using hhead
        have hfilter : entries.filter (fun item => item.1 != memoryId) = entries := by
          apply List.filter_eq_self.mpr
          intro item hitem
          have hne : item.1 ≠ memoryId := by
            intro heq'
            apply hnot
            exact List.mem_map.mpr ⟨item, hitem, heq'⟩
          simp [hne]
        simp [heq, hfilter]
      · have hmem : memoryId ∈ entries.map Prod.fst := by
          rcases List.mem_map.mp hmemory with ⟨item, hitem, hid⟩
          have hitem' : item = entry ∨ item ∈ entries := List.mem_cons.mp hitem
          rcases hitem' with hhead' | htail'
          · subst item
            exact False.elim (heq hid)
          · exact List.mem_map.mpr ⟨item, htail', hid⟩
        have hlen := ih htail hmem
        simp [heq, hlen]

/-- Successful retraction removes all occurrences of its ID from the
resulting ordered stream. -/
theorem streamRetractEntries_success_excludes_id {Payload : Type*}
    (entries : List (StreamMemoryEntry Payload)) (memoryId : String)
    (hunique : StreamMemoryIdsUnique entries)
    (hmemory : memoryId ∈ entries.map Prod.fst)
    (result : List (StreamMemoryEntry Payload))
    (hresult : streamRetractEntries entries memoryId hunique = some result) :
    memoryId ∉ result.map Prod.fst := by
  rw [streamRetractEntries_success_eq_filter entries memoryId hunique hmemory] at hresult
  cases hresult
  simp

/-- Every successful valid-store retraction decreases length by exactly one. -/
theorem streamRetractEntries_success_length {Payload : Type*}
    (entries : List (StreamMemoryEntry Payload)) (memoryId : String)
    (hunique : StreamMemoryIdsUnique entries)
    (hmemory : memoryId ∈ entries.map Prod.fst)
    (result : List (StreamMemoryEntry Payload))
    (hresult : streamRetractEntries entries memoryId hunique = some result) :
    result.length + 1 = entries.length := by
  rw [streamRetractEntries_success_eq_filter entries memoryId hunique hmemory] at hresult
  cases hresult
  exact streamRetractFilter_length entries memoryId hunique hmemory

/-- The wrapper transition applies a retraction only on success. -/
def applyStreamRetract {Payload : Type*} (state : StreamingMemoryState Payload)
    (memoryId : String) (hunique : StreamMemoryIdsUnique state.1) :
    Option (StreamingMemoryState Payload) := do
  let entries ← streamRetractEntries state.1 memoryId hunique
  pure (entries, advanceStreamRevision state.2)

/-- A missing ID leaves retraction unsuccessful; no mutated state is returned. -/
theorem applyStreamRetract_missing {Payload : Type*}
    (state : StreamingMemoryState Payload) (memoryId : String)
    (hunique : StreamMemoryIdsUnique state.1)
    (hmissing : memoryId ∉ state.1.map Prod.fst) :
    applyStreamRetract state memoryId hunique = none := by
  simp [applyStreamRetract, streamRetractEntries, hmissing]

/-- A successful retraction increments the current version exactly once. -/
theorem applyStreamRetract_revision {Payload : Type*}
    (state : StreamingMemoryState Payload) (memoryId : String)
    (hunique : StreamMemoryIdsUnique state.1)
    (result : StreamingMemoryState Payload)
    (hresult : applyStreamRetract state memoryId hunique = some result) :
    result.2.1 = state.2.1 + 1 := by
  cases hret : streamRetractEntries state.1 memoryId hunique <;>
    simp [applyStreamRetract, hret] at hresult
  cases hresult
  rfl

/-- Successful retraction invalidates a cache that was fresh before the
mutation, by the same revision rule as upsert. -/
theorem applyStreamRetract_stales_fresh_cache {Payload : Type*}
    (state result : StreamingMemoryState Payload) (memoryId : String)
    (hunique : StreamMemoryIdsUnique state.1)
    (hresult : applyStreamRetract state memoryId hunique = some result)
    (hfresh : state.2.2 = some state.2.1) :
    result.2.2 ≠ some result.2.1 := by
  have hcurrent : result.2.1 = state.2.1 + 1 :=
    applyStreamRetract_revision state memoryId hunique result hresult
  have hcached : result.2.2 = state.2.2 := by
    cases hret : streamRetractEntries state.1 memoryId hunique <;>
      simp [applyStreamRetract, hret] at hresult
    cases hresult
    rfl
  rw [hcached, hfresh, hcurrent]
  simp

end SelfReference.AgentMemoryPythonPort

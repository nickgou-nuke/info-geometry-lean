/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import SelfReference.AgentMemoryCompression

set_option autoImplicit false

/-!
# Finite farthest-point selection for memory topology

The Python `agent-memory-topology` routine chooses a first point by distance
from an embedding centroid, then repeatedly selects the unselected row with
largest nearest-selected distance. NumPy's `argmax` resolves ties by the
first row index, and the implementation realizes exclusion of selected rows
by setting their scores to `-1`.

This owner formalizes the recursive maximin step over a finite indexed
pseudometric cloud, including the lowest-index tie rule and the equivalence
of the `-1` mask to restricting the maximum to unselected indices. It also
formalizes the coordinate-wise centroid, exact-real Euclidean seed score,
and count-controlled prefix for nonempty indexed clouds. The Euclidean-prefix
constructor derives the metric-space point from the same coordinate row used
for centroid seeding. NumPy/SciPy floating-point behavior, dtype/array
conversion, and runtime refinement remain separate obligations; empty inputs
are excluded by the `n > 0` precondition.
-/

namespace SelfReference.AgentMemoryTopology.PointCloud

/-- Minimum distance from a point to a nonempty finite selected set. -/
noncomputable def memoryNearestSelectedDistance
    {V X : Type*} [PseudoMetricSpace X]
    (selected : Finset V) (hselected : selected.Nonempty)
    (encode : V → X) (x : V) : ℝ :=
  (selected.image fun y => dist (encode x) (encode y)).min'
    (hselected.image _)

/-- The nearest-selected distance is bounded by the distance to each selected
point. -/
theorem memoryNearestSelectedDistance_le
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (selected : Finset V) (hselected : selected.Nonempty)
    (encode : V → X) (x y : V) (hy : y ∈ selected) :
    memoryNearestSelectedDistance selected hselected encode x ≤
      dist (encode x) (encode y) := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)

/-- The nearest-selected distance is nonnegative. -/
theorem memoryNearestSelectedDistance_nonneg
    {V X : Type*} [PseudoMetricSpace X]
    (selected : Finset V) (hselected : selected.Nonempty)
    (encode : V → X) (x : V) :
    0 ≤ memoryNearestSelectedDistance selected hselected encode x := by
  classical
  change 0 ≤ (selected.image fun z => dist (encode x) (encode z)).min'
    (hselected.image _)
  have hmem : (selected.image fun z => dist (encode x) (encode z)).min'
      (hselected.image _) ∈ selected.image (fun z => dist (encode x) (encode z)) :=
    Finset.min'_mem _ _
  obtain ⟨z, _hz, hdist⟩ := Finset.mem_image.mp hmem
  rw [← hdist]
  exact dist_nonneg

/-- The mathematical nearest distance after adding one selected point is the
minimum of the previous nearest distance and the new point distance. For
unselected rows this is exactly Python's `np.minimum` cache update; selected
rows additionally use its separate `-1` sentinel. -/
theorem memoryNearestSelectedDistance_insert
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (selected : Finset V) (hselected : selected.Nonempty)
    (encode : V → X) (x y : V) :
    memoryNearestSelectedDistance (insert y selected)
        (Finset.insert_nonempty y selected) encode x =
      min (memoryNearestSelectedDistance selected hselected encode x)
        (dist (encode x) (encode y)) := by
  classical
  let oldValues := selected.image (fun z => dist (encode x) (encode z))
  let newValue := dist (encode x) (encode y)
  have holdNonempty : oldValues.Nonempty := hselected.image _
  have hvalues :
      (insert y selected).image (fun z => dist (encode x) (encode z)) =
        insert newValue oldValues := by
    simp [oldValues, newValue, Finset.image_insert]
  change ((insert y selected).image
      (fun z => dist (encode x) (encode z))).min' _ =
    min (oldValues.min' holdNonempty) newValue
  simpa only [hvalues] using
    (show (insert newValue oldValues).min'
        (Finset.insert_nonempty newValue oldValues) =
      min (oldValues.min' holdNonempty) newValue from by
      apply le_antisymm
      · apply le_min
        · exact Finset.min'_le _ _
            (Finset.mem_insert_of_mem (Finset.min'_mem oldValues holdNonempty))
        · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
      · apply Finset.le_min'
        intro z hz
        rcases Finset.mem_insert.mp hz with hz | hz
        · rw [hz]
          exact min_le_right _ _
        · exact (min_le_left _ _).trans (Finset.min'_le oldValues z hz))

/-- Choose the available finite index with maximum score, breaking ties by
the smallest original `Fin` index, matching NumPy `argmax` on row order. -/
noncomputable def memoryFarthestPointChoice {n : Nat}
    (available : Finset (Fin n)) (score : Fin n → ℝ)
    (hnonempty : available.Nonempty) :
    {i : Fin n // i ∈ available ∧
      ∀ j, j ∈ available →
        score j ≤ score i ∧ (score j = score i → i ≤ j)} := by
  classical
  let scoreValues := available.image score
  have hscoreValues : scoreValues.Nonempty := by
    obtain ⟨i, hi⟩ := hnonempty
    exact ⟨score i, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
  let best := scoreValues.max' hscoreValues
  have hbestMem : best ∈ scoreValues := by
    change scoreValues.max' hscoreValues ∈ scoreValues
    exact Finset.max'_mem scoreValues hscoreValues
  have hexists : ∃ i, i ∈ available ∧ score i = best :=
    Finset.mem_image.mp hbestMem
  let i₀ : Fin n := Classical.choose hexists
  have hi₀ := (Classical.choose_spec hexists).1
  have hscore₀ := (Classical.choose_spec hexists).2
  have hties : (available.filter fun i => score i = best).Nonempty := by
    exact ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hscore₀⟩⟩
  let winner := (available.filter fun i => score i = best).min' hties
  have hwinnerMem : winner ∈ available.filter (fun i => score i = best) :=
    Finset.min'_mem _ _
  have hwinner := Finset.mem_filter.mp hwinnerMem
  refine ⟨winner, hwinner.1, ?_⟩
  intro j hj
  have hjle : score j ≤ best :=
    Finset.le_max' scoreValues (score j)
      (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
  refine ⟨?_, ?_⟩
  · rw [hwinner.2]
    exact hjle
  · intro hsame
    apply Finset.min'_le (available.filter fun i => score i = best) j
    exact Finset.mem_filter.mpr ⟨hj, hsame.trans hwinner.2⟩

/-- Python's cache update sets old selected rows to `-1`, then takes the
minimum with distance to the newly selected row. -/
noncomputable def memoryFarthestPointCacheUpdate
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (selected : Finset V) (hselected : selected.Nonempty)
    (encode : V → X) (x y : V) : ℝ :=
  if x ∈ selected then -1 else
    min (memoryNearestSelectedDistance selected hselected encode x)
      (dist (encode x) (encode y))

/-- On every still-available row, the Python cache update agrees with the
nearest-distance function for the enlarged selected set. -/
theorem memoryFarthestPointCacheUpdate_eq_nearest_insert
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (selected : Finset V) (hselected : selected.Nonempty)
    (encode : V → X) (x y : V) (hx : x ∉ selected) :
    memoryFarthestPointCacheUpdate selected hselected encode x y =
      memoryNearestSelectedDistance (insert y selected)
        (Finset.insert_nonempty y selected) encode x := by
  rw [memoryFarthestPointCacheUpdate]
  rw [ite_eq_right hx]
  exact (memoryNearestSelectedDistance_insert selected hselected encode x y).symm

/-- Coordinate-wise arithmetic mean of a nonempty finite Euclidean embedding
cloud, matching the mathematical operation performed by NumPy `mean(axis=0)`.
Floating-point evaluation and NumPy dtype rules remain adapter obligations. -/
noncomputable def memoryEmbeddingCentroid {n d : Nat} (_hn : 0 < n)
    (embeddings : Fin n → Fin d → ℝ) : Fin d → ℝ :=
  fun coordinate =>
    (∑ point : Fin n, embeddings point coordinate) / (n : ℝ)

/-- Squared Euclidean distance from an embedding row to the coordinate-wise
centroid. This is the exact-real counterpart of the Python seed score
`sum((embeddings - center) ** 2, axis=1)`. -/
noncomputable def memoryCentroidSquaredScore {n d : Nat}
    (hn : 0 < n) (embeddings : Fin n → Fin d → ℝ) (point : Fin n) : ℝ :=
  ∑ coordinate : Fin d,
    (embeddings point coordinate - memoryEmbeddingCentroid hn embeddings coordinate) ^ 2

/-- Deterministic Euclidean centroid seed: maximize the exact squared score,
breaking ties by the least original row index as NumPy `argmax` does. -/
noncomputable def memoryEuclideanCentroidSeed {n d : Nat}
    (hn : 0 < n) (embeddings : Fin n → Fin d → ℝ) : Fin n :=
  (memoryFarthestPointChoice Finset.univ
    (memoryCentroidSquaredScore hn embeddings)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩).1

/-- The Euclidean centroid seed maximizes the exact coordinate-sum score. -/
theorem memoryEuclideanCentroidSeed_maximizes {n d : Nat}
    (hn : 0 < n) (embeddings : Fin n → Fin d → ℝ) (j : Fin n) :
    memoryCentroidSquaredScore hn embeddings j ≤
      memoryCentroidSquaredScore hn embeddings
        (memoryEuclideanCentroidSeed hn embeddings) :=
  ((memoryFarthestPointChoice Finset.univ
    (memoryCentroidSquaredScore hn embeddings)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩).2.2 j (Finset.mem_univ _)).1

/-- The supplied-center seed maximizes squared distance, with the tie rule
inherited from `memoryFarthestPointChoice`. -/
noncomputable def memoryCentroidFarthestSeed
    {n : Nat} {X : Type*} [PseudoMetricSpace X]
    (hn : 0 < n) (encode : Fin n → X) (center : X) : Fin n :=
  (memoryFarthestPointChoice Finset.univ
    (fun i => (dist (encode i) center) ^ 2)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩).1

/-- The supplied-center seed maximizes squared distance from its center. -/
theorem memoryCentroidFarthestSeed_maximizes
    {n : Nat} {X : Type*} [PseudoMetricSpace X]
    (hn : 0 < n) (encode : Fin n → X) (center : X) (j : Fin n) :
    (dist (encode j) center) ^ 2 ≤
      (dist (encode (memoryCentroidFarthestSeed hn encode center)) center) ^ 2 := by
  exact ((memoryFarthestPointChoice Finset.univ
    (fun i => (dist (encode i) center) ^ 2)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩).2.2 j (Finset.mem_univ _)).1

/-- The finite farthest-point step: among all row indices not yet selected,
maximize the minimum distance to the selected points. -/
noncomputable def memoryFarthestPointStep
    {n : Nat} {X : Type*} [PseudoMetricSpace X]
    (selected : Finset (Fin n))
    (hselected : selected.Nonempty)
    (havail : (Finset.univ \ selected).Nonempty)
    (encode : Fin n → X) : Fin n :=
  (memoryFarthestPointChoice (Finset.univ \ selected)
    (fun i => memoryNearestSelectedDistance selected hselected encode i)
    havail).1

/-- The step always selects a vertex of the cloud that has not already been
selected. -/
theorem memoryFarthestPointStep_mem
    {n : Nat} {X : Type*} [PseudoMetricSpace X]
    (selected : Finset (Fin n))
    (hselected : selected.Nonempty)
    (havail : (Finset.univ \ selected).Nonempty)
    (encode : Fin n → X) :
    memoryFarthestPointStep selected hselected havail encode ∈ Finset.univ \ selected :=
  (memoryFarthestPointChoice (Finset.univ \ selected)
    (fun i => memoryNearestSelectedDistance selected hselected encode i)
    havail).2.1

/-- Every available point has nearest-selected distance no greater than the
point chosen by the farthest-point step. -/
theorem memoryFarthestPointStep_maximizes
    {n : Nat} {X : Type*} [PseudoMetricSpace X]
    (selected : Finset (Fin n))
    (hselected : selected.Nonempty)
    (havail : (Finset.univ \ selected).Nonempty)
    (encode : Fin n → X)
    (j : Fin n) (hj : j ∈ Finset.univ \ selected) :
    memoryNearestSelectedDistance selected hselected encode j ≤
      memoryNearestSelectedDistance selected hselected encode
        (memoryFarthestPointStep selected hselected havail encode) :=
  ((memoryFarthestPointChoice (Finset.univ \ selected)
    (fun i => memoryNearestSelectedDistance selected hselected encode i)
    havail).2.2 j hj).1

/-- Python's `nearest[selected] = -1` mask has the same maximizers as
restricting to unselected vertices, because every genuine nearest distance is
nonnegative. -/
theorem memoryFarthestPointStep_maximizes_masked_score
    {n : Nat} {X : Type*} [PseudoMetricSpace X]
    (selected : Finset (Fin n))
    (hselected : selected.Nonempty)
    (havail : (Finset.univ \ selected).Nonempty)
    (encode : Fin n → X) (j : Fin n) :
    (if j ∈ selected then (-1 : ℝ) else
        memoryNearestSelectedDistance selected hselected encode j) ≤
      (if memoryFarthestPointStep selected hselected havail encode ∈ selected
       then (-1 : ℝ) else memoryNearestSelectedDistance selected hselected encode
        (memoryFarthestPointStep selected hselected havail encode)) := by
  have hchosen := memoryFarthestPointStep_mem
    selected hselected havail encode
  have hchosenNot : memoryFarthestPointStep selected hselected havail encode ∉
      selected := (Finset.mem_sdiff.mp hchosen).2
  by_cases hj : j ∈ selected
  · have hnonneg := memoryNearestSelectedDistance_nonneg selected hselected encode
      (memoryFarthestPointStep selected hselected havail encode)
    simp only [hj, hchosenNot, ite_true, ite_false]
    linarith
  · have hjAvailable : j ∈ Finset.univ \ selected :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
    simp only [hj, hchosenNot, ite_false]
    exact memoryFarthestPointStep_maximizes
      selected hselected havail encode j hjAvailable

/-- Continue a farthest-point sequence from an already selected nonempty
set. The recursion stops early if the cloud has no remaining point. -/
noncomputable def memoryFarthestPointTail {n : Nat} {X : Type*}
    [PseudoMetricSpace X] (encode : Fin n → X) :
    (fuel : Nat) → (selected : Finset (Fin n)) → selected.Nonempty → List (Fin n)
  | 0, _, _ => []
  | fuel + 1, selected, hselected =>
      if havail : (Finset.univ \ selected).Nonempty then
        let next := memoryFarthestPointStep selected hselected havail encode
        next :: memoryFarthestPointTail encode fuel (insert next selected)
          (Finset.insert_nonempty next selected)
      else []
termination_by fuel _ _ => fuel

/-- If at least `fuel` cloud points remain, the tail performs exactly that
many distinct farthest-point selections. -/
theorem memoryFarthestPointTail_length {n : Nat} {X : Type*}
    [PseudoMetricSpace X] (encode : Fin n → X) (fuel : Nat)
    (selected : Finset (Fin n)) (hselected : selected.Nonempty)
    (hcapacity : selected.card + fuel ≤ n) :
    (memoryFarthestPointTail encode fuel selected hselected).length = fuel := by
  induction fuel generalizing selected with
  | zero => simp [memoryFarthestPointTail]
  | succ fuel ih =>
      have hcard_lt : selected.card < n := by linarith [hcapacity]
      have havail : (Finset.univ \ selected).Nonempty := by
        by_contra hnone
        have hempty : Finset.univ \ selected = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hnone
        have hsubset : Finset.univ ⊆ selected :=
          (Finset.sdiff_eq_empty_iff_subset.mp hempty)
        have hcard : n ≤ selected.card := by
          simpa using Finset.card_le_card hsubset
        exact absurd hcard (not_le_of_gt hcard_lt)
      let next := memoryFarthestPointStep selected hselected havail encode
      have hnext_not : next ∉ selected := by
        have hmem := memoryFarthestPointStep_mem selected hselected havail encode
        exact (Finset.mem_sdiff.mp hmem).2
      have hcard_insert : (insert next selected).card = selected.card + 1 :=
        Finset.card_insert_of_notMem hnext_not
      have hcapacity' : (insert next selected).card + fuel ≤ n := by
        linarith [hcapacity, hcard_insert]
      simp [memoryFarthestPointTail, havail]
      rw [ih (insert next selected) (Finset.insert_nonempty next selected)
        hcapacity']

/-- Every point appended by a tail was outside the set selected before the
tail began. -/
theorem memoryFarthestPointTail_not_mem_initial {n : Nat} {X : Type*}
    [PseudoMetricSpace X] (encode : Fin n → X) (fuel : Nat)
    (selected : Finset (Fin n)) (hselected : selected.Nonempty)
    (hcapacity : selected.card + fuel ≤ n) :
    ∀ x ∈ memoryFarthestPointTail encode fuel selected hselected,
      x ∉ selected := by
  induction fuel generalizing selected with
  | zero => simp [memoryFarthestPointTail]
  | succ fuel ih =>
      have hcard_lt : selected.card < n := by linarith [hcapacity]
      have havail : (Finset.univ \ selected).Nonempty := by
        by_contra hnone
        have hempty : Finset.univ \ selected = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hnone
        have hsubset : Finset.univ ⊆ selected :=
          Finset.sdiff_eq_empty_iff_subset.mp hempty
        have hcard : n ≤ selected.card := by
          simpa using Finset.card_le_card hsubset
        exact absurd hcard (not_le_of_gt hcard_lt)
      let next := memoryFarthestPointStep selected hselected havail encode
      have hnext_not : next ∉ selected := by
        have hmem := memoryFarthestPointStep_mem selected hselected havail encode
        exact (Finset.mem_sdiff.mp hmem).2
      have hcard_insert : (insert next selected).card = selected.card + 1 :=
        Finset.card_insert_of_notMem hnext_not
      have hcapacity' : (insert next selected).card + fuel ≤ n := by linarith [hcapacity, hcard_insert]
      intro x hx
      simp [memoryFarthestPointTail, havail] at hx
      rcases hx with rfl | hx
      · exact hnext_not
      · have hnot := ih (insert next selected)
          (Finset.insert_nonempty next selected) hcapacity' x hx
        intro hxselected
        exact hnot (Finset.mem_insert_of_mem hxselected)

/-- The recursive farthest-point tail never repeats an index. -/
theorem memoryFarthestPointTail_nodup {n : Nat} {X : Type*}
    [PseudoMetricSpace X] (encode : Fin n → X) (fuel : Nat)
    (selected : Finset (Fin n)) (hselected : selected.Nonempty)
    (hcapacity : selected.card + fuel ≤ n) :
    (memoryFarthestPointTail encode fuel selected hselected).Nodup := by
  induction fuel generalizing selected with
  | zero => simp [memoryFarthestPointTail]
  | succ fuel ih =>
      have hcard_lt : selected.card < n := by linarith [hcapacity]
      have havail : (Finset.univ \ selected).Nonempty := by
        by_contra hnone
        have hempty : Finset.univ \ selected = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hnone
        have hsubset : Finset.univ ⊆ selected :=
          Finset.sdiff_eq_empty_iff_subset.mp hempty
        have hcard : n ≤ selected.card := by
          simpa using Finset.card_le_card hsubset
        exact absurd hcard (not_le_of_gt hcard_lt)
      let next := memoryFarthestPointStep selected hselected havail encode
      have hnext_not : next ∉ selected := by
        have hmem := memoryFarthestPointStep_mem selected hselected havail encode
        exact (Finset.mem_sdiff.mp hmem).2
      have hcard_insert : (insert next selected).card = selected.card + 1 :=
        Finset.card_insert_of_notMem hnext_not
      have hcapacity' : (insert next selected).card + fuel ≤ n := by linarith [hcapacity, hcard_insert]
      have htailNodup := ih (insert next selected)
        (Finset.insert_nonempty next selected) hcapacity'
      have hnext_not_tail : next ∉
          memoryFarthestPointTail encode fuel (insert next selected)
            (Finset.insert_nonempty next selected) := by
        have hnot := memoryFarthestPointTail_not_mem_initial encode fuel
          (insert next selected) (Finset.insert_nonempty next selected)
          hcapacity' next
        intro hmem
        exact hnot hmem (Finset.mem_insert_self _ _)
      simp [memoryFarthestPointTail, havail, next, htailNodup,
        hnext_not_tail]

/-- Requested result length for `_farthest_point_indices` on a nonempty
cloud. The helper always returns its centroid seed, even when `count ≤ 0`,
then grows to `min(count, n)` when the count is positive. -/
def memoryFarthestPointTargetLength (n : Nat) (count : Int) : Nat :=
  min n (max 1 count.toNat)

/-- The helper's unconditional seed means a nonpositive count still yields one
index whenever the cloud is nonempty. -/
theorem memoryFarthestPointTargetLength_nonpos {n : Nat}
    (hn : 0 < n) (count : Int) (hcount : count ≤ 0) :
    memoryFarthestPointTargetLength n count = 1 := by
  simp [memoryFarthestPointTargetLength, Int.toNat_of_nonpos hcount,
    Nat.min_eq_right (Nat.succ_le_of_lt hn)]

/-- Start with a chosen seed, then return the requested prefix of the
deterministic maximin order. The nonempty-cloud hypothesis reflects that the
Python helper calls `argmax` on the seed scores and therefore has no empty
input result. -/
noncomputable def memoryFarthestPointPrefix {n : Nat} {X : Type*}
    [PseudoMetricSpace X] (_hn : 0 < n) (encode : Fin n → X)
    (seed : Fin n) (count : Int) : List (Fin n) :=
  seed :: memoryFarthestPointTail encode
    (memoryFarthestPointTargetLength n count - 1) {seed}
    (Finset.singleton_nonempty seed)

/-- The farthest-point prefix has exactly the Python helper's clamped length
on a nonempty indexed cloud, including its seed-first behavior for a
nonpositive count. -/
theorem memoryFarthestPointPrefix_length {n : Nat} {X : Type*}
    [PseudoMetricSpace X] (hn : 0 < n) (encode : Fin n → X)
    (seed : Fin n) (count : Int) :
    (memoryFarthestPointPrefix hn encode seed count).length =
      memoryFarthestPointTargetLength n count := by
  have htarget_pos : 0 < memoryFarthestPointTargetLength n count := by
    unfold memoryFarthestPointTargetLength
    apply lt_min hn
    omega
  have htarget_le : memoryFarthestPointTargetLength n count ≤ n :=
    Nat.min_le_left _ _
  simp only [memoryFarthestPointPrefix, List.length_cons]
  have htail := memoryFarthestPointTail_length encode
    (memoryFarthestPointTargetLength n count - 1) {seed}
    (Finset.singleton_nonempty seed) (by simp; omega)
  rw [htail]
  omega

/-- No input row appears twice in the deterministic prefix. -/
theorem memoryFarthestPointPrefix_nodup {n : Nat} {X : Type*}
    [PseudoMetricSpace X] (hn : 0 < n) (encode : Fin n → X)
    (seed : Fin n) (count : Int) :
    (memoryFarthestPointPrefix hn encode seed count).Nodup := by
  have htarget_pos : 0 < memoryFarthestPointTargetLength n count := by
    unfold memoryFarthestPointTargetLength
    apply lt_min hn
    omega
  have htarget_le : memoryFarthestPointTargetLength n count ≤ n :=
    Nat.min_le_left _ _
  have htailCapacity : ({seed} : Finset (Fin n)).card +
      (memoryFarthestPointTargetLength n count - 1) ≤ n := by
    simp
    have hsub : memoryFarthestPointTargetLength n count - 1 + 1 =
        memoryFarthestPointTargetLength n count := by omega
    omega
  have htailNodup := memoryFarthestPointTail_nodup encode
    (memoryFarthestPointTargetLength n count - 1) {seed}
    (Finset.singleton_nonempty seed) htailCapacity
  have hseedNotTail : seed ∉ memoryFarthestPointTail encode
      (memoryFarthestPointTargetLength n count - 1) {seed}
      (Finset.singleton_nonempty seed) := by
    have hnot := memoryFarthestPointTail_not_mem_initial encode
      (memoryFarthestPointTargetLength n count - 1) {seed}
      (Finset.singleton_nonempty seed) htailCapacity seed
    intro hmem
    exact hnot hmem (Finset.mem_singleton_self _)
  change (seed :: memoryFarthestPointTail encode
    (memoryFarthestPointTargetLength n count - 1) {seed}
    (Finset.singleton_nonempty seed)).Nodup
  exact List.nodup_cons.mpr ⟨hseedNotTail, htailNodup⟩

/-- The Euclidean-coordinate prefix uses the coordinate centroid seed and
maps each same input row through `encode` for the later metric steps. This
ties the seed data and metric data to one row-indexed embedding source. -/
noncomputable def memoryEuclideanFarthestPointPrefix {n d : Nat} {X : Type*}
    [PseudoMetricSpace X] (hn : 0 < n)
    (embeddings : Fin n → Fin d → ℝ) (encode : (Fin d → ℝ) → X)
    (count : Int) : List (Fin n) :=
  memoryFarthestPointPrefix hn (fun i => encode (embeddings i))
    (memoryEuclideanCentroidSeed hn embeddings) count

/-- Exact-real Euclidean FMD-style prefix uses the clamped helper length. -/
theorem memoryEuclideanFarthestPointPrefix_length {n d : Nat} {X : Type*}
    [PseudoMetricSpace X] (hn : 0 < n)
    (embeddings : Fin n → Fin d → ℝ) (encode : (Fin d → ℝ) → X)
    (count : Int) :
    (memoryEuclideanFarthestPointPrefix hn embeddings encode count).length =
      memoryFarthestPointTargetLength n count :=
  memoryFarthestPointPrefix_length hn (fun i => encode (embeddings i))
    (memoryEuclideanCentroidSeed hn embeddings) count

/-- The Euclidean-seeded prefix also contains no repeated input row. -/
theorem memoryEuclideanFarthestPointPrefix_nodup {n d : Nat} {X : Type*}
    [PseudoMetricSpace X] (hn : 0 < n)
    (embeddings : Fin n → Fin d → ℝ) (encode : (Fin d → ℝ) → X)
    (count : Int) :
    (memoryEuclideanFarthestPointPrefix hn embeddings encode count).Nodup :=
  memoryFarthestPointPrefix_nodup hn (fun i => encode (embeddings i))
    (memoryEuclideanCentroidSeed hn embeddings) count

end SelfReference.AgentMemoryTopology.PointCloud

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import SelfReference.AgentMemoryTopology

set_option autoImplicit false

universe u v

/-!
# Finite representative compression for memory Rips complexes

This module proves a finite-stage guarantee for vertex compression. A map to
selected representatives that moves every encoded point by at most `ε` sends
each Rips face at scale `r` to a face on the selected vertex set at scale
`r + 2ε`. Its nerve induces a map on the existing homology persistence
modules, but it does not assert an equivalence of complexes or barcode
stability.
-/

namespace SelfReference.AgentMemoryTopology.PointCloud

local notation "memoryRipsFacePoset" vertices:arg encode:arg scale:arg =>
  {σ : Finset _ // σ ∈ memoryRipsComplex vertices encode scale}

open CategoryTheory
open scoped NNReal

/-- Replacing each vertex of a Rips face by a selected representative at
distance at most `ε` produces a Rips face at scale `r + 2ε`. -/
theorem memoryRipsFaces_representative_image
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices selected : Finset V) (encode : V → X)
    (representative : V → V) {r ε : ℝ≥0}
    (hselected : ∀ x ∈ vertices, representative x ∈ selected)
    (hclose : ∀ x ∈ vertices,
      dist (encode x) (encode (representative x)) ≤ (ε : ℝ))
    {σ : Finset V} (hσ : σ ∈ memoryRipsFaces vertices encode r) :
    σ.image representative ∈
      memoryRipsFaces selected encode (r + 2 * ε) := by
  rcases hσ with ⟨hne, hsubset, hdiam⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases hne with ⟨x, hx⟩
    exact ⟨representative x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact hselected x (hsubset hx)
  · intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    have hxclose := hclose x (hsubset hx)
    have hyclose := hclose y (hsubset hy)
    have hxclose' : dist (encode (representative x)) (encode x) ≤ (ε : ℝ) := by
      simpa [dist_comm] using hxclose
    have hxyclose : dist (encode y) (encode (representative y)) ≤ (ε : ℝ) :=
      hyclose
    calc
      dist (encode (representative x)) (encode (representative y)) ≤
          dist (encode (representative x)) (encode x) +
            dist (encode x) (encode (representative y)) := dist_triangle _ _ _
      _ ≤ dist (encode (representative x)) (encode x) +
          (dist (encode x) (encode y) +
            dist (encode y) (encode (representative y))) := by
              exact add_le_add (le_refl _)
                (dist_triangle (encode x) (encode y) (encode (representative y)))
      _ ≤ (ε : ℝ) + ((r : ℝ) + (ε : ℝ)) := by
        exact add_le_add hxclose' (add_le_add (hdiam x hx y hy) hxyclose)
      _ = ((r + 2 * ε : ℝ≥0) : ℝ) := by
        push_cast
        ring

/-- Representative compression fixes every face already supported on the
selected vertices when the representative map fixes those vertices. -/
theorem memoryRipsFaces_image_eq_self_of_subset_selected
    {V : Type*} [DecidableEq V] (selected : Finset V)
    (representative : V → V) (hfix : ∀ x ∈ selected, representative x = x)
    {σ : Finset V} (hσ : σ ⊆ selected) :
    σ.image representative = σ := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, hxy⟩
    rw [← hxy, hfix y (hσ hy)]
    exact hy
  · intro hx
    exact Finset.mem_image.mpr ⟨x, hx, hfix x (hσ hx)⟩

/-- A finite landmark set is an `ε`-cover of the original finite point cloud
when each cloud vertex lies within `ε` of one selected landmark. The first
field records that the landmarks themselves belong to the cloud. -/
def IsMemoryLandmarkCover
    {V X : Type*} [PseudoMetricSpace X]
    (vertices selected : Finset V) (encode : V → X) (ε : ℝ≥0) : Prop :=
  selected ⊆ vertices ∧
    ∀ x ∈ vertices, ∃ y ∈ selected,
      dist (encode x) (encode y) ≤ (ε : ℝ)

/-- A set of landmarks is `ε`-separated when distinct selected vertices are
strictly farther apart than `ε`. -/
def IsMemoryLandmarkSeparated
    {V X : Type*} [PseudoMetricSpace X]
    (selected : Finset V) (encode : V → X) (ε : ℝ≥0) : Prop :=
  ∀ x ∈ selected, ∀ y ∈ selected, x ≠ y →
    (ε : ℝ) < dist (encode x) (encode y)

/-- Adding a point whose distance from every old landmark exceeds `ε`
preserves `ε`-separation. -/
theorem IsMemoryLandmarkSeparated.insert_of_far
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    {selected : Finset V} {encode : V → X} {ε : ℝ≥0}
    (hsep : IsMemoryLandmarkSeparated selected encode ε)
    (x : V)
    (hfar : ∀ y ∈ selected, (ε : ℝ) < dist (encode x) (encode y)) :
    IsMemoryLandmarkSeparated (insert x selected) encode ε := by
  intro a ha b hb hab
  by_cases hax : a = x
  · subst a
    rcases Finset.mem_insert.mp hb with hbx | hb
    · subst b
      exact (hab rfl).elim
    · exact hfar b hb
  · have ha' : a ∈ selected := by
      rcases Finset.mem_insert.mp ha with ha | ha
      · exact (hax ha).elim
      · exact ha
    by_cases hbx : b = x
    · subst b
      simpa [dist_comm] using hfar a ha'
    · have hb' : b ∈ selected := by
        rcases Finset.mem_insert.mp hb with hb | hb
        · exact (hbx hb).elim
        · exact hb
      exact hsep a ha' b hb' hab

/-- A separated landmark set covers a finite cloud at radius `ε` exactly
when no omitted cloud point can be adjoined while preserving strict
`ε`-separation. This characterization is independent of the algorithm used
to construct the landmark set. -/
theorem IsMemoryLandmarkSeparated.cover_iff_singlePointMaximal
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices selected : Finset V) (encode : V → X) (ε : ℝ≥0)
    (hsubset : selected ⊆ vertices)
    (hsep : IsMemoryLandmarkSeparated selected encode ε) :
    IsMemoryLandmarkCover vertices selected encode ε ↔
      ∀ x ∈ vertices, x ∉ selected →
        ¬ IsMemoryLandmarkSeparated (insert x selected) encode ε := by
  constructor
  · intro hcover x hx hxnot hinsert
    obtain ⟨y, hy, hxy⟩ := hcover.2 x hx
    have hne : x ≠ y := by
      intro hEq
      apply hxnot
      rw [hEq]
      exact hy
    have hstrict : (ε : ℝ) < dist (encode x) (encode y) :=
      hinsert x (Finset.mem_insert_self x selected) y
        (Finset.mem_insert_of_mem hy) hne
    exact (not_lt_of_ge hxy) hstrict
  · intro hmax
    refine ⟨hsubset, ?_⟩
    intro x hx
    by_cases hxsel : x ∈ selected
    · exact ⟨x, hxsel, by simp⟩
    · by_contra hnone
      have hfar : ∀ y ∈ selected,
          (ε : ℝ) < dist (encode x) (encode y) := by
        intro y hy
        by_contra hnot
        apply hnone
        exact ⟨y, hy, le_of_not_gt hnot⟩
      have hinsert : IsMemoryLandmarkSeparated (insert x selected) encode ε :=
        hsep.insert_of_far x hfar
      exact (hmax x hx hxsel) hinsert

/-- Choose a largest-cardinality `ε`-separated subset of the finite cloud.
The maximality field quantifies over every separated subset of `vertices`, so
the selection theorem below obtains its covering guarantee from maximality. -/
noncomputable def memoryLandmarkSelectionData
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (ε : ℝ≥0) :
    {selected : Finset V // selected ⊆ vertices ∧
      IsMemoryLandmarkSeparated selected encode ε ∧
      ∀ candidate, candidate ⊆ vertices →
        IsMemoryLandmarkSeparated candidate encode ε →
          candidate.card ≤ selected.card} := by
  classical
  let candidates := vertices.powerset.filter
    (fun selected => IsMemoryLandmarkSeparated selected encode ε)
  have hnonempty : candidates.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩⟩
    intro x hx y hy hxy
    simp at hx
  let choice := Finset.exists_max_image candidates Finset.card hnonempty
  let selected := Classical.choose choice
  have hselected := (Classical.choose_spec choice).1
  have hmax := (Classical.choose_spec choice).2
  have hselected' := Finset.mem_filter.mp hselected
  refine ⟨selected, ?_⟩
  refine ⟨Finset.mem_powerset.mp hselected'.1, hselected'.2, ?_⟩
  intro candidate hsubset hsep
  exact hmax candidate
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsubset, hsep⟩)

/-- The selected finite set underlying the maximum-cardinality packing. -/
noncomputable def memoryLandmarkSelection
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (ε : ℝ≥0) : Finset V :=
  (memoryLandmarkSelectionData vertices encode ε).1

/-- A maximum-cardinality separated landmark set covers the original cloud
within its separation radius. -/
theorem memoryLandmarkSelection_isCover
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (ε : ℝ≥0) :
    IsMemoryLandmarkCover vertices
      (memoryLandmarkSelection vertices encode ε) encode ε := by
  classical
  let selected := memoryLandmarkSelection vertices encode ε
  have hsubset : selected ⊆ vertices :=
    (memoryLandmarkSelectionData vertices encode ε).2.1
  have hsep : IsMemoryLandmarkSeparated selected encode ε :=
    (memoryLandmarkSelectionData vertices encode ε).2.2.1
  have hmax := (memoryLandmarkSelectionData vertices encode ε).2.2.2
  refine ⟨hsubset, ?_⟩
  intro x hx
  by_cases hxs : x ∈ selected
  · exact ⟨x, hxs, by simp⟩
  · by_contra hnone
    have hfar : ∀ y ∈ selected,
        (ε : ℝ) < dist (encode x) (encode y) := by
      intro y hy
      by_contra hnot
      exact hnone ⟨y, hy, le_of_not_gt hnot⟩
    have hinsert : IsMemoryLandmarkSeparated (insert x selected) encode ε :=
      hsep.insert_of_far x hfar
    have hcard := hmax (insert x selected)
      (Finset.insert_subset_iff.mpr ⟨hx, hsubset⟩) hinsert
    change (insert x selected).card ≤ selected.card at hcard
    rw [Finset.card_insert_of_notMem hxs] at hcard
    omega


/-- Finite Boolean fold testing whether `x` is far from every element of
`selected`, without classical decidability of an unbounded universal claim. -/
def memoryGreedyLandmarkAccept {V : Type*} [DecidableEq V]
    (far : V → V → Bool) (selected : Finset V) (x : V) : Bool :=
  Finset.fold (fun a b : Bool => a && b) true (fun y => far x y) selected

/-- The finite Boolean test is true exactly when every selected vertex passes
the supplied pairwise separation test. -/
theorem memoryGreedyLandmarkAccept_eq_true_iff
    {V : Type*} [DecidableEq V] (far : V → V → Bool)
    (selected : Finset V) (x : V) :
    memoryGreedyLandmarkAccept far selected x = true ↔
      ∀ y ∈ selected, far x y = true := by
  induction selected using Finset.induction_on with
  | empty => simp [memoryGreedyLandmarkAccept]
  | @insert y selected hy ih =>
      simp only [memoryGreedyLandmarkAccept, Finset.fold_insert hy,
        Bool.and_eq_true, Finset.mem_insert, forall_eq_or_imp]
      exact and_congr_right fun _ => ih

/-- A failed finite acceptance fold has a concrete selected witness whose
pairwise Boolean test fails. -/
theorem memoryGreedyLandmarkAccept_eq_false_iff
    {V : Type*} [DecidableEq V] (far : V → V → Bool)
    (selected : Finset V) (x : V) :
    memoryGreedyLandmarkAccept far selected x = false ↔
      ∃ y ∈ selected, far x y = false := by
  classical
  constructor
  · intro hfalse
    by_contra hnone
    have hall : ∀ y ∈ selected, far x y = true := by
      intro y hy
      cases htest : far x y with
      | false => exact (hnone ⟨y, hy, htest⟩).elim
      | true => rfl
    have htrue := (memoryGreedyLandmarkAccept_eq_true_iff far selected x).2 hall
    rw [hfalse] at htrue
    contradiction
  · rintro ⟨y, hy, hfar⟩
    have hnot : memoryGreedyLandmarkAccept far selected x ≠ true := by
      intro htrue
      have := (memoryGreedyLandmarkAccept_eq_true_iff far selected x).1 htrue y hy
      rw [hfar] at this
      contradiction
    cases htest : memoryGreedyLandmarkAccept far selected x <;> simp_all

/-- Once a candidate fails against a finite selected set, enlarging that set
cannot make the candidate pass: the failed witness remains present. -/
theorem memoryGreedyLandmarkAccept_false_of_subset
    {V : Type*} [DecidableEq V] (far : V → V → Bool)
    {selected larger : Finset V} (hsubset : selected ⊆ larger) (x : V)
    (hfalse : memoryGreedyLandmarkAccept far selected x = false) :
    memoryGreedyLandmarkAccept far larger x = false := by
  obtain ⟨y, hy, hfar⟩ :=
    (memoryGreedyLandmarkAccept_eq_false_iff far selected x).1 hfalse
  exact (memoryGreedyLandmarkAccept_eq_false_iff far larger x).2
    ⟨y, hsubset hy, hfar⟩

/-- One greedy landmark update. A vertex is kept exactly when the supplied
Boolean `far` test certifies it as separated from every landmark already
selected. The metric meaning of the test is stated separately in the
soundness theorem. -/
def memoryGreedyLandmarkStep {V : Type*} [DecidableEq V]
    (far : V → V → Bool) (selected : Finset V) (x : V) : Finset V :=
  if memoryGreedyLandmarkAccept far selected x = true then
    insert x selected else selected

/-- Reprocessing a vertex immediately after its greedy update is idempotent:
an accepted point is already present, and a rejected point leaves the set
unchanged. -/
theorem memoryGreedyLandmarkStep_idempotent
    {V : Type*} [DecidableEq V] (far : V → V → Bool)
    (selected : Finset V) (x : V) :
    memoryGreedyLandmarkStep far
      (memoryGreedyLandmarkStep far selected x) x =
        memoryGreedyLandmarkStep far selected x := by
  by_cases h : memoryGreedyLandmarkAccept far selected x = true
  · simp [memoryGreedyLandmarkStep, h]
  · simp [memoryGreedyLandmarkStep, h]

/-- A selected vertex is a fixed point of its own greedy step. -/
theorem memoryGreedyLandmarkStep_eq_self_of_mem
    {V : Type*} [DecidableEq V] (far : V → V → Bool)
    {selected : Finset V} {x : V} (hx : x ∈ selected) :
    memoryGreedyLandmarkStep far selected x = selected := by
  by_cases h : memoryGreedyLandmarkAccept far selected x = true
  · simp [memoryGreedyLandmarkStep, h, hx]
  · simp [memoryGreedyLandmarkStep, h]

/-- If a greedy step leaves a set fixed, it also leaves every larger set fixed.
An accepted vertex belongs to the old set; a rejected vertex retains its
failed witness in every superset. -/
theorem memoryGreedyLandmarkStep_eq_self_of_superset
    {V : Type*} [DecidableEq V] (far : V → V → Bool)
    {selected larger : Finset V} (hsubset : selected ⊆ larger) (x : V)
    (hfixed : memoryGreedyLandmarkStep far selected x = selected) :
    memoryGreedyLandmarkStep far larger x = larger := by
  by_cases h : memoryGreedyLandmarkAccept far selected x = true
  · have hx : x ∈ selected := by
      have hinsert : insert x selected = selected := by
        simpa [memoryGreedyLandmarkStep, h] using hfixed
      rw [← hinsert]
      exact Finset.mem_insert_self x selected
    exact memoryGreedyLandmarkStep_eq_self_of_mem far (hsubset hx)
  · have hfalse : memoryGreedyLandmarkAccept far selected x = false :=
      Bool.eq_false_of_not_eq_true h
    have hlarger := memoryGreedyLandmarkAccept_false_of_subset
      far hsubset x hfalse
    simp [memoryGreedyLandmarkStep, hlarger]

/-- Run the finite greedy landmark pass over an ordered list of cloud
vertices. Repeated inputs are harmless because insertion is set-valued. -/
def memoryGreedyLandmarkRun {V : Type*} [DecidableEq V]
    (far : V → V → Bool) : Finset V → List V → Finset V
  | selected, [] => selected
  | selected, x :: xs =>
      memoryGreedyLandmarkRun far
        (memoryGreedyLandmarkStep far selected x) xs

/-- Every initially selected landmark remains selected after a greedy pass. -/
theorem memoryGreedyLandmarkRun_seed_subset
    {V : Type*} [DecidableEq V] (far : V → V → Bool)
    (selected : Finset V) (points : List V) :
    selected ⊆ memoryGreedyLandmarkRun far selected points := by
  induction points generalizing selected with
  | nil => exact Finset.Subset.rfl
  | cons x xs ih =>
      by_cases h : ∀ z ∈ selected, far x z = true
      · change selected ⊆ memoryGreedyLandmarkRun far
          (memoryGreedyLandmarkStep far selected x) xs
        have htest : memoryGreedyLandmarkAccept far selected x = true :=
          (memoryGreedyLandmarkAccept_eq_true_iff far selected x).2 h
        rw [memoryGreedyLandmarkStep, if_pos htest]
        exact Finset.Subset.trans (by
          intro y hy
          exact Finset.mem_insert_of_mem hy) (ih (insert x selected))
      · change selected ⊆ memoryGreedyLandmarkRun far
          (memoryGreedyLandmarkStep far selected x) xs
        have htest : memoryGreedyLandmarkAccept far selected x ≠ true := by
          intro ht
          exact h ((memoryGreedyLandmarkAccept_eq_true_iff far selected x).1 ht)
        rw [memoryGreedyLandmarkStep, if_neg htest]
        exact ih selected

/-- Every input vertex is a fixed point of one more greedy step after the
whole pass has finished. -/
theorem memoryGreedyLandmarkRun_fixed_points
    {V : Type*} [DecidableEq V] (far : V → V → Bool)
    (selected : Finset V) (points : List V) :
    ∀ x ∈ points,
      memoryGreedyLandmarkStep far
        (memoryGreedyLandmarkRun far selected points) x =
          memoryGreedyLandmarkRun far selected points := by
  induction points generalizing selected with
  | nil => simp
  | cons x xs ih =>
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with hy | hy
      · subst y
        change memoryGreedyLandmarkStep far
          (memoryGreedyLandmarkRun far
            (memoryGreedyLandmarkStep far selected x) xs) x = _
        exact memoryGreedyLandmarkStep_eq_self_of_superset far
          (memoryGreedyLandmarkRun_seed_subset far
            (memoryGreedyLandmarkStep far selected x) xs)
          x (memoryGreedyLandmarkStep_idempotent far selected x)
      · exact ih (memoryGreedyLandmarkStep far selected x) y hy

/-- A scan of a list that is already pointwise fixed leaves its starting set
unchanged. -/
theorem memoryGreedyLandmarkRun_eq_self_of_fixed
    {V : Type*} [DecidableEq V] (far : V → V → Bool)
    (selected : Finset V) (points : List V)
    (hfixed : ∀ x ∈ points,
      memoryGreedyLandmarkStep far selected x = selected) :
    memoryGreedyLandmarkRun far selected points = selected := by
  induction points with
  | nil => rfl
  | cons x xs ih =>
      simp only [memoryGreedyLandmarkRun]
      rw [hfixed x (by simp)]
      apply ih
      intro y hy
      exact hfixed y (by simp [hy])

/-- A completed greedy pass is unchanged by scanning its original input a
second time. This is finite-state stabilization of the deterministic selector. -/
theorem memoryGreedyLandmarkRun_idempotent
    {V : Type*} [DecidableEq V] (far : V → V → Bool)
    (selected : Finset V) (points : List V) :
    memoryGreedyLandmarkRun far
      (memoryGreedyLandmarkRun far selected points) points =
        memoryGreedyLandmarkRun far selected points := by
  let final := memoryGreedyLandmarkRun far selected points
  have hfixed : ∀ x ∈ points,
      memoryGreedyLandmarkStep far final x = final := by
    exact memoryGreedyLandmarkRun_fixed_points far selected points
  exact memoryGreedyLandmarkRun_eq_self_of_fixed far final points hfixed

/-- A greedy pass preserves separation whenever every accepted Boolean test
is a valid strict metric separation. -/
theorem memoryGreedyLandmarkRun_separated
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (far : V → V → Bool) (encode : V → X) (ε : ℝ≥0)
    (hfar : ∀ x y, far x y = true → (ε : ℝ) < dist (encode x) (encode y))
    (selected : Finset V) (points : List V)
    (hselected : IsMemoryLandmarkSeparated selected encode ε) :
    IsMemoryLandmarkSeparated
      (memoryGreedyLandmarkRun far selected points) encode ε := by
  induction points generalizing selected with
  | nil => exact hselected
  | cons x xs ih =>
      by_cases h : ∀ y ∈ selected, far x y = true
      · have hnext : IsMemoryLandmarkSeparated
            (memoryGreedyLandmarkStep far selected x) encode ε := by
          have htest : memoryGreedyLandmarkAccept far selected x = true :=
            (memoryGreedyLandmarkAccept_eq_true_iff far selected x).2 h
          rw [memoryGreedyLandmarkStep, if_pos htest]
          apply hselected.insert_of_far
          intro y hy
          exact hfar x y (h y hy)
        simpa [memoryGreedyLandmarkRun, memoryGreedyLandmarkStep,
          memoryGreedyLandmarkAccept_eq_true_iff, h] using
          ih (memoryGreedyLandmarkStep far selected x) hnext
      · have hnext : IsMemoryLandmarkSeparated
            (memoryGreedyLandmarkStep far selected x) encode ε := by
          have htest : memoryGreedyLandmarkAccept far selected x ≠ true := by
            intro ht
            exact h ((memoryGreedyLandmarkAccept_eq_true_iff far selected x).1 ht)
          rw [memoryGreedyLandmarkStep, if_neg htest]
          exact hselected
        simpa [memoryGreedyLandmarkRun, memoryGreedyLandmarkStep,
          memoryGreedyLandmarkAccept_eq_true_iff, h] using
          ih (memoryGreedyLandmarkStep far selected x) hnext

/-- The greedy pass never introduces an item absent from its input list. -/
theorem memoryGreedyLandmarkRun_subset
    {V : Type*} [DecidableEq V] (far : V → V → Bool)
    (vertices selected : Finset V) (points : List V)
    (hselected : selected ⊆ vertices)
    (hpoints : ∀ x ∈ points, x ∈ vertices) :
    memoryGreedyLandmarkRun far selected points ⊆ vertices := by
  induction points generalizing selected with
  | nil => simpa [memoryGreedyLandmarkRun] using hselected
  | cons x xs ih =>
      have hx : x ∈ vertices := hpoints x (by simp)
      have htail : ∀ y ∈ xs, y ∈ vertices := by
        intro y hy
        exact hpoints y (by simp [hy])
      have hnext : memoryGreedyLandmarkStep far selected x ⊆ vertices := by
        intro y hy
        by_cases h : ∀ z ∈ selected, far x z = true
        · have htest : memoryGreedyLandmarkAccept far selected x = true :=
            (memoryGreedyLandmarkAccept_eq_true_iff far selected x).2 h
          rw [memoryGreedyLandmarkStep, if_pos htest] at hy
          rcases Finset.mem_insert.mp hy with hy | hy
          · rw [hy]
            exact hx
          · exact hselected hy
        · have htest : memoryGreedyLandmarkAccept far selected x ≠ true := by
            intro ht
            exact h ((memoryGreedyLandmarkAccept_eq_true_iff far selected x).1 ht)
          rw [memoryGreedyLandmarkStep, if_neg htest] at hy
          exact hselected hy
      exact ih (memoryGreedyLandmarkStep far selected x) hnext htail

/-- Every processed vertex lies within `ε` of the final greedy landmark set,
provided a failed Boolean separation test certifies the corresponding metric
closeness. -/
theorem memoryGreedyLandmarkRun_covers
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (far : V → V → Bool) (encode : V → X) (ε : ℝ≥0)
    (hnear : ∀ x y, far x y = false → dist (encode x) (encode y) ≤ (ε : ℝ))
    (selected : Finset V) (points : List V) :
    ∀ x ∈ points, ∃ y ∈ memoryGreedyLandmarkRun far selected points,
      dist (encode x) (encode y) ≤ (ε : ℝ) := by
  induction points generalizing selected with
  | nil => simp
  | cons x xs ih =>
      intro z hz
      simp only [List.mem_cons] at hz
      by_cases h : ∀ y ∈ selected, far x y = true
      · rcases hz with hzx | hzTail
        · subst z
          refine ⟨x, ?_, by simp⟩
          change x ∈ memoryGreedyLandmarkRun far
            (memoryGreedyLandmarkStep far selected x) xs
          have htest : memoryGreedyLandmarkAccept far selected x = true :=
            (memoryGreedyLandmarkAccept_eq_true_iff far selected x).2 h
          rw [memoryGreedyLandmarkStep, if_pos htest]
          exact memoryGreedyLandmarkRun_seed_subset far (insert x selected) xs
            (Finset.mem_insert_self x selected)
        · exact ih (memoryGreedyLandmarkStep far selected x) z hzTail
      · have hnot : ∃ y ∈ selected, far x y = false := by
          by_contra hnone
          apply h
          intro y hy
          cases htest : far x y with
          | false => exact (hnone ⟨y, hy, htest⟩).elim
          | true => rfl
        obtain ⟨y, hy, htest⟩ := hnot
        rcases hz with hzx | hzTail
        · subst z
          refine ⟨y, ?_, hnear x y htest⟩
          exact memoryGreedyLandmarkRun_seed_subset far selected (x :: xs) hy
        · simpa [memoryGreedyLandmarkRun, memoryGreedyLandmarkStep,
            memoryGreedyLandmarkAccept_eq_true_iff, h] using
            ih selected z hzTail

/-- The computable greedy landmark selector on an ordered list. -/
def memoryGreedyLandmarkSelection {V : Type*} [DecidableEq V]
    (far : V → V → Bool) (points : List V) : Finset V :=
  memoryGreedyLandmarkRun far ∅ points

/-- With a sound and complete Boolean threshold test, the greedy selector is
an `ε`-cover of the finite cloud and its output is `ε`-separated. -/
theorem memoryGreedyLandmarkSelection_isCover
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (order : List V)
    (horder : ∀ x ∈ order, x ∈ vertices)
    (hcomplete : ∀ x ∈ vertices, x ∈ order)
    (encode : V → X) (ε : ℝ≥0) (far : V → V → Bool)
    (hfar : ∀ x y, far x y = true → (ε : ℝ) < dist (encode x) (encode y))
    (hnear : ∀ x y, far x y = false → dist (encode x) (encode y) ≤ (ε : ℝ)) :
    IsMemoryLandmarkCover vertices
        (memoryGreedyLandmarkSelection far order) encode ε ∧
      IsMemoryLandmarkSeparated
        (memoryGreedyLandmarkSelection far order) encode ε := by
  have hempty : IsMemoryLandmarkSeparated (∅ : Finset V) encode ε := by
    intro x hx y hy hxy
    simp at hx
  constructor
  · refine ⟨?_, ?_⟩
    · change memoryGreedyLandmarkRun far ∅ order ⊆ vertices
      exact memoryGreedyLandmarkRun_subset far vertices ∅ order
        (by simp) horder
    · intro x hx
      exact memoryGreedyLandmarkRun_covers far encode ε hnear ∅ order x
        (hcomplete x hx)
  · exact memoryGreedyLandmarkRun_separated far encode ε hfar ∅ order hempty

/-- The metric-threshold instance of the finite greedy selector. A point is
accepted exactly when it is strictly farther than `ε` from every landmark
already selected. -/
noncomputable def memoryGreedyMetricLandmarkSelection
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (ε : ℝ≥0) : Finset V :=
  memoryGreedyLandmarkSelection
    (fun x y => decide ((ε : ℝ) < dist (encode x) (encode y)))
    vertices.toList

/-- The canonical metric greedy selector is an `ε`-cover and is strictly
`ε`-separated. This instantiates the selector theorem with the exact metric
comparison, rather than asking callers to supply unrelated Boolean soundness
and completeness certificates. -/
theorem memoryGreedyMetricLandmarkSelection_cover_and_separated
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (ε : ℝ≥0) :
    IsMemoryLandmarkCover vertices
        (memoryGreedyMetricLandmarkSelection vertices encode ε) encode ε ∧
      IsMemoryLandmarkSeparated
        (memoryGreedyMetricLandmarkSelection vertices encode ε) encode ε := by
  apply memoryGreedyLandmarkSelection_isCover vertices vertices.toList
    (fun x hx => Finset.mem_toList.mp hx)
    (fun x hx => Finset.mem_toList.mpr hx) encode ε
    (fun x y => decide ((ε : ℝ) < dist (encode x) (encode y)))
  · intro x y h
    exact of_decide_eq_true h
  · intro x y h
    apply le_of_not_gt
    intro hgt
    have htrue : decide ((ε : ℝ) < dist (encode x) (encode y)) = true :=
      by simp [hgt]
    rw [h] at htrue
    contradiction

/-- The metric greedy selector is maximal among separated subsets of the
cloud under single-vertex extension: every omitted cloud point is already
within `ε` of a selected landmark, so adjoining it violates strict
separation. This is maximality, not maximum-cardinality optimality. -/
theorem memoryGreedyMetricLandmarkSelection_maximal
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (ε : ℝ≥0)
    {x : V} (hx : x ∈ vertices)
    (hxnot : x ∉ memoryGreedyMetricLandmarkSelection vertices encode ε) :
    ¬ IsMemoryLandmarkSeparated
      (insert x (memoryGreedyMetricLandmarkSelection vertices encode ε))
      encode ε := by
  obtain ⟨hcover, _hsep⟩ :=
    memoryGreedyMetricLandmarkSelection_cover_and_separated vertices encode ε
  obtain ⟨y, hy, hxy⟩ := hcover.2 x hx
  intro hinsert
  have hne : x ≠ y := by
    intro hEq
    apply hxnot
    rw [hEq]
    exact hy
  have hstrict := hinsert x (Finset.mem_insert_self x _) y
    (Finset.mem_insert_of_mem hy) hne
  exact not_lt_of_ge hxy hstrict


/-- Composing finite landmark covers adds their metric radii. This is the
metric estimate underlying hierarchical memory compression. -/
theorem IsMemoryLandmarkCover.trans
    {V X : Type*} [PseudoMetricSpace X]
    (vertices middle selected : Finset V) (encode : V → X)
    (ε δ : ℝ≥0)
    (hε : IsMemoryLandmarkCover vertices middle encode ε)
    (hδ : IsMemoryLandmarkCover middle selected encode δ) :
    IsMemoryLandmarkCover vertices selected encode (ε + δ) := by
  constructor
  · exact Finset.Subset.trans hδ.1 hε.1
  · intro x hx
    rcases hε.2 x hx with ⟨y, hy, hxy⟩
    rcases hδ.2 y hy with ⟨z, hz, hyz⟩
    refine ⟨z, hz, ?_⟩
    calc
      dist (encode x) (encode z) ≤
          dist (encode x) (encode y) + dist (encode y) (encode z) :=
        dist_triangle _ _ _
      _ ≤ (ε : ℝ) + (δ : ℝ) := add_le_add hxy hyz
      _ = ((ε + δ : ℝ≥0) : ℝ) := by push_cast; ring

/-- Choose for each cloud vertex a landmark within the covering radius, while
fixing vertices that were already selected. The domain is restricted to the
cloud so no arbitrary representative is needed outside the represented data. -/
noncomputable def memoryLandmarkRepresentative
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    {vertices selected : Finset V} {encode : V → X} {ε : ℝ≥0}
    (hcover : IsMemoryLandmarkCover vertices selected encode ε)
    (x : {x : V // x ∈ vertices}) : {y : V // y ∈ selected} := by
  classical
  exact if hx : x.1 ∈ selected then
    ⟨x.1, hx⟩
  else
    ⟨Classical.choose (hcover.2 x.1 x.2),
      (Classical.choose_spec (hcover.2 x.1 x.2)).1⟩

/-- Landmark representatives land in the selected finite subset. -/
theorem memoryLandmarkRepresentative_mem
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    {vertices selected : Finset V} {encode : V → X} {ε : ℝ≥0}
    (hcover : IsMemoryLandmarkCover vertices selected encode ε)
    (x : {x : V // x ∈ vertices}) :
    (memoryLandmarkRepresentative hcover x).1 ∈ selected :=
  (memoryLandmarkRepresentative hcover x).2

/-- A landmark representative fixes every selected vertex. -/
theorem memoryLandmarkRepresentative_apply_of_mem
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    {vertices selected : Finset V} {encode : V → X} {ε : ℝ≥0}
    (hcover : IsMemoryLandmarkCover vertices selected encode ε)
    {x : V} (hx : x ∈ vertices) (hselected : x ∈ selected) :
    (memoryLandmarkRepresentative hcover ⟨x, hx⟩).1 = x := by
  simp [memoryLandmarkRepresentative, hselected]

/-- Every chosen representative is within the stated covering radius. -/
theorem memoryLandmarkRepresentative_dist_le
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    {vertices selected : Finset V} {encode : V → X} {ε : ℝ≥0}
    (hcover : IsMemoryLandmarkCover vertices selected encode ε)
    (x : {x : V // x ∈ vertices}) :
    dist (encode x.1)
        (encode (memoryLandmarkRepresentative hcover x).1) ≤ (ε : ℝ) := by
  classical
  unfold memoryLandmarkRepresentative
  split
  · next hx =>
      simp only [dif_pos hx, dist_self]
      exact_mod_cast ε.2
  · next hx =>
      simp only [dif_neg hx]
      exact (Classical.choose_spec (hcover.2 x.1 x.2)).2

/-- Composing two landmark representatives adds their displacement bounds.
This is the metric estimate needed to reason about successive compression
stages without replacing them by a single unproved compression step. -/
theorem memoryLandmarkRepresentative_comp_dist_le
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    {vertices middle selected : Finset V} {encode : V → X}
    {ε δ : ℝ≥0}
    (hfirst : IsMemoryLandmarkCover vertices middle encode ε)
    (hsecond : IsMemoryLandmarkCover middle selected encode δ)
    (x : {x : V // x ∈ vertices}) :
    dist (encode x.1)
        (encode ((memoryLandmarkRepresentative hsecond
          ⟨(memoryLandmarkRepresentative hfirst x).1,
            memoryLandmarkRepresentative_mem hfirst x⟩).1)) ≤
      (ε + δ : ℝ) := by
  let y : {x : V // x ∈ middle} :=
    ⟨(memoryLandmarkRepresentative hfirst x).1,
      memoryLandmarkRepresentative_mem hfirst x⟩
  calc
    dist (encode x.1) (encode (memoryLandmarkRepresentative hsecond y).1) ≤
        dist (encode x.1) (encode (memoryLandmarkRepresentative hfirst x).1) +
          dist (encode (memoryLandmarkRepresentative hfirst x).1)
            (encode (memoryLandmarkRepresentative hsecond y).1) :=
      dist_triangle _ _ _
    _ ≤ (ε : ℝ) + (δ : ℝ) :=
      add_le_add (memoryLandmarkRepresentative_dist_le hfirst x)
        (memoryLandmarkRepresentative_dist_le hsecond y)
    _ = (ε + δ : ℝ) := by norm_num

/-- Compressing a finite face already supported on the landmark set fixes it
as a finite set. This is the retraction law for the chosen representatives. -/
theorem memoryLandmarkRepresentative_face_image_eq_self
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    {vertices selected : Finset V} {encode : V → X} {ε : ℝ≥0}
    (hcover : IsMemoryLandmarkCover vertices selected encode ε)
    {σ : Finset V} (hσ : σ ⊆ selected) :
    σ.image (fun x => if hx : x ∈ selected then
      (memoryLandmarkRepresentative hcover ⟨x, hcover.1 hx⟩).1 else x) = σ := by
  apply memoryRipsFaces_image_eq_self_of_subset_selected selected
    (fun x => if hx : x ∈ selected then
      (memoryLandmarkRepresentative hcover ⟨x, hcover.1 hx⟩).1 else x)
  · intro x hx
    simp only [dif_pos hx]
    exact memoryLandmarkRepresentative_apply_of_mem hcover (hcover.1 hx) hx
  · exact hσ

/-- A vertex representative assignment induces an order-preserving map of
Rips face posets after the metric scale is enlarged by `2ε`. -/
def memoryRipsFacePosetMap_representative
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices selected : Finset V) (encode : V → X)
    (representative : V → V) {r ε : ℝ≥0}
    (hselected : ∀ x ∈ vertices, representative x ∈ selected)
    (hclose : ∀ x ∈ vertices,
      dist (encode x) (encode (representative x)) ≤ (ε : ℝ)) :
    memoryRipsFacePoset vertices encode r →o
      memoryRipsFacePoset selected encode (r + 2 * ε) where
  toFun σ := ⟨σ.1.image representative,
    memoryRipsFaces_representative_image vertices selected encode representative
      hselected hclose σ.2⟩
  monotone' := by
    intro σ τ hστ
    exact Finset.image_subset_image hστ

/-- Successive representative maps act on a finite face by the composite
vertex function. This is the exact face-level coherence law for staged
landmark compression. -/
theorem memoryRipsFacePosetMap_representative_comp_apply
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices middle selected : Finset V) (encode : V → X)
    {r ε δ : ℝ≥0} (f g : V → V)
    (hfselected : ∀ x ∈ vertices, f x ∈ middle)
    (hfclose : ∀ x ∈ vertices,
      dist (encode x) (encode (f x)) ≤ (ε : ℝ))
    (hgselected : ∀ x ∈ middle, g x ∈ selected)
    (hgclose : ∀ x ∈ middle,
      dist (encode x) (encode (g x)) ≤ (δ : ℝ))
    (σ : memoryRipsFacePoset vertices encode r) :
    ((memoryRipsFacePosetMap_representative middle selected encode g
        hgselected hgclose)
      (memoryRipsFacePosetMap_representative vertices middle encode f
        hfselected hfclose σ)).1 = σ.1.image (g ∘ f) := by
  change (σ.1.image f).image g = σ.1.image (g ∘ f)
  rw [Finset.image_image]

/-- On every source face, successive metric representative maps have the
same face as the direct map induced by their composite vertex function. The
intermediate scale shifts need not be definitionally equal to the combined
shift, so this statement records the carrier-level composition law directly. -/
theorem memoryRipsFacePosetMap_representative_comp_faces
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices middle selected : Finset V) (encode : V → X)
    {r ε δ : ℝ≥0} (f g : V → V)
    (hfselected : ∀ x ∈ vertices, f x ∈ middle)
    (hfclose : ∀ x ∈ vertices,
      dist (encode x) (encode (f x)) ≤ (ε : ℝ))
    (hgselected : ∀ x ∈ middle, g x ∈ selected)
    (hgclose : ∀ x ∈ middle,
      dist (encode x) (encode (g x)) ≤ (δ : ℝ))
    (σ : memoryRipsFacePoset vertices encode r) :
    (OrderHom.comp
      (memoryRipsFacePosetMap_representative middle selected encode g
        (r := r + 2 * ε) hgselected hgclose)
      (memoryRipsFacePosetMap_representative vertices middle encode f
        (r := r) hfselected hfclose) σ).1 =
    (memoryRipsFacePosetMap_representative vertices selected encode (g ∘ f)
      (fun x hx => hgselected (f x) (hfselected x hx))
      (fun x hx => by
        calc
          dist (encode x) (encode (g (f x))) ≤
              dist (encode x) (encode (f x)) +
                dist (encode (f x)) (encode (g (f x))) := dist_triangle _ _ _
          _ ≤ (ε : ℝ) + (δ : ℝ) :=
            add_le_add (hfclose x hx) (hgclose (f x) (hfselected x hx))
          _ = ((ε + δ : ℝ≥0) : ℝ) := by push_cast; ring)
      (r := r) σ).1 := by
  change (σ.1.image f).image g = σ.1.image (g ∘ f)
  rw [Finset.image_image]

/-- An `ε`-cover by selected landmarks induces the representative map on Rips
face posets, with the expected `2ε` increase in distance cutoff. -/
noncomputable def memoryRipsFacePosetMap_landmark
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices selected : Finset V) (encode : V → X) (ε r : ℝ≥0)
    (hcover : IsMemoryLandmarkCover vertices selected encode ε) :
    memoryRipsFacePoset vertices encode r →o
      memoryRipsFacePoset selected encode (r + 2 * ε) := by
  let representative : V → V := fun x =>
    if hx : x ∈ vertices then
      (memoryLandmarkRepresentative hcover ⟨x, hx⟩).1
    else x
  have hselected : ∀ x ∈ vertices, representative x ∈ selected := by
    intro x hx
    simp only [representative, dif_pos hx]
    exact memoryLandmarkRepresentative_mem hcover ⟨x, hx⟩
  have hclose : ∀ x ∈ vertices,
      dist (encode x) (encode (representative x)) ≤ (ε : ℝ) := by
    intro x hx
    simpa [representative, hx] using
      memoryLandmarkRepresentative_dist_le hcover ⟨x, hx⟩
  exact memoryRipsFacePosetMap_representative vertices selected encode
    representative hselected hclose

/-- Compressing after including a face already supported on the landmark
subset fixes its underlying face. This is the strict retraction law for the
landmark map; it is stronger than merely having a map into the selected
subcomplex. -/
theorem memoryRipsFacePosetMap_landmark_fixes_selected
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices selected : Finset V) (encode : V → X) (ε r : ℝ≥0)
    (hcover : IsMemoryLandmarkCover vertices selected encode ε)
    (σ : memoryRipsFacePoset selected encode r) :
    (memoryRipsFacePosetMap_landmark vertices selected encode ε r hcover
      (memoryRipsFacePosetVertexMap encode hcover.1 r σ)).1 = σ.1 := by
  let representative : V → V := fun x =>
    if hx : x ∈ vertices then
      (memoryLandmarkRepresentative hcover ⟨x, hx⟩).1
    else x
  have hfix : ∀ x ∈ selected, representative x = x := by
    intro x hx
    have hxv : x ∈ vertices := hcover.1 hx
    dsimp [representative]
    rw [dif_pos hxv]
    exact memoryLandmarkRepresentative_apply_of_mem hcover hxv hx
  have hσsub : σ.1 ⊆ selected := by
    have hface : σ.1 ∈ memoryRipsComplex selected encode r := σ.2
    change σ.1.Nonempty ∧ σ.1 ⊆ selected ∧ _ at hface
    exact hface.2.1
  change σ.1.image representative = σ.1
  exact memoryRipsFaces_image_eq_self_of_subset_selected
    selected representative hfix hσsub

/-- Landmark compression is natural in the Rips scale: enlarging the source
scale and the shifted target scale commutes with applying representatives. -/
noncomputable def memoryRipsFacePosetDiagram_landmark
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices selected : Finset V) (encode : V → X) (ε : ℝ≥0)
    (hcover : IsMemoryLandmarkCover vertices selected encode ε) :
    memoryRipsFacePosetDiagram vertices encode ⟶
      (memoryRipsScaleShift ε ⋙ memoryRipsFacePosetDiagram selected encode) :=
  { app := fun r => PartOrd.ofHom
      (memoryRipsFacePosetMap_landmark vertices selected encode ε r hcover)
    naturality := by
      intro r s f
      apply PartOrd.ext
      intro σ
      rfl }

/-- The ordinary scale-inclusion transformation for a Rips face-poset
diagram, expressed through the additive scale-shift functor. -/
def memoryRipsFacePosetDiagram_scaleShift_inclusion
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (ε : ℝ≥0) :
    memoryRipsFacePosetDiagram vertices encode ⟶
      (memoryRipsScaleShift ε ⋙ memoryRipsFacePosetDiagram vertices encode) :=
  { app := fun r => PartOrd.ofHom
      (memoryRipsFacePosetMap vertices encode
        (show r ≤ r + 2 * ε from le_add_of_nonneg_right (by positivity)))
    naturality := by
      intro r s f
      apply PartOrd.ext
      intro σ
      rfl }

/-- The inclusion of the landmark subcomplex followed by compression back to
the landmarks is exactly the ordinary scale inclusion. Thus landmark
compression is a strict split retraction on face-poset persistence diagrams,
with the stated `2ε` index shift. -/
theorem memoryRipsFacePosetDiagram_landmark_retraction
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices selected : Finset V) (encode : V → X) (ε : ℝ≥0)
    (hcover : IsMemoryLandmarkCover vertices selected encode ε) :
    memoryRipsFacePosetDiagram_vertex_inclusion encode hcover.1 ≫
      memoryRipsFacePosetDiagram_landmark vertices selected encode ε hcover =
    memoryRipsFacePosetDiagram_scaleShift_inclusion selected encode ε := by
  apply NatTrans.ext
  funext r
  apply PartOrd.ext
  intro σ
  apply Subtype.ext
  exact memoryRipsFacePosetMap_landmark_fixes_selected
    vertices selected encode ε r hcover σ

/-- The landmark map induces a map of integer-coefficient homology persistence
modules after the `2ε` scale shift. This is the formal persistence-level
interface for finite landmark compression. -/
noncomputable def memoryRipsFaceNerveHomology_landmark
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices selected : Finset V) (encode : V → X) (ε : ℝ≥0)
    (hcover : IsMemoryLandmarkCover vertices selected encode ε) (k : ℕ) :
    memoryRipsFaceNerveHomology vertices encode k ⟶
      (memoryRipsScaleShift ε ⋙
        memoryRipsFaceNerveHomology selected encode k) :=
  Functor.whiskerRight
    (Functor.whiskerRight
      (memoryRipsFacePosetDiagram_landmark vertices selected encode ε hcover)
      PartOrd.nerveFunctor)
    (SSet.homologyFunctor (AddCommGrpCat.of (ULift.{u} ℤ)) k)

/-- The scale-inclusion map on the landmark homology persistence module,
induced by the ordinary face-poset inclusion at the shifted scale. -/
noncomputable def memoryRipsFaceNerveHomology_scaleShift_inclusion
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (ε : ℝ≥0) (k : ℕ) :
    memoryRipsFaceNerveHomology vertices encode k ⟶
      (memoryRipsScaleShift ε ⋙ memoryRipsFaceNerveHomology vertices encode k) :=
  Functor.whiskerRight
    (Functor.whiskerRight
      (memoryRipsFacePosetDiagram_scaleShift_inclusion vertices encode ε)
      PartOrd.nerveFunctor)
    (SSet.homologyFunctor (AddCommGrpCat.of (ULift.{u} ℤ)) k)

/-- The landmark inclusion followed by compression back to the selected
subcloud is the ordinary scale map on integer homology. This is a genuine
retraction law for the induced persistence-module maps. -/
theorem memoryRipsFaceNerveHomology_landmark_retraction
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices selected : Finset V) (encode : V → X) (ε : ℝ≥0)
    (hcover : IsMemoryLandmarkCover vertices selected encode ε) (k : ℕ) :
    memoryRipsFaceNerveHomology_vertex_inclusion encode hcover.1 k ≫
      memoryRipsFaceNerveHomology_landmark
        vertices selected encode ε hcover k =
    memoryRipsFaceNerveHomology_scaleShift_inclusion selected encode ε k := by
  unfold memoryRipsFaceNerveHomology_vertex_inclusion
    memoryRipsFaceNerveHomology_landmark
    memoryRipsFaceNerveHomology_scaleShift_inclusion
  let d₁ := memoryRipsFacePosetDiagram_vertex_inclusion encode hcover.1
  let d₂ := memoryRipsFacePosetDiagram_landmark vertices selected encode ε hcover
  let d₃ := memoryRipsFacePosetDiagram_scaleShift_inclusion selected encode ε
  have hnerve :
      Functor.whiskerRight d₁ PartOrd.nerveFunctor ≫
          Functor.whiskerRight d₂ PartOrd.nerveFunctor =
        Functor.whiskerRight (d₁ ≫ d₂) PartOrd.nerveFunctor :=
    (Functor.whiskerRight_comp d₁ d₂ PartOrd.nerveFunctor).symm
  calc
    _ = Functor.whiskerRight
        (Functor.whiskerRight d₁ PartOrd.nerveFunctor ≫
          Functor.whiskerRight d₂ PartOrd.nerveFunctor)
        (SSet.homologyFunctor (AddCommGrpCat.of (ULift.{u} ℤ)) k) :=
      (Functor.whiskerRight_comp
        (Functor.whiskerRight d₁ PartOrd.nerveFunctor)
        (Functor.whiskerRight d₂ PartOrd.nerveFunctor)
        (SSet.homologyFunctor (AddCommGrpCat.of (ULift.{u} ℤ)) k)).symm
    _ = Functor.whiskerRight
        (Functor.whiskerRight (d₁ ≫ d₂) PartOrd.nerveFunctor)
        (SSet.homologyFunctor (AddCommGrpCat.of (ULift.{u} ℤ)) k) := by
      exact congrArg
        (fun τ => Functor.whiskerRight τ
          (SSet.homologyFunctor (AddCommGrpCat.of (ULift.{u} ℤ)) k)) hnerve
    _ = Functor.whiskerRight
        (Functor.whiskerRight d₃ PartOrd.nerveFunctor)
        (SSet.homologyFunctor (AddCommGrpCat.of (ULift.{u} ℤ)) k) := by
      rw [memoryRipsFacePosetDiagram_landmark_retraction]

end SelfReference.AgentMemoryTopology.PointCloud

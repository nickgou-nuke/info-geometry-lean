/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.TakeDrop

/-!
# Finite conditional memory for proof search

A context contains the goal features available just before the next action and
a bounded suffix of past actions, oldest first. No padding is needed.
The model below concerns the set of distinct labels in a fixed finite log.
It does not identify identical labels with interchangeable Lean proof terms.
-/

namespace InfoGeometry.Routing.ProofNGram

variable {Goal Token Row Key Action Bucket : Type*}

/-- Keep the last `w` tokens in chronological order. -/
def suffix (w : ℕ) (xs : List Token) : List Token :=
  (xs.reverse.take w).reverse

/-- Zero-based decision time. Action `t` is excluded. The caller supplies pre-state features. -/
def keyAt (w t : ℕ) (goal : Goal) (xs : List Token) : Goal × List Token :=
  (goal, suffix w (xs.take t))

/-- Changing the entire future, including the label, cannot change the key.
The goal feature and the history before the decision are held fixed. -/
theorem keyAt_nonanticipating (w : ℕ) (g : Goal) (past future₁ future₂ : List Token) :
    keyAt w past.length g (past ++ future₁) =
      keyAt w past.length g (past ++ future₂) := by
  simp only [keyAt, List.take_left]

/-- A longer suffix determines every shorter one, including at the start of a proof. -/
theorem suffix_nested {a b : ℕ} (hab : a ≤ b) (xs : List Token) :
    suffix a (suffix b xs) = suffix a xs := by
  simp only [suffix, List.reverse_reverse, List.take_take, min_eq_left hab]

section Retrieval

variable [DecidableEq Key] [DecidableEq Action]

/-- Distinct observed labels at one query. Row IDs may distinguish repeated observations. -/
def support (rows : Finset Row) (key : Row → Key) (label : Row → Action)
    (q : Key) : Finset Action :=
  (rows.filter (fun r => key r = q)).image label

theorem mem_support {rows : Finset Row} {key : Row → Key} {label : Row → Action}
    {q : Key} {a : Action} :
    a ∈ support rows key label q ↔ ∃ r ∈ rows, key r = q ∧ label r = a := by
  simp only [support, Finset.mem_image, Finset.mem_filter, and_assoc]

/-- A table covers the logged decisions exactly in the sense of recall if and only
if it contains the empirical support at every address. Extra candidates are allowed. -/
theorem cover_iff_support_subset (rows : Finset Row) (key : Row → Key)
    (label : Row → Action) (table : Key → Finset Action) :
    (∀ r ∈ rows, label r ∈ table (key r)) ↔
      ∀ q, support rows key label q ⊆ table q := by
  constructor
  · intro h q a ha
    obtain ⟨r, hr, rfl, rfl⟩ := mem_support.mp ha
    exact h r hr
  · intro h r hr
    exact h (key r) (mem_support.mpr ⟨r, hr, rfl, rfl⟩)

/-- Sharp per-address candidate budget for complete recall on the finite log. -/
theorem budget_iff (rows : Finset Row) (key : Row → Key) (label : Row → Action) (k : ℕ) :
    (∃ table : Key → Finset Action, (∀ q, (table q).card ≤ k) ∧
      ∀ r ∈ rows, label r ∈ table (key r)) ↔
      ∀ q, (support rows key label q).card ≤ k := by
  constructor
  · rintro ⟨table, bound, hit⟩ q
    exact (Finset.card_le_card
      ((cover_iff_support_subset rows key label table).mp hit q)).trans (bound q)
  · intro bound
    exact ⟨support rows key label, bound, fun r hr => mem_support.mpr ⟨r, hr, rfl, rfl⟩⟩

/-- Every label at a finer key is also present at its coarser image. A hash that
merges keys can therefore increase the required budget for complete recall. -/
theorem support_subset_coarsening [DecidableEq Bucket] (rows : Finset Row)
    (key : Row → Key) (label : Row → Action) (f : Key → Bucket) (q : Key) :
    support rows key label q ⊆ support rows (f ∘ key) label (f q) := by
  intro a ha
  obtain ⟨r, hr, he, hl⟩ := mem_support.mp ha
  exact mem_support.mpr ⟨r, hr, congrArg f he, hl⟩

/-- Without key rechecking, a bucket gives exactly the original support for every
query if and only if the original supports are constant along its fibers. -/
theorem bucket_exact_iff [DecidableEq Bucket] (rows : Finset Row)
    (key : Row → Key) (label : Row → Action) (hash : Key → Bucket) :
    (∀ q, support rows (hash ∘ key) label (hash q) = support rows key label q) ↔
      ∀ q q', hash q = hash q' → support rows key label q = support rows key label q' := by
  constructor
  · intro h q q' he
    rw [← h q, ← h q', he]
  · intro h q
    apply Finset.Subset.antisymm _ (support_subset_coarsening rows key label hash q)
    intro a ha
    obtain ⟨r, hr, hq, hl⟩ := mem_support.mp ha
    rw [← h (key r) q hq]
    exact mem_support.mpr ⟨r, hr, rfl, hl⟩

/-- Rechecking the full key in a complete bucket recovers exactly the same row IDs.
This preserves multiplicities for ranking, even when the hash is constant. -/
theorem bucket_recheck_rows [DecidableEq Bucket] (rows : Finset Row) (key : Row → Key)
    (hash : Key → Bucket) (q : Key) :
    (rows.filter (fun r => hash (key r) = hash q)).filter (fun r => key r = q) =
      rows.filter (fun r => key r = q) := by
  ext r
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, congrArg hash h.2⟩, h.2⟩⟩

/-- Hash collisions are harmless for exact-key recall when the bucket retains
every row and the full key is checked before truncating or ranking. -/
theorem bucket_recheck [DecidableEq Bucket] (rows : Finset Row) (key : Row → Key)
    (label : Row → Action) (hash : Key → Bucket) (q : Key) :
    support (rows.filter (fun r => hash (key r) = hash q)) key label q =
      support rows key label q := by
  unfold support
  rw [bucket_recheck_rows]

end Retrieval

/-- On the same data, adding history never increases the number of distinct actions
at a refined key compared to its parent. This has no held-out accuracy conclusion. -/
theorem longer_history_card_le [DecidableEq Goal] [DecidableEq Token] [DecidableEq Action]
    (rows : Finset Row) (g : Row → Goal) (past : Row → List Token) (label : Row → Action)
    {a b : ℕ} (hab : a ≤ b) (q : Goal × List Token) :
    (support rows (fun r => (g r, suffix b (past r))) label q).card ≤
      (support rows (fun r => (g r, suffix a (past r))) label (q.1, suffix a q.2)).card := by
  apply Finset.card_le_card
  have hs := support_subset_coarsening rows (fun r => (g r, suffix b (past r))) label
    (fun k => (k.1, suffix a k.2)) q
  simpa only [Function.comp_def, suffix_nested hab] using hs

/-- Count distinct row IDs carrying a given action, including repeated observations. -/
def frequency [DecidableEq Action] (rows : Finset Row) (label : Row → Action)
    (a : Action) : ℕ :=
  (rows.filter (fun r => label r = a)).card

/-- A highest-frequency shortlist maximizes the number of recovered rows against
any alternative of at most its size. Apply this to the rows at one fixed key.
The dominance hypothesis allows ties. The conclusion concerns this log only. -/
theorem empirical_hits_maximal [DecidableEq Action] (rows : Finset Row)
    (label : Row → Action) (chosen other : Finset Action) (hsize : other.card ≤ chosen.card)
    (htop : ∀ a ∈ chosen, ∀ b ∉ chosen, frequency rows label b ≤ frequency rows label a) :
    (rows.filter (fun r => label r ∈ other)).card ≤
      (rows.filter (fun r => label r ∈ chosen)).card := by
  let f := frequency rows label
  rw [← Finset.sum_card_fiberwise_eq_card_filter rows other label,
    ← Finset.sum_card_fiberwise_eq_card_filter rows chosen label]
  change (∑ a ∈ other, f a) ≤ ∑ a ∈ chosen, f a
  apply Finset.sum_sdiff_le_sum_sdiff.mp
  let cutoff := (other \ chosen).sup f
  calc
    (∑ a ∈ other \ chosen, f a) ≤ (other \ chosen).card • cutoff :=
      Finset.sum_le_card_nsmul _ _ _ (fun _ ha => Finset.le_sup ha)
    _ ≤ (chosen \ other).card • cutoff := by
      rw [Nat.nsmul_eq_mul, Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (Finset.card_sdiff_le_card_sdiff_iff.mpr hsize)
    _ ≤ ∑ a ∈ chosen \ other, f a := by
      apply Finset.card_nsmul_le_sum
      intro a ha
      apply Finset.sup_le
      intro b hb
      exact htop a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).2

end InfoGeometry.Routing.ProofNGram

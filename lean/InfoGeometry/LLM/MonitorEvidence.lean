/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.MonitorRisk
import InfoGeometry.Routing.ProofNGram

/-!
# When a binary monitor must abstain

Labels are supplied independently of the observation. The partial policy below
is maximal on recorded keys among rules with no errors on a given finite log.
A new run can invalidate a previous unanimous decision.
-/

namespace InfoGeometry.LLM.MonitorEvidence

open InfoGeometry.Routing.ProofNGram
open InfoGeometry.LLM.MonitorRisk

variable {S O D : Type*} [DecidableEq O]
variable (rows : Finset S) (view : S → O) (label : S → Bool)

/-- Decide exactly on singleton support. Both empty and conflicting keys go to review. -/
def verdict (o : O) : Option Bool :=
  if support rows view label o = {true} then some true
  else if support rows view label o = {false} then some false
  else none

theorem verdict_iff (o : O) (b : Bool) :
    verdict rows view label o = some b ↔ support rows view label o = {b} := by
  unfold verdict
  split
  next h => cases b <;> simp [h]
  next h =>
    split
    next k => cases b <;> simp [k]
    next k => cases b <;> simp [h, k]

/-- No claim is made on an unobserved key. -/
theorem unseen (o : O) (h : ∀ x ∈ rows, view x ≠ o) :
    verdict rows view label o = none := by
  cases hv : verdict rows view label o with
  | none => rfl
  | some b =>
    have hb : b ∈ support rows view label o := by
      rw [(verdict_iff rows view label o b).mp hv]
      exact Finset.mem_singleton_self b
    obtain ⟨x, hx, he, _⟩ := mem_support.mp hb
    exact (h x hx he).elim

/-- A certificate records agreement of every run with this observation. -/
theorem verdict_seen {x : S} (hx : x ∈ rows) (b : Bool) :
    verdict rows view label (view x) = some b ↔
      ∀ y ∈ rows, view y = view x → label y = b := by
  rw [verdict_iff]
  constructor
  · intro h y hy he
    have hm : label y ∈ support rows view label (view x) :=
      mem_support.mpr ⟨y, hy, he, rfl⟩
    exact Finset.mem_singleton.mp (h ▸ hm : label y ∈ ({b} : Finset Bool))
  · intro h
    ext a
    rw [mem_support, Finset.mem_singleton]
    constructor
    · rintro ⟨y, hy, he, rfl⟩
      exact h y hy he
    · rintro rfl
      exact ⟨x, hx, rfl, h x hx rfl⟩

theorem sound {x : S} (hx : x ∈ rows) {b : Bool}
    (hb : verdict rows view label (view x) = some b) : label x = b :=
  (verdict_seen rows view label hx b).mp hb x hx rfl

/-- No other sound partial policy can decide more recorded cases. -/
theorem maximal (d : O → Option Bool)
    (hd : ∀ y ∈ rows, ∀ b, d (view y) = some b → label y = b)
    {x : S} (hx : x ∈ rows) {b : Bool} (hb : d (view x) = some b) :
    verdict rows view label (view x) = some b := by
  apply (verdict_seen rows view label hx b).mpr
  intro y hy he
  exact hd y hy b (he.symm ▸ hb)

/-- A concrete pair with opposite labels is necessary and sufficient for review
on a recorded key, irrespective of how often one of the labels occurs. -/
theorem review_iff {x : S} (hx : x ∈ rows) :
    verdict rows view label (view x) = none ↔
      ∃ y ∈ rows, view y = view x ∧ label y ≠ label x := by
  constructor
  · intro hn
    by_contra! h
    have hh := (verdict_seen rows view label hx (label x)).mpr h
    rw [hn] at hh
    contradiction
  · rintro ⟨y, hy, he, hn⟩
    cases hv : verdict rows view label (view x) with
    | none => rfl
    | some b =>
      have ht := (verdict_seen rows view label hx b).mp hv
      exact (hn ((ht y hy he).trans (ht x hx rfl).symm)).elim

/-- A new recorded state with the same observation and the opposite label
invalidates a previously unanimous decision. The extended log must abstain
on that observation. No assumption about a sampling distribution is made. -/
theorem conflict_invalidates [DecidableEq S]
    {x y : S} {b : Bool} (hx : x ∈ rows)
    (hb : verdict rows view label (view x) = some b)
    (he : view y = view x) (hn : label y ≠ b) :
    verdict (insert y rows) view label (view x) = none := by
  have hx' : x ∈ insert y rows := Finset.mem_insert.mpr (Or.inr hx)
  have hxb : label x = b := sound rows view label hx hb
  apply (review_iff (insert y rows) view label hx').mpr
  refine ⟨y, Finset.mem_insert_self _ _, he, ?_⟩
  exact fun h => hn (h.trans hxb)

/-- Additional evidence preserves every already unanimous decision on this log. -/
theorem refine_verdict [DecidableEq D] (detail : S → D) (forget : D → O)
    (hf : ∀ s, forget (detail s) = view s) {x : S} (hx : x ∈ rows) {b : Bool}
    (hb : verdict rows view label (view x) = some b) :
    verdict rows detail label (detail x) = some b := by
  refine (verdict_seen rows detail label hx b).mpr fun y hy he =>
    (verdict_seen rows view label hx b).mp hb y hy ?_
  rw [← hf, ← hf, he]

/-- Weighted review cost of a partial policy on the designated rows. -/
def reviewCost (weight : S → ℕ) (d : O → Option Bool) : ℕ :=
  ∑ x ∈ rows, if d (view x) = none then weight x else 0

/-- The unanimous rule minimizes review workload among all rules that
make no errors on these rows. Use positive-weight rows for a weighted log. -/
theorem review_optimal (weight : S → ℕ) :
    IsLeast {n : ℕ | ∃ d : O → Option Bool,
      (∀ x ∈ rows, ∀ b, d (view x) = some b → label x = b) ∧
      reviewCost rows view weight d = n}
      (reviewCost rows view weight (verdict rows view label)) := by
  constructor
  · exact ⟨verdict rows view label, fun _ hx _ hb => sound rows view label hx hb, rfl⟩
  · rintro _ ⟨d, hd, rfl⟩
    refine Finset.sum_le_sum fun x hx => ?_
    cases he : d (view x) with
    | none => simp; split <;> simp
    | some b => simp [maximal rows view label d hd hx he]

/-- A supplement to a public view cannot increase the minimum review cost. -/
theorem review_refinement [DecidableEq D] (weight : S → ℕ) (detail : S → D)
    (forget : D → O) (hf : ∀ x, forget (detail x) = view x) :
    reviewCost rows detail weight (verdict rows detail label) ≤
      reviewCost rows view weight (verdict rows view label) := by
  apply (review_optimal rows detail label weight).2
  refine ⟨verdict rows view label ∘ forget, ?_, ?_⟩
  · intro x hx b hb
    exact sound rows view label hx (by simpa only [Function.comp_apply, hf] using hb)
  · simp only [reviewCost, Function.comp_apply, hf]

section Weighted

variable [Fintype S] [Fintype O] (w : S → ℕ)

omit [Fintype O] [DecidableEq O] in
theorem errors_zero_iff (d : O → Bool) :
    errors w label view d = 0 ↔ ∀ x, w x ≠ 0 → label x = d (view x) := by
  unfold errors
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [Finset.mem_univ, forall_const]
  constructor
  · intro h x hw
    by_contra hn
    exact hw (by simpa [hn] using h x)
  · intro h x
    by_cases hx : w x = 0
    · simp [hx]
    · simp [h x hx]

/-- A zero optimum is equivalent to exact decoding on the positive-weight rows. -/
theorem risk_zero_iff :
    risk w label view = 0 ↔ ∃ d : O → Bool, ∀ x, w x ≠ 0 → label x = d (view x) := by
  constructor
  · intro h
    exact ⟨majority w label view, (errors_zero_iff view label w _).mp
      ((majority_attains w label view).trans h)⟩
  · rintro ⟨d, hd⟩
    exact Nat.eq_zero_of_le_zero ((risk_le_errors w label view d).trans_eq
      ((errors_zero_iff view label w d).mpr hd))

/-- With full support, no amount of recoding can remove a conflicting pair. -/
theorem risk_zero_iff_factors (hw : ∀ s, w s ≠ 0) :
    risk w label view = 0 ↔ Function.FactorsThrough label view := by
  rw [risk_zero_iff, Function.factorsThrough_iff]
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, funext fun x => hd x (hw x)⟩
  · rintro ⟨d, rfl⟩
    exact ⟨d, fun _ _ => rfl⟩

end Weighted

end InfoGeometry.LLM.MonitorEvidence

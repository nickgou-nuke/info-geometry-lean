/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Routing.ProofNGram

/-! # Kernel audit and finite examples for causal tactic retrieval -/

namespace InfoGeometry.Routing.ProofNGram.Audit

#print axioms keyAt_nonanticipating
#print axioms suffix_nested
#print axioms mem_support
#print axioms cover_iff_support_subset
#print axioms budget_iff
#print axioms support_subset_coarsening
#print axioms bucket_exact_iff
#print axioms bucket_recheck_rows
#print axioms bucket_recheck
#print axioms empirical_hits_maximal
#print axioms longer_history_card_le

example : keyAt 2 0 "Eq" ["intro", "rw"] = ("Eq", []) := by decide
example : keyAt 2 1 "Eq" ["intro", "rw"] = ("Eq", ["intro"]) := by decide
example : keyAt 2 3 "Eq" ["ext", "intro", "rw", "rfl"] = ("Eq", ["intro", "rw"]) := by
  decide

/-- Four distinct continuations drawn from the observed training vocabulary.
Their multiplicities play no role in this obstruction. -/
private def alternatives : Finset String := {"change", "rw", "exact", "simp"}

/-- A history-only table with three slots cannot reproduce all four observed labels
following this same two-head context. This says nothing about alternative proofs. -/
theorem three_slots_insufficient :
    ¬ ∃ table : List String → Finset String, (∀ q, (table q).card ≤ 3) ∧
      ∀ r ∈ alternatives, r ∈ table ["apply", "intro"] := by
  intro h
  have bound := (budget_iff alternatives (fun _ => ["apply", "intro"]) id 3).mp h
  have bad := bound ["apply", "intro"]
  exact (by decide : ¬ (support alternatives (fun _ => ["apply", "intro"]) id
    ["apply", "intro"]).card ≤ 3) bad

#print axioms three_slots_insufficient

/-- All distinct next heads recorded at [have, have] in the file-split training set.
See docs/PROOF_NGRAM_MEMORY.md for the source revision and extraction method. -/
def haveHaveLabels : Finset String :=
  {
    "apply", "by_cases", "by_contra", "calc", "cases", "change", "congr",
    "constructor", "convert", "dsimp", "exact", "exact_mod_cast", "ext",
    "field_simp", "filter_upwards", "fin_cases", "funext", "have", "intro",
    "linarith", "linear_combination", "nlinarith", "noncomm_ring", "norm_num",
    "nth_rw", "obtain", "omega", "positivity", "push_cast", "rcases", "refine",
    "revert", "ring", "ring_nf", "rw", "rwa", "simp", "simp_all", "simp_rw",
    "simpa", "split_ifs", "subst", "unfold", "use"
  }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem haveHave_card : haveHaveLabels.card = 44 := by decide

/-- The fixed history forces 44 slots exactly if all its recorded heads must be retained. -/
theorem haveHave_budget_iff (k : ℕ) :
    (∃ table : List String → Finset String, (∀ q, (table q).card ≤ k) ∧
      ∀ r ∈ haveHaveLabels, r ∈ table ["have", "have"]) ↔ 44 ≤ k := by
  constructor
  · rintro ⟨table, hk, cover⟩
    have sub : haveHaveLabels ⊆ table ["have", "have"] := fun r hr => cover r hr
    rw [← haveHave_card]
    exact (Finset.card_le_card sub).trans (hk _)
  · intro hk
    exact ⟨fun _ => haveHaveLabels, fun _ => haveHave_card.le.trans hk, fun _ hr => hr⟩

#print axioms haveHave_card
#print axioms haveHave_budget_iff

end InfoGeometry.Routing.ProofNGram.Audit

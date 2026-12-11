/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Routing.ProofNGram
import InfoGeometry.LLM.CausalNGramMemoryAudit
import InfoGeometry.LLM.ProofNGramTraffic
import InfoGeometry.LLM.ProofNGramSmoothing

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

/-- Dropping a pre-state coordinate can only enlarge the support on the same rows.
This projects the key onto its history, keeping the suffix width fixed. -/
theorem goal_refinement_card_le {Row G H A : Type*} [DecidableEq G] [DecidableEq H]
    [DecidableEq A] (rows : Finset Row) (goal : Row → G) (hist : Row → H)
    (label : Row → A) (g : G) (h : H) :
    (support rows (fun r => (goal r, hist r)) label (g, h)).card ≤
      (support rows hist label h).card :=
  Finset.card_le_card (support_subset_coarsening rows (fun r => (goal r, hist r))
    label Prod.snd (g, h))

#print axioms goal_refinement_card_le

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

section Traffic

open InfoGeometry.LLM.ProofNGramTraffic
open InfoGeometry.LLM.CausalNGramMemory
open InfoGeometry.Epistemology.VariationalRG
open InfoGeometry.Spectrometry.TableBalancing (diagonalScale)

/-- In the training split the two histories are [have, have] and [apply, intro].
The two actions are linarith and rfl. Only these four counts are hypotheses.
The resulting obstruction holds for arbitrary other rows and actions. -/
theorem two_history_dependence {X B E : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (a : X → B) (f : X → E) (i k : B) (j l : E)
    (hij : frequency (Finset.univ.filter fun x => a x = i) f j = 113)
    (hil : frequency (Finset.univ.filter fun x => a x = i) f l = 0)
    (hkj : frequency (Finset.univ.filter fun x => a x = k) f j = 0)
    (hkl : frequency (Finset.univ.filter fun x => a x = k) f l = 161) :
    joint a (uniformRows X) (hashKernel f) ≠
      Matrix.vecMulVec (pushforward (hashKernel a) (uniformRows X)).p
        (pushforward (hashKernel f) (uniformRows X)).p := by
  intro hind
  have hz := (joint_minors_zero_iff_independent a (uniformRows X) (hashKernel f)).mpr hind i k j l
  simp only [uniform_joint_frequency, hij, hil, hkj, hkl, Nat.cast_zero, zero_div,
    zero_mul, sub_zero] at hz
  have hn : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  exact (ne_of_gt (by positivity)) hz

/-- The two largest counts after [apply, intro] are change (1224) and rw (988).
Doubling the second column reverses the preference, despite preserving support. -/
theorem column_gain_reverses_order :
    let M : Unit → Bool → ℝ := fun _ e => if e then 988 else 1224
    let c : Bool → ℝ := fun e => if e then 2 else 1
    (∀ e, 0 < c e) ∧ M () true < M () false ∧
      diagonalScale (fun _ => 1) c M () false < diagonalScale (fun _ => 1) c M () true := by
  intro M c
  constructor
  · intro e
    cases e <;> norm_num [c]
  · norm_num [M, c, diagonalScale]

#print axioms address_before_action
#print axioms support_decoder_iff_bucket_exact
#print axioms positive_iff_recorded
#print axioms scaled_positive_support
#print axioms budget_iff_scaled_width
#print axioms uniformRows
#print axioms uniform_joint_frequency
#print axioms uniform_joint_hits_maximal
#print axioms sum_minors_eq_residual
#print axioms joint_minors_zero_iff_independent
#print axioms scaled_minor_zero_iff
#print axioms joint_minors_zero_iff_log_interaction
#print axioms two_history_dependence
#print axioms column_gain_reverses_order

end Traffic

open InfoGeometry.LLM.ProofNGramSmoothing

#print axioms smoothCounts_pos
#print axioms smoothCounts_tendsto
#print axioms smoothCounts_gt_prior_iff
#print axioms smoothCounts_limit_support
#print axioms smoothCounts_scaled_contrasts
#print axioms blend_row
#print axioms smoothCounts_blend_contrasts
#print axioms smoothCounts_iterate_contrasts
#print axioms smoothCounts_convergence
#print axioms smoothCounts_log_iterate_contrasts

end InfoGeometry.Routing.ProofNGram.Audit

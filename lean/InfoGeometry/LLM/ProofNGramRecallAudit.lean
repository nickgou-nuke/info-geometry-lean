/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.ProofNGramRecall
import Mathlib.Tactic

/-!
# Audit and Sharpness Witnesses for `ProofNGramRecall`

Verifies permitted axiom footprints (`propext`, `Classical.choice`, `Quot.sound`)
for the public theorems of `InfoGeometry.LLM.ProofNGramRecall` and records finite
regression witnesses showing sharpness of the strict `< 1` bounded-bonus gap.
-/

namespace InfoGeometry.LLM.ProofNGramRecall.Audit

open InfoGeometry.LLM.ProofNGramRecall

section FiniteWitnesses

private def twoObsAddr (_ : Fin 3) : Fin 1 := 0
private def twoObsLabel (x : Fin 3) : Fin 2 := if x.val = 0 then 0 else 1

/-- Sharpness witness: when the tie-break gap reaches `1`, score tie allows a
strictly suboptimal singleton `{0}` (1 hit vs 2 hits). -/
theorem unit_gap_allows_suboptimal_tie :
    (empiricalCount twoObsAddr twoObsLabel 0 1 : ℝ) + (0 : ℝ) ≤
      (empiricalCount twoObsAddr twoObsLabel 0 0 : ℝ) + (1 : ℝ) ∧
    hits twoObsAddr twoObsLabel 0 ({0} : Finset (Fin 2)) <
      hits twoObsAddr twoObsLabel 0 ({1} : Finset (Fin 2)) := by
  have h0 : empiricalCount twoObsAddr twoObsLabel 0 0 = 1 := by
    decide
  have h1 : empiricalCount twoObsAddr twoObsLabel 0 1 = 2 := by
    decide
  have hh0 : hits twoObsAddr twoObsLabel 0 ({0} : Finset (Fin 2)) = 1 := by
    decide
  have hh1 : hits twoObsAddr twoObsLabel 0 ({1} : Finset (Fin 2)) = 2 := by
    decide
  constructor
  · rw [h0, h1]
    norm_num
  · omega

private def balancedAddr (_ : Fin 4) : Fin 1 := 0
private def balancedLabel (x : Fin 4) : Fin 2 := if x.val < 2 then 0 else 1

/-- Under equal empirical frequencies (`2` vs `2`), any `[0, 1]`-valued secondary score
scaled by `1/2` breaks ties without sacrificing raw empirical hits. -/
theorem bounded_unit_tiebreak_witness :
    ∀ T : Finset (Fin 2), T.card ≤ ({0} : Finset (Fin 2)).card →
      hits balancedAddr balancedLabel 0 T ≤ hits balancedAddr balancedLabel 0 ({0} : Finset (Fin 2)) := by
  refine bounded_unit_tiebreak_preserves_hits balancedAddr balancedLabel
    (fun e => if e = 0 then (1 : ℝ) else 0) 0 {0} ?_ ?_
  · intro e
    fin_cases e <;> norm_num
  · intro i hi j hj
    have hi0 : i = 0 := Finset.mem_singleton.mp hi
    subst hi0
    fin_cases j <;> dsimp
    · exact False.elim (hj (Finset.mem_singleton_self 0))
    · have h0 : empiricalCount balancedAddr balancedLabel 0 0 = 2 := by decide
      have h1 : empiricalCount balancedAddr balancedLabel 0 1 = 2 := by decide
      rw [h0, h1]
      norm_num

end FiniteWitnesses

#print axioms InfoGeometry.LLM.ProofNGramRecall.fiberCount_eq_sum_empiricalCount
#print axioms InfoGeometry.LLM.ProofNGramRecall.hits_eq_filter_card
#print axioms InfoGeometry.LLM.ProofNGramRecall.empirical_eq_frozen
#print axioms InfoGeometry.LLM.ProofNGramRecall.frozenAvg_idempotent
#print axioms InfoGeometry.LLM.ProofNGramRecall.frozenAvg_symmetric
#print axioms InfoGeometry.LLM.ProofNGramRecall.count_coarsen
#print axioms InfoGeometry.LLM.ProofNGramRecall.fiberCount_coarsen
#print axioms InfoGeometry.LLM.ProofNGramRecall.pool_conditional
#print axioms InfoGeometry.LLM.ProofNGramRecall.hits_maximal_iff
#print axioms InfoGeometry.LLM.ProofNGramRecall.smoothed_recall_iff
#print axioms InfoGeometry.LLM.ProofNGramRecall.scaled_hits_maximal_iff
#print axioms InfoGeometry.LLM.ProofNGramRecall.bounded_bonus_preserves_hits
#print axioms InfoGeometry.LLM.ProofNGramRecall.bounded_unit_tiebreak_preserves_hits
#print axioms InfoGeometry.LLM.ProofNGramRecall.joint_empiricalCount_eq
#print axioms unit_gap_allows_suboptimal_tie
#print axioms bounded_unit_tiebreak_witness

end InfoGeometry.LLM.ProofNGramRecall.Audit

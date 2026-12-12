/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.EngramDP

/-!
# Concrete examples for the V4.1 layout and declaration audit

The experiment supplies chronological IDs [99091,31,0,501,893].
Histories in the theorems index the newest symbol first.
-/

namespace InfoGeometry.LLM.Engram.V41

/-- Positions, orders and heads are tagged. Known per-head offsets do not
change which histories an observer can distinguish. -/
theorem global_eq_iff (l : Bool) (off : Fin 3 → Fin 8 → ℕ) (x y : History) :
    (fun t b i => off b i + trace5 l x t b i) =
      (fun t b i => off b i + trace5 l y t b i) ↔ x = y := by
  refine ⟨fun h => trace5_injective l ?_, by rintro rfl; rfl⟩
  funext t b i
  exact Nat.add_left_cancel (congrFun (congrFun (congrFun h t) b) i)

/-- One local row from each order and an end-of-table head. -/
theorem row_examples :
    let x : History := ![893,501,0,31,99091]
    trace5 false x false 0 0 = 1733082 ∧ trace5 false x true 1 0 = 13784072 ∧
    trace5 true x false 2 0 = 11901343 ∧ trace5 true x true 2 7 = 15065990 := by
  decide

/-- At three erroneous whole residues the same report has two bounded
explanations. The two words need not be attainable by the tokenizer. -/
theorem midpoint :
    let r : Fin 8 → ℕ := ![0,0,48,720,2688,0,0,0]
    let z : ℕ := 256002176004503
    0 < z ∧ z < 2 ^ 63 ∧ hammingDist r (residues false 0 0) = 3 ∧
      hammingDist r (residues false 0 z) = 3 := by
  decide

/-- TP 2, DP 4, seven token slots. Replica two's fifth token
and final head are at vector 308 of tensor rank one. -/
theorem ragged_example :
    shardWidth 24 2 4 = 3 ∧ validLayout 24 2 4 3 ∧
    23 / 3 / 4 = (1 : ℕ) ∧ sourceIndex 4 7 3 2 4 23 = 308 ∧
    shardWidth 24 1 5 = 5 ∧ validLayout 24 1 5 5 ∧
    ¬ validLayout 24 1 7 (shardWidth 24 1 7) := by
  unfold validLayout
  decide

end InfoGeometry.LLM.Engram.V41

#print axioms InfoGeometry.LLM.Engram.V41.joint_iff_singleton
#print axioms InfoGeometry.LLM.Engram.V41.target_decoder_iff
#print axioms InfoGeometry.LLM.Engram.V41.delay_two_iff
#print axioms InfoGeometry.LLM.Engram.V41.modulus
#print axioms InfoGeometry.LLM.Engram.V41.layout
#print axioms InfoGeometry.LLM.Engram.V41.residues
#print axioms InfoGeometry.LLM.Engram.V41.triple_coprime
#print axioms InfoGeometry.LLM.Engram.V41.triple_range
#print axioms InfoGeometry.LLM.Engram.V41.decodeThree
#print axioms InfoGeometry.LLM.Engram.V41.decodeThree_eq
#print axioms InfoGeometry.LLM.Engram.V41.distance_lower
#print axioms InfoGeometry.LLM.Engram.V41.distance_sharp
#print axioms InfoGeometry.LLM.Engram.V41.unique_word


#print axioms InfoGeometry.LLM.Engram.V41.Token
#print axioms InfoGeometry.LLM.Engram.V41.History
#print axioms InfoGeometry.LLM.Engram.V41.Observation
#print axioms InfoGeometry.LLM.Engram.V41.taps
#print axioms InfoGeometry.LLM.Engram.V41.tap_bound
#print axioms InfoGeometry.LLM.Engram.V41.mixer
#print axioms InfoGeometry.LLM.Engram.V41.fourth
#print axioms InfoGeometry.LLM.Engram.V41.fits
#print axioms InfoGeometry.LLM.Engram.V41.rolling
#print axioms InfoGeometry.LLM.Engram.V41.rolling_lt
#print axioms InfoGeometry.LLM.Engram.V41.window
#print axioms InfoGeometry.LLM.Engram.V41.trace5
#print axioms InfoGeometry.LLM.Engram.V41.readBand
#print axioms InfoGeometry.LLM.Engram.V41.readBand_eq
#print axioms InfoGeometry.LLM.Engram.V41.recoverFive
#print axioms InfoGeometry.LLM.Engram.V41.recoverFive_eq
#print axioms InfoGeometry.LLM.Engram.V41.trace5_injective
#print axioms InfoGeometry.LLM.Engram.V41.single_position_loses
#print axioms InfoGeometry.LLM.Engram.V41.joint_fiber
#print axioms InfoGeometry.LLM.Engram.V41.robust_trace
#print axioms InfoGeometry.LLM.Engram.V41.fifteen_suffice
#print axioms InfoGeometry.LLM.Engram.V41.raw_target_iff
#print axioms InfoGeometry.LLM.Engram.V41.fourgram_alone_loses
#print axioms InfoGeometry.LLM.Engram.V41.proof_budget_iff


#print axioms InfoGeometry.LLM.Engram.V41.shardWidth
#print axioms InfoGeometry.LLM.Engram.V41.validLayout
#print axioms InfoGeometry.LLM.Engram.V41.owner_lt
#print axioms InfoGeometry.LLM.Engram.V41.split_index
#print axioms InfoGeometry.LLM.Engram.V41.flat_lt
#print axioms InfoGeometry.LLM.Engram.V41.sourceIndex
#print axioms InfoGeometry.LLM.Engram.V41.sourceIndex_lt
#print axioms InfoGeometry.LLM.Engram.V41.staged
#print axioms InfoGeometry.LLM.Engram.V41.select
#print axioms InfoGeometry.LLM.Engram.V41.select_staged
#print axioms InfoGeometry.LLM.Engram.V41.live_row
#print axioms InfoGeometry.LLM.Engram.V41.vGate
#print axioms InfoGeometry.LLM.Engram.V41.vGate_nonzero
#print axioms InfoGeometry.LLM.Engram.V41.vGate_zero_gt
#print axioms InfoGeometry.LLM.Engram.V41.residual
#print axioms InfoGeometry.LLM.Engram.V41.residual_eq_iff


#print axioms InfoGeometry.LLM.Engram.V41.global_eq_iff
#print axioms InfoGeometry.LLM.Engram.V41.row_examples
#print axioms InfoGeometry.LLM.Engram.V41.midpoint
#print axioms InfoGeometry.LLM.Engram.V41.ragged_example

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import Omega.Conclusion.GlobalClockVanishing

namespace Omega.Conclusion

/-- A finite global consensus time is a single natural time slice that matches every local clock
section simultaneously. -/
def conclusion_local_finite_halting_no_global_finite_consensus_uniform_time
    (D : FiniteLocalClockData) : Prop :=
  ∃ T : ℕ, ∀ i : Fin D.coverSize, D.localClock i = Int.ofNat T

/-- A finite consensus time supplies a common local clock. A nonzero finite
pairwise-disagreement count therefore rules out that consensus. -/
theorem no_local_finite_consensus_of_clock_disagreement
    (D : FiniteLocalClockData) (hω : 0 < D.clockDisagreement) :
    ¬ conclusion_local_finite_halting_no_global_finite_consensus_uniform_time D := by
  intro hConsensus
  apply D.no_global_clock_of_positive_clock_disagreement hω
  rcases hConsensus with ⟨T, hT⟩
  exact ⟨Int.ofNat T, hT⟩

end Omega.Conclusion

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Omega.Conclusion.CriticalKernelSeparationCommonRecurrence
import Omega.Conclusion.MixedCollisionOverlapMultisetRigidity
import Omega.POM.MomentMinrecurrenceHankel

namespace Omega.Conclusion

/-! The previous paper-facing package asserted a finite-state kernel for every moment order and
identified its order-zero placeholder recurrence with minimal Hankel rank. Those claims are not
established by the source. This residual theorem keeps the actual second-moment recurrence and the
independently proved overlap-rigidity and common-recurrence results. Finite-state existence and
minimality remain open. -/

/-- The verified second-moment recurrence, overlap multiset rigidity, and conditional common
recurrence consequences. -/
def conclusion_mixed_collision_moment_recurrence_statement : Prop :=
  (∀ m : ℕ,
    Omega.POM.pomSecondMomentSequence (m + 3) +
        2 * Omega.POM.pomSecondMomentSequence m =
      2 * Omega.POM.pomSecondMomentSequence (m + 2) +
        2 * Omega.POM.pomSecondMomentSequence (m + 1)) ∧
  (∀ {X : Type} [Fintype X] (w0 w1 : X → Rat),
    @mixedCollisionOverlapMultisetRigidity X _ w0 w1) ∧
  (∀ {α : Type*} (d : ℕ) (a : Fin d → ℚ) (seq N : α → ℕ → ℚ),
    criticalKernelGeneratingRelation d a seq N →
      criticalKernelNumeratorDegreeBound d N →
        ∀ x m, criticalKernelCommonRecurrence d a seq x m = 0)

/-- Assemble the existing second-moment recurrence and the independent mixed-overlap and
common-recurrence results. No finite-state moment-kernel or minimal-Hankel-rank claim is made. -/
theorem paper_conclusion_mixed_collision_moment_recurrence :
    conclusion_mixed_collision_moment_recurrence_statement := by
  refine ⟨?_, ?_, ?_⟩
  · exact Omega.POM.pom_second_moment_recurrence
  · intro X _ w0 w1
    exact @paper_conclusion_mixed_collision_overlap_multiset_rigidity X _ w0 w1
  · intro α d a seq N hrel hdeg x m
    exact paper_conclusion_critical_kernel_separation_common_recurrence d a seq N hrel hdeg x m

end Omega.Conclusion

#print axioms Omega.Conclusion.paper_conclusion_mixed_collision_moment_recurrence

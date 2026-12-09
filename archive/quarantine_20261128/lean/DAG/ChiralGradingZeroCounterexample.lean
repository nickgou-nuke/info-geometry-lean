/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import DAG.HodgeTheorems

set_option autoImplicit false

/-!
# The executable chiral compatibility check does not validate grading signs

`ChiralGrading` stores a rational array and its length, but does not require
entries to be `1` or `-1`. Since `chiralAnticommutes` tests only the matrix
anticommutator, the zero array passes vacuously. The theorem below records the
exact limitation and a predicate for sign-valued inputs.
-/

namespace DAG.ChiralGradingZeroCounterexample

/-- A length-correct grading record whose entries are all zero. -/
def zeroGrading : ChiralGrading canonicalChainComplex.base.toGraph.nodes.size :=
  { signs := Array.replicate canonicalChainComplex.base.toGraph.nodes.size 0
    size_eq := by simp }

/-- The zero operator anticommutes with every graph Dirac operator, so the
compatibility Boolean accepts this invalid grading record. -/
theorem zero_grading_passes_anticommutation_check :
    chiralAnticommutes canonicalChainComplex zeroGrading = true := by
  decide

/-- The additional input invariant required for a genuine sign grading. -/
def HasSignValues {n : Nat} (γ : ChiralGrading n) : Prop :=
  ∀ i : Fin n, γ.signs[i.val]! = 1 ∨ γ.signs[i.val]! = -1

/-- The accepted zero grading is not sign-valued. -/
theorem zero_grading_is_not_sign_valued :
    ¬ HasSignValues zeroGrading := by
  intro h
  have hzero := h ⟨0, by decide⟩
  norm_num [HasSignValues, zeroGrading] at hzero

end DAG.ChiralGradingZeroCounterexample

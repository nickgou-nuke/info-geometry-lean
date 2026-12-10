/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.SouriauLoxodromicCelestialBridge
set_option autoImplicit false

/-!
# Entropy observables and loxodromic Casimir conservation

The loxodromic owner proves conservation of the Minkowski Casimir and, as a
consequence, invariance of observables that factor through that Casimir. This
file records the scope boundary: a general state observable need not be
preserved, even on the null cone. The witness is in the existing real
four-vector carrier and uses a concrete boost satisfying the owner's
hyperbolic hypothesis.
-/

namespace InfoGeometry.Clifford.SouriauLoxodromicCelestial

open InfoGeometry.Clifford.Coquaternion
open InfoGeometry.Clifford.Coquaternion.Coquaternion

/-- Casimir preservation does not imply preservation of every state observable:
the time-coordinate observable changes under a nontrivial boost of a null state. -/
theorem null_state_time_readout_changes_under_boost :
    let s : SouriauState ℝ := ⟨1, 1, 0, 0⟩
    let s' := s.loxodromicAct (5 / 3 : ℝ) (4 / 3 : ℝ) 1 0
    ((5 / 3 : ℝ) ^ 2 - (4 / 3 : ℝ) ^ 2 = 1) ∧
      s.casimir = 0 ∧ s'.casimir = s.casimir ∧ s'.t ≠ s.t := by
  dsimp
  norm_num [SouriauState.casimir, SouriauState.loxodromicAct,
    casimirMinkowski]

/-- The preceding counterexample, stated directly for an arbitrary-observable
claim: the time readout is not invariant although the Casimir is. -/
theorem casimir_invariance_does_not_force_observable_invariance :
    ∃ (E : SouriauState ℝ → ℝ) (s : SouriauState ℝ),
      s.casimir = 0 ∧
      (s.loxodromicAct (5 / 3 : ℝ) (4 / 3 : ℝ) 1 0).casimir = s.casimir ∧
      E (s.loxodromicAct (5 / 3 : ℝ) (4 / 3 : ℝ) 1 0) ≠ E s := by
  refine ⟨fun q => q.t, ⟨1, 1, 0, 0⟩, ?_, ?_, ?_⟩
  · norm_num [SouriauState.casimir, casimirMinkowski]
  · norm_num [SouriauState.casimir, SouriauState.loxodromicAct,
      casimirMinkowski]
  · norm_num [SouriauState.loxodromicAct]

end InfoGeometry.Clifford.SouriauLoxodromicCelestial

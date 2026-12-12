/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.MonitorScalingEvidence
import InfoGeometry.LLM.EngramFeshbachRecovery
import InfoGeometry.Nuclear.AdaptivePairingPower

/-!
# Audit Certificate for Complete Epistemic-Compile Extension Modules

Imports all three newly added bridge modules:
- `InfoGeometry.LLM.MonitorScalingEvidence`
- `InfoGeometry.LLM.EngramFeshbachRecovery`
- `InfoGeometry.Nuclear.AdaptivePairingPower`

Verifies cross-module smoke witnesses and runs `#print axioms` across their exported
theorems to certify dependence solely on standard foundational axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace InfoGeometry.Canonical.EpistemicCompileCompleteAudit

open InfoGeometry.LLM.MonitorScalingEvidence
open InfoGeometry.LLM.EngramFeshbachRecovery
open InfoGeometry.Nuclear.AdaptivePairingPower
open scoped Matrix

set_option autoImplicit false

/-- Smoke check: faulty-grader `batch1` and `batch2` both keep nontrivial modular flow
while reversing the frozen identity error from `1/8` to `7/8`. -/
example :
    InfoGeometry.LLM.TrafficLogarithm.logModularMap
        (InfoGeometry.LLM.TrafficTrace.normMatrix batch1) ≠ 0 ∧
      InfoGeometry.LLM.TrafficLogarithm.logModularMap
        (InfoGeometry.LLM.TrafficTrace.normMatrix batch2) ≠ 0 ∧
      (∑ b : Bool, ∑ o : Bool, if b ≠ o then batch1 b o else 0) = 1 / 8 ∧
      (∑ b : Bool, ∑ o : Bool, if b ≠ o then batch2 b o else 0) = 7 / 8 :=
  ⟨batch1_log_ne_zero, batch2_log_ne_zero, frozen_rule_reversal⟩

/-- Smoke check: real-only doubled skew generator `K` has vanishing quadratic expectation
`⟨Ψ, K Ψ⟩ = 0` for any symmetric Hamiltonian `H`. -/
example {X : Type*} [Fintype X] (H : Matrix X X ℝ) (hH : Hᵀ = H) (Ψ : X ⊕ X → ℝ) :
    dotProduct Ψ ((blockSkewGenerator H).mulVec Ψ) = 0 :=
  blockSkewGenerator_ortho_vel H hH Ψ

-- Axiom audits: MonitorScalingEvidence
#print axioms abstainingRule_sound
#print axioms abstainingRule_maximal
#print axioms abstainingRule_min_reviews
#print axioms diagScale_eq_zero_iff
#print axioms diagScale_minor_zero_iff
#print axioms diagScale_binaryMinRisk_eq_zero_iff
#print axioms diagScale_binary_log_zero_iff
#print axioms aitchisonEnergy_eq_zero_iff
#print axioms positive_binary_log_zero_iff_aitchisonEnergy
#print axioms batch1_isProbTraffic
#print axioms batch2_isProbTraffic
#print axioms batch1_binaryMinRisk
#print axioms batch2_binaryMinRisk
#print axioms batch1_pearson
#print axioms batch2_pearson
#print axioms batch1_log_ne_zero
#print axioms batch2_log_ne_zero
#print axioms frozen_rule_reversal

-- Axiom audits: EngramFeshbachRecovery
#print axioms recoverSignal_le_three
#print axioms erase_weight_four
#print axioms feshbach_full_eigenvector
#print axioms recover_feshbach_eigenvector

-- Axiom audits: AdaptivePairingPower
#print axioms equitable_pow_singleton_entry
#print axioms recovered_power
#print axioms blockSkewGenerator_skew
#print axioms blockSkewGenerator_ortho_vel
#print axioms blockSkewGenerator_sq

end InfoGeometry.Canonical.EpistemicCompileCompleteAudit

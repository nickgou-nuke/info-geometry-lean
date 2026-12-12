/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.NuclearFeshbachDerivative
import InfoGeometry.LLM.MonitorObservability
import InfoGeometry.Nuclear.EquitablePairingCertificate

/-!
# Audit Certificate for Epistemic-Compile Integration Modules

Imports all three newly implemented mathematical integration modules:
- `InfoGeometry.Physics.NuclearFeshbachDerivative`
- `InfoGeometry.LLM.MonitorObservability`
- `InfoGeometry.Nuclear.EquitablePairingCertificate`

Verifies cross-module witness examples and audits `#print axioms` across all exported
public theorems to certify dependence solely on standard foundational axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace InfoGeometry.Canonical.EpistemicCompileIntegrationAudit

open InfoGeometry.Physics.NuclearFeshbachDerivative
open InfoGeometry.LLM.MonitorObservability
open InfoGeometry.Nuclear.EquitablePairingCertificate
open scoped Matrix

set_option autoImplicit false

/-- Smoke check: flat-gap Feshbach derivative matches algebraic inverse-square metric. -/
example {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (P H : A) (hP : P * P = P) {d E : ℝ}
    (hQ : (1 - P) * H * (1 - P) = d • (1 - P)) (hne : E ≠ d) :
    P - deriv (effective P H) E = P + ((E - d) ^ 2)⁻¹ • (P * H * (1 - P) * H * P) :=
  flat_gap_metric hP hQ hne

/-- Smoke check: the explicit `2 × 2` upper-triangular counterexample separates zero
two-step compression defect from vanishing corner `p T (1 - p)`. -/
example :
    let p : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let T : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    p * p = p ∧ p * T * (1 - p) ≠ 0 ∧
      p * (T * T) * p - (p * T * p) * (p * T * p) = 0 :=
  two_by_two_counterexample

/-- Smoke check: cell projections are symmetric idempotents and equate equitable quotients
to zero Peirce compression defect. -/
example {X C : Type*} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
    (f : X → C) (H : Matrix X X ℝ) (hne : ∀ a : C, 0 < cellSize f a) (hH : Hᵀ = H) :
    H * liftMat f = liftMat f * redMat f H ↔
      cellProj f * (H * H) * cellProj f -
        (cellProj f * H * cellProj f) * (cellProj f * H * cellProj f) = 0 :=
  (equitable_iff_leakage_zero f H hne).trans (leakage_zero_iff_peirce_defect_zero f H hne hH)

-- Axiom audits: NuclearFeshbachDerivative
#print axioms regular_iff
#print axioms response_left_support
#print axioms response_right_support
#print axioms block_mul_response
#print axioms response_mul_block
#print axioms response_sub_response
#print axioms flat_gap_response
#print axioms continuousAt_response
#print axioms response_hasDerivAt
#print axioms effective_hasDerivAt
#print axioms flat_gap_metric
#print axioms star_response
#print axioms gram_eq
#print axioms metric_sq
#print axioms metric_pos

-- Axiom audits: MonitorObservability
#print axioms decisionError_eq_sum_fibers
#print axioms minBinaryError_le_decisionError
#print axioms decisionError_majorityDecoder
#print axioms minBinaryError_refine_le
#print axioms minBinaryError_refine_strict_iff
#print axioms trace_iff_corner
#print axioms corner_zero_imp_defect_zero
#print axioms two_by_two_counterexample
#print axioms binaryMinRisk_eq_zero_iff
#print axioms binary_pure_isPartialIsometry
#print axioms binary_log_zero_iff_independent_or_zero_risk
#print axioms binary_log_ne_zero_iff

-- Axiom audits: EquitablePairingCertificate
#print axioms liftMat_mulVec_apply
#print axioms liftMat_mulVec_injective
#print axioms nonempty_cell_pos
#print axioms avgMat_mul_liftMat
#print axioms cellProj_apply
#print axioms cellProj_isSymm
#print axioms cellProj_idempotent
#print axioms equitable_pow
#print axioms equitable_eigenvector_lift
#print axioms forced_split
#print axioms equitable_iff_leakage_zero
#print axioms leakage_zero_iff_peirce_defect_zero
#print axioms leakage_zero_iff_commute
#print axioms weighted_square_identity
#print axioms rayleigh_lower_bound
#print axioms rayleigh_upper_bound
#print axioms reduced_energy_certificate

end InfoGeometry.Canonical.EpistemicCompileIntegrationAudit

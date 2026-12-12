/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.MonitorJoint
import InfoGeometry.LLM.MonitorScaling
import InfoGeometry.LLM.MonitorDynamics
import InfoGeometry.LLM.MonitorExample

/-! # Foundational dependencies for binary evidence and monitoring -/

#print axioms InfoGeometry.LLM.MonitorRisk.errors
#print axioms InfoGeometry.LLM.MonitorRisk.mass
#print axioms InfoGeometry.LLM.MonitorRisk.majority
#print axioms InfoGeometry.LLM.MonitorRisk.risk
#print axioms InfoGeometry.LLM.MonitorRisk.errors_by_fiber
#print axioms InfoGeometry.LLM.MonitorRisk.risk_le_errors
#print axioms InfoGeometry.LLM.MonitorRisk.majority_attains
#print axioms InfoGeometry.LLM.MonitorRisk.isLeast_errors
#print axioms InfoGeometry.LLM.MonitorRisk.risk_le_of_factor
#print axioms InfoGeometry.LLM.MonitorRisk.risk_le_extra
#print axioms InfoGeometry.LLM.MonitorRisk.strict_iff
#print axioms InfoGeometry.LLM.MonitorRisk.opposite
#print axioms InfoGeometry.LLM.MonitorRisk.split_mass
#print axioms InfoGeometry.LLM.MonitorRisk.strict_iff_opposite

#print axioms InfoGeometry.LLM.MonitorEvidence.verdict
#print axioms InfoGeometry.LLM.MonitorEvidence.verdict_iff
#print axioms InfoGeometry.LLM.MonitorEvidence.unseen
#print axioms InfoGeometry.LLM.MonitorEvidence.verdict_seen
#print axioms InfoGeometry.LLM.MonitorEvidence.sound
#print axioms InfoGeometry.LLM.MonitorEvidence.maximal
#print axioms InfoGeometry.LLM.MonitorEvidence.review_iff
#print axioms InfoGeometry.LLM.MonitorEvidence.conflict_invalidates
#print axioms InfoGeometry.LLM.MonitorEvidence.refine_verdict
#print axioms InfoGeometry.LLM.MonitorEvidence.reviewCost
#print axioms InfoGeometry.LLM.MonitorEvidence.review_optimal
#print axioms InfoGeometry.LLM.MonitorEvidence.review_refinement
#print axioms InfoGeometry.LLM.MonitorEvidence.errors_zero_iff
#print axioms InfoGeometry.LLM.MonitorEvidence.risk_zero_iff
#print axioms InfoGeometry.LLM.MonitorEvidence.risk_zero_iff_factors

#print axioms InfoGeometry.LLM.MonitorDynamics.recode_iff
#print axioms InfoGeometry.LLM.MonitorDynamics.suffix_obstruction
#print axioms InfoGeometry.LLM.MonitorDynamics.trace
#print axioms InfoGeometry.LLM.MonitorDynamics.trace_iff_next
#print axioms InfoGeometry.LLM.MonitorDynamics.outcome_of_trace
#print axioms InfoGeometry.LLM.MonitorDynamics.trace_iff_corner
#print axioms InfoGeometry.LLM.MonitorDynamics.trace_implies_exact_compression
#print axioms InfoGeometry.LLM.MonitorDynamics.one_way_witness
#print axioms InfoGeometry.LLM.MonitorDynamics.two_by_two

#print axioms InfoGeometry.LLM.MonitorExample.Trial
#print axioms InfoGeometry.LLM.MonitorExample.answer
#print axioms InfoGeometry.LLM.MonitorExample.correct
#print axioms InfoGeometry.LLM.MonitorExample.grade
#print axioms InfoGeometry.LLM.MonitorExample.report
#print axioms InfoGeometry.LLM.MonitorExample.weight
#print axioms InfoGeometry.LLM.MonitorExample.conflicting_records
#print axioms InfoGeometry.LLM.MonitorExample.total_weight
#print axioms InfoGeometry.LLM.MonitorExample.transfer_gap
#print axioms InfoGeometry.LLM.MonitorExample.grade_error
#print axioms InfoGeometry.LLM.MonitorExample.recheck

#print axioms InfoGeometry.LLM.MonitorTraffic.Separated
#print axioms InfoGeometry.LLM.MonitorTraffic.connected_of_not_separated
#print axioms InfoGeometry.LLM.MonitorTraffic.separated_offdiag
#print axioms InfoGeometry.LLM.MonitorTraffic.separated_diag
#print axioms InfoGeometry.LLM.MonitorTraffic.separated_partialIsometry
#print axioms InfoGeometry.LLM.MonitorTraffic.log_zero_iff

#print axioms InfoGeometry.LLM.MonitorJoint.joint
#print axioms InfoGeometry.LLM.MonitorJoint.sum_mass
#print axioms InfoGeometry.LLM.MonitorJoint.joint_probability
#print axioms InfoGeometry.LLM.MonitorJoint.separated_iff_risk_zero
#print axioms InfoGeometry.LLM.MonitorJoint.log_zero_iff_rank_one_or_zero_risk
#print axioms InfoGeometry.LLM.MonitorJoint.log_ne_zero_iff
#print axioms InfoGeometry.LLM.MonitorJoint.log_zero_iff_minors_or_decode

#print axioms InfoGeometry.LLM.MonitorScaling.separated_scale_iff
#print axioms InfoGeometry.LLM.MonitorScaling.scaled_log_zero_iff
#print axioms InfoGeometry.LLM.MonitorScaling.positive_log_zero_iff_energy

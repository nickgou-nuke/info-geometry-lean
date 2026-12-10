/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.QuantumContext.MatrixGNS
import InfoGeometry.LLM.GrammarOperatorAudit

/-!
# Audit Companion: Matrix GNS Representation and Tomita Modular Theory

This module audits the foundational axioms and kernel dependency manifest
of `InfoGeometry.QuantumContext.MatrixGNS` and the cyclic representation
of finite corpus weights built from its left ideal. The imported audit
checks the full grammar application, including its measurement theorem.
-/

open InfoGeometry.QuantumContext.MatrixGNS

#print axioms gnsInner_eq_trace
#print axioms diagonal_trace_mul
#print axioms gnsInner_self_diagonal
#print axioms gnsInner_self_nonneg
#print axioms gnsLeftIdeal_diagonal_iff
#print axioms gnsLeftIdeal_mul_left
#print axioms gnsLeftIdeal_faithful
#print axioms gns_expectation_reproduction
#print axioms gns_cyclic_vector_separating
#print axioms rhoHalfInv_mul_rhoHalf
#print axioms rhoHalf_mul_rhoHalfInv
#print axioms rhoHalf_transpose
#print axioms rhoHalfInv_transpose
#print axioms tomitaJ_involutive
#print axioms tomitaJ_mul
#print axioms rhoHalf_mul_rhoHalf
#print axioms rhoHalfInv_mul_rhoHalfInv
#print axioms diagonal_transpose_self
#print axioms tomita_duality

#print axioms InfoGeometry.QuantumContext.CorpusGNS.mem_ker_iff
#print axioms InfoGeometry.QuantumContext.CorpusGNS.left_adjoint
#print axioms InfoGeometry.QuantumContext.CorpusGNS.cyclic
#print axioms InfoGeometry.LLM.GrammarOperatorBridge.event_agreement


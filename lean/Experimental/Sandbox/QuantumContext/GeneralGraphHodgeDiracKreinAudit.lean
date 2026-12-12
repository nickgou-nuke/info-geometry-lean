/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Experimental.Sandbox.QuantumContext.GeneralGraphHodgeDiracKrein

/-!
# Audit Companion for General Graph Hodge-Dirac Operator and Krein Chiral Split

Module: `Experimental.Sandbox.QuantumContext.GeneralGraphHodgeDiracKreinAudit`

This module audits the axiomatic footprint of all theorems in
`GeneralGraphHodgeDiracKrein.lean`.
-/

namespace Experimental.Sandbox.QuantumContext.GeneralGraphHodgeDiracKrein.Audit

open Experimental.Sandbox.QuantumContext.GeneralGraphHodgeDiracKrein

-- Section 1: The Discrete Exterior Derivative & Codifferential on Graphs
#print axioms laplacian_trace_eq

-- Section 2: The Discrete Hodge-Dirac Operator on Graded Forms
#print axioms graphDirac_sq

-- Section 3: The Chiral Grading Operator (Fermion Parity)
#print axioms graphChiralGamma_sq
#print axioms graphDirac_anticomm_gamma

-- Section 4: Krein CPT Involution J and Krein-Chiral Dirac Operator
#print axioms graphKreinJ_sq
#print axioms graphKreinJ_anticomm_gamma
#print axioms graphKreinDirac_formula

-- Section 5: The Projector Sieve Algebra
#print axioms nullProjector_sq
#print axioms nullProjector_annihilate
#print axioms drazinCore_sq
#print axioms drazinKernel_annihilates_L

end Experimental.Sandbox.QuantumContext.GeneralGraphHodgeDiracKrein.Audit

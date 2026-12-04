/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.MasterArchitectureSpine

/-!
# Kernel Axiom Audit: Cross-Pillar Operator Bridges & Master Architecture Spine

Verifies that all theorems exported by `CrossPillarOperatorBridges` and
`MasterArchitectureSpine` depend strictly on Mathlib's permitted foundational axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorryAx`, zero `AgentStubAx`,
and zero custom axioms.
-/

set_option autoImplicit false

#print axioms InfoGeometry.Canonical.CrossPillarOperatorBridges.peirce_oddGrade_blockCLM
#print axioms InfoGeometry.Canonical.CrossPillarOperatorBridges.juliaOp_peirce_genV_and_unitarity
#print axioms InfoGeometry.Canonical.CrossPillarOperatorBridges.halmosDilation_selfAdjoint_peirce_genV
#print axioms InfoGeometry.Canonical.CrossPillarOperatorBridges.halmosDilation_selfAdjoint_peirce_genV_eq_zero_iff
#print axioms InfoGeometry.Canonical.CrossPillarOperatorBridges.twoSided_feshbach_peirce_genV_zero
#print axioms InfoGeometry.Canonical.CrossPillarOperatorBridges.matrixModularFlow_eq_gkslFlow_zeroDissipation
#print axioms InfoGeometry.Canonical.CrossPillarOperatorBridges.realTrace_matrixModularFlow
#print axioms InfoGeometry.Canonical.CrossPillarOperatorBridges.matrixConnesCocycle_intertwines_gkslFlow
#print axioms InfoGeometry.Canonical.CrossPillarOperatorBridges.matrixModularFlow_bcHamiltonian_entry
#print axioms InfoGeometry.Canonical.CrossPillarOperatorBridges.trace_expDensityFactor_bcHamiltonian
#print axioms InfoGeometry.Canonical.CrossPillarOperatorBridges.re_trace_expDensityFactor_bcHamiltonian_le_dirichletSeriesBC
#print axioms InfoGeometry.Canonical.CrossPillarOperatorBridges.matrixConnesCocycle_bcHamiltonian_entry
#print axioms InfoGeometry.Canonical.CrossPillarOperatorBridges.souriauGibbs_agentTrace_fisher_contraction_and_dpi
#print axioms InfoGeometry.Canonical.MasterArchitectureSpine.MasterSpineNode.rank_injective
#print axioms InfoGeometry.Canonical.MasterArchitectureSpine.MasterSpineEdge.rank_lt
#print axioms InfoGeometry.Canonical.MasterArchitectureSpine.MasterSpineRel.rank_le
#print axioms InfoGeometry.Canonical.MasterArchitectureSpine.MasterSpineRel.antisymm
#print axioms InfoGeometry.Canonical.MasterArchitectureSpine.masterSpine_all_reach_frontiers
#print axioms InfoGeometry.Canonical.MasterArchitectureSpine.masterBucket3_riemannHypothesis_iff
#print axioms InfoGeometry.Canonical.MasterArchitectureSpine.osContraction_halmos_unitary_and_peirce_genV

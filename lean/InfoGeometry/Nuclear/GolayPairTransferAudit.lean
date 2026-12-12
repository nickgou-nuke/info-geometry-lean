/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.CartanCylinderWalk
import InfoGeometry.Quantum.GolayCartan
import InfoGeometry.Nuclear.GolayPairTransfer

/-!
# Audit and Concrete Witnesses for Cartan Walk, Quantum Golay CSS, and Nuclear Pair Transfer

Collects concrete algebraic witnesses and transitive axiom audits (`#print axioms`)
for all headline theorems across `CartanCylinderWalk`, `GolayProtectedWalk`,
`GolayLogical`, `GolayPauli`, `GolayCartan`, and `GolayPairTransfer`.
-/

namespace InfoGeometry.Nuclear.GolayPairTransferAudit

open InfoGeometry.Canonical.CartanCylinderWalk
open InfoGeometry.Canonical.GolayProtectedWalk
open InfoGeometry.Quantum.GolayLogical
open InfoGeometry.Quantum.GolayPauli
open InfoGeometry.Quantum.GolayCartan
open InfoGeometry.Nuclear.GolayPairTransfer

set_option autoImplicit false

theorem audit_pauli_anticomm :
    pauliX * pauliZ = -(pauliZ * pauliX) ∧ projPlus * pauliZ * (1 - projPlus) * pauliZ * projPlus = projPlus :=
  ⟨pauliX_mul_pauliZ, projPlus_pauliZ_return⟩

theorem audit_ge64_capacity :
    Nat.choose 11 2 ^ 2 = 3025 ∧ 3025 < 4096 ∧ 4096 - 3025 = 1071 :=
  ge64_valence_capacity

#print axioms InfoGeometry.Canonical.CartanCylinderWalk.pauliX_mul_pauliZ
#print axioms InfoGeometry.Canonical.CartanCylinderWalk.projPlus_averaging_loss
#print axioms InfoGeometry.Canonical.CartanCylinderWalk.joint_channel_reconstruction
#print axioms InfoGeometry.Canonical.CartanCylinderWalk.projPlus_pauliZ_return
#print axioms InfoGeometry.Canonical.GolayProtectedWalk.sectorIndicator_orthogonal
#print axioms InfoGeometry.Canonical.GolayProtectedWalk.encodeAmp_inner
#print axioms InfoGeometry.Canonical.GolayProtectedWalk.transportOp_quadratic
#print axioms InfoGeometry.Quantum.GolayLogical.finrank_evenCyclicSubmodule
#print axioms InfoGeometry.Quantum.GolayLogical.evenCyclicSubmodule_orth_eq_cyclicSubmodule
#print axioms InfoGeometry.Quantum.GolayLogical.sympForm_eq_logicalSymp
#print axioms InfoGeometry.Quantum.GolayLogical.logical_distance_seven
#print axioms InfoGeometry.Quantum.GolayPauli.common_positive_eigenspace_iff
#print axioms InfoGeometry.Quantum.GolayPauli.three_site_pauli_distinguishable
#print axioms InfoGeometry.Quantum.GolayPauli.pauliOp_recover
#print axioms InfoGeometry.Quantum.GolayCartan.checkX_pauliOp_cartan_split
#print axioms InfoGeometry.Quantum.GolayCartan.checkZ_pauliOp_cartan_split
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.quartic_contraction
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.pairDag_comm
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.pairDag_pairAnn_comm_of_ne
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.totalNumber_comm_pairTransfer
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.pairHam_uniform
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.pairHam_variational_lower_bound
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.phase_counterexample_energy
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.ge64_two_species_ground_energy

end InfoGeometry.Nuclear.GolayPairTransferAudit

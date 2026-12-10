/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Modular.InfiniteSpResRieffelA2KMSBridge

set_option autoImplicit false

/-!
# Axiom Audit for Infinite-Dimensional `Sp_{res}(ℋ)`, Rieffel Morita, & `𝒜₂` KMS Bridge
-/

namespace InfoGeometry.Modular.InfiniteSpResRieffelA2KMSBridgeAudit

open InfoGeometry.Modular.InfiniteSpResRieffelA2KMSBridge

#print axioms opImCLM_isSelfAdjoint
#print axioms inf_sesquilinear_congruence_opIm
#print axioms unilateralShift_adjoint
#print axioms inf_JUnitary_not_dual_on_l2
#print axioms spRes_mul_closed
#print axioms fredholmDet_kacPeterson_cocycle
#print axioms l1FredholmDet_multipliable
#print axioms l1FredholmDet_mul
#print axioms l1FredholmDet_ne_zero_iff
#print axioms gl2Z_denom_ne_zero
#print axioms k0Lattice_gl2Z_scale
#print axioms rieffel_bimodule_left_right_commute
#print axioms rieffel_left_noncommute_of_irrational
#print axioms hermiteReps_card_eq_sigma1
#print axioms a2Partition_summable_and_eq
#print axioms a2Partition_not_summable_of_le_two
#print axioms a2_finiteStage_kms_and_modular_duality
#print axioms a2_matrices_noncommute

end InfoGeometry.Modular.InfiniteSpResRieffelA2KMSBridgeAudit

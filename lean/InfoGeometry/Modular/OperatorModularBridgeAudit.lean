/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Modular.SiegelOperatorAutomorphyBridge
import InfoGeometry.Modular.OperatorCayleyLogitApollonianBKMBridge

set_option autoImplicit false

/-!
# Axiom Audit for Finite-Dimensional Operator Modular, Siegel, Cayley, Logit, Apollonian & BKM Bridges

This module audits every major declaration exported by:
* `InfoGeometry.Modular.SiegelOperatorAutomorphyBridge` (Features F1–F3)
* `InfoGeometry.Modular.OperatorCayleyLogitApollonianBKMBridge` (Features F4–F7)

Confirming only foundational Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorryAx`, zero `native_decide` (`Lean.ofReduceBool`/`Lean.trustCompiler`),
and zero custom axioms.

## Audited Finite-Dimensional Scope vs. Separated Closure Debt
* Audited declarations are finite-dimensional matrix / `FiniteOperatorAlgebra` theorems.
* Infinite-dimensional `Sp_res(H)`, Fredholm `det(I + L¹)`, Type-III Tomita–Takesaki,
  and analytic Siegel modular series remain explicitly separated outside this finite-dimensional scope.
-/

namespace InfoGeometry.Modular.OperatorModularBridgeAudit

open InfoGeometry.Modular.SiegelOperatorAutomorphyBridge
open InfoGeometry.Modular.OperatorCayleyLogitApollonianBKMBridge

-- SiegelOperatorAutomorphyBridge (F1–F3)
#print axioms opIm_isHermitian
#print axioms siegelIm_eq_hermitianPart
#print axioms posDef_map_ofReal_iff
#print axioms siegelUpperHalfSpace_opIm_posDef
#print axioms realSiegel_roundtrip_uhp
#print axioms uhp_roundtrip_realSiegel
#print axioms realSymplectic_fromBlocks_isJUnitary
#print axioms realSymplectic_fromBlocks_isDualJUnitary
#print axioms complex_jUnitary_not_realSymplectic_witness
#print axioms jUnitary_sesquilinear_commutator
#print axioms realSymplectic_transpose_symmetry_eq
#print axioms jUnitary_denom_isUnit
#print axioms opIm_posDef_isUnit
#print axioms opIm_fractionalLinear_congruence
#print axioms opIm_fractionalLinear_posDef
#print axioms fractionalLinear_isSymm
#print axioms siegel_transpose_differential_identity
#print axioms transpose_vs_conjTranspose_witness
#print axioms left_vs_right_siegel_quotient_ne_witness
#print axioms siegelJ_isUnit
#print axioms siegelJ_one
#print axioms siegelJ_mul
#print axioms siegelSmul_one
#print axioms siegelSmul_mul
#print axioms siegelDetRotorCocycle_ne_zero
#print axioms sl2RToSp2R_smul_uhpToSiegelOne
#print axioms sl2RToSp2R_modularS_smul_unitImaginary
#print axioms siegelAutomorphy_modularS
#print axioms siegelAutomorphy_matrixT
#print axioms sl2z_shadow_siegelOne
#print axioms psl2z_S_T_siegelOne
#print axioms opIm_posDef_add_I_isUnit
#print axioms opCayley_eq_left_inv_mul
#print axioms opCayley_congruence_positivity
#print axioms opCayley_disk_posDef
#print axioms opCayley_S_inversion_flip
#print axioms siegelS_one_eq
#print axioms siegelS_smul_val
#print axioms opCayley_siegelS_flip

-- OperatorCayleyLogitApollonianBKMBridge (F4–F7)
#print axioms P_block_idempotent
#print axioms invS_P_block_eq
#print axioms corner_peirce_identities
#print axioms upperCorner_nilpotent_cayley
#print axioms one_sub_genV_eq_fromBlocks
#print axioms fromBlocks_diag_posDef
#print axioms siegelDisk_peirce_one_sub_genV_posDef
#print axioms bergmanOp_upperCorner_eq
#print axioms operatorCrossRatio_block_eq
#print axioms skew_one_add_isUnit
#print axioms cayleyZorn_matrix_cayley_eq
#print axioms realCayley_logit_eq
#print axioms cross_operator_quotient_ne_witness
#print axioms aitchisonLogitMatrix_eq_componentAReal
#print axioms torusLift_logistic_eq_ofReal_componentAReal
#print axioms siegelS_aitchison_flip
#print axioms apollonius_shifted_dipole_mobius_eq
#print axioms souriauEntropyPotential_eq_neg_apollonius_eta
#print axioms maurerCartan_dlogL_vs_dlogR_noncomm_witness
#print axioms apollonius_dlogL_dlogR_cocycle_bridge
#print axioms isStrictlyPositive_matrixOp_of_posDef
#print axioms faithfulDensity_opIm_and_cayley
#print axioms kuboMoriPairing_unitary_congruence
#print axioms diracBKMMetricReadout_unitary_congruence
#print axioms apollonius_cartan_vs_noncomm_bkm_readout

end InfoGeometry.Modular.OperatorModularBridgeAudit

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.PolarizedThroatGradedPowerAndPrimonBridge

/-! Axiom audit for representative exported laws of the polarized throat owner. -/

open InfoGeometry.Canonical.PolarizedThroatBridge

#print axioms ringComm_sq_left_corner
#print axioms ringComm_sq_right_corner
#print axioms ringComm_sq_mixed_corners
#print axioms krein_conj_ringComm_pow
#print axioms aeval_ringComm_mem_subalgebra
#print axioms neg_ringComm_sq_state_nonneg
#print axioms fermionic_mul_signed_eq_doubled
#print axioms cayleyMap_unitCircle_iff_throat
#print axioms modularScattering_unitary_on_throat

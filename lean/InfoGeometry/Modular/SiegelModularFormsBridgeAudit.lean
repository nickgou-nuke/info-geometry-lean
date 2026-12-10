/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Modular.SiegelModularFormsBridge

set_option autoImplicit false

/-!
# Axiom Audit for Full `Sp_{2g}(ℤ)` Siegel Slash, Theta, & Eisenstein Bridge
-/

namespace InfoGeometry.Modular.SiegelModularFormsBridgeAudit

open InfoGeometry.Modular.SiegelModularFormsBridge

#print axioms sp2nZToSp2nR_injective
#print axioms siegelZ_S_smul
#print axioms siegelZ_T_smul
#print axioms siegelZ_Levi_smul
#print axioms sp4Z_generators_noncommute
#print axioms siegelSlash_one
#print axioms siegelSlash_mul
#print axioms siegelSlash_add
#print axioms siegelSlash_smul
#print axioms siegelSlash_mul_weights
#print axioms siegelSlashInvariant_mul
#print axioms siegelSlash_one_eq_uhp
#print axioms posDef_quad_lower_bound
#print axioms summable_siegelTheta
#print axioms siegelTheta_translation_even
#print axioms siegelTheta_levi_invariant
#print axioms siegelTheta_one_eq_jacobiTheta
#print axioms siegelTheta_one_S_inversion
#print axioms siegelTheta_diag_eq_prod
#print axioms siegelParabolic_det_sq_eq_one
#print axioms siegelParabolic_even_cocycle_eq_one
#print axioms siegelEisenstein_slash_invariant
#print axioms mathlib_eisenstein_uhp_slash_invariant

end InfoGeometry.Modular.SiegelModularFormsBridgeAudit

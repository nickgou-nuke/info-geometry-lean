/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.SuperGrassmannian.ParaKahlerBruhatHorizonBridge

/-!
# Axiom Audit: Para-Kähler Bruhat Horizon Continuation & Momentum Map

Verifies that every exported theorem in
`InfoGeometry.SuperGrassmannian.ParaKahlerBruhatHorizonBridge` depends strictly on
`{propext, Classical.choice, Quot.sound}` with zero `sorryAx`, zero `Lean.ofReduceBool`,
and zero custom axioms.
-/

set_option autoImplicit false

namespace InfoGeometry.SuperGrassmannian.ParaKahlerBruhatHorizonBridgeAudit

open InfoGeometry.SuperGrassmannian.ParaKahlerBruhatHorizonBridge

#print axioms twoStep_mul_assoc
#print axioms twoStep_inv_mul
#print axioms supertorsion2Form_skew
#print axioms hasDerivAt_leftTranslate_twoStep
#print axioms supertorsion2Form_ne_zero_witness
#print axioms bruhatFrame_gram_eq
#print axioms bruhatFrame_gram_plus_eq
#print axioms horizonReflection_isometry_of_neg
#print axioms horizonReflection_antiIsometry_of_pos
#print axioms horizonReflection_one_bruhatFrame_transition
#print axioms horizonReflection_gamma55_isometry
#print axioms schur_berezinian_eq
#print axioms hasDerivAt_bruhatChart_riccati
#print axioms homogeneous_lift_initial_velocity
#print axioms oscMode_linear_lift
#print axioms oscMode_horizon_zero
#print axioms oscMode_reflected_horizon_smooth
#print axioms oscMode_overlap_inversion
#print axioms hypMode_denom_pos
#print axioms hypMode_linear_lift
#print axioms nullMode_linear_lift
#print axioms gramProjector_idem
#print axioms gramProjector_right_gauge_inv
#print axioms momentumPairing_isometry_equivariant
#print axioms exp_preserves_metric_of_skew
#print axioms momentumPairing_conserved_along_flow
#print axioms jacobiCompact_ode
#print axioms jacobiCompact_bound
#print axioms jacobiHyperbolic_ode
#print axioms jacobiHyperbolic_lyapunov_lower
#print axioms jacobiHyperbolic_lyapunov_upper
#print axioms jacobiNull_ode

end InfoGeometry.SuperGrassmannian.ParaKahlerBruhatHorizonBridgeAudit

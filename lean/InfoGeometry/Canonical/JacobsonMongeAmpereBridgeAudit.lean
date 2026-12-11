/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.JacobsonMongeAmpereBridge

/-!
# Axiom Audit: Jacobson Null-Cone Gravity, Induced Newton Constant & Monge–Ampère

Verifies that every exported theorem in
`InfoGeometry.Canonical.JacobsonMongeAmpereBridge` depends strictly on
`{propext, Classical.choice, Quot.sound}` with zero `sorryAx`, zero `Lean.ofReduceBool`,
and zero custom axioms.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.JacobsonMongeAmpereBridgeAudit

open InfoGeometry.Canonical.JacobsonMongeAmpereBridge

#print axioms jacobson_null_cone_proportionality
#print axioms jacobson_null_cone_unique_scalar
#print axioms jacobson_einstein_algebra_recovery
#print axioms boost_rotation_noncommute
#print axioms n2_quartic_cancel_and_area_pos
#print axioms n2_induced_newton_constant
#print axioms hasDerivAt_paraKahler_mongeAmpere
#print axioms scalarProduct_bruhatFrame_transition
#print axioms paraKahler_bruhat_inversion_gauge_and_mongeAmpere
#print axioms superdimension_ricci_flat_iff
#print axioms madelung_bohm_vs_fisher_identity

end InfoGeometry.Canonical.JacobsonMongeAmpereBridgeAudit

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SplitOctonionCliffordTrialityBridge

/-! Axiom audit for the split-octonion Clifford/triality bridge. -/

set_option autoImplicit false

namespace InfoGeometry.Canonical.SplitOctonionCliffordTrialityBridgeAudit

open InfoGeometry.Canonical.SplitOctonionCliffordTrialityBridge

#print axioms canonicalAxisCycle
#print axioms canonicalAxisCycle_order_three
#print axioms canonicalAxisCycle_zMul
#print axioms canonicalAxisCycle_trace
#print axioms canonicalAxisCycle_det
#print axioms canonicalToCore_axisCycle
#print axioms coreToCanonicalReal_integralAxisCycle
#print axioms imaginaryAxisCycle
#print axioms leftCliffordAxisIsometry
#print axioms leftCliffordAxisCycle
#print axioms leftCliffordAxisCycle_order_three
#print axioms splitOctonionLeftCliffordRepresentation_axis_covariant
#print axioms imaginaryLeftMul_eq_leftRegularRepresentation
#print axioms diracGammaLinear_imaginary_eq_leftMul
#print axioms bivectorTrialityTriple_axis_covariant
#print axioms trialityCarrierAxisCycle_comm_cycle
#print axioms splitOctonionTriality_diagonal_integralAxisCycle

end InfoGeometry.Canonical.SplitOctonionCliffordTrialityBridgeAudit

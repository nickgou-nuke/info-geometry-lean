/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.KhesinMisiolekModinInformationGeometryBridge

set_option autoImplicit false

/-!
# Axiom audit for the finite KMM divergence variation results

These kernel reports expose the transitive foundational axioms used by the
actual affine-path derivative theorem and the finite strict-definiteness result.
-/

open InfoGeometry.Canonical.KhesinMisiolekModinBridge

#print axioms kmmAlphaDiv_affinePath_hasDerivAt
#print axioms kmmAlphaDiv_affinePath_firstVariation_fisherRao
#print axioms kmmAlphaDiv_affinePath_firstVariation_deriv_fisherRao
#print axioms kmmAlphaDiv_affinePath_secondDeriv_fisherRao
#print axioms kmmAlphaDiv_eq_zero_iff
#print axioms kmmAlphaDiv_dilated_probability
#print axioms kmmAlphaDiv_dilated_probability_neg

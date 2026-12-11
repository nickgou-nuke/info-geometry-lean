/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.OzakiIICRTExactness
import InfoGeometry.Canonical.OzakiIIGaussComplexCRT
set_option autoImplicit false

/-! Axiom audit for exact CRT recovery and the integer Gauss 3-product bridge. -/

#print axioms InfoGeometry.Canonical.OzakiIICRTExactness.int8_dot_product_residue_congruent
#print axioms InfoGeometry.Canonical.OzakiIICRTExactness.mantissa53_dot_product_abs_le_two_pow_112
#print axioms InfoGeometry.Canonical.OzakiIICRTExactness.ozaki_ii_garner_exact_recovery
#print axioms InfoGeometry.Canonical.OzakiIICRTExactness.ozaki_ii_garner_exact_recovery_of_residue_congruence
#print axioms InfoGeometry.Canonical.OzakiIICRTExactness.gb10Moduli15_exact_fmd_recovery
#print axioms InfoGeometry.Canonical.OzakiIIGaussComplexCRT.gauss_three_mul_real_modEq
#print axioms InfoGeometry.Canonical.OzakiIIGaussComplexCRT.gauss_three_mul_imag_modEq
#print axioms InfoGeometry.Canonical.OzakiIIGaussComplexCRT.gb10Moduli16_exact_complex_gauss_recovery

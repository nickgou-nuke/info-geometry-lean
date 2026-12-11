/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.OzakiISliceExactness
set_option autoImplicit false

/-! Axiom audit for slice exactness and gb10Moduli16 CRT bounds. -/

#print axioms InfoGeometry.Canonical.OzakiISliceExactness.ozaki1_dot_product_bound
#print axioms InfoGeometry.Canonical.OzakiISliceExactness.ozaki1_int8_sym127_no_overflow
#print axioms InfoGeometry.Canonical.OzakiISliceExactness.ozaki1_int8_sym128_no_overflow
#print axioms InfoGeometry.Canonical.OzakiISliceExactness.ozaki1_largeK_2048_no_overflow
#print axioms InfoGeometry.Canonical.OzakiISliceExactness.ozaki1_bitwidth_exact_accumulation
#print axioms InfoGeometry.Canonical.OzakiISliceExactness.ozaki1_fp32_k64_9bit_exact
#print axioms InfoGeometry.Canonical.OzakiISliceExactness.ozaki1_int32_k2048_7bit_exact
#print axioms InfoGeometry.Canonical.OzakiISliceExactness.ozaki1_int32_k65536_7bit_lt_two_pow_31
#print axioms InfoGeometry.Canonical.OzakiISliceExactness.ozaki1_slice_dot_product_exact
#print axioms InfoGeometry.Canonical.OzakiISliceExactness.gb10Moduli16_pos
#print axioms InfoGeometry.Canonical.OzakiISliceExactness.gb10Moduli16_pairwise_coprime
#print axioms InfoGeometry.Canonical.OzakiISliceExactness.gb10Moduli16_prod_gt_two_pow_125
#print axioms InfoGeometry.Canonical.OzakiISliceExactness.gb10Moduli16_prod_lt_two_pow_128
#print axioms InfoGeometry.Canonical.OzakiISliceExactness.gb10Moduli16_exact_largeK_recovery
#print axioms InfoGeometry.Canonical.OzakiISliceExactness.ozaki2_fewer_gemms_than_ozaki1
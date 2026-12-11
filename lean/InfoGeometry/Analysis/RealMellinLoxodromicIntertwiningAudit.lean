/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Analysis.RealMellinLoxodromicIntertwining

set_option autoImplicit false

/-!
# Axiom audit for `InfoGeometry.Analysis.RealMellinLoxodromicIntertwining`
-/

namespace InfoGeometry.Analysis.RealMellinLoxodromicIntertwiningAudit

open InfoGeometry.Analysis.RealMellinLoxodromicIntertwining

#print axioms mellinCos_eq_integral_exp
#print axioms mellinSin_eq_integral_exp
#print axioms mellinVec_dilation
#print axioms J2_sq
#print axioms J2_noncomm_witness
#print axioms exp_loxodromic2
#print axioms discreteScaleInvariant_iff
#print axioms dyadic_mantissa_decomp
#print axioms diamondCoord_neg_R
#print axioms diamondCoord_zero
#print axioms diamondCoord_tendsto_top
#print axioms diamondCoord_diamondFlow
#print axioms log_diamondCoord_diamondFlow
#print axioms diamondFlow_zero
#print axioms diamondFlow_mem
#print axioms diamondFlow_add
#print axioms hasDerivAt_diamondFlow_t
#print axioms hasDerivAt_diamondFlow_r
#print axioms diamondFlow_expand_peak_contract

end InfoGeometry.Analysis.RealMellinLoxodromicIntertwiningAudit

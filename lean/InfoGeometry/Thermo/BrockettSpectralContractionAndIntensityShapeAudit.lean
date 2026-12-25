/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Thermo.BrockettSpectralContractionAndIntensityShape

set_option autoImplicit false

/-!
# Axiom audit for `InfoGeometry.Thermo.BrockettSpectralContractionAndIntensityShape`
-/

namespace InfoGeometry.Thermo.BrockettSpectralContractionAndIntensityShapeAudit

open InfoGeometry.Thermo.BrockettSpectralContractionAndIntensityShape

#print axioms effectiveSkew_skew
#print axioms brockettRHS_eq_comm_effectiveSkew
#print axioms trace_pow_deriv_eq_zero_along_brockett
#print axioms trace_doubleBracket_mul_eq_frobSq
#print axioms alignment_hasDerivAt_along_brockett
#print axioms dampedBrockettRHS_eq_scaled_brockettRHS
#print axioms damped_alignment_hasDerivAt
#print axioms damped_alignment_deriv_nonpos
#print axioms trace_pow_deriv_eq_zero_along_damped_brockett
#print axioms periodic_brockett_forces_comm_zero
#print axioms purity_excess_decay_along_contraction
#print axioms countCone_intensity_shape_fisher_split
#print axioms dlogMatrix_integrableOn
#print axioms dlogMatrix_self
#print axioms dlogMatrix_scale
#print axioms bkmMetric_symm
#print axioms bkmMetric_intensity_shape_split

end InfoGeometry.Thermo.BrockettSpectralContractionAndIntensityShapeAudit

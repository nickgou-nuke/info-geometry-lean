/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Thermo.DirectedMatrixGibbsEncoding

set_option autoImplicit false

/-!
# Axiom audit for `InfoGeometry.Thermo.DirectedMatrixGibbsEncoding`
-/

namespace InfoGeometry.Thermo.DirectedMatrixGibbsEncodingAudit

open InfoGeometry.Thermo.DirectedMatrixGibbsEncoding

#print axioms blockGramEps_quadForm
#print axioms blockGramEps_posDef
#print axioms blockGramEps_trace
#print axioms normalizedEncoding_trace
#print axioms normalizedEncoding_posDef
#print axioms decode_normalizedEncoding
#print axioms normalizedEncoding_injective
#print axioms blockGramEps_orthogonal_equivariant
#print axioms normalizedEncoding_orthogonal_equivariant
#print axioms exp_gibbsLogCoordinate
#print axioms density_gibbsLogCoordinate
#print axioms density_add_scalar_one
#print axioms entropy_add_scalar_one
#print axioms directedThreeCycle_gram_indistinguishable
#print axioms directedThreeCycle_noncomm_witness
#print axioms normalizedEncoding_separates_directedThreeCycle
#print axioms two_sided_diagonal_crossRatio_invariant

end InfoGeometry.Thermo.DirectedMatrixGibbsEncodingAudit

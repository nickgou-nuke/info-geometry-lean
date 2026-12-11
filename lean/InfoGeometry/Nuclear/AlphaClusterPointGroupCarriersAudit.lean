/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.AlphaClusterPointGroupCarriers

set_option autoImplicit false

/-!
# Axiom audit for the α-cluster point-group carriers (Bijker, arXiv:1606.01306)
-/

namespace InfoGeometry.Nuclear.AlphaClusterPointGroupCarriersAudit

open InfoGeometry.Nuclear.AlphaClusterPointGroupCarriers

#print axioms chebA_two_cos
#print axioms rotChar_two_cos_mul_sin
#print axioms special_two_cos
#print axioms rotChar_map
#print axioms td_mul_mem
#print axioms td_inv_mem
#print axioms td_orthogonal
#print axioms td_preserves_tetra
#print axioms oh_preservesTetra_iff
#print axioms td_faithful_on_vertices
#print axioms td_classes
#print axioms td_charSum
#print axioms td_charSum_add_twelve
#print axioms td_band_plus
#print axioms td_band_minus
#print axioms d3h_mul_mem
#print axioms d3h_inv_mem
#print axioms d3h_gram_invariant
#print axioms d3h_preserves_tri
#print axioms d3h_kernel_on_vertices
#print axioms d3h_noncommutative
#print axioms d3h_classes
#print axioms d3h_charSum
#print axioms d3h_charSum_add_six
#print axioms d3h_band_plus
#print axioms d3h_band_minus
#print axioms d3h_real_orthogonal
#print axioms trace_hexConj
#print axioms d3h_real_noncommutative

end InfoGeometry.Nuclear.AlphaClusterPointGroupCarriersAudit

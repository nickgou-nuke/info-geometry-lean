/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.UnboundedCayleyTransform

set_option autoImplicit false

/-!
# Axiom audit for the unbounded Cayley transform
-/

namespace InfoGeometry.OperatorAlgebra.UnboundedCayleyTransformAudit

open InfoGeometry.OperatorAlgebra.UnboundedCayleyTransform

#print axioms norm_plusI_sq
#print axioms norm_minusI_sq
#print axioms plusI_injective
#print axioms minusI_injective
#print axioms cayley_apply
#print axioms cayley_norm_eq
#print axioms range_cayley
#print axioms cayley_recover
#print axioms one_sub_cayley_injective
#print axioms orthogonal_range_plusI_iff
#print axioms orthogonal_range_minusI_iff
#print axioms deficiency_trivial_of_isSelfAdjoint
#print axioms isClosed_range_plusI
#print axioms isClosed_range_minusI
#print axioms range_plusI_eq_top_of_isSelfAdjoint
#print axioms range_minusI_eq_top_of_isSelfAdjoint
#print axioms isSelfAdjoint_iff_cayley_unitary
#print axioms cayley_scalarOp
#print axioms cayley_scalarOp_domain_eq_top

end InfoGeometry.OperatorAlgebra.UnboundedCayleyTransformAudit

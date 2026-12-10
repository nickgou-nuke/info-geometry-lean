/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.OperatorialKillingAutomorphism

set_option autoImplicit false

/-!
# Axiom audit for algebraic centralizer transport

This audit is limited to the inverse-pullback transport of the repository's
algebraic state centralizer. It does not certify a von Neumann algebra,
normality/faithfulness, a modular automorphism group, or the Marrakchi--Vaes
classification theorem.
-/

#print axioms InfoGeometry.OperatorAlgebra.mem_stateCentralizer_pullbackAutFunctional_iff
#print axioms InfoGeometry.OperatorAlgebra.stateCentralizer_is_scalar_iff_pullbackAutFunctional
#print axioms InfoGeometry.OperatorAlgebra.no_pullbackAutFunctional_orbit_of_centralizer_scalar_mismatch

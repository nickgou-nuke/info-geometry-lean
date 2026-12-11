/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Modular.VectorOperatorModularFormsBridge

set_option autoImplicit false

/-!
# Axiom Audit for Vector- & Operator-Valued Modular Forms (`SL(2, ℤ)` & `Mp(2, ℤ)`)
-/

namespace InfoGeometry.Modular.VectorOperatorModularFormsBridgeAudit

open InfoGeometry.Modular.VectorOperatorModularFormsBridge

#print axioms vvmfSlash_one
#print axioms vvmfSlash_mul
#print axioms opModularLeftSlash_one
#print axioms opModularLeftSlash_mul
#print axioms opModularAdSlash_one
#print axioms opModularAdSlash_mul
#print axioms opModularAdSlash_mul_weights
#print axioms vvmfSlash_invariant_of_S_T
#print axioms opModularAdSlash_invariant_of_S_T
#print axioms operatorValuedAdSlashInvariant_mul
#print axioms sl2ZStd_S_T_noncommute
#print axioms intGen_S_T_noncommute
#print axioms periodVectorForm_slash_invariant
#print axioms adjointOperatorForm_trace_zero
#print axioms adjointOperatorForm_slash_invariant
#print axioms Mp2Z.phi_ne_zero
#print axioms Mp2Z.negOne_ne_one
#print axioms Mp2Z.negOne_sq
#print axioms Mp2Z.negOne_central
#print axioms Mp2Z.ker_proj_eq
#print axioms Mp2Z.genS_pow_four_eq_negOne
#print axioms Mp2Z.genS_pow_eight_eq_one
#print axioms Mp2Z.mp2ZSlash_one
#print axioms Mp2Z.mp2ZSlash_mul

end InfoGeometry.Modular.VectorOperatorModularFormsBridgeAudit

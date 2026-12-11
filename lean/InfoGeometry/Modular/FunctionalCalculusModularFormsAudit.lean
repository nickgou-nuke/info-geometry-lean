/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Modular.FunctionalCalculusModularForms

set_option autoImplicit false

/-!
# Axiom Audit for Functional-Calculus Modular Forms
-/

namespace InfoGeometry.Modular.FunctionalCalculusModularFormsAudit

open InfoGeometry.Modular.FunctionalCalculusModularForms

#print axioms opIm_posDef_of_uniformlyDissipative
#print axioms euclidSq_nonneg
#print axioms euclidSq_eq_dot_re
#print axioms dissipative_exp_l2_decay
#print axioms dissipative_exp_entry_norm_le
#print axioms dissipative_exp_opNorm_le
#print axioms summable_poly_exp_decay
#print axioms summable_opQSeries
#print axioms continuousOn_opQSeries
#print axioms hasDerivAt_scalarQSeries
#print axioms sl2MatrixDenom_isUnit
#print axioms sl2MatrixAct_opIm_posDef
#print axioms sl2MatrixAct_comm_quotient
#print axioms sl2MatrixAct_mul
#print axioms opQSeries_conj
#print axioms opQSeries_diagonal
#print axioms opQSeries_sl2MatrixAct_of_diag
#print axioms exp_smul_jordan2
#print axioms opQSeries_jordan2
#print axioms opQSeries_sl2MatrixAct_jordan2
#print axioms dissipative_matrices_noncommute
#print axioms dissipativeZ1_isUniformlyDissipative

end InfoGeometry.Modular.FunctionalCalculusModularFormsAudit

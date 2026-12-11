/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.OperatorAlgebra.OperatorMobiusAction
set_option autoImplicit false

/-! # Axiom audit for the operator-valued Möbius action. -/

#print axioms InfoGeometry.OperatorAlgebra.derivationFlow_operatorMobiusAction
#print axioms InfoGeometry.OperatorAlgebra.operatorMobiusAction_unit_inverse_left
#print axioms InfoGeometry.OperatorAlgebra.operatorMobiusAction_unit_inverse_right

/- The imported owner has no `derivSqPhi` or `operatorOddsMatrix` declarations;
this audit is limited to the flow and unit-action results that it defines. -/

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Categorical.AgentOperad

set_option autoImplicit false

/-! Kernel axiom audit for operation substitution and finite-slot operad laws. -/

#print axioms InfoGeometry.Categorical.AgentOperad.rename_id
#print axioms InfoGeometry.Categorical.AgentOperad.rename_comp
#print axioms InfoGeometry.Categorical.AgentOperad.substitute_input_unit
#print axioms InfoGeometry.Categorical.AgentOperad.substitute_assoc
#print axioms InfoGeometry.Categorical.AgentOperad.rename_substitute
#print axioms InfoGeometry.Categorical.AgentOperad.substitute_rename
#print axioms InfoGeometry.Categorical.AgentOperad.evaluate_substitute
#print axioms InfoGeometry.Categorical.AgentOperad.graftTree_unit_left
#print axioms InfoGeometry.Categorical.AgentOperad.graftTree_unit_right
#print axioms InfoGeometry.Categorical.AgentOperad.graftTree_assoc
#print axioms InfoGeometry.Categorical.AgentOperad.renameSlots_graftTree
#print axioms InfoGeometry.Categorical.AgentOperad.graft_unit_outer
#print axioms InfoGeometry.Categorical.AgentOperad.graft_unit_inner
#print axioms InfoGeometry.Categorical.AgentOperad.graft_assoc
#print axioms InfoGeometry.Categorical.AgentOperad.graft_congr
#print axioms InfoGeometry.Categorical.AgentOperad.finiteGraft
#print axioms InfoGeometry.Categorical.AgentOperad.graftSlotsEquiv
#print axioms InfoGeometry.Categorical.AgentOperad.transportInnerEquiv
#print axioms InfoGeometry.Categorical.AgentOperad.transportInnerEquiv_apply
#print axioms InfoGeometry.Categorical.AgentOperad.transportSlots_graft
#print axioms InfoGeometry.Categorical.AgentOperad.transportSlots_refl
#print axioms InfoGeometry.Categorical.AgentOperad.transportSlots_trans
#print axioms InfoGeometry.Categorical.AgentOperad.finArityGraft_slots_card
#print axioms InfoGeometry.Categorical.AgentOperad.finSigmaSlotsEquiv
#print axioms InfoGeometry.Categorical.AgentOperad.finSigmaSlotsEquiv_apply
#print axioms InfoGeometry.Categorical.AgentOperad.finSigmaSlotsEquiv_one
#print axioms InfoGeometry.Categorical.AgentOperad.permuteFinArity_refl
#print axioms InfoGeometry.Categorical.AgentOperad.permuteFinArity_trans
#print axioms InfoGeometry.Categorical.AgentOperad.finArityGraft_unit_outer
#print axioms InfoGeometry.Categorical.AgentOperad.finArityGraft_unit_inner
#print axioms InfoGeometry.Categorical.AgentOperad.finArityGraft_assoc
#print axioms InfoGeometry.Categorical.AgentOperad.finArityGraft_equivariant
#print axioms InfoGeometry.Categorical.AgentOperad.finArityGraftSlotsEquiv
#print axioms InfoGeometry.Categorical.AgentOperad.finArityGraftNumbered
#print axioms InfoGeometry.Categorical.AgentOperad.finArityGraftNumbered_equivariant
#print axioms InfoGeometry.Categorical.AgentOperad.sigmaAssocEquiv
#print axioms InfoGeometry.Categorical.AgentOperad.unitSigmaEquiv
#print axioms InfoGeometry.Categorical.AgentOperad.sigmaUnitEquiv
#print axioms InfoGeometry.Categorical.AgentOperad.endomorphismOperad

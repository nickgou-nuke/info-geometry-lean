/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib
import InfoGeometry.Canonical.AnyonicStabilizerCodeDistance
set_option autoImplicit false

/-! Axiom audit for the currently proved one-way implication: commuting with a
unitary stabilizer implies conjugation invariance. The converse fixed-point
characterization is not asserted by the owner theorem. -/

#print axioms AnyonicStabilizer.AnyonStabilizerGenerator.anyon_stabilizer_unitary
#print axioms AnyonicStabilizer.AnyonStabilizerGenerator.LogicalOperator.logical_operator_commute
#print axioms AnyonicStabilizer.AnyonStabilizerGenerator.LogicalOperator.logical_operator_conjugation_invariant
#print axioms AnyonicStabilizer.AnyonStabilizerGenerator.LogicalOperator.logical_operator_trace_protected

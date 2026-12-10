/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
/- Copyright (c) 2026 InfoGeometry Authors. All rights reserved. -/
import InfoGeometry.Arithmetic.GrandUnifiedRosettaStoneArithmeticGeometryCapstone
set_option autoImplicit false

/-!
# Axiom audit for the constructive Galois action laws

The rational action is represented by additive homomorphisms, so preservation
of zero and addition is derived from the homomorphism API. This companion
records the axiom dependencies of those derived laws.
-/

#print axioms InfoGeometry.Arithmetic.GrandUnifiedRosettaStone.GaloisGroupAction.act_zero
#print axioms InfoGeometry.Arithmetic.GrandUnifiedRosettaStone.GaloisGroupAction.act_add

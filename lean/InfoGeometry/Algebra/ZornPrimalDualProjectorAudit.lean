/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Algebra.ZornPrimalDual
set_option autoImplicit false

/-! Kernel-axiom audit for the existing primal/dual multiplication and
left-operator square identities. These are scalar-square laws; this audit
does not claim the specialized zero/idempotent corollaries as named results. -/

#print axioms InfoGeometry.Algebra.ZornPrimalDual.primal_square
#print axioms InfoGeometry.Algebra.ZornPrimalDual.dual_square
#print axioms InfoGeometry.Algebra.ZornPrimalDual.primal_operator_square
#print axioms InfoGeometry.Algebra.ZornPrimalDual.dual_operator_square
#print axioms InfoGeometry.Algebra.ZornPrimalDual.mixed_operator_anticommutator

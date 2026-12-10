/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
/- SPDX-License-Identifier: Apache-2.0 -/

import InfoGeometry.Automorphic.SiegelJacobiStandardLFunction

/-!
# Automorphy-factor cocycle from a Siegel--Jacobi form

The form packet stores an action law. At points where the form does not vanish,
that law forces its scalar automorphy factor to satisfy the group-action
cocycle identity. This is the scalar automorphic lane; it does not assert an
operator-valued modular-form structure or a transformation law on an operator
upper-half-space.
-/

set_option autoImplicit false

namespace InfoGeometry.Automorphic.SiegelJacobi

variable {D : SiegelJacobiDatum} (F : SiegelJacobiFormPacket D)

/-- At any nonzero value of the form, its automorphy factor satisfies the
cocycle law for the supplied group action. -/
theorem automorphyFactor_cocycle
    (g h : D.JacobiGroupData) (z : D.SiegelJacobiDomain)
    (hz : F.form z ≠ 0) :
    F.automorphyFactor (g * h) z =
      F.automorphyFactor g (h • z) * F.automorphyFactor h z := by
  have hgh := F.automorphyLaw (g * h) z
  have hgh' : F.form (g • (h • z)) =
      F.automorphyFactor (g * h) z * F.form z := by
    simpa only [mul_smul] using hgh
  rw [F.automorphyLaw g (h • z), F.automorphyLaw h z] at hgh'
  have hfactor :
      (F.automorphyFactor g (h • z) * F.automorphyFactor h z) * F.form z =
        F.automorphyFactor (g * h) z * F.form z := by
    simpa only [mul_assoc] using hgh'
  exact (mul_right_cancel₀ hz hfactor).symm

end InfoGeometry.Automorphic.SiegelJacobi

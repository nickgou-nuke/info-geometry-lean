/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
set_option autoImplicit false

/-!
# Affine Reflection Fixed Locus

This module proves the fixed points of the explicitly defined affine map
`(x, y) ↦ (1 - x, y)` on `ℝ × ℝ`. It makes no claim about antiunitary
operators, thermodynamic equilibrium, Dirac operators, colimits, or zeta zeros.
-/

namespace InfoGeometry.Canonical.AffineReflectionFixedLocus

/-- Affine reflection on `ℝ × ℝ` that sends `(x, y)` to `(1 - x, y)`. -/
def affineReflection (v : ℝ × ℝ) : ℝ × ℝ :=
  (1 - v.1, v.2)

/--
The affine reflection fixes exactly those pairs whose first coordinate is `1 / 2`.
-/
theorem fixed_locus (v : ℝ × ℝ) : affineReflection v = v ↔ v.1 = 1 / 2 := by
  unfold affineReflection
  constructor
  · intro h
    have h1 : 1 - v.1 = v.1 := (Prod.mk.inj h).1
    linarith
  · intro h
    ext
    · linarith
    · rfl

end InfoGeometry.Canonical.AffineReflectionFixedLocus

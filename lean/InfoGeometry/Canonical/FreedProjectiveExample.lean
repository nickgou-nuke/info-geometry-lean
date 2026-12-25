/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.FreedProjectiveDescent
import Mathlib.Data.ZMod.Basic

/-!
# An explicit finite obstruction to rephasing

The multiplier on the Klein four group is the multiplicative notation for
the bilinear pairing `(x₁,x₂),(y₁,y₂) ↦ x₁ y₂` over `ZMod 2`.
Its cocycle law holds, and its asymmetry rules out a trivializing cochain.
-/

namespace InfoGeometry.Canonical.FreedProjectiveExample

open FreedProjectiveDescent

abbrev Base := Multiplicative (ZMod 2 × ZMod 2)
abbrev Phase := Multiplicative (ZMod 2)

def factor (a b : Base) : Phase :=
  Multiplicative.ofAdd (a.toAdd.1 * b.toAdd.2)

@[simp] theorem factor_one_left (a : Base) : factor 1 a = 1 := by
  change Multiplicative.ofAdd (0 * a.toAdd.2 : ZMod 2) = 1
  simp

@[simp] theorem factor_one_right (a : Base) : factor a 1 = 1 := by
  change Multiplicative.ofAdd (a.toAdd.1 * 0 : ZMod 2) = 1
  simp

theorem factor_cocycle (a b c : Base) :
    factor a b * factor (a * b) c = factor b c * factor a (b * c) := by
  change a.toAdd.1 * b.toAdd.2 +
      (a.toAdd.1 + b.toAdd.1) * c.toAdd.2 =
    b.toAdd.1 * c.toAdd.2 + a.toAdd.1 * (b.toAdd.2 + c.toAdd.2)
  ring

def first : Base := Multiplicative.ofAdd (1, 0)
def second : Base := Multiplicative.ofAdd (0, 1)

theorem factor_asymmetric : factor first second ≠ factor second first := by
  decide

theorem factor_not_trivializable :
    ¬ ∃ f : Base → Phase, ∀ a b, f (a * b) * factor a b = f a * f b := by
  exact no_trivialization_of_asymmetric factor first second (mul_comm _ _)
    factor_asymmetric

end InfoGeometry.Canonical.FreedProjectiveExample

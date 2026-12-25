/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.TwistedK.CliffordLines
import InfoGeometry.TwistedK.Parity

/-!
# A projective parity action
The odd negative operator squares to -1. Its choice as a lift of the
nontrivial element of Z/2 produces the sign multiplier.
-/
namespace InfoGeometry.TwistedK

def projectivePlaneLift (p : ZMod 2) : PlaneEnd :=
  if p = 0 then 1 else oddNegative

theorem projectivePlaneLift_mul (p q : ZMod 2) :
    projectivePlaneLift p * projectivePlaneLift q =
      (koszulSign p q : ℝ) • projectivePlaneLift (p + q) := by
  have cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases cases p with hp | hp <;> rcases cases q with hq | hq <;>
    subst p <;> subst q <;>
    simp [projectivePlaneLift, koszulSign, h11, h10, oddNegative_sq]

end InfoGeometry.TwistedK

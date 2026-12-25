/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Koszul signs
The parity sign in Freed's equation (1.5), on homogeneous degrees.
This is the sign law, rather than a construction of super vector spaces.
-/
namespace InfoGeometry.TwistedK

def koszulSign (p q : ZMod 2) : ℤ := if p * q = 0 then 1 else -1

theorem koszulSign_zero_left (p : ZMod 2) : koszulSign 0 p = 1 := by
  simp [koszulSign]

theorem koszulSign_symm (p q : ZMod 2) : koszulSign p q = koszulSign q p := by
  simp [koszulSign, mul_comm]

theorem koszulSign_add_left (p q r : ZMod 2) :
    koszulSign (p + q) r = koszulSign p r * koszulSign q r := by
  revert p q r
  decide

theorem koszulSign_add_right (p q r : ZMod 2) :
    koszulSign p (q + r) = koszulSign p q * koszulSign p r := by
  rw [koszulSign_symm p (q + r), koszulSign_add_left,
    koszulSign_symm q p, koszulSign_symm r p]

theorem koszulSign_sq (p q : ZMod 2) : koszulSign p q * koszulSign p q = 1 := by
  revert p q
  decide

end InfoGeometry.TwistedK

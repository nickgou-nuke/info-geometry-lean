/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.TwistedK.Parity

/-!
# Sign characters
An algebraic model for sign holonomy associated to a parity character.
No topological realization of a double cover is assumed.
-/
namespace InfoGeometry.TwistedK

def signUnit (p : ZMod 2) : ℤˣ := if p = 0 then 1 else -1

theorem signUnit_add (p q : ZMod 2) : signUnit (p + q) = signUnit p * signUnit q := by
  revert p q
  decide

theorem signUnit_sq (p : ZMod 2) : signUnit p * signUnit p = 1 := by
  revert p
  decide

theorem signUnit_koszul (p q : ZMod 2) :
    ((signUnit (p * q) : ℤˣ) : ℤ) = koszulSign p q := by
  revert p q
  decide

def paritySign : Multiplicative (ZMod 2) →* ℤˣ where
  toFun p := signUnit p.toAdd
  map_one' := by decide
  map_mul' p q := signUnit_add p.toAdd q.toAdd

variable {G : Type*} [Group G]

def signHolonomy (w : G →* Multiplicative (ZMod 2)) : G →* ℤˣ :=
  paritySign.comp w

theorem signHolonomy_sq (w : G →* Multiplicative (ZMod 2)) :
    signHolonomy w * signHolonomy w = 1 := by
  ext g
  exact congrArg (fun u : ℤˣ => (u : ℤ)) (signUnit_sq (w g).toAdd)

/-- Two copies of the same sign holonomy cancel pointwise. -/
theorem signHolonomy_cancel (w : G →* Multiplicative (ZMod 2)) (g : G) :
    signHolonomy w g * signHolonomy w g = 1 := by
  exact DFunLike.congr_fun (signHolonomy_sq w) g

end InfoGeometry.TwistedK

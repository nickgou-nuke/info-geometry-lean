/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.TwistedK.CentralExtension

/-!
# The extension cocycle
The section of reduction mod 2 has a nonzero carry. This is a finite
cochain model of the extension in (1.10), independent of a space or bundle.
-/
namespace InfoGeometry.TwistedK

def carry (p q : ZMod 2) : ZMod 2 := if p = 1 ∧ q = 1 then 1 else 0

def kernelBit (p : ZMod 2) : ZMod 4 := if p = 0 then 0 else 2

theorem carry_normalized (p : ZMod 2) : carry 0 p = 0 ∧ carry p 0 = 0 := by
  revert p
  decide

theorem carry_cocycle (p q r : ZMod 2) :
    carry p q + carry (p + q) r = carry q r + carry p (q + r) := by
  revert p q r
  decide

theorem lift_add_carry (p q : ZMod 2) :
    bitLift p + bitLift q = bitLift (p + q) + kernelBit (carry p q) := by
  revert p q
  decide

/-- The carry is not the coboundary of a normalized 1-cochain. -/
theorem carry_not_coboundary :
    ¬ ∃ b : ZMod 2 → ZMod 2, b 0 = 0 ∧
      ∀ p q, b p + b q - b (p + q) = carry p q := by
  rintro ⟨b, hb, h⟩
  have he := h 1 1
  have hzero : (1 : ZMod 2) + 1 = 0 := by decide
  rw [hzero, hb] at he
  have hd : ∀ x : ZMod 2, x + x - 0 = 0 := by decide
  rw [hd] at he
  have hc : carry 1 1 = 1 := by decide
  rw [hc] at he
  exact zero_ne_one he

end InfoGeometry.TwistedK

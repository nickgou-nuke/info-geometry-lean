/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The nonsplit cyclic double extension
A finite algebraic model of (1.10)–(1.13). The projection is reduction
modulo two. Its failure to admit an additive section is proved below.
-/
namespace InfoGeometry.TwistedK

def parityProjection : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide) _

def bitLift (p : ZMod 2) : ZMod 4 := if p = 0 then 0 else 1

theorem parityProjection_surjective : Function.Surjective parityProjection := by
  intro p
  refine ⟨bitLift p, ?_⟩
  revert p
  decide

theorem bitLift_defect (p q : ZMod 2) :
    bitLift p + bitLift q - bitLift (p + q) =
      if p = 1 ∧ q = 1 then 2 else 0 := by
  revert p q
  decide

theorem parityProjection_two : parityProjection 2 = 0 := by decide

theorem parityProjection_kernel (x : ZMod 4) :
    parityProjection x = 0 ↔ x = 0 ∨ x = 2 := by
  revert x
  decide

theorem parityProjection_no_additive_section :
    ¬ ∃ s : ZMod 2 →+ ZMod 4, Function.RightInverse s parityProjection := by
  rintro ⟨s, hs⟩
  have hdouble : s 1 + s 1 = 0 := by
    rw [← map_add]
    have h : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h, map_zero]
  have hfinite : ∀ x : ZMod 4, x + x = 0 → parityProjection x = 0 := by decide
  have hz := hfinite (s 1) hdouble
  have ho : parityProjection (s 1) = 1 := hs 1
  rw [ho] at hz
  exact one_ne_zero hz

end InfoGeometry.TwistedK

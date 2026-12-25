/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Descent of cyclic characters
A character is written additively, with values in an arbitrary additive
commutative group. Descent along reduction modulo m is equivalent to
annihilating the generator of the kernel.
-/
namespace InfoGeometry.LocalRT

variable {A : Type*} [AddCommGroup A] {n m : ℕ}

def reduction (h : m ∣ n) : ZMod n →+ ZMod m :=
  (ZMod.castHom h (ZMod m)).toAddMonoidHom

theorem reduction_nat (h : m ∣ n) (k : ℕ) :
    reduction h (k : ZMod n) = (k : ZMod m) := by
  exact map_natCast (ZMod.castHom h (ZMod m)) k

theorem character_descends_iff (h : m ∣ n) (χ : ZMod n →+ A) :
    (∃ d : ZMod m →+ A, d.comp (reduction h) = χ) ↔ χ (m : ZMod n) = 0 := by
  constructor
  · rintro ⟨d, hd⟩
    rw [← hd, AddMonoidHom.comp_apply, reduction_nat, ZMod.natCast_self, map_zero]
  · intro hm
    let f : ℤ →+ A := χ.comp (Int.castAddHom (ZMod n))
    have hf : f (m : ℤ) = 0 := by
      simpa [f] using hm
    let d : ZMod m →+ A := ZMod.lift m ⟨f, hf⟩
    refine ⟨d, ?_⟩
    ext x
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    change d ((ZMod.castHom h (ZMod m)) (z : ZMod n)) = χ (z : ZMod n)
    rw [map_intCast]
    change (ZMod.lift m ⟨f, hf⟩) (z : ZMod m) = _
    rw [ZMod.lift_coe]
    rfl

theorem character_descent_unique (h : m ∣ n) {d e : ZMod m →+ A}
    (he : d.comp (reduction h) = e.comp (reduction h)) : d = e := by
  ext x
  obtain ⟨y, hy⟩ := ZMod.castHom_surjective h x
  have hh := DFunLike.congr_fun he y
  change d ((ZMod.castHom h (ZMod m)) y) =
    e ((ZMod.castHom h (ZMod m)) y) at hh
  simpa only [hy] using hh

end InfoGeometry.LocalRT

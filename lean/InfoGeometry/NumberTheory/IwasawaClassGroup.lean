/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.Tactic

/-!
# The ideal-class obstruction

The native class group is a quotient of invertible fractional ideals.
Here the vanishing of the class of an integral ideal is related to
principality, and triviality is characterized at the level of all ideals.
-/

open scoped nonZeroDivisors

namespace InfoGeometry.NumberTheory.IwasawaClassGroup

variable (R : Type*) [CommRing R] [IsDedekindDomain R]

theorem trivial_iff_all_principal :
    Subsingleton (ClassGroup R) ↔
      ∀ I : (Ideal R)⁰, (I : Ideal R).IsPrincipal := by
  constructor
  · intro h I
    let := h
    exact (ClassGroup.mk0_eq_one_iff I.property).mp (Subsingleton.elim _ _)
  · intro h
    constructor
    intro x y
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective x
    obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective y
    exact ((ClassGroup.mk0_eq_one_iff I.property).mpr (h I)).trans
      ((ClassGroup.mk0_eq_one_iff J.property).mpr (h J)).symm

/-- The finite class number is one precisely when all nonzero integral
ideals are principal. -/
theorem card_one_iff [Fintype (ClassGroup R)] :
    Fintype.card (ClassGroup R) = 1 ↔
      ∀ I : (Ideal R)⁰, (I : Ideal R).IsPrincipal := by
  rw [← trivial_iff_all_principal R, ← Fintype.card_le_one_iff_subsingleton]
  have hpos : 0 < Fintype.card (ClassGroup R) := Fintype.card_pos
  omega

end InfoGeometry.NumberTheory.IwasawaClassGroup

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Restored436.Digit436.PointCount
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The integer image lattice and its reductions

The difference between the coordinates is the obstruction to solving
the integral system. It also classifies every coset of the image.
-/

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Arithmetic.LatticeIndex

open PointCount

abbrev Plane := Fin 2 → ℤ

/-- Image of the integer matrix, including the singular case D = 0. -/
def lattice (D : ℕ) : AddSubgroup Plane :=
  (hiddenMatrix (D : ℤ)).mulVecLin.toAddMonoidHom.range

def difference (D : ℕ) : Plane →+ ZMod D where
  toFun y := ((y 1 - y 0 : ℤ) : ZMod D)
  map_zero' := by simp
  map_add' y z := by simp; ring

theorem difference_surjective (D : ℕ) : Function.Surjective (difference D) := by
  intro x
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  exact ⟨![0, k], by simp [difference]⟩

theorem mem_lattice (D : ℕ) (y : Plane) :
    y ∈ lattice D ↔ (D : ℤ) ∣ y 1 - y 0 := by
  change (∃ x : Plane, (hiddenMatrix (D : ℤ)).mulVec x = y) ↔ _
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x 1, ?_⟩
    simp [hiddenMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · rintro ⟨k, hk⟩
    refine ⟨![y 0 - k, k], ?_⟩
    funext i
    fin_cases i
    · simp [hiddenMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [hiddenMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination -hk

theorem lattice_eq_ker (D : ℕ) : lattice D = (difference D).ker := by
  ext y
  rw [mem_lattice, AddMonoidHom.mem_ker]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).symm

/-- Explicit cyclic cokernel classified by the coordinate difference. -/
def cokernelEquiv (D : ℕ) : (Plane ⧸ lattice D) ≃+ ZMod D :=
  (QuotientAddGroup.quotientAddEquivOfEq (lattice_eq_ker D)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (difference D) (difference_surjective D))

theorem lattice_index (D : ℕ) [NeZero D] : Nat.card (Plane ⧸ lattice D) = D := by
  rw [Nat.card_congr (cokernelEquiv D).toEquiv, Nat.card_eq_fintype_card, ZMod.card]

theorem kernel_jump_iff_index (p D : ℕ) [Fact (Nat.Prime p)] [NeZero D] :
    count (finiteClass (Fiber p D) - finiteClass Unit) ≠ 0 ↔
      p ∣ Nat.card (Plane ⧸ lattice D) := by
  rw [lattice_index, kernel_excess_ne_zero_iff]

end InfoGeometry.Arithmetic.LatticeIndex

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LocalRT.BordismLabels

/-!
# Adjacent refinements in B.14
The top row of the finite diagram, with the positive choice of the
sign in the Z/4 coordinate, and its maps to the middle row.
-/
namespace InfoGeometry.LocalRT

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def threeFour : ZMod 4 →+ ZMod 12 where
  toFun x := 3 * (x.val : ZMod 12)
  map_zero' := by decide
  map_add' x y := by
    revert x y
    decide

def topSpinToOriented : ZMod 48 × ZMod 4 →+ ZMod 12 :=
  -((reduction (by decide : 12 ∣ 48)).comp (AddMonoidHom.fst _ _)) +
    threeFour.comp (AddMonoidHom.snd _ _)

def topFramedToSpin : ZMod 24 →+ ZMod 48 × ZMod 4 :=
  double24.prod (reduction (by decide : 4 ∣ 24))

def spinHalfToSpin : ZMod 24 × ZMod 2 →+ ZMod 48 × ZMod 2 :=
  (double24.comp (AddMonoidHom.fst _ _)).prod (AddMonoidHom.snd _ _)

def topToMiddle : ZMod 48 × ZMod 4 →+ ZMod 48 × ZMod 2 :=
  (AddMonoidHom.fst _ _).prod
    ((reduction (by decide : 2 ∣ 4)).comp (AddMonoidHom.snd _ _))

theorem framed_top_square (x : ZMod 24) :
    topToMiddle (topFramedToSpin x) = framedToSpin x := by
  revert x
  decide

def topLeftToMiddle : ZMod 24 × ZMod 4 →+ ZMod 24 × ZMod 2 :=
  (AddMonoidHom.fst _ _).prod
    ((reduction (by decide : 2 ∣ 4)).comp (AddMonoidHom.snd _ _))

def topLeftToTopMiddle : ZMod 24 × ZMod 4 →+ ZMod 48 × ZMod 4 :=
  (double24.comp (AddMonoidHom.fst _ _)).prod (AddMonoidHom.snd _ _)

theorem spin_top_square (x : ZMod 24 × ZMod 4) :
    topToMiddle (topLeftToTopMiddle x) = spinHalfToSpin (topLeftToMiddle x) := by
  revert x
  decide

theorem oriented_top_square (x : ZMod 48 × ZMod 4) :
    reduction (by decide : 6 ∣ 12) (topSpinToOriented x) =
      spinToOriented (topToMiddle x) := by
  revert x
  decide

theorem framed_top_oriented (x : ZMod 24) :
    topSpinToOriented (topFramedToSpin x) =
      reduction (by decide : 12 ∣ 24) x := by
  revert x
  decide

theorem topSpinToOriented_surjective : Function.Surjective topSpinToOriented := by
  decide

def topKernel16 : ZMod 16 →+ ZMod 48 × ZMod 4 where
  toFun x := (3 * (x.val : ZMod 48), (x.val : ZMod 4))
  map_zero' := by decide
  map_add' x y := by
    revert x y
    decide

theorem topKernel16_injective : Function.Injective topKernel16 := by decide

theorem topSpinToOriented_kernel (p : ZMod 48 × ZMod 4) :
    topSpinToOriented p = 0 ↔ ∃ k : ZMod 16, topKernel16 k = p := by
  revert p
  decide

def topSpinCoefficient (k : ZMod 48) : ZMod 48 × ZMod 4 →+ ZMod 48 :=
  (AddMonoidHom.mulLeft k).comp (AddMonoidHom.fst _ _)

theorem topSpinCoefficient_descends_iff (k : ZMod 48) :
    (∃ d : ZMod 12 →+ ZMod 48, d.comp topSpinToOriented = topSpinCoefficient k) ↔
      ∃ j : ZMod 48, k = 16 * j := by
  have hc : ∀ a : ZMod 48, 3 * a = 0 ↔ ∃ j : ZMod 48, a = 16 * j := by decide
  rw [← hc, additive_descent_iff _ topSpinToOriented_surjective]
  constructor
  · intro h
    have hz : topKernel16 1 ∈ topSpinToOriented.ker :=
      (topSpinToOriented_kernel _).2 ⟨1, rfl⟩
    have hh := h hz
    change k * (topKernel16 1).1 = 0 at hh
    have hg : topKernel16 1 = ((3 : ZMod 48), (1 : ZMod 4)) := by decide
    rw [hg] at hh
    simpa [mul_comm] using hh
  · intro hk p hp
    obtain ⟨j, rfl⟩ := (topSpinToOriented_kernel p).1 hp
    change k * (3 * (j.val : ZMod 48)) = 0
    rw [← mul_assoc, mul_comm k 3, hk, zero_mul]

theorem framed_twelve_coefficient_descends_iff (k : ZMod 24) :
    (∃ d : ZMod 12 →+ ZMod 24,
      d.comp (reduction (by decide : 12 ∣ 24)) = AddMonoidHom.mulLeft k) ↔
      ∃ j : ZMod 24, k = 2 * j := by
  rw [character_descends_iff]
  change k * 12 = 0 ↔ _
  revert k
  decide

end InfoGeometry.LocalRT

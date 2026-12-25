/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LocalRT.CyclicDescent

/-!
# Finite diagram in Proposition B.14
These are explicit abelian-group models of the middle row, using one
of the paper's choices of generators. The bordism computations that
identify these labels are not part of this module.
-/
namespace InfoGeometry.LocalRT
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def double24 : ZMod 24 →+ ZMod 48 where
  toFun x := 2 * (x.val : ZMod 48)
  map_zero' := by decide
  map_add' x y := by
    revert x y
    decide

def threeBit : ZMod 2 →+ ZMod 6 where
  toFun x := 3 * (x.val : ZMod 6)
  map_zero' := by decide
  map_add' x y := by
    revert x y
    decide

def spinToOriented : ZMod 48 × ZMod 2 →+ ZMod 6 :=
  -((reduction (by decide : 6 ∣ 48)).comp (AddMonoidHom.fst _ _)) +
    threeBit.comp (AddMonoidHom.snd _ _)

def framedToSpin : ZMod 24 →+ ZMod 48 × ZMod 2 :=
  double24.prod (reduction (by decide : 2 ∣ 24))

theorem framed_oriented_commutes (x : ZMod 24) :
    spinToOriented (framedToSpin x) = reduction (by decide : 6 ∣ 24) x := by
  revert x
  decide

theorem double24_injective : Function.Injective double24 := by
  decide

theorem spinToOriented_surjective : Function.Surjective spinToOriented := by
  decide

/-- Generator of the kernel of the middle-row right arrow. -/
def kernel16 : ZMod 16 →+ ZMod 48 × ZMod 2 where
  toFun x := (3 * (x.val : ZMod 48), (x.val : ZMod 2))
  map_zero' := by decide
  map_add' x y := by
    revert x y
    decide

theorem kernel16_injective : Function.Injective kernel16 := by decide

theorem spinToOriented_kernel (p : ZMod 48 × ZMod 2) :
    spinToOriented p = 0 ↔ ∃ k : ZMod 16, kernel16 k = p := by
  revert p
  decide

theorem kernel16_generator : kernel16 1 = ((3 : ZMod 48), (1 : ZMod 2)) := by
  decide

/-- Descent along a surjection is controlled by its kernel. -/
theorem additive_descent_iff {G H A : Type*} [AddGroup G] [AddGroup H] [AddGroup A]
    (q : G →+ H) (hq : Function.Surjective q) (χ : G →+ A) :
    (∃ d : H →+ A, d.comp q = χ) ↔ q.ker ≤ χ.ker := by
  constructor
  · rintro ⟨d, rfl⟩ x hx
    change d (q x) = 0
    rw [show q x = 0 from hx, map_zero]
  · intro h
    exact ⟨q.liftOfSurjective hq ⟨χ, h⟩,
      AddMonoidHom.liftOfRightInverse_comp q (Function.surjInv hq)
        (Function.rightInverse_surjInv hq) ⟨χ, h⟩⟩

/-- The extension of the chosen free-fermion phase on the spin labels.
Its second coordinate is zero in this choice of extension. -/
def spinCoefficient (k : ZMod 48) : ZMod 48 × ZMod 2 →+ ZMod 48 :=
  (AddMonoidHom.mulLeft k).comp (AddMonoidHom.fst _ _)

theorem spinCoefficient_descends_iff (k : ZMod 48) :
    (∃ d : ZMod 6 →+ ZMod 48, d.comp spinToOriented = spinCoefficient k) ↔
      ∃ j : ZMod 48, k = 16 * j := by
  have hc : ∀ a : ZMod 48, 3 * a = 0 ↔ ∃ j : ZMod 48, a = 16 * j := by decide
  rw [← hc]
  rw [additive_descent_iff _ spinToOriented_surjective]
  constructor
  · intro h
    have hz : kernel16 1 ∈ spinToOriented.ker := by
      exact (spinToOriented_kernel _).2 ⟨1, rfl⟩
    have hh := h hz
    change k * (kernel16 1).1 = 0 at hh
    rw [kernel16_generator] at hh
    simpa [mul_comm] using hh
  · intro hk p hp
    obtain ⟨j, rfl⟩ := (spinToOriented_kernel p).1 hp
    change k * (3 * (j.val : ZMod 48)) = 0
    rw [← mul_assoc, mul_comm k 3, hk, zero_mul]

end InfoGeometry.LocalRT

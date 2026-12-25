/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.QuantumAlgebra.FreedFiniteTransgression

set_option autoImplicit false
set_option maxHeartbeats 400000

/-!
# Compatibility of transgression with flux multiplication

The tensor phase is the second shuffle of the three-cochain. Its coboundary
measures the difference between the transgression of a product of fluxes and
the sum of the individual transgressions. This is the cochain-level
compatibility used in the twisted double coproduct.
-/

namespace InfoGeometry.QuantumAlgebra.FreedFiniteTransgression

variable {G A : Type*} [Group G] [AddCommGroup A]

theorem rightConj_product (x y g : G) :
    rightConj (x * y) g = rightConj x g * rightConj y g := by
  simp [rightConj, mul_assoc]

/-- The tensor phase for two fluxes acted on simultaneously. -/
def tensorPhase (w : G → G → G → A) (x y g : G) : A :=
  w x y g - w x g (rightConj y g) + w g (rightConj x g) (rightConj y g)

/-- The tensor phase intertwines the two individual twists with the twist of
the product flux. -/
theorem tensorPhase_coboundary (w : G → G → G → A) (hw : IsThreeCocycle w)
    (x y g h : G) :
    tensorPhase w (rightConj x g) (rightConj y g) h -
      tensorPhase w x y (g * h) + tensorPhase w x y g =
      transgress w (x * y) g h - transgress w x g h - transgress w y g h := by
  have h₁ := hw x y g h
  have h₂ := hw x g (rightConj y g) h
  have h₃ := hw x g h (rightConj y (g * h))
  have h₄ := hw g (rightConj x g) (rightConj y g) h
  have h₅ := hw g (rightConj x g) h (rightConj y (g * h))
  have h₆ := hw g h (rightConj x (g * h)) (rightConj y (g * h))
  have cross (a b c : G) : b * rightConj a (c * b) = rightConj a c * b := by
    rw [← rightConj_mul, mul_rightConj]
  have he : tensorPhase w (rightConj x g) (rightConj y g) h -
      tensorPhase w x y (g * h) + tensorPhase w x y g -
      (transgress w (x * y) g h - transgress w x g h - transgress w y g h) =
      d₃ w x y g h - d₃ w x g (rightConj y g) h +
      d₃ w x g h (rightConj y (g * h)) +
      d₃ w g (rightConj x g) (rightConj y g) h -
      d₃ w g (rightConj x g) h (rightConj y (g * h)) +
      d₃ w g h (rightConj x (g * h)) (rightConj y (g * h)) := by
    simp only [tensorPhase, transgress, d₃, rightConj_product,
      rightConj_mul, mul_rightConj, cross]
    abel
  change d₃ w x y g h = 0 at h₁
  change d₃ w x g (rightConj y g) h = 0 at h₂
  change d₃ w x g h (rightConj y (g * h)) = 0 at h₃
  change d₃ w g (rightConj x g) (rightConj y g) h = 0 at h₄
  change d₃ w g (rightConj x g) h (rightConj y (g * h)) = 0 at h₅
  change d₃ w g h (rightConj x (g * h)) (rightConj y (g * h)) = 0 at h₆
  rw [h₁, h₂, h₃, h₄, h₅, h₆] at he
  simp only [sub_zero, add_zero] at he
  exact sub_eq_zero.mp he

@[simp] theorem tensorPhase_one (w : G → G → G → A) (hn : IsNormalizedThree w)
    (x y : G) : tensorPhase w x y 1 = 0 := by
  simp [tensorPhase, hn.1, hn.2.1, hn.2.2]

/-- Naturality of the associator under simultaneous conjugation. -/
theorem tensorPhase_associator (w : G → G → G → A) (hw : IsThreeCocycle w)
    (x y z g : G) :
    tensorPhase w y z g - tensorPhase w (x * y) z g +
      tensorPhase w x (y * z) g - tensorPhase w x y g =
      w (rightConj x g) (rightConj y g) (rightConj z g) - w x y z := by
  have h₁ := hw x y z g
  have h₂ := hw x y g (rightConj z g)
  have h₃ := hw x g (rightConj y g) (rightConj z g)
  have h₄ := hw g (rightConj x g) (rightConj y g) (rightConj z g)
  have he : tensorPhase w y z g - tensorPhase w (x * y) z g +
      tensorPhase w x (y * z) g - tensorPhase w x y g -
      (w (rightConj x g) (rightConj y g) (rightConj z g) - w x y z) =
      d₃ w x y z g - d₃ w x y g (rightConj z g) +
      d₃ w x g (rightConj y g) (rightConj z g) -
      d₃ w g (rightConj x g) (rightConj y g) (rightConj z g) := by
    simp only [tensorPhase, d₃, rightConj_product, mul_rightConj]
    abel
  change d₃ w x y z g = 0 at h₁
  change d₃ w x y g (rightConj z g) = 0 at h₂
  change d₃ w x g (rightConj y g) (rightConj z g) = 0 at h₃
  change d₃ w g (rightConj x g) (rightConj y g) (rightConj z g) = 0 at h₄
  rw [h₁, h₂, h₃, h₄] at he
  simp only [sub_zero, add_zero] at he
  exact sub_eq_zero.mp he

end InfoGeometry.QuantumAlgebra.FreedFiniteTransgression

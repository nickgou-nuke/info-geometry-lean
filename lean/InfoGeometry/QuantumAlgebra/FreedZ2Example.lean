/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.QuantumAlgebra.FreedTensorCoherence
import InfoGeometry.QuantumAlgebra.FreedTwistedGroupoid
import InfoGeometry.QuantumAlgebra.FreedMathlibCohomology
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

/-!
# A nontrivial normalized three-cocycle on the two-element group

The additive coefficient group is `ZMod 2`. This is a finite cochain example.
Nontriviality below is stated against normalized two-cochain primitives.
-/

namespace InfoGeometry.QuantumAlgebra.FreedFiniteTransgression.Z2Example

open Multiplicative

abbrev C₂ := Multiplicative (ZMod 2)

def w₂ (x y z : C₂) : ZMod 2 := toAdd x * toAdd y * toAdd z

theorem w₂_cocycle : IsThreeCocycle w₂ := by
  intro x y z t
  change (toAdd y * toAdd z * toAdd t) -
    ((toAdd x + toAdd y) * toAdd z * toAdd t) +
    (toAdd x * (toAdd y + toAdd z) * toAdd t) -
    (toAdd x * toAdd y * (toAdd z + toAdd t)) +
    (toAdd x * toAdd y * toAdd z) = 0
  ring

theorem w₂_normalized : IsNormalizedThree w₂ := by
  constructor
  · intro x y
    change 0 * toAdd x * toAdd y = 0
    simp
  constructor
  · intro x y
    change toAdd x * 0 * toAdd y = 0
    simp
  · intro x y
    change toAdd x * toAdd y * 0 = 0
    simp

def s : C₂ := ofAdd 1

theorem s_mul_s : s * s = 1 := by decide

theorem w₂_at_generator : w₂ s s s = 1 := rfl

/-- The cocycle cannot be a coboundary of a normalized two-cochain. -/
theorem w₂_not_normalized_coboundary (b : C₂ → C₂ → ZMod 2)
    (hl : ∀ x, b 1 x = 0) (hr : ∀ x, b x 1 = 0) :
    ¬ (∀ x y z, d₂ b x y z = w₂ x y z) := by
  intro h
  have hs := h s s s
  rw [d₂, s_mul_s, hl, hr, w₂_at_generator] at hs
  have hz : (1 : ZMod 2) = 0 := by
    calc
      1 = b s s - 0 + 0 - b s s := hs.symm
      _ = 0 := by abel
  exact one_ne_zero hz

/-- Even without normalizing the primitive, this cocycle is not a coboundary. -/
theorem w₂_not_coboundary (b : C₂ → C₂ → ZMod 2) :
    ¬ (∀ x y z, d₂ b x y z = w₂ x y z) := by
  intro h
  have hl (x : C₂) : b 1 x = b 1 1 := by
    have hx := h 1 1 x
    simp [d₂, w₂] at hx
    exact sub_eq_zero.mp hx
  have hr (x : C₂) : b x 1 = b 1 1 := by
    have hx := h x 1 1
    simp [d₂, w₂] at hx
    exact (sub_eq_zero.mp hx).symm
  have hs := h s s s
  simp only [d₂, s_mul_s, w₂_at_generator] at hs
  rw [hl s, hr s] at hs
  have hz : (1 : ZMod 2) = 0 := by
    calc
      1 = b s s - b 1 1 + b 1 1 - b s s := hs.symm
      _ = 0 := by abel
  exact one_ne_zero hz

/-- The example is not in the image of Mathlib's degree-two differential. -/
theorem w₂_not_mathlib_boundary :
    ¬ ∃ b : (Fin 2 → C₂) → ZMod 2,
      (inhomogeneousCochains.d (Rep.trivial ℤ C₂ (ZMod 2)) 2).hom b = asMathlibThree w₂ := by
  rintro ⟨b, hb⟩
  let c : C₂ → C₂ → ZMod 2 := fun x y => b ![x, y]
  have hc : asMathlibTwo c = b := by
    funext v
    change b ![v 0, v 1] = b v
    congr 1
    funext i
    fin_cases i <;> rfl
  apply w₂_not_coboundary c
  intro x y z
  have hv := congrFun hb ![x, y, z]
  rw [← hc, mathlib_d_two] at hv
  exact hv

instance : Fact (IsThreeCocycle w₂) := ⟨w₂_cocycle⟩
instance : Fact (IsNormalizedThree w₂) := ⟨w₂_normalized⟩

/-- The phase on the generator in the transgressed groupoid. -/
theorem transgress_generator : transgress w₂ s s s = 1 := by
  decide

open CategoryTheory

def fluxS : Flux w₂ := ⟨s⟩

/-- The lift of the nonidentity group element in the flux-s stabilizer. -/
def liftedS : fluxS ⟶ fluxS := ⟨s, by decide, 0⟩

def centralSign : fluxS ⟶ fluxS := ⟨1, rightConj_one _, 1⟩

theorem liftedS_square : liftedS ≫ liftedS = centralSign := by
  apply PhaseArrow.ext
  · exact s_mul_s
  · change 0 + 0 + transgress w₂ s s s = 1
    rw [transgress_generator, zero_add, zero_add]

theorem centralSign_square : centralSign ≫ centralSign = 𝟙 fluxS := by
  apply PhaseArrow.ext
  · rfl
  · change (1 : ZMod 2) + 1 + transgress w₂ s 1 1 = 0
    rw [transgress_one_right w₂ w₂_normalized]
    decide

theorem centralSign_ne_id : centralSign ≠ 𝟙 fluxS := by
  intro h
  have hp := congrArg (fun f : PhaseArrow s s (ZMod 2) => f.phase) h
  change (1 : ZMod 2) = 0 at hp
  exact one_ne_zero hp

end InfoGeometry.QuantumAlgebra.FreedFiniteTransgression.Z2Example

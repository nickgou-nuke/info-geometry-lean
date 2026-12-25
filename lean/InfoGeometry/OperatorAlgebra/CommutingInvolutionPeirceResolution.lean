/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.RecursivePeirceTowerMartingale
import Mathlib.Tactic.NoncommRing

/-!
# Joint Peirce Resolution of Two Commuting Involutions

Given a central half `u + u = 1`, each involution `σ² = 1` yields complementary
idempotents `u(1 + σ)` and `u(1 - σ)`. Two commuting involutions yield a complete
four-slice Peirce partition by the existing refinement construction.

The commutation hypothesis is essential: without it, products of the two binary
resolutions need not be idempotent or pairwise orthogonal.
-/

set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.CommutingInvolutionPeirceResolution

open InfoGeometry.OperatorAlgebra.RecursivePeirceTower

section CentralHalf

variable {A : Type*} [Ring A]

/-- A central element representing one half of the unit in a ring. -/
structure CentralHalf (A : Type*) [Ring A] where
  half : A
  two_halves : half + half = 1
  central : ∀ x : A, half * x = x * half

def plusProjector (h : CentralHalf A) (σ : A) : A := h.half * (1 + σ)

def minusProjector (h : CentralHalf A) (σ : A) : A := h.half * (1 - σ)

def involutionFactor (σ : A) : Bool → A
  | true => 1 + σ
  | false => 1 - σ

private theorem plus_idempotent (h : CentralHalf A) (σ : A) (hσ : σ * σ = 1) :
    plusProjector h σ * plusProjector h σ = plusProjector h σ := by
  have hsq : (1 + σ) * (1 + σ) = (1 + σ) + (1 + σ) := by noncomm_ring [hσ]
  calc
    (h.half * (1 + σ)) * (h.half * (1 + σ))
        = h.half * ((1 + σ) * h.half) * (1 + σ) := by noncomm_ring
    _ = h.half * (h.half * (1 + σ)) * (1 + σ) := by rw [h.central (1 + σ)]
    _ = (h.half * h.half) * ((1 + σ) * (1 + σ)) := by noncomm_ring
    _ = (h.half * h.half) * ((1 + σ) + (1 + σ)) := by rw [hsq]
    _ = h.half * (h.half * (1 + σ)) + h.half * (h.half * (1 + σ)) := by noncomm_ring
    _ = (h.half + h.half) * (h.half * (1 + σ)) := by rw [← add_mul]
    _ = h.half * (1 + σ) := by rw [h.two_halves, one_mul]

private theorem minus_idempotent (h : CentralHalf A) (σ : A) (hσ : σ * σ = 1) :
    minusProjector h σ * minusProjector h σ = minusProjector h σ := by
  have hsq : (1 - σ) * (1 - σ) = (1 - σ) + (1 - σ) := by noncomm_ring [hσ]
  calc
    (h.half * (1 - σ)) * (h.half * (1 - σ))
        = h.half * ((1 - σ) * h.half) * (1 - σ) := by noncomm_ring
    _ = h.half * (h.half * (1 - σ)) * (1 - σ) := by rw [h.central (1 - σ)]
    _ = (h.half * h.half) * ((1 - σ) * (1 - σ)) := by noncomm_ring
    _ = (h.half * h.half) * ((1 - σ) + (1 - σ)) := by rw [hsq]
    _ = h.half * (h.half * (1 - σ)) + h.half * (h.half * (1 - σ)) := by noncomm_ring
    _ = (h.half + h.half) * (h.half * (1 - σ)) := by rw [← add_mul]
    _ = h.half * (1 - σ) := by rw [h.two_halves, one_mul]

private theorem plus_mul_minus (h : CentralHalf A) (σ : A) (hσ : σ * σ = 1) :
    plusProjector h σ * minusProjector h σ = 0 := by
  have hcross : (1 + σ) * (1 - σ) = 0 := by noncomm_ring [hσ]
  calc
    (h.half * (1 + σ)) * (h.half * (1 - σ))
        = h.half * ((1 + σ) * h.half) * (1 - σ) := by noncomm_ring
    _ = h.half * (h.half * (1 + σ)) * (1 - σ) := by rw [h.central (1 + σ)]
    _ = (h.half * h.half) * ((1 + σ) * (1 - σ)) := by noncomm_ring
    _ = 0 := by rw [hcross, mul_zero]

private theorem minus_mul_plus (h : CentralHalf A) (σ : A) (hσ : σ * σ = 1) :
    minusProjector h σ * plusProjector h σ = 0 := by
  have hcross : (1 - σ) * (1 + σ) = 0 := by noncomm_ring [hσ]
  calc
    (h.half * (1 - σ)) * (h.half * (1 + σ))
        = h.half * ((1 - σ) * h.half) * (1 + σ) := by noncomm_ring
    _ = h.half * (h.half * (1 - σ)) * (1 + σ) := by rw [h.central (1 - σ)]
    _ = (h.half * h.half) * ((1 - σ) * (1 + σ)) := by noncomm_ring
    _ = 0 := by rw [hcross, mul_zero]

private theorem half_factor_mul_commute (h : CentralHalf A) {a b : A}
    (hab : a * b = b * a) :
    (h.half * a) * (h.half * b) = (h.half * b) * (h.half * a) := by
  calc
    (h.half * a) * (h.half * b) = h.half * (a * h.half) * b := by noncomm_ring
    _ = h.half * (h.half * a) * b := by rw [h.central a]
    _ = (h.half * h.half) * (a * b) := by noncomm_ring
    _ = (h.half * h.half) * (b * a) := by rw [hab]
    _ = h.half * (h.half * b) * a := by noncomm_ring
    _ = h.half * (b * h.half) * a := by rw [h.central b]
    _ = (h.half * b) * (h.half * a) := by noncomm_ring

theorem plus_add_minus (h : CentralHalf A) (σ : A) :
    plusProjector h σ + minusProjector h σ = 1 := by
  calc
    h.half * (1 + σ) + h.half * (1 - σ) = h.half * ((1 + σ) + (1 - σ)) := by
      rw [← mul_add]
    _ = h.half * (1 + 1) := by noncomm_ring
    _ = h.half + h.half := by noncomm_ring
    _ = 1 := h.two_halves

def involutionProjector (h : CentralHalf A) (σ : A) : Bool → A
  | true => h.half * involutionFactor σ true
  | false => h.half * involutionFactor σ false

/-- The two complementary Peirce slices associated with one involution. -/
def involutionPartition (h : CentralHalf A) (σ : A) (hσ : σ * σ = 1) :
    PeircePartition A Bool where
  proj := involutionProjector h σ
  idem := by
    intro b
    cases b
    · exact minus_idempotent h σ hσ
    · exact plus_idempotent h σ hσ
  orthog := by
    intro i j hij
    cases i <;> cases j
    · exact False.elim (hij rfl)
    · simpa [involutionProjector, involutionFactor, minusProjector, plusProjector] using
        minus_mul_plus h σ hσ
    · simpa [involutionProjector, involutionFactor, minusProjector, plusProjector] using
        plus_mul_minus h σ hσ
    · exact False.elim (hij rfl)
  complete := by
    rw [Fintype.sum_bool]
    simpa [involutionProjector, involutionFactor, minusProjector, plusProjector, add_comm] using
      plus_add_minus h σ

/-- The two sign-slice projectors commute when their involutions commute. -/
theorem involutionProjector_commute (h : CentralHalf A) {σ τ : A}
    (hστ : σ * τ = τ * σ) (i j : Bool) :
    involutionProjector h σ i * involutionProjector h τ j =
      involutionProjector h τ j * involutionProjector h σ i := by
  cases i <;> cases j <;>
    simp only [involutionProjector, involutionFactor] <;>
    exact half_factor_mul_commute h (by noncomm_ring [hστ])

/-- Joint sign slices of two commuting involutions form a complete four-part partition. -/
def jointInvolutionPartition (h : CentralHalf A) (σ τ : A)
    (hσ : σ * σ = 1) (hτ : τ * τ = 1) (hστ : σ * τ = τ * σ) :
    PeircePartition A (Bool × Bool) :=
  (involutionPartition h σ hσ).refine (involutionPartition h τ hτ)
    (involutionProjector_commute h hστ)

@[simp] theorem jointInvolutionPartition_proj (h : CentralHalf A) (σ τ : A)
    (hσ : σ * σ = 1) (hτ : τ * τ = 1) (hστ : σ * τ = τ * σ)
    (i j : Bool) :
    (jointInvolutionPartition h σ τ hσ hτ hστ).proj (i, j) =
      involutionProjector h σ i * involutionProjector h τ j := rfl

end CentralHalf

end InfoGeometry.OperatorAlgebra.CommutingInvolutionPeirceResolution

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

/-!
# Algebraic core of a noncommutative Grassmann projector

The statements below use only associativity and unit cancellation. They do not
construct a Grassmannian, a Krein form, or a homogeneous-space action.
-/

namespace GrassmannKreinProjectorCore

variable {R : Type*} [Ring R]

/-- A rank-one sandwich is idempotent when its middle contraction is the
invertible normalization element, in the indicated multiplication order. -/
theorem sandwich_idempotent (v w : R) (u : Rˣ) (hcontraction : w * v = (u : R)) :
    (v * ((u⁻¹ : Rˣ) : R) * w) * (v * ((u⁻¹ : Rˣ) : R) * w) = v * ((u⁻¹ : Rˣ) : R) * w := by
  calc
    (v * ((u⁻¹ : Rˣ) : R) * w) * (v * ((u⁻¹ : Rˣ) : R) * w) =
        v * ((u⁻¹ : Rˣ) : R) * (w * v) * ((u⁻¹ : Rˣ) : R) * w := by noncomm_ring
    _ = v * ((u⁻¹ : Rˣ) : R) * (u : R) * ((u⁻¹ : Rˣ) : R) * w := by rw [hcontraction]
    _ = v * ((u⁻¹ : Rˣ) : R) * w := by simp [mul_assoc]

/-- Conjugating both sides of the sandwich by a unit conjugates the resulting
projector, without commuting the normalization factor past either vector. -/
theorem sandwich_conjugation (v w : R) (u g : Rˣ) :
    ((g : R) * v) * ((u⁻¹ : Rˣ) : R) * (w * ((g⁻¹ : Rˣ) : R)) =
      (g : R) * (v * ((u⁻¹ : Rˣ) : R) * w) * ((g⁻¹ : Rˣ) : R) := by
  noncomm_ring

/-- Idempotency is preserved by this conjugation, conditional only on the
original contraction identity. -/
theorem conjugated_sandwich_idempotent (v w : R) (u g : Rˣ)
    (hcontraction : w * v = (u : R)) :
    (((g : R) * v) * ((u⁻¹ : Rˣ) : R) * (w * ((g⁻¹ : Rˣ) : R))) *
        (((g : R) * v) * ((u⁻¹ : Rˣ) : R) * (w * ((g⁻¹ : Rˣ) : R))) =
      ((g : R) * v) * ((u⁻¹ : Rˣ) : R) * (w * ((g⁻¹ : Rˣ) : R)) := by
  calc
    (((g : R) * v) * ((u⁻¹ : Rˣ) : R) * (w * ((g⁻¹ : Rˣ) : R))) *
        (((g : R) * v) * ((u⁻¹ : Rˣ) : R) * (w * ((g⁻¹ : Rˣ) : R))) =
      ((g : R) * (v * ((u⁻¹ : Rˣ) : R) * w) * ((g⁻¹ : Rˣ) : R)) *
        ((g : R) * (v * ((u⁻¹ : Rˣ) : R) * w) * ((g⁻¹ : Rˣ) : R)) := by
          rw [sandwich_conjugation]
    _ = (g : R) * ((v * ((u⁻¹ : Rˣ) : R) * w) * (((g⁻¹ : Rˣ) : R) * (g : R)) *
          (v * ((u⁻¹ : Rˣ) : R) * w)) * ((g⁻¹ : Rˣ) : R) := by noncomm_ring
    _ = (g : R) * ((v * ((u⁻¹ : Rˣ) : R) * w) * (v * ((u⁻¹ : Rˣ) : R) * w)) * ((g⁻¹ : Rˣ) : R) := by
          rw [Units.inv_mul, mul_one]
    _ = (g : R) * (v * ((u⁻¹ : Rˣ) : R) * w) * ((g⁻¹ : Rˣ) : R) := by
          rw [sandwich_idempotent v w u hcontraction]
    _ = ((g : R) * v) * ((u⁻¹ : Rˣ) : R) * (w * ((g⁻¹ : Rˣ) : R)) := by
          rw [sandwich_conjugation]

end GrassmannKreinProjectorCore

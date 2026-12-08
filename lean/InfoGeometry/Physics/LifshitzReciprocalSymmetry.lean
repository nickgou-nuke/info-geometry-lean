/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Physics.LifshitzCubicCriticalLocus
import InfoGeometry.Routing.PlanarRotationInvariants
import InfoGeometry.Arithmetic.PrimeHexagonalGeometry

/-!
# Local dispersions on the existing real reciprocal-lattice actions

The Cartesian map below transports the existing axial hexagonal action to the
existing real planar rotation matrix. The square quartic uses the quarter-turn
of that same rotation owner. These are polynomial and coordinate-map theorems,
not an orbifold construction or a classification of Fermi-sea topology.
-/

noncomputable section

namespace InfoGeometry.Physics.Lifshitz

open scoped Matrix

open InfoGeometry.Canonical.D6ReciprocalLatticeBrillouinZone
open InfoGeometry.Arithmetic.PrimeHexagonalGeometry

/-- Cartesian coordinates of the existing axial triangular-lattice plane. -/
def axialCartesian (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p 0 + p 1 / 2, Real.sqrt 3 * p 1 / 2]

theorem axialCartesian_normSq (p : Fin 2 → ℝ) :
    (axialCartesian p 0) ^ 2 + (axialCartesian p 1) ^ 2 = triangularNormSq p := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [axialCartesian, triangularNormSq, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (p 1 ^ 2 / 4) * h3

/-- The coordinate map is injective; it does not collapse lattice directions. -/
theorem axialCartesian_injective : Function.Injective axialCartesian := by
  intro p q hpq
  have hx := congrFun hpq 0
  have hy := congrFun hpq 1
  simp only [axialCartesian, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
  have hs : Real.sqrt (3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hprod : Real.sqrt 3 * (p 1 - q 1) = 0 := by linarith
  have hv : p 1 = q 1 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hs)
  have hu : p 0 = q 0 := by linarith
  ext i
  fin_cases i <;> assumption

/-- The existing axial rotation becomes the existing Cartesian sixty-degree rotation. -/
theorem axialCartesian_rotate (p : Fin 2 → ℝ) :
    axialCartesian (realAxialRotate p) =
      InfoGeometry.Routing.PlanarRotation.rotation (Real.pi / 3) *ᵥ axialCartesian p := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i
  · simp [axialCartesian, realAxialRotate, InfoGeometry.Routing.PlanarRotation.rotation,
      Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Real.cos_pi_div_three, Real.sin_pi_div_three]
    linear_combination (p 1 / 4) * h3
  · simp [axialCartesian, realAxialRotate, InfoGeometry.Routing.PlanarRotation.rotation,
      Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring

theorem axialCartesian_rotate_normSq (p : Fin 2 → ℝ) :
    (axialCartesian (realAxialRotate p) 0) ^ 2 +
      (axialCartesian (realAxialRotate p) 1) ^ 2 =
    (axialCartesian p 0) ^ 2 + (axialCartesian p 1) ^ 2 := by
  rw [axialCartesian_normSq, axialCartesian_normSq, triangular_norm_rotate]

/-- Real Cartesian cubic harmonic expressed exactly in existing axial coordinates. -/
theorem cubicHarmonic_axialCartesian (p : Fin 2 → ℝ) :
    cubicHarmonic (axialCartesian p 0) (axialCartesian p 1) =
      p 0 ^ 3 + (3 / 2 : ℝ) * p 0 ^ 2 * p 1 -
        (3 / 2 : ℝ) * p 0 * p 1 ^ 2 - p 1 ^ 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [cubicHarmonic, axialCartesian, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination -(3 * (p 0 + p 1 / 2) * p 1 ^ 2 / 4) * h3

theorem cubicHarmonic_axial_rotate (p : Fin 2 → ℝ) :
    cubicHarmonic (axialCartesian (realAxialRotate p) 0)
      (axialCartesian (realAxialRotate p) 1) =
      -cubicHarmonic (axialCartesian p 0) (axialCartesian p 1) := by
  rw [cubicHarmonic_axialCartesian, cubicHarmonic_axialCartesian]
  simp [realAxialRotate]
  ring

/-- The cubic is invariant under the square of the existing sixty-degree action. -/
theorem cubicDispersion_axial_rotate_twice (α b : ℝ) (p : Fin 2 → ℝ) :
    cubicDispersion α b (axialCartesian (realAxialRotate (realAxialRotate p)) 0)
      (axialCartesian (realAxialRotate (realAxialRotate p)) 1) =
    cubicDispersion α b (axialCartesian p 0) (axialCartesian p 1) := by
  change α * ((axialCartesian (realAxialRotate (realAxialRotate p)) 0) ^ 2 +
      (axialCartesian (realAxialRotate (realAxialRotate p)) 1) ^ 2) +
      b * cubicHarmonic (axialCartesian (realAxialRotate (realAxialRotate p)) 0)
        (axialCartesian (realAxialRotate (realAxialRotate p)) 1) =
    α * ((axialCartesian p 0) ^ 2 + (axialCartesian p 1) ^ 2) +
      b * cubicHarmonic (axialCartesian p 0) (axialCartesian p 1)
  rw [axialCartesian_rotate_normSq, axialCartesian_rotate_normSq,
    cubicHarmonic_axial_rotate, cubicHarmonic_axial_rotate, neg_neg]

/-- The sextic family is invariant under the existing hexagonal rotation. -/
theorem sexticDispersion_axial_rotate (α A B C : ℝ) (p : Fin 2 → ℝ) :
    sexticDispersion α A B C (axialCartesian (realAxialRotate p) 0)
      (axialCartesian (realAxialRotate p) 1) =
    sexticDispersion α A B C (axialCartesian p 0) (axialCartesian p 1) := by
  simp only [sexticDispersion, sexticHarmonic_eq_cubic, axialCartesian_rotate_normSq,
    cubicHarmonic_axial_rotate, neg_sq]

/-- The square quartic uses the quarter-turn of the existing real rotation flow. -/
theorem quarticDispersion_quarter_turn (α A B : ℝ) (p : Fin 2 → ℝ) :
    quarticDispersion α A B
      ((InfoGeometry.Routing.PlanarRotation.rotation (Real.pi / 2) *ᵥ p) 0)
      ((InfoGeometry.Routing.PlanarRotation.rotation (Real.pi / 2) *ᵥ p) 1) =
      quarticDispersion α A B (p 0) (p 1) := by
  simp [InfoGeometry.Routing.PlanarRotation.rotation,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    quarticDispersion, quarticHarmonic]
  ring

theorem quarticDispersion_reflect (α A B x y : ℝ) :
    quarticDispersion α A B x (-y) = quarticDispersion α A B x y := by
  unfold quarticDispersion quarticHarmonic
  ring

theorem sexticDispersion_reflect (α A B C x y : ℝ) :
    sexticDispersion α A B C x (-y) = sexticDispersion α A B C x y := by
  unfold sexticDispersion sexticHarmonic
  ring

/-- The actual hexagonal action preserves each sublevel set of the pulled-back polynomial. -/
theorem sextic_sublevel_axial_rotate (α A B C μ : ℝ) (p : Fin 2 → ℝ) :
    sexticDispersion α A B C (axialCartesian (realAxialRotate p) 0)
      (axialCartesian (realAxialRotate p) 1) ≤ μ ↔
      sexticDispersion α A B C (axialCartesian p 0) (axialCartesian p 1) ≤ μ := by
  rw [sexticDispersion_axial_rotate]

end InfoGeometry.Physics.Lifshitz

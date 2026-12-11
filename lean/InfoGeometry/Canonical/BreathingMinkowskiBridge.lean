/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Canonical.ArchetypeCausalPoset
import InfoGeometry.Canonical.RealPauliPfaffianKernel
import InfoGeometry.Geometry.RealMinkowskiCausalOrder
import Mathlib.Tactic

set_option autoImplicit false

/-! # The existing breathing matrix on Minkowski causal order and null rays

All statements below concern the concrete matrix `breathingCausalCone` and the
concrete ray and order definitions in their existing owners. No additional
abstract flow or supplied-law structure is introduced.
-/

noncomputable section

namespace InfoGeometry.Canonical.BreathingMinkowskiBridge

open InfoGeometry.Canonical.ArchetypeCausalPoset
open InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow
open InfoGeometry.Canonical.RealPauliPfaffianKernel
open InfoGeometry.Geometry.RealMinkowskiCausalOrder
open Matrix

/-- The concrete breathing matrix on a spacetime vector, in light-cone
coordinates `t ± z`. -/
theorem breathingCausalCone_mulVec (s : ℝ) (X : Fin 4 → ℝ) :
    (breathingCausalCone s).mulVec X =
      ![((Real.exp (2 * Real.pi * s) * (X 0 + X 3) +
            Real.exp (-(2 * Real.pi * s)) * (X 0 - X 3)) / 2),
        X 1, X 2,
        ((Real.exp (2 * Real.pi * s) * (X 0 + X 3) -
            Real.exp (-(2 * Real.pi * s)) * (X 0 - X 3)) / 2)] := by
  funext i
  fin_cases i <;>
    simp [breathingCausalCone, loxodromicFlow, P1, P2, P0, J3,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

private theorem intervalSq_lightCone_coordinates (u v x y : ℝ) :
    intervalSq ((u + v) / 2) x y ((u - v) / 2) = u * v - x ^ 2 - y ^ 2 := by
  simp [intervalSq]
  ring

/-- The concrete breathing matrix preserves the signed Pauli/Pfaffian
interval. -/
theorem breathingCausalCone_intervalSq (s : ℝ) (X : Fin 4 → ℝ) :
    intervalSq ((breathingCausalCone s).mulVec X 0)
        ((breathingCausalCone s).mulVec X 1)
        ((breathingCausalCone s).mulVec X 2)
        ((breathingCausalCone s).mulVec X 3) =
      intervalSq (X 0) (X 1) (X 2) (X 3) := by
  rw [breathingCausalCone_mulVec]
  let a := Real.exp (2 * Real.pi * s)
  let b := Real.exp (-(2 * Real.pi * s))
  have hab : a * b = 1 := by
    dsimp [a, b]
    rw [← Real.exp_add]
    simp
  change intervalSq ((a * (X 0 + X 3) + b * (X 0 - X 3)) / 2)
      (X 1) (X 2)
      ((a * (X 0 + X 3) - b * (X 0 - X 3)) / 2) = _
  rw [intervalSq_lightCone_coordinates]
  rw [show a * (X 0 + X 3) * (b * (X 0 - X 3)) =
      (a * b) * ((X 0 + X 3) * (X 0 - X 3)) by ring, hab, one_mul]
  simp [intervalSq]
  ring

/-- The breathing matrix preserves the future cone, using positivity of its
two exponential light-cone factors. -/
theorem breathingCausalCone_futureCausal (s : ℝ) {X : Fin 4 → ℝ}
    (hX : FutureCausal X) : FutureCausal ((breathingCausalCone s).mulVec X) := by
  have hz : |X 3| ≤ X 0 := by simpa using futureCausal_abs_spatial_coord_le_time hX 2
  have hbounds := abs_le.mp hz
  have hu : 0 ≤ X 0 + X 3 := by linarith
  have hv : 0 ≤ X 0 - X 3 := by linarith
  have ht : 0 ≤ ((breathingCausalCone s).mulVec X) 0 := by
    rw [breathingCausalCone_mulVec]
    dsimp
    positivity
  refine ⟨ht, ?_⟩
  rw [breathingCausalCone_intervalSq]
  exact hX.2

/-- The inverse of the breathing matrix is its value at negative time. -/
theorem breathingCausalCone_inverse (s : ℝ) :
    breathingCausalCone (-s) * breathingCausalCone s = 1 := by
  rw [← breathingCone_add]
  simp [breathingCone_zero]

/-- The concrete breathing matrix preserves and reflects future-causal
membership. -/
theorem breathingCausalCone_futureCausal_iff (s : ℝ) (X : Fin 4 → ℝ) :
    FutureCausal ((breathingCausalCone s).mulVec X) ↔ FutureCausal X := by
  constructor
  · intro h
    have := breathingCausalCone_futureCausal (-s) (by
      simpa only [Matrix.mulVec_mulVec, breathingCausalCone_inverse s,
        Matrix.one_mulVec] using h)
    simpa only [Matrix.mulVec_mulVec, breathingCausalCone_inverse s,
      Matrix.one_mulVec] using this
  · exact breathingCausalCone_futureCausal s

/-- The concrete breathing matrix preserves causal comparison in both
directions. -/
theorem breathingCausalCone_causalLE_iff (s : ℝ) (X Y : Fin 4 → ℝ) :
    CausalLE ((breathingCausalCone s).mulVec X)
        ((breathingCausalCone s).mulVec Y) ↔ CausalLE X Y := by
  change FutureCausal ((breathingCausalCone s).mulVec Y -
      (breathingCausalCone s).mulVec X) ↔ FutureCausal (Y - X)
  rw [← Matrix.mulVec_sub]
  exact breathingCausalCone_futureCausal_iff s (Y - X)

/-- The existing breathing matrix is an order automorphism of the explicit
Minkowski causal partial order. -/
def breathingOrderIso (s : ℝ) :
    @OrderIso (Fin 4 → ℝ) (Fin 4 → ℝ)
      causalPartialOrder.toLE causalPartialOrder.toLE where
  toFun X := (breathingCausalCone s).mulVec X
  invFun X := (breathingCausalCone (-s)).mulVec X
  left_inv X := by
    dsimp only
    rw [Matrix.mulVec_mulVec, breathingCausalCone_inverse,
      Matrix.one_mulVec]
  right_inv X := by
    dsimp only
    have h : breathingCausalCone s * breathingCausalCone (-s) = 1 := by
      rw [← breathingCone_add]
      simp [breathingCone_zero]
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  map_rel_iff' := fun {a b} => breathingCausalCone_causalLE_iff s a b

/-- Positive time component of the transformed unit future ray. -/
theorem breathingRadialFactor_pos (s : ℝ)
    (n : {n : EuclideanSpace ℝ (Fin 3) // ‖n‖ = 1}) :
    0 < lorentzRadialFactor (breathingCausalCone s) n.1 := by
  rw [lorentzRadialFactor]
  rw [breathingCausalCone_mulVec]
  have hn := PiLp.norm_apply_le n.1 2
  have hn' : |n.1 2| ≤ 1 := by simpa [Real.norm_eq_abs, n.2] using hn
  have hlow : 0 ≤ 1 + n.1 2 := by have := (abs_le.mp hn'); linarith
  have hhigh : 0 ≤ 1 - n.1 2 := by have := (abs_le.mp hn'); linarith
  have hsum : (1 + n.1 2) + (1 - n.1 2) = 2 := by ring
  have hpositive : 0 <
      Real.exp (2 * Real.pi * s) * (1 + n.1 2) +
        Real.exp (-(2 * Real.pi * s)) * (1 - n.1 2) := by
    by_cases hplus : 0 < 1 + n.1 2
    · have hp := mul_pos (Real.exp_pos (2 * Real.pi * s)) hplus
      have hnneg := mul_nonneg (le_of_lt (Real.exp_pos (-(2 * Real.pi * s)))) hhigh
      linarith
    · have hz : 1 + n.1 2 = 0 := by linarith
      have hminus : 1 - n.1 2 = 2 := by linarith
      rw [hz, hminus]
      positivity
  simp [futureRay]
  exact hpositive

/-- The direction normalized by the positive transformed time coordinate is
again a point of the Euclidean unit sphere. -/
theorem breathingDirection_norm (s : ℝ)
    (n : {n : EuclideanSpace ℝ (Fin 3) // ‖n‖ = 1}) :
    ‖lorentzDirection (breathingCausalCone s) n.1‖ = 1 := by
  have htime := breathingRadialFactor_pos s n
  have hnull := futureRay_intervalSq 1 n.1 n.2
  have hnull' := breathingCausalCone_intervalSq s (futureRay 1 n.1)
  have hfuture : FutureCausal ((breathingCausalCone s).mulVec (futureRay 1 n.1)) := by
    apply breathingCausalCone_futureCausal s
    rw [futureRay_futureCausal_iff 1 n.1 n.2]
    norm_num
  have hfn : FutureNull ((breathingCausalCone s).mulVec (futureRay 1 n.1)) := by
    refine ⟨htime, ?_⟩
    simpa [hnull] using hnull'
  change ‖futureNullDirection ((breathingCausalCone s).mulVec (futureRay 1 n.1))‖ = 1
  exact futureNullDirection_norm hfn

/-- The direction-dependent radial factor for the existing breathing flow,
written in closed form. -/
theorem breathingRadialFactor_eq_explicit (s : ℝ)
    (n : {n : EuclideanSpace ℝ (Fin 3) // ‖n‖ = 1}) :
    lorentzRadialFactor (breathingCausalCone s) n.1 =
      (Real.exp (2 * Real.pi * s) * (1 + n.1 2) +
        Real.exp (-(2 * Real.pi * s)) * (1 - n.1 2)) / 2 := by
  rw [lorentzRadialFactor, breathingCausalCone_mulVec]
  simp [futureRay]

/-- Every transformed unit future ray equals its positive radial factor times
the transformed unit direction. -/
theorem breathingCausalCone_futureRay (s r : ℝ)
    (n : {n : EuclideanSpace ℝ (Fin 3) // ‖n‖ = 1}) :
    (breathingCausalCone s).mulVec (futureRay r n.1) =
      futureRay (r * lorentzRadialFactor (breathingCausalCone s) n.1)
        (lorentzDirection (breathingCausalCone s) n.1) := by
  rw [show futureRay r n.1 = r • futureRay 1 n.1 by rw [← futureRay_dilation, mul_one],
    Matrix.mulVec_smul,
    lorentz_mulVec_futureRay_eq_futureRay_radialFactor_direction
      (breathingCausalCone s) n.1 (ne_of_gt (breathingRadialFactor_pos s n))]
  rw [← futureRay_dilation r _]

/-- Radial scale composes over the transformed direction. -/
theorem breathingRadialFactor_mul (s t : ℝ)
    (n : {n : EuclideanSpace ℝ (Fin 3) // ‖n‖ = 1}) :
    lorentzRadialFactor (breathingCausalCone (s + t)) n.1 =
      lorentzRadialFactor (breathingCausalCone s)
        (lorentzDirection (breathingCausalCone t) n.1) *
        lorentzRadialFactor (breathingCausalCone t) n.1 := by
  rw [breathingCone_add]
  exact lorentzRadialFactor_mul (breathingCausalCone t)
    (breathingCausalCone s) n.1 (ne_of_gt (breathingRadialFactor_pos t n))

/-- Normalized directions compose under the concrete breathing flow. -/
theorem breathingDirection_add (s t : ℝ)
    (n : {n : EuclideanSpace ℝ (Fin 3) // ‖n‖ = 1}) :
    lorentzDirection (breathingCausalCone (s + t)) n.1 =
      lorentzDirection (breathingCausalCone s)
        (lorentzDirection (breathingCausalCone t) n.1) := by
  rw [breathingCone_add]
  exact lorentzDirection_mul (breathingCausalCone t)
    (breathingCausalCone s) n.1
    (ne_of_gt (breathingRadialFactor_pos t n))
    (ne_of_gt (breathingRadialFactor_pos s
      ⟨lorentzDirection (breathingCausalCone t) n.1,
        breathingDirection_norm t n⟩))

/-- The real logarithm of the positive radial factor satisfies the additive
cocycle law along the concrete breathing direction action. -/
theorem breathingLogRadialFactor_add (s t : ℝ)
    (n : {n : EuclideanSpace ℝ (Fin 3) // ‖n‖ = 1}) :
    Real.log (lorentzRadialFactor (breathingCausalCone (s + t)) n.1) =
      Real.log (lorentzRadialFactor (breathingCausalCone t) n.1) +
        Real.log (lorentzRadialFactor (breathingCausalCone s)
          (lorentzDirection (breathingCausalCone t) n.1)) := by
  rw [breathingCone_add]
  apply realLog_lorentzRadialFactor_mul
  · exact breathingRadialFactor_pos t n
  · exact breathingRadialFactor_pos s
      ⟨lorentzDirection (breathingCausalCone t) n.1,
        breathingDirection_norm t n⟩

end InfoGeometry.Canonical.BreathingMinkowskiBridge

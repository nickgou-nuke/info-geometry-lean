/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Canonical.ArchetypeCausalPoset

/-!
# Dyadic truncation and the breathing flow

This file formalizes the supplied componentwise dyadic readout and checks its
claimed same-resolution compatibility with the concrete breathing action. A
single outgoing null ray already gives a counterexample: fixed-resolution
truncation does not commute with the nontrivial continuous boost scaling.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.DyadicReadoutBreathingObstruction

open InfoGeometry.Canonical.ArchetypeCausalPoset
open InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow
open scoped Matrix

/-- Truncate a real number toward zero at dyadic resolution `k`. -/
noncomputable def dyadicTruncate (k : ℕ) (x : ℝ) : ℝ :=
  Real.sign x * (Int.floor (|x| * (2 : ℝ) ^ k) : ℝ) / (2 : ℝ) ^ k

/-- Apply dyadic truncation coordinatewise to a four-vector. -/
noncomputable def dyadicTruncate4 (k : ℕ) (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => dyadicTruncate k (v i)

def outgoingRayPoint (r : ℝ) : Fin 4 → ℝ := ![r, 0, 0, r]

private theorem breathing_time_doubles_outgoing_ray (r : ℝ) :
    (breathingCausalCone (Real.log 2 / (2 * Real.pi))).mulVec
      (outgoingRayPoint r) = outgoingRayPoint (2 * r) := by
  have hden : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have harg : 2 * Real.pi * (Real.log 2 / (2 * Real.pi)) = Real.log 2 := by
    field_simp
  have hpos : (0 : ℝ) < 2 := by norm_num
  have he : Real.exp (2 * Real.pi * (Real.log 2 / (2 * Real.pi))) = 2 := by
    rw [harg, Real.exp_log hpos]
  have hen : Real.exp (-(2 * Real.pi * (Real.log 2 / (2 * Real.pi)))) = 1 / 2 := by
    rw [harg, Real.exp_neg, Real.exp_log hpos]
    norm_num
  rw [breathingCausalCone, loxodromicFlow]
  ext i
  fin_cases i <;>
    simp [outgoingRayPoint, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      P1, P2, P0, J3, he, hen] <;> ring

theorem dyadicTruncate_zero_half : dyadicTruncate 0 (1 / 2 : ℝ) = 0 := by
  norm_num [dyadicTruncate, Int.floor_eq_zero_iff]

theorem dyadicTruncate_zero_one : dyadicTruncate 0 (1 : ℝ) = 1 := by
  norm_num [dyadicTruncate]

/-- At fixed resolution zero, truncation does not intertwine the scalar
    dilation by two. -/
theorem dyadicTruncate_not_equivariant_under_double :
    dyadicTruncate 0 (2 * (1 / 2 : ℝ)) ≠ 2 * dyadicTruncate 0 (1 / 2 : ℝ) := by
  norm_num [dyadicTruncate, Int.floor_eq_zero_iff]

/-- Same-resolution componentwise truncation fails to commute with the
    concrete breathing flow: the outgoing null ray is doubled at this flow
    parameter, while truncating its half-scale input gives zero. -/
theorem dyadicTruncate4_not_intertwines_breathing :
    dyadicTruncate4 0
        ((breathingCausalCone (Real.log 2 / (2 * Real.pi))).mulVec
          (outgoingRayPoint (1 / 2))) ≠
      (breathingCausalCone (Real.log 2 / (2 * Real.pi))).mulVec
        (dyadicTruncate4 0 (outgoingRayPoint (1 / 2))) := by
  rw [breathing_time_doubles_outgoing_ray]
  have hhalf : dyadicTruncate4 0 (outgoingRayPoint (1 / 2)) = 0 := by
    ext i
    fin_cases i
    · simpa [dyadicTruncate4, outgoingRayPoint] using dyadicTruncate_zero_half
    · norm_num [dyadicTruncate4, outgoingRayPoint, dyadicTruncate]
    · norm_num [dyadicTruncate4, outgoingRayPoint, dyadicTruncate]
    · simpa [dyadicTruncate4, outgoingRayPoint] using dyadicTruncate_zero_half
  rw [hhalf]
  have hone : dyadicTruncate4 0 (outgoingRayPoint 1) = outgoingRayPoint 1 := by
    ext i
    fin_cases i
    · simpa [dyadicTruncate4, outgoingRayPoint] using dyadicTruncate_zero_one
    · norm_num [dyadicTruncate4, outgoingRayPoint, dyadicTruncate]
    · norm_num [dyadicTruncate4, outgoingRayPoint, dyadicTruncate]
    · simpa [dyadicTruncate4, outgoingRayPoint] using dyadicTruncate_zero_one
  have harg : 2 * (1 / 2 : ℝ) = 1 := by norm_num
  rw [harg, hone]
  simp [outgoingRayPoint]

end InfoGeometry.Synthesis.DyadicReadoutBreathingObstruction

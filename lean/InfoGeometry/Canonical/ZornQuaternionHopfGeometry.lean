/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ZornHopfPullbackBridge
import InfoGeometry.Lie.CompactZornQuaternion

/-!
# A native real-quaternion Hopf map and its exact tangent expansion

Reconstructed on 2026-12-15. All four quaternion coordinates are real. The
axis is `quaternion (basis 2) = −k`, consistent with the compact bracket
`[x,y] = −2 x × y`. The map is quaternion conjugation of that axis followed
by the existing sign-correct compact coordinates.

This file constructs a function on native unit quaternions with values in
the metric unit quadric, proves real circle-phase invariance, and identifies
the exact linear term of its quadratic expansion. No smooth principal
bundle, integrated invariant, or global transgression theorem is asserted.
-/

noncomputable section

namespace InfoGeometry.Canonical.ZornCompact

open InfoGeometry.Algebra
open InfoGeometry.Lie.CompactZorn

/-- The quadratic Hopf numerator in Mathlib's native quaternion algebra. -/
def hopfQuaternion (q : Quaternion ℝ) : Quaternion ℝ :=
  q * quaternion (basis 2) * star q

@[simp] theorem hopfQuaternion_re (q : Quaternion ℝ) :
    (hopfQuaternion q).re = 0 := by
  rw [hopfQuaternion, conjugation_re, quaternion_re, mul_zero]

@[simp] theorem hopf_axis_normSq :
    Quaternion.normSq (quaternion (basis 2)) = 1 := by
  rw [quaternion_normSq]
  norm_num [ZornVec3.dot, Fin.sum_univ_three]

theorem hopfQuaternion_normSq (q : Quaternion ℝ) :
    Quaternion.normSq (hopfQuaternion q) = Quaternion.normSq q ^ 2 := by
  simp [hopfQuaternion, map_mul, pow_two]

/-- The pure quaternion is read in the existing compact sign convention. -/
def hopfCoordinates (q : Quaternion ℝ) : Compact :=
  coordinates.symm ![-(hopfQuaternion q).imI, -(hopfQuaternion q).imJ,
    -(hopfQuaternion q).imK]

theorem quaternion_hopfCoordinates (q : Quaternion ℝ) :
    quaternion (hopfCoordinates q) = hopfQuaternion q := by
  apply Quaternion.ext
  · exact (hopfQuaternion_re q).symm
  · rw [quaternion_imI]
    simp [hopfCoordinates]
  · rw [quaternion_imJ]
    simp [hopfCoordinates]
  · rw [quaternion_imK]
    simp [hopfCoordinates]

/-- The quadratic map preserves the required sphere equation exactly. -/
theorem hopfCoordinates_norm (q : Quaternion ℝ) :
    adjointTraceMetric (hopfCoordinates q) (hopfCoordinates q) =
      Quaternion.normSq q ^ 2 := by
  calc
    adjointTraceMetric (hopfCoordinates q) (hopfCoordinates q) =
        Quaternion.normSq (quaternion (hopfCoordinates q)) := by
      rw [adjointTraceMetric_eq_metric, metric_apply, quaternion_normSq]
    _ = Quaternion.normSq q ^ 2 := by
      rw [quaternion_hopfCoordinates, hopfQuaternion_normSq]

/-- The actual algebraic sphere map, with a proved codomain equation. -/
def unitHopf (u : UnitQuaternion) :
    {x : Compact // adjointTraceMetric x x = 1} :=
  ⟨hopfCoordinates u, by rw [hopfCoordinates_norm, unitQuaternion_normSq]; norm_num⟩

theorem hopfCoordinates_explicit (q : Quaternion ℝ) :
    hopfCoordinates q = coordinates.symm
      ![2 * (q.imI * q.imK + q.re * q.imJ),
        2 * (q.imJ * q.imK - q.re * q.imI),
        q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2] := by
  funext i
  fin_cases i <;> simp [hopfCoordinates, hopfQuaternion] <;> ring

@[simp] theorem hopfCoordinates_one : hopfCoordinates 1 = basis 2 := by
  rw [hopfCoordinates_explicit]
  funext i
  fin_cases i <;> norm_num

/-- Invariance under any native unitary commuting with the chosen axis. -/
theorem hopfQuaternion_right_invariant (q : Quaternion ℝ) (u : UnitQuaternion)
    (hcomm : Commute (u : Quaternion ℝ) (quaternion (basis 2))) :
    hopfQuaternion (q * (u : Quaternion ℝ)) = hopfQuaternion q := by
  have hcancel : (u : Quaternion ℝ) * star (u : Quaternion ℝ) = 1 := by
    rw [Quaternion.self_mul_star, unitQuaternion_normSq]
    rfl
  unfold hopfQuaternion
  rw [star_mul]
  calc
    (q * (u : Quaternion ℝ)) * quaternion (basis 2) *
        (star (u : Quaternion ℝ) * star q) =
        q * (((u : Quaternion ℝ) * quaternion (basis 2)) *
          star (u : Quaternion ℝ)) * star q := by simp only [mul_assoc]
    _ = q * ((quaternion (basis 2) * (u : Quaternion ℝ)) *
          star (u : Quaternion ℝ)) * star q := by rw [hcomm.eq]
    _ = q * (quaternion (basis 2) *
          ((u : Quaternion ℝ) * star (u : Quaternion ℝ))) * star q := by simp only [mul_assoc]
    _ = q * quaternion (basis 2) * star q := by rw [hcancel, mul_one]

/-- A real two-coordinate circle phase in the scalar/third-axis subalgebra. -/
def fiberPhase (a b : ℝ) : Quaternion ℝ := ⟨a, 0, 0, b⟩

theorem fiberPhase_normSq (a b : ℝ) :
    Quaternion.normSq (fiberPhase a b) = a ^ 2 + b ^ 2 := by
  simp [fiberPhase, Quaternion.normSq_def', pow_two]

theorem fiberPhase_commutes (a b : ℝ) :
    Commute (fiberPhase a b) (quaternion (basis 2)) := by
  change fiberPhase a b * quaternion (basis 2) =
    quaternion (basis 2) * fiberPhase a b
  apply Quaternion.ext <;> simp [fiberPhase]

/-- The supplied real circle equation is exactly the native unitary condition. -/
def unitFiberPhase (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : UnitQuaternion :=
  ⟨fiberPhase a b, (mem_unitary_iff_normSq _).mpr (by rw [fiberPhase_normSq]; exact h)⟩

theorem hopfCoordinates_right_phase (q : Quaternion ℝ) (a b : ℝ)
    (h : a ^ 2 + b ^ 2 = 1) :
    hopfCoordinates (q * fiberPhase a b) = hopfCoordinates q := by
  apply quaternion_injective
  rw [quaternion_hopfCoordinates, quaternion_hopfCoordinates]
  exact hopfQuaternion_right_invariant q (unitFiberPhase a b h) (fiberPhase_commutes a b)

theorem unitHopf_right_phase (u : UnitQuaternion) (a b : ℝ)
    (h : a ^ 2 + b ^ 2 = 1) :
    unitHopf (u * unitFiberPhase a b h) = unitHopf u := by
  apply Subtype.ext
  change hopfCoordinates ((u : Quaternion ℝ) * fiberPhase a b) = hopfCoordinates u
  exact hopfCoordinates_right_phase u a b h

/-- An exact degree-two expansion. Its linear coefficient is the map whose
area pullback was proved equal to the CE contact curvature. -/
theorem hopfCoordinates_quadratic_expansion (t : ℝ) (x : Compact) :
    hopfCoordinates (quaternionCoordinates (1, t • x)) =
      basis 2 + t • hopfTangent x +
        t ^ 2 • hopfCoordinates (quaternionCoordinates (0, x)) := by
  rw [hopfTangent_coordinates]
  simp only [hopfCoordinates_explicit]
  funext i
  simp only [compact_add_apply, compact_smul_apply]
  fin_cases i <;> simp [pow_two] <;> ring

end InfoGeometry.Canonical.ZornCompact

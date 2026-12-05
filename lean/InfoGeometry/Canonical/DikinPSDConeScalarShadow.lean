/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib

set_option autoImplicit false

namespace InfoGeometry.Canonical.DikinPSDConeScalarShadow

/-- The affine-invariant displacement of `b` relative to a positive reference
`a`, i.e. the scalar shadow of `A^{-1/2}(B - A)A^{-1/2}`. -/
noncomputable def affineDisplacement (a b : ℝ) : ℝ :=
  (b - a) / a

/-- Closed Dikin ellipsoid containment for the log-determinant barrier on the
positive half-line: if `0 < a` and the affine-invariant displacement has
absolute value at most `1`, then `b ≥ 0`.  This is the one-dimensional shadow
of the fact that the Dikin ellipsoid of the PSD cone stays inside the cone. -/
theorem nonneg_of_displacement_le_one (a b : ℝ) (ha : 0 < a)
    (h : |affineDisplacement a b| ≤ 1) : 0 ≤ b := by
  have hab : |b - a| ≤ a := by
    have h' : |b - a| / a ≤ 1 := by
      simpa only [affineDisplacement, abs_div, abs_of_pos ha] using h
    simpa only [one_mul] using (div_le_iff₀ ha).mp h'
  have hneg : -(b - a) ≤ |b - a| := neg_le_abs _
  linarith

/-- Open Dikin ellipsoid containment: a displacement of size strictly below `1`
keeps `b` strictly positive, i.e. in the interior of the cone. -/
theorem pos_of_displacement_lt_one (a b : ℝ) (ha : 0 < a)
    (h : |affineDisplacement a b| < 1) : 0 < b := by
  have hab : |b - a| < a := by
    have h' : |b - a| / a < 1 := by
      simpa only [affineDisplacement, abs_div, abs_of_pos ha] using h
    simpa only [one_mul] using (div_lt_iff₀ ha).mp h'
  have hneg : -(b - a) ≤ |b - a| := neg_le_abs _
  have hlt : -(b - a) < a := lt_of_le_of_lt hneg hab
  linarith

/-- The displacement is invariant under simultaneous positive rescaling of the
reference and the point, mirroring the affine invariance of the Fisher–Rao
metric. -/
theorem affineDisplacement_scale (a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    affineDisplacement (c * a) (c * b) = affineDisplacement a b := by
  dsimp [affineDisplacement]
  have hnum : c * b - c * a = c * (b - a) := by ring
  rw [hnum]
  field_simp [ha, hc]

end InfoGeometry.Canonical.DikinPSDConeScalarShadow
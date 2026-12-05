/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib

set_option autoImplicit false

namespace InfoGeometry.Canonical.QuantumRelativeEntropyLawOfCosinesScalar

/-- The scalar (commuting, `1 x 1`) shadow of Umegaki relative entropy
`D(a || c) = Tr(a (ln a - ln c))`. -/
noncomputable def relEntropy (a c : ℝ) : ℝ :=
  a * (Real.log a - Real.log c)

/-- Exact quantum law of cosines in the scalar shadow: the `a ln a` terms
cancel, leaving the BKM cross term `(a - b)(ln b - ln c)`.  This is the
trace-linearity identity underlying the quantum generalized Pythagorean
theorem. -/
theorem relEntropy_lawOfCosines (a b c : ℝ) :
    relEntropy a c =
      relEntropy a b + relEntropy b c + (a - b) * (Real.log b - Real.log c) := by
  dsimp [relEntropy]
  ring

/-- Scalar shadow of the quantum generalized Pythagorean theorem: when the
`m`-geodesic and `e`-geodesic meet BKM-orthogonally (the cross term
vanishes), relative entropy decomposes additively. -/
theorem relEntropy_pythagorean (a b c : ℝ)
    (h : (a - b) * (Real.log b - Real.log c) = 0) :
    relEntropy a c = relEntropy a b + relEntropy b c := by
  rw [relEntropy_lawOfCosines, h, add_zero]

/-- Orthogonality holds in particular when the `m`-geodesic is stationary at
`b` (`a = b`) or the `e`-geodesic is stationary (`ln b = ln c`). -/
theorem relEntropy_pythagorean_of_eq (a b c : ℝ) (h : a = b) :
    relEntropy a c = relEntropy a b + relEntropy b c := by
  apply relEntropy_pythagorean
  rw [h]
  ring

end InfoGeometry.Canonical.QuantumRelativeEntropyLawOfCosinesScalar
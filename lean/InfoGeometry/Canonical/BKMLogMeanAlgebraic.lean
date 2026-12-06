/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib

set_option autoImplicit false

namespace InfoGeometry.Canonical.BKMLogMeanAlgebraic

/-- The inverse logarithmic mean kernel
`L(a,b)^{-1} = (ln a - ln b) / (a - b)`, the BKM metric coefficient in the
`m`-coordinates. -/
noncomputable def logMeanInv (a b : ℝ) : ℝ :=
  (Real.log a - Real.log b) / (a - b)

/-- The logarithmic mean `L(a,b) = (a - b) / (ln a - ln b)`, the BKM metric
coefficient in the `e`-coordinates (Duhamel map). -/
noncomputable def logMean (a b : ℝ) : ℝ :=
  (a - b) / (Real.log a - Real.log b)

/-- Partial-fraction (divided-difference) identity for the product of two
spectral resolvents; this is the algebraic collapse of Arnold's logarithmic
de Rham relation into the BKM integrand. -/
theorem resolvent_partialFraction (s a b : ℝ) (hab : a ≠ b)
    (ha : s + a ≠ 0) (hb : s + b ≠ 0) :
    1 / ((s + a) * (s + b)) =
      (1 / (a - b)) * (1 / (s + b) - 1 / (s + a)) := by
  field_simp [ha, hb, sub_ne_zero.mpr hab]
  ring

/-- Symmetry of the inverse logarithmic mean kernel in its two eigenvalues. -/
theorem logMeanInv_sym (a b : ℝ) :
    logMeanInv a b = logMeanInv b a := by
  by_cases h : a = b
  · subst b
    simp [logMeanInv]
  · have hy : a - b ≠ 0 := sub_ne_zero.mpr h
    have hy' : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    dsimp [logMeanInv]
    field_simp [hy, hy']
    ring

/-- The two dual kernels are reciprocal: `L(a,b) * L(a,b)^{-1} = 1`. -/
theorem logMean_mul_logMeanInv (a b : ℝ) (hab : a ≠ b)
    (hlog : Real.log a ≠ Real.log b) :
    logMean a b * logMeanInv a b = 1 := by
  dsimp [logMean, logMeanInv]
  field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hlog]

end InfoGeometry.Canonical.BKMLogMeanAlgebraic
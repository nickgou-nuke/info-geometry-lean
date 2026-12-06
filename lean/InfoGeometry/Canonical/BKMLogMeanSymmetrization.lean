/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Canonical.BKMLogMeanAlgebraic

set_option autoImplicit false

namespace InfoGeometry.Canonical.BKMLogMeanSymmetrization

open InfoGeometry.Canonical.BKMLogMeanAlgebraic

/-- Symmetrizing the two scalar log-ratio remainders
`x - 1 - log x` with weights `b` and `a`, then dividing by the squared log
gap, gives one half of the logarithmic mean `L(a,b)`. This is a scalar
identity; it does not identify an exponential remainder or an Araki entropy
expansion. -/
theorem half_symmetrized_logRatio_eq_half_logMean
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) :
    (1 / 2 : ℝ) *
        ( b * (a / b - 1 - Real.log (a / b)) / (Real.log a - Real.log b) ^ 2
        + a * (b / a - 1 - Real.log (b / a)) / (Real.log a - Real.log b) ^ 2 ) =
      (1 / 2) * logMean a b := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hlogab : Real.log (a / b) = Real.log a - Real.log b := Real.log_div ha0 hb0
  have hlogba : Real.log (b / a) = Real.log b - Real.log a := Real.log_div hb0 ha0
  have hlogne : Real.log a ≠ Real.log b := by
    intro hlog
    exact hab (Real.log_injOn_pos (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb) hlog)
  have hL : Real.log a - Real.log b ≠ 0 := sub_ne_zero.mpr hlogne
  rw [hlogab, hlogba]
  unfold logMean
  field_simp [ha0, hb0, hL]
  ring

end InfoGeometry.Canonical.BKMLogMeanSymmetrization

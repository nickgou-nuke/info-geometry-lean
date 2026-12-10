/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import InfoGeometry.Clifford.SouriauLoxodromicCelestialBridge
set_option autoImplicit false

/-!
# Positive radial dilation in logarithmic coordinates

This owner proves the real-log identity converting a positive radial dilation
into an additive shift. Together with
`SouriauLoxodromicCelestial.null_ray_forward_scaling`, it applies to the
positive boost scale `c_h + s_h` when that scale is positive.

This file does not construct the projective celestial-sphere quotient, a
spherical breathing flow, a logarithmic-time monodromy, or a map to Souriau
entropy evolution. Those remain separate open claims.
-/

namespace InfoGeometry.Clifford.SouriauRadialLogScale

/-- Logarithmic radial coordinate relative to a positive reference radius. -/
noncomputable def logRadius (r₀ r : ℝ) : ℝ := Real.log (r / r₀)

/-- Multiplication of a positive radius by a positive scale becomes addition
of the scale's logarithm in `logRadius` coordinates. -/
theorem logRadius_mul (r₀ r scale : ℝ) (hr₀ : 0 < r₀) (hr : 0 < r)
    (hscale : 0 < scale) :
    logRadius r₀ (scale * r) = logRadius r₀ r + Real.log scale := by
  unfold logRadius
  rw [Real.log_div (mul_pos hscale hr).ne' hr₀.ne', Real.log_mul hscale.ne' hr.ne',
    Real.log_div hr.ne' hr₀.ne']
  ring

end InfoGeometry.Clifford.SouriauRadialLogScale

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Topology.RiemannZetaMathlibVicinityBridge
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Arithmetic.ActualRiemannXiEntireBridge
import InfoGeometry.Arithmetic.ActualRiemannXiEntireSchwarzBridge
import InfoGeometry.Arithmetic.RiemannZetaEquivalences
set_option autoImplicit false

/-!
# Concrete entire-Xi critical-line readout

The pole-removed entire representative `entireRiemannXi` has its reflection
laws proved by native arithmetic owners. This file derives real-valuedness and
the critical-line zero equivalence for its real-part readout.
-/

noncomputable section

namespace InfoGeometry.Topology.ActualEntireXiReadoutBridge

open InfoGeometry.Topology.RiemannZetaMathlibVicinityBridge
open InfoGeometry.Arithmetic.ActualRiemannXiEntireBridge
open InfoGeometry.Arithmetic.ActualRiemannXiEntireSchwarzBridge

/-- The real-part readout of the pole-removed entire Xi function on the
critical line. -/
def entireXiCriticalLineRealReadout (t : ℝ) : ℝ :=
  (entireRiemannXi ((1 / 2 : ℂ) + Complex.I * (t : ℂ))).re

theorem actualEntireRiemannXi_critical_line_is_real (t : ℝ) :
    star (entireRiemannXi ((1 / 2 : ℂ) + Complex.I * (t : ℂ))) =
      entireRiemannXi ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) := by
  let s : ℂ := (1 / 2 : ℂ) + Complex.I * (t : ℂ)
  have h_reflect : star s = 1 - s := by
    apply Complex.ext
    · simp [s, Complex.sub_re, Complex.add_re, Complex.mul_re,
        Complex.I_re, Complex.I_im]
      norm_num
    · simp [s, Complex.sub_im, Complex.add_im, Complex.mul_im,
        Complex.I_re, Complex.I_im]
  calc
    star (entireRiemannXi s) = entireRiemannXi (star s) := by
      rw [← entireRiemannXi_conj]
    _ = entireRiemannXi (1 - s) := by rw [h_reflect]
    _ = entireRiemannXi s := entireRiemannXi_one_sub s

/-- The concrete real critical-line readout recovers the actual entire Xi value. -/
theorem actualEntireRiemannXi_criticalLineRealReadout_eq (t : ℝ) :
    (entireXiCriticalLineRealReadout t : ℂ) =
      entireRiemannXi ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) := by
  have hreal := actualEntireRiemannXi_critical_line_is_real t
  apply Complex.ext
  · rfl
  · have him :
        (entireRiemannXi ((1 / 2 : ℂ) + Complex.I * (t : ℂ))).im = 0 := by
      have h_im_eq := congrArg Complex.im hreal
      simp only [Complex.star_def, Complex.conj_im] at h_im_eq
      linarith
    simp only [Complex.ofReal_im]
    rw [← him]

/-- The actual entire-Xi real readout vanishes exactly at critical-line zeros. -/
theorem actualEntireRiemannXi_criticalLineRealReadout_zero_iff (t : ℝ) :
    entireXiCriticalLineRealReadout t = 0 ↔
      entireRiemannXi ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) = 0 := by
  rw [← Complex.ofReal_eq_zero,
    actualEntireRiemannXi_criticalLineRealReadout_eq]

/-- The actual entire-Xi readout is even in the critical-line ordinate. -/
theorem entireXiCriticalLineRealReadout_even (t : ℝ) :
    entireXiCriticalLineRealReadout (-t) = entireXiCriticalLineRealReadout t := by
  unfold entireXiCriticalLineRealReadout
  simpa using congrArg Complex.re (entireRiemannXi_criticalLine_even t)

/-- The pole-removed entire readout and native `riemannXi` have the same
critical-line zero set. The critical-line point is neither 0 nor 1, so the
entire representative agrees there with `riemannXi`. -/
theorem entireXiCriticalLineRealReadout_zero_iff_riemannXi_zero (t : ℝ) :
    entireXiCriticalLineRealReadout t = 0 ↔
      InfoGeometry.Arithmetic.RiemannZetaEquivalences.riemannXi
        ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) = 0 := by
  rw [actualEntireRiemannXi_criticalLineRealReadout_zero_iff]
  have hs0 : (1 / 2 : ℂ) + Complex.I * (t : ℂ) ≠ 0 := by
    intro h
    have hRe := congrArg Complex.re h
    norm_num at hRe
  have hs1 : (1 / 2 : ℂ) + Complex.I * (t : ℂ) ≠ 1 := by
    intro h
    have hRe := congrArg Complex.re h
    norm_num at hRe
  rw [InfoGeometry.Arithmetic.ActualRiemannXiEntireBridge.entireRiemannXi_eq_riemannXi hs0 hs1]

end InfoGeometry.Topology.ActualEntireXiReadoutBridge

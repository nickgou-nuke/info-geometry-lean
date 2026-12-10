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

/-!
# Actual entire completed-Xi datum

The abstract `XiFunctionDatum` interface is realized here by the pole-removed
entire representative `entireRiemannXi`.  Both reflection laws are imported
from native arithmetic owners.  This file introduces no Hardy `Z` function,
zero-location theorem, or Riemann-hypothesis claim.
-/

noncomputable section

namespace InfoGeometry.Topology.ActualEntireXiFunctionDatumBridge

open InfoGeometry.Topology.RiemannZetaMathlibVicinityBridge
open InfoGeometry.Arithmetic.ActualRiemannXiEntireBridge
open InfoGeometry.Arithmetic.ActualRiemannXiEntireSchwarzBridge

def actualEntireRiemannXiFunctionDatum :
    XiFunctionDatum entireRiemannXi where
  functional_eq := entireRiemannXi_one_sub
  schwarz_refl := fun s => (entireRiemannXi_conj s).symm

theorem actualEntireRiemannXi_critical_line_is_real (t : ℝ) :
    star (entireRiemannXi ((1 / 2 : ℂ) + Complex.I * (t : ℂ))) =
      entireRiemannXi ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) := by
  exact xi_critical_line_is_real entireRiemannXi
    actualEntireRiemannXiFunctionDatum t

/-- The real-part readout of the pole-removed entire Xi function on the
critical line. -/
def entireXiCriticalLineRealReadout (t : ℝ) : ℝ :=
  (entireRiemannXi ((1 / 2 : ℂ) + Complex.I * (t : ℂ))).re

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
      linarith only [h_im_eq]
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

end InfoGeometry.Topology.ActualEntireXiFunctionDatumBridge

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.GradedSpectralResolvent
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.FiniteWeilRegularizedBerezinian
open Matrix InfoGeometry.Canonical.GradedSpectralResolvent

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Every finite Gram realization supplies a genuine positive definite kernel
in the semidefinite sense. This does not realize the Weil distribution. -/
theorem finite_gram_psd (A : Matrix ι κ ℝ) : (Aᵀ*A).PosSemidef := by
  simpa using (Matrix.PosSemidef.one (n := ι) (R := ℝ)).conjTranspose_mul_mul_same A

/-- A positive-type autocorrelation need not be pointwise nonnegative.
The vector (1,-1) on the two-element group yields a negative value at the
nontrivial translation. -/
def signVector (b : Bool) : ℝ := if b then -1 else 1

theorem finite_autocorrelation_negative :
    (∑ b : Bool, signVector b * signVector (!b)) = -2 := by
  simp [Fintype.sum_bool, signVector]
  norm_num

/-- Finite-dimensional det₂. The infinite trace-ideal limit is a separate theorem. -/
def detTwo (T : Matrix ι ι ℝ) (z : ℝ) : ℝ :=
  (1 + z • T).det * Real.exp (-z*T.trace)

theorem detTwo_deriv (T : Matrix ι ι ℝ) (z : ℝ)
    (C : InverseCertificate (1+z • T)) :
    HasDerivAt (detTwo T)
      (detTwo T z * ((C.inverse*T).trace-T.trace)) z := by
  have hd := affine_det_deriv 1 T z C
  have he : HasDerivAt (fun t : ℝ => Real.exp (-t*T.trace))
      (Real.exp (-z*T.trace)*(-T.trace)) z := by
    convert (((hasDerivAt_id z).neg.mul_const T.trace).exp) using 1
    · rfl
    · simp [id]
  unfold detTwo
  convert hd.mul he using 1
  ring

theorem detTwo_log_deriv (T : Matrix ι ι ℝ) (z : ℝ)
    (C : InverseCertificate (1+z • T)) :
    deriv (fun t => Real.log (detTwo T t)) z =
      (C.inverse*T).trace-T.trace := by
  have hn : detTwo T z ≠ 0 := mul_ne_zero C.det_ne_zero (Real.exp_pos _).ne'
  have h := (detTwo_deriv T z C).log hn
  rw [h.deriv]
  field_simp [hn]

def berTwo (E : Matrix ι ι ℝ) (O : Matrix κ κ ℝ) (z : ℝ) : ℝ :=
  detTwo E z / detTwo O z

theorem berTwo_log_deriv (E : Matrix ι ι ℝ) (O : Matrix κ κ ℝ) (z : ℝ)
    (CE : InverseCertificate (1+z • E)) (CO : InverseCertificate (1+z • O)) :
    deriv (fun t => Real.log (berTwo E O t)) z =
      supertrace (CE.inverse*E) (CO.inverse*O) - supertrace E O := by
  have hE : detTwo E z ≠ 0 := mul_ne_zero CE.det_ne_zero (Real.exp_pos _).ne'
  have hO : detTwo O z ≠ 0 := mul_ne_zero CO.det_ne_zero (Real.exp_pos _).ne'
  have h := ((detTwo_deriv E z CE).div (detTwo_deriv O z CO) hO).log (div_ne_zero hE hO)
  unfold berTwo supertrace
  change deriv (fun y => Real.log ((detTwo E / detTwo O) y)) z = _
  rw [h.deriv]
  simp only [Pi.div_apply]
  field_simp [hE,hO]
  abel

theorem berTwo_grade_swap (E : Matrix ι ι ℝ) (O : Matrix κ κ ℝ) (z : ℝ) :
    berTwo O E z = (berTwo E O z)⁻¹ := by
  simp [berTwo, inv_div]

end InfoGeometry.Canonical.FiniteWeilRegularizedBerezinian

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.SpectralCoverWeilCorrespondence

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.MonodromyWeilCounterexample
open SpectralCoverWeilCorrespondence
open InfoGeometry.Canonical.EquivariantWeilTransport
open InfoGeometry.Canonical.SynthesisFaithfulnessCriterion

/-- An orientation-preserving involution can have a nontrivial odd
sector. Hence trivial determinant holonomy is not faithful spectral
information, even before any analytical difficulties. -/
def U : Matrix (Fin 2) (Fin 2) ℝ := !![-1,0;0,-1]

theorem holonomy_det_one : U.det=1 := by
  norm_num [U,Matrix.det_fin_two]

theorem holonomy_not_identity : U≠1 := by
  intro h
  have hh := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) h
  norm_num [U] at hh

def swap (v : ℝ × ℝ) : ℝ × ℝ := (v.2,v.1)
def dot (v w : ℝ × ℝ) : ℝ := v.1*w.1+v.2*w.2

theorem odd_form_negative : dot (1,-1) (swap (1,-1)) = -2 := by
  norm_num [dot,swap]

theorem coarse_form_masks_odd :
    let v : ℝ × ℝ := (1,-1)
    dot (((1/2 : ℝ) • (v+swap v))) (((1/2 : ℝ) • (v+swap v)))=0 := by
  norm_num [dot,swap]

/-- The two realified spectral sheets are off the critical line and
reflected into each other. -/
def sheet (i : Fin 2) : ℝ × ℝ := if i=0 then (1/4,3) else (3/4,3)

theorem sheet_injective : Function.Injective sheet := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [sheet] at h)

theorem sheet_off_critical (i : Fin 2) : (sheet i).1≠1/2 := by
  fin_cases i <;> norm_num [sheet]

end InfoGeometry.Physics.MonodromyWeilCounterexample

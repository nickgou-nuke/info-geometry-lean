/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Null twistor incidence in coordinates

A real Minkowski event is represented by a Hermitian 2×2 matrix.
The incidence relation ω = i X π gives zero twistor norm.
This is the coordinate identity for this convention.
-/
noncomputable section
namespace InfoGeometry.Physics.NullTwistorIncidence

def eventMatrix (t x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = 0 then (if j = 0 then ↑(t+z) else (x : ℂ) + Complex.I*y)
    else (if j = 0 then (x : ℂ) - Complex.I*y else ↑(t-z))

theorem event_hermitian (t x y z : ℝ) :
    (eventMatrix t x y z).conjTranspose = eventMatrix t x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eventMatrix, Matrix.conjTranspose_apply, Complex.conj_I, sub_eq_add_neg]

theorem event_det (t x y z : ℝ) :
    (eventMatrix t x y z).det = (↑(t^2-x^2-y^2-z^2) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp [eventMatrix]
  ring_nf
  simp [Complex.I_sq]
  ring

def twistorNorm (ω₀ ω₁ π₀ π₁ : ℂ) : ℂ :=
  star π₀ * ω₀ + star π₁ * ω₁ + star ω₀ * π₀ + star ω₁ * π₁

theorem incidence_null (t x y z : ℝ) (π₀ π₁ : ℂ) :
    twistorNorm
      (Complex.I * ((↑(t+z) : ℂ)*π₀ + ((x : ℂ) + Complex.I*y)*π₁))
      (Complex.I * (((x : ℂ) - Complex.I*y)*π₀ + (↑(t-z) : ℂ)*π₁))
      π₀ π₁ = 0 := by
  unfold twistorNorm
  simp only [star_mul, star_add, star_sub, Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_add, Complex.ofReal_sub]
  ring

end InfoGeometry.Physics.NullTwistorIncidence

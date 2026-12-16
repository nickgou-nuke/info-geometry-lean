/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Restored436.Digit436.LogPairing
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-!
# Homogeneity of incidence pairings and an analytic radius boundary

The mixed pairing is the algebraic formula already proved to be the mixed
derivative of log absolute evaluation over the reals. Its pullback under
independent representative rescalings is invariant. The flat alternating
pairing has weight (1,1).

The trace counterexample is an actual two by two matrix. The positive
replacement is the native Neumann-series inverse under a norm bound.
-/

namespace InfoGeometry.Arithmetic.Boundaries
noncomputable section

section Pairing
variable {F ι : Type*} [Field F] [Fintype ι]

theorem scaled_nonincident (z w : ι → F) (a b : F)
    (h : dotProduct z w ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    dotProduct (a • z) (b • w) ≠ 0 := by
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  exact mul_ne_zero hb (mul_ne_zero ha h)

/-- Pullback invariance scales both the base representatives and their tangents. -/
theorem mixed_rescale (z w u v : ι → F) (a b : F)
    (h : dotProduct z w ≠ 0) (h' : dotProduct (a • z) (b • w) ≠ 0) :
    Incidence.mixed (a • z) (b • w) h' (a • u) (b • v) =
      Incidence.mixed z w h u v := by
  have hn := h'
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at hn
  have hb : b ≠ 0 := left_ne_zero_of_mul hn
  have ha : a ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hn)
  simp only [Incidence.mixed, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp

def flat (u v : (ι → F) × (ι → F)) : F :=
  dotProduct u.1 v.2 - dotProduct v.1 u.2

def scale (a b : F) (u : (ι → F) × (ι → F)) :
    (ι → F) × (ι → F) := (a • u.1, b • u.2)

theorem flat_rescale (a b : F) (u v : (ι → F) × (ι → F)) :
    flat (scale a b u) (scale a b v) = (a * b) * flat u v := by
  simp only [flat, scale, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem flat_self (u : (ι → F) × (ι → F)) : flat u u = 0 := sub_self _

/-- An independent nonzero representative rescaling changes the flat form. -/
theorem flat_not_invariant :
    ∃ u v : (Fin 1 → ℚ) × (Fin 1 → ℚ),
      flat (scale 2 1 u) (scale 2 1 v) ≠ flat u v := by
  refine ⟨(fun _ => 1, fun _ => 0), (fun _ => 0, fun _ => 1), ?_⟩
  rw [flat_rescale]
  norm_num [flat, dotProduct]

end Pairing

def traceMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![2,0;0,-2]

theorem traceMatrix_trace : Matrix.trace traceMatrix = 0 := by
  norm_num [traceMatrix, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

theorem trace_radius_bound :
    |(1 / 2 : ℝ)| < 1 / max 1 |Matrix.trace traceMatrix| := by
  rw [traceMatrix_trace]
  norm_num

theorem trace_radius_singular :
    (1 - (1 / 2 : ℝ) • traceMatrix).det = 0 := by
  norm_num [traceMatrix, Matrix.det_fin_two, Matrix.smul_apply, Matrix.sub_apply]

theorem trace_radius_not_exponential (w : ℂ) :
    (((1 - (1 / 2 : ℝ) • traceMatrix).det : ℝ) : ℂ) ≠ Complex.exp w := by
  rw [trace_radius_singular, Complex.ofReal_zero]
  exact (Complex.exp_ne_zero w).symm

/-- A sufficient radius uses the norm of the operator itself. -/
theorem norm_radius_unit {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (z : ℝ) (M : A) (h : |z| * ‖M‖ < 1) :
    IsUnit (1 - z • M) := by
  apply isUnit_one_sub_of_norm_lt_one
  simpa only [norm_smul, Real.norm_eq_abs] using h

/-- The same certified domain gives the actual convergent inverse series. -/
theorem norm_radius_series {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (z : ℝ) (M : A) (h : |z| * ‖M‖ < 1) :
    HasSum (fun n : ℕ => (z • M) ^ n) (Ring.inverse (1 - z • M)) := by
  apply hasSum_geom_series_inverse
  simpa only [norm_smul, Real.norm_eq_abs] using h

end
end InfoGeometry.Arithmetic.Boundaries

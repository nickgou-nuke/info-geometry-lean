/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.DeterminantBerezinianLineBundle
import InfoGeometry.Canonical.ProjectorChernWeilBianchi
import InfoGeometry.Canonical.GradedSpectralResolvent

/-!
# Determinant–Peirce Connection and Jacobi Derivatives

Projected Maurer–Cartan curvature trace, zero ambient `trace (P * dP)`, and certified
determinant and Berezinian Jacobi logarithmic derivatives.
-/

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.DeterminantPeirceConnection
open Matrix
open SynthesisProjectorCurvature ProjectorChernWeilBianchi
open GradedSpectralResolvent DeterminantBerezinianLineBundle

section Trace
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℝ

/-- An idempotent's ambient trace P dP is identically zero. It is not
the local determinant connection one-form of a moving frame. -/
theorem trace_projector_tangent_zero (P a : Mat) (hP : P*P=P)
    (ha : a*P+P*a=a) : Matrix.trace (P*a)=0 := by
  rw [← trace_compress_left P a hP, tangent_diagonal_zero P a hP ha]
  simp

/-- Trace of the projected curvature survives the full-frame flat
Maurer--Cartan identity through its complementary Peirce blocks. -/
theorem determinant_peirce_curvature (P A B : Mat) (hP : P*P=P) :
    (projectorCurvature P A B).trace = -(P*ProjectorChernWeilBianchi.comm A B*P).trace := by
  rw [curvature_is_compression_defect P A B hP, Matrix.trace_sub]
  simp [SynthesisProjectorCurvature.comm, ProjectorChernWeilBianchi.comm,
    Matrix.trace_sub, Matrix.trace_mul_comm (P*A*P) (P*B*P)]

/-- A line connection is the trace of the frame connection; the
commutator term drops out of its curvature. -/
def connectionCurvature (A B dB dA : Mat) : Mat :=
  dB-dA+ProjectorChernWeilBianchi.comm A B

theorem line_curvature_trace (A B dB dA : Mat) :
    (connectionCurvature A B dB dA).trace = dB.trace-dA.trace := by
  simp [connectionCurvature, ProjectorChernWeilBianchi.comm, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_mul_comm A B]

theorem line_curvature_transport (U : Matˣ) (P a b : Mat) :
    (curvature (adjoint U P) (adjoint U a) (adjoint U b)).trace =
      (curvature P a b).trace := by
  rw [curvature_covariant]
  unfold adjoint
  rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

end Trace

section Jacobi
variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Certified directional Jacobi formula for the determinant in a
finite moving frame. -/
theorem determinant_logarithmic_jet (A X : Matrix a a ℝ)
    (C : InverseCertificate A) :
    deriv (fun t : ℝ => (A+t • X).det) 0 / A.det =
      (C.inverse*X).trace := by
  rw [(jacobi_affine A X C).deriv]
  field_simp [C.det_ne_zero]

/-- Infinitesimal determinant-line transport on both graded sectors. -/
theorem berezinian_jacobi (A X : Matrix a a ℝ) (B Y : Matrix b b ℝ)
    (CA : InverseCertificate A) (CB : InverseCertificate B) :
    HasDerivAt (fun t : ℝ => ber (A+t • X) (B+t • Y))
      (ber A B * ((CA.inverse*X).trace-(CB.inverse*Y).trace)) 0 := by
  have hh := (jacobi_affine A X CA).div (jacobi_affine B Y CB)
    (by simpa using CB.det_ne_zero)
  convert hh using 1 <;> try rfl
  all_goals
    simp only [zero_smul, add_zero, ber]
    field_simp [CB.det_ne_zero] <;> ring

theorem berezinian_logarithmic_jet (A X : Matrix a a ℝ) (B Y : Matrix b b ℝ)
    (CA : InverseCertificate A) (CB : InverseCertificate B) :
    deriv (fun t : ℝ => ber (A+t • X) (B+t • Y)) 0 / ber A B =
      (CA.inverse*X).trace-(CB.inverse*Y).trace := by
  rw [(berezinian_jacobi A X B Y CA CB).deriv]
  field_simp [ber_nonzero A B CA.det_ne_zero CB.det_ne_zero]

theorem graded_line_curvature_trace (A X dX dA : Matrix a a ℝ)
    (B Y dY dB : Matrix b b ℝ) :
    (connectionCurvature A X dX dA).trace-(connectionCurvature B Y dY dB).trace =
      (dX.trace-dA.trace)-(dY.trace-dB.trace) := by
  rw [line_curvature_trace, line_curvature_trace]

end Jacobi
end InfoGeometry.Canonical.DeterminantPeirceConnection

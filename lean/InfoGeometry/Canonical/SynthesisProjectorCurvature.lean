/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SynthesisQuotientGeometry
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.SynthesisProjectorCurvature
open Matrix
open scoped Matrix

section Projection
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- A certified generalized inverse, which may be the Moore--Penrose
inverse when supplied. No totalized matrix inverse is used. -/
structure SynthesisCertificate (A : Matrix m n ℝ) where
  inverse : Matrix n m ℝ
  inner : A * inverse * A = A
  selfAdjoint : (A * inverse)ᵀ = A * inverse

instance : Inhabited (SynthesisCertificate (1 : Matrix (Fin 1) (Fin 1) ℝ)) where
  default :=
    { inverse := 1
      inner := by simp
      selfAdjoint := by simp }

def observableProjector (A : Matrix m n ℝ) (C : SynthesisCertificate A) :
    Matrix m m ℝ := A * C.inverse

omit [DecidableEq m] [DecidableEq n] in
theorem projector_idempotent (A : Matrix m n ℝ) (C : SynthesisCertificate A) :
    observableProjector A C * observableProjector A C = observableProjector A C := by
  unfold observableProjector
  calc
    A * C.inverse * (A * C.inverse)
      = (A * C.inverse * A) * C.inverse := (Matrix.mul_assoc (A * C.inverse) A C.inverse).symm
    _ = A * C.inverse := by rw [C.inner]

omit [DecidableEq m] [DecidableEq n] in
theorem projector_selfAdjoint (A : Matrix m n ℝ) (C : SynthesisCertificate A) :
    (observableProjector A C)ᵀ = observableProjector A C := C.selfAdjoint

omit [DecidableEq m] [DecidableEq n] in
theorem projector_reproduces (A : Matrix m n ℝ) (C : SynthesisCertificate A) :
    observableProjector A C * A = A := C.inner

omit [DecidableEq m] [DecidableEq n] in
/-- Exact image statement for the certified synthesis projection. -/
theorem projector_range (A : Matrix m n ℝ) (C : SynthesisCertificate A) :
    LinearMap.range (observableProjector A C).mulVecLin = LinearMap.range A.mulVecLin := by
  ext v
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨C.inverse *ᵥ x, ?_⟩
    change (A * C.inverse) *ᵥ x = v at hx
    change A *ᵥ (C.inverse *ᵥ x) = v
    rw [Matrix.mulVec_mulVec]
    exact hx
  · rintro ⟨x, hx⟩
    refine ⟨A *ᵥ x, ?_⟩
    change A *ᵥ x = v at hx
    change observableProjector A C *ᵥ (A *ᵥ x) = v
    rw [Matrix.mulVec_mulVec, projector_reproduces]
    exact hx

omit [Fintype n] [DecidableEq n] in
/-- The factor form of a susceptibility Gram matrix is PSD even if
the synthesis has redundant columns. -/
theorem gram_psd (A : Matrix m n ℝ) : (Aᵀ * A).PosSemidef := by
  simpa using (Matrix.PosSemidef.one (n := m) (R := ℝ)).conjTranspose_mul_mul_same A

end Projection

section Curvature
variable {R : Type*} [Ring R]

def comm (A B : R) : R := A * B - B * A

/-- Algebraic tangent condition obtained by differentiating `P² = P`. -/
theorem tangent_diagonal_zero (P dP : R) (hP : P * P = P)
    (h : dP * P + P * dP = dP) : P * dP * P = 0 := by
  have hh := congrArg (fun X : R => P * X * P) h
  have he : P * (dP * P + P * dP) * P = P * dP * P + P * dP * P := by
    calc
      _ = P * dP * (P * P) + (P * P) * dP * P := by noncomm_ring
      _ = _ := by rw [hP]
  rw [he] at hh
  exact add_right_cancel (show P * dP * P + P * dP * P = 0 + P * dP * P by simpa using hh)

theorem comm_tangent (P A : R) (hP : P * P = P) :
    comm A P * P + P * comm A P = comm A P := by
  unfold comm
  calc
    _ = A * (P * P) - (P * P) * A := by noncomm_ring
    _ = _ := by rw [hP]

/-- Compression of two infinitesimal orbit directions; the sign is fixed
by `dP = [A, P]` and the order `(A, B)`. -/
def projectorCurvature (P A B : R) : R :=
  P * comm (comm A P) (comm B P) * P

theorem projector_curvature_peirce (P A B : R) (hP : P * P = P) :
    projectorCurvature P A B =
      P * B * (1 - P) * A * P - P * A * (1 - P) * B * P := by
  have left (X : R) : P * comm X P = -(P * X * (1 - P)) := by
    unfold comm
    calc
      _ = P * X * P - (P * P) * X := by noncomm_ring
      _ = _ := by rw [hP]; noncomm_ring
  have right (X : R) : comm X P * P = (1 - P) * X * P := by
    unfold comm
    calc
      _ = X * (P * P) - P * X * P := by noncomm_ring
      _ = _ := by rw [hP]; noncomm_ring
  unfold projectorCurvature comm
  -- Keep the intermediate commutators as factors to avoid commuting them.
  change P * ((A * P - P * A) * (B * P - P * B) - (B * P - P * B) * (A * P - P * A)) * P = _
  calc
    _ = (P * comm A P) * (comm B P * P) - (P * comm B P) * (comm A P * P) := by
      unfold comm
      noncomm_ring
    _ = _ := by
      rw [left A, right B, left B, right A]
      have hQ : (1 - P) * (1 - P) = 1 - P := by
        calc
          _ = 1 - P - P + P * P := by noncomm_ring
          _ = _ := by rw [hP]; abel
      calc
        _ = -(P * A * ((1 - P) * (1 - P)) * B * P) + P * B * ((1 - P) * (1 - P)) * A * P := by
          noncomm_ring
        _ = _ := by rw [hQ]; abel

/-- Exact algebraic Maurer--Cartan compression defect. When the full frame
connection is flat, this is the surviving complementary Peirce term. -/
theorem curvature_is_compression_defect (P A B : R) (hP : P * P = P) :
    projectorCurvature P A B = comm (P * A * P) (P * B * P) - P * comm A B * P := by
  rw [projector_curvature_peirce P A B hP]
  unfold comm
  calc
    _ = (P * A * P * B * P - P * B * P * A * P) - P * (A * B - B * A) * P := by noncomm_ring
    _ = (P * A * (P * P) * B * P - P * B * (P * P) * A * P) - P * (A * B - B * A) * P := by
      rw [hP]
    _ = _ := by noncomm_ring

/-- Concrete non-commutativity witness in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem matrix_noncommutative_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨InfoGeometry.Algebra.MatrixNoncommutativity.swapMatrix,
    InfoGeometry.Algebra.MatrixNoncommutativity.tiltedMatrix,
    InfoGeometry.Algebra.MatrixNoncommutativity.swapMatrix_mul_tiltedMatrix_ne⟩

end Curvature
end InfoGeometry.Canonical.SynthesisProjectorCurvature

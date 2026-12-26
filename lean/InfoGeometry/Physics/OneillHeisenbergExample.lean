/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.EquivariantOneillBerezinian

/-!
# O'Neill Heisenberg Example

Explicit 3D left-invariant Heisenberg Levi-Civita connection model verifying the factor-three
O'Neill-Peirce curvature correction with vanishing graded supertrace.
-/

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.OneillHeisenbergExample
open Matrix
open InfoGeometry.Canonical.SynthesisProjectorCurvature

abbrev M := Matrix (Fin 3) (Fin 3) ℝ

/-- Left-invariant Heisenberg Levi-Civita connection matrices in the
orthonormal frame [e0,e1]=e2. The example uses these explicit matrices;
it is not a construction of a smooth Heisenberg group in Lean. -/
def DX : M := !![0,0,0; 0,0,-1/2; 0,1/2,0]
def DY : M := !![0,0,1/2; 0,0,0; -1/2,0,0]
def DZ : M := !![0,1/2,0; -1/2,0,0; 0,0,0]
def P : M := !![1,0,0; 0,1,0; 0,0,0]
def Gamma : M := !![1,0,0; 0,1,0; 0,0,-1]
def F : M := !![0,1/4,0; -1/4,0,0; 0,0,0]
def Rambient : M := comm DX DY - DZ

theorem projector_idem : P*P=P := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [P,Matrix.mul_apply,Fin.sum_univ_succ]

theorem connection_skew :
    DXᵀ= -DX ∧ DYᵀ= -DY ∧ DZᵀ= -DZ := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [DX]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [DY]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [DZ]

theorem peirce_value : projectorCurvature P DX DY=F := by
  rw [projector_curvature_peirce _ _ _ projector_idem]
  ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [P, DX, DY, F, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.of_apply, Fin.sum_univ_three]
      norm_num

theorem full_sectional : Rambient 0 1 = -(3/4 : ℝ) := by
  norm_num [Rambient,InfoGeometry.Canonical.SynthesisProjectorCurvature.comm,DX,DY,DZ,
    Matrix.mul_apply,Matrix.sub_apply,Fin.sum_univ_succ]

theorem compressed_sectional : comm (P*DX*P) (P*DY*P) 0 1 = 0 := by
  norm_num [InfoGeometry.Canonical.SynthesisProjectorCurvature.comm,P,DX,DY,
    Matrix.mul_apply,Matrix.sub_apply,Fin.sum_univ_succ]

theorem peirce_sectional : projectorCurvature P DX DY 0 1 = (1/4 : ℝ) := by
  rw [peirce_value]
  norm_num [F]

theorem factor_three :
    comm (P*DX*P) (P*DY*P) 0 1 =
      Rambient 0 1 + 3*projectorCurvature P DX DY 0 1 := by
  rw [compressed_sectional,full_sectional,peirce_sectional]
  norm_num

/-- Non-commutativity witness for the Heisenberg connection matrices (`DX * DY ≠ DY * DX`). -/
theorem connection_noncomm : DX * DY ≠ DY * DX := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  norm_num [DX, DY, Matrix.mul_apply, Fin.sum_univ_succ] at h01

/-- Nonzero sectional correction with vanishing graded determinant trace.
Curvature may survive without a local first determinant-line trace. -/
theorem graded_trace_zero :
    InfoGeometry.Canonical.ProjectorChernWeilBianchi.supertrace
      Gamma (projectorCurvature P DX DY) = 0 := by
  rw [peirce_value]
  norm_num [InfoGeometry.Canonical.ProjectorChernWeilBianchi.supertrace,
    Gamma,F,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ]

end InfoGeometry.Physics.OneillHeisenbergExample

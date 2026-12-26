/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample
open InfoGeometry.Canonical
open InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
open DrazinPeirceSpectralResolvent Matrix

abbrev M := Matrix (Fin 5) (Fin 5) ℝ

def d : M := !![0,1,0,0,0; 0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,1; 0,0,0,0,0]
def δ : M := !![0,0,0,0,0; 0,0,1,0,0; 0,0,0,0,0; 0,0,0,0,0; 0,0,0,1,0]
def Γ : M := diagonal ![1,-1,1,1,-1]
def G : M := !![0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,1; 0,0,0,1,0]
def P : M := diagonal ![0,0,0,1,1]
def Q : M := diagonal ![1,1,1,0,0]
def N : M := !![0,1,0,0,0; 0,0,1,0,0; 0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0]
def A : M := !![0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0; 1,0,0,0,0; 0,0,0,0,0]
def B : M := !![0,0,0,0,0; 0,0,0,0,0; 0,0,0,1,0; 0,0,0,0,0; 0,0,0,0,0]
def W : M := !![0,0,0,0,0; 0,0,0,0,0; 1,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0]
def D2 : M := !![0,0,1,0,0; 0,0,0,0,0; 0,0,0,0,0; 0,0,0,1,0; 0,0,0,0,1]
def N2 : M := !![0,0,1,0,0; 0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0]

theorem d_sq : d*d=0 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [d,Matrix.mul_apply,Fin.sum_univ_succ]
theorem d_delta_noncomm : d * δ ≠ δ * d := by
  intro h
  have h02 := congrFun (congrFun h 0) 2
  norm_num [d, δ, Matrix.mul_apply, Fin.sum_univ_succ] at h02
theorem A_B_noncomm : A * B ≠ B * A := by
  intro h
  have h20 := congrFun (congrFun h 2) 0
  norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_succ] at h20
theorem δ_sq : δ*δ=0 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [δ,Matrix.mul_apply,Fin.sum_univ_succ]
theorem Γ_sq : Γ*Γ=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Γ,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.one_apply,Fin.sum_univ_succ]
theorem Γ_d : Γ*d= -(d*Γ) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Γ,d,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.vecMul_diagonal,Fin.sum_univ_succ]
theorem Γ_δ : Γ*δ= -(δ*Γ) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Γ,δ,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.vecMul_diagonal,Fin.sum_univ_succ]
theorem DG : (d+δ)*G=P := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [d,δ,G,P,Matrix.add_apply,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.vecMul_diagonal,Fin.sum_univ_succ]
theorem GD : G*(d+δ)=P := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [d,δ,G,P,Matrix.add_apply,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.vecMul_diagonal,Fin.sum_univ_succ]
theorem PG : P*G=G := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [G,P,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.vecMul_diagonal,Fin.sum_univ_succ]
theorem DD : (d+δ)*(d+δ)=D2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [d,δ,D2,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ]
theorem D2D : D2*(d+δ)=G := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [d,δ,D2,G,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ]

def cert : DrazinWitness (d+δ) where
  inverse := G
  index := 3
  commute := DG.trans GD.symm
  reflexive := by rw [GD,PG]
  power := by
    rw [show (3:ℕ)+1=4 by decide,pow_succ (d+δ) 3,pow_succ (d+δ) 2,pow_two,DD,D2D,GD,PG]

def triple : ChiralHodgeDrazinTriple (Fin 5) := ⟨d,δ,Γ,d_sq,δ_sq,Γ_sq,Γ_d,Γ_δ,cert⟩

theorem triple_P : triple.P=P := DG
theorem triple_Q : triple.Q=Q := by
  change 1-(d+δ)*G=Q
  rw [DG]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [P,Q,Matrix.sub_apply,Matrix.diagonal_apply,Matrix.one_apply]
theorem triple_N : triple.N=N := by
  unfold ChiralHodgeDrazinTriple.N
  rw [triple_Q]
  change (d+δ)*Q=N
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [d,δ,Q,N,Matrix.add_apply,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.vecMul_diagonal,Fin.sum_univ_succ]
theorem A_even : Commute triple.Γ A := by
  change Γ*A=A*Γ
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Γ,A,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.vecMul_diagonal,Fin.sum_univ_succ]
theorem B_even : Commute triple.Γ B := by
  change Γ*B=B*Γ
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Γ,B,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.vecMul_diagonal,Fin.sum_univ_succ]
theorem curvature_W : triple.peirceCurvature A B=W := by
  rw [ChiralHodgeDrazinTriple.peirceCurvature_eq,triple_P,triple_Q]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [P,Q,A,B,W,Matrix.sub_apply,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.vecMul_diagonal,Fin.sum_univ_succ]
theorem NN : N*N=N2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [N,N2,Matrix.mul_apply,Fin.sum_univ_succ]

theorem graded_residue_zero : chiralCurvatureMoment triple A B 0=0 := by
  unfold chiralCurvatureMoment
  rw [curvature_W,pow_zero,mul_one,triple_Q]
  change (Γ*W*Q).trace=0
  norm_num [Γ,W,Q,Matrix.trace,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.vecMul_diagonal,Fin.sum_univ_succ]

theorem graded_first_zero : chiralCurvatureMoment triple A B 1=0 :=
  chiral_curvature_odd_zero triple A B A_even B_even 0

/-- A nonzero higher even chiral moment survives despite zero curvature residue. -/
theorem graded_second_nonzero : chiralCurvatureMoment triple A B 2=1 := by
  unfold chiralCurvatureMoment
  rw [curvature_W,triple_N,pow_two,NN,triple_Q]
  change (Γ*W*N2*Q).trace=1
  norm_num [Γ,W,N2,Q,Matrix.trace,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.vecMul_diagonal,Fin.sum_univ_succ]

theorem graded_triple_pole (z : ℝ) :
    (triple.Γ*triple.peirceCurvature A B*radicalResolvent triple.D triple.D_D z).trace=z⁻¹^3 := by
  rw [chiral_curvature_resolvent]
  change (∑ j ∈ Finset.range 3,z⁻¹^(j+1)*chiralCurvatureMoment triple A B j)=_
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,
    graded_residue_zero,graded_first_zero,graded_second_nonzero]
  ring

end InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample

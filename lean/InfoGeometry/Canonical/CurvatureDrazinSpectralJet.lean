/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.DrazinDiracJet
import InfoGeometry.Canonical.PeirceSpectralSurvival

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.CurvatureDrazinSpectralJet
open Matrix DrazinPeirceSpectralResolvent DrazinDiracJet
open KleinEquivariantMaurerCartan KleinPinSpectralEquivariance
open GradedModularKuboCurvature SouriauMaurerCartanQuantization
open scoped SchwartzMap BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Observable Laurent coefficients on the Drazin radical. -/
def moment (G : Matrix ι ι ℝ) (D : DrazinWitness G) (W : Matrix ι ι ℝ) (j : ℕ) : ℝ :=
  (W*(G*D.radical)^j*D.radical).trace

def weightedJet (G : Matrix ι ι ℝ) (D : DrazinWitness G) (W : Matrix ι ι ℝ) : 𝓢'(ℝ, ℂ) :=
  jet (fun j => (moment G D W j : ℂ)) (D.index+1)

theorem weightedJet_apply (G : Matrix ι ι ℝ) (D : DrazinWitness G)
    (W : Matrix ι ι ℝ) (f : 𝓢(ℝ, ℂ)) :
    weightedJet G D W f =
      ∑ j ∈ Finset.range (D.index+1), (moment G D W j : ℂ) *
        (testDerivative j f 0 / (j.factorial : ℂ)) :=
  jet_apply _ _ _

theorem weighted_moment_transport (U : (Matrix ι ι ℝ)ˣ) (G : Matrix ι ι ℝ)
    (D : DrazinWitness G) (W : Matrix ι ι ℝ) (j : ℕ) :
    moment (transport U G) (transportDrazin U G D) (transport U W) j = moment G D W j := by
  unfold moment
  rw [transported_radical, transport_product, ← transport_pow, transport_product, transport_product]
  unfold transport
  exact Matrix.trace_units_conj' U _

theorem weightedJet_transport (U : (Matrix ι ι ℝ)ˣ) (G : Matrix ι ι ℝ)
    (D : DrazinWitness G) (W : Matrix ι ι ℝ) :
    weightedJet (transport U G) (transportDrazin U G D) (transport U W) = weightedJet G D W := by
  unfold weightedJet
  change jet (fun j => (moment (transport U G) (transportDrazin U G D) (transport U W) j : ℂ)) (D.index+1) =
    jet (fun j => (moment G D W j : ℂ)) (D.index+1)
  simp only [weighted_moment_transport]

/-- Native Peirce curvature as the observable, not an arbitrary spectral weight. -/
def curvatureJet (G : Matrix ι ι ℝ) (D : DrazinWitness G) (A B : Matrix ι ι ℝ) : 𝓢'(ℝ, ℂ) :=
  weightedJet G D (compressedCurvature D.radical A B)

theorem curvatureJet_transport (U : (Matrix ι ι ℝ)ˣ) (G : Matrix ι ι ℝ)
    (D : DrazinWitness G) (A B : Matrix ι ι ℝ) :
    curvatureJet (transport U G) (transportDrazin U G D) (transport U A) (transport U B) =
      curvatureJet G D A B := by
  unfold curvatureJet
  rw [transported_radical, transport_compressed_curvature, weightedJet_transport]

/-- The weighted Laurent resolvent has every jet coefficient, not just its residue. -/
theorem weighted_radical_resolvent (G : Matrix ι ι ℝ) (D : DrazinWitness G)
    (W : Matrix ι ι ℝ) (z : ℝ) :
    (W*radicalResolvent G D z).trace =
      ∑ j ∈ Finset.range (D.index+1), (z⁻¹)^(j+1) * moment G D W j := by
  let N := G*D.radical
  have hcomm : Commute D.radical N := by
    exact D.radical_commutes.symm.mul_right (Commute.refl _)
  have hQ (j : ℕ) : D.radical * N^j * D.radical = N^j * D.radical := by
    rw [(hcomm.pow_right j).eq, mul_assoc, D.radical_idempotent]
  unfold radicalResolvent nilpotentResolvent
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [smul_pow, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul]
  rw [show W * (D.radical * N^j * D.radical) = W * (N^j * D.radical) by rw [hQ]]
  simp [moment, N, pow_succ, mul_assoc, mul_comm, mul_left_comm]

/-- The weighted Laurent resolvent is exactly a distributional evaluation
for any Schwartz test with the required finite Taylor jet. -/
theorem weightedJet_resolvent (G : Matrix ι ι ℝ) (D : DrazinWitness G)
    (W : Matrix ι ι ℝ) (z : ℝ) (f : 𝓢(ℝ, ℂ))
    (hf : ∀ j < D.index+1, testDerivative j f 0 / (j.factorial : ℂ) =
      (((z⁻¹)^(j+1) : ℝ) : ℂ)) :
    weightedJet G D W f = ((W*radicalResolvent G D z).trace : ℂ) := by
  rw [weightedJet_apply, weighted_radical_resolvent]
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  rw [hf j (Finset.mem_range.mp hj)]
  push_cast
  ring

/-- If the weight commutes with the nilpotent generator, every nonconstant
weighted moment vanishes by nilpotence. -/
theorem commuting_weight_higher_moment (G : Matrix ι ι ℝ) (D : DrazinWitness G)
    (W : Matrix ι ι ℝ) (j : ℕ) (hj : j ≠ 0)
    (hW : Commute W (G*D.radical)) :
    moment G D W j = 0 := by
  let N := G*D.radical
  have hN : IsNilpotent N := D.radical_operator_nilpotent
  have hQ : N^j*D.radical=N^j := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [pow_succ, mul_assoc]
    simp [N, mul_assoc, D.radical_idempotent]
  unfold moment
  change (W*N^j*D.radical).trace=0
  rw [mul_assoc, hQ]
  exact (Matrix.isNilpotent_trace_of_isNilpotent
    ((hW.pow_right j).isNilpotent_mul_left (hN.pow_of_pos hj))).eq_zero

/-! Concrete obstruction: a true Peirce curvature probe detects a
second-order pole invisible to the scalar determinant. -/
namespace Example
abbrev M := Matrix (Fin 3) (Fin 3) ℝ

def G : M := !![0,1,0; 0,0,0; 0,0,1]
def S : M := !![0,0,0; 0,0,0; 0,0,1]
def N : M := !![0,1,0; 0,0,0; 0,0,0]
def Q : M := !![1,0,0; 0,1,0; 0,0,0]
def A : M := !![0,0,0; 0,0,0; 1,0,0]
def B : M := !![0,0,0; 0,0,1; 0,0,0]
def W : M := !![0,0,0; 1,0,0; 0,0,0]

theorem GS : G*S=S := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [G,S,Matrix.mul_apply,Fin.sum_univ_succ]
theorem SG : S*G=S := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [G,S,Matrix.mul_apply,Fin.sum_univ_succ]
theorem SS : S*S=S := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [S,Matrix.mul_apply,Fin.sum_univ_succ]
theorem GG : G*G=S := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [G,S,Matrix.mul_apply,Fin.sum_univ_succ]
theorem AB_noncomm : A * B ≠ B * A := by
  intro h
  have hh := congrArg (fun X : M => X 1 0) h
  norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_succ] at hh

def cert : DrazinWitness G where
  inverse := S
  index := 2
  commute := GS.trans SG.symm
  reflexive := by rw [SG,SS]
  power := by rw [show (2:ℕ)+1=3 by decide, pow_succ G 2, pow_two, GG, SG, SS]

theorem radical_eq : cert.radical=Q := by
  change 1-G*S=Q
  rw [GS]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [S,Q,Matrix.sub_apply,Matrix.one_apply]

theorem nilpart_eq : G*cert.radical=N := by
  rw [radical_eq]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [G,Q,N,Matrix.mul_apply,Fin.sum_univ_succ]

theorem curvature_eq : compressedCurvature cert.radical A B = W := by
  rw [peirce_curvature _ _ _ cert.radical_idempotent, radical_eq]
  have hS : 1-Q=S := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [S,Q,Matrix.sub_apply,Matrix.one_apply]
  have hQB : Q*B=B := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q,B,Matrix.mul_apply,Fin.sum_univ_succ]
  have hBS : B*S=B := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B,S,Matrix.mul_apply,Fin.sum_univ_succ]
  have hBA : B*A=W := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B,A,W,Matrix.mul_apply,Fin.sum_univ_succ]
  have hWQ : W*Q=W := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [W,Q,Matrix.mul_apply,Fin.sum_univ_succ]
  have hQA : Q*A=0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q,A,Matrix.mul_apply,Fin.sum_univ_succ]
  rw [hS,hQB,hBS,hBA,hWQ,hQA]
  simp

theorem curvature_detects_nilpotent :
    moment G cert (compressedCurvature cert.radical A B) 1 = 1 := by
  rw [curvature_eq, moment, pow_one, nilpart_eq, radical_eq]
  norm_num [W,N,Q,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ]

theorem curvature_residue_zero :
    moment G cert (compressedCurvature cert.radical A B) 0 = 0 := by
  rw [curvature_eq, moment, pow_zero, mul_one, radical_eq]
  norm_num [W,Q,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ]

theorem curvature_second_moment_zero :
    moment G cert (compressedCurvature cert.radical A B) 2 = 0 := by
  rw [curvature_eq, moment, nilpart_eq, radical_eq, pow_two]
  norm_num [W,N,Q,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ]

theorem curvature_double_pole (z : ℝ) :
    (compressedCurvature cert.radical A B * radicalResolvent G cert z).trace = z⁻¹^2 := by
  rw [weighted_radical_resolvent]
  change (∑ j ∈ Finset.range 3, z⁻¹^(j+1) * moment G cert (compressedCurvature cert.radical A B) j)=_
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    curvature_residue_zero, curvature_detects_nilpotent, curvature_second_moment_zero]
  ring

theorem determinant_invisible (z : ℝ) :
    GradedSpectralResolvent.spectralDet G z = GradedSpectralResolvent.spectralDet S z := by
  norm_num [GradedSpectralResolvent.spectralDet, GradedSpectralResolvent.pencil,
    Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, G, S]

theorem unweighted_simple_pole (z : ℝ) :
    (radicalResolvent G cert z).trace = 2*z⁻¹ := by
  rw [radical_resolvent_trace, radical_eq]
  norm_num [Q, Matrix.trace, Fin.sum_univ_succ]
  ring

end Example

end InfoGeometry.Canonical.CurvatureDrazinSpectralJet

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.GradedModularKuboCurvature
import InfoGeometry.Canonical.ToddMaurerCartanCurvature
import Mathlib.LinearAlgebra.Matrix.SchurComplement

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.PeirceSpectralSurvival
open Matrix GradedSpectralResolvent SouriauMaurerCartanQuantization
open GradedModularKuboCurvature

section Algebra
variable {R : Type*} [Ring R]

/-- The diagonal compression is multiplicative exactly when the cross term vanishes. -/
theorem compression_product_defect (P A B : R) (hP : P*P=P) :
    P*(A*B)*P - (P*A*P)*(P*B*P) = P*A*(1-P)*B*P := by
  calc
    _ = P*(A*B)*P - P*A*(P*P)*B*P := by noncomm_ring
    _ = _ := by rw [hP]; noncomm_ring

theorem compression_multiplicative_iff (P A B : R) (hP : P*P=P) :
    P*(A*B)*P = (P*A*P)*(P*B*P) ↔ P*A*(1-P)*B*P=0 := by
  rw [← compression_product_defect P A B hP, sub_eq_zero]

theorem compression_curvature_defect (P A B : R) (hP : P*P=P) :
    P*SouriauMaurerCartanQuantization.comm A B*P - SouriauMaurerCartanQuantization.comm (P*A*P) (P*B*P) =
      P*A*(1-P)*B*P-P*B*(1-P)*A*P := by
  have ha := compression_product_defect P A B hP
  have hb := compression_product_defect P B A hP
  unfold SouriauMaurerCartanQuantization.comm
  calc
    _ = (P*(A*B)*P-(P*A*P)*(P*B*P)) -
        (P*(B*A)*P-(P*B*P)*(P*A*P)) := by noncomm_ring
    _ = _ := by rw [ha,hb]

theorem complementary_blocks_reconstruct (P A : R) :
    P*A*P + P*A*(1-P) + (1-P)*A*P + (1-P)*A*(1-P) = A := by noncomm_ring

end Algebra

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Exact elimination of the discarded sector using its certified inverse. -/
def effectiveBlock (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ)
    (D : Matrix κ κ ℝ) (cert : InverseCertificate D) : Matrix ι ι ℝ :=
  A-B*cert.inverse*C

theorem schur_spectral_factor (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ)
    (D : Matrix κ κ ℝ) (cert : InverseCertificate D) :
    (Matrix.fromBlocks A B C D).det = D.det * (effectiveBlock A B C D cert).det := by
  letI : Invertible D := ⟨cert.inverse,cert.left,cert.right⟩
  exact Matrix.det_fromBlocks₂₂ A B C D

/-- Coupling to the discarded block changes the effective resolvent;
the retained corner equation uses the Schur complement. -/
theorem schur_retained_resolvent (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ)
    (D : Matrix κ κ ℝ) (cert : InverseCertificate D)
    (X : Matrix ι ι ℝ) (Y : Matrix κ ι ℝ)
    (h₁ : A*X+B*Y=1) (h₂ : C*X+D*Y=0) :
    effectiveBlock A B C D cert * X = 1 := by
  have hy : cert.inverse*C*X+Y=0 := by
    have hh := congrArg (fun M => cert.inverse*M) h₂
    simpa [Matrix.mul_add, ← Matrix.mul_assoc,cert.left] using hh
  have hY : Y = -(cert.inverse*C*X) := by
    exact eq_neg_of_add_eq_zero_right hy
  rw [hY] at h₁
  unfold effectiveBlock
  rw [Matrix.sub_mul]
  simpa [Matrix.mul_neg, sub_eq_add_neg, Matrix.mul_assoc] using h₁

/-- Compression loses spectrum even for symmetric two-dimensional operators. -/
def retained : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,0]
def coupled : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]

theorem retained_idempotent : retained*retained=retained := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [retained, Matrix.mul_apply, Fin.sum_univ_two]

/-- Non-commutativity witness confirming `Matrix (Fin 2) (Fin 2) ℝ` is genuinely non-commutative. -/
theorem peirce_mat2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨retained, coupled, ?_⟩
  intro h
  have hh := congrFun (congrFun h 0) 1
  norm_num [retained, coupled, Matrix.mul_apply, Fin.sum_univ_two] at hh

theorem compression_loses_spectrum :
    retained*coupled*retained = retained*0*retained ∧
      spectralDet coupled 0 ≠ spectralDet (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [retained,coupled, Matrix.mul_apply, Fin.sum_univ_two]
  · norm_num [spectralDet,pencil,coupled,Matrix.det_fin_two,Matrix.neg_apply]

/-- A nonzero nilpotent and the zero matrix have the same determinant pencil,
but the former retains a Jordan coupling. -/
def jordan : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;0,0]

theorem jordan_square_zero : jordan*jordan=0 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [jordan, Matrix.mul_apply, Fin.sum_univ_two]

theorem jordan_spectrum_loses_data (z : ℝ) :
    jordan ≠ 0 ∧ spectralDet jordan z = spectralDet (0 : Matrix (Fin 2) (Fin 2) ℝ) z := by
  constructor
  · intro h
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    norm_num [jordan] at hh
  · have hn : IsNilpotent jordan := ⟨2, by rw [pow_two,jordan_square_zero]⟩
    rw [DrazinPeirceSpectralResolvent.nilpotent_spectralDet _ hn,
      DrazinPeirceSpectralResolvent.nilpotent_spectralDet _ (show IsNilpotent (0 : Matrix (Fin 2) (Fin 2) ℝ) from ⟨1, by simp⟩)]
    
end InfoGeometry.Canonical.PeirceSpectralSurvival

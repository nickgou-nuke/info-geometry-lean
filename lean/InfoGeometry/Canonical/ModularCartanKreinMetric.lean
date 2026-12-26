/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Tactic
import InfoGeometry.Canonical.ModularCartanHodgePeirce
import InfoGeometry.Canonical.SynthesisFaithfulnessCriterion

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ModularCartanKreinMetric
open Matrix ModularCartanHodgePeirce FaithfulModularDrazin
open ModularLogarithmicMean SouriauMaurerCartanQuantization
open DrazinPeirceSpectralResolvent SynthesisFaithfulnessCriterion
open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℝ

/-- Adjoint in the positive eigenframe metric diag(w).
The ratio weights here are the induced endomorphism metric, not the
original Kubo form on the density observables. -/
def sharp (w : n → ℝ) (X : Mat) : Mat :=
  diagonal (fun i => (w i)⁻¹)*Xᵀ*diagonal w

def kreinGram (w : n → ℝ) (X Y : Mat) : ℝ :=
  ∑ j, ∑ i, (w i/w j)*X i j*Y i j

theorem sharp_apply (w : n → ℝ) (X : Mat) (i j : n) :
    sharp w X i j=(w j/w i)*X j i := by
  simp only [sharp,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.transpose_apply]
  rw [div_eq_mul_inv]
  ring

theorem gram_trace (w : n → ℝ) (X Y : Mat) :
    kreinGram w X Y=(sharp w X*Y).trace := by
  unfold kreinGram Matrix.trace
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.diag_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [sharp_apply]

theorem gram_symm (w : n → ℝ) (X Y : Mat) :
    kreinGram w X Y=kreinGram w Y X := by
  unfold kreinGram
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem gram_zero (w : n → ℝ) : kreinGram w 0 0=0 := by simp [kreinGram]

theorem gram_neg_right (w : n → ℝ) (X Y : Mat) :
    kreinGram w X (-Y)= -kreinGram w X Y := by
  simp only [kreinGram,Matrix.neg_apply,mul_neg,Finset.sum_neg_distrib]

theorem gram_nonneg (w : n → ℝ) (hw : ∀ i, 0<w i) (X : Mat) :
    0≤kreinGram w X X := by
  unfold kreinGram
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro i _
  rw [mul_assoc]
  exact mul_nonneg (div_pos (hw i) (hw j)).le (mul_self_nonneg _)

theorem gram_pos (w : n → ℝ) (hw : ∀ i, 0<w i) (X : Mat) (hX : X≠0) :
    0<kreinGram w X X := by
  have he : ∃ i j, X i j≠0 := by
    by_contra hn
    push_neg at hn
    apply hX
    ext i j
    simp [hn i j]
  obtain ⟨i,j,hij⟩ := he
  have hterm : 0<(w i/w j)*X i j*X i j := by
    rw [mul_assoc]
    exact mul_pos (div_pos (hw i) (hw j)) (mul_self_pos.mpr hij)
  have hn (a b : n) : 0 ≤ (w a/w b)*X a b*X a b := by
    rw [mul_assoc]
    exact mul_nonneg (div_pos (hw a) (hw b)).le (mul_self_nonneg _)
  have hinner : 0<∑ a, (w a/w j)*X a j*X a j :=
    lt_of_lt_of_le hterm (Finset.single_le_sum (fun a _ => hn a j) (Finset.mem_univ i))
  exact lt_of_lt_of_le hinner
    (Finset.single_le_sum (fun b _ => Finset.sum_nonneg (fun a _ => hn a b)) (Finset.mem_univ j))

theorem gram_kernel (w : n → ℝ) (hw : ∀ i,0<w i) (X : Mat) :
    kreinGram w X X=0 ↔ X=0 := by
  constructor
  · intro h
    by_contra hn
    exact (ne_of_gt (gram_pos w hw X hn)) h
  · rintro rfl
    exact gram_zero w

theorem sharp_skew (w : n → ℝ) (hw : ∀ i,0<w i) (F : Mat)
    (hF : MetricSkew (diagonal w) F) : sharp w F= -F := by
  unfold MetricSkew at hF
  ext i j
  have h := congrArg (fun M : Mat => M i j) hF
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.transpose_apply,
    Matrix.neg_apply] at h
  rw [sharp_apply,Matrix.neg_apply]
  field_simp [ne_of_gt (hw i)] <;> linarith

/-- Quadratic curvature readout: the *negative* trace of the pointwise
square is a positive energy for metric-skew curvature. This is not
the evaluation of a Chern--Weil four-form on repeated directions. -/
theorem skew_square_energy (w : n → ℝ) (hw : ∀ i,0<w i) (F : Mat)
    (hF : MetricSkew (diagonal w) F) :
    kreinGram w F F= -(F*F).trace := by
  rw [gram_trace,sharp_skew w hw F hF,Matrix.neg_mul,Matrix.trace_neg]

theorem skew_square_nonneg (w : n → ℝ) (hw : ∀ i,0<w i) (F : Mat)
    (hF : MetricSkew (diagonal w) F) : 0≤ -(F*F).trace := by
  rw [← skew_square_energy w hw F hF]
  exact gram_nonneg w hw F

theorem skew_square_zero_iff (w : n → ℝ) (hw : ∀ i,0<w i) (F : Mat)
    (hF : MetricSkew (diagonal w) F) : -(F*F).trace=0 ↔ F=0 := by
  rw [← skew_square_energy w hw F hF,gram_kernel w hw]

/-- Endomorphism metric induced by the exact logarithmic-mean susceptibility. -/
def kuboWeight (p : n → ℝ) (ij : Mode n) : ℝ :=
  logMean (p ij.1) (p ij.2)

theorem kuboWeight_pos (p : n → ℝ) (hp : ∀ i,0<p i) (ij : Mode n) :
    0<kuboWeight p ij := logMean_pos (hp ij.2)

theorem modular_curvature_energy (p : n → ℝ) (hp : ∀ i,0<p i)
    (A B : Matrix (Mode n) (Mode n) ℝ)
    (hA : MetricSkew (kuboMatrix p) A) (hB : MetricSkew (kuboMatrix p) B) :
    let F := compressedCurvature (generatorDrazin p).stable A B
    kreinGram (kuboWeight p) F F= -(F*F).trace ∧
      (0≤ -(F*F).trace) ∧ (-(F*F).trace=0 ↔ F=0) := by
  dsimp only
  have h := metric_curvature_skew _ _ A B (generatorDrazin p).stable_idempotent
    (kubo_metric_symmetric p) (modular_stable_metric_selfadjoint p) hA hB
  exact ⟨skew_square_energy _ (kuboWeight_pos p hp) _ h,
    skew_square_nonneg _ (kuboWeight_pos p hp) _ h,
    skew_square_zero_iff _ (kuboWeight_pos p hp) _ h⟩

/-- A genuine fundamental symmetry is a metric-preserving involution.
It is independent of the chiral grading unless compatibility is supplied. -/
structure FundamentalSymmetry (w : n → ℝ) where
  J : Mat →ₗ[ℝ] Mat
  invol : ∀ X,J (J X)=X
  isometry : ∀ X Y,kreinGram w (J X) (J Y)=kreinGram w X Y

/-- Concrete one-mode fundamental symmetry: the identity preserves the
positive one-mode Krein pairing and is involutive. -/
def oneModeFundamentalSymmetry :
    FundamentalSymmetry (fun _ : Fin 1 => (1 : ℝ)) where
  J := LinearMap.id
  invol := by intro X; rfl
  isometry := by intro X Y; rfl

namespace FundamentalSymmetry
variable {w : n → ℝ} (K : FundamentalSymmetry w)

def indefinite (X Y : Mat) : ℝ := kreinGram w X (K.J Y)

theorem indefinite_symm (X Y : Mat) : K.indefinite X Y=K.indefinite Y X := by
  unfold indefinite
  have h := K.isometry X (K.J Y)
  rw [K.invol] at h
  exact h.symm.trans (gram_symm w (K.J X) Y)

theorem positive_restoration (X Y : Mat) :
    K.indefinite X (K.J Y)=kreinGram w X Y := by rw [indefinite,K.invol]

theorem even_energy (X : Mat) (hX : K.J X=X) :
    K.indefinite X X=kreinGram w X X := by rw [indefinite,hX]

theorem odd_energy (X : Mat) (hX : K.J X= -X) :
    K.indefinite X X= -kreinGram w X X := by rw [indefinite,hX,gram_neg_right]

theorem mixed_orthogonal (X Y : Mat) (hx : K.J X=X) (hy : K.J Y= -Y) :
    kreinGram w X Y=0 := by
  have h := K.isometry X Y
  rw [hx,hy,gram_neg_right] at h
  linarith

theorem odd_strict_negative (hw : ∀ i,0<w i) (X : Mat) (hx : K.J X= -X)
    (hne : X≠0) : K.indefinite X X<0 := by
  rw [K.odd_energy X hx]
  have h := gram_pos w hw X hne
  linarith

end FundamentalSymmetry

/-- Relative faithfulness on the odd sector is essential: a positive
untwisted metric alone imposes no spectral reflection constraint. -/
theorem twisted_energy_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (w : n → ℝ) (hw : ∀ i,0<w i) (S : V →ₗ[ℝ] Mat)
    (T : V →ₗ[ℝ] V) (hT : ∀ v,T (T v)=v) (hf : Transverse S T) :
    (∀ v,0≤twisted (kreinGram w) S T v) ↔ T=LinearMap.id :=
  transverse_twisted_nonneg_iff (kreinGram w) (gram_zero w) (gram_neg_right w)
    (gram_pos w hw) S T hT hf

end InfoGeometry.Canonical.ModularCartanKreinMetric
end

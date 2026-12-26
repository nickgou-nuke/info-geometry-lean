/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.KuboMoriBogoliubovPositiveForm
import InfoGeometry.Canonical.SynthesisFaithfulnessCriterion
import Mathlib.Basic.Complex.Basic

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.HermitianBKMSynthesis
open KuboMoriBogoliubov
open InfoGeometry.Canonical.SynthesisFaithfulnessCriterion
open scoped BigOperators Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

def reMatrix (X : Matrix n n ℂ) : Matrix n n ℝ :=
  Matrix.of fun i j => (X i j).re

def imMatrix (X : Matrix n n ℂ) : Matrix n n ℝ :=
  Matrix.of fun i j => (X i j).im

/-- Realification of the faithful real BKM owner, retaining every complex
matrix entry and its imaginary part. -/
def realBKM (rho : FaithfulDensityState n) (X Y : Matrix n n ℂ) : ℝ :=
  rho.bkmInnerProduct (reMatrix X) (reMatrix Y) +
  rho.bkmInnerProduct (imMatrix X) (imMatrix Y)

/-- Hermitian extension, conjugate-linear in its first argument. -/
def hermitianBKM (rho : FaithfulDensityState n) (X Y : Matrix n n ℂ) : ℂ :=
  ⟨realBKM rho X Y,
    rho.bkmInnerProduct (reMatrix X) (imMatrix Y) -
    rho.bkmInnerProduct (imMatrix X) (reMatrix Y)⟩

theorem hermitian_re (rho : FaithfulDensityState n) (X Y : Matrix n n ℂ) :
    (hermitianBKM rho X Y).re = realBKM rho X Y := rfl

theorem hermitian_entry_sum (rho : FaithfulDensityState n) (X Y : Matrix n n ℂ) :
    hermitianBKM rho X Y =
      ∑ i, ∑ j, star (X j i) * Y j i * (rho.bkmWeight i j : ℂ) := by
  apply Complex.ext
  · simp only [hermitianBKM, realBKM, FaithfulDensityState.bkmInnerProduct,
      reMatrix, imMatrix, Matrix.of_apply, Complex.re_sum, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp only [hermitianBKM, FaithfulDensityState.bkmInnerProduct,
      reMatrix, imMatrix, Matrix.of_apply, Complex.im_sum, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem hermitian_symm (rho : FaithfulDensityState n) (X Y : Matrix n n ℂ) :
    hermitianBKM rho X Y = star (hermitianBKM rho Y X) := by
  apply Complex.ext
  · change realBKM rho X Y = realBKM rho Y X
    unfold realBKM
    rw [rho.bkm_metric_symmetry (reMatrix X) (reMatrix Y),
      rho.bkm_metric_symmetry (imMatrix X) (imMatrix Y)]
  · change _ = -(rho.bkmInnerProduct (reMatrix Y) (imMatrix X) -
        rho.bkmInnerProduct (imMatrix Y) (reMatrix X))
    change rho.bkmInnerProduct (reMatrix X) (imMatrix Y) -
      rho.bkmInnerProduct (imMatrix X) (reMatrix Y) = _
    rw [rho.bkm_metric_symmetry (reMatrix Y) (imMatrix X),
      rho.bkm_metric_symmetry (imMatrix Y) (reMatrix X)]
    ring

theorem hermitian_add_right (rho : FaithfulDensityState n) (X Y Z : Matrix n n ℂ) :
    hermitianBKM rho X (Y+Z) = hermitianBKM rho X Y + hermitianBKM rho X Z := by
  simp only [hermitian_entry_sum,Matrix.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

theorem hermitian_smul_right (rho : FaithfulDensityState n) (X Y : Matrix n n ℂ) (a : ℂ) :
    hermitianBKM rho X (a • Y) = a * hermitianBKM rho X Y := by
  simp only [hermitian_entry_sum,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_assoc, mul_left_comm]

theorem hermitian_smul_left (rho : FaithfulDensityState n) (X Y : Matrix n n ℂ) (a : ℂ) :
    hermitianBKM rho (a • X) Y = star a * hermitianBKM rho X Y := by
  calc
    _ = star (hermitianBKM rho Y (a • X)) := hermitian_symm rho _ _
    _ = star a * star (hermitianBKM rho Y X) := by
      rw [hermitian_smul_right,star_mul,mul_comm]
    _ = _ := by rw [← hermitian_symm rho X Y]

theorem realBKM_zero (rho : FaithfulDensityState n) : realBKM rho 0 0 = 0 := by
  simp [realBKM, reMatrix, imMatrix, FaithfulDensityState.bkmInnerProduct]

theorem realBKM_neg_right (rho : FaithfulDensityState n) (X Y : Matrix n n ℂ) :
    realBKM rho X (-Y) = -realBKM rho X Y := by
  have hr : reMatrix (-Y) = -reMatrix Y := by ext i j; simp [reMatrix]
  have hi : imMatrix (-Y) = -imMatrix Y := by ext i j; simp [imMatrix]
  unfold realBKM
  rw [hr, hi]
  simp only [← neg_one_smul ℝ (reMatrix Y), ← neg_one_smul ℝ (imMatrix Y),
    rho.bkmInnerProduct_smul_right, smul_eq_mul, neg_one_mul]
  ring

theorem realBKM_pos (rho : FaithfulDensityState n) (X : Matrix n n ℂ) (hx : X ≠ 0) :
    0 < realBKM rho X X := by
  have hr := rho.bkmInnerProduct_nonneg (reMatrix X)
  have hi := rho.bkmInnerProduct_nonneg (imMatrix X)
  unfold realBKM
  by_cases h : reMatrix X = 0
  · have him : imMatrix X ≠ 0 := by
      intro hz
      apply hx
      ext i j
      apply Complex.ext
      · exact congrArg (fun M : Matrix n n ℝ => M i j) h
      · exact congrArg (fun M : Matrix n n ℝ => M i j) hz
    exact add_pos_of_nonneg_of_pos hr (rho.bkmInnerProduct_pos _ him)
  · exact add_pos_of_pos_of_nonneg (rho.bkmInnerProduct_pos _ h) hi

/-- The noncommutative susceptibility in a faithful density eigenframe,
on all complex observables, including off-diagonal entries. -/
def kuboAction (rho : FaithfulDensityState n) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := Matrix.of fun i j => (rho.bkmWeight j i : ℂ)*X i j
  map_add' X Y := by
    ext i j
    simp [mul_add]
  map_smul' a X := by
    ext i j
    simp [mul_left_comm]

theorem hermitian_eq_trace (rho : FaithfulDensityState n) (X Y : Matrix n n ℂ) :
    hermitianBKM rho X Y = Matrix.trace (Xᴴ * kuboAction rho Y) := by
  rw [hermitian_entry_sum]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  change star (X j i)*Y j i*(rho.bkmWeight i j : ℂ) =
    star (X j i)*((rho.bkmWeight i j : ℂ)*Y j i)
  ring

/-- State-preserving right multiplication commutes with the BKM
superoperator. The entrywise condition is exactly spectral block support
of the multiplier; it permits arbitrary entries inside degenerate blocks. -/
theorem kuboAction_mul_right (rho : FaithfulDensityState n)
    (X Q : Matrix n n ℂ)
    (hQ : ∀ k j, rho.eigenvalues k ≠ rho.eigenvalues j → Q k j=0) :
    kuboAction rho (X*Q) = kuboAction rho X * Q := by
  ext i j
  change (rho.bkmWeight j i : ℂ) * (X*Q) i j =
    (kuboAction rho X * Q) i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change (rho.bkmWeight j i : ℂ)*(X i k*Q k j) =
    ((rho.bkmWeight k i : ℂ)*X i k)*Q k j
  by_cases h : rho.eigenvalues k = rho.eigenvalues j
  · have hw : rho.bkmWeight k i=rho.bkmWeight j i := by
      simp only [FaithfulDensityState.bkmWeight,h]
    rw [hw]
    ring
  · simp [hQ k j h]

theorem block_support_of_commute_density (rho : FaithfulDensityState n)
    (Q : Matrix n n ℂ)
    (h : Commute (Matrix.diagonal (fun i => (rho.eigenvalues i : ℂ))) Q)
    (k j : n) (hne : rho.eigenvalues k ≠ rho.eigenvalues j) : Q k j=0 := by
  have hh := congrArg (fun M : Matrix n n ℂ => M k j) h.eq
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hh
  have hd : (rho.eigenvalues k : ℂ) - (rho.eigenvalues j : ℂ) ≠ 0 := by
    intro hz
    have hr := congrArg Complex.re (sub_eq_zero.mp hz)
    exact hne (by simpa using hr)
  have he : ((rho.eigenvalues k : ℂ) - (rho.eigenvalues j : ℂ))*Q k j=0 := by
    rw [sub_mul, mul_comm (rho.eigenvalues j : ℂ), hh, sub_self]
  exact (mul_eq_zero.mp he).resolve_left hd

/-- Different right spectral supports are BKM-orthogonal, even for
noncommuting features and nilpotent jets inside each block. -/
theorem orthogonal_right_support (rho : FaithfulDensityState n)
    (X Y P Q : Matrix n n ℂ)
    (hP : Pᴴ=P) (hPQ : Q*P=0)
    (hX : X*P=X) (hY : Y*Q=Y)
    (hQ : Commute (Matrix.diagonal (fun i => (rho.eigenvalues i : ℂ))) Q) :
    hermitianBKM rho X Y=0 := by
  have hx : Xᴴ=P*Xᴴ := by
    calc
      Xᴴ = (X*P)ᴴ := by rw [hX]
      _ = P*Xᴴ := by rw [Matrix.conjTranspose_mul,hP]
  have hy : kuboAction rho Y=kuboAction rho Y*Q := by
    calc
      _ = kuboAction rho (Y*Q) := by rw [hY]
      _ = _ := kuboAction_mul_right rho Y Q (block_support_of_commute_density rho Q hQ)
  rw [hermitian_eq_trace, hx, hy]
  calc
    _ = Matrix.trace ((P*Xᴴ*kuboAction rho Y)*Q) := by congr 1; noncomm_ring
    _ = Matrix.trace (Q*(P*Xᴴ*kuboAction rho Y)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((Q*P)*Xᴴ*kuboAction rho Y) := by congr 1; noncomm_ring
    _ = 0 := by simp [hPQ]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem hermitian_twisted_nonneg_iff (rho : FaithfulDensityState n)
    (S : V →ₗ[ℂ] Matrix n n ℂ) (T : V →ₗ[ℂ] V)
    (hT : ∀ v, T (T v) = v) :
    (∀ v, 0 ≤ (hermitianBKM rho (S v) (S (T v))).re) ↔
      ∀ v, S (v - T v) = 0 := by
  change (∀ v, 0 ≤ twisted (realBKM rho) S T v) ↔ _
  rw [twisted_nonneg_iff_synthesis (realBKM rho) (realBKM_zero rho)
    (realBKM_neg_right rho) (realBKM_pos rho) S T hT,
    synthesis_invariant_iff_difference S T]

end InfoGeometry.Canonical.HermitianBKMSynthesis

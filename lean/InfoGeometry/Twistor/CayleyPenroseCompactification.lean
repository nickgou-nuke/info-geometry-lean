/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Twistor.PenroseIncidence
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Cayley–Penrose Compactification of Hermitian 2×2 Minkowski Matrices into U(2)

Implements the matrix Cayley–Penrose map `X ↦ (X - iI)(X + iI)⁻¹` sending Hermitian `2×2`
complex matrices `ComplexSpacetime` into `Matrix.unitaryGroup (Fin 2) ℂ`, constructs its
two-sided inverse `(1 - U)`-chart `i(I + U)(I - U)⁻¹`, and proves surjectivity and exact
kernel `{±(1, 1)}` of the two-to-one spin cover `Circle × SU(2) →* U(2)`.
-/

namespace InfoGeometry.Twistor.CayleyPenroseCompactification

open InfoGeometry.Twistor.PenroseIncidence
open scoped Matrix

set_option autoImplicit false

private theorem isHermitian_entries (X : ComplexSpacetime) (hX : X.IsHermitian) :
    (X 0 0).im = 0 ∧ (X 1 1).im = 0 ∧
      (X 1 0).re = (X 0 1).re ∧ (X 1 0).im = -(X 0 1).im := by
  have h00 : star (X 0 0) = X 0 0 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hX.eq 0) 0
  have h11 : star (X 1 1) = X 1 1 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hX.eq 1) 1
  have h10 : star (X 0 1) = X 1 0 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hX.eq 1) 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := congrArg Complex.im h00
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  · have := congrArg Complex.im h11
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  · simpa [Complex.star_def, Complex.conj_re] using congrArg Complex.re h10.symm
  · simpa [Complex.star_def, Complex.conj_im] using congrArg Complex.im h10.symm

theorem hermitian_add_I_det_ne_zero {X : ComplexSpacetime} (hX : X.IsHermitian) :
    (X + Complex.I • (1 : ComplexSpacetime)).det ≠ 0 := by
  rcases isHermitian_entries X hX with ⟨h00, h11, h10re, h10im⟩
  intro hdet
  have hdet_eq :
      (X + Complex.I • (1 : ComplexSpacetime)).det =
        (X 0 0 + Complex.I) * (X 1 1 + Complex.I) - X 0 1 * X 1 0 := by
    simp [Matrix.det_fin_two]
  rw [hdet_eq] at hdet
  have hre := congrArg Complex.re hdet
  have him := congrArg Complex.im hdet
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
    h00, h11, h10re, h10im, Complex.zero_re, Complex.zero_im] at hre him
  have hab : (X 0 0).re + (X 1 1).re = 0 := by linarith
  have hb : (X 1 1).re = -(X 0 0).re := by linarith
  rw [hb] at hre
  nlinarith [sq_nonneg (X 0 0).re, sq_nonneg (X 0 1).re, sq_nonneg (X 0 1).im]

theorem hermitian_sub_I_det_ne_zero {X : ComplexSpacetime} (hX : X.IsHermitian) :
    (X - Complex.I • (1 : ComplexSpacetime)).det ≠ 0 := by
  rcases isHermitian_entries X hX with ⟨h00, h11, h10re, h10im⟩
  intro hdet
  have hdet_eq :
      (X - Complex.I • (1 : ComplexSpacetime)).det =
        (X 0 0 - Complex.I) * (X 1 1 - Complex.I) - X 0 1 * X 1 0 := by
    simp [Matrix.det_fin_two]
  rw [hdet_eq] at hdet
  have hre := congrArg Complex.re hdet
  have him := congrArg Complex.im hdet
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, h00, h11, h10re, h10im,
    Complex.zero_re, Complex.zero_im] at hre him
  have hab : (X 0 0).re + (X 1 1).re = 0 := by linarith
  have hb : (X 1 1).re = -(X 0 0).re := by linarith
  rw [hb] at hre
  nlinarith [sq_nonneg (X 0 0).re, sq_nonneg (X 0 1).re, sq_nonneg (X 0 1).im]

/-- Matrix Cayley–Penrose compactification map `U = (X - iI)(X + iI)⁻¹`. -/
noncomputable def cayleyPenrose (X : ComplexSpacetime) : ComplexSpacetime :=
  (X - Complex.I • (1 : ComplexSpacetime)) * (X + Complex.I • (1 : ComplexSpacetime))⁻¹

/-- Inverse Cayley–Penrose chart `X = i(I + U)(I - U)⁻¹`. -/
noncomputable def invCayleyPenrose (U : ComplexSpacetime) : ComplexSpacetime :=
  Complex.I • (((1 : ComplexSpacetime) + U) * ((1 : ComplexSpacetime) - U)⁻¹)

private theorem star_add_I {X : ComplexSpacetime} (hX : X.IsHermitian) :
    star (X + Complex.I • (1 : ComplexSpacetime)) = X - Complex.I • (1 : ComplexSpacetime) := by
  change (X + Complex.I • (1 : ComplexSpacetime))ᴴ = X - Complex.I • (1 : ComplexSpacetime)
  rw [Matrix.conjTranspose_add, hX.eq,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  simp [sub_eq_add_neg, neg_smul]

private theorem star_sub_I {X : ComplexSpacetime} (hX : X.IsHermitian) :
    star (X - Complex.I • (1 : ComplexSpacetime)) = X + Complex.I • (1 : ComplexSpacetime) := by
  change (X - Complex.I • (1 : ComplexSpacetime))ᴴ = X + Complex.I • (1 : ComplexSpacetime)
  rw [Matrix.conjTranspose_sub, hX.eq,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  simp [sub_eq_add_neg]

theorem cayleyPenrose_mem_unitaryGroup {X : ComplexSpacetime} (hX : X.IsHermitian) :
    cayleyPenrose X ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hplus_unit : IsUnit (X + Complex.I • (1 : ComplexSpacetime)).det :=
    isUnit_iff_ne_zero.mpr (hermitian_add_I_det_ne_zero hX)
  have hminus_unit : IsUnit (X - Complex.I • (1 : ComplexSpacetime)).det :=
    isUnit_iff_ne_zero.mpr (hermitian_sub_I_det_ne_zero hX)
  have hcomm :
      (X - Complex.I • (1 : ComplexSpacetime)) * (X + Complex.I • (1 : ComplexSpacetime)) =
        (X + Complex.I • (1 : ComplexSpacetime)) * (X - Complex.I • (1 : ComplexSpacetime)) := by
    simp only [sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, smul_smul]
    abel
  have hcomm_inv :
      (X + Complex.I • (1 : ComplexSpacetime))⁻¹ * (X - Complex.I • (1 : ComplexSpacetime)) =
        (X - Complex.I • (1 : ComplexSpacetime)) * (X + Complex.I • (1 : ComplexSpacetime))⁻¹ := by
    calc
      (X + Complex.I • (1 : ComplexSpacetime))⁻¹ * (X - Complex.I • (1 : ComplexSpacetime))
        = (X + Complex.I • (1 : ComplexSpacetime))⁻¹ *
            ((X - Complex.I • (1 : ComplexSpacetime)) * (X + Complex.I • (1 : ComplexSpacetime))) *
            (X + Complex.I • (1 : ComplexSpacetime))⁻¹ := by
            rw [mul_assoc, mul_assoc, Matrix.mul_nonsing_inv _ hplus_unit, mul_one]
      _ = (X + Complex.I • (1 : ComplexSpacetime))⁻¹ *
            ((X + Complex.I • (1 : ComplexSpacetime)) * (X - Complex.I • (1 : ComplexSpacetime))) *
            (X + Complex.I • (1 : ComplexSpacetime))⁻¹ := by
            rw [hcomm]
      _ = (X - Complex.I • (1 : ComplexSpacetime)) *
            (X + Complex.I • (1 : ComplexSpacetime))⁻¹ := by
            rw [← mul_assoc ((X + Complex.I • (1 : ComplexSpacetime))⁻¹),
              Matrix.nonsing_inv_mul _ hplus_unit, one_mul]
  have hcomm_sub_inv :
      (X - Complex.I • (1 : ComplexSpacetime))⁻¹ * (X + Complex.I • (1 : ComplexSpacetime)) =
        (X + Complex.I • (1 : ComplexSpacetime)) * (X - Complex.I • (1 : ComplexSpacetime))⁻¹ := by
    calc
      (X - Complex.I • (1 : ComplexSpacetime))⁻¹ * (X + Complex.I • (1 : ComplexSpacetime))
        = (X - Complex.I • (1 : ComplexSpacetime))⁻¹ *
            ((X + Complex.I • (1 : ComplexSpacetime)) * (X - Complex.I • (1 : ComplexSpacetime))) *
            (X - Complex.I • (1 : ComplexSpacetime))⁻¹ := by
            rw [mul_assoc, mul_assoc, Matrix.mul_nonsing_inv _ hminus_unit, mul_one]
      _ = (X - Complex.I • (1 : ComplexSpacetime))⁻¹ *
            ((X - Complex.I • (1 : ComplexSpacetime)) * (X + Complex.I • (1 : ComplexSpacetime))) *
            (X - Complex.I • (1 : ComplexSpacetime))⁻¹ := by
            rw [← hcomm]
      _ = (X + Complex.I • (1 : ComplexSpacetime)) *
            (X - Complex.I • (1 : ComplexSpacetime))⁻¹ := by
            rw [← mul_assoc ((X - Complex.I • (1 : ComplexSpacetime))⁻¹),
              Matrix.nonsing_inv_mul _ hminus_unit, one_mul]
  have hstar_inv :
      star (X + Complex.I • (1 : ComplexSpacetime))⁻¹ =
        (X - Complex.I • (1 : ComplexSpacetime))⁻¹ := by
    change ((X + Complex.I • (1 : ComplexSpacetime))⁻¹)ᴴ =
      (X - Complex.I • (1 : ComplexSpacetime))⁻¹
    rw [Matrix.conjTranspose_nonsing_inv]
    change (star (X + Complex.I • (1 : ComplexSpacetime)))⁻¹ = _
    rw [star_add_I hX]
  simp only [cayleyPenrose, star_mul, hstar_inv, star_sub_I hX]
  rw [hcomm_sub_inv]
  calc
    ((X - Complex.I • (1 : ComplexSpacetime)) * (X + Complex.I • (1 : ComplexSpacetime))⁻¹) *
        ((X + Complex.I • (1 : ComplexSpacetime)) * (X - Complex.I • (1 : ComplexSpacetime))⁻¹)
      = (X - Complex.I • (1 : ComplexSpacetime)) *
          ((X + Complex.I • (1 : ComplexSpacetime))⁻¹ * (X + Complex.I • (1 : ComplexSpacetime))) *
          (X - Complex.I • (1 : ComplexSpacetime))⁻¹ := by
          simp only [mul_assoc]
    _ = (X - Complex.I • (1 : ComplexSpacetime)) *
          (X - Complex.I • (1 : ComplexSpacetime))⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hplus_unit, mul_one]
    _ = 1 := Matrix.mul_nonsing_inv _ hminus_unit

theorem one_sub_cayleyPenrose_eq {X : ComplexSpacetime} (hX : X.IsHermitian) :
    (1 : ComplexSpacetime) - cayleyPenrose X =
      ((2 : ℂ) * Complex.I) • (X + Complex.I • (1 : ComplexSpacetime))⁻¹ := by
  have hplus_unit : IsUnit (X + Complex.I • (1 : ComplexSpacetime)).det :=
    isUnit_iff_ne_zero.mpr (hermitian_add_I_det_ne_zero hX)
  calc
    (1 : ComplexSpacetime) - (X - Complex.I • (1 : ComplexSpacetime)) *
        (X + Complex.I • (1 : ComplexSpacetime))⁻¹
      = (X + Complex.I • (1 : ComplexSpacetime)) *
          (X + Complex.I • (1 : ComplexSpacetime))⁻¹ -
          (X - Complex.I • (1 : ComplexSpacetime)) *
            (X + Complex.I • (1 : ComplexSpacetime))⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hplus_unit]
    _ = ((X + Complex.I • (1 : ComplexSpacetime)) -
          (X - Complex.I • (1 : ComplexSpacetime))) *
          (X + Complex.I • (1 : ComplexSpacetime))⁻¹ := by
          rw [← sub_mul]
    _ = (((2 : ℂ) * Complex.I) • (1 : ComplexSpacetime)) *
          (X + Complex.I • (1 : ComplexSpacetime))⁻¹ := by
          congr 1
          ext i j
          simp [two_mul]
          ring
    _ = ((2 : ℂ) * Complex.I) • (X + Complex.I • (1 : ComplexSpacetime))⁻¹ := by
          simp

theorem one_add_cayleyPenrose_eq {X : ComplexSpacetime} (hX : X.IsHermitian) :
    (1 : ComplexSpacetime) + cayleyPenrose X =
      ((2 : ℂ) • X) * (X + Complex.I • (1 : ComplexSpacetime))⁻¹ := by
  have hplus_unit : IsUnit (X + Complex.I • (1 : ComplexSpacetime)).det :=
    isUnit_iff_ne_zero.mpr (hermitian_add_I_det_ne_zero hX)
  calc
    (1 : ComplexSpacetime) + (X - Complex.I • (1 : ComplexSpacetime)) *
        (X + Complex.I • (1 : ComplexSpacetime))⁻¹
      = (X + Complex.I • (1 : ComplexSpacetime)) *
          (X + Complex.I • (1 : ComplexSpacetime))⁻¹ +
          (X - Complex.I • (1 : ComplexSpacetime)) *
            (X + Complex.I • (1 : ComplexSpacetime))⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hplus_unit]
    _ = ((X + Complex.I • (1 : ComplexSpacetime)) +
          (X - Complex.I • (1 : ComplexSpacetime))) *
          (X + Complex.I • (1 : ComplexSpacetime))⁻¹ := by
          rw [← add_mul]
    _ = ((2 : ℂ) • X) * (X + Complex.I • (1 : ComplexSpacetime))⁻¹ := by
          congr 1
          ext i j
          simp
          ring

theorem one_sub_cayleyPenrose_det_ne_zero {X : ComplexSpacetime} (hX : X.IsHermitian) :
    ((1 : ComplexSpacetime) - cayleyPenrose X).det ≠ 0 := by
  rw [one_sub_cayleyPenrose_eq hX, Matrix.det_smul, Fintype.card_fin]
  have h2i : ((2 : ℂ) * Complex.I) ^ 2 ≠ 0 := by
    simp [pow_two]
  have hinv_det : ((X + Complex.I • (1 : ComplexSpacetime))⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero (hermitian_add_I_det_ne_zero hX)
  exact mul_ne_zero h2i hinv_det

theorem invCayleyPenrose_cayleyPenrose {X : ComplexSpacetime} (hX : X.IsHermitian) :
    invCayleyPenrose (cayleyPenrose X) = X := by
  have hplus_unit : IsUnit (X + Complex.I • (1 : ComplexSpacetime)).det :=
    isUnit_iff_ne_zero.mpr (hermitian_add_I_det_ne_zero hX)
  have h2i_ne : (2 : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hi : Complex.I = 0 := by
      have := congrArg (· / 2) h
      simp at this
    exact Complex.I_ne_zero hi
  have hinv_sub :
      ((1 : ComplexSpacetime) - cayleyPenrose X)⁻¹ =
        (X + Complex.I • (1 : ComplexSpacetime)) *
          (((2 : ℂ) * Complex.I)⁻¹ • (1 : ComplexSpacetime)) := by
    apply Matrix.inv_eq_right_inv
    rw [one_sub_cayleyPenrose_eq hX]
    simp only [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul]
    rw [Matrix.nonsing_inv_mul _ hplus_unit, inv_mul_cancel₀ h2i_ne, one_smul]
  rw [invCayleyPenrose, one_add_cayleyPenrose_eq hX, hinv_sub]
  simp only [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, mul_assoc]
  rw [Matrix.nonsing_inv_mul _ hplus_unit, mul_one]
  have hs : Complex.I * (((2 : ℂ) * Complex.I)⁻¹ * 2) = 1 := by
    field_simp
  rw [hs, one_smul]

theorem invCayleyPenrose_isHermitian {U : ComplexSpacetime}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hdet : ((1 : ComplexSpacetime) - U).det ≠ 0) :
    (invCayleyPenrose U).IsHermitian := by
  have h2 : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hunit : IsUnit ((1 : ComplexSpacetime) - U).det := isUnit_iff_ne_zero.mpr hdet
  have hstar_unit : IsUnit ((1 : ComplexSpacetime) - star U).det := by
    have hst : ((1 : ComplexSpacetime) - star U) = ((1 : ComplexSpacetime) - U)ᴴ := by
      change (1 : ComplexSpacetime) - Uᴴ = ((1 : ComplexSpacetime) - U)ᴴ
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    rw [hst, Matrix.det_conjTranspose]
    exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr hdet)
  have hconj_eq :
      ((1 : ComplexSpacetime) - star U)⁻¹ * ((1 : ComplexSpacetime) + star U) =
        -(((1 : ComplexSpacetime) + U) * ((1 : ComplexSpacetime) - U)⁻¹) := by
    have hs1 : (1 - star U) * (1 + U) + (1 + star U) * (1 - U) = 0 := by
      calc
        (1 - star U) * (1 + U) + (1 + star U) * (1 - U)
          = (2 : ℂ) • (1 : ComplexSpacetime) - (2 : ℂ) • (star U * U) := by
              simp only [sub_mul, add_mul, mul_sub, mul_add, one_mul, mul_one, two_smul]
              abel
        _ = 0 := by rw [h2, sub_self]
    have hs2 : (1 + star U) * (1 - U) = -((1 - star U) * (1 + U)) :=
      eq_neg_of_add_eq_zero_right hs1
    calc
      ((1 - star U)⁻¹ * (1 + star U))
        = (1 - star U)⁻¹ * ((1 + star U) * ((1 - U) * (1 - U)⁻¹)) := by
            rw [Matrix.mul_nonsing_inv _ hunit, mul_one]
      _ = (1 - star U)⁻¹ * (((1 + star U) * (1 - U)) * (1 - U)⁻¹) := by
            simp only [mul_assoc]
      _ = (1 - star U)⁻¹ * (-((1 - star U) * (1 + U)) * (1 - U)⁻¹) := by
            rw [hs2]
      _ = -(((1 - star U)⁻¹ * (1 - star U)) * ((1 + U) * (1 - U)⁻¹)) := by
            simp only [neg_mul, mul_neg, mul_assoc]
      _ = -(((1 + U) * (1 - U)⁻¹)) := by
            rw [Matrix.nonsing_inv_mul _ hstar_unit, one_mul]
  change (invCayleyPenrose U)ᴴ = invCayleyPenrose U
  rw [invCayleyPenrose, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one]
  change (star Complex.I) • ((1 - star U)⁻¹ * (1 + star U)) = _
  rw [hconj_eq]
  simp [smul_neg, neg_smul]

theorem cayleyPenrose_invCayleyPenrose {U : ComplexSpacetime}
    (hdet : ((1 : ComplexSpacetime) - U).det ≠ 0) :
    cayleyPenrose (invCayleyPenrose U) = U := by
  have hunit : IsUnit ((1 : ComplexSpacetime) - U).det := isUnit_iff_ne_zero.mpr hdet
  have h2i_ne : (2 : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hi : Complex.I = 0 := by
      have := congrArg (· / 2) h
      simp at this
    exact Complex.I_ne_zero hi
  have h1_eq :
      Complex.I • (1 : ComplexSpacetime) =
        (Complex.I • ((1 : ComplexSpacetime) - U)) * ((1 : ComplexSpacetime) - U)⁻¹ := by
    rw [Matrix.smul_mul, Matrix.mul_nonsing_inv _ hunit]
  have hsub :
      invCayleyPenrose U - Complex.I • (1 : ComplexSpacetime) =
        (((2 : ℂ) * Complex.I) • U) * ((1 : ComplexSpacetime) - U)⁻¹ := by
    rw [invCayleyPenrose, h1_eq, ← Matrix.smul_mul, ← sub_mul, ← smul_sub]
    congr 1
    ext i j
    simp [two_mul]
    ring
  have hadd :
      invCayleyPenrose U + Complex.I • (1 : ComplexSpacetime) =
        (((2 : ℂ) * Complex.I) • (1 : ComplexSpacetime)) * ((1 : ComplexSpacetime) - U)⁻¹ := by
    rw [invCayleyPenrose, h1_eq, ← Matrix.smul_mul, ← add_mul, ← smul_add]
    congr 1
    ext i j
    simp [two_mul]
    ring
  have hadd_inv :
      (invCayleyPenrose U + Complex.I • (1 : ComplexSpacetime))⁻¹ =
        ((1 : ComplexSpacetime) - U) * (((2 : ℂ) * Complex.I)⁻¹ • (1 : ComplexSpacetime)) := by
    apply Matrix.inv_eq_right_inv
    rw [hadd]
    simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul]
    rw [Matrix.nonsing_inv_mul _ hunit, inv_mul_cancel₀ h2i_ne, one_smul]
  rw [cayleyPenrose, hsub, hadd_inv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, mul_assoc]
  rw [Matrix.nonsing_inv_mul _ hunit, mul_one, inv_mul_cancel₀ h2i_ne, one_smul]

/-- Two-to-one covering homomorphism `S¹ × SU(2) →* U(2)`. -/
noncomputable def unitaryCover :
    Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun p := ⟨(p.1 : ℂ) • (p.2 : ComplexSpacetime), by
    rw [Matrix.mem_unitaryGroup_iff]
    have hz : (p.1 : ℂ) * star (p.1 : ℂ) = 1 := by
      have hn := Complex.normSq_eq_conj_mul_self (z := (p.1 : ℂ))
      have h1 : Complex.normSq (p.1 : ℂ) = 1 := by
        rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
      rw [h1] at hn
      simpa [mul_comm, Complex.star_def] using hn.symm
    have hg : (p.2 : ComplexSpacetime) * star (p.2 : ComplexSpacetime) = 1 :=
      (Matrix.mem_unitaryGroup_iff).mp p.2.2.1
    rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz, hg, one_smul]⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' p q := by
    apply Subtype.ext
    simp [smul_smul, mul_comm (p.1 : ℂ) (q.1 : ℂ)]

theorem unitaryCover_ker (p : Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    p ∈ unitaryCover.ker ↔
      (p.1 = 1 ∧ (p.2 : ComplexSpacetime) = 1) ∨
        (p.1 = -1 ∧ (p.2 : ComplexSpacetime) = -1) := by
  rcases p with ⟨z, g⟩
  rw [MonoidHom.mem_ker]
  constructor
  · intro hp
    have hmat : (z : ℂ) • (g : ComplexSpacetime) = 1 := congrArg Subtype.val hp
    have hdet := congrArg Matrix.det hmat
    have hgdet : (g : ComplexSpacetime).det = 1 := g.2.2
    rw [Matrix.det_smul, Fintype.card_fin, hgdet, mul_one, Matrix.det_one] at hdet
    have hz_cases : (z : ℂ) = 1 ∨ (z : ℂ) = -1 := sq_eq_one_iff.mp hdet
    rcases hz_cases with hz1 | hz1
    · left
      have hz' : z = 1 := Subtype.ext hz1
      refine ⟨hz', ?_⟩
      simpa [hz1] using hmat
    · right
      have hz' : z = -1 := Subtype.ext hz1
      refine ⟨hz', ?_⟩
      have hneg := congrArg (fun M : ComplexSpacetime => (-1 : ℂ) • M) hmat
      simpa [hz1, smul_smul] using hneg
  · rintro (⟨rfl, hg1⟩ | ⟨rfl, hg1⟩)
    · apply Subtype.ext
      dsimp [unitaryCover]
      rw [hg1]
      simp
    · apply Subtype.ext
      dsimp [unitaryCover]
      rw [hg1]
      simp

theorem unitaryCover_surjective : Function.Surjective unitaryCover := by
  intro U
  have hUU : U.1 * U.1ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp U.2
  have hdet_mul : U.1.det * star U.1.det = 1 := by
    calc
      U.1.det * star U.1.det = (U.1 * U.1ᴴ).det := by
        rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def]
      _ = 1 := by rw [hUU, Matrix.det_one]
  have hdet_ne : U.1.det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdet_mul
    exact zero_ne_one hdet_mul
  have hnorm_det : ‖U.1.det‖ = 1 := by
    have hsq_c : (Complex.normSq U.1.det : ℂ) = 1 := by
      rw [Complex.normSq_eq_conj_mul_self, mul_comm]
      simpa [Complex.star_def] using hdet_mul
    have hsq : Complex.normSq U.1.det = 1 := Complex.ofReal_eq_one.mp hsq_c
    rw [Complex.normSq_eq_norm_sq] at hsq
    nlinarith [norm_nonneg U.1.det]
  let w : ℂ := Complex.exp (Complex.log U.1.det / 2)
  have hw_sq : w ^ 2 = U.1.det := by
    dsimp [w]
    rw [← Complex.exp_nat_mul]
    have h2 : (2 : ℕ) * (Complex.log U.1.det / 2) = Complex.log U.1.det := by ring
    rw [h2, Complex.exp_log hdet_ne]
  have hw_norm : ‖w‖ = 1 := by
    have hnw : ‖w‖ ^ 2 = 1 := by
      rw [← norm_pow, hw_sq, hnorm_det]
    nlinarith [norm_nonneg w]
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw_norm
    exact zero_ne_one hw_norm
  let z : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr hw_norm⟩
  have hgz : w⁻¹ • U.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · have hw_mul : w⁻¹ * star w⁻¹ = 1 := by
        have h1 : w * star w = 1 := by
          have hn := Complex.normSq_eq_conj_mul_self (z := w)
          rw [Complex.normSq_eq_norm_sq, hw_norm, one_pow] at hn
          simpa [mul_comm, Complex.star_def] using hn.symm
        calc
          w⁻¹ * star w⁻¹ = (star w * w)⁻¹ := by
            rw [star_inv₀, mul_inv_rev]
          _ = 1 := by rw [mul_comm, h1, inv_one]
      have hUU_star : U.1 * star U.1 = 1 := hUU
      rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hw_mul, hUU_star, one_smul]
    · rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hw_sq, inv_mul_cancel₀ hdet_ne]
  refine ⟨(z, ⟨w⁻¹ • U.1, hgz⟩), ?_⟩
  apply Subtype.ext
  simp [unitaryCover, z, smul_smul, mul_inv_cancel₀ hw_ne]

end InfoGeometry.Twistor.CayleyPenroseCompactification

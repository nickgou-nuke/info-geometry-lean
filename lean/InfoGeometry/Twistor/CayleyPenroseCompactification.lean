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

section FutureTubeAndObstruction

/-- Hermitian imaginary part `Y_im(Z) := (1 / (2i)) (Z - Zᴴ)`, matching `Y` when `Z = X + i Y`. -/
noncomputable def imagPartMat (Z : ComplexSpacetime) : ComplexSpacetime :=
  (-(Complex.I / 2)) • (Z - Zᴴ)

theorem imagPartMat_isHermitian (Z : ComplexSpacetime) : (imagPartMat Z).IsHermitian := by
  change (imagPartMat Z)ᴴ = imagPartMat Z
  unfold imagPartMat
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
  simp only [star_neg, Complex.star_def]
  ext i j
  simp [Complex.conj_I, map_ofNat]
  ring

/-- Congruence identity on the future tube:
`I - Wᴴ W = 4 ((Z + iI)⁻¹)ᴴ Y_im(Z) (Z + iI)⁻¹` for `W = cayleyPenrose Z`. -/
theorem one_sub_cayleyPenrose_conj_mul {Z : ComplexSpacetime}
    (hplus : IsUnit (Z + Complex.I • (1 : ComplexSpacetime)).det) :
    (1 : ComplexSpacetime) - (cayleyPenrose Z)ᴴ * cayleyPenrose Z =
      (4 : ℂ) • (((Z + Complex.I • (1 : ComplexSpacetime))⁻¹)ᴴ *
        imagPartMat Z * (Z + Complex.I • (1 : ComplexSpacetime))⁻¹) := by
  let A : ComplexSpacetime := Z + Complex.I • (1 : ComplexSpacetime)
  let B : ComplexSpacetime := Z - Complex.I • (1 : ComplexSpacetime)
  have hA_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hplus
  have hA_conj : (A⁻¹)ᴴ * Aᴴ = 1 := by
    calc (A⁻¹)ᴴ * Aᴴ = (A * A⁻¹)ᴴ := (Matrix.conjTranspose_mul A A⁻¹).symm
      _ = (1 : ComplexSpacetime)ᴴ := by rw [Matrix.mul_nonsing_inv A hplus]
      _ = 1 := Matrix.conjTranspose_one
  have hmid : Aᴴ * A - Bᴴ * B = (4 : ℂ) • imagPartMat Z := by
    have hAstar : Aᴴ = Zᴴ - Complex.I • (1 : ComplexSpacetime) := by
      dsimp [A]
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      simp [sub_eq_add_neg, neg_smul]
    have hBstar : Bᴴ = Zᴴ + Complex.I • (1 : ComplexSpacetime) := by
      dsimp [B]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      simp [sub_eq_add_neg]
    rw [hAstar, hBstar]
    dsimp [A, B, imagPartMat]
    have hlhs : (Zᴴ - Complex.I • (1 : ComplexSpacetime)) * (Z + Complex.I • 1) -
        (Zᴴ + Complex.I • 1) * (Z - Complex.I • 1) =
        (2 * Complex.I) • (Zᴴ - Z) := by
      simp only [sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
        one_mul, mul_one]
      rw [two_mul, add_smul, smul_sub]
      noncomm_ring
    have hrhs : (4 : ℂ) • (-(Complex.I / 2)) • (Z - Zᴴ) = (2 * Complex.I) • (Zᴴ - Z) := by
      rw [smul_smul]
      have hc : (4 : ℂ) * -(Complex.I / 2) = -(2 * Complex.I) := by ring
      rw [hc, neg_smul, ← smul_neg, neg_sub]
    rw [hlhs, hrhs]
  calc (1 : ComplexSpacetime) - (cayleyPenrose Z)ᴴ * cayleyPenrose Z
      = (A⁻¹)ᴴ * (Aᴴ * A) * A⁻¹ - (A⁻¹)ᴴ * (Bᴴ * B) * A⁻¹ := by
          dsimp [cayleyPenrose, A, B]
          rw [Matrix.conjTranspose_mul]
          calc (1 : ComplexSpacetime) - (A⁻¹)ᴴ * Bᴴ * (B * A⁻¹)
              = ((A⁻¹)ᴴ * Aᴴ) * (A * A⁻¹) - (A⁻¹)ᴴ * (Bᴴ * B) * A⁻¹ := by
                  rw [hA_conj, Matrix.mul_nonsing_inv A hplus, mul_one]; noncomm_ring
            _ = (A⁻¹)ᴴ * (Aᴴ * A) * A⁻¹ - (A⁻¹)ᴴ * (Bᴴ * B) * A⁻¹ := by noncomm_ring
    _ = (A⁻¹)ᴴ * (Aᴴ * A - Bᴴ * B) * A⁻¹ := by noncomm_ring
    _ = (A⁻¹)ᴴ * ((4 : ℂ) • imagPartMat Z) * A⁻¹ := by rw [hmid]
    _ = (4 : ℂ) • ((A⁻¹)ᴴ * imagPartMat Z * A⁻¹) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Inverse congruence identity on the Cartan domain `D_{2,2}`:
`4 Y_im(invCayleyPenrose W) = 4 ((I - W)⁻¹)ᴴ (I - Wᴴ W) (I - W)⁻¹`. -/
theorem imagPart_invCayleyPenrose {W : ComplexSpacetime}
    (hsub : IsUnit ((1 : ComplexSpacetime) - W).det) :
    (4 : ℂ) • imagPartMat (invCayleyPenrose W) =
      (4 : ℂ) • ((((1 : ComplexSpacetime) - W)⁻¹)ᴴ *
        ((1 : ComplexSpacetime) - Wᴴ * W) *
        ((1 : ComplexSpacetime) - W)⁻¹) := by
  let D : ComplexSpacetime := (1 : ComplexSpacetime) - W
  let N : ComplexSpacetime := (1 : ComplexSpacetime) + W
  have hD_conj : (D⁻¹)ᴴ * Dᴴ = 1 := by
    calc (D⁻¹)ᴴ * Dᴴ = (D * D⁻¹)ᴴ := (Matrix.conjTranspose_mul D D⁻¹).symm
      _ = (1 : ComplexSpacetime)ᴴ := by rw [Matrix.mul_nonsing_inv D hsub]
      _ = 1 := Matrix.conjTranspose_one
  have h4Y : (4 : ℂ) • imagPartMat (invCayleyPenrose W) =
      (2 : ℂ) • (N * D⁻¹ + (D⁻¹)ᴴ * Nᴴ) := by
    unfold imagPartMat invCayleyPenrose
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
    simp only [Complex.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add]
    have hI2 : Complex.I / 2 * Complex.I = -(1 / 2 : ℂ) := by
      calc Complex.I / 2 * Complex.I = (Complex.I * Complex.I) / 2 := by ring
        _ = -1 / 2 := by rw [Complex.I_mul_I]
        _ = -(1 / 2) := by ring
    rw [smul_add, smul_smul, smul_smul, hI2]
    simp only [neg_smul, neg_add, neg_neg, smul_add, smul_smul]
    norm_num
    dsimp [D, N]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one]
  have hmid : (2 : ℂ) • (Dᴴ * N + Nᴴ * D) = (4 : ℂ) • ((1 : ComplexSpacetime) - Wᴴ * W) := by
    dsimp [D, N]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_one]
    have halg : ((1 : ComplexSpacetime) - Wᴴ) * (1 + W) + (1 + Wᴴ) * (1 - W) =
        (2 : ℂ) • ((1 : ComplexSpacetime) - Wᴴ * W) := by
      rw [two_smul]
      noncomm_ring
    rw [halg, smul_smul]
    norm_num
  have hscaled : (D⁻¹)ᴴ * ((2 : ℂ) • (Dᴴ * N + Nᴴ * D)) * D⁻¹ =
      (4 : ℂ) • ((D⁻¹)ᴴ * ((1 : ComplexSpacetime) - Wᴴ * W) * D⁻¹) := by
    rw [hmid, Matrix.mul_smul, Matrix.smul_mul]
  have hleft_inner : (D⁻¹)ᴴ * (Dᴴ * N + Nᴴ * D) * D⁻¹ = N * D⁻¹ + (D⁻¹)ᴴ * Nᴴ := by
    calc (D⁻¹)ᴴ * (Dᴴ * N + Nᴴ * D) * D⁻¹
        = ((D⁻¹)ᴴ * Dᴴ) * (N * D⁻¹) + ((D⁻¹)ᴴ * Nᴴ) * (D * D⁻¹) := by noncomm_ring
      _ = N * D⁻¹ + (D⁻¹)ᴴ * Nᴴ := by
            rw [hD_conj, Matrix.mul_nonsing_inv D hsub, one_mul, mul_one]
  have hleft : (D⁻¹)ᴴ * ((2 : ℂ) • (Dᴴ * N + Nᴴ * D)) * D⁻¹ =
      (2 : ℂ) • (N * D⁻¹ + (D⁻¹)ᴴ * Nᴴ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hleft_inner]
  rw [h4Y, ← hleft, hscaled]

private theorem quadraticForm_hermitian_congr {A H : ComplexSpacetime}
    (v : Fin 2 → ℂ) :
    (star v ⬝ᵥ (Aᴴ * H * A).mulVec v).re =
      (star (A.mulVec v) ⬝ᵥ H.mulVec (A.mulVec v)).re := by
  have h1 : (Aᴴ * H * A).mulVec v = Aᴴ.mulVec (H.mulVec (A.mulVec v)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have h2 : star v ⬝ᵥ Aᴴ.mulVec (H.mulVec (A.mulVec v)) =
      star (A.mulVec v) ⬝ᵥ H.mulVec (A.mulVec v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  rw [h1, h2]

private theorem quadraticForm_four_congr (A H : ComplexSpacetime) (v : Fin 2 → ℂ) :
    (star v ⬝ᵥ (((4 : ℂ) • (Aᴴ * H * A))).mulVec v).re =
      4 * (star (A.mulVec v) ⬝ᵥ H.mulVec (A.mulVec v)).re := by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re]
  have h4 : (4 : ℂ).re = 4 ∧ (4 : ℂ).im = 0 := by simp
  rw [h4.1, h4.2, zero_mul, sub_zero, quadraticForm_hermitian_congr]

/-- Positive-definiteness of a `2×2` complex matrix via its quadratic form. -/
def IsStrictPosDef2 (H : ComplexSpacetime) : Prop :=
  ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ H.mulVec v).re

private theorem isStrictPosDef2_congr (B H : ComplexSpacetime)
    (hB : ∀ v : Fin 2 → ℂ, v ≠ 0 → B.mulVec v ≠ 0)
    (hH : IsStrictPosDef2 H) :
    IsStrictPosDef2 ((4 : ℂ) • (Bᴴ * H * B)) := by
  intro v hv
  have hq := quadraticForm_four_congr B H v
  have hpos := hH (B.mulVec v) (hB v hv)
  linarith only [hpos, hq]

private theorem isStrictPosDef2_of_congr (A B H : ComplexSpacetime)
    (hBA : ∀ u : Fin 2 → ℂ, B.mulVec (A.mulVec u) = u)
    (h4 : IsStrictPosDef2 ((4 : ℂ) • (Bᴴ * H * B))) :
    IsStrictPosDef2 H := by
  intro u hu
  have hv : A.mulVec u ≠ 0 := fun h0 =>
    hu ((hBA u).symm.trans ((congrArg B.mulVec h0).trans (Matrix.mulVec_zero B)))
  have hpos := h4 (A.mulVec u) hv
  have hq := (quadraticForm_four_congr B H (A.mulVec u)).trans
    (congrArg (fun x : Fin 2 → ℂ => 4 * (star x ⬝ᵥ H.mulVec x).re) (hBA u))
  linarith only [hpos, hq]

private theorem mulVec_nonsing_inv_mulVec (A : ComplexSpacetime) (hA : IsUnit A.det)
    (v : Fin 2 → ℂ) : A.mulVec (A⁻¹.mulVec v) = v := by
  have h1 : (A * A⁻¹).mulVec v = A.mulVec (A⁻¹.mulVec v) := by rw [Matrix.mulVec_mulVec]
  calc A.mulVec (A⁻¹.mulVec v) = (A * A⁻¹).mulVec v := h1.symm
    _ = (1 : ComplexSpacetime).mulVec v := by rw [Matrix.mul_nonsing_inv A hA]
    _ = v := Matrix.one_mulVec v

private theorem nonsing_inv_mulVec_mulVec (A : ComplexSpacetime) (hA : IsUnit A.det)
    (u : Fin 2 → ℂ) : A⁻¹.mulVec (A.mulVec u) = u := by
  have h1 : (A⁻¹ * A).mulVec u = A⁻¹.mulVec (A.mulVec u) := by rw [Matrix.mulVec_mulVec]
  calc A⁻¹.mulVec (A.mulVec u) = (A⁻¹ * A).mulVec u := h1.symm
    _ = (1 : ComplexSpacetime).mulVec u := by rw [Matrix.nonsing_inv_mul A hA]
    _ = u := Matrix.one_mulVec u

/-- **Future Tube ↔ Cartan Domain `D_{2,2}`:**
Under `W = cayleyPenrose Z` (with `Z + iI` invertible), `Y_im(Z) ≻ 0` iff `I - Wᴴ W ≻ 0`. -/
theorem futureTube_iff_cartanDomain {Z : ComplexSpacetime}
    (hplus : IsUnit (Z + Complex.I • (1 : ComplexSpacetime)).det) :
    IsStrictPosDef2 (imagPartMat Z) ↔
      IsStrictPosDef2 ((1 : ComplexSpacetime) - (cayleyPenrose Z)ᴴ * cayleyPenrose Z) := by
  rw [one_sub_cayleyPenrose_conj_mul hplus]
  constructor
  · exact isStrictPosDef2_congr _ (imagPartMat Z) fun v hv h0 =>
      hv ((mulVec_nonsing_inv_mulVec _ hplus v).symm.trans
        ((congrArg _ h0).trans (Matrix.mulVec_zero _)))
  · exact isStrictPosDef2_of_congr _ _ (imagPartMat Z)
      (nonsing_inv_mulVec_mulVec _ hplus)

/-- If `Aᴴ * A = 0` for any complex `n × n` matrix, then `A = 0`. -/
theorem conjTranspose_mul_self_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : Aᴴ * A = 0) : A = 0 := by
  ext i j
  have hjj : (Aᴴ * A) j j = 0 := by rw [h]; rfl
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def] at hjj
  have hre : (∑ k : Fin n, (starRingEnd ℂ (A k j) * A k j).re) = 0 := by
    have := congrArg Complex.re hjj
    simpa [Complex.add_re] using this
  have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (starRingEnd ℂ (A k j) * A k j).re := by
    intro k _
    have hc : (starRingEnd ℂ (A k j) * A k j).re = (A k j).re ^ 2 + (A k j).im ^ 2 := by
      simp [Complex.mul_re]; ring
    rw [hc]
    positivity
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre i (Finset.mem_univ i)
  have hc : (starRingEnd ℂ (A i j) * A i j).re = (A i j).re ^ 2 + (A i j).im ^ 2 := by
    simp [Complex.mul_re]; ring
  rw [hc] at hi0
  have hre0 : (A i j).re = 0 := by nlinarith
  have him0 : (A i j).im = 0 := by nlinarith
  exact Complex.ext hre0 him0

theorem hermitian_sq_zero_eq_zero {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : Hᴴ = H) (hsq : H * H = 0) : H = 0 :=
  conjTranspose_mul_self_eq_zero (by rw [hH, hsq])

theorem hermitian_pow_zero_eq_zero {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : Hᴴ = H) : ∀ k : ℕ, 1 ≤ k → H ^ k = 0 → H = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hpow
    rcases Nat.lt_trichotomy k 2 with hk2 | rfl | hk2
    · have : k = 1 := by omega
      subst this
      simpa using hpow
    · rw [pow_two] at hpow
      exact hermitian_sq_zero_eq_zero hH hpow
    · by_cases heven : k % 2 = 0
      · let m := k / 2
        have hm1 : 1 ≤ m := by omega
        have hmk : m < k := by omega
        have h2m : 2 * m = k := by omega
        have hHm : (H ^ m)ᴴ = H ^ m := by
          rw [Matrix.conjTranspose_pow, hH]
        have hsq : H ^ m * H ^ m = 0 := by
          rw [← pow_add, show m + m = k by omega, hpow]
        exact ih m hmk hm1 (hermitian_sq_zero_eq_zero hHm hsq)
      · let m := k / 2 + 1
        have hm1 : 1 ≤ m := by omega
        have hmk : m < k := by omega
        have hHm : (H ^ m)ᴴ = H ^ m := by
          rw [Matrix.conjTranspose_pow, hH]
        have hsq : H ^ m * H ^ m = 0 := by
          have hge : k ≤ m + m := by omega
          have : m + m = k + (m + m - k) := by omega
          rw [← pow_add, this, pow_add, hpow, zero_mul]
        exact ih m hmk hm1 (hermitian_sq_zero_eq_zero hHm hsq)

/-- **Skew-Hermitian Nilpotent Obstruction:**
No nonzero skew-Hermitian (`Aᴴ = -A`) matrix over `ℂ` can be nilpotent (`A ^ k = 0`).
In particular, compact/unitary representations (`su(4)`) cannot carry nonzero nilpotent
translations `P_μ`, separating them from Krein-unitary `su(2,2) ⊃ iso(3,1)`. -/
theorem skewHermitian_nilpotent_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : Aᴴ = -A) {k : ℕ} (hk : 1 ≤ k) (hnil : A ^ k = 0) : A = 0 := by
  let H : Matrix (Fin n) (Fin n) ℂ := Aᴴ * A
  have hH : Hᴴ = H := by
    dsimp [H]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hcomm : Aᴴ * A = A * Aᴴ := by
    rw [hA]; noncomm_ring
  have hcomm_pow : ∀ m : ℕ, A ^ m * Aᴴ = Aᴴ * A ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ s ihs =>
      rw [pow_succ, mul_assoc, ← hcomm, ← mul_assoc, ihs, mul_assoc]
  have hpow_all : ∀ m : ℕ, H ^ m = (Aᴴ) ^ m * A ^ m := by
    intro m
    dsimp [H]
    induction m with
    | zero => simp
    | succ r ihr =>
      rw [pow_succ, ihr]
      calc (Aᴴ) ^ r * A ^ r * (Aᴴ * A)
          = (Aᴴ) ^ r * (A ^ r * Aᴴ) * A := by noncomm_ring
        _ = (Aᴴ) ^ r * (Aᴴ * A ^ r) * A := by rw [hcomm_pow r]
        _ = ((Aᴴ) ^ r * Aᴴ) * (A ^ r * A) := by noncomm_ring
        _ = (Aᴴ) ^ (r + 1) * A ^ (r + 1) := by rw [← pow_succ, ← pow_succ]
  have hHpow : H ^ k = 0 := by
    rw [hpow_all k, hnil, mul_zero]
  have hH0 : H = 0 := hermitian_pow_zero_eq_zero hH k hk hHpow
  exact conjTranspose_mul_self_eq_zero hH0

end FutureTubeAndObstruction

end InfoGeometry.Twistor.CayleyPenroseCompactification

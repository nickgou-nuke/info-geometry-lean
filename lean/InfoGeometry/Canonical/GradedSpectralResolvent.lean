/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace InfoGeometry.Canonical.GradedSpectralResolvent
open Matrix Polynomial

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Certified resolvent of a square matrix, with no arbitrary inverse off its domain. -/
structure InverseCertificate (A : Matrix ι ι 𝕜) where
  inverse : Matrix ι ι 𝕜
  left : inverse * A = 1
  right : A * inverse = 1

namespace InverseCertificate
variable {A : Matrix ι ι 𝕜}

theorem det_ne_zero (C : InverseCertificate A) : A.det ≠ 0 := by
  intro h
  have hc := congrArg Matrix.det C.right
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at hc
  exact zero_ne_one hc

/-- The certified inverse agrees with mathlib's inverse on the invertible domain. -/
theorem inverse_eq (C : InverseCertificate A) : C.inverse = A⁻¹ := by
  have h := isUnit_iff_ne_zero.mpr C.det_ne_zero
  calc C.inverse = C.inverse * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv _ h, mul_one]
    _ = A⁻¹ := by rw [← mul_assoc, C.left, one_mul]

end InverseCertificate

/-- Native mathlib determinant Taylor coefficient promoted to an analytic derivative. -/
theorem det_line_at_zero (M : Matrix ι ι 𝕜) :
    HasDerivAt (fun t : 𝕜 => (1 + t • M).det) M.trace 0 := by
  let p : 𝕜[X] := (1 + (X : 𝕜[X]) • M.map Polynomial.C).det
  have h := p.hasDerivAt (0 : 𝕜)
  have he : p.derivative.eval 0 = M.trace := Matrix.derivative_det_one_add_X_smul M
  rw [he] at h
  convert h using 1
  funext t
  change (1 + t • M).det = (Polynomial.evalRingHom t) p
  rw [show p = (1 + (X : 𝕜[X]) • M.map Polynomial.C).det from rfl, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split_ifs <;> simp only [Polynomial.eval_one, Polynomial.eval_zero] <;> ring

/-- The full, noncommutative Jacobi directional derivative at an invertible matrix. -/
theorem jacobi_affine (A B : Matrix ι ι 𝕜) (C : InverseCertificate A) :
    HasDerivAt (fun t : 𝕜 => (A + t • B).det)
      (A.det * (C.inverse * B).trace) 0 := by
  have hh := (det_line_at_zero (C.inverse * B)).const_mul A.det
  convert hh using 1
  funext t
  have he : A + t • B = A * (1 + t • (C.inverse * B)) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← mul_assoc, C.right, one_mul]
  rw [he, Matrix.det_mul]

def pencil (H : Matrix ι ι 𝕜) (z : 𝕜) : Matrix ι ι 𝕜 := z • 1 - H

def spectralDet (H : Matrix ι ι 𝕜) (z : 𝕜) : 𝕜 := (pencil H z).det

omit [Fintype ι] in
theorem pencil_shift (H : Matrix ι ι 𝕜) (z t : 𝕜) :
    pencil H t = pencil H z + (t-z) • (1 : Matrix ι ι 𝕜) := by
  unfold pencil
  rw [sub_smul]
  abel

theorem spectralDet_deriv (H : Matrix ι ι 𝕜) (z : 𝕜)
    (C : InverseCertificate (pencil H z)) :
    HasDerivAt (spectralDet H) (spectralDet H z * C.inverse.trace) z := by
  have hh := jacobi_affine (pencil H z) 1 C
  have hd : HasDerivAt (fun t : 𝕜 => t-z) 1 z := (hasDerivAt_id z).sub_const z
  have hzero : (fun t : 𝕜 => t-z) z = 0 := sub_self z
  -- Apply the composition at the actual evaluation point.
  have hc' := hh.comp_of_eq z (h := fun t : 𝕜 => t-z) hd hzero.symm
  simp only [mul_one] at hc'
  convert hc' using 1
  · funext t
    exact congrArg Matrix.det (pencil_shift H z t)
  · rfl

/-- A grading-preserving pencil over an ordinary field. -/
def spectralBerezinian (E : Matrix ι ι 𝕜) (O : Matrix κ κ 𝕜) (z : 𝕜) : 𝕜 :=
  spectralDet E z / spectralDet O z

def supertrace (E : Matrix ι ι 𝕜) (O : Matrix κ κ 𝕜) : 𝕜 :=
  E.trace - O.trace

theorem spectralBerezinian_deriv (E : Matrix ι ι 𝕜) (O : Matrix κ κ 𝕜)
    (z : 𝕜) (CE : InverseCertificate (pencil E z)) (CO : InverseCertificate (pencil O z)) :
    HasDerivAt (spectralBerezinian E O)
      (spectralBerezinian E O z * supertrace CE.inverse CO.inverse) z := by
  have hO : spectralDet O z ≠ 0 := CO.det_ne_zero
  have h := (spectralDet_deriv E z CE).div (spectralDet_deriv O z CO) hO
  convert h using 1
  · rfl
  · unfold spectralBerezinian supertrace
    field_simp [hO]

/-- Branch-free graded trace--determinant--resolvent correspondence. -/
theorem spectral_log_derivative (E : Matrix ι ι 𝕜) (O : Matrix κ κ 𝕜)
    (z : 𝕜) (CE : InverseCertificate (pencil E z)) (CO : InverseCertificate (pencil O z)) :
    deriv (spectralBerezinian E O) z / spectralBerezinian E O z =
      supertrace CE.inverse CO.inverse := by
  rw [(spectralBerezinian_deriv E O z CE CO).deriv]
  have h : spectralBerezinian E O z ≠ 0 := div_ne_zero CE.det_ne_zero CO.det_ne_zero
  field_simp [h]

/-- The nonzero determinant test constructs the native inverse certificate. -/
def certificateOfDet {A : Matrix ι ι 𝕜} (h : A.det ≠ 0) : InverseCertificate A where
  inverse := A⁻¹
  left := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)
  right := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)

theorem spectralDet_charpoly (H : Matrix ι ι 𝕜) (z : 𝕜) :
    spectralDet H z = H.charpoly.eval z := by
  rw [Matrix.eval_charpoly, spectralDet, pencil, Matrix.scalar]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [Matrix.smul_apply, h]

/-- First resolvent identity, with fully certified inverses at both points. -/
theorem resolvent_identity (H : Matrix ι ι 𝕜) (z w : 𝕜)
    (Cz : InverseCertificate (pencil H z)) (Cw : InverseCertificate (pencil H w)) :
    Cz.inverse - Cw.inverse = (w-z) • (Cz.inverse * Cw.inverse) := by
  have hp : pencil H w - pencil H z = (w-z) • (1 : Matrix ι ι 𝕜) := by
    rw [pencil_shift H z w]
    abel
  calc Cz.inverse - Cw.inverse =
      Cz.inverse * (pencil H w - pencil H z) * Cw.inverse := by
        rw [Matrix.mul_sub, Matrix.sub_mul, mul_assoc Cz.inverse (pencil H w), Cw.right,
          Cz.left, mul_one, one_mul]
    _ = _ := by rw [hp, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- Changing the grading reverses both the quotient and the supertrace. -/
theorem grade_swap (E : Matrix ι ι 𝕜) (O : Matrix κ κ 𝕜) (z : 𝕜) :
    spectralBerezinian O E z = (spectralBerezinian E O z)⁻¹ := by
  simp [spectralBerezinian, inv_div]

omit [DecidableEq ι] [DecidableEq κ] in
theorem supertrace_swap (E : Matrix ι ι 𝕜) (O : Matrix κ κ 𝕜) :
    supertrace O E = -supertrace E O := by
  unfold supertrace
  exact (neg_sub _ _).symm

/-- On the real nonvanishing locus, the actual real log(abs Ber) derivative. -/
theorem real_logBer_deriv (E : Matrix ι ι ℝ) (O : Matrix κ κ ℝ)
    (z : ℝ) (CE : InverseCertificate (pencil E z)) (CO : InverseCertificate (pencil O z)) :
    HasDerivAt (fun t => Real.log (spectralBerezinian E O t))
      (supertrace CE.inverse CO.inverse) z := by
  have hn : spectralBerezinian E O z ≠ 0 := div_ne_zero CE.det_ne_zero CO.det_ne_zero
  have h := (spectralBerezinian_deriv E O z CE CO).log hn
  convert h using 1
  field_simp [hn]

/-- The inverse pencil admits a real logarithmic derivative on its certified locus. -/
theorem affine_det_deriv (A B : Matrix ι ι 𝕜) (z : 𝕜)
    (C : InverseCertificate (A + z • B)) :
    HasDerivAt (fun t : 𝕜 => (A + t • B).det)
      ((A + z • B).det * (C.inverse * B).trace) z := by
  have hh := jacobi_affine (A + z • B) B C
  have hd : HasDerivAt (fun t : 𝕜 => t-z) 1 z := (hasDerivAt_id z).sub_const z
  have hc := hh.comp_of_eq z (h := fun t : 𝕜 => t-z) hd (sub_self z).symm
  simp only [mul_one] at hc
  convert hc using 1
  funext t
  congr 1
  rw [sub_smul]
  abel

end InfoGeometry.Canonical.GradedSpectralResolvent

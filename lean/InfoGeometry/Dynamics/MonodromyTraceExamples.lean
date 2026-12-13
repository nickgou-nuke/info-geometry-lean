/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Dynamics.MatrixZetaSpectralDisk
import InfoGeometry.Algebra.ShearMonodromy
import InfoGeometry.Clifford.LogCftMonodromy

/-!
# Two monodromy matrices and their trace information

For the integral shear word the reversed characteristic polynomial gives
the denominator in a closed analytic trace identity. For logarithmic
monodromy the nilpotent shear is invisible in that denominator. Its
normalized upper-right entry still recovers the winding number.
-/

namespace InfoGeometry.Dynamics.MonodromyTraceExamples

open Matrix Polynomial
open InfoGeometry.Dynamics.DynamicalZetaFunction
open InfoGeometry.Algebra.ElementaryShearRoundtrip
open InfoGeometry.Clifford.LogCftMonodromy

theorem shear_reverse (z : ℤ) :
    InfoGeometry.Algebra.ShearMonodromy.A.charpoly.reverse.eval z = 1 - 3*z + z^2 := by
  rw [InfoGeometry.Algebra.ShearMonodromy.charpoly_A, eval_reverse_charpoly,
    det_one_sub_smul_two, trace_roundtrip, det_roundtrip]
  norm_num

/-- The complex realization of the same word and its convergent trace formula. -/
theorem shear_trace_zeta (z : ℂ)
    (hz : ∀ a ∈ (roundtrip (1 : ℂ) 1 : Matrix (Fin 2) (Fin 2) ℂ).charpoly.roots,
      ‖z*a‖ < 1) :
    Complex.exp (∑' k : ℕ, (z^(k+1) / (k+1 : ℂ)) *
      ((roundtrip (1 : ℂ) 1 : Matrix (Fin 2) (Fin 2) ℂ)^(k+1)).trace) =
      (1 - 3*z + z^2)⁻¹ := by
  have he := (matrix_zeta_spectral_disk _ z hz).2
  rw [det_one_sub_smul_two, trace_roundtrip, det_roundtrip, Complex.exp_neg] at he
  norm_num at he
  exact (inv_eq_iff_eq_inv.mp he.symm)

/-- The characteristic polynomial cannot see the upper-right entry. -/
theorem equal_diagonal_charpoly (a b : ℂ) :
    (upperJordan a b).charpoly = (X - C a)^2 := by
  rw [Matrix.charpoly_fin_two]
  simp [upperJordan, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

theorem jordan_denominator (h z : ℂ) :
    (hadjiivanovMonodromy h).charpoly.reverse.eval z = (1 - z * lcftPhase h)^2 := by
  rw [eval_reverse_charpoly, det_one_sub_smul_two]
  simp [hadjiivanovMonodromy, upperJordan, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

theorem jordan_trace (h : ℂ) (k : ℕ) :
    ((hadjiivanovMonodromy h)^k).trace = 2 * lcftPhase h ^ k := by
  rw [hadjiivanovMonodromy_pow_winding]
  simp [Matrix.trace, Fin.sum_univ_two, jordanNilpotent]
  ring

/-- Division is certified by the nonvanishing of the exponential and of π. -/
theorem read_winding (h : ℂ) (k : ℕ) :
    ((hadjiivanovMonodromy h)^k) 0 1 / (lcftPhase h ^ k * logShearBase) = (k : ℂ) := by
  have hphase : lcftPhase h ≠ 0 := Complex.exp_ne_zero _
  have hbase : logShearBase ≠ 0 := by
    unfold logShearBase
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [div_eq_iff (mul_ne_zero (pow_ne_zero _ hphase) hbase), hadjiivanovMonodromy_pow_winding]
  simp [jordanNilpotent]
  ring

/-- At conformal weight i/2 the diagonal factor is precisely exp(π). -/
theorem phase_at_I_half : lcftPhase (Complex.I / 2) = (Real.exp Real.pi : ℂ) := by
  rw [lcftPhase, Complex.ofReal_exp]
  congr 1
  calc
    _ = -(Complex.I^2) * (Real.pi : ℂ) := by ring
    _ = _ := by rw [Complex.I_sq]; ring

end InfoGeometry.Dynamics.MonodromyTraceExamples

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import InfoGeometry.Clifford.LogCftMonodromy
import InfoGeometry.Algebra.ShearMonodromy
import InfoGeometry.Dynamics.MatrixZetaSpectralDisk

/-!
# Monodromy Traces, Shear Zeta, and Nilpotent Winding Readout

Connects the shear monodromy (`ShearMonodromy`), the spectral-disk matrix zeta
identity (`MatrixZetaSpectralDisk`), and the Hadjiivanov logarithmic CFT
monodromy (`LogCftMonodromy`):

1. `det_one_sub_smul_shearM` and `shear_reverse`: determinant and reverse
   characteristic polynomial of the integral shear roundtrip.
2. `shear_trace_zeta`: its convergent trace-zeta identity on the spectral disk.
3. `phase_at_I_half`: `lcftPhase (I / 2) = Real.exp Real.pi`.
4. `hadjiivanovMonodromy_charpoly`: `(hadjiivanovMonodromy h).charpoly = (X - C (lcftPhase h)) ^ 2`.
5. `hadjiivanovMonodromy_det_one_sub`: `det (1 - z • hadjiivanovMonodromy h) = (1 - z * lcftPhase h) ^ 2`.
6. `hadjiivanovMonodromy_pow_trace` and `hadjiivanovMonodromy_winding_readout`.
-/

noncomputable section

namespace InfoGeometry.Dynamics.MonodromyTraceExamples

open InfoGeometry.Clifford.LogCftMonodromy
open InfoGeometry.Algebra.ShearMonodromy
open InfoGeometry.Algebra.ElementaryShearRoundtrip
open InfoGeometry.Dynamics.MatrixZetaSpectralDisk

/-- Reversed characteristic determinant `det (1 - z • shearM) = 1 - 3z + z^2`
determining the matrix trace zeta function `ζ_M(z) = 1 / (1 - 3z + z^2)`. -/
theorem det_one_sub_smul_shearM (z : ℂ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) - z • shearM.map (Int.castRingHom ℂ)).det =
      1 - 3 * z + z ^ 2 := by
  rw [det_one_sub_smul_fin2]
  have htr : (shearM.map (Int.castRingHom ℂ)).trace = 3 := by
    simp [shearM, Matrix.trace, Fin.sum_univ_two]
  have hdet : (shearM.map (Int.castRingHom ℂ)).det = 1 := by
    rw [Matrix.det_fin_two]
    norm_num [shearM]
  rw [htr, hdet]
  ring

/-- The integral homology matrix has reverse characteristic polynomial
`1 - 3 z + z^2`, the same denominator as the shear roundtrip. -/
theorem shear_reverse (z : ℤ) :
    InfoGeometry.Algebra.ShearMonodromy.A.charpoly.reverse.eval z =
      1 - 3*z + z^2 := by
  rw [InfoGeometry.Algebra.ShearMonodromy.charpoly_A,
    eval_reverse_charpoly, det_one_sub_smul_fin2,
    trace_roundtrip (1 : ℤ) 1, det_roundtrip (1 : ℤ) 1]
  ring

/-- The complex shear roundtrip has the convergent trace-zeta formula on its
characteristic-root spectral disk. -/
theorem shear_trace_zeta (z : ℂ)
    (hz : ∀ a ∈ (roundtrip (1 : ℂ) 1 : Matrix (Fin 2) (Fin 2) ℂ).charpoly.roots,
      ‖z*a‖ < 1) :
    Complex.exp (∑' k : ℕ, (z^(k+1) / (k+1 : ℂ)) *
      ((roundtrip (1 : ℂ) 1 : Matrix (Fin 2) (Fin 2) ℂ)^(k+1)).trace) =
      (1 - 3*z + z^2)⁻¹ := by
  have he := (matrix_zeta_spectral_disk _ z hz).2
  rw [det_one_sub_smul_fin2, trace_roundtrip (1 : ℂ) 1,
    det_roundtrip (1 : ℂ) 1, Complex.exp_neg] at he
  norm_num at he
  rw [mul_comm z 3] at he
  exact inv_eq_iff_eq_inv.mp he.symm

/-- At `h = i / 2`, the logarithmic CFT phase equals `exp π`. -/
theorem phase_at_I_half :
    lcftPhase (Complex.I / 2) = (Real.exp Real.pi : ℂ) := by
  rw [lcftPhase]
  have harg : -(2 : ℂ) * Complex.I * (Real.pi : ℂ) * (Complex.I / 2) = (Real.pi : ℂ) := by
    calc
      -(2 : ℂ) * Complex.I * (Real.pi : ℂ) * (Complex.I / 2)
          = -(Complex.I * Complex.I) * (Real.pi : ℂ) := by ring
      _ = -(-1) * (Real.pi : ℂ) := by rw [Complex.I_mul_I]
      _ = (Real.pi : ℂ) := by ring
  rw [harg, Complex.ofReal_exp]

private theorem trace_hadjiivanovMonodromy (h : ℂ) :
    (hadjiivanovMonodromy h).trace = 2 * lcftPhase h := by
  simp [hadjiivanovMonodromy, upperJordan, Matrix.trace, Fin.sum_univ_two]
  ring

/-- Characteristic polynomial forgets the nilpotent Jordan shear: `(T - lcftPhase h)^2`. -/
theorem hadjiivanovMonodromy_charpoly (h : ℂ) :
    (hadjiivanovMonodromy h).charpoly =
      (Polynomial.X - Polynomial.C (lcftPhase h)) ^ 2 := by
  rw [Matrix.charpoly_fin_two, trace_hadjiivanovMonodromy, monodromy_is_parabolic]
  simp only [map_mul, map_ofNat, map_pow]
  ring

/-- Reversed determinant `det (1 - z • M(h)) = (1 - z * lcftPhase h)^2`. -/
theorem hadjiivanovMonodromy_det_one_sub (h z : ℂ) :
    (1 - z • hadjiivanovMonodromy h).det = (1 - z * lcftPhase h) ^ 2 := by
  rw [det_one_sub_smul_fin2, trace_hadjiivanovMonodromy, monodromy_is_parabolic]
  ring

/-- Power traces retain only the diagonal phase: `tr (M(h)^k) = 2 * lcftPhase h ^ k`. -/
theorem hadjiivanovMonodromy_pow_trace (h : ℂ) (k : ℕ) :
    (hadjiivanovMonodromy h ^ k).trace = 2 * lcftPhase h ^ k := by
  rw [hadjiivanovMonodromy_pow, upperJordan, Matrix.trace, Fin.sum_univ_two]
  simp [two_mul]

/-- The normalized upper-right nilpotent entry recovers the exact winding count `k`. -/
theorem hadjiivanovMonodromy_winding_readout (h : ℂ) (k : ℕ) :
    (hadjiivanovMonodromy h ^ k) 0 1 / (logShearBase * lcftPhase h ^ k) = (k : ℂ) := by
  rw [hadjiivanovMonodromy_pow, upperJordan]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hbase : logShearBase ≠ 0 := by
    rw [logShearBase]
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hpi
  have hphase : lcftPhase h ^ k ≠ 0 := pow_ne_zero k (Complex.exp_ne_zero _)
  have hden : logShearBase * lcftPhase h ^ k ≠ 0 := mul_ne_zero hbase hphase
  simp [mul_assoc, hden]

/-- The nilpotent upper-right entry is invisible to the characteristic
polynomial when the diagonal entries agree. -/
theorem equal_diagonal_charpoly (a b : ℂ) :
    (upperJordan a b).charpoly = (Polynomial.X - Polynomial.C a) ^ 2 := by
  rw [Matrix.charpoly_fin_two]
  simp [upperJordan, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

theorem jordan_denominator (h z : ℂ) :
    (hadjiivanovMonodromy h).charpoly.reverse.eval z =
      (1 - z * lcftPhase h) ^ 2 := by
  rw [eval_reverse_charpoly, hadjiivanovMonodromy_det_one_sub]

theorem jordan_trace (h : ℂ) (k : ℕ) :
    ((hadjiivanovMonodromy h)^k).trace = 2 * lcftPhase h ^ k :=
  hadjiivanovMonodromy_pow_trace h k

/-- The winding readout is unchanged when the two complex scalar factors in
its denominator are exchanged. -/
theorem read_winding (h : ℂ) (k : ℕ) :
    ((hadjiivanovMonodromy h)^k) 0 1 /
      (lcftPhase h ^ k * logShearBase) = (k : ℂ) := by
  simpa [mul_comm] using hadjiivanovMonodromy_winding_readout h k

end InfoGeometry.Dynamics.MonodromyTraceExamples

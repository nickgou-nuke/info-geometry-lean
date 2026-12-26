/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Ring
import InfoGeometry.Physics.ArithmeticSpectralDeterminant

set_option autoImplicit false

noncomputable section

namespace HilbertPolyaSpectralCriterion

open Matrix
open ArithmeticSpectralDeterminant

/-- Certified finite-dimensional Hilbert–Pólya spectral realization for `Ξ : ℂ → ℂ`. -/
structure FiniteSpectralRealization (n : ℕ) (Xi : ℂ → ℂ) where
  H : Matrix (Fin n) (Fin n) ℂ
  hermitian : H.IsHermitian
  C : ℂ
  C_ne_zero : C ≠ 0
  det_eq : ∀ t : ℂ, Xi t = C * charDet H t

/-- Every eigenvalue of a Hermitian matrix (vector `v ≠ 0` with `(t • 1 - H) *ᵥ v = 0`) is real. -/
theorem hermitian_eigval_im_eq_zero {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) {t : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0)
    (heig : (t • (1 : Matrix (Fin n) (Fin n) ℂ) - H) *ᵥ v = 0) :
    t.im = 0 := by
  have hHv : H *ᵥ v = t • v := by
    have hsub : (t • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v - H *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec] using heig
    have h1 : (t • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v = t • v := by
      simp [Matrix.smul_mulVec]
    rw [h1, sub_eq_zero] at hsub
    exact hsub.symm
  have hdot : star v ⬝ᵥ (H *ᵥ v) = t * (star v ⬝ᵥ v) := by
    rw [hHv, dotProduct_smul, smul_eq_mul]
  have hstar_dot : star (star v ⬝ᵥ (H *ᵥ v)) = star v ⬝ᵥ (H *ᵥ v) := by
    calc star (star v ⬝ᵥ (H *ᵥ v))
        = ∑ i : Fin n, star (star (v i) * (H *ᵥ v) i) := by
            simp only [dotProduct, star_sum, Pi.star_apply]
      _ = ∑ i : Fin n, ∑ j : Fin n, star (v j) * (star (H i j) * v i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Matrix.mulVec, dotProduct, star_mul, star_star, star_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin n, ∑ i : Fin n, star (v j) * (H j i * v i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            have hij : star (H i j) = H j i := by
              simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq j) i
            rw [hij]
      _ = star v ⬝ᵥ (H *ᵥ v) := by
            simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum]
  have hvv_im : (star v ⬝ᵥ v).im = 0 := by
    simp only [dotProduct, Complex.im_sum, Pi.star_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hvv_ne : star v ⬝ᵥ v ≠ 0 := by
    intro h0
    apply hv
    ext i
    have hsum : ∑ j : Fin n, star (v j) * v j = 0 := by simpa [dotProduct] using h0
    have hre : ∑ j : Fin n, (star (v j) * v j).re = 0 := by
      simpa [Complex.re_sum] using congrArg Complex.re hsum
    have hterm : ∀ j : Fin n, 0 ≤ (star (v j) * v j).re := by
      intro j
      simp only [Complex.star_def, Complex.conj_mul']
      norm_cast
      exact sq_nonneg _
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm j)).mp hre i (Finset.mem_univ i)
    simp only [Complex.star_def, Complex.conj_mul'] at hj
    have hj' : ‖v i‖ ^ 2 = 0 := by exact_mod_cast hj
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj')
  have him_zero : (t * (star v ⬝ᵥ v)).im = 0 := by
    have := congrArg Complex.im hstar_dot
    rw [hdot] at this
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  rw [Complex.mul_im, hvv_im, mul_zero, zero_add] at him_zero
  rcases mul_eq_zero.mp him_zero with htim | hre0
  · exact htim
  · exfalso
    apply hvv_ne
    apply Complex.ext
    · exact hre0
    · exact hvv_im

/-- **Conditional Hilbert–Pólya Theorem**:
    If `Ξ` admits a certified finite Hermitian spectral realization `Ξ(t) = C * det(tI - H)`,
    then every zero `t` of `Ξ` is real (`t.im = 0`).
    (Constructing the arithmetic operator `H` itself remains the open problem.) -/
theorem conditional_rh_of_spectral_realization {n : ℕ} {Xi : ℂ → ℂ}
    (R : FiniteSpectralRealization n Xi) {t : ℂ} (ht : Xi t = 0) :
    t.im = 0 := by
  have hdet0 : charDet R.H t = 0 := by
    rw [R.det_eq] at ht
    exact (mul_eq_zero.mp ht).resolve_left R.C_ne_zero
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  exact hermitian_eigval_im_eq_zero R.hermitian hv_ne hv_ker

/-- Critical-line consequence: if `ξ(1/2 + i*t) = Ξ(t) = 0`, then `Re(1/2 + i*t) = 1/2`. -/
theorem critical_line_of_real_zero {t : ℂ} (ht : t.im = 0) :
    ((1 / 2 : ℂ) + Complex.I * t).re = 1 / 2 := by
  simp [ht]

end HilbertPolyaSpectralCriterion

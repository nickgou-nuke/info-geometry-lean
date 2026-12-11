/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation
import InfoGeometry.Canonical.RealBicomplexTwistedTubeKrein
set_option autoImplicit false

/-!
# Candidate: positive Hermitian Pauli matrices and the forward cone

This candidate uses the existing complex Pauli paravector matrix and proves
the finite two-dimensional positive-definiteness criterion by an explicit
quadratic-form completion of squares.
-/

noncomputable section

open scoped ComplexOrder

namespace InfoGeometry.Physics.HermitianPauliTubePositivityCandidate

open Matrix
open InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation
open InfoGeometry.Clifford.LochakRodichevFierzKrein
open InfoGeometry.Canonical.RealBicomplexTwistedTubeKrein

private lemma paravectorMat_entries (x : Fin 4 → ℝ) :
    paravectorMat x =
      !![((x 0 + x 3 : ℝ) : ℂ), (x 1 : ℂ) - Complex.I * x 2;
         (x 1 : ℂ) + Complex.I * x 2, ((x 0 - x 3 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [paravectorMat, pauli4,
      InfoGeometry.Clifford.QuaternionPauliRealForm.sigma1,
      InfoGeometry.Clifford.QuaternionPauliRealForm.sigma2,
      InfoGeometry.Clifford.QuaternionPauliRealForm.sigma3,
      Matrix.sum_apply, Fin.sum_univ_four] <;> ring

/-- The quadratic form of the existing Pauli paravector, written as an
explicit sum of two nonnegative squared-modulus terms. -/
private lemma paravector_quadratic_complete_square
    (x : Fin 4 → ℝ) (w : Fin 2 → ℂ)
    (ha : x 0 + x 3 ≠ 0) :
    star w ⬝ᵥ (paravectorMat x *ᵥ w) =
      (((x 0 + x 3) * Complex.normSq
          (w 0 + (((x 1 : ℂ) - Complex.I * x 2) / (x 0 + x 3)) * w 1)
        + (minkowskiDot x x / (x 0 + x 3)) * Complex.normSq (w 1) : ℝ) : ℂ) := by
  rw [paravectorMat_entries,
    InfoGeometry.Clifford.LochakRodichevFierzKrein.minkowskiDot]
  apply Complex.ext <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.normSq,
      Complex.div_re, Complex.div_im] <;>
    field_simp [ha] <;> ring_nf

/-- The owner paravector is positive definite exactly on the future timelike
cone. -/
theorem paravectorMat_posDef_iff_futureTimelike
    (x : Fin 4 → ℝ) :
    (paravectorMat x).PosDef ↔ futureTimelikeVec x := by
  change (paravectorMat x).PosDef ↔
    (0 < x 0 + x 3 ∧ 0 < minkowskiDot x x)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hHerm, hpos⟩
    have ha : 0 < x 0 + x 3 := by
      let v : Fin 2 → ℂ := ![1, 0]
      have hv : v ≠ 0 := by
        intro hz
        have h0 := congrFun hz 0
        norm_num [v] at h0
      have hdiag := hpos hv
      rw [paravectorMat_entries] at hdiag
      norm_num [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hdiag
      exact_mod_cast hdiag
    have hq : 0 < minkowskiDot x x := by
      let a : ℝ := x 0 + x 3
      let c : ℂ := (x 1 : ℂ) - Complex.I * x 2
      let w : Fin 2 → ℂ := ![-c / a, 1]
      have hw : w ≠ 0 := by
        intro hz
        have := congrFun hz 1
        simp [w] at this
      have hp := hpos hw
      have hcomp := paravector_quadratic_complete_square x w (ne_of_gt ha)
      rw [hcomp] at hp
      have hzero :
          w 0 + (((x 1 : ℂ) - Complex.I * x 2) / (x 0 + x 3)) * w 1 = 0 := by
        dsimp [w, c, a]
        rw [Complex.ofReal_add]
        ring
      have hval :
          (((x 0 + x 3) * Complex.normSq
              (w 0 + (((x 1 : ℂ) - Complex.I * x 2) / (x 0 + x 3)) * w 1)
            + (minkowskiDot x x / (x 0 + x 3)) * Complex.normSq (w 1) : ℝ) : ℂ) =
          (minkowskiDot x x / (x 0 + x 3) : ℝ) := by
        rw [hzero]
        simp [w]
      rw [hval] at hp
      exact (div_pos_iff_of_pos_right ha).mp (by exact_mod_cast hp)
    exact ⟨ha, hq⟩
  · rintro ⟨ha, hq⟩
    refine ⟨paravectorMat_hermitian x, ?_⟩
    intro w hw
    have hcomp := paravector_quadratic_complete_square x w (ne_of_gt ha)
    rw [hcomp]
    have hfirst : 0 ≤ (x 0 + x 3) * Complex.normSq
        (w 0 + (((x 1 : ℂ) - Complex.I * x 2) / (x 0 + x 3)) * w 1) :=
      mul_nonneg ha.le (Complex.normSq_nonneg _)
    by_cases hv : w 1 = 0
    · have hu : w 0 ≠ 0 := by
        intro hu
        apply hw
        ext i
        fin_cases i <;> simp [hu, hv]
      have hsecondzero : Complex.normSq (w 1) = 0 := by simp [hv]
      have hfirstpos : 0 < (x 0 + x 3) * Complex.normSq
          (w 0 + (((x 1 : ℂ) - Complex.I * x 2) / (x 0 + x 3)) * w 1) := by
        have hz : w 0 + (((x 1 : ℂ) - Complex.I * x 2) / (x 0 + x 3)) * w 1 ≠ 0 := by
          simpa [hv] using hu
        exact mul_pos ha (Complex.normSq_pos.mpr hz)
      have hrealpos : 0 <
          (x 0 + x 3) * Complex.normSq
              (w 0 + (((x 1 : ℂ) - Complex.I * x 2) / (x 0 + x 3)) * w 1)
            + (minkowskiDot x x / (x 0 + x 3)) * Complex.normSq (w 1) := by
        rw [hsecondzero, mul_zero, add_zero]
        exact hfirstpos
      exact_mod_cast hrealpos
    · have hsecondpos : 0 < (minkowskiDot x x / (x 0 + x 3)) * Complex.normSq (w 1) :=
        mul_pos (div_pos hq ha) (Complex.normSq_pos.mpr hv)
      have hrealpos : 0 <
          (x 0 + x 3) * Complex.normSq
              (w 0 + (((x 1 : ℂ) - Complex.I * x 2) / (x 0 + x 3)) * w 1)
            + (minkowskiDot x x / (x 0 + x 3)) * Complex.normSq (w 1) :=
        add_pos_of_nonneg_of_pos hfirst hsecondpos
      exact_mod_cast hrealpos

end InfoGeometry.Physics.HermitianPauliTubePositivityCandidate

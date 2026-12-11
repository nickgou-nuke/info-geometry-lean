/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Twistor.PerjesConventions
import InfoGeometry.Twistor.PerjesNullLineCorrespondence
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
set_option autoImplicit false

/-! # Incoming Perjes pairing results on the existing convention owners

The signed incidence map is injective. Its Witt pairing at distinct spacetime
matrices retains the ordered Hermitian difference and factor i. Helicity is
invariant under unit-norm phase scaling, not arbitrary projective scaling.
-/
noncomputable section
namespace InfoGeometry.Twistor.PerjesIncidencePairing
open PenroseIncidence PerjesConventions
open PerjesNullLineCorrespondence
open scoped Matrix ComplexOrder

theorem paperIncidence_injective (X : ComplexSpacetime) :
    Function.Injective (paperIncidence X) :=
  incidenceSign.injective.comp (incidenceLinearMap_injective X)

theorem paperHelicity_phase_invariant (c : ℂ) (hc : c * star c = 1)
    (Z : Twistor4) : paperHelicity (c • Z) = paperHelicity Z := by
  have hc' : star c * c = 1 := by rw [mul_comm]; exact hc
  simp only [paperHelicity, wittPair_smul, hc', one_mul]

/-- The two-point pairing before any Hermitian or coincident-point specialization. -/
theorem paperIncidence_pairing (X Y : ComplexSpacetime) (pi rho : Spinor2) :
    wittPair (paperIncidence X pi) (paperIncidence Y rho) =
      Complex.I * (∑ i, star (pi i) * ((Xᴴ - Y).mulVec rho) i) := by
  simp [paperIncidence_apply, wittPair, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.conjTranspose_apply, smul_eq_mul]
  ring

/-- Same-point Penrose incidence reads the imaginary Hermitian direction with
opposite signs on the two tube choices `X ± iY`. This is the finite twistor
pairing identity; positivity of `Y` is a separate hypothesis/theorem. -/
theorem paperIncidence_imaginary_shift_pairing
    (X Y : ComplexSpacetime) (hX : Xᴴ = X) (hY : Yᴴ = Y) (pi : Spinor2) :
    wittPair (paperIncidence (X + Complex.I • Y) pi)
        (paperIncidence (X + Complex.I • Y) pi) =
      2 * (∑ i : Fin 2, star (pi i) * (Y.mulVec pi) i) ∧
    wittPair (paperIncidence (X - Complex.I • Y) pi)
        (paperIncidence (X - Complex.I • Y) pi) =
      -2 * (∑ i : Fin 2, star (pi i) * (Y.mulVec pi) i) := by
  have hplusAdj : (X + Complex.I • Y)ᴴ = X - Complex.I • Y := by
    simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX, hY,
      Complex.conj_I, sub_eq_add_neg]
  have hminusAdj : (X - Complex.I • Y)ᴴ = X + Complex.I • Y := by
    simp [Matrix.conjTranspose_smul, hX, hY,
      Complex.conj_I, sub_eq_add_neg]
  have hplus :
      (X + Complex.I • Y)ᴴ - (X + Complex.I • Y) =
        (-2 * Complex.I) • Y := by
    rw [hplusAdj]
    ext i j
    simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hminus :
      (X - Complex.I • Y)ᴴ - (X - Complex.I • Y) =
        (2 * Complex.I) • Y := by
    rw [hminusAdj]
    ext i j
    simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcoeffPlus : Complex.I * (-2 * Complex.I) = 2 := by
    calc
      Complex.I * (-2 * Complex.I) = -2 * (Complex.I * Complex.I) := by ring
      _ = 2 := by rw [Complex.I_mul_I]; norm_num
  have hcoeffMinus : Complex.I * (2 * Complex.I) = -2 := by
    calc
      Complex.I * (2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
      _ = -2 := by rw [Complex.I_mul_I]; norm_num
  constructor
  · rw [paperIncidence_pairing, hplus]
    simp only [Matrix.smul_mulVec]
    calc
      Complex.I * (∑ i : Fin 2,
          star (pi i) * ((-2 * Complex.I) * (Y.mulVec pi) i)) =
          ∑ i : Fin 2, Complex.I *
            (star (pi i) * ((-2 * Complex.I) * (Y.mulVec pi) i)) := by
        rw [Finset.mul_sum]
      _ = ∑ i : Fin 2, 2 * (star (pi i) * (Y.mulVec pi) i) := by
        apply Finset.sum_congr rfl
        intro i hi
        calc
          Complex.I * (star (pi i) * ((-2 * Complex.I) * (Y.mulVec pi) i)) =
              (Complex.I * (-2 * Complex.I)) *
                (star (pi i) * (Y.mulVec pi) i) := by ring
          _ = 2 * (star (pi i) * (Y.mulVec pi) i) := by rw [hcoeffPlus]
      _ = 2 * (∑ i : Fin 2, star (pi i) * (Y.mulVec pi) i) := by
        rw [Finset.mul_sum]
  · rw [paperIncidence_pairing, hminus]
    simp only [Matrix.smul_mulVec]
    calc
      Complex.I * (∑ i : Fin 2,
          star (pi i) * ((2 * Complex.I) * (Y.mulVec pi) i)) =
          ∑ i : Fin 2, Complex.I *
            (star (pi i) * ((2 * Complex.I) * (Y.mulVec pi) i)) := by
        rw [Finset.mul_sum]
      _ = ∑ i : Fin 2, -2 * (star (pi i) * (Y.mulVec pi) i) := by
        apply Finset.sum_congr rfl
        intro i hi
        calc
          Complex.I * (star (pi i) * ((2 * Complex.I) * (Y.mulVec pi) i)) =
              (Complex.I * (2 * Complex.I)) *
                (star (pi i) * (Y.mulVec pi) i) := by ring
          _ = -2 * (star (pi i) * (Y.mulVec pi) i) := by rw [hcoeffMinus]
      _ = -2 * (∑ i : Fin 2, star (pi i) * (Y.mulVec pi) i) := by
        rw [Finset.mul_sum]

/-- In the repository's native `+i` incidence convention `ω = i X π`,
the tube signs are opposite to the Perjes paper convention: `X + iY`
has pairing `-2⟨π,Yπ⟩`, while `X - iY` has `+2⟨π,Yπ⟩`.
Thus positive Hermitian `Y` gives the positive self-pairing on the lower tube. -/
theorem incidenceLinearMap_imaginary_shift_pairing
    (X Y : ComplexSpacetime) (hX : Xᴴ = X) (hY : Yᴴ = Y) (pi : Spinor2) :
    wittPair (incidenceLinearMap (X + Complex.I • Y) pi)
        (incidenceLinearMap (X + Complex.I • Y) pi) =
      -2 * (∑ i : Fin 2, star (pi i) * (Y.mulVec pi) i) ∧
    wittPair (incidenceLinearMap (X - Complex.I • Y) pi)
        (incidenceLinearMap (X - Complex.I • Y) pi) =
      2 * (∑ i : Fin 2, star (pi i) * (Y.mulVec pi) i) := by
  have hflip (Z : ComplexSpacetime) :
      wittPair (paperIncidence Z pi) (paperIncidence Z pi) =
        -wittPair (incidenceLinearMap Z pi) (incidenceLinearMap Z pi) := by
    simpa [paperIncidence] using
      (wittPair_incidenceSign (incidenceLinearMap Z pi) (incidenceLinearMap Z pi))
  have hreverse (Z : ComplexSpacetime) :
      wittPair (incidenceLinearMap Z pi) (incidenceLinearMap Z pi) =
        -wittPair (paperIncidence Z pi) (paperIncidence Z pi) := by
    rw [hflip Z]
    simp
  have hpaper := paperIncidence_imaginary_shift_pairing X Y hX hY pi
  constructor
  · calc
      wittPair (incidenceLinearMap (X + Complex.I • Y) pi)
          (incidenceLinearMap (X + Complex.I • Y) pi) =
          -wittPair (paperIncidence (X + Complex.I • Y) pi)
            (paperIncidence (X + Complex.I • Y) pi) := hreverse _
      _ = -(2 * (∑ i : Fin 2, star (pi i) * (Y.mulVec pi) i)) := by
        rw [hpaper.1]
      _ = -2 * (∑ i : Fin 2, star (pi i) * (Y.mulVec pi) i) := by ring
  · calc
      wittPair (incidenceLinearMap (X - Complex.I • Y) pi)
          (incidenceLinearMap (X - Complex.I • Y) pi) =
          -wittPair (paperIncidence (X - Complex.I • Y) pi)
            (paperIncidence (X - Complex.I • Y) pi) := hreverse _
      _ = -(-2 * (∑ i : Fin 2, star (pi i) * (Y.mulVec pi) i)) := by
        rw [hpaper.2]
      _ = 2 * (∑ i : Fin 2, star (pi i) * (Y.mulVec pi) i) := by ring

/-- Positive definiteness of the imaginary tube direction makes the paper
incidence self-pairing strictly positive on `X + iY` and strictly negative on
`X - iY`, for every nonzero spinor. -/
theorem paperIncidence_tube_pairing_positive_of_posDef
    (X Y : ComplexSpacetime) (hX : Xᴴ = X) (hY : Y.PosDef)
    (pi : Spinor2) (hpi : pi ≠ 0) :
    0 < wittPair (paperIncidence (X + Complex.I • Y) pi)
        (paperIncidence (X + Complex.I • Y) pi) ∧
    wittPair (paperIncidence (X - Complex.I • Y) pi)
        (paperIncidence (X - Complex.I • Y) pi) < 0 := by
  have hpair := paperIncidence_imaginary_shift_pairing X Y hX hY.1 pi
  have hquad :
      0 < ∑ i : Fin 2, star (pi i) * (Y.mulVec pi) i := by
    simpa [dotProduct] using hY.dotProduct_mulVec_pos hpi
  constructor
  · rw [hpair.1]
    exact mul_pos (by norm_num : (0 : ℂ) < 2) hquad
  · rw [hpair.2]
    calc
      -2 * (∑ i : Fin 2, star (pi i) * (Y.mulVec pi) i) =
          -(2 * (∑ i : Fin 2, star (pi i) * (Y.mulVec pi) i)) := by ring
      _ < 0 := neg_lt_zero.mpr (mul_pos (by norm_num : (0 : ℂ) < 2) hquad)

/-- Equal incidence is exactly the kernel condition on the matrix difference. -/
theorem paperIncidence_equal_iff (X Y : ComplexSpacetime) (p : Spinor2) :
    paperIncidence X p = paperIncidence Y p ↔ (X - Y).mulVec p = 0 := by
  constructor
  · intro h
    have he := congrArg (fun Z : Twistor4 => Complex.I • Z.1) h
    simp [paperIncidence_apply, smul_smul] at he
    rw [Matrix.sub_mulVec, he, sub_self]
  · intro h
    have he : X.mulVec p = Y.mulVec p := by
      exact sub_eq_zero.mp (by simpa [Matrix.sub_mulVec] using h)
    simp [paperIncidence_apply, he]

/-- The affine fibre can be based at any Hermitian incident point. -/
theorem real_incidence_fiber (X Y : ComplexSpacetime) (hX : Xᴴ = X)
    (p : Spinor2) (hp : p ≠ 0) :
    (Yᴴ = Y ∧ paperIncidence Y p = paperIncidence X p) ↔
      ∃ t : ℝ, Y = X + t • PerjesNullLineCorrespondence.lineDirection p := by
  constructor
  · rintro ⟨hY, hinc⟩
    have hd : (Y - X)ᴴ = Y - X := by simp [hY, hX]
    have he := hermitian_kernel_line (Y - X) p hp hd
      ((paperIncidence_equal_iff Y X p).mp hinc)
    exact ⟨(Matrix.trace (Y - X)).re / spinorNormSq p,
      (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)⟩
  · rintro ⟨t, rfl⟩
    constructor
    · simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX,
        lineDirection_hermitian]
    · apply (paperIncidence_equal_iff _ _ p).mpr
      simp [Matrix.smul_mulVec, lineDirection_mulVec]

end InfoGeometry.Twistor.PerjesIncidencePairing

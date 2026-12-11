/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.TorsionSpinorEinsteinFinite
import InfoGeometry.Clifford.DaviauBertrandSpinorLorentzLift
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# A real three-index spin current and its actual spin-frame covariance

The carrier is the existing real eight-component Daviau spinor.  The current
is the existing Rodichev alternating tensor evaluated on the *constructed*
axial bilinear, rather than on a supplied vector:

`S(Phi) a b c = sum d, epsilon a b c d * axialCurrentSigma Phi d`.

All three slots are used.  Adjacent and outer-slot antisymmetry, a nonzero
first-slot-sensitive witness, the real Clifford-matrix coupling identity,
and the `SL(2,C)` pullback law are proved below.  The pullback law uses the
repository's actual `lorentzDilationMat8` spin action and
`lorentzDilationMat` vector action; no covariance field is added to a packet.

The old `TorsionSpinorGammaBridge.gammaSpinorSource` remains a separate API.
This file does not identify this finite tensor with a variational continuum
spin current, and does not change the finite stress owner's Euclidean index
contractions into Lorentzian contractions.
-/

noncomputable section

namespace InfoGeometry.Canonical.TorsionSpinorCurrent

open Matrix
open scoped BigOperators
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Clifford.DaviauRealDirac8x8
open InfoGeometry.Clifford.LochakRodichevFierzKrein
open InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation
open InfoGeometry.Clifford.DaviauBertrandSpinorLorentzLift
open InfoGeometry.Canonical.TorsionSpinorEinsteinFinite

set_option maxHeartbeats 2000000

/-- The axial dual is a real, totally alternating three-index tensor. -/
def realSpinCurrent (Phi : Vec8R) : Tensor3 :=
  rodichevTorsion (axialCurrentSigma Phi)

theorem realSpinCurrent_swap12 (Phi : Vec8R) (a b c : Fin 4) :
    realSpinCurrent Phi b a c = -realSpinCurrent Phi a b c :=
  rodichevTorsion_antisymm12 (axialCurrentSigma Phi) a b c

theorem realSpinCurrent_swap23 (Phi : Vec8R) (a b c : Fin 4) :
    realSpinCurrent Phi a c b = -realSpinCurrent Phi a b c :=
  rodichevTorsion_antisymm23 (axialCurrentSigma Phi) a b c

theorem realSpinCurrent_swap13 (Phi : Vec8R) (a b c : Fin 4) :
    realSpinCurrent Phi c b a = -realSpinCurrent Phi a b c := by
  calc
    realSpinCurrent Phi c b a = -realSpinCurrent Phi b c a :=
      realSpinCurrent_swap12 Phi b c a
    _ = realSpinCurrent Phi b a c := by
      rw [realSpinCurrent_swap23 Phi b a c, neg_neg]
    _ = -realSpinCurrent Phi a b c := realSpinCurrent_swap12 Phi a b c

theorem realSpinCurrent_cycle (Phi : Vec8R) (a b c : Fin 4) :
    realSpinCurrent Phi c a b = realSpinCurrent Phi a b c := by
  rw [realSpinCurrent_swap12 Phi a c b,
    realSpinCurrent_swap23 Phi a b c, neg_neg]

@[simp] theorem realSpinCurrent_repeat12 (Phi : Vec8R) (a c : Fin 4) :
    realSpinCurrent Phi a a c = 0 := by
  have h := realSpinCurrent_swap12 Phi a a c
  linarith

@[simp] theorem realSpinCurrent_repeat23 (Phi : Vec8R) (a b : Fin 4) :
    realSpinCurrent Phi a b b = 0 := by
  have h := realSpinCurrent_swap23 Phi a b b
  linarith

@[simp] theorem realSpinCurrent_repeat13 (Phi : Vec8R) (a b : Fin 4) :
    realSpinCurrent Phi a b a = 0 := by
  have h := realSpinCurrent_swap13 Phi a b a
  linarith

/-- Compatibility with the existing finite torsion source interface. -/
def realSpinorSource (Phi : Vec8R) : SpinorSourcePacket where
  S := realSpinCurrent Phi
  antisymm := fun a b c => realSpinCurrent_swap23 Phi a c b

theorem realSpinorTorsion_antisymm (kappa beta : ℝ) (Phi : Vec8R)
    (a b c : Fin 4) :
    spinorTorsion kappa beta (realSpinorSource Phi).S a b c =
      -spinorTorsion kappa beta (realSpinorSource Phi).S a c b :=
  spinorTorsion_antisymm kappa beta (realSpinorSource Phi) a b c

theorem realSpinCurrent_contorsion_antisymm12 (Phi : Vec8R) (a b c : Fin 4) :
    contorsion (realSpinCurrent Phi) a b c =
      -contorsion (realSpinCurrent Phi) b a c :=
  contorsion_antisymm12_of_total_antisymm (realSpinCurrent Phi)
    (realSpinCurrent_swap12 Phi) (realSpinCurrent_cycle Phi) a b c

/-- The chosen orientation is `epsilon 0 1 2 3 = 1`. -/
theorem realSpinCurrent_123 (Phi : Vec8R) :
    realSpinCurrent Phi 1 2 3 = -axialCurrentSigma Phi 0 := by
  norm_num [realSpinCurrent, rodichevTorsion, leviCivita4, Fin.sum_univ_succ]

/-- A fixed real spinor whose axial time component is two. -/
def spinCurrentWitness : Vec8R := ![1, 0, 0, 0, 0, 0, 0, 1]

theorem realSpinCurrent_witness :
    realSpinCurrent spinCurrentWitness 1 2 3 = -2 := by
  rw [realSpinCurrent_123, axialCurrentSigma0_expand]
  norm_num [spinCurrentWitness]

/-- The first index cannot be erased: these two entries have the same last
two indices, but are different for the same spinor. -/
theorem realSpinCurrent_first_index_changes :
    realSpinCurrent spinCurrentWitness 1 2 3 ≠
      realSpinCurrent spinCurrentWitness 2 2 3 := by
  rw [realSpinCurrent_witness, realSpinCurrent_repeat12]
  norm_num

theorem realSpinCurrent_not_identically_zero :
    ∃ (Phi : Vec8R) (a b c : Fin 4), realSpinCurrent Phi a b c ≠ 0 := by
  refine ⟨spinCurrentWitness, 1, 2, 3, ?_⟩
  rw [realSpinCurrent_witness]
  norm_num

/-- The new source is tied to the existing noncommutative real gamma
operators by the proved Rodichev axial reduction, with its exact ordering
and factor six. -/
theorem realSpinCurrent_clifford_coupling (Phi : Vec8R) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
      realSpinCurrent Phi a b c • (gammaR b * gammaR a * gammaR c)) =
      (6 : ℝ) • ∑ d : Fin 4,
        axialCurrentSigma Phi d • (gammaLowR d * gamma0123R) := by
  exact rodichev_skew_torsion_axial_reduction (axialCurrentSigma Phi)

/-! ## Multilinear evaluation and determinant naturality -/

/-- Evaluation of the three-index tensor on three real spacetime vectors. -/
def spinCurrentEval (Phi : Vec8R) (u v w : Fin 4 → ℝ) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
    u a * v b * w c * realSpinCurrent Phi a b c

/-- Rows are ordered `(u,v,w,sigma)`, fixing the orientation convention. -/
def spinCurrentFrame (sigma u v w : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![u, v, w, sigma]

/-- The frame transformations use the full noncommutative real matrix
algebra. Its two opposite matrix units have different ordered products. -/
theorem frame_matrix_units_noncommute :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) h
  simpa [Matrix.mul_apply, Matrix.single, Fin.sum_univ_succ] using h00

/-- The epsilon contraction is the determinant with the axial vector in
the last row.  This identifies the component formula with the actual
alternating volume form. -/
theorem spinCurrentEval_eq_det (Phi : Vec8R) (u v w : Fin 4 → ℝ) :
    spinCurrentEval Phi u v w =
      (spinCurrentFrame (axialCurrentSigma Phi) u v w).det := by
  rw [Matrix.det_succ_row_zero]
  simp only [spinCurrentEval, realSpinCurrent, rodichevTorsion,
    spinCurrentFrame, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
    Fin.succAbove, Fin.castSucc, Fin.succ]
  norm_num [leviCivita4, Fin.lt_def, -Fin.val_fin_lt] <;> ring

theorem spinCurrentEval_add_left (Phi : Vec8R) (u u' v w : Fin 4 → ℝ) :
    spinCurrentEval Phi (u + u') v w =
      spinCurrentEval Phi u v w + spinCurrentEval Phi u' v w := by
  simp only [spinCurrentEval, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem spinCurrentEval_add_middle (Phi : Vec8R) (u v v' w : Fin 4 → ℝ) :
    spinCurrentEval Phi u (v + v') w =
      spinCurrentEval Phi u v w + spinCurrentEval Phi u v' w := by
  simp only [spinCurrentEval, Pi.add_apply, mul_add, add_mul,
    Finset.sum_add_distrib]

theorem spinCurrentEval_add_right (Phi : Vec8R) (u v w w' : Fin 4 → ℝ) :
    spinCurrentEval Phi u v (w + w') =
      spinCurrentEval Phi u v w + spinCurrentEval Phi u v w' := by
  simp only [spinCurrentEval, Pi.add_apply, mul_add, add_mul,
    Finset.sum_add_distrib]

/-- Simultaneous vector transport acts on the row frame on the right by
the transpose.  No inverse or metric assumption is needed. -/
theorem spinCurrentFrame_transform (R : Matrix (Fin 4) (Fin 4) ℝ)
    (sigma u v w : Fin 4 → ℝ) :
    spinCurrentFrame (R *ᵥ sigma) (R *ᵥ u) (R *ᵥ v) (R *ᵥ w) =
      spinCurrentFrame sigma u v w * R.transpose := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;>
    simp [spinCurrentFrame, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, mul_comm]

/-- The full matrix-spinor action gives the volume-density transformation
law, including singular matrices.  The factor is `det R(M)=|det M|^4`. -/
theorem spinCurrentEval_dilation_covariance
    (M : InfoGeometry.Algebra.FiniteSpin.Mat2C) (Phi : Vec8R)
    (u v w : Fin 4 → ℝ) :
    spinCurrentEval (lorentzDilationMat8 M *ᵥ Phi)
        (lorentzDilationMat M *ᵥ u)
        (lorentzDilationMat M *ᵥ v)
        (lorentzDilationMat M *ᵥ w) =
      (Complex.normSq M.det) ^ 2 * spinCurrentEval Phi u v w := by
  have hSigma : axialCurrentSigma (lorentzDilationMat8 M *ᵥ Phi) =
      lorentzDilationMat M *ᵥ axialCurrentSigma Phi :=
    funext (lorentzDilationMat8_bilinear_covariance M Phi).2.2.2.2.2
  simp only [spinCurrentEval_eq_det]
  rw [hSigma, spinCurrentFrame_transform, Matrix.det_mul,
    Matrix.det_transpose, lorentzDilationMat_det]
  ring

/-- An actual `SL(2,C)` instance: the real three-form is invariant under
simultaneous transport of the spinor and all three argument vectors. -/
theorem spinCurrentEval_sl2c_covariance
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (Phi : Vec8R)
    (u v w : Fin 4 → ℝ) :
    spinCurrentEval (lorentzDilationMat8 M.1 *ᵥ Phi)
        (lorentzDilationMat M.1 *ᵥ u)
        (lorentzDilationMat M.1 *ᵥ v)
        (lorentzDilationMat M.1 *ᵥ w) = spinCurrentEval Phi u v w := by
  simpa only [M.prop, Complex.normSq_one, one_pow, one_mul] using
    spinCurrentEval_dilation_covariance M.1 Phi u v w

def coordinateVector (a : Fin 4) : Fin 4 → ℝ :=
  fun i => if i = a then 1 else 0

theorem spinCurrentEval_coordinateVector (Phi : Vec8R) (a b c : Fin 4) :
    spinCurrentEval Phi (coordinateVector a) (coordinateVector b)
      (coordinateVector c) = realSpinCurrent Phi a b c := by
  simp [spinCurrentEval, coordinateVector, ite_mul, mul_ite]

theorem mulVec_coordinateVector (R : Matrix (Fin 4) (Fin 4) ℝ) (a : Fin 4) :
    R *ᵥ coordinateVector a = fun i => R i a := by
  ext i
  simp [Matrix.mulVec, dotProduct, coordinateVector, mul_ite]

/-- All three lower indices transform.  This pullback statement avoids
silently identifying a covariant three-form with three upper vector indices. -/
theorem realSpinCurrent_sl2c_components
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (Phi : Vec8R)
    (a b c : Fin 4) :
    (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
      lorentzDilationMat M.1 i a * lorentzDilationMat M.1 j b *
        lorentzDilationMat M.1 k c *
          realSpinCurrent (lorentzDilationMat8 M.1 *ᵥ Phi) i j k) =
      realSpinCurrent Phi a b c := by
  have h := spinCurrentEval_sl2c_covariance M Phi
    (coordinateVector a) (coordinateVector b) (coordinateVector c)
  rw [spinCurrentEval_coordinateVector] at h
  simpa only [mulVec_coordinateVector, spinCurrentEval] using h

end InfoGeometry.Canonical.TorsionSpinorCurrent

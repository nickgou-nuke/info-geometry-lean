/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Jordan.BurgStein
import InfoGeometry.Probability.GaussianTraceLogdet
import InfoGeometry.Architecture.MatrixSymmetricConeFisherRao
import InfoGeometry.Geometry.RealMatrixFisherRadial
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Matrix.Normed
set_option autoImplicit false

/-!
# Gaussian measure KL, Burg--Stein loss, and covariance scale/shape

This bridge evaluates Mathlib's KL divergence on the actual centered Gaussian
measures with the existing real SPD matrices as covariances. It connects that
value to the existing `Jordan.steinLoss`, including its exact global scale and
determinant-one shape decomposition. No covariance commutativity is required.

The real trace--logdet expression is proved nonnegative independently of the
`ENNReal.ofReal` formula, so its real-valued evaluation has no clipping gap.
The determinant-one relative matrix need not itself be symmetric; its trace
bound follows by scaling the source SPD covariance and applying the full
relative covariance inequality.
-/

noncomputable section

namespace InfoGeometry.Canonical.GaussianBurgStein

open Matrix MeasureTheory ProbabilityTheory InformationTheory
open InfoGeometry.Jordan
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ}

/-- The precision matrix of an SPD covariance, retained in the SPD cone. -/
noncomputable def precisionCovariance (P : SPD n) : SPD n where
  mat := P.mat⁻¹
  symm := by
    change Matrix.transpose P.mat⁻¹ = P.mat⁻¹
    rw [Matrix.transpose_nonsing_inv, P.transpose_eq_self]
  pos := P.pos.inv

/-- Matrix entries of covariance and precision coordinates invert each other
on the full SPD cone. -/
theorem precisionCovariance_involutive (P : SPD n) :
    precisionCovariance (precisionCovariance P) = P := by
  apply SPD.ext
  change P.mat⁻¹⁻¹ = P.mat
  exact Matrix.nonsing_inv_nonsing_inv P.mat
    (isUnit_iff_ne_zero.mpr P.det_ne_zero)

/-- Matrix velocity of the covariance-affine path on the SPD cone. -/
theorem hasDerivAt_covarianceSegment (P Q : SPD n) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => (1 - s) • P.mat + s • Q.mat)
      (Q.mat - P.mat) t := by
  have hline₀ :=
    ((hasDerivAt_id t).smul_const (Q.mat - P.mat)).const_add P.mat
  have hline : HasDerivAt
      (fun s : ℝ => P.mat + s • (Q.mat - P.mat))
      (Q.mat - P.mat) t := by
    simpa using hline₀
  convert hline using 1
  funext s
  ext i j
  simp [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- Every covariance-affine segment stays in the SPD cone, including its
endpoints. -/
theorem covarianceSegment_posDef (P Q : SPD n) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (((1 - t) • P.mat + t • Q.mat).PosDef) := by
  by_cases ht : t = 0
  · subst t
    simpa using P.pos
  by_cases ht' : t = 1
  · subst t
    simp only [sub_self, zero_smul, one_smul, zero_add]
    exact Q.pos
  have htpos : 0 < t := lt_of_le_of_ne ht₀ (Ne.symm ht)
  have htlt : t < 1 := lt_of_le_of_ne ht₁ ht'
  have hleft : 0 < 1 - t := by linarith
  have hright : 0 < t := htpos
  exact (P.pos.smul hleft).add (Q.pos.smul hright)

/-- The covariance-affine `m`-segment as an actual curve in the SPD cone. -/
noncomputable def covarianceSegmentSPD (P Q : SPD n) (t : ℝ)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : SPD n where
  mat := (1 - t) • P.mat + t • Q.mat
  symm := by
    have hpos := covarianceSegment_posDef P Q ht₀ ht₁
    exact hpos.isHermitian
  pos := covarianceSegment_posDef P Q ht₀ ht₁

@[simp] theorem covarianceSegmentSPD_zero (P Q : SPD n) :
    (covarianceSegmentSPD P Q 0 (by norm_num) (by norm_num)).mat = P.mat := by
  simp [covarianceSegmentSPD]

@[simp] theorem covarianceSegmentSPD_one (P Q : SPD n) :
    (covarianceSegmentSPD P Q 1 (by norm_num) (by norm_num)).mat = Q.mat := by
  simp [covarianceSegmentSPD]

/-- The straight segment in precision coordinates consists of positive
definite matrices; inversion therefore gives an SPD covariance at every
parameter in the closed unit interval. -/
noncomputable def precisionSegmentCovariance (P Q : SPD n) (t : ℝ)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : SPD n := by
  have hCpos := covarianceSegment_posDef (precisionCovariance P)
    (precisionCovariance Q) ht₀ ht₁
  have hCsymm : Matrix.transpose
      ((1 - t) • P.mat⁻¹ + t • Q.mat⁻¹) =
        (1 - t) • P.mat⁻¹ + t • Q.mat⁻¹ := by
    exact hCpos.isHermitian
  let C : SPD n := ⟨(1 - t) • P.mat⁻¹ + t • Q.mat⁻¹,
    hCsymm, hCpos⟩
  exact precisionCovariance C

/-- The precision coordinates of the actual covariance path are the affine
segment between the endpoint precisions. This follows by inverting the
positive-definite interpolated precision matrix, so it holds without a
commutativity assumption on the endpoint covariances. -/
theorem precisionSegmentCovariance_precision (P Q : SPD n) (t : ℝ)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (precisionSegmentCovariance P Q t ht₀ ht₁).mat⁻¹ =
      (1 - t) • P.mat⁻¹ + t • Q.mat⁻¹ := by
  let C := (1 - t) • P.mat⁻¹ + t • Q.mat⁻¹
  have hCpos : C.PosDef :=
    covarianceSegment_posDef (precisionCovariance P)
      (precisionCovariance Q) ht₀ ht₁
  have hCunit : IsUnit C.det := isUnit_iff_ne_zero.mpr hCpos.det_pos.ne'
  change (C⁻¹)⁻¹ = C
  exact Matrix.nonsing_inv_nonsing_inv C hCunit

@[simp] theorem precisionSegmentCovariance_zero (P Q : SPD n) :
    (precisionSegmentCovariance P Q 0 (by norm_num) (by norm_num)).mat = P.mat := by
  change ((1 - 0) • P.mat⁻¹ + 0 • Q.mat⁻¹)⁻¹ = P.mat
  simp only [zero_smul, sub_zero, one_smul, add_zero]
  exact Matrix.nonsing_inv_nonsing_inv P.mat
    (isUnit_iff_ne_zero.mpr P.det_ne_zero)

@[simp] theorem precisionSegmentCovariance_one (P Q : SPD n) :
    (precisionSegmentCovariance P Q 1 (by norm_num) (by norm_num)).mat = Q.mat := by
  change ((1 - 1) • P.mat⁻¹ + 1 • Q.mat⁻¹)⁻¹ = Q.mat
  simp only [sub_self, zero_smul, one_smul, zero_add]
  exact Matrix.nonsing_inv_nonsing_inv Q.mat
    (isUnit_iff_ne_zero.mpr Q.det_ne_zero)

/-- At the midpoint, the covariance of the straight precision segment is the
matrix harmonic mean of its endpoint covariances. -/
theorem precisionSegmentCovariance_midpoint (P Q : SPD n) :
    (precisionSegmentCovariance P Q (1 / 2 : ℝ) (by norm_num) (by norm_num)).mat =
      (2 : ℝ) • (P.mat⁻¹ + Q.mat⁻¹)⁻¹ := by
  let _ : Invertible (1 / 2 : ℝ) := invertibleOfNonzero (by norm_num)
  have hsum : (P.mat⁻¹ + Q.mat⁻¹).PosDef :=
    Matrix.PosDef.posSemidef_add (P.pos.inv).posSemidef (Q.pos.inv)
  have hunit : IsUnit (P.mat⁻¹ + Q.mat⁻¹).det :=
    isUnit_iff_ne_zero.mpr hsum.det_pos.ne'
  change ((1 - (1 / 2 : ℝ)) • P.mat⁻¹ +
      (1 / 2 : ℝ) • Q.mat⁻¹)⁻¹ = (2 : ℝ) • (P.mat⁻¹ + Q.mat⁻¹)⁻¹
  rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num]
  rw [← smul_add]
  rw [Matrix.inv_smul (k := (1 / 2 : ℝ))
    (A := P.mat⁻¹ + Q.mat⁻¹) hunit]
  norm_num

/-- Weighted harmonic, geometric, and arithmetic means of two positive
covariance coordinates, for an interior interpolation parameter. -/
theorem scalar_harmonic_geometric_arithmetic
    {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht₀ : 0 < t) (ht₁ : t < 1) :
    ((1 - t) / a + t / b)⁻¹ ≤ a ^ (1 - t) * b ^ t ∧
      a ^ (1 - t) * b ^ t ≤ (1 - t) * a + t * b := by
  let w : Fin 2 → ℝ := ![1 - t, t]
  let z : Fin 2 → ℝ := ![a, b]
  have hw : ∀ i ∈ Finset.univ, 0 < w i := by
    intro i hi
    fin_cases i
    · simpa [w] using sub_pos.mpr ht₁
    · simpa [w] using ht₀
  have hw' : ∑ i ∈ Finset.univ, w i = 1 := by
    simp [w]
  have hz : ∀ i ∈ Finset.univ, 0 < z i := by
    intro i hi
    fin_cases i
    · simpa [z] using ha
    · simpa [z] using hb
  have hhm := Real.harm_mean_le_geom_mean_weighted
    (s := Finset.univ) w z Finset.univ_nonempty hw hw' hz
  have ham := Real.geom_mean_le_arith_mean_weighted
    (s := Finset.univ) w z (fun i hi => (hw i hi).le) hw'
      (fun i hi => (hz i hi).le)
  constructor
  · simpa [w, z] using hhm
  · simpa [w, z] using ham

/-- Loewner harmonic–geometric–arithmetic order on finite-dimensional
diagonal Gaussian covariance matrices. -/
theorem diagonal_covariance_harmonic_geometric_arithmetic
    (a b : Fin n → ℝ) (t : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (ht₀ : 0 < t) (ht₁ : t < 1) :
    Matrix.PosSemidef (Matrix.diagonal fun i : Fin n =>
      a i ^ (1 - t) * b i ^ t - ((1 - t) / a i + t / b i)⁻¹) ∧
    Matrix.PosSemidef (Matrix.diagonal fun i : Fin n =>
      (1 - t) * a i + t * b i - a i ^ (1 - t) * b i ^ t) := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    have h := scalar_harmonic_geometric_arithmetic (ha i) (hb i) ht₀ ht₁
    exact sub_nonneg.mpr h.1
  · apply Matrix.PosSemidef.diagonal
    intro i
    have h := scalar_harmonic_geometric_arithmetic (ha i) (hb i) ht₀ ht₁
    exact sub_nonneg.mpr h.2

/-- The coordinatewise weighted geometric interpolation between diagonal
covariance matrices. -/
def diagonalGeometricInterpolation (a b : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => a i ^ (1 - t) * b i ^ t

private theorem diagonal_inverse_pos {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d : Matrix (Fin n) (Fin n) ℝ)⁻¹ =
      Matrix.diagonal (fun i => (d i)⁻¹) := by
  let _ : Invertible d :=
    { invOf := fun i => (d i)⁻¹
      invOf_mul_self := by
        ext i
        exact inv_mul_cancel₀ (ne_of_gt (hd i))
      mul_invOf_self := by
        ext i
        exact mul_inv_cancel₀ (ne_of_gt (hd i)) }
  rw [Matrix.inv_diagonal, Ring.inverse_invertible]
  congr 1

/-- The precision-affine path between diagonal covariance matrices has the
coordinatewise weighted harmonic mean as its covariance. -/
theorem precisionSegmentCovariance_diagonal
    (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    let P : SPD n := ⟨Matrix.diagonal a, Matrix.isSymm_diagonal _,
      Matrix.PosDef.diagonal ha⟩
    let Q : SPD n := ⟨Matrix.diagonal b, Matrix.isSymm_diagonal _,
      Matrix.PosDef.diagonal hb⟩
    (precisionSegmentCovariance P Q t ht₀ ht₁).mat =
      Matrix.diagonal fun i => ((1 - t) / a i + t / b i)⁻¹ := by
  dsimp
  change ((1 - t) • (Matrix.diagonal a)⁻¹ +
      t • (Matrix.diagonal b)⁻¹)⁻¹ = _
  have haInv := diagonal_inverse_pos ha
  have hbInv := diagonal_inverse_pos hb
  rw [haInv, hbInv]
  have hdiag :
      (1 - t) • Matrix.diagonal (fun i => (a i)⁻¹) +
        t • Matrix.diagonal (fun i => (b i)⁻¹) =
      Matrix.diagonal (fun i => (1 - t) / a i + t / b i) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [smul_eq_mul, div_eq_mul_inv]
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hdiag, Matrix.inv_diagonal]
  have hpos : ∀ i, 0 < (1 - t) / a i + t / b i := by
    intro i
    have hleft : 0 ≤ (1 - t) / a i := div_nonneg (by linarith) (ha i).le
    by_cases ht : t = 0
    · subst t
      simp only [sub_zero, zero_div, add_zero]
      exact div_pos (by norm_num) (ha i)
    · have htp : 0 < t := lt_of_le_of_ne ht₀ (Ne.symm ht)
      exact add_pos_of_nonneg_of_pos hleft (div_pos htp (hb i))
  have hinv := diagonal_inverse_pos hpos
  rw [← Matrix.inv_diagonal, hinv]

/-- On diagonal Gaussian covariances, the weighted harmonic, geometric, and
arithmetic interpolations are ordered by the Loewner cone at every interior
parameter. -/
theorem diagonal_gaussian_path_harmonic_geometric_arithmetic
    (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    let P : SPD n := ⟨Matrix.diagonal a, Matrix.isSymm_diagonal _,
      Matrix.PosDef.diagonal ha⟩
    let Q : SPD n := ⟨Matrix.diagonal b, Matrix.isSymm_diagonal _,
      Matrix.PosDef.diagonal hb⟩
    Matrix.PosSemidef
      (diagonalGeometricInterpolation a b t -
        (precisionSegmentCovariance P Q t ht₀.le ht₁.le).mat) ∧
    Matrix.PosSemidef
      ((covarianceSegmentSPD P Q t ht₀.le ht₁.le).mat -
        diagonalGeometricInterpolation a b t) := by
  dsimp [diagonalGeometricInterpolation]
  have he := precisionSegmentCovariance_diagonal a b ha hb t ht₀.le ht₁.le
  dsimp at he
  rw [he]
  have h := diagonal_covariance_harmonic_geometric_arithmetic a b t ha hb ht₀ ht₁
  have hlow :
      diagonalGeometricInterpolation a b t -
        Matrix.diagonal (fun i => ((1 - t) / a i + t / b i)⁻¹) =
      Matrix.diagonal (fun i =>
        a i ^ (1 - t) * b i ^ t - ((1 - t) / a i + t / b i)⁻¹) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [diagonalGeometricInterpolation]
    · simp [diagonalGeometricInterpolation, Matrix.diagonal_apply_ne _ hij]
  have hupp :
      (1 - t) • Matrix.diagonal a + t • Matrix.diagonal b -
        diagonalGeometricInterpolation a b t =
      Matrix.diagonal (fun i =>
        (1 - t) * a i + t * b i - a i ^ (1 - t) * b i ^ t) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [diagonalGeometricInterpolation, smul_eq_mul]
    · simp [diagonalGeometricInterpolation, Matrix.diagonal_apply_ne _ hij]
  dsimp [diagonalGeometricInterpolation] at hlow hupp
  simp only [covarianceSegmentSPD]
  rw [hlow, hupp]
  exact h

/-- The diagonal covariance with the same marginal variances as an SPD
covariance is itself positive definite. -/
noncomputable def marginalVarianceCovariance (P : SPD n) : SPD n where
  mat := Matrix.diagonal fun i => P.mat i i
  symm := Matrix.diagonal_transpose _
  pos := Matrix.PosDef.diagonal fun i => P.pos.diag_pos (i := i)

/-- Coordinate velocity of the actual covariance-affine segment. -/
theorem hasDerivAt_covarianceSegment_entry (P Q : SPD n) (i j : Fin n)
    (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => ((1 - s) • P.mat + s • Q.mat) i j)
      ((Q.mat - P.mat) i j) t := by
  convert ((hasDerivAt_id t).mul_const ((Q.mat - P.mat) i j)).const_add
    (P.mat i j) using 1
  · funext s
    simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp [Matrix.sub_apply]

/-- Coordinate velocity of the straight precision segment. -/
theorem hasDerivAt_precisionSegment_entry (P Q : SPD n) (i j : Fin n)
    (t : ℝ) :
    HasDerivAt
      (fun s : ℝ =>
        ((1 - s) • P.mat⁻¹ + s • Q.mat⁻¹) i j)
      ((Q.mat⁻¹ - P.mat⁻¹) i j) t := by
  convert ((hasDerivAt_id t).mul_const
    ((Q.mat⁻¹ - P.mat⁻¹) i j)).const_add (P.mat⁻¹ i j) using 1
  · funext s
    simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp [Matrix.sub_apply]

/-- The covariance produced by an affine precision path has the derivative
given by the ordered inverse rule. This identifies the precision-affine
geodesic's covariance tangent used in the Fisher–Rao orthogonality theorem. -/
theorem hasDerivAt_inversePrecisionSegment (Q R : SPD n) :
    HasDerivAt
      (fun s : ℝ => ((1 - s) • Q.mat⁻¹ + s • R.mat⁻¹)⁻¹)
      (-(Q.mat * (R.mat⁻¹ - Q.mat⁻¹) * Q.mat)) 0 := by
  let C : Matrix (Fin n) (Fin n) ℝ := Q.mat⁻¹
  let D : Matrix (Fin n) (Fin n) ℝ := R.mat⁻¹
  have hline : HasDerivAt (fun s : ℝ => C + s • (D - C)) (D - C) 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (D - C)).const_add C
  have hpath : HasDerivAt (fun s : ℝ => (1 - s) • C + s • D) (D - C) 0 := by
    convert hline using 1
    funext s
    ext i j
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hCdet : IsUnit C.det := by
    dsimp [C]
    rw [Matrix.det_nonsing_inv]
    exact isUnit_ringInverse.mpr (isUnit_iff_ne_zero.mpr Q.det_ne_zero)
  have hCunit : IsUnit C :=
    (Matrix.isUnit_iff_isUnit_det C).mpr hCdet
  have hInv : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ
        (Matrix (Fin n) (Fin n) ℝ) C⁻¹ C⁻¹) C := by
    simpa [hCunit.unit_spec] using hasFDerivAt_ringInverse hCunit.unit
  have hcomp := hInv.comp_hasDerivAt_of_eq 0 hpath (by simp [C])
  have hderiv :
      (-ContinuousLinearMap.mulLeftRight ℝ
        (Matrix (Fin n) (Fin n) ℝ) C⁻¹ C⁻¹) (D - C) =
        -(Q.mat * (R.mat⁻¹ - Q.mat⁻¹) * Q.mat) := by
    simp [ContinuousLinearMap.mulLeftRight_apply, C, D,
      Matrix.nonsing_inv_nonsing_inv Q.mat
        (isUnit_iff_ne_zero.mpr Q.det_ne_zero), mul_assoc]
  have hcomp' := hcomp.congr_deriv hderiv
  convert hcomp' using 1
  simp [Function.comp_def, C, D, Matrix.nonsing_inv_eq_ringInverse]

/-- At every point of the precision-affine segment, its covariance velocity is
the ordered inverse derivative of the precision velocity. -/
theorem hasDerivAt_inversePrecisionSegment_at (Q R : SPD n) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    HasDerivAt
      (fun s : ℝ => ((1 - s) • Q.mat⁻¹ + s • R.mat⁻¹)⁻¹)
      (-((precisionSegmentCovariance Q R t ht₀ ht₁).mat *
          (R.mat⁻¹ - Q.mat⁻¹) *
          (precisionSegmentCovariance Q R t ht₀ ht₁).mat)) t := by
  let A : Matrix (Fin n) (Fin n) ℝ := Q.mat⁻¹
  let H : Matrix (Fin n) (Fin n) ℝ := R.mat⁻¹ - Q.mat⁻¹
  have hline : HasDerivAt (fun s : ℝ => A + s • H) H t := by
    simpa using ((hasDerivAt_id' t).smul_const H).const_add A
  have hpath : (fun s : ℝ => A + s • H) =
      (fun s : ℝ => (1 - s) • Q.mat⁻¹ + s • R.mat⁻¹) := by
    funext s
    dsimp [A, H]
    ext i j
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hpoint : A + t • H =
      (1 - t) • (precisionCovariance Q).mat +
        t • (precisionCovariance R).mat := by
    dsimp [A, H, precisionCovariance]
    ext i j
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hpos : (A + t • H).PosDef := by
    rw [hpoint]
    exact covarianceSegment_posDef (precisionCovariance Q)
      (precisionCovariance R) ht₀ ht₁
  have hunit : IsUnit (A + t • H) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hpos.det_pos.ne'
  have hinv : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ
        (Matrix (Fin n) (Fin n) ℝ) (A + t • H)⁻¹ (A + t • H)⁻¹)
      (A + t • H) := by
    simpa [hunit.unit_spec] using hasFDerivAt_ringInverse hunit.unit
  have hcomp := hinv.comp_hasDerivAt_of_eq t hline (by simp)
  have hderiv :
      (-ContinuousLinearMap.mulLeftRight ℝ
        (Matrix (Fin n) (Fin n) ℝ) (A + t • H)⁻¹ (A + t • H)⁻¹) H =
        -((precisionSegmentCovariance Q R t ht₀ ht₁).mat *
            (R.mat⁻¹ - Q.mat⁻¹) *
            (precisionSegmentCovariance Q R t ht₀ ht₁).mat) := by
    rw [_root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply]
    rw [hpoint]
    simp only [precisionCovariance]
    rw [show (precisionSegmentCovariance Q R t ht₀ ht₁).mat =
        ((1 - t) • Q.mat⁻¹ + t • R.mat⁻¹)⁻¹ by rfl]
  have hcomp' := hcomp.congr_deriv hderiv
  have hfun : HasDerivAt
      (fun s : ℝ => ((1 - s) • Q.mat⁻¹ + s • R.mat⁻¹)⁻¹)
      (-((precisionSegmentCovariance Q R t ht₀ ht₁).mat *
          (R.mat⁻¹ - Q.mat⁻¹) *
          (precisionSegmentCovariance Q R t ht₀ ht₁).mat)) t := by
    convert hcomp' using 1
    simp [Function.comp_def, hpath, Matrix.nonsing_inv_eq_ringInverse]
  exact hfun

/-- The centered Gaussian KL three-point defect is the negative Fisher--Rao
pairing of the covariance-affine velocity from `Q` to `P` with the velocity
of the covariance obtained by linearly interpolating precision from `Q` to
`R`. The two vectors in the metric are derivatives of these paths, and the
identity holds for arbitrary, not necessarily commuting, SPD endpoints. -/
theorem gaussian_kl_three_point_path_derivative_identity (P Q R : SPD n) :
    (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.mat)
      (multivariateGaussian 0 R.mat)).toReal =
    (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.mat)
      (multivariateGaussian 0 Q.mat)).toReal +
    (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Q.mat)
      (multivariateGaussian 0 R.mat)).toReal -
    InfoGeometry.Architecture.MatrixSymmetricCone.fisherRaoMetric (Q.mat⁻¹)
      (deriv (fun t : ℝ => (1 - t) • Q.mat + t • P.mat) 0)
      (deriv (fun t : ℝ => ((1 - t) • Q.mat⁻¹ + t • R.mat⁻¹)⁻¹) 0) := by
  have hm : deriv (fun t : ℝ => (1 - t) • Q.mat + t • P.mat) 0 =
      P.mat - Q.mat := by
    exact (hasDerivAt_covarianceSegment Q P 0).deriv
  have he : deriv (fun t : ℝ => ((1 - t) • Q.mat⁻¹ + t • R.mat⁻¹)⁻¹) 0 =
      -(Q.mat * (R.mat⁻¹ - Q.mat⁻¹) * Q.mat) := by
    have h := (hasDerivAt_inversePrecisionSegment_at Q R
      (t := 0) (by norm_num) (by norm_num)).deriv
    simpa [precisionSegmentCovariance_zero] using h
  calc
    (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.mat)
        (multivariateGaussian 0 R.mat)).toReal =
      (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.mat)
        (multivariateGaussian 0 Q.mat)).toReal +
      (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Q.mat)
        (multivariateGaussian 0 R.mat)).toReal +
      (1 / 2 : ℝ) * Matrix.trace
        ((P.mat - Q.mat) * (R.mat⁻¹ - Q.mat⁻¹)) := by
      exact InfoGeometry.Probability.toReal_klDiv_multivariateGaussian_zero_three_point
        P.mat Q.mat R.mat P.pos Q.pos R.pos
    _ = _ := by
      rw [hm, he,
        InfoGeometry.Probability.gaussian_precision_displacement_fisherRao_pairing
          P.mat Q.mat R.mat Q.pos]
      ring

/-- Fisher--Rao orthogonality of the covariance-affine leg from `Q` to `P`
and the precision-affine leg from `Q` to `R` is equivalent to the exact
Pythagorean decomposition of the centered Gaussian KL divergence. -/
theorem gaussian_kl_pythagorean_iff_fisherRao_orthogonal
    (P Q R : SPD n) :
    (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.mat)
        (multivariateGaussian 0 R.mat)).toReal =
      (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.mat)
        (multivariateGaussian 0 Q.mat)).toReal +
      (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Q.mat)
        (multivariateGaussian 0 R.mat)).toReal ↔
    InfoGeometry.Architecture.MatrixSymmetricCone.fisherRaoMetric (Q.mat⁻¹)
      (deriv (fun t : ℝ => (1 - t) • Q.mat + t • P.mat) 0)
      (deriv (fun t : ℝ => ((1 - t) • Q.mat⁻¹ + t • R.mat⁻¹)⁻¹) 0) = 0 := by
  have hidentity := gaussian_kl_three_point_path_derivative_identity P Q R
  constructor
  · intro h
    rw [hidentity] at h
    linarith
  · intro h
    rw [hidentity]
    linarith

/-- Existing Stein loss in the determinant-ratio orientation of Gaussian KL. -/
theorem steinLoss_eq_covariance_expression (X Y : SPD n) :
    steinLoss X Y =
      Real.log Y.mat.det - Real.log X.mat.det + (Y.mat⁻¹ * X.mat).trace - n := by
  unfold steinLoss
  rw [normalizedDistortion_det, Real.log_div X.det_ne_zero Y.det_ne_zero]
  unfold normalizedDistortion
  ring

/-- Full-matrix Stein loss is nonnegative for arbitrary real SPD inputs. -/
theorem steinLoss_nonneg (X Y : SPD n) : 0 ≤ steinLoss X Y := by
  rw [steinLoss_eq_covariance_expression]
  exact Probability.relative_covariance_trace_logdet_nonneg X.mat Y.mat X.pos Y.pos

/-- The actual centered Gaussian measure divergence equals half of Stein loss. -/
theorem klDiv_gaussian_eq_half_steinLoss (X Y : SPD n) :
    klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) X.mat)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Y.mat) =
      ENNReal.ofReal (2⁻¹ * steinLoss X Y) := by
  rw [Probability.klDiv_multivariateGaussian_zero X.mat Y.mat X.pos Y.pos,
    steinLoss_eq_covariance_expression]

/-- Exact real-valued Gaussian KL, using the proved real nonnegativity. -/
theorem toReal_klDiv_gaussian_eq_half_steinLoss (X Y : SPD n) :
    (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) X.mat)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Y.mat)).toReal =
      2⁻¹ * steinLoss X Y := by
  rw [klDiv_gaussian_eq_half_steinLoss,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (steinLoss_nonneg X Y))]

/-- The centered Gaussian KL divergence is one half of the full
log-determinant Bregman expression on the SPD cone. -/
theorem toReal_klDiv_gaussian_eq_logDetBarrier_bregman (P R : SPD n) :
    (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.mat)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) R.mat)).toReal =
      (1 / 2 : ℝ) *
        (Matrix.trace (R.mat⁻¹ * P.mat) + logDetBarrier P - logDetBarrier R - n) := by
  rw [toReal_klDiv_gaussian_eq_half_steinLoss,
    steinLoss_eq_trace_add_barrier_diff_sub_dim]
  simp only [normalizedDistortion]
  ring

/-- The generalized inverse of a strictly positive finite coordinate family
is its pointwise reciprocal. -/
theorem ringInverse_positive_pi (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    Ring.inverse d = fun i => (d i)⁻¹ := by
  let _ : Invertible d :=
    { invOf := fun i => (d i)⁻¹
      invOf_mul_self := by
        ext i
        exact inv_mul_cancel₀ (ne_of_gt (hd i))
      mul_invOf_self := by
        ext i
        exact mul_inv_cancel₀ (ne_of_gt (hd i)) }
  rw [Ring.inverse_invertible]
  funext i
  rfl

/-- Trace of a diagonal precision against a covariance, evaluated in
coordinates. -/
theorem trace_diagonal_inverse_mul (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace ((Matrix.diagonal d)⁻¹ * A) = ∑ i, A i i / d i := by
  rw [Matrix.inv_diagonal, ringInverse_positive_pi d hd]
  simp only [Matrix.trace]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Matrix.diag, Matrix.mul_apply, Matrix.diagonal]
  ring

/-- In the diagonal covariance family, the Gaussian KL excess over matching
all marginal variances is exactly a sum of scalar relative-entropy terms. -/
theorem toReal_klDiv_gaussian_diagonal_excess (P : SPD n)
    (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.mat)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Matrix.diagonal d))).toReal -
    (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.mat)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (marginalVarianceCovariance P).mat)).toReal =
      (1 / 2 : ℝ) * ∑ i,
        (P.mat i i / d i - 1 - Real.log (P.mat i i / d i)) := by
  let D : SPD n := ⟨Matrix.diagonal d, Matrix.diagonal_transpose _,
    Matrix.PosDef.diagonal (fun i => hd i)⟩
  have htraceD : Matrix.trace (D.mat⁻¹ * P.mat) =
      ∑ i, P.mat i i / d i := by
    simpa [D] using trace_diagonal_inverse_mul d hd P.mat
  have htraceDiag : Matrix.trace
      ((marginalVarianceCovariance P).mat⁻¹ * P.mat) = (n : ℝ) := by
    have hpos : ∀ i, 0 < P.mat i i := fun i => P.pos.diag_pos
    have htrace := trace_diagonal_inverse_mul (fun i => P.mat i i) hpos P.mat
    have hdiag : ∀ i, P.mat i i / P.mat i i = (1 : ℝ) := by
      intro i
      exact div_self (ne_of_gt (hpos i))
    change Matrix.trace
      ((Matrix.diagonal (fun i => P.mat i i))⁻¹ * P.mat) = (n : ℝ)
    rw [htrace]
    simp_rw [hdiag]
    simp
  have hdetD : D.mat.det = ∏ i, d i := by
    simp [D, Matrix.det_diagonal]
  have hdetDiag : (marginalVarianceCovariance P).mat.det =
      ∏ i, P.mat i i := by
    simp [marginalVarianceCovariance, Matrix.det_diagonal]
  have hlogD : Real.log D.mat.det = ∑ i, Real.log (d i) := by
    rw [hdetD, Real.log_prod]
    intro i hi
    exact (hd i).ne'
  have hlogDiag : Real.log (marginalVarianceCovariance P).mat.det =
      ∑ i, Real.log (P.mat i i) := by
    rw [hdetDiag, Real.log_prod]
    intro i hi
    exact (P.pos.diag_pos).ne'
  rw [toReal_klDiv_gaussian_eq_logDetBarrier_bregman P D,
    toReal_klDiv_gaussian_eq_logDetBarrier_bregman P
      (marginalVarianceCovariance P)]
  simp only [logDetBarrier]
  rw [htraceD, htraceDiag, hlogD, hlogDiag]
  have hlogratio : ∀ i,
      Real.log (P.mat i i / d i) = Real.log (P.mat i i) - Real.log (d i) := by
    intro i
    exact Real.log_div (P.pos.diag_pos.ne') (hd i).ne'
  simp_rw [hlogratio]
  simp only [Finset.sum_sub_distrib]
  simp
  ring

/-- The diagonal Gaussian KL projection matches every marginal variance. -/
theorem gaussian_kl_marginal_variance_minimizes_diagonal
    (P : SPD n) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.mat)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Matrix.diagonal d))).toReal ≥
    (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.mat)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (marginalVarianceCovariance P).mat)).toReal := by
  rw [ge_iff_le, ← sub_nonneg]
  rw [toReal_klDiv_gaussian_diagonal_excess P d hd]
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i hi
  have hratio : 0 < P.mat i i / d i :=
    div_pos P.pos.diag_pos (hd i)
  exact sub_nonneg.2 (Real.log_le_sub_one_of_pos hratio)

/-- The diagonal Gaussian KL projection is unique: equality with the
marginal-variance minimizer forces every fitted variance to equal the source
variance. -/
theorem gaussian_kl_diagonal_m_projection_eq_iff
    (P : SPD n) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.mat)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (Matrix.diagonal d))).toReal =
    (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.mat)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (marginalVarianceCovariance P).mat)).toReal ↔
      ∀ i, d i = P.mat i i := by
  have hexcess := toReal_klDiv_gaussian_diagonal_excess P d hd
  constructor
  · intro heq i
    have hdiff := sub_eq_zero.mpr heq
    rw [hexcess] at hdiff
    have hsum : (1 / 2 : ℝ) * ∑ j,
        (P.mat j j / d j - 1 - Real.log (P.mat j j / d j)) = 0 := by
      nlinarith [hdiff]
    have hterm_nonneg : ∀ j,
        0 ≤ P.mat j j / d j - 1 - Real.log (P.mat j j / d j) := by
      intro j
      have hratio : 0 < P.mat j j / d j := div_pos P.pos.diag_pos (hd j)
      linarith [Real.log_le_sub_one_of_pos hratio]
    have hterm_le :
        P.mat i i / d i - 1 - Real.log (P.mat i i / d i) ≤ 0 := by
      have hle := Finset.single_le_sum
        (fun j _ => hterm_nonneg j) (Finset.mem_univ i)
      nlinarith [hsum]
    have hratio : 0 < P.mat i i / d i := div_pos P.pos.diag_pos (hd i)
    by_contra hneq
    have hratio_ne : P.mat i i / d i ≠ 1 := by
      intro h
      have hmul := (div_eq_iff (ne_of_gt (hd i))).mp h
      have heq' : P.mat i i = d i := by simpa using hmul
      exact hneq heq'.symm
    have hstrict := Real.log_lt_sub_one_of_pos hratio hratio_ne
    linarith
  · intro hvariance
    rw [← sub_eq_zero, hexcess]
    have hsum : ∑ i,
        (P.mat i i / d i - 1 - Real.log (P.mat i i / d i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hvariance i]
      simp [ne_of_gt (P.pos.diag_pos (i := i))]
    rw [hsum]
    ring

/-- In precision coordinates `Θ_X = -X⁻¹/2`, the same Gaussian KL value is
the log-partition Bregman expression with expectation coordinate `P`. The
normalizing constant in the Gaussian log-partition cancels from this difference. -/
theorem toReal_klDiv_gaussian_eq_precision_logPartition_bregman
    (P R : SPD n) :
    (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.mat)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) R.mat)).toReal =
      (1 / 2 : ℝ) * (Real.log R.mat.det - Real.log P.mat.det) -
        Matrix.trace (P.mat *
          ((-(1 / 2 : ℝ)) • R.mat⁻¹ - (-(1 / 2 : ℝ)) • P.mat⁻¹)) := by
  have hPinv : P.mat * P.mat⁻¹ = (1 : Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.mul_nonsing_inv P.mat (isUnit_iff_ne_zero.mpr P.det_ne_zero)
  have htrPinv : Matrix.trace (P.mat * P.mat⁻¹) = (n : ℝ) := by
    rw [hPinv, Matrix.trace_one, Fintype.card_fin]
  have htracePR : Matrix.trace (R.mat⁻¹ * P.mat) =
      Matrix.trace (P.mat * R.mat⁻¹) := Matrix.trace_mul_comm R.mat⁻¹ P.mat
  rw [toReal_klDiv_gaussian_eq_half_steinLoss,
    steinLoss_eq_covariance_expression P R]
  rw [htracePR]
  have hdual :
      Matrix.trace (P.mat *
        ((-(1 / 2 : ℝ)) • R.mat⁻¹ - (-(1 / 2 : ℝ)) • P.mat⁻¹)) =
        (-(1 / 2 : ℝ)) * Matrix.trace (P.mat * R.mat⁻¹) +
          (1 / 2 : ℝ) * (n : ℝ) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, htrPinv]
    ring
  rw [hdual]
  ring

/-- Directional derivative of the negative half log-determinant potential on
the SPD cone, computed along the actual affine matrix curve. -/
theorem hasDerivAt_negativeHalfLogDet_affine (P : SPD n)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt
      (fun t : ℝ => -(1 / 2 : ℝ) * Real.log |(P.mat + t • H).det|)
      (-(1 / 2 : ℝ) * Matrix.trace (P.mat⁻¹ * H)) 0 := by
  have hP : IsUnit P.mat :=
    (Matrix.isUnit_iff_isUnit_det P.mat).mpr
      (isUnit_iff_ne_zero.mpr P.det_ne_zero)
  convert (InfoGeometry.Geometry.RealMatrixFisherRadial.hasDerivAt_logAbsDet_affine
    P.mat H hP).const_mul (-(1 / 2 : ℝ)) using 1

/-- The first directional derivative of the negative half log-determinant is
the negative radial Fisher–Rao pairing. -/
theorem hasDerivAt_negativeHalfLogDet_affine_eq_fisherRao
    (P : SPD n) (H : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt
      (fun t : ℝ => -(1 / 2 : ℝ) * Real.log |(P.mat + t • H).det|)
      (-(InfoGeometry.Architecture.MatrixSymmetricCone.fisherRaoMetric
        P.mat⁻¹ P.mat H)) 0 := by
  have hP : IsUnit P.mat :=
    (Matrix.isUnit_iff_isUnit_det P.mat).mpr
      (isUnit_iff_ne_zero.mpr P.det_ne_zero)
  convert hasDerivAt_negativeHalfLogDet_affine P H using 1
  rw [InfoGeometry.Geometry.RealMatrixFisherRadial.fisherRaoMetric_radial
    P.mat H hP]
  ring

/-- Directional derivative of the ambient log-absolute-determinant extension
along the affine perturbation `Ω - 2tH`. Its derivative is the covariance
pairing `Tr(Ω⁻¹H)` at the SPD base point. -/
theorem hasDerivAt_precisionLogAbsDet_affine_extension (Ω : SPD n)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt
      (fun t : ℝ =>
        -(1 / 2 : ℝ) * Real.log
          |(Ω.mat + t • ((-2 : ℝ) • H)).det| +
          (n : ℝ) / 2 * Real.log (2 * Real.pi))
      (Matrix.trace (Ω.mat⁻¹ * H)) 0 := by
  have hbase := hasDerivAt_negativeHalfLogDet_affine Ω ((-2 : ℝ) • H)
  have h := hbase.add_const ((n : ℝ) / 2 * Real.log (2 * Real.pi))
  convert h using 1
  simp [Matrix.trace_smul]

/-- The marginal-variance covariance agrees with any diagonal SPD covariance. -/
theorem marginalVarianceCovariance_mat_eq_self_of_diagonal (Q : SPD n)
    (hQ : ∀ i j, i ≠ j → Q.mat i j = 0) :
    (marginalVarianceCovariance Q).mat = Q.mat := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [marginalVarianceCovariance]
  · change (Matrix.diagonal (fun k => Q.mat k k)) i j = Q.mat i j
    rw [Matrix.diagonal_apply_ne _ hij]
    exact (hQ i j hij).symm

/-- A diagonal covariance satisfies the exact KL Pythagorean decomposition
with the covariance that matches the source's marginal variances. -/
theorem toReal_klDiv_gaussian_diagonal_m_projection
    (P R : SPD n) (hR : ∀ i j, i ≠ j → R.mat i j = 0) :
    (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.mat)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) R.mat)).toReal =
      (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.mat)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
          (marginalVarianceCovariance P).mat)).toReal +
      (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
          (marginalVarianceCovariance P).mat)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) R.mat)).toReal := by
  let M := marginalVarianceCovariance P
  have hRdiag : R.mat = Matrix.diagonal (fun i => R.mat i i) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact hR i j hij
  have hRinv : R.mat⁻¹ = Matrix.diagonal (fun i => (R.mat i i)⁻¹) := by
    rw [hRdiag, Matrix.inv_diagonal]
    simpa using congrArg Matrix.diagonal
      (ringInverse_positive_pi (fun i => R.mat i i)
        (fun i => R.pos.diag_pos))
  have hMdiag : M.mat = Matrix.diagonal (fun i => P.mat i i) := rfl
  have hMinv : M.mat⁻¹ = Matrix.diagonal (fun i => (P.mat i i)⁻¹) := by
    rw [hMdiag, Matrix.inv_diagonal]
    simpa using congrArg Matrix.diagonal
      (ringInverse_positive_pi (fun i => P.mat i i)
        (fun i => P.pos.diag_pos))
  have hdiag (i : Fin n) : (P.mat - M.mat) i i = 0 := by
    simp [hMdiag]
  have hcross : Matrix.trace ((P.mat - M.mat) * (R.mat⁻¹ - M.mat⁻¹)) = 0 := by
    have htraceDiag (d : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
        Matrix.trace (Matrix.diagonal d * A) = ∑ i, d i * A i i := by
      simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal]
    have hRminusM : R.mat⁻¹ - M.mat⁻¹ =
        Matrix.diagonal (fun i => (R.mat i i)⁻¹ - (P.mat i i)⁻¹) := by
        rw [hRinv, hMinv, Matrix.diagonal_sub]
    calc
      Matrix.trace ((P.mat - M.mat) * (R.mat⁻¹ - M.mat⁻¹)) =
          Matrix.trace ((R.mat⁻¹ - M.mat⁻¹) * (P.mat - M.mat)) :=
        Matrix.trace_mul_comm _ _
      _ = ∑ i, ((R.mat i i)⁻¹ - (P.mat i i)⁻¹) *
            (P.mat - M.mat) i i := by
        rw [hRminusM]
        exact htraceDiag _ _
      _ = 0 := by simp [hdiag]
  rw [InfoGeometry.Probability.toReal_klDiv_multivariateGaussian_zero_three_point
      P.mat M.mat R.mat P.pos M.pos R.pos, hcross]
  ring

/-- Matching marginal variances minimizes forward Gaussian KL over diagonal
covariances. -/
theorem toReal_klDiv_gaussian_diagonal_m_projection_minimal
    (P R : SPD n) (hR : ∀ i j, i ≠ j → R.mat i j = 0) :
    (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.mat)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (marginalVarianceCovariance P).mat)).toReal ≤
    (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) P.mat)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) R.mat)).toReal := by
  rw [toReal_klDiv_gaussian_diagonal_m_projection P R hR]
  have hnonneg : 0 ≤
      (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
          (marginalVarianceCovariance P).mat)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) R.mat)).toReal := by
    rw [toReal_klDiv_gaussian_eq_half_steinLoss]
    exact mul_nonneg (by norm_num) (steinLoss_nonneg _ _)
  exact le_add_of_nonneg_right hnonneg

/-- The source covariance after removing its scale relative to `Y` remains SPD. -/
def shapeCovariance (X Y : SPD n) : SPD n where
  mat := (relativeScale X Y)⁻¹ • X.mat
  symm := by
    change ((relativeScale X Y)⁻¹ • X.mat)ᵀ = (relativeScale X Y)⁻¹ • X.mat
    rw [Matrix.transpose_smul, X.transpose_eq_self]
  pos := X.pos.smul (inv_pos.mpr (relativeScale_pos X Y))

/-- The normalized covariance realizes the previously constructed relative shape. -/
theorem normalizedDistortion_shapeCovariance (X Y : SPD n) :
    normalizedDistortion (shapeCovariance X Y) Y = relativeShape X Y := by
  simp only [normalizedDistortion, shapeCovariance, relativeShape, Matrix.mul_smul]

/-- The shape cost is itself a full-matrix Stein loss. -/
theorem steinLoss_shapeCovariance (X Y : SPD n) (hn : n ≠ 0) :
    steinLoss (shapeCovariance X Y) Y = Matrix.trace (relativeShape X Y) - n := by
  unfold steinLoss
  rw [normalizedDistortion_shapeCovariance, det_relativeShape X Y hn,
    Real.log_one, sub_zero]

/-- The determinant-one relative shape has trace at least the dimension. -/
theorem relativeShape_trace_ge_dim (X Y : SPD n) (hn : n ≠ 0) :
    (n : ℝ) ≤ Matrix.trace (relativeShape X Y) := by
  have h := steinLoss_nonneg (shapeCovariance X Y) Y
  rw [steinLoss_shapeCovariance X Y hn] at h
  exact sub_nonneg.mp h

/-- The shape contribution retains its positive relative-scale weight. -/
theorem steinLoss_shape_term_nonneg (X Y : SPD n) (hn : n ≠ 0) :
    0 ≤ relativeScale X Y * (Matrix.trace (relativeShape X Y) - n) := by
  let C := shapeCovariance X Y
  have hshapeDet : Matrix.det (normalizedDistortion C Y) = 1 := by
    rw [normalizedDistortion_shapeCovariance]
    exact det_relativeShape X Y hn
  have hdetRatio := normalizedDistortion_det C Y
  have hdet : Matrix.det C.mat = Matrix.det Y.mat := by
    rw [hdetRatio] at hshapeDet
    exact (div_eq_one_iff_eq Y.det_ne_zero).mp hshapeDet
  have htrace : Matrix.trace (normalizedDistortion C Y) =
      Matrix.trace (relativeShape X Y) := by
    rw [normalizedDistortion_shapeCovariance]
  have hrelative := Probability.relative_covariance_trace_logdet_nonneg
    C.mat Y.mat C.pos Y.pos
  rw [hdet] at hrelative
  have htrace' : Matrix.trace (Y.mat⁻¹ * C.mat) =
      Matrix.trace (relativeShape X Y) := by
    simpa [normalizedDistortion] using htrace
  have hshape : (n : ℝ) ≤ Matrix.trace (relativeShape X Y) := by
    rw [← htrace']
    linarith
  exact mul_nonneg (relativeScale_pos X Y).le (sub_nonneg.mpr hshape)

/-- Actual Gaussian KL separates into radial and determinant-one shape costs. -/
theorem toReal_klDiv_gaussian_scale_shape (X Y : SPD n) (hn : n ≠ 0) :
    (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) X.mat)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Y.mat)).toReal =
      2⁻¹ * ((n : ℝ) * burgKernel (relativeScale X Y) +
        relativeScale X Y * (Matrix.trace (relativeShape X Y) - n)) := by
  rw [toReal_klDiv_gaussian_eq_half_steinLoss, steinLoss_scale_shape_split X Y hn]

end InfoGeometry.Canonical.GaussianBurgStein

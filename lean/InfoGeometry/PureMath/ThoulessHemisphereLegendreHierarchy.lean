/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace InfoGeometry.PureMath.ThoulessHemisphereLegendreHierarchy

open scoped Matrix

theorem block_gram_mul_u_gram {n : ℕ} (U U_inv V : Matrix (Fin n) (Fin n) ℝ)
    (hUV : U.transpose * U + V.transpose * V = 1)
    (hR : U * U_inv = 1)
    (hL : U_inv * U = 1) :
    (1 + (V * U_inv).transpose * (V * U_inv)) * (U * U.transpose) = 1 := by
  have hLt : U.transpose * U_inv.transpose = 1 := by
    rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
  have hRt : U_inv.transpose * U.transpose = 1 := by
    rw [← Matrix.transpose_mul, hR, Matrix.transpose_one]
  have hW : 1 + (V * U_inv).transpose * (V * U_inv) = U_inv.transpose * U_inv := by
    rw [Matrix.transpose_mul]
    calc 1 + U_inv.transpose * V.transpose * (V * U_inv)
        = U_inv.transpose * (U.transpose * U) * U_inv +
            U_inv.transpose * (V.transpose * V) * U_inv := by
            have hU : U_inv.transpose * (U.transpose * U) * U_inv = 1 := by
              calc U_inv.transpose * (U.transpose * U) * U_inv
                  = (U_inv.transpose * U.transpose) * (U * U_inv) := by simp only [Matrix.mul_assoc]
                _ = 1 * 1 := by rw [hRt, hR]
                _ = 1 := Matrix.one_mul 1
            rw [hU]
            simp only [Matrix.mul_assoc]
      _ = U_inv.transpose * (U.transpose * U + V.transpose * V) * U_inv := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = U_inv.transpose * 1 * U_inv := by rw [hUV]
      _ = U_inv.transpose * U_inv := by rw [Matrix.mul_one]
  rw [hW]
  calc U_inv.transpose * U_inv * (U * U.transpose)
      = U_inv.transpose * (U_inv * U) * U.transpose := by simp only [Matrix.mul_assoc]
    _ = U_inv.transpose * 1 * U.transpose := by rw [hL]
    _ = U_inv.transpose * U.transpose := by rw [Matrix.mul_one]
    _ = 1 := hRt

theorem block_gram_det_mul_u_det {n : ℕ} (U U_inv V : Matrix (Fin n) (Fin n) ℝ)
    (hUV : U.transpose * U + V.transpose * V = 1)
    (hR : U * U_inv = 1)
    (hL : U_inv * U = 1) :
    (1 + (V * U_inv).transpose * (V * U_inv)).det * (U * U.transpose).det = 1 := by
  rw [← Matrix.det_mul, block_gram_mul_u_gram U U_inv V hUV hR hL, Matrix.det_one]

theorem block_log_det_eq_neg_log_det_one_sub_v {n : ℕ} (U U_inv V : Matrix (Fin n) (Fin n) ℝ)
    (hUV : U.transpose * U + V.transpose * V = 1)
    (hUV_row : U * U.transpose + V * V.transpose = 1)
    (hR : U * U_inv = 1)
    (hL : U_inv * U = 1)
    (hpos : 0 < (1 - V * V.transpose).det) :
    Real.log (1 + (V * U_inv).transpose * (V * U_inv)).det =
      -Real.log (1 - V * V.transpose).det := by
  have hUeq : U * U.transpose = 1 - V * V.transpose := eq_sub_of_add_eq hUV_row
  have hmul : (1 + (V * U_inv).transpose * (V * U_inv)).det * (1 - V * V.transpose).det = 1 := by
    rw [← hUeq]
    exact block_gram_det_mul_u_det U U_inv V hUV hR hL
  have hne : (1 - V * V.transpose).det ≠ 0 := ne_of_gt hpos
  have hinv : (1 + (V * U_inv).transpose * (V * U_inv)).det = ((1 - V * V.transpose).det)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left hmul
  rw [hinv, Real.log_inv]

noncomputable def logisticPhi (β h : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-(β * h)))

noncomputable def logisticOcc (β h : ℝ) : ℝ :=
  Real.exp (-(β * h)) / (1 + Real.exp (-(β * h)))

noncomputable def binaryEntropy (r : ℝ) : ℝ :=
  -(r * Real.log r + (1 - r) * Real.log (1 - r))

noncomputable def oddsOcc (w : ℝ) : ℝ :=
  w / (1 + w)

noncomputable def oddsPhi (w : ℝ) : ℝ :=
  Real.log (1 + w)

theorem logistic_phi_nonneg (β h : ℝ) : 0 ≤ logisticPhi β h := by
  apply Real.log_nonneg
  linarith [Real.exp_pos (-(β * h))]

theorem logistic_occ_bounds (β h : ℝ) :
    0 < logisticOcc β h ∧ logisticOcc β h < 1 := by
  have he : 0 < Real.exp (-(β * h)) := Real.exp_pos _
  have hd : 0 < 1 + Real.exp (-(β * h)) := by linarith
  constructor
  · exact div_pos he hd
  · rw [logisticOcc, div_lt_one hd]; linarith

theorem logistic_phi_has_deriv_at (β h : ℝ) :
    HasDerivAt (fun b => logisticPhi b h) (-(h * logisticOcc β h)) β := by
  have hexp_arg : HasDerivAt (fun b => -(b * h)) (-h) β := by
    have := ((hasDerivAt_id β).mul_const h).neg
    simpa [Pi.neg_def] using this
  have hexp : HasDerivAt (fun b => Real.exp (-(b * h))) (Real.exp (-(β * h)) * (-h)) β :=
    hexp_arg.exp
  have hsum : HasDerivAt (fun b => 1 + Real.exp (-(b * h))) (Real.exp (-(β * h)) * (-h)) β :=
    hexp.const_add 1
  have hd : 1 + Real.exp (-(β * h)) ≠ 0 := ne_of_gt (by linarith [Real.exp_pos (-(β * h))])
  exact (hsum.log hd).congr_deriv (by simp only [logisticOcc]; ring)

theorem logistic_occ_has_deriv_at (β h : ℝ) :
    HasDerivAt (fun b => logisticOcc b h)
      (-(h * logisticOcc β h * (1 - logisticOcc β h))) β := by
  have hexp_arg : HasDerivAt (fun b => -(b * h)) (-h) β := by
    have := ((hasDerivAt_id β).mul_const h).neg
    simpa [Pi.neg_def] using this
  have hexp : HasDerivAt (fun b => Real.exp (-(b * h))) (Real.exp (-(β * h)) * (-h)) β :=
    hexp_arg.exp
  have hsum : HasDerivAt (fun b => 1 + Real.exp (-(b * h))) (Real.exp (-(β * h)) * (-h)) β :=
    hexp.const_add 1
  have hd : 1 + Real.exp (-(β * h)) ≠ 0 := ne_of_gt (by linarith [Real.exp_pos (-(β * h))])
  exact (hexp.div hsum hd).congr_deriv (by
    simp only [logisticOcc]
    field_simp [hd]
    ring)

theorem logistic_legendre_identity (β h : ℝ) :
    binaryEntropy (logisticOcc β h) - (β * h) * logisticOcc β h = logisticPhi β h := by
  set e := Real.exp (-(β * h)) with he_def
  have he : 0 < e := Real.exp_pos _
  have hd : 0 < 1 + e := by linarith
  have hne : 1 + e ≠ 0 := ne_of_gt hd
  have h1r : 1 - e / (1 + e) = 1 / (1 + e) := by field_simp [hne]; ring
  have hlog_e : Real.log e = -(β * h) := Real.log_exp _
  change -((e / (1 + e)) * Real.log (e / (1 + e)) +
      (1 - e / (1 + e)) * Real.log (1 - e / (1 + e))) -
    (β * h) * (e / (1 + e)) = Real.log (1 + e)
  rw [h1r, Real.log_div (ne_of_gt he) hne, Real.log_div one_ne_zero hne, Real.log_one, hlog_e]
  field_simp [hne]
  ring

theorem logistic_gap_suppression_antitone (β h1 h2 : ℝ) (hβ : 0 < β) (hle : h1 ≤ h2) :
    logisticPhi β h2 ≤ logisticPhi β h1 ∧ logisticOcc β h2 ≤ logisticOcc β h1 := by
  have hexp_le : Real.exp (-(β * h2)) ≤ Real.exp (-(β * h1)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hβ, hle]
  have hd1 : 0 < 1 + Real.exp (-(β * h1)) := by linarith [Real.exp_pos (-(β * h1))]
  have hd2 : 0 < 1 + Real.exp (-(β * h2)) := by linarith [Real.exp_pos (-(β * h2))]
  constructor
  · exact Real.log_le_log hd2 (by linarith)
  · simp only [logisticOcc]
    rw [div_le_div_iff₀ hd2 hd1]
    nlinarith

theorem odds_occ_normal_hemisphere (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ oddsOcc w ∧ oddsOcc w ≤ 1 / 2 := by
  have hd : 0 < 1 + w := by linarith
  constructor
  · exact div_nonneg hw0 (le_of_lt hd)
  · rw [oddsOcc, div_le_div_iff₀ hd (by norm_num : (0 : ℝ) < 2)]
    linarith [hw1]

theorem odds_occ_inverted_hemisphere (w : ℝ) (hw : 1 < w) :
    1 / 2 < oddsOcc w ∧ oddsOcc w < 1 := by
  have hd : 0 < 1 + w := by linarith [hw]
  constructor
  · rw [oddsOcc, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hd]
    linarith [hw]
  · rw [oddsOcc, div_lt_one hd]
    linarith [hw]

theorem odds_phi_strict_mono (w1 w2 : ℝ) (hw1 : 0 ≤ w1) (hlt : w1 < w2) :
    oddsPhi w1 < oddsPhi w2 := by
  exact Real.log_lt_log (by linarith [hw1]) (by linarith [hlt])

theorem binary_entropy_has_deriv_at (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt binaryEntropy (Real.log ((1 - r) / r)) r := by
  have h1r_pos : 0 < 1 - r := by linarith [hr1]
  have h1 : HasDerivAt (fun x => x * Real.log x) (1 * Real.log r + r * r⁻¹) r :=
    (hasDerivAt_id r).mul (Real.hasDerivAt_log (ne_of_gt hr0))
  have hsub : HasDerivAt (fun x => 1 - x) (-1) r :=
    (hasDerivAt_id r).const_sub 1
  have hlog_sub : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - r)) r :=
    hsub.log (ne_of_gt h1r_pos)
  have h2 : HasDerivAt (fun x => (1 - x) * Real.log (1 - x))
      ((-1) * Real.log (1 - r) + (1 - r) * (-1 / (1 - r))) r :=
    hsub.mul hlog_sub
  have htot := (h1.add h2).neg
  have htot' : HasDerivAt binaryEntropy
      (-(1 * Real.log r + r * r⁻¹ + ((-1) * Real.log (1 - r) + (1 - r) * (-1 / (1 - r))))) r :=
    htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  exact htot'.congr_deriv (by
    rw [Real.log_div (ne_of_gt h1r_pos) (ne_of_gt hr0)]
    field_simp [ne_of_gt hr0, ne_of_gt h1r_pos]
    ring)

theorem binary_entropy_deriv_pos_normal (r : ℝ) (hr0 : 0 < r) (hr_half : r < 1 / 2) :
    0 < Real.log ((1 - r) / r) := by
  apply Real.log_pos
  rw [one_lt_div hr0]
  linarith [hr_half]

theorem binary_entropy_deriv_neg_inverted (r : ℝ) (hr_half : 1 / 2 < r) (hr1 : r < 1) :
    Real.log ((1 - r) / r) < 0 := by
  apply Real.log_neg
  · exact div_pos (by linarith [hr1]) (by linarith [hr_half])
  · rw [div_lt_one (by linarith [hr_half])]
    linarith [hr_half]

def witnessMat2A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
def witnessMat2B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

theorem mat2_real_noncomm : witnessMat2A * witnessMat2B ≠ witnessMat2B * witnessMat2A := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  norm_num [witnessMat2A, witnessMat2B, Matrix.mul_apply, Fin.sum_univ_two] at h01

#print axioms block_gram_mul_u_gram
#print axioms block_gram_det_mul_u_det
#print axioms block_log_det_eq_neg_log_det_one_sub_v
#print axioms logistic_phi_nonneg
#print axioms logistic_occ_bounds
#print axioms logistic_phi_has_deriv_at
#print axioms logistic_occ_has_deriv_at
#print axioms logistic_legendre_identity
#print axioms logistic_gap_suppression_antitone
#print axioms odds_occ_normal_hemisphere
#print axioms odds_occ_inverted_hemisphere
#print axioms odds_phi_strict_mono
#print axioms binary_entropy_has_deriv_at
#print axioms binary_entropy_deriv_pos_normal
#print axioms binary_entropy_deriv_neg_inverted
#print axioms mat2_real_noncomm

end InfoGeometry.PureMath.ThoulessHemisphereLegendreHierarchy

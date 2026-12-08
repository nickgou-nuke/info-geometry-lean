/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Spectral.MatrixCutPrice
import InfoGeometry.Clifford.RealConformalIncidence

/-!
# A concrete Clifford action evaluated by the tensor cut spectrum

The representation is the existing 32-real-dimensional doubled regular
spacetime module, not a minimal twistor ideal. The full matrix of a conformal
point action is square zero and has rank 16. Encoding that matrix as a genuine
OAI tensor gives spectral value 16 and logarithmic price `4 * c`.

The tensor-copy formula is exact for every natural exponent. It is an ordinary
two-site spectral evaluation, not a Lorentzian spectral metric, a scattering
amplitude, or an identification of helicity with Clifford grade.
-/

noncomputable section

namespace InfoGeometry.Spectral.ConformalCutPrice

open HestenesCl14
open InfoGeometry.Clifford.RealConformalIncidence
open InfoGeometry.Spectral.MatrixCutPrice
open OAI.LinearAlgebra.SpectralBooks
open scoped Classical Kronecker

/-- Matrix rank is 16 in every finite real basis of the actual carrier. -/
theorem pointAction_matrix_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ Carrier) (x : V14) :
    (LinearMap.toMatrix b b (pointAction x)).rank = 16 := by
  rw [Matrix.rank_eq_finrank_range_toLin _ b b, Matrix.toLin_toMatrix,
    pointAction_range_finrank]

/-- A basis of the already constructed 32-dimensional representation. -/
def actionBasis : Module.Basis (Fin 32) ℝ Carrier :=
  Module.finBasisOfFinrankEq ℝ Carrier carrier_finrank

/-- The complete matrix of the Clifford point action, with no compression. -/
def actionMatrix (x : V14) : Matrix (Fin 32) (Fin 32) ℝ :=
  LinearMap.toMatrix actionBasis actionBasis (pointAction x)

theorem actionMatrix_rank (x : V14) : (actionMatrix x).rank = 16 :=
  pointAction_matrix_rank actionBasis x

/-- Null Clifford multiplication remains square zero after faithful basis transport. -/
theorem actionMatrix_sq (x : V14) : actionMatrix x * actionMatrix x = 0 := by
  rw [actionMatrix, ← LinearMap.toMatrix_comp actionBasis actionBasis actionBasis,
    pointAction_comp_self, map_zero]

theorem actionMatrix_ne_zero (x : V14) : actionMatrix x ≠ 0 := by
  intro h
  have hr := actionMatrix_rank x
  rw [h, Matrix.rank_zero] at hr
  norm_num at hr

/-- All operator entries become coefficients of the upstream two-site raw tensor. -/
def pointTensor (x : V14) : SiteTensor.Raw Bool ℝ := matrixRaw (actionMatrix x)

theorem pointTensor_coeff_ne_zero (x : V14) : (pointTensor x).coeff ≠ 0 := by
  exact fun h => actionMatrix_ne_zero x
    ((matrixRaw_coeff_eq_zero_iff (actionMatrix x)).mp h)

theorem pointTensor_spectralValue (x : V14) :
    (matrixSpectrum ℝ).val (SiteTensor.ofRaw (pointTensor x)) = 16 := by
  rw [pointTensor, matrixSpectrum_matrixRaw, actionMatrix_rank]
  norm_num

/-- The null conformal vector has a rank-16 represented tensor with price `4 * c`. -/
theorem pointTensor_price (c : ℝ) (x : V14) :
    SiteTensor.rawLogPrice (matrixSpectrum ℝ) c (pointTensor x) = 4 * c := by
  unfold SiteTensor.rawLogPrice
  rw [pointTensor_spectralValue]
  have hlog : Real.logb 2 (16 : ℝ) = 4 := by
    have h := Real.logb_pow 2 2 4
    norm_num [Real.logb_self_eq_one] at h
    exact h
  norm_num only [NNReal.coe_ofNat]
  rw [hlog]
  ring

theorem pointTensor_twoSitePrice {E : Type*} [PseudoMetricSpace E]
    (a b : E) (x : V14) :
    twoSitePrice a b (actionMatrix x) = 4 * dist a b :=
  pointTensor_price (dist a b) x

theorem pointTensor_twoSitePrice_pos {E : Type*} [MetricSpace E]
    {a b : E} (hab : a ≠ b) (x : V14) :
    0 < twoSitePrice a b (actionMatrix x) := by
  rw [pointTensor_twoSitePrice]
  exact mul_pos (by norm_num) (dist_pos.mpr hab)

/-- Two independent tensor copies multiply the actual cut value. -/
theorem pointTensor_mul_spectralValue (x y : V14) :
    (matrixSpectrum ℝ).val (SiteTensor.ofRaw ((pointTensor x).mul (pointTensor y))) =
      256 := by
  rw [SiteTensor.ofRaw_mul, (matrixSpectrum ℝ).property.2.2.2.1,
    pointTensor_spectralValue, pointTensor_spectralValue]
  norm_num

theorem pointTensor_mul_price (c : ℝ) (x y : V14) :
    SiteTensor.rawLogPrice (matrixSpectrum ℝ) c ((pointTensor x).mul (pointTensor y)) =
      8 * c := by
  rw [SiteTensor.rawLogPrice_mul _ _ _ _
      (pointTensor_coeff_ne_zero x) (pointTensor_coeff_ne_zero y),
    pointTensor_price, pointTensor_price]
  ring

/-- Natural powers are powers in the actual tensor restriction semiring. -/
theorem pointTensor_pow_spectralValue (x : V14) (N : ℕ) :
    (matrixSpectrum ℝ).val (SiteTensor.ofRaw (pointTensor x) ^ N) = 16 ^ N := by
  change normalizedSpectrum.toRingHom (matrixSpectrum ℝ)
    (SiteTensor.ofRaw (pointTensor x) ^ N) = _
  rw [map_pow]
  change (matrixSpectrum ℝ).val (SiteTensor.ofRaw (pointTensor x)) ^ N = _
  rw [pointTensor_spectralValue]

/-- The exact logarithmic cost of tensor powers, including the zeroth tensor power. -/
theorem pointTensor_pow_price (c : ℝ) (x : V14) (N : ℕ) :
    c * Real.logb 2 ((matrixSpectrum ℝ).val
      (SiteTensor.ofRaw (pointTensor x) ^ N) : ℝ) = (N : ℝ) * (4 * c) := by
  rw [pointTensor_pow_spectralValue]
  simp only [NNReal.coe_pow, NNReal.coe_ofNat, Real.logb_pow]
  have hlog : Real.logb 2 (16 : ℝ) = 4 := by
    have h := Real.logb_pow 2 2 4
    norm_num [Real.logb_self_eq_one] at h
    exact h
  rw [hlog]
  ring

/-- Every positive copy count already has the same normalized logarithmic cost. -/
theorem pointTensor_price_per_copy (c : ℝ) (x : V14) (N : ℕ) (hN : 0 < N) :
    (c * Real.logb 2 ((matrixSpectrum ℝ).val
      (SiteTensor.ofRaw (pointTensor x) ^ N) : ℝ)) / N = 4 * c := by
  rw [pointTensor_pow_price]
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  field_simp

/-- Two actual point actions fail to commute in the full matrix carrier.
The events are the origin and the unit timelike basis vector. -/
theorem actionMatrix_noncommuting_witness :
    ∃ A B : Matrix (Fin 32) (Fin 32) ℝ, A * B ≠ B * A ∧
      A = actionMatrix 0 ∧ B = actionMatrix (basisVec 0) := by
  refine ⟨actionMatrix 0, actionMatrix (basisVec 0), ?_, rfl, rfl⟩
  intro h
  have hcomp :
      (pointAction 0).comp (pointAction (basisVec 0)) =
        (pointAction (basisVec 0)).comp (pointAction 0) := by
    apply (LinearMap.toMatrix actionBasis actionBasis).injective
    simpa only [LinearMap.toMatrix_comp actionBasis actionBasis actionBasis,
      actionMatrix] using h
  have hbad : (-1 : Cl14) = 0 := by
    simpa only [LinearMap.comp_apply, pointAction_apply, map_zero,
      Q14_basis_zero, map_one, mul_zero, zero_mul, mul_one, sub_zero, zero_sub] using
      congrArg Prod.snd (LinearMap.congr_fun hcomp ((0, 1) : Carrier))
  exact (neg_ne_zero.mpr (one_ne_zero : (1 : Cl14) ≠ 0)) hbad

end InfoGeometry.Spectral.ConformalCutPrice

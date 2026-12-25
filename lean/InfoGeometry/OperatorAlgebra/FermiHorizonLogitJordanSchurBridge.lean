/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fermi-Horizon Logit Squashing, Jordan Metric Localization, & Dual Schur Berezinian Bridge

Formalizes four core algebraic bridges in native Mathlib `v4.36.0` (zero `sorry`, `admit`,
or custom axioms):

1. **Logit–Sigmoid–Tanh–Jordan Localization (`Real`)**:
   - `fermiSigmoid k := (1 + Real.exp k)⁻¹`, `modularBias k := 2 * fermiSigmoid k - 1`.
   - `logit_fermiSigmoid`: `Real.log ((1 - fermiSigmoid k) / fermiSigmoid k) = k`.
   - `modularBias_eq_neg_tanh`: `modularBias k = -Real.tanh (k / 2)`.
   - `tanh_sq_add_four_jordan_eq_one`: `Real.tanh (k / 2) ^ 2 + 4 * (fermiSigmoid k * (1 - fermiSigmoid k)) = 1`.
   - `jordan_weight_le_quarter` & `jordan_weight_eq_quarter_iff`: `ρ(1 - ρ) ≤ 1/4` with
     equality iff `k = 0` (`ρ = 1/2`, exact modular Fermi horizon).
2. **Noncommutative Operator Bias–Jordan Identities (`[Ring A] [Algebra ℝ A]`)**:
   - `operator_bias_sq_add_four_jordan_eq_one`: `(2 * ρ - 1)^2 + 4 * (ρ * (1 - ρ)) = 1`.
   - `operator_pure_iff_bias_sq_one`: `ρ * ρ = ρ ↔ (2 * ρ - 1)^2 = 1`.
   - `operator_horizon_iff_half`: `2 * ρ - 1 = 0 ↔ ρ = (1 / 2 : ℝ) • 1`.
3. **Commutative Dual Schur-Complement Ratio vs. `ℤ₂`-Graded Superberezinian Duality**:
   - `schur_dual_det_eq` and `schur_dual_det_ratio_eq`: for commuting block matrices,
     `A.det * (D - C ⅟A B).det = D.det * (A - B ⅟D C).det` and
     `(A - B ⅟D C).det / A.det = (D - C ⅟A B).det / D.det`.
   - `superberezinian_2x2_dual_eq`: when off-diagonal blocks `b, c` are odd Grassmann
     (`b * c = -c * b`, `b * b = 0`, `c * c = 0`) and `a, d` are invertible even scalars,
     the true reciprocal Berezinian identity holds:
     `(a - b * d⁻¹ * c) * d⁻¹ = a * (d⁻¹ + d⁻¹ * c * a⁻¹ * b * d⁻¹)`, where
     `d⁻¹ + d⁻¹ * c * a⁻¹ * b * d⁻¹` is the exact two-sided inverse of `d - c * a⁻¹ * b`.
4. **Fermionic CAR Circle vs. Bosonic CCR Hyperbola (`Real`)**:
   - `fermion_bogoliubov_circle`, `boson_bogoliubov_hyperbola`, `boson_tanh_sq_lt_one`.
-/

set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.FermiHorizonLogitJordanSchurBridge

/-! ## Part 1: Logit Squashing, Tanh Bias, & Jordan-Metric Horizon Localization -/

section RealModularHorizon

/-- Fermi–Dirac / modular sigmoid `ρ(k) = (1 + exp k)⁻¹`. -/
noncomputable def fermiSigmoid (k : ℝ) : ℝ :=
  (1 + Real.exp k)⁻¹

/-- Bias coordinate `B(k) = 2 ρ(k) - 1 ∈ (-1, 1)`. -/
noncomputable def modularBias (k : ℝ) : ℝ :=
  2 * fermiSigmoid k - 1

theorem one_add_exp_pos (k : ℝ) : 0 < 1 + Real.exp k := by
  linarith [Real.exp_pos k]

theorem fermiSigmoid_pos (k : ℝ) : 0 < fermiSigmoid k :=
  inv_pos.mpr (one_add_exp_pos k)

theorem fermiSigmoid_lt_one (k : ℝ) : fermiSigmoid k < 1 := by
  dsimp only [fermiSigmoid]
  have h1 : (1 : ℝ) < 1 + Real.exp k := by linarith [Real.exp_pos k]
  exact inv_lt_one_of_one_lt₀ h1

theorem one_sub_fermiSigmoid (k : ℝ) :
    1 - fermiSigmoid k = Real.exp k / (1 + Real.exp k) := by
  dsimp only [fermiSigmoid]
  have hne : 1 + Real.exp k ≠ 0 := (one_add_exp_pos k).ne'
  field_simp [hne]
  ring

theorem logit_fermiSigmoid (k : ℝ) :
    Real.log ((1 - fermiSigmoid k) / fermiSigmoid k) = k := by
  rw [one_sub_fermiSigmoid]
  dsimp only [fermiSigmoid]
  have hne : 1 + Real.exp k ≠ 0 := (one_add_exp_pos k).ne'
  have hratio : (Real.exp k / (1 + Real.exp k)) / (1 + Real.exp k)⁻¹ = Real.exp k := by
    field_simp [hne]
  rw [hratio, Real.log_exp]

private lemma exp_add_neg_halves (k : ℝ) :
    Real.exp (k / 2) * Real.exp (-(k / 2)) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma exp_halves_sq (k : ℝ) :
    Real.exp (k / 2) * Real.exp (k / 2) = Real.exp k := by
  rw [← Real.exp_add, add_halves]

theorem modularBias_eq_neg_tanh (k : ℝ) :
    modularBias k = -Real.tanh (k / 2) := by
  dsimp only [modularBias, fermiSigmoid]
  rw [Real.tanh_eq]
  have h1 : 1 + Real.exp k = Real.exp (k / 2) * (Real.exp (k / 2) + Real.exp (-(k / 2))) := by
    rw [mul_add, exp_halves_sq, exp_add_neg_halves, add_comm]
  have h2 : 1 - Real.exp k = -Real.exp (k / 2) * (Real.exp (k / 2) - Real.exp (-(k / 2))) := by
    rw [neg_mul, mul_sub, exp_halves_sq, exp_add_neg_halves]
    ring
  have hp : 1 + Real.exp k ≠ 0 := (one_add_exp_pos k).ne'
  have hnum : 2 * (1 + Real.exp k)⁻¹ - 1 = (1 - Real.exp k) / (1 + Real.exp k) := by
    field_simp [hp]
    ring
  rw [hnum, h1, h2]
  have he : Real.exp (k / 2) ≠ 0 := (Real.exp_pos (k / 2)).ne'
  have hd : Real.exp (k / 2) + Real.exp (-(k / 2)) ≠ 0 := by
    linarith [Real.exp_pos (k / 2), Real.exp_pos (-(k / 2))]
  field_simp [he, hd]

theorem tanh_sq_add_four_jordan_eq_one (k : ℝ) :
    Real.tanh (k / 2) ^ 2 + 4 * (fermiSigmoid k * (1 - fermiSigmoid k)) = 1 := by
  have hsq : Real.tanh (k / 2) ^ 2 = modularBias k ^ 2 := by
    rw [modularBias_eq_neg_tanh, neg_sq]
  rw [hsq]
  dsimp only [modularBias]
  ring

theorem jordan_weight_le_quarter (k : ℝ) :
    fermiSigmoid k * (1 - fermiSigmoid k) ≤ 1 / 4 := by
  have h := tanh_sq_add_four_jordan_eq_one k
  have h0 : 0 ≤ Real.tanh (k / 2) ^ 2 := sq_nonneg _
  linarith

theorem jordan_weight_eq_quarter_iff (k : ℝ) :
    fermiSigmoid k * (1 - fermiSigmoid k) = 1 / 4 ↔ k = 0 := by
  constructor
  · intro hq
    have h1 := tanh_sq_add_four_jordan_eq_one k
    have ht0 : Real.tanh (k / 2) = 0 := by
      have hsq0 : Real.tanh (k / 2) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq0
    rw [Real.tanh_eq] at ht0
    have hpos : Real.exp (k / 2) + Real.exp (-(k / 2)) ≠ 0 := by
      linarith [Real.exp_pos (k / 2), Real.exp_pos (-(k / 2))]
    have hdiff : Real.exp (k / 2) - Real.exp (-(k / 2)) = 0 :=
      (div_eq_zero_iff.mp ht0).resolve_right hpos
    have heq : k / 2 = -(k / 2) := Real.exp_injective (sub_eq_zero.mp hdiff)
    linarith
  · intro hk
    rw [hk]
    have ht0 : Real.tanh (0 / 2 : ℝ) = 0 := by simp [Real.tanh_zero]
    have h1 := tanh_sq_add_four_jordan_eq_one 0
    rw [ht0, zero_pow (by norm_num), zero_add] at h1
    linarith

end RealModularHorizon

/-! ## Part 2: Noncommutative Operator Bias–Jordan Identities (`[Ring A] [Algebra ℝ A]`) -/

section NoncommBiasJordan

variable {A : Type*} [Ring A] [Algebra ℝ A]

omit [Algebra ℝ A] in
theorem operator_bias_sq_add_four_jordan_eq_one (ρ : A) :
    (2 * ρ - 1) * (2 * ρ - 1) + 4 * (ρ * (1 - ρ)) = 1 := by
  noncomm_ring

theorem operator_pure_iff_bias_sq_one (ρ : A) :
    ρ * ρ = ρ ↔ (2 * ρ - 1) * (2 * ρ - 1) = 1 := by
  have hid : (2 * ρ - 1) * (2 * ρ - 1) - 1 = (4 : ℝ) • (ρ * ρ - ρ) := by
    have h4 : (4 : ℝ) • (ρ * ρ - ρ) =
        (ρ * ρ - ρ) + (ρ * ρ - ρ) + (ρ * ρ - ρ) + (ρ * ρ - ρ) := by
      rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]
    rw [h4]
    noncomm_ring
  constructor
  · intro h
    have hz : (2 * ρ - 1) * (2 * ρ - 1) - 1 = 0 := by
      rw [hid, h, sub_self, smul_zero]
    exact sub_eq_zero.mp hz
  · intro h
    have hz : (4 : ℝ) • (ρ * ρ - ρ) = 0 := by
      rw [← hid, h, sub_self]
    have h0 : ρ * ρ - ρ = 0 := by
      calc
        ρ * ρ - ρ = (1 / 4 : ℝ) • ((4 : ℝ) • (ρ * ρ - ρ)) := by
          rw [smul_smul]; norm_num
        _ = (1 / 4 : ℝ) • (0 : A) := by rw [hz]
        _ = 0 := smul_zero _
    exact sub_eq_zero.mp h0

theorem operator_horizon_iff_half (ρ : A) :
    2 * ρ - 1 = 0 ↔ ρ = (1 / 2 : ℝ) • (1 : A) := by
  have h2 : (2 : ℝ) • (ρ - (1 / 2 : ℝ) • (1 : A)) = 2 * ρ - 1 := by
    rw [smul_sub, smul_smul]
    norm_num
    rw [two_smul]
    noncomm_ring
  constructor
  · intro hz
    have hz2 : (2 : ℝ) • (ρ - (1 / 2 : ℝ) • (1 : A)) = 0 := h2.trans hz
    have hsub : ρ - (1 / 2 : ℝ) • (1 : A) = 0 := by
      calc
        ρ - (1 / 2 : ℝ) • (1 : A) = (1 / 2 : ℝ) • ((2 : ℝ) • (ρ - (1 / 2 : ℝ) • (1 : A))) := by
          rw [smul_smul]; norm_num
        _ = (1 / 2 : ℝ) • (0 : A) := by rw [hz2]
        _ = 0 := smul_zero _
    exact sub_eq_zero.mp hsub
  · intro heq
    rw [← h2, heq, sub_self, smul_zero]

end NoncommBiasJordan

/-! ## Part 3: Commutative Schur Duality vs. `ℤ₂`-Graded Superberezinian Duality -/

section DualSchurBerezinian

theorem schur_dual_det_eq {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    [Invertible A] [Invertible D] :
    A.det * (D - C * ⅟A * B).det = D.det * (A - B * ⅟D * C).det := by
  rw [← Matrix.det_fromBlocks₁₁ A B C D, Matrix.det_fromBlocks₂₂ A B C D]

theorem schur_dual_det_ratio_eq {m n K : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K) (D : Matrix n n K)
    [Invertible A] [Invertible D]
    (hA : A.det ≠ 0) (hD : D.det ≠ 0) :
    (A - B * ⅟D * C).det / A.det = (D - C * ⅟A * B).det / D.det := by
  rw [div_eq_div_iff hA hD]
  have h := schur_dual_det_eq A B C D
  calc
    (A - B * ⅟D * C).det * D.det = D.det * (A - B * ⅟D * C).det := mul_comm _ _
    _ = A.det * (D - C * ⅟A * B).det := h.symm
    _ = (D - C * ⅟A * B).det * A.det := mul_comm _ _

/-- In a `ℤ₂`-graded superalgebra where odd generators `b, c` anticommute (`b * c = -c * b`)
and square to zero (`b * b = 0`, `c * c = 0`), while even invertible scalars `a, ainv, d, dinv`
commute with everything (`hcomm`), `(d - c * ainv * b)` has exact two-sided inverse
`dinv + dinv * c * ainv * b * dinv`, and the reciprocal Berezinian duality holds exactly:
`(a - b * dinv * c) * dinv = a * (dinv + dinv * c * ainv * b * dinv)`. -/
theorem superberezinian_2x2_dual_eq {S : Type*} [Ring S]
    {a ainv d dinv b c : S}
    (haR : a * ainv = 1)
    (hdL : dinv * d = 1) (hdR : d * dinv = 1)
    (hanti : b * c = -(c * b))
    (hbb : b * b = 0) (hcc : c * c = 0)
    (ha_comm : ∀ x : S, a * x = x * a)
    (hainv_comm : ∀ x : S, ainv * x = x * ainv)
    (hdinv_comm : ∀ x : S, dinv * x = x * dinv) :
    let schurDinv := dinv + dinv * c * ainv * b * dinv
    (d - c * ainv * b) * schurDinv = 1 ∧
      schurDinv * (d - c * ainv * b) = 1 ∧
      (a - b * dinv * c) * dinv = a * schurDinv := by
  have hcb_nil : c * ainv * b * dinv * (c * ainv * b * dinv) = 0 := by
    have hca : c * ainv = ainv * c := (hainv_comm c).symm
    have hbd : b * dinv = dinv * b := (hdinv_comm b).symm
    have hcd : c * dinv = dinv * c := (hdinv_comm c).symm
    calc
      c * ainv * b * dinv * (c * ainv * b * dinv)
          = (ainv * c) * (b * dinv) * ((ainv * c) * (b * dinv)) := by
            rw [hca]; noncomm_ring
      _ = (ainv * c) * (dinv * b) * ((ainv * c) * (dinv * b)) := by rw [hbd]
      _ = (ainv * dinv) * c * b * ((ainv * dinv) * c * b) := by
          calc
            (ainv * c) * (dinv * b) * ((ainv * c) * (dinv * b))
                = ainv * (c * dinv) * b * (ainv * (c * dinv) * b) := by noncomm_ring
            _ = ainv * (dinv * c) * b * (ainv * (dinv * c) * b) := by rw [hcd]
            _ = (ainv * dinv) * c * b * ((ainv * dinv) * c * b) := by noncomm_ring
      _ = (ainv * dinv) * (ainv * dinv) * ((c * b) * (c * b)) := by
          have h1 : c * b * (ainv * dinv) = (ainv * dinv) * (c * b) := by
            calc
              c * b * (ainv * dinv) = (c * b * ainv) * dinv := by noncomm_ring
              _ = (ainv * (c * b)) * dinv := by rw [← hainv_comm (c * b)]
              _ = ainv * (c * b * dinv) := by noncomm_ring
              _ = ainv * (dinv * (c * b)) := by rw [← hdinv_comm (c * b)]
              _ = (ainv * dinv) * (c * b) := by noncomm_ring
          calc
            (ainv * dinv) * c * b * ((ainv * dinv) * c * b)
                = (ainv * dinv) * (c * b * (ainv * dinv)) * (c * b) := by noncomm_ring
            _ = (ainv * dinv) * ((ainv * dinv) * (c * b)) * (c * b) := by rw [h1]
            _ = (ainv * dinv) * (ainv * dinv) * ((c * b) * (c * b)) := by noncomm_ring
      _ = 0 := by
          have hcb2 : (c * b) * (c * b) = 0 := by
            calc
              (c * b) * (c * b) = c * (b * c) * b := by noncomm_ring
              _ = c * (-(c * b)) * b := by rw [hanti]
              _ = -(c * c * (b * b)) := by noncomm_ring
              _ = -(0 * 0) := by rw [hcc, hbb]
              _ = 0 := by simp
          rw [hcb2, mul_zero]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · calc
      (d - c * ainv * b) * (dinv + dinv * c * ainv * b * dinv)
          = d * dinv + (d * dinv) * (c * ainv * b * dinv) -
              (c * ainv * b * dinv) -
              c * ainv * b * dinv * (c * ainv * b * dinv) := by noncomm_ring
      _ = 1 + 1 * (c * ainv * b * dinv) - (c * ainv * b * dinv) - 0 := by
            rw [hdR, hcb_nil]
      _ = 1 := by noncomm_ring
  · calc
      (dinv + dinv * c * ainv * b * dinv) * (d - c * ainv * b)
          = dinv * d + dinv * (c * ainv * b * (dinv * d)) -
              (dinv * c * ainv * b) -
              dinv * (c * ainv * b * dinv * (c * ainv * b)) := by noncomm_ring
      _ = 1 + dinv * (c * ainv * b * 1) - (dinv * c * ainv * b) -
              dinv * ((c * ainv * b * dinv * (c * ainv * b * dinv)) * d) := by
            have hd_canc : dinv * (c * ainv * b * dinv * (c * ainv * b)) =
                dinv * ((c * ainv * b * dinv * (c * ainv * b * dinv)) * d) := by
              calc
                dinv * (c * ainv * b * dinv * (c * ainv * b))
                    = dinv * (c * ainv * b * dinv * (c * ainv * b * 1)) := by rw [mul_one]
                _ = dinv * (c * ainv * b * dinv * (c * ainv * b * (dinv * d))) := by rw [hdL]
                _ = dinv * ((c * ainv * b * dinv * (c * ainv * b * dinv)) * d) := by noncomm_ring
            rw [hdL, hd_canc]
      _ = 1 := by rw [hcb_nil, zero_mul, mul_zero]; noncomm_ring
  · have hbc : b * dinv * c = -(c * b * dinv) := by
      have hbd := hdinv_comm b
      calc
        b * dinv * c = (dinv * b) * c := by rw [← hbd]
        _ = dinv * (b * c) := by noncomm_ring
        _ = dinv * (-(c * b)) := by rw [hanti]
        _ = -(dinv * c * b) := by noncomm_ring
        _ = -((c * dinv) * b) := by rw [hdinv_comm c]
        _ = -(c * (dinv * b)) := by noncomm_ring
        _ = -(c * (b * dinv)) := by rw [← hbd]
        _ = -(c * b * dinv) := by noncomm_ring
    have ha_one : a * ainv = 1 := haR
    have h_a_dinv : a * dinv = dinv * a := hdinv_comm a |>.symm
    have h_a_ainv_c : (a * dinv) * (c * ainv * b * dinv) = dinv * (c * (a * ainv) * b * dinv) := by
      have hda : a * dinv * c = dinv * a * c := by rw [h_a_dinv]
      have hac : a * c = c * a := ha_comm c
      calc
        (a * dinv) * (c * ainv * b * dinv) = (a * dinv * c) * ainv * b * dinv := by noncomm_ring
        _ = (dinv * a * c) * ainv * b * dinv := by rw [hda]
        _ = dinv * (a * c) * ainv * b * dinv := by noncomm_ring
        _ = dinv * (c * a) * ainv * b * dinv := by rw [hac]
        _ = dinv * (c * (a * ainv) * b * dinv) := by noncomm_ring
    calc
      (a - b * dinv * c) * dinv = a * dinv - (b * dinv * c) * dinv := by noncomm_ring
      _ = a * dinv - (-(c * b * dinv)) * dinv := by rw [hbc]
      _ = a * dinv + c * b * dinv * dinv := by noncomm_ring
      _ = a * dinv + dinv * c * b * dinv := by
          have h1 : c * b * dinv * dinv = dinv * c * b * dinv := by
            have hc1 : c * dinv = dinv * c := (hdinv_comm c).symm
            have hb1 : b * dinv = dinv * b := (hdinv_comm b).symm
            calc
              c * b * dinv * dinv = c * (b * dinv) * dinv := by noncomm_ring
              _ = c * (dinv * b) * dinv := by rw [hb1]
              _ = (c * dinv) * b * dinv := by noncomm_ring
              _ = (dinv * c) * b * dinv := by rw [hc1]
          rw [h1]
      _ = a * dinv + dinv * (c * 1 * b * dinv) := by rw [mul_one]; noncomm_ring
      _ = a * dinv + dinv * (c * (a * ainv) * b * dinv) := by rw [ha_one]
      _ = a * dinv + (a * dinv) * (c * ainv * b * dinv) := by rw [← h_a_ainv_c]
      _ = a * (dinv + dinv * c * ainv * b * dinv) := by noncomm_ring

end DualSchurBerezinian

/-! ## Part 4: Fermionic CAR Circle vs. Bosonic CCR Hyperbola -/

section CarVsCcrBogoliubov

theorem fermion_bogoliubov_circle (θ : ℝ) :
    Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq θ

theorem boson_bogoliubov_hyperbola (r : ℝ) :
    Real.cosh r ^ 2 - Real.sinh r ^ 2 = 1 :=
  Real.cosh_sq_sub_sinh_sq r

theorem boson_tanh_sq_lt_one (r : ℝ) :
    Real.tanh r ^ 2 < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  have hpos : 0 < Real.cosh r ^ 2 := pow_pos (Real.cosh_pos r) 2
  rw [div_lt_one hpos]
  linarith [Real.cosh_sq_sub_sinh_sq r]

end CarVsCcrBogoliubov

end InfoGeometry.OperatorAlgebra.FermiHorizonLogitJordanSchurBridge

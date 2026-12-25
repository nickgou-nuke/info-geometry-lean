/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace ColorSuperconductivity2SC

open Matrix MeasureTheory

private theorem smul_real_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (r : ℝ) (A : Matrix m n ℂ) : (r • A)ᴴ = r • Aᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Complex.real_smul]

section ColorFlavorAlgebra

def lambda2 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0]

def tau2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

def color3Preferred : Fin 3 → ℂ :=
  ![0, 0, 1]

theorem lambda2_isHermitian : lambda2.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lambda2, Matrix.conjTranspose_apply]

theorem lambda2_trace : lambda2.trace = 0 := by
  rw [Matrix.trace_fin_three]
  simp [lambda2]

theorem lambda2_sq : lambda2 * lambda2 = Matrix.diagonal ![1, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lambda2, Matrix.mul_apply, Fin.sum_univ_three]

theorem lambda2_mulVec_color3Preferred : lambda2 *ᵥ color3Preferred = 0 := by
  ext i
  fin_cases i <;>
    simp [lambda2, color3Preferred, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem tau2_isHermitian : tau2.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tau2, Matrix.conjTranspose_apply]

theorem tau2_sq : tau2 * tau2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tau2, Matrix.mul_apply, Fin.sum_univ_two]

theorem mat2C_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem mat3C_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A := by
  refine ⟨lambda2, Matrix.diagonal ![1, 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 1) h
  simp [lambda2, Matrix.mul_apply, Fin.sum_univ_three] at h01

def eps2 : Fin 2 → Fin 2 → ℂ
  | 0, 1 => 1
  | 1, 0 => -1
  | _, _ => 0

def epsColor3 : Fin 3 → Fin 3 → ℂ
  | 0, 1 => 1
  | 1, 0 => -1
  | _, _ => 0

def diquarkOrderTensor (Δ : ℂ) (i j : Fin 2) (a b : Fin 3) : ℂ :=
  Δ * eps2 i j * epsColor3 a b

theorem diquarkOrderTensor_antisymm_flavor (Δ : ℂ) (i j : Fin 2) (a b : Fin 3) :
    diquarkOrderTensor Δ j i a b = -diquarkOrderTensor Δ i j a b := by
  fin_cases i <;> fin_cases j <;> simp [diquarkOrderTensor, eps2]

theorem diquarkOrderTensor_antisymm_color (Δ : ℂ) (i j : Fin 2) (a b : Fin 3) :
    diquarkOrderTensor Δ i j b a = -diquarkOrderTensor Δ i j a b := by
  fin_cases a <;> fin_cases b <;> simp [diquarkOrderTensor, epsColor3]

theorem diquarkOrderTensor_color3_vanishes (Δ : ℂ) (i j : Fin 2) (a : Fin 3) :
    diquarkOrderTensor Δ i j a 2 = 0 := by
  fin_cases a <;> simp [diquarkOrderTensor, epsColor3]

def su2EmbedMat (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![U 0 0, U 0 1, 0; U 1 0, U 1 1, 0; 0, 0, 1]

theorem su2EmbedMat_one : su2EmbedMat 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [su2EmbedMat]

theorem su2EmbedMat_mul (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    su2EmbedMat (U * V) = su2EmbedMat U * su2EmbedMat V := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2EmbedMat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

theorem su2EmbedMat_conjTranspose (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (su2EmbedMat U)ᴴ = su2EmbedMat (Uᴴ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [su2EmbedMat, Matrix.conjTranspose_apply]

theorem su2EmbedMat_det (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (su2EmbedMat U).det = U.det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp [su2EmbedMat]

def su2Embed : Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.specialUnitaryGroup (Fin 3) ℂ where
  toFun U :=
    ⟨su2EmbedMat U.1, by
      rw [Matrix.mem_specialUnitaryGroup_iff]
      have hU : U.1 * U.1ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1
      have hdet : U.1.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2
      refine ⟨?_, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          su2EmbedMat_conjTranspose, ← su2EmbedMat_mul, hU, su2EmbedMat_one]
      · rw [su2EmbedMat_det, hdet]⟩
  map_one' := Subtype.ext su2EmbedMat_one
  map_mul' U V := Subtype.ext (su2EmbedMat_mul U.1 V.1)

theorem su3_stabilizes_color3_iff_su2 (U : Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    U.1 *ᵥ color3Preferred = color3Preferred ↔
      ∃ V : Matrix.specialUnitaryGroup (Fin 2) ℂ, su2Embed V = U := by
  constructor
  · intro hstab
    have hm : ∀ i : Fin 3, (U.1 *ᵥ color3Preferred) i = color3Preferred i :=
      fun i => congrFun hstab i
    have h02 : U.1 0 2 = 0 := by
      simpa [color3Preferred, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hm 0
    have h12 : U.1 1 2 = 0 := by
      simpa [color3Preferred, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hm 1
    have h22 : U.1 2 2 = 1 := by
      simpa [color3Preferred, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hm 2
    have hUunit : U.1 * U.1ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1
    have h22unit := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M 2 2).re) hUunit
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      Matrix.one_apply_eq, Complex.one_re, h22] at h22unit
    have hnorm : Complex.normSq (U.1 2 0) + Complex.normSq (U.1 2 1) = 0 := by
      have hsum : Complex.normSq (U.1 2 0) + Complex.normSq (U.1 2 1) + 1 = 1 := by
        simpa [Complex.mul_conj, Complex.normSq_apply, Complex.add_re] using h22unit
      linarith
    have h20_nonneg : 0 ≤ Complex.normSq (U.1 2 0) := Complex.normSq_nonneg _
    have h21_nonneg : 0 ≤ Complex.normSq (U.1 2 1) := Complex.normSq_nonneg _
    have h20_le : Complex.normSq (U.1 2 0) ≤ 0 := by linarith
    have h21_le : Complex.normSq (U.1 2 1) ≤ 0 := by linarith
    have h20 : U.1 2 0 = 0 := Complex.normSq_eq_zero.mp (le_antisymm h20_le h20_nonneg)
    have h21 : U.1 2 1 = 0 := Complex.normSq_eq_zero.mp (le_antisymm h21_le h21_nonneg)
    let Vmat : Matrix (Fin 2) (Fin 2) ℂ := !![U.1 0 0, U.1 0 1; U.1 1 0, U.1 1 1]
    have hEmbed : su2EmbedMat Vmat = U.1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Vmat, su2EmbedMat, h02, h12, h20, h21, h22]
    have hVunit : Vmat * Vmatᴴ = 1 := by
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i.castSucc j.castSucc) hUunit
      fin_cases i <;> fin_cases j <;>
        simp [Vmat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
          Fin.sum_univ_two, h02, h12] at hij ⊢ <;> exact hij
    have hVdet : Vmat.det = 1 := by
      have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2
      rw [← hEmbed, su2EmbedMat_det] at hdet
      exact hdet
    refine ⟨⟨Vmat, ?_⟩, Subtype.ext hEmbed⟩
    rw [Matrix.mem_specialUnitaryGroup_iff]
    exact ⟨by rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; exact hVunit, hVdet⟩
  · rintro ⟨V, rfl⟩
    ext i
    fin_cases i <;> simp [su2Embed, su2EmbedMat, color3Preferred, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

theorem su2_preserves_diquarkTensor (V : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (Δ : ℂ) (i j : Fin 2) (a b : Fin 3) :
    ∑ c : Fin 3, ∑ d : Fin 3,
      (su2Embed V).1 a c * (su2Embed V).1 b d * diquarkOrderTensor Δ i j c d =
      diquarkOrderTensor Δ i j a b := by
  have hdet : V.1.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp V.2).2
  rw [Matrix.det_fin_two] at hdet
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_three, su2Embed, su2EmbedMat, diquarkOrderTensor, epsColor3]
  · simp [mul_comm]
  · linear_combination (Δ * eps2 i j) * hdet
  · linear_combination -(Δ * eps2 i j) * hdet
  · simp [mul_comm]

end ColorFlavorAlgebra

section ChemicalPotentialsAndDispersions

def chemPotEquiv : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
  invFun q := (q.1 + q.2, q.1 - q.2)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv q := by ext <;> simp
  map_add' p₁ p₂ := by ext <;> simp <;> ring
  map_smul' r p := by ext <;> simp <;> ring

def gaplessEnergy (s q μB : ℝ) : ℝ :=
  |q| + s * μB

def gapfulEnergy (s q μB Δ : ℝ) : ℝ :=
  Real.sqrt ((|q| + s * μB) ^ 2 + Δ ^ 2)

theorem gapfulEnergy_nonneg (s q μB Δ : ℝ) : 0 ≤ gapfulEnergy s q μB Δ :=
  Real.sqrt_nonneg _

theorem gapfulEnergy_pos_of_gap_ne_zero (s q μB : ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    0 < gapfulEnergy s q μB Δ := by
  unfold gapfulEnergy
  have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_ne_zero hΔ
  exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hΔ2)

theorem gapfulEnergy_even_gap (s q μB Δ : ℝ) :
    gapfulEnergy s q μB (-Δ) = gapfulEnergy s q μB Δ := by
  simp [gapfulEnergy]

theorem gapfulEnergy_zero_gap (s q μB : ℝ) :
    gapfulEnergy s q μB 0 = |gaplessEnergy s q μB| := by
  unfold gapfulEnergy gaplessEnergy
  rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs]

theorem gapfulEnergy_ge_abs_gap (s q μB Δ : ℝ) :
    |Δ| ≤ gapfulEnergy s q μB Δ := by
  unfold gapfulEnergy
  rw [← Real.sqrt_sq_eq_abs Δ]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (|q| + s * μB)])

theorem gapfulEnergy_ge_abs_gapless (s q μB Δ : ℝ) :
    |gaplessEnergy s q μB| ≤ gapfulEnergy s q μB Δ := by
  unfold gapfulEnergy gaplessEnergy
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg Δ])

theorem gapfulEnergy_eq_eq10 (s q μB Δ : ℝ) (hpos : 0 < gaplessEnergy s q μB) :
    gapfulEnergy s q μB Δ =
      gaplessEnergy s q μB * Real.sqrt (1 + Δ ^ 2 / (gaplessEnergy s q μB) ^ 2) := by
  unfold gapfulEnergy gaplessEnergy at *
  have h1 : 0 < (|q| + s * μB) ^ 2 := sq_pos_of_pos hpos
  calc Real.sqrt ((|q| + s * μB) ^ 2 + Δ ^ 2)
      = Real.sqrt ((|q| + s * μB) ^ 2 * (1 + Δ ^ 2 / (|q| + s * μB) ^ 2)) := by
          congr 1; field_simp [hpos.ne']
    _ = Real.sqrt ((|q| + s * μB) ^ 2) * Real.sqrt (1 + Δ ^ 2 / (|q| + s * μB) ^ 2) :=
          Real.sqrt_mul h1.le _
    _ = (|q| + s * μB) * Real.sqrt (1 + Δ ^ 2 / (|q| + s * μB) ^ 2) := by
          rw [Real.sqrt_sq hpos.le]

theorem gapfulEnergy_hasDerivAt_gap (s q μB : ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    HasDerivAt (fun d => gapfulEnergy s q μB d) (Δ / gapfulEnergy s q μB Δ) Δ := by
  have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_ne_zero hΔ
  have hpos : 0 < (|q| + s * μB) ^ 2 + Δ ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) hΔ2
  have hinner : HasDerivAt (fun d => (|q| + s * μB) ^ 2 + d ^ 2) (2 * Δ) Δ := by
    have h2 := (hasDerivAt_pow 2 Δ).const_add ((|q| + s * μB) ^ 2)
    simpa using h2
  have hsqrt := hinner.sqrt hpos.ne'
  convert hsqrt using 1
  · rfl
  · unfold gapfulEnergy
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

end ChemicalPotentialsAndDispersions

section ThermodynamicPotentialAndZeroTempLimit

def fermiDirac (T x : ℝ) : ℝ :=
  (1 + Real.exp (x / T))⁻¹

theorem fermiDirac_pos (T x : ℝ) : 0 < fermiDirac T x :=
  inv_pos.mpr (by linarith [Real.exp_pos (x / T)])

theorem fermiDirac_lt_one (T x : ℝ) : fermiDirac T x < 1 := by
  unfold fermiDirac
  rw [inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos (x / T)]

theorem fermiDirac_antitone {T : ℝ} (hT : 0 < T) {x y : ℝ} (hxy : x ≤ y) :
    fermiDirac T y ≤ fermiDirac T x := by
  unfold fermiDirac
  have hx : 0 < 1 + Real.exp (x / T) := by linarith [Real.exp_pos (x / T)]
  have hy : 0 < 1 + Real.exp (y / T) := by linarith [Real.exp_pos (y / T)]
  have hexp : Real.exp (x / T) ≤ Real.exp (y / T) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hxy hT.le)
  rw [← one_div, ← one_div, div_le_div_iff₀ hy hx, one_mul, one_mul]
  linarith

theorem fermiDirac_neg_add_self (T x : ℝ) :
    fermiDirac T (-x) + fermiDirac T x = 1 := by
  unfold fermiDirac
  have hexp : Real.exp (-x / T) = (Real.exp (x / T))⁻¹ := by
    rw [neg_div, Real.exp_neg]
  rw [hexp]
  have hpos1 : 0 < Real.exp (x / T) := Real.exp_pos _
  have hpos2 : 0 < 1 + Real.exp (x / T) := by linarith
  have hpos3 : 0 < 1 + (Real.exp (x / T))⁻¹ := by positivity
  field_simp [hpos1.ne', hpos2.ne', hpos3.ne']
  ring

def thermalTerm (T E μI : ℝ) : ℝ :=
  T * Real.log (1 + Real.exp (-(E - μI) / T)) +
    T * Real.log (1 + Real.exp (-(E + μI) / T))

theorem thermalTerm_even_muI (T E μI : ℝ) :
    thermalTerm T E (-μI) = thermalTerm T E μI := by
  unfold thermalTerm
  simp only [sub_neg_eq_add, ← sub_eq_add_neg, add_comm]

theorem thermalTerm_nonneg {T : ℝ} (hT : 0 ≤ T) (E μI : ℝ) :
    0 ≤ thermalTerm T E μI := by
  unfold thermalTerm
  have h1 : 0 ≤ Real.log (1 + Real.exp (-(E - μI) / T)) :=
    Real.log_nonneg (by linarith [Real.exp_pos (-(E - μI) / T)])
  have h2 : 0 ≤ Real.log (1 + Real.exp (-(E + μI) / T)) :=
    Real.log_nonneg (by linarith [Real.exp_pos (-(E + μI) / T)])
  exact add_nonneg (mul_nonneg hT h1) (mul_nonneg hT h2)

theorem thermalTerm_pos {T : ℝ} (hT : 0 < T) (E μI : ℝ) :
    0 < thermalTerm T E μI := by
  unfold thermalTerm
  have h1 : 0 < Real.log (1 + Real.exp (-(E - μI) / T)) :=
    Real.log_pos (by linarith [Real.exp_pos (-(E - μI) / T)])
  have h2 : 0 < Real.log (1 + Real.exp (-(E + μI) / T)) :=
    Real.log_pos (by linarith [Real.exp_pos (-(E + μI) / T)])
  exact add_pos (mul_pos hT h1) (mul_pos hT h2)

private theorem thermalHalf_bound {T u : ℝ} (hT : 0 < T) (hu : 0 ≤ u) :
    0 ≤ T * Real.log (1 + Real.exp (-u / T)) ∧
      T * Real.log (1 + Real.exp (-u / T)) ≤ T := by
  have hexp_pos : 0 < Real.exp (-u / T) := Real.exp_pos _
  have hexp_le : Real.exp (-u / T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hT.le)
  have hlog_nonneg : 0 ≤ Real.log (1 + Real.exp (-u / T)) :=
    Real.log_nonneg (by linarith)
  have hlog_le : Real.log (1 + Real.exp (-u / T)) ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + Real.exp (-u / T))
    linarith
  exact ⟨mul_nonneg hT.le hlog_nonneg, by nlinarith⟩

private theorem thermalHalf_flip {T u : ℝ} (hT : 0 < T) :
    T * Real.log (1 + Real.exp (u / T)) = u + T * Real.log (1 + Real.exp (-u / T)) := by
  have hmul : 1 + Real.exp (u / T) = Real.exp (u / T) * (1 + Real.exp (-u / T)) := by
    rw [mul_add, mul_one, ← Real.exp_add, ← add_div, add_neg_cancel, zero_div, Real.exp_zero,
      add_comm]
  rw [hmul, Real.log_mul (Real.exp_pos _).ne' (by linarith [Real.exp_pos (-u / T)]),
    Real.log_exp, mul_add, mul_div_cancel₀ _ hT.ne']

theorem thermalTerm_zeroTemp_bounds {T E μI : ℝ} (hT : 0 < T) (hE : 0 ≤ E) :
    max (|μI| - E) 0 ≤ thermalTerm T E μI ∧
      thermalTerm T E μI ≤ max (|μI| - E) 0 + 2 * T := by
  have haux : ∀ m : ℝ, 0 ≤ m →
      max (m - E) 0 ≤ thermalTerm T E m ∧ thermalTerm T E m ≤ max (m - E) 0 + 2 * T := by
    intro m hm
    by_cases hme : m ≤ E
    · have hmax : max (m - E) 0 = 0 := max_eq_right (sub_nonpos.mpr hme)
      have hb1 := thermalHalf_bound hT (sub_nonneg.mpr hme)
      have hb2 := thermalHalf_bound hT (add_nonneg hE hm)
      rw [hmax]
      unfold thermalTerm
      constructor <;> linarith
    · have hlt : E < m := lt_of_not_ge hme
      have hmax : max (m - E) 0 = m - E := max_eq_left (sub_nonneg.mpr hlt.le)
      have hflip : -(E - m) / T = (m - E) / T := by ring
      have hb1 := thermalHalf_bound hT (sub_nonneg.mpr hlt.le)
      have hb2 := thermalHalf_bound hT (add_nonneg hE hm)
      rw [hmax]
      unfold thermalTerm
      rw [hflip, thermalHalf_flip hT]
      constructor <;> linarith
  rcases le_or_gt 0 μI with hμ | hμ
  · rw [abs_of_nonneg hμ]
    exact haux μI hμ
  · rw [abs_of_neg hμ, ← thermalTerm_even_muI]
    exact haux (-μI) (neg_pos.mpr hμ).le

theorem thermalTerm_tendsto_zeroTemp {E : ℝ} (hE : 0 ≤ E) (μI : ℝ) :
    Filter.Tendsto (fun T => thermalTerm T E μI)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (max (|μI| - E) 0)) := by
  have hlo : ∀ᶠ T in nhdsWithin (0 : ℝ) (Set.Ioi 0), max (|μI| - E) 0 ≤ thermalTerm T E μI :=
    eventually_nhdsWithin_of_forall fun T hT => (thermalTerm_zeroTemp_bounds hT hE).1
  have hhi : ∀ᶠ T in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      thermalTerm T E μI ≤ max (|μI| - E) 0 + 2 * T :=
    eventually_nhdsWithin_of_forall fun T hT => (thermalTerm_zeroTemp_bounds hT hE).2
  have hlim : Filter.Tendsto (fun T : ℝ => max (|μI| - E) 0 + 2 * T)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (max (|μI| - E) 0)) := by
    have ht : Filter.Tendsto (fun T : ℝ => max (|μI| - E) 0 + 2 * T) (nhds 0)
        (nhds (max (|μI| - E) 0 + 2 * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul Filter.tendsto_id)
    simpa using ht.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hlo hhi

theorem thermalTerm_tendsto_zero_of_le {E μI : ℝ} (hE : 0 ≤ E) (hμ : |μI| ≤ E) :
    Filter.Tendsto (fun T => thermalTerm T E μI)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hmax : max (|μI| - E) 0 = 0 := max_eq_right (sub_nonpos.mpr hμ)
  simpa [hmax] using thermalTerm_tendsto_zeroTemp hE μI

private theorem exp_neg_div_one_add_exp_neg {T x : ℝ} :
    Real.exp (-x / T) / (1 + Real.exp (-x / T)) = fermiDirac T x := by
  unfold fermiDirac
  have hpos1 : 0 < Real.exp (x / T) := Real.exp_pos _
  have hpos2 : 0 < 1 + Real.exp (x / T) := by linarith
  have hexp : Real.exp (-x / T) = (Real.exp (x / T))⁻¹ := by rw [neg_div, Real.exp_neg]
  rw [hexp]
  have hpos3 : 0 < 1 + (Real.exp (x / T))⁻¹ := by positivity
  field_simp [hpos1.ne', hpos2.ne', hpos3.ne']
  ring

theorem thermalTerm_hasDerivAt_energy {T : ℝ} (hT : T ≠ 0) (E μI : ℝ) :
    HasDerivAt (fun e => thermalTerm T e μI)
      (-(fermiDirac T (E - μI) + fermiDirac T (E + μI))) E := by
  have hhalf : ∀ c : ℝ, HasDerivAt (fun e => T * Real.log (1 + Real.exp (-(e + c) / T)))
      (-fermiDirac T (E + c)) E := by
    intro c
    have hlin : HasDerivAt (fun e => -(e + c) / T) (-1 / T) E := by
      have h1 : HasDerivAt (fun e => e + c) 1 E := (hasDerivAt_id E).add_const c
      have h2 := h1.neg.div_const T
      convert h2 using 1
    have hexp := hlin.exp
    have hadd := hexp.const_add 1
    have hpos : 1 + Real.exp (-(E + c) / T) ≠ 0 := (by linarith [Real.exp_pos (-(E + c) / T)])
    have hlog := hadd.log hpos
    have hmul := hlog.const_mul T
    convert hmul using 1
    calc -fermiDirac T (E + c)
        = -(Real.exp (-(E + c) / T) / (1 + Real.exp (-(E + c) / T))) := by
            rw [exp_neg_div_one_add_exp_neg]
      _ = T * (Real.exp (-(E + c) / T) * (-1 / T) / (1 + Real.exp (-(E + c) / T))) := by
            field_simp [hT]
  have h1 := hhalf (-μI)
  have h2 := hhalf μI
  have hsum := h1.add h2
  convert hsum using 1
  · funext e; simp [thermalTerm, sub_eq_add_neg]
  · simp [sub_eq_add_neg]; ring

theorem thermalTerm_hasDerivAt_muI {T : ℝ} (hT : T ≠ 0) (E μI : ℝ) :
    HasDerivAt (fun m => thermalTerm T E m)
      (fermiDirac T (E - μI) - fermiDirac T (E + μI)) μI := by
  have h1 : HasDerivAt (fun m => T * Real.log (1 + Real.exp (-(E - m) / T)))
      (fermiDirac T (E - μI)) μI := by
    have hlin : HasDerivAt (fun m => -(E - m) / T) (1 / T) μI := by
      have ha : HasDerivAt (fun m => -(E - m)) 1 μI := by
        convert (hasDerivAt_id μI).sub_const E using 1
        funext m; dsimp [id]; ring
      exact ha.div_const T
    have hlog := (hlin.exp.const_add 1).log (by linarith [Real.exp_pos (-(E - μI) / T)])
    have hmul := hlog.const_mul T
    convert hmul using 1
    calc fermiDirac T (E - μI)
        = Real.exp (-(E - μI) / T) / (1 + Real.exp (-(E - μI) / T)) :=
            exp_neg_div_one_add_exp_neg.symm
      _ = T * (Real.exp (-(E - μI) / T) * (1 / T) / (1 + Real.exp (-(E - μI) / T))) := by
            field_simp [hT]
  have h2 : HasDerivAt (fun m => T * Real.log (1 + Real.exp (-(E + m) / T)))
      (-fermiDirac T (E + μI)) μI := by
    have hlin : HasDerivAt (fun m => -(E + m) / T) (-1 / T) μI := by
      have ha : HasDerivAt (fun m => -(E + m)) (-1) μI := by
        convert ((hasDerivAt_id μI).const_add E).neg using 1
        funext m; dsimp [id]
      exact ha.div_const T
    have hlog := (hlin.exp.const_add 1).log (by linarith [Real.exp_pos (-(E + μI) / T)])
    have hmul := hlog.const_mul T
    convert hmul using 1
    calc -fermiDirac T (E + μI)
        = -(Real.exp (-(E + μI) / T) / (1 + Real.exp (-(E + μI) / T))) := by
            rw [exp_neg_div_one_add_exp_neg]
      _ = T * (Real.exp (-(E + μI) / T) * (-1 / T) / (1 + Real.exp (-(E + μI) / T))) := by
            field_simp [hT]
  unfold thermalTerm
  exact (h1.add h2).congr_deriv (sub_eq_add_neg _ _).symm

def color3Integrand (T μB μI q : ℝ) : ℝ :=
  (q ^ 2 / (2 * Real.pi ^ 2)) *
    (gaplessEnergy (-1) q μB + gaplessEnergy 1 q μB +
      thermalTerm T (gaplessEnergy (-1) q μB) μI +
      thermalTerm T (gaplessEnergy 1 q μB) μI)

def color12Integrand (T μB μI q Δ : ℝ) : ℝ :=
  (q ^ 2 / (2 * Real.pi ^ 2)) *
    (gapfulEnergy (-1) q μB Δ + gapfulEnergy 1 q μB Δ +
      thermalTerm T (gapfulEnergy (-1) q μB Δ) μI +
      thermalTerm T (gapfulEnergy 1 q μB Δ) μI)

def thermoPotential (G2 Λ T μB μI Δ : ℝ) : ℝ :=
  Δ ^ 2 / (4 * G2) -
    2 * (∫ q in (0 : ℝ)..Λ, color3Integrand T μB μI q) -
    4 * (∫ q in (0 : ℝ)..Λ, color12Integrand T μB μI q Δ)

theorem thermoPotential_even_Delta (G2 Λ T μB μI Δ : ℝ) :
    thermoPotential G2 Λ T μB μI (-Δ) = thermoPotential G2 Λ T μB μI Δ := by
  simp [thermoPotential, color12Integrand, gapfulEnergy_even_gap]

theorem thermoPotential_even_muI (G2 Λ T μB μI Δ : ℝ) :
    thermoPotential G2 Λ T μB (-μI) Δ = thermoPotential G2 Λ T μB μI Δ := by
  simp [thermoPotential, color3Integrand, color12Integrand, thermalTerm_even_muI]

def zeroTempColor12Integrand (μB μI q Δ : ℝ) : ℝ :=
  (q ^ 2 / (2 * Real.pi ^ 2)) *
    (gapfulEnergy (-1) q μB Δ + gapfulEnergy 1 q μB Δ +
      max (|μI| - gapfulEnergy (-1) q μB Δ) 0 +
      max (|μI| - gapfulEnergy 1 q μB Δ) 0)

def zeroTempColor12Potential (G2 Λ μB μI Δ : ℝ) : ℝ :=
  Δ ^ 2 / (4 * G2) - 4 * (∫ q in (0 : ℝ)..Λ, zeroTempColor12Integrand μB μI q Δ)

private theorem continuous_zeroTempColor12Integrand (μB μI Δ : ℝ) :
    Continuous (fun q => zeroTempColor12Integrand μB μI q Δ) := by
  have hcE : ∀ s : ℝ, Continuous (fun q => gapfulEnergy s q μB Δ) := fun s =>
    (((continuous_abs.add continuous_const).pow 2).add continuous_const).sqrt
  have h1 := (hcE (-1)).add (hcE 1)
  have h2 : Continuous (fun q => max (|μI| - gapfulEnergy (-1) q μB Δ) 0) :=
    (continuous_const.sub (hcE (-1))).max continuous_const
  have h3 : Continuous (fun q => max (|μI| - gapfulEnergy 1 q μB Δ) 0) :=
    (continuous_const.sub (hcE 1)).max continuous_const
  exact ((continuous_id.pow 2).div_const _).mul ((h1.add h2).add h3)

theorem zeroTemp_color12_independent_of_muI (G2 Λ μB μI Δ : ℝ)
    (hμ : |μI| ≤ |Δ|) :
    zeroTempColor12Potential G2 Λ μB μI Δ = zeroTempColor12Potential G2 Λ μB 0 Δ := by
  unfold zeroTempColor12Potential
  congr 2
  refine intervalIntegral.integral_congr fun q _ => ?_
  have hm1 : |μI| ≤ gapfulEnergy (-1) q μB Δ := hμ.trans (gapfulEnergy_ge_abs_gap (-1) q μB Δ)
  have hp1 : |μI| ≤ gapfulEnergy 1 q μB Δ := hμ.trans (gapfulEnergy_ge_abs_gap 1 q μB Δ)
  have h0m1 : (0 : ℝ) ≤ gapfulEnergy (-1) q μB Δ := gapfulEnergy_nonneg _ _ _ _
  have h0p1 : (0 : ℝ) ≤ gapfulEnergy 1 q μB Δ := gapfulEnergy_nonneg _ _ _ _
  simp [zeroTempColor12Integrand, max_eq_right (sub_nonpos.mpr hm1),
    max_eq_right (sub_nonpos.mpr hp1), max_eq_right (neg_nonpos.mpr h0m1),
    max_eq_right (neg_nonpos.mpr h0p1)]

theorem zeroTemp_color12_normal_decreases_with_muI (G2 : ℝ) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (μB μI₁ μI₂ : ℝ) (hμ : |μI₁| ≤ |μI₂|) :
    zeroTempColor12Potential G2 Λ μB μI₂ 0 ≤ zeroTempColor12Potential G2 Λ μB μI₁ 0 := by
  unfold zeroTempColor12Potential
  have hint1 : IntervalIntegrable (fun q => zeroTempColor12Integrand μB μI₁ q 0) volume 0 Λ :=
    (continuous_zeroTempColor12Integrand μB μI₁ 0).intervalIntegrable 0 Λ
  have hint2 : IntervalIntegrable (fun q => zeroTempColor12Integrand μB μI₂ q 0) volume 0 Λ :=
    (continuous_zeroTempColor12Integrand μB μI₂ 0).intervalIntegrable 0 Λ
  have hle : (∫ q in (0 : ℝ)..Λ, zeroTempColor12Integrand μB μI₁ q 0) ≤
      ∫ q in (0 : ℝ)..Λ, zeroTempColor12Integrand μB μI₂ q 0 := by
    refine intervalIntegral.integral_mono_on hΛ hint1 hint2 fun q _ => ?_
    unfold zeroTempColor12Integrand
    have hq : 0 ≤ q ^ 2 / (2 * Real.pi ^ 2) := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hq
    have hm1 : max (|μI₁| - gapfulEnergy (-1) q μB 0) 0 ≤
        max (|μI₂| - gapfulEnergy (-1) q μB 0) 0 :=
      max_le_max (sub_le_sub_right hμ _) le_rfl
    have hp1 : max (|μI₁| - gapfulEnergy 1 q μB 0) 0 ≤
        max (|μI₂| - gapfulEnergy 1 q μB 0) 0 :=
      max_le_max (sub_le_sub_right hμ _) le_rfl
    linarith
  linarith

def sdeKernel (T μB μI q Δ : ℝ) : ℝ :=
  (q ^ 2 / (2 * Real.pi ^ 2)) *
    ((1 - fermiDirac T (gapfulEnergy (-1) q μB Δ - μI) -
        fermiDirac T (gapfulEnergy (-1) q μB Δ + μI)) / gapfulEnergy (-1) q μB Δ +
      (1 - fermiDirac T (gapfulEnergy 1 q μB Δ - μI) -
        fermiDirac T (gapfulEnergy 1 q μB Δ + μI)) / gapfulEnergy 1 q μB Δ)

theorem color12Integrand_hasDerivAt_gap {T : ℝ} (hT : T ≠ 0) (μB μI q : ℝ)
    {Δ : ℝ} (hΔ : Δ ≠ 0) :
    HasDerivAt (fun d => color12Integrand T μB μI q d) (Δ * sdeKernel T μB μI q Δ) Δ := by
  have hbranch : ∀ s : ℝ,
      HasDerivAt (fun d => gapfulEnergy s q μB d + thermalTerm T (gapfulEnergy s q μB d) μI)
        (Δ * ((1 - fermiDirac T (gapfulEnergy s q μB Δ - μI) -
          fermiDirac T (gapfulEnergy s q μB Δ + μI)) / gapfulEnergy s q μB Δ)) Δ := by
    intro s
    have hE := gapfulEnergy_hasDerivAt_gap s q μB hΔ
    have hth := (thermalTerm_hasDerivAt_energy hT (gapfulEnergy s q μB Δ) μI).comp Δ hE
    convert hE.add hth using 1
    · funext d; rfl
    · ring
  have hsum := (hbranch (-1)).add (hbranch 1)
  have hmul := hsum.const_mul (q ^ 2 / (2 * Real.pi ^ 2))
  convert hmul using 1
  · funext d
    dsimp only [color12Integrand, Pi.add_apply, Pi.mul_apply]
    ring
  · simp [sdeKernel]; ring

def cooperCondensate (G2 Δ₀ : ℝ) : ℝ :=
  Δ₀ / (2 * G2)

theorem schwingerDyson_stationary_factor (G2 T μB μI q Δ : ℝ) :
    Δ / (2 * G2) - 4 * (Δ * sdeKernel T μB μI q Δ) =
      Δ * (1 / (2 * G2) - 4 * sdeKernel T μB μI q Δ) := by
  ring

def isospinDensityIntegrand (T μB μI q Δ : ℝ) : ℝ :=
  (q ^ 2 / (2 * Real.pi ^ 2)) *
    (2 * ((fermiDirac T (gaplessEnergy (-1) q μB - μI) -
          fermiDirac T (gaplessEnergy (-1) q μB + μI)) +
        (fermiDirac T (gaplessEnergy 1 q μB - μI) -
          fermiDirac T (gaplessEnergy 1 q μB + μI))) +
      4 * ((fermiDirac T (gapfulEnergy (-1) q μB Δ - μI) -
          fermiDirac T (gapfulEnergy (-1) q μB Δ + μI)) +
        (fermiDirac T (gapfulEnergy 1 q μB Δ - μI) -
          fermiDirac T (gapfulEnergy 1 q μB Δ + μI))))

theorem isospinDensityIntegrand_hasDerivAt {T : ℝ} (hT : T ≠ 0) (μB μI q Δ : ℝ) :
    HasDerivAt (fun m => 2 * color3Integrand T μB m q + 4 * color12Integrand T μB m q Δ)
      (isospinDensityIntegrand T μB μI q Δ) μI := by
  have hc3 : HasDerivAt (fun m => color3Integrand T μB m q)
      ((q ^ 2 / (2 * Real.pi ^ 2)) *
        ((fermiDirac T (gaplessEnergy (-1) q μB - μI) -
          fermiDirac T (gaplessEnergy (-1) q μB + μI)) +
          (fermiDirac T (gaplessEnergy 1 q μB - μI) -
            fermiDirac T (gaplessEnergy 1 q μB + μI)))) μI := by
    have h1 := thermalTerm_hasDerivAt_muI hT (gaplessEnergy (-1) q μB) μI
    have h2 := thermalTerm_hasDerivAt_muI hT (gaplessEnergy 1 q μB) μI
    have hsum := ((h1.const_add (gaplessEnergy (-1) q μB + gaplessEnergy 1 q μB)).add h2).const_mul
      (q ^ 2 / (2 * Real.pi ^ 2))
    convert hsum using 1
    funext m; simp [color3Integrand]
  have hc12 : HasDerivAt (fun m => color12Integrand T μB m q Δ)
      ((q ^ 2 / (2 * Real.pi ^ 2)) *
        ((fermiDirac T (gapfulEnergy (-1) q μB Δ - μI) -
          fermiDirac T (gapfulEnergy (-1) q μB Δ + μI)) +
          (fermiDirac T (gapfulEnergy 1 q μB Δ - μI) -
            fermiDirac T (gapfulEnergy 1 q μB Δ + μI)))) μI := by
    have h1 := thermalTerm_hasDerivAt_muI hT (gapfulEnergy (-1) q μB Δ) μI
    have h2 := thermalTerm_hasDerivAt_muI hT (gapfulEnergy 1 q μB Δ) μI
    have hsum := ((h1.const_add (gapfulEnergy (-1) q μB Δ + gapfulEnergy 1 q μB Δ)).add h2).const_mul
      (q ^ 2 / (2 * Real.pi ^ 2))
    convert hsum using 1
    funext m; simp [color12Integrand]
  have htot := (hc3.const_mul 2).add (hc12.const_mul 4)
  convert htot using 1
  unfold isospinDensityIntegrand
  ring

theorem isospinDensityIntegrand_nonneg {T : ℝ} (hT : 0 < T) (μB : ℝ) {μI : ℝ} (hμ : 0 ≤ μI)
    (q Δ : ℝ) : 0 ≤ isospinDensityIntegrand T μB μI q Δ := by
  have hdiff : ∀ E : ℝ, 0 ≤ fermiDirac T (E - μI) - fermiDirac T (E + μI) := fun E =>
    sub_nonneg.mpr (fermiDirac_antitone hT (by linarith [hμ]))
  unfold isospinDensityIntegrand
  have hq : 0 ≤ q ^ 2 / (2 * Real.pi ^ 2) := by positivity
  have h1 := hdiff (gaplessEnergy (-1) q μB)
  have h2 := hdiff (gaplessEnergy 1 q μB)
  have h3 := hdiff (gapfulEnergy (-1) q μB Δ)
  have h4 := hdiff (gapfulEnergy 1 q μB Δ)
  exact mul_nonneg hq (by linarith)

end ThermodynamicPotentialAndZeroTempLimit

section MixedPhaseAndFlavorAsymmetry

structure MixedPhaseState where
  nBS : ℝ
  nIS : ℝ
  nBN : ℝ
  nIN : ℝ
  χ : ℝ
  hnBS : 0 < nBS
  hnBN : 0 < nBN
  hχ0 : 0 ≤ χ
  hχ1 : χ ≤ 1

def vacuumMixedPhaseState : MixedPhaseState where
  nBS := 1
  nIS := 0
  nBN := 1
  nIN := 0
  χ := 0
  hnBS := one_pos
  hnBN := one_pos
  hχ0 := le_rfl
  hχ1 := zero_le_one

def MixedPhaseState.nB (M : MixedPhaseState) : ℝ :=
  (1 - M.χ) * M.nBS + M.χ * M.nBN

def MixedPhaseState.nI (M : MixedPhaseState) : ℝ :=
  (1 - M.χ) * M.nIS + M.χ * M.nIN

theorem MixedPhaseState.nB_pos (M : MixedPhaseState) : 0 < M.nB := by
  have h1 : 0 ≤ 1 - M.χ := sub_nonneg.mpr M.hχ1
  have h2 : 0 ≤ M.χ := M.hχ0
  unfold MixedPhaseState.nB
  rcases eq_or_lt_of_le M.hχ0 with hχ | hχ
  · rw [← hχ]; simp [M.hnBS]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h1 M.hnBS.le) (mul_pos hχ M.hnBN)

theorem mixedPhase_asymmetry_bounds (M : MixedPhaseState)
    (hle : M.nIS / M.nBS ≤ M.nIN / M.nBN) :
    M.nIS / M.nBS ≤ M.nI / M.nB ∧ M.nI / M.nB ≤ M.nIN / M.nBN := by
  let rS := M.nIS / M.nBS
  let rN := M.nIN / M.nBN
  have hIS : M.nIS = rS * M.nBS := (div_mul_cancel₀ M.nIS M.hnBS.ne').symm
  have hIN : M.nIN = rN * M.nBN := (div_mul_cancel₀ M.nIN M.hnBN.ne').symm
  have h1 : 0 ≤ 1 - M.χ := sub_nonneg.mpr M.hχ1
  have h2 : 0 ≤ M.χ := M.hχ0
  have hnB : 0 < M.nB := M.nB_pos
  have hlo : rS * M.nB ≤ M.nI := by
    unfold MixedPhaseState.nI MixedPhaseState.nB
    rw [hIS, hIN]
    have hd : (1 - M.χ) * (rS * M.nBS) + M.χ * (rN * M.nBN) -
        rS * ((1 - M.χ) * M.nBS + M.χ * M.nBN) = M.χ * M.nBN * (rN - rS) := by ring
    have hnonneg : 0 ≤ M.χ * M.nBN * (rN - rS) :=
      mul_nonneg (mul_nonneg h2 M.hnBN.le) (sub_nonneg.mpr hle)
    linarith
  have hhi : M.nI ≤ rN * M.nB := by
    unfold MixedPhaseState.nI MixedPhaseState.nB
    rw [hIS, hIN]
    have hd : rN * ((1 - M.χ) * M.nBS + M.χ * M.nBN) -
        ((1 - M.χ) * (rS * M.nBS) + M.χ * (rN * M.nBN)) = (1 - M.χ) * M.nBS * (rN - rS) := by
      ring
    have hnonneg : 0 ≤ (1 - M.χ) * M.nBS * (rN - rS) :=
      mul_nonneg (mul_nonneg h1 M.hnBS.le) (sub_nonneg.mpr hle)
    linarith
  exact ⟨(le_div_iff₀ hnB).mpr hlo, (div_le_iff₀ hnB).mpr hhi⟩

theorem mixedPhase_exact_volume_fraction {nBS nIS nBN nIN r : ℝ}
    (hnBS : 0 < nBS) (hnBN : 0 < nBN)
    (hlt : nIS / nBS < nIN / nBN)
    (hr1 : nIS / nBS ≤ r) (hr2 : r ≤ nIN / nBN) :
    ∃! χ : ℝ, 0 ≤ χ ∧ χ ≤ 1 ∧
      ((1 - χ) * nIS + χ * nIN) / ((1 - χ) * nBS + χ * nBN) = r := by
  let rS := nIS / nBS
  let rN := nIN / nBN
  have hIS : nIS = rS * nBS := (div_mul_cancel₀ nIS hnBS.ne').symm
  have hIN : nIN = rN * nBN := (div_mul_cancel₀ nIN hnBN.ne').symm
  let denom : ℝ := nBS * (r - rS) + nBN * (rN - r)
  have hdenom : 0 < denom := by
    rcases eq_or_lt_of_le hr1 with h | h
    · have hlt2 : 0 < rN - r := sub_pos.mpr (h ▸ hlt)
      dsimp [denom]; nlinarith
    · have h0 : 0 ≤ rN - r := sub_nonneg.mpr hr2
      dsimp [denom]; nlinarith
  let χ₀ : ℝ := nBS * (r - rS) / denom
  refine ⟨χ₀, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact div_nonneg (mul_nonneg hnBS.le (sub_nonneg.mpr hr1)) hdenom.le
  · rw [div_le_one hdenom]
    dsimp [denom]
    linarith [mul_nonneg hnBN.le (sub_nonneg.mpr hr2)]
  · have hnB_pos : 0 < (1 - χ₀) * nBS + χ₀ * nBN := by
      have h1 : 0 ≤ 1 - χ₀ := sub_nonneg.mpr ((div_le_one hdenom).mpr (by dsimp [denom]; linarith [mul_nonneg hnBN.le (sub_nonneg.mpr hr2)]))
      have h2 : 0 ≤ χ₀ := div_nonneg (mul_nonneg hnBS.le (sub_nonneg.mpr hr1)) hdenom.le
      rcases eq_or_lt_of_le h2 with h | h
      · rw [← h]; simp [hnBS]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h1 hnBS.le) (mul_pos h hnBN)
    rw [div_eq_iff hnB_pos.ne', hIS, hIN]
    dsimp [χ₀]
    field_simp [hdenom.ne']
    dsimp [denom]
    ring
  · rintro χ ⟨hχ0, hχ1, heq⟩
    have hnB_pos : 0 < (1 - χ) * nBS + χ * nBN := by
      have h1 : 0 ≤ 1 - χ := sub_nonneg.mpr hχ1
      rcases eq_or_lt_of_le hχ0 with h | h
      · rw [← h]; simp [hnBS]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h1 hnBS.le) (mul_pos h hnBN)
    have hmul := (div_eq_iff hnB_pos.ne').mp heq
    rw [hIS, hIN] at hmul
    have hlin : χ * denom = nBS * (r - rS) := by
      dsimp [denom]
      linarith
    exact eq_div_of_mul_eq hdenom.ne' hlin

end MixedPhaseAndFlavorAsymmetry

section LandauTricriticalPoint

def landauPotential (V₀ a₂ a₄ a₆ Δ : ℝ) : ℝ :=
  V₀ + a₂ * Δ ^ 2 + a₄ * Δ ^ 4 + a₆ * Δ ^ 6

theorem landau_completing_square (V₀ a₂ a₄ a₆ Δ : ℝ) (ha₆ : a₆ ≠ 0) :
    landauPotential V₀ a₂ a₄ a₆ Δ - V₀ =
      a₆ * Δ ^ 2 * (Δ ^ 2 + a₄ / (2 * a₆)) ^ 2 + (a₂ - a₄ ^ 2 / (4 * a₆)) * Δ ^ 2 := by
  unfold landauPotential
  field_simp [ha₆]
  ring

theorem landau_hasDerivAt (V₀ a₂ a₄ a₆ Δ : ℝ) :
    HasDerivAt (landauPotential V₀ a₂ a₄ a₆)
      (2 * Δ * (a₂ + 2 * a₄ * Δ ^ 2 + 3 * a₆ * Δ ^ 4)) Δ := by
  have h2 := (hasDerivAt_pow 2 Δ).const_mul a₂
  have h4 := (hasDerivAt_pow 4 Δ).const_mul a₄
  have h6 := (hasDerivAt_pow 6 Δ).const_mul a₆
  have h := (((h2.const_add V₀).add h4).add h6)
  convert h using 1
  · funext x
    dsimp only [landauPotential, Pi.add_apply, Pi.mul_apply]
  · simp; ring

theorem landau_first_order_coexistence {V₀ a₂ a₄ a₆ Δ : ℝ}
    (ha₆ : 0 < a₆) (hΔ : Δ ≠ 0) :
    (landauPotential V₀ a₂ a₄ a₆ Δ = V₀ ∧
        2 * Δ * (a₂ + 2 * a₄ * Δ ^ 2 + 3 * a₆ * Δ ^ 4) = 0) ↔
      (a₂ = a₄ ^ 2 / (4 * a₆) ∧ Δ ^ 2 = -a₄ / (2 * a₆)) := by
  constructor
  · rintro ⟨hV, hd⟩
    have hd' : a₂ + 2 * a₄ * Δ ^ 2 + 3 * a₆ * Δ ^ 4 = 0 := by
      have hmul : (2 * Δ) * (a₂ + 2 * a₄ * Δ ^ 2 + 3 * a₆ * Δ ^ 4) = 0 := hd
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hΔ)
    have hV' : a₂ + a₄ * Δ ^ 2 + a₆ * Δ ^ 4 = 0 := by
      have hsub : Δ ^ 2 * (a₂ + a₄ * Δ ^ 2 + a₆ * Δ ^ 4) = 0 := by
        have hdiff : landauPotential V₀ a₂ a₄ a₆ Δ - V₀ = 0 := sub_eq_zero.mpr hV
        unfold landauPotential at hdiff
        linarith
      exact (mul_eq_zero.mp hsub).resolve_left (pow_ne_zero 2 hΔ)
    have hΔ2 : Δ ^ 2 = -a₄ / (2 * a₆) := by
      have hsub : a₄ * Δ ^ 2 + 2 * a₆ * Δ ^ 4 = 0 := by linarith
      have hfac : Δ ^ 2 * (a₄ + 2 * a₆ * Δ ^ 2) = 0 := by linarith
      have hlin : a₄ + 2 * a₆ * Δ ^ 2 = 0 := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hΔ)
      linarith [eq_div_of_mul_eq (show 2 * a₆ ≠ 0 by positivity) (by linarith : Δ ^ 2 * (2 * a₆) = -a₄)]
    have hΔ4 : Δ ^ 4 = (-a₄ / (2 * a₆)) ^ 2 := by
      rw [show Δ ^ 4 = (Δ ^ 2) ^ 2 by ring, hΔ2]
    have ha₂ : a₂ = a₄ ^ 2 / (4 * a₆) := by
      rw [hΔ2, hΔ4] at hV'
      field_simp [ha₆.ne'] at hV' ⊢
      linarith
    exact ⟨ha₂, hΔ2⟩
  · rintro ⟨ha₂, hΔ2⟩
    have hΔ4 : Δ ^ 4 = (-a₄ / (2 * a₆)) ^ 2 := by
      rw [show Δ ^ 4 = (Δ ^ 2) ^ 2 by ring, hΔ2]
    constructor
    · rw [← sub_eq_zero, landau_completing_square V₀ a₂ a₄ a₆ Δ ha₆.ne', ha₂, hΔ2]
      field_simp [ha₆.ne']
      ring
    · rw [ha₂, show Δ ^ 4 = (Δ ^ 2) ^ 2 by ring, hΔ2]
      field_simp [ha₆.ne']
      ring

theorem landau_first_order_gap_exists {V₀ a₄ a₆ : ℝ} (ha₄ : a₄ < 0) (ha₆ : 0 < a₆) :
    ∃ Δ : ℝ, Δ ≠ 0 ∧
      landauPotential V₀ (a₄ ^ 2 / (4 * a₆)) a₄ a₆ Δ = V₀ ∧
      2 * Δ * ((a₄ ^ 2 / (4 * a₆)) + 2 * a₄ * Δ ^ 2 + 3 * a₆ * Δ ^ 4) = 0 := by
  have hpos : 0 < -a₄ / (2 * a₆) := div_pos (neg_pos.mpr ha₄) (by positivity)
  let Δ : ℝ := Real.sqrt (-a₄ / (2 * a₆))
  have hΔ : Δ ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hΔ2 : Δ ^ 2 = -a₄ / (2 * a₆) := Real.sq_sqrt hpos.le
  refine ⟨Δ, hΔ, ?_⟩
  exact (landau_first_order_coexistence ha₆ hΔ).mpr ⟨rfl, hΔ2⟩

theorem landau_second_order_symmetric {V₀ a₂ a₄ a₆ Δ : ℝ}
    (ha₂ : 0 ≤ a₂) (ha₄ : 0 ≤ a₄) (ha₆ : 0 < a₆) :
    V₀ ≤ landauPotential V₀ a₂ a₄ a₆ Δ := by
  unfold landauPotential
  have h1 : 0 ≤ a₂ * Δ ^ 2 := mul_nonneg ha₂ (sq_nonneg Δ)
  have h2 : 0 ≤ a₄ * Δ ^ 4 := mul_nonneg ha₄ (by positivity)
  have h3 : 0 ≤ a₆ * Δ ^ 6 := mul_nonneg ha₆.le (by positivity)
  linarith

theorem landau_tricritical_point {V₀ a₆ : ℝ} (ha₆ : 0 < a₆) (Δ : ℝ) :
    V₀ ≤ landauPotential V₀ 0 0 a₆ Δ ∧
      (landauPotential V₀ 0 0 a₆ Δ = V₀ ↔ Δ = 0) := by
  unfold landauPotential
  have h6 : 0 ≤ a₆ * Δ ^ 6 := mul_nonneg ha₆.le (by positivity)
  constructor
  · linarith
  · constructor
    · intro heq
      have h0 : a₆ * Δ ^ 6 = 0 := by linarith
      have hpow : Δ ^ 6 = 0 := (mul_eq_zero.mp h0).resolve_left ha₆.ne'
      exact (pow_eq_zero_iff (by norm_num : 6 ≠ 0)).mp hpow
    · intro hΔ
      subst hΔ
      simp

theorem landau_tricritical_jump_vanishes (a₆ : ℝ) :
    Filter.Tendsto (fun a₄ => Real.sqrt (-a₄ / (2 * a₆)))
      (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
  have hlin : Filter.Tendsto (fun a₄ : ℝ => -a₄ / (2 * a₆)) (nhds 0) (nhds 0) := by
    have h := (Filter.tendsto_id : Filter.Tendsto (fun a₄ : ℝ => a₄) (nhds 0) (nhds 0)).neg.div_const
      (2 * a₆)
    simpa using h
  have hsqrt : Filter.Tendsto (fun a₄ : ℝ => Real.sqrt (-a₄ / (2 * a₆))) (nhds 0) (nhds 0) := by
    simpa [Real.sqrt_zero] using hlin.sqrt
  exact hsqrt.mono_left nhdsWithin_le_nhds

end LandauTricriticalPoint

section NJLGluonMeissnerBridge

def su3 : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℂ) where
  carrier := {A | Aᴴ = -A ∧ A.trace = 0}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_add, hA.1, hB.1, neg_add]
    · rw [Matrix.trace_add, hA.2, hB.2, add_zero]
  smul_mem' r A hA := by
    refine ⟨?_, ?_⟩
    · rw [smul_real_conjTranspose, hA.1, smul_neg]
    · rw [Matrix.trace_smul, hA.2, smul_zero]

def su2InSu3 : Submodule ℝ su3 where
  carrier := {A | A.1 0 2 = 0 ∧ A.1 1 2 = 0 ∧ A.1 2 2 = 0}
  zero_mem' := by simp
  add_mem' {A B} hA hB := ⟨by simp [hA.1, hB.1], by simp [hA.2.1, hB.2.1], by simp [hA.2.2, hB.2.2]⟩
  smul_mem' r A hA := ⟨by simp [hA.1], by simp [hA.2.1], by simp [hA.2.2]⟩

def brokenFiveInSu3 : Submodule ℝ su3 where
  carrier := {A | A.1 0 1 = 0 ∧ A.1 1 0 = 0 ∧ A.1 0 0 = A.1 1 1}
  zero_mem' := by simp
  add_mem' {A B} hA hB := ⟨by simp [hA.1, hB.1], by simp [hA.2.1, hB.2.1], by
    change A.1 0 0 + B.1 0 0 = A.1 1 1 + B.1 1 1; rw [hA.2.2, hB.2.2]⟩
  smul_mem' r A hA := ⟨by simp [hA.1], by simp [hA.2.1], by
    change (r : ℂ) * A.1 0 0 = (r : ℂ) * A.1 1 1; rw [hA.2.2]⟩

def njlCooperMeissnerVec (G2 Δ₀ : ℝ) (A : su3) : Fin 3 → ℂ :=
  A.1 *ᵥ ((cooperCondensate G2 Δ₀ : ℂ) • color3Preferred)

def njlCooperMeissnerMassSq (G2 Δ₀ : ℝ) (A : su3) : ℝ :=
  ∑ i : Fin 3, Complex.normSq (njlCooperMeissnerVec G2 Δ₀ A i)

theorem njl_normal_phase_zero_meissner_mass {G2 : ℝ} (A : su3) :
    njlCooperMeissnerMassSq G2 0 A = 0 := by
  simp [njlCooperMeissnerMassSq, njlCooperMeissnerVec, cooperCondensate]

theorem njl_2sc_unbroken_su2_massless {G2 : ℝ} (Δ₀ : ℝ) {A : su3}
    (hA : A ∈ su2InSu3) :
    njlCooperMeissnerMassSq G2 Δ₀ A = 0 := by
  have hvec : njlCooperMeissnerVec G2 Δ₀ A = 0 := by
    ext i
    fin_cases i <;>
      simp [njlCooperMeissnerVec, color3Preferred, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, hA.1, hA.2.1, hA.2.2]
  simp [njlCooperMeissnerMassSq, hvec]

theorem njl_2sc_broken_five_massive {G2 : ℝ} (hG2 : G2 ≠ 0) {Δ₀ : ℝ} (hΔ : Δ₀ ≠ 0)
    {A : su3} (hA : A ∈ brokenFiveInSu3) (hAne : A ≠ 0) :
    0 < njlCooperMeissnerMassSq G2 Δ₀ A := by
  have hcond : (cooperCondensate G2 Δ₀ : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    unfold cooperCondensate
    exact div_ne_zero hΔ (mul_ne_zero (by norm_num) hG2)
  have hsu2_iff : njlCooperMeissnerVec G2 Δ₀ A = 0 ↔ A ∈ su2InSu3 := by
    constructor
    · intro h0
      have hi := fun i => congrFun h0 i
      have h02 : A.1 0 2 * (cooperCondensate G2 Δ₀ : ℂ) = 0 := by
        simpa [njlCooperMeissnerVec, color3Preferred, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three] using hi 0
      have h12 : A.1 1 2 * (cooperCondensate G2 Δ₀ : ℂ) = 0 := by
        simpa [njlCooperMeissnerVec, color3Preferred, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three] using hi 1
      have h22 : A.1 2 2 * (cooperCondensate G2 Δ₀ : ℂ) = 0 := by
        simpa [njlCooperMeissnerVec, color3Preferred, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three] using hi 2
      exact ⟨(mul_eq_zero.mp h02).resolve_right hcond,
        (mul_eq_zero.mp h12).resolve_right hcond,
        (mul_eq_zero.mp h22).resolve_right hcond⟩
    · intro hmem
      ext i
      fin_cases i <;>
        simp [njlCooperMeissnerVec, color3Preferred, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, hmem.1, hmem.2.1, hmem.2.2]
  have hnot : A ∉ su2InSu3 := by
    intro hsu2
    apply hAne
    have hA20 : A.1 2 0 = 0 := by
      have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 2) A.2.1
      simp [Matrix.conjTranspose_apply, hsu2.1] at h
      exact h
    have hA21 : A.1 2 1 = 0 := by
      have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 1 2) A.2.1
      simp [Matrix.conjTranspose_apply, hsu2.2.1] at h
      exact h
    have h00 : A.1 0 0 = 0 := by
      have htr := A.2.2
      rw [Matrix.trace_fin_three] at htr
      rw [hsu2.2.2, add_zero, ← hA.2.2] at htr
      linear_combination (1 / 2 : ℂ) * htr
    have h11 : A.1 1 1 = 0 := by rw [← hA.2.2, h00]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h00, h11, hsu2.1, hsu2.2.1, hsu2.2.2, hA20, hA21, hA.1, hA.2.1]
  have hne_vec : njlCooperMeissnerVec G2 Δ₀ A ≠ 0 := fun h0 => hnot (hsu2_iff.mp h0)
  have hne_zero_mass : njlCooperMeissnerMassSq G2 Δ₀ A ≠ 0 := by
    intro hm0
    apply hne_vec
    ext i
    have hle : Complex.normSq (njlCooperMeissnerVec G2 Δ₀ A i) ≤ njlCooperMeissnerMassSq G2 Δ₀ A :=
      Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp (le_antisymm (hm0 ▸ hle) (Complex.normSq_nonneg _))
  exact lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _) hne_zero_mass.symm

end NJLGluonMeissnerBridge

end ColorSuperconductivity2SC

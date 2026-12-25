/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Convex.Bregman

/-!
# Dikin–BKM Chemical-Potential Warm-Start Monotonicity & Legendre/Bregman Duality

Formalizes:
1. Grand-canonical Fermi–Dirac mirror map `fermiOcc`, binary Fermi–Dirac entropy `fermiEntropy`,
   log-partition dual `fermiDual`, Fenchel–Young equality and gap nonnegativity on `(0, 1)`,
   Bregman–Legendre duality `bregmanDiv fermiEntropy (fermiOcc θ₁) (fermiOcc θ₂) =
   bregmanDiv fermiDual θ₂ θ₁`, and BKM/Dikin metric bounds `bkmMetric n = n(1-n) ≤ 1/4`,
   `1/n + 1/(1-n) = 1/bkmMetric n`, `8 ≤ 1/n² + 1/(1-n)²`.
2. Algebraic SVD-free Nesterov–Nemirovskii mirror map `algMirror θ = ½ (1 + θ / (2 + √(4 + θ²)))`,
   strict range `(0, 1)`, strict monotonicity, and exact inverse `(1 - n)⁻¹ - n⁻¹ = θ`.
3. Two-species `(μ_p, μ_n)` grand-canonical model and noncommutative block-matrix operator
   `H_eff(μ_p, μ_n) = H₀ - μ_p P_p - μ_n P_n` on `Matrix (Fin (n_p + n_n)) (Fin (n_p + n_n)) ℝ`,
   with an explicit Trap T16 non-commutativity witness `[P_p, V_pn] ≠ 0`, species-decoupled
   monotonicity `totalP_strictMono_muP`, dual Bregman quadratic bound `(n_p Δμ_p² + n_n Δμ_n²)/(8T²)`,
   and strict warm-start vs cold-start Bregman divergence improvement.
-/

noncomputable section

namespace InfoGeometry.Nuclear.DikinBKMChemicalPotentialWarmStart

open scoped BigOperators Matrix

/-! ### 1. Grand-Canonical Fermi–Dirac Mirror Map & Legendre–Bregman Duality -/

/-- Fermi–Dirac occupation function `n(θ) = (1 + exp(-θ))⁻¹`. -/
def fermiOcc (θ : ℝ) : ℝ :=
  (1 + Real.exp (-θ))⁻¹

/-- Binary Fermi–Dirac negative entropy `Φ(n) = n log n + (1 - n) log(1 - n)`. -/
def fermiEntropy (n : ℝ) : ℝ :=
  n * Real.log n + (1 - n) * Real.log (1 - n)

/-- Grand-canonical log-partition dual potential `Ω(θ) = log(1 + exp θ)`. -/
def fermiDual (θ : ℝ) : ℝ :=
  Real.log (1 + Real.exp θ)

/-- Bogoliubov–Kubo–Mori (BKM) / Fisher variance `n (1 - n)` on `(0, 1)`. -/
def bkmMetric (n : ℝ) : ℝ :=
  n * (1 - n)

theorem fermiOcc_pos (θ : ℝ) : 0 < fermiOcc θ := by
  unfold fermiOcc
  positivity

theorem fermiOcc_lt_one (θ : ℝ) : fermiOcc θ < 1 := by
  unfold fermiOcc
  rw [inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos (-θ)]

theorem one_sub_fermiOcc_pos (θ : ℝ) : 0 < 1 - fermiOcc θ :=
  sub_pos.mpr (fermiOcc_lt_one θ)

theorem fermiOcc_eq_exp_div (θ : ℝ) :
    fermiOcc θ = Real.exp θ / (1 + Real.exp θ) := by
  unfold fermiOcc
  rw [Real.exp_neg]
  have hexp : Real.exp θ ≠ 0 := Real.exp_ne_zero θ
  have h1 : 1 + Real.exp θ ≠ 0 := by positivity
  field_simp
  ring

theorem one_sub_fermiOcc_eq_inv (θ : ℝ) :
    1 - fermiOcc θ = (1 + Real.exp θ)⁻¹ := by
  rw [fermiOcc_eq_exp_div]
  have h1 : 1 + Real.exp θ ≠ 0 := by positivity
  field_simp
  ring

theorem fermiOcc_strictMono : StrictMono fermiOcc := by
  intro θ₁ θ₂ hlt
  unfold fermiOcc
  have hlt' : -θ₂ < -θ₁ := neg_lt_neg hlt
  have hexp : Real.exp (-θ₂) < Real.exp (-θ₁) := Real.exp_lt_exp.mpr hlt'
  have hden1 : 0 < 1 + Real.exp (-θ₂) := by positivity
  have hden2 : 1 + Real.exp (-θ₂) < 1 + Real.exp (-θ₁) := by linarith
  exact (inv_lt_inv₀ (by positivity) hden1).mpr hden2

theorem log_fermiOcc_ratio (θ : ℝ) :
    Real.log (fermiOcc θ / (1 - fermiOcc θ)) = θ := by
  rw [one_sub_fermiOcc_eq_inv, fermiOcc_eq_exp_div]
  have h1 : 1 + Real.exp θ ≠ 0 := by positivity
  have hratio : Real.exp θ / (1 + Real.exp θ) / (1 + Real.exp θ)⁻¹ = Real.exp θ := by
    field_simp
  rw [hratio, Real.log_exp]

theorem fenchelYoung_fermi (θ : ℝ) :
    fermiEntropy (fermiOcc θ) + fermiDual θ = θ * fermiOcc θ := by
  unfold fermiEntropy fermiDual
  have hp_pos : 0 < fermiOcc θ := fermiOcc_pos θ
  have h1p : 1 - fermiOcc θ = (1 + Real.exp θ)⁻¹ := one_sub_fermiOcc_eq_inv θ
  have hlog_1p : Real.log (1 - fermiOcc θ) = -Real.log (1 + Real.exp θ) := by
    rw [h1p, Real.log_inv]
  have hlog_p : Real.log (fermiOcc θ) = θ - Real.log (1 + Real.exp θ) := by
    have hr := log_fermiOcc_ratio θ
    rw [Real.log_div hp_pos.ne' (one_sub_fermiOcc_pos θ).ne', hlog_1p] at hr
    linarith
  rw [hlog_p, hlog_1p]
  ring

theorem fenchelGap_fermi_nonneg {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) (θ : ℝ) :
    0 ≤ fermiEntropy n + fermiDual θ - θ * n := by
  set p := fermiOcc θ
  have hp0 : 0 < p := fermiOcc_pos θ
  have hp1 : 0 < 1 - p := one_sub_fermiOcc_pos θ
  have h1n0 : 0 < 1 - n := sub_pos.mpr hn1
  have h1p : 1 - p = (1 + Real.exp θ)⁻¹ := one_sub_fermiOcc_eq_inv θ
  have hdual : fermiDual θ = -Real.log (1 - p) := by
    unfold fermiDual
    rw [h1p, Real.log_inv, neg_neg]
  have htheta : θ = Real.log p - Real.log (1 - p) := by
    have hr := log_fermiOcc_ratio θ
    change Real.log (p / (1 - p)) = θ at hr
    rw [Real.log_div hp0.ne' hp1.ne'] at hr
    exact hr.symm
  have h1 : Real.log (p / n) ≤ p / n - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hp0 hn0)
  have h2 : Real.log ((1 - p) / (1 - n)) ≤ (1 - p) / (1 - n) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hp1 h1n0)
  have hn_log : n * Real.log (p / n) ≤ p - n := by
    have := mul_le_mul_of_nonneg_left h1 hn0.le
    rwa [mul_sub, mul_div_cancel₀ _ hn0.ne', mul_one] at this
  have h1n_log : (1 - n) * Real.log ((1 - p) / (1 - n)) ≤ (1 - p) - (1 - n) := by
    have := mul_le_mul_of_nonneg_left h2 h1n0.le
    rwa [mul_sub, mul_div_cancel₀ _ h1n0.ne', mul_one] at this
  have hsum : n * (Real.log p - Real.log n) + (1 - n) * (Real.log (1 - p) - Real.log (1 - n)) ≤ 0 := by
    rw [← Real.log_div hp0.ne' hn0.ne', ← Real.log_div hp1.ne' h1n0.ne']
    linarith
  unfold fermiEntropy
  rw [hdual, htheta]
  linarith

theorem hasDerivAt_fermiEntropy {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    HasDerivAt fermiEntropy (Real.log (n / (1 - n))) n := by
  have h1n0 : 0 < 1 - n := sub_pos.mpr hn1
  have h_id : HasDerivAt (fun x : ℝ => x) 1 n := hasDerivAt_id n
  have h_log : HasDerivAt Real.log n⁻¹ n := Real.hasDerivAt_log hn0.ne'
  have h_term1 : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log n + n * n⁻¹) n :=
    h_id.mul h_log
  have h_sub : HasDerivAt (fun x : ℝ => 1 - x) (-1) n := by
    simpa using h_id.const_sub (1 : ℝ)
  have h_log_sub : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - n)⁻¹ * (-1)) n :=
    (Real.hasDerivAt_log h1n0.ne').comp n h_sub
  have h_term2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x))
      ((-1) * Real.log (1 - n) + (1 - n) * ((1 - n)⁻¹ * (-1))) n :=
    h_sub.mul h_log_sub
  have h_sum : HasDerivAt fermiEntropy
      ((1 * Real.log n + n * n⁻¹) + ((-1) * Real.log (1 - n) + (1 - n) * ((1 - n)⁻¹ * (-1)))) n :=
    h_term1.add h_term2
  have hsimp :
      (1 * Real.log n + n * n⁻¹) + ((-1) * Real.log (1 - n) + (1 - n) * ((1 - n)⁻¹ * (-1))) =
      Real.log (n / (1 - n)) := by
    rw [mul_inv_cancel₀ hn0.ne', mul_neg, mul_one, mul_neg, mul_inv_cancel₀ h1n0.ne',
      Real.log_div hn0.ne' h1n0.ne']
    ring
  rw [hsimp] at h_sum
  exact h_sum

theorem deriv_fermiEntropy {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    deriv fermiEntropy n = Real.log (n / (1 - n)) :=
  (hasDerivAt_fermiEntropy hn0 hn1).deriv

theorem hasDerivAt_fermiDual (θ : ℝ) :
    HasDerivAt fermiDual (fermiOcc θ) θ := by
  have hexp : HasDerivAt (fun t : ℝ => 1 + Real.exp t) (Real.exp θ) θ := by
    simpa using (Real.hasDerivAt_exp θ).const_add (1 : ℝ)
  have hpos : 1 + Real.exp θ ≠ 0 := by positivity
  have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + Real.exp t))
      (Real.exp θ / (1 + Real.exp θ)) θ :=
    hexp.log hpos
  rwa [← fermiOcc_eq_exp_div] at hlog

theorem deriv_fermiDual (θ : ℝ) :
    deriv fermiDual θ = fermiOcc θ :=
  (hasDerivAt_fermiDual θ).deriv

theorem hasDerivAt_fermiOcc (θ : ℝ) :
    HasDerivAt fermiOcc (bkmMetric (fermiOcc θ)) θ := by
  have hexp : HasDerivAt (fun t : ℝ => 1 + Real.exp (-t)) (-Real.exp (-θ)) θ := by
    have hneg : HasDerivAt (fun t : ℝ => -t) (-1) θ := (hasDerivAt_id θ).neg
    have hcomp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-θ) * (-1)) θ :=
      (Real.hasDerivAt_exp (-θ)).comp θ hneg
    simpa [mul_neg] using hcomp.const_add (1 : ℝ)
  have hpos : 1 + Real.exp (-θ) ≠ 0 := by positivity
  have hinv := hexp.inv hpos
  have heq : -(-Real.exp (-θ)) / (1 + Real.exp (-θ)) ^ 2 = bkmMetric (fermiOcc θ) := by
    unfold bkmMetric fermiOcc
    field_simp
    ring
  rw [heq] at hinv
  exact hinv

/-- Bregman–Legendre duality: primal entropy Bregman divergence equals swapped dual Bregman divergence. -/
theorem bregmanDiv_fermi_duality (θ₁ θ₂ : ℝ) :
    InfoGeometry.bregmanDiv fermiEntropy (fermiOcc θ₁) (fermiOcc θ₂) =
      InfoGeometry.bregmanDiv fermiDual θ₂ θ₁ := by
  unfold InfoGeometry.bregmanDiv
  rw [deriv_fermiEntropy (fermiOcc_pos θ₂) (fermiOcc_lt_one θ₂), log_fermiOcc_ratio,
    deriv_fermiDual]
  have hfy1 : fermiEntropy (fermiOcc θ₁) = θ₁ * fermiOcc θ₁ - fermiDual θ₁ := by
    linarith [fenchelYoung_fermi θ₁]
  have hfy2 : fermiEntropy (fermiOcc θ₂) = θ₂ * fermiOcc θ₂ - fermiDual θ₂ := by
    linarith [fenchelYoung_fermi θ₂]
  rw [hfy1, hfy2]
  ring

theorem bkmMetric_pos {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) : 0 < bkmMetric n := by
  unfold bkmMetric
  have h1n : 0 < 1 - n := sub_pos.mpr hn1
  exact mul_pos hn0 h1n

theorem bkmMetric_le_quarter (n : ℝ) : bkmMetric n ≤ 1 / 4 := by
  unfold bkmMetric
  nlinarith [sq_nonneg (n - 1 / 2)]

theorem dikin_inv_sum_eq_inv_bkm {n : ℝ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) :
    1 / n + 1 / (1 - n) = (bkmMetric n)⁻¹ := by
  unfold bkmMetric
  have h1n : 1 - n ≠ 0 := sub_ne_zero.mpr hn1.symm
  field_simp [hn0, h1n]
  ring

theorem dikin_hessian_lower_bound {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    8 ≤ 1 / n ^ 2 + 1 / (1 - n) ^ 2 := by
  have hm_pos : 0 < bkmMetric n := bkmMetric_pos hn0 hn1
  have hm_le : bkmMetric n ≤ 1 / 4 := bkmMetric_le_quarter n
  have h1n : 1 - n ≠ 0 := (sub_pos.mpr hn1).ne'
  have hid : 1 / n ^ 2 + 1 / (1 - n) ^ 2 = (bkmMetric n)⁻¹ ^ 2 - 2 * (bkmMetric n)⁻¹ := by
    unfold bkmMetric
    field_simp
    ring
  have hinv_ge : 4 ≤ (bkmMetric n)⁻¹ := by
    have h4 : (1 / 4 : ℝ)⁻¹ ≤ (bkmMetric n)⁻¹ := (inv_le_inv₀ (by norm_num) hm_pos).mpr hm_le
    norm_num at h4
    exact h4
  rw [hid]
  nlinarith

/-! ### 2. Algebraic SVD-Free Nesterov–Nemirovskii Mirror Map -/

/-- Algebraic mirror map `R(θ) = ½ (1 + θ / (2 + √(4 + θ²)))` used in `dikin_pdhg_constrained_pes_gb10.jl`. -/
def algMirror (θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + θ / (2 + Real.sqrt (4 + θ ^ 2)))

private theorem abs_lt_two_add_sqrt (θ : ℝ) : |θ| < 2 + Real.sqrt (4 + θ ^ 2) := by
  have hs : Real.sqrt (θ ^ 2) < Real.sqrt (4 + θ ^ 2) := by
    apply Real.sqrt_lt_sqrt (sq_nonneg θ)
    linarith
  rw [Real.sqrt_sq_eq_abs] at hs
  linarith

theorem algMirror_pos (θ : ℝ) : 0 < algMirror θ := by
  unfold algMirror
  have hden : 0 < 2 + Real.sqrt (4 + θ ^ 2) := by positivity
  have habs : |θ| < 2 + Real.sqrt (4 + θ ^ 2) := abs_lt_two_add_sqrt θ
  have hneg : -(2 + Real.sqrt (4 + θ ^ 2)) < θ := neg_lt_of_abs_lt habs
  have hfrac : -1 < θ / (2 + Real.sqrt (4 + θ ^ 2)) := by
    rw [lt_div_iff₀ hden]
    linarith
  linarith

theorem algMirror_lt_one (θ : ℝ) : algMirror θ < 1 := by
  unfold algMirror
  have hden : 0 < 2 + Real.sqrt (4 + θ ^ 2) := by positivity
  have habs : |θ| < 2 + Real.sqrt (4 + θ ^ 2) := abs_lt_two_add_sqrt θ
  have hpos : θ < 2 + Real.sqrt (4 + θ ^ 2) := lt_of_abs_lt habs
  have hfrac : θ / (2 + Real.sqrt (4 + θ ^ 2)) < 1 := by
    rw [div_lt_one hden]
    exact hpos
  linarith

theorem algMirror_inv_diff (θ : ℝ) :
    (1 - algMirror θ)⁻¹ - (algMirror θ)⁻¹ = θ := by
  set s := Real.sqrt (4 + θ ^ 2)
  have hs2 : s ^ 2 = 4 + θ ^ 2 := Real.sq_sqrt (by positivity)
  set u := 2 + s
  have hu_pos : 0 < u := by positivity
  have hu_sq : u ^ 2 - θ ^ 2 = 4 * u := by
    dsimp [u]
    nlinarith [hs2]
  have habs : |θ| < u := abs_lt_two_add_sqrt θ
  have hum : u - θ ≠ 0 := sub_ne_zero.mpr (lt_of_abs_lt habs).ne'
  have hup : u + θ ≠ 0 := by linarith [neg_lt_of_abs_lt habs]
  have h1 : algMirror θ = (u + θ) / (2 * u) := by
    unfold algMirror
    change (1 / 2 : ℝ) * (1 + θ / u) = (u + θ) / (2 * u)
    field_simp
  have h2 : 1 - algMirror θ = (u - θ) / (2 * u) := by
    rw [h1]
    field_simp
    ring
  rw [h2, h1]
  field_simp
  linear_combination -θ * hu_sq

theorem algMirror_strictMono : StrictMono algMirror := by
  intro θ₁ θ₂ hlt
  by_contra hle
  push Not at hle
  set x₁ := algMirror θ₁
  set x₂ := algMirror θ₂
  have hx1_pos : 0 < x₁ := algMirror_pos θ₁
  have hx2_pos : 0 < x₂ := algMirror_pos θ₂
  have hx1_lt : x₁ < 1 := algMirror_lt_one θ₁
  have hx2_lt : x₂ < 1 := algMirror_lt_one θ₂
  have h1x1_pos : 0 < 1 - x₁ := sub_pos.mpr hx1_lt
  have h1x2_pos : 0 < 1 - x₂ := sub_pos.mpr hx2_lt
  have ha : (1 - x₂)⁻¹ ≤ (1 - x₁)⁻¹ :=
    (inv_le_inv₀ h1x2_pos h1x1_pos).mpr (by linarith)
  have hb : x₁⁻¹ ≤ x₂⁻¹ := (inv_le_inv₀ hx1_pos hx2_pos).mpr hle
  have hdiff : (1 - x₂)⁻¹ - x₂⁻¹ ≤ (1 - x₁)⁻¹ - x₁⁻¹ := by linarith
  rw [algMirror_inv_diff θ₂, algMirror_inv_diff θ₁] at hdiff
  linarith

/-! ### 3. Two-Species `(μ_p, μ_n)` Monotonicity, Block-Matrix Carrier, & Warm-Start Contraction -/

section BlockMatrixGrandCanonical

/-- Proton-block orthogonal projector `P_p` on `Fin (n_p + n_n)`. -/
def projP (n_p n_n : ℕ) : Matrix (Fin (n_p + n_n)) (Fin (n_p + n_n)) ℝ :=
  Matrix.diagonal (fun i => if i.val < n_p then 1 else 0)

/-- Neutron-block orthogonal projector `P_n` on `Fin (n_p + n_n)`. -/
def projN (n_p n_n : ℕ) : Matrix (Fin (n_p + n_n)) (Fin (n_p + n_n)) ℝ :=
  Matrix.diagonal (fun i => if n_p ≤ i.val then 1 else 0)

/-- Two-species grand-canonical Hamiltonian `H_eff(μ_p, μ_n) = H₀ - μ_p P_p - μ_n P_n`. -/
def grandCanonicalMat {n_p n_n : ℕ}
    (H₀ : Matrix (Fin (n_p + n_n)) (Fin (n_p + n_n)) ℝ) (μ_p μ_n : ℝ) :
    Matrix (Fin (n_p + n_n)) (Fin (n_p + n_n)) ℝ :=
  H₀ - μ_p • projP n_p n_n - μ_n • projN n_p n_n

theorem projP_sq (n_p n_n : ℕ) :
    projP n_p n_n * projP n_p n_n = projP n_p n_n := by
  unfold projP
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> ring

theorem projN_sq (n_p n_n : ℕ) :
    projN n_p n_n * projN n_p n_n = projN n_p n_n := by
  unfold projN
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> ring

theorem projP_mul_projN (n_p n_n : ℕ) :
    projP n_p n_n * projN n_p n_n = 0 := by
  unfold projP projN
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases h : i.val < n_p
    · simp [show ¬(n_p ≤ i.val) by omega]
    · simp [h]
  · simp [hij]

theorem projN_mul_projP (n_p n_n : ℕ) :
    projN n_p n_n * projP n_p n_n = 0 := by
  unfold projP projN
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases h : i.val < n_p
    · simp [show ¬(n_p ≤ i.val) by omega]
    · simp [h]
  · simp [hij]

theorem projP_add_projN (n_p n_n : ℕ) :
    projP n_p n_n + projN n_p n_n = 1 := by
  unfold projP projN
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases h : i.val < n_p
    · simp [h, show ¬(n_p ≤ i.val) by omega]
    · simp [h, show n_p ≤ i.val by omega]
  · simp [hij]

/-- Off-diagonal proton–neutron residual coupling `V_pn` on `Fin (n_p + n_n)`. -/
def couplingVpn (n_p n_n : ℕ) (hp : 0 < n_p) (hn : 0 < n_n) :
    Matrix (Fin (n_p + n_n)) (Fin (n_p + n_n)) ℝ :=
  Matrix.single ⟨0, by omega⟩ ⟨n_p, by omega⟩ (1 : ℝ)

/-- **Trap T16 Non-Commutativity Witness**: proton–neutron residual coupling `V_pn` does NOT
commute with the species projector `P_p` on `Matrix (Fin (n_p + n_n)) (Fin (n_p + n_n)) ℝ`,
preventing species decoupling unless `[H₀, P_p] = 0`. -/
theorem species_coupling_noncomm_witness {n_p n_n : ℕ} (hp : 0 < n_p) (hn : 0 < n_n) :
    let Pp : Matrix (Fin (n_p + n_n)) (Fin (n_p + n_n)) ℝ := projP n_p n_n
    let Vpn : Matrix (Fin (n_p + n_n)) (Fin (n_p + n_n)) ℝ := couplingVpn n_p n_n hp hn
    Pp * Vpn ≠ Vpn * Pp := by
  intro Pp Vpn h
  let i0 : Fin (n_p + n_n) := ⟨0, by omega⟩
  let j0 : Fin (n_p + n_n) := ⟨n_p, by omega⟩
  have h1 : (Pp * Vpn) i0 j0 = 1 := by
    simp [Pp, Vpn, projP, couplingVpn, i0, j0, Matrix.diagonal_mul, Matrix.single, hp]
  have h2 : (Vpn * Pp) i0 j0 = 0 := by
    simp [Pp, Vpn, projP, couplingVpn, i0, j0, Matrix.mul_diagonal, Matrix.single]
  have hij := congrArg (fun M : Matrix (Fin (n_p + n_n)) (Fin (n_p + n_n)) ℝ => M i0 j0) h
  rw [h1, h2] at hij
  norm_num at hij

/-- Total proton occupation number `N_p(μ_p) = ∑_i n((μ_p - ε_{p,i})/T)`. -/
def totalP {n_p : ℕ} (ε_p : Fin n_p → ℝ) (T μ_p : ℝ) : ℝ :=
  ∑ i : Fin n_p, fermiOcc ((μ_p - ε_p i) / T)

/-- Total neutron occupation number `N_n(μ_n) = ∑_j n((μ_n - ε_{n,j})/T)`. -/
def totalN {n_n : ℕ} (ε_n : Fin n_n → ℝ) (T μ_n : ℝ) : ℝ :=
  ∑ j : Fin n_n, fermiOcc ((μ_n - ε_n j) / T)

/-- Species-decoupled diagonal Hamiltonian `H₀ = diag(ε_p, ε_n)`. -/
def diagSpeciesH0 {n_p n_n : ℕ} (ε_p : Fin n_p → ℝ) (ε_n : Fin n_n → ℝ) :
    Matrix (Fin (n_p + n_n)) (Fin (n_p + n_n)) ℝ :=
  Matrix.diagonal (fun k =>
    if hk : k.val < n_p then ε_p ⟨k.val, hk⟩ else ε_n ⟨k.val - n_p, by omega⟩)

/-- Species-decoupled grand-canonical Fermi–Dirac density matrix `R(μ_p, μ_n)`. -/
def densityDiagMat {n_p n_n : ℕ}
    (ε_p : Fin n_p → ℝ) (ε_n : Fin n_n → ℝ) (T μ_p μ_n : ℝ) :
    Matrix (Fin (n_p + n_n)) (Fin (n_p + n_n)) ℝ :=
  Matrix.diagonal (fun k =>
    if hk : k.val < n_p then fermiOcc ((μ_p - ε_p ⟨k.val, hk⟩) / T)
    else fermiOcc ((μ_n - ε_n ⟨k.val - n_p, by omega⟩) / T))

theorem diagSpeciesH0_comm_projP {n_p n_n : ℕ}
    (ε_p : Fin n_p → ℝ) (ε_n : Fin n_n → ℝ) :
    diagSpeciesH0 ε_p ε_n * projP n_p n_n = projP n_p n_n * diagSpeciesH0 ε_p ε_n := by
  unfold diagSpeciesH0 projP
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  ring

private theorem sum_split_fin {n_p n_n : ℕ} (f : Fin (n_p + n_n) → ℝ) :
    (∑ k : Fin (n_p + n_n), f k) =
      (∑ i : Fin n_p, f ⟨i.val, by omega⟩) + (∑ j : Fin n_n, f ⟨n_p + j.val, by omega⟩) := by
  rw [Fin.sum_univ_add]
  rfl

theorem trace_projP_mul_densityDiagMat {n_p n_n : ℕ}
    (ε_p : Fin n_p → ℝ) (ε_n : Fin n_n → ℝ) (T μ_p μ_n : ℝ) :
    Matrix.trace (projP n_p n_n * densityDiagMat ε_p ε_n T μ_p μ_n) = totalP ε_p T μ_p := by
  unfold projP densityDiagMat totalP Matrix.trace
  rw [Matrix.diagonal_mul_diagonal]
  simp only [Matrix.diag, Matrix.diagonal_apply_eq]
  rw [sum_split_fin]
  have hp :
      (∑ i : Fin n_p,
        (if (⟨i.val, by omega⟩ : Fin (n_p + n_n)).val < n_p then (1 : ℝ) else 0) *
          if hk : (⟨i.val, by omega⟩ : Fin (n_p + n_n)).val < n_p then
            fermiOcc ((μ_p - ε_p ⟨i.val, hk⟩) / T)
          else fermiOcc ((μ_n - ε_n ⟨i.val - n_p, by omega⟩) / T)) =
      ∑ i : Fin n_p, fermiOcc ((μ_p - ε_p i) / T) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.isLt]
  have hn :
      (∑ j : Fin n_n,
        (if (⟨n_p + j.val, by omega⟩ : Fin (n_p + n_n)).val < n_p then (1 : ℝ) else 0) *
          if hk : (⟨n_p + j.val, by omega⟩ : Fin (n_p + n_n)).val < n_p then
            fermiOcc ((μ_p - ε_p ⟨n_p + j.val, hk⟩) / T)
          else fermiOcc ((μ_n - ε_n ⟨n_p + j.val - n_p, by omega⟩) / T)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnot : ¬(n_p + j.val < n_p) := by omega
    simp [hnot]
  rw [hp, hn, add_zero]

theorem trace_projN_mul_densityDiagMat {n_p n_n : ℕ}
    (ε_p : Fin n_p → ℝ) (ε_n : Fin n_n → ℝ) (T μ_p μ_n : ℝ) :
    Matrix.trace (projN n_p n_n * densityDiagMat ε_p ε_n T μ_p μ_n) = totalN ε_n T μ_n := by
  unfold projN densityDiagMat totalN Matrix.trace
  rw [Matrix.diagonal_mul_diagonal]
  simp only [Matrix.diag, Matrix.diagonal_apply_eq]
  rw [sum_split_fin]
  have hp :
      (∑ i : Fin n_p,
        (if n_p ≤ (⟨i.val, by omega⟩ : Fin (n_p + n_n)).val then (1 : ℝ) else 0) *
          if hk : (⟨i.val, by omega⟩ : Fin (n_p + n_n)).val < n_p then
            fermiOcc ((μ_p - ε_p ⟨i.val, hk⟩) / T)
          else fermiOcc ((μ_n - ε_n ⟨i.val - n_p, by omega⟩) / T)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hnot : ¬(n_p ≤ i.val) := by omega
    simp [hnot]
  have hn :
      (∑ j : Fin n_n,
        (if n_p ≤ (⟨n_p + j.val, by omega⟩ : Fin (n_p + n_n)).val then (1 : ℝ) else 0) *
          if hk : (⟨n_p + j.val, by omega⟩ : Fin (n_p + n_n)).val < n_p then
            fermiOcc ((μ_p - ε_p ⟨n_p + j.val, hk⟩) / T)
          else fermiOcc ((μ_n - ε_n ⟨n_p + j.val - n_p, by omega⟩) / T)) =
      ∑ j : Fin n_n, fermiOcc ((μ_n - ε_n j) / T) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hge : n_p ≤ n_p + j.val := by omega
    have hnot : ¬(n_p + j.val < n_p) := by omega
    simp [hge, hnot]
  rw [hp, hn, zero_add]

theorem totalP_strictMono_muP {n_p : ℕ} (hp : 0 < n_p) (ε_p : Fin n_p → ℝ)
    {T : ℝ} (hT : 0 < T) :
    StrictMono (fun μ_p => totalP ε_p T μ_p) := by
  intro μ₁ μ₂ hlt
  unfold totalP
  have hne : (Finset.univ : Finset (Fin n_p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  refine Finset.sum_lt_sum_of_nonempty hne fun i _ => ?_
  apply fermiOcc_strictMono
  exact div_lt_div_of_pos_right (sub_lt_sub_right hlt (ε_p i)) hT

theorem totalN_strictMono_muN {n_n : ℕ} (hn : 0 < n_n) (ε_n : Fin n_n → ℝ)
    {T : ℝ} (hT : 0 < T) :
    StrictMono (fun μ_n => totalN ε_n T μ_n) := by
  intro μ₁ μ₂ hlt
  unfold totalN
  have hne : (Finset.univ : Finset (Fin n_n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine Finset.sum_lt_sum_of_nonempty hne fun j _ => ?_
  apply fermiOcc_strictMono
  exact div_lt_div_of_pos_right (sub_lt_sub_right hlt (ε_n j)) hT

end BlockMatrixGrandCanonical

/-! ### 4. Dual Bregman Quadratic Bound & Strict Warm-Start Contraction -/

private theorem fermiOcc_sub_le_quarter_mul {b t : ℝ} (hbt : b ≤ t) :
    fermiOcc t - fermiOcc b ≤ (1 / 4 : ℝ) * (t - b) := by
  rcases eq_or_lt_of_le hbt with rfl | hlt
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope fermiOcc (fun x => bkmMetric (fermiOcc x)) hlt
      (fun x _ => (hasDerivAt_fermiOcc x).continuousAt.continuousWithinAt)
      (fun x _ => hasDerivAt_fermiOcc x)
    have hbkm : bkmMetric (fermiOcc c) ≤ 1 / 4 := bkmMetric_le_quarter (fermiOcc c)
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hc
    nlinarith [hc, hbkm, sub_pos.mpr hlt]

private theorem quarter_mul_le_fermiOcc_sub {t b : ℝ} (htb : t ≤ b) :
    (1 / 4 : ℝ) * (t - b) ≤ fermiOcc t - fermiOcc b := by
  rcases eq_or_lt_of_le htb with rfl | hlt
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope fermiOcc (fun x => bkmMetric (fermiOcc x)) hlt
      (fun x _ => (hasDerivAt_fermiOcc x).continuousAt.continuousWithinAt)
      (fun x _ => hasDerivAt_fermiOcc x)
    have hbkm : bkmMetric (fermiOcc c) ≤ 1 / 4 := bkmMetric_le_quarter (fermiOcc c)
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hc
    nlinarith [hc, hbkm, sub_pos.mpr hlt]

/-- `1/8`-smoothness quadratic bound on the scalar Fermi–Dirac dual Bregman divergence:
`D_Ω(a, b) ≤ (1 / 8) (a - b)²`. -/
theorem dualBregmanScalar_le_one_eighth_sq (a b : ℝ) :
    InfoGeometry.bregmanDiv fermiDual a b ≤ (1 / 8 : ℝ) * (a - b) ^ 2 := by
  let g : ℝ → ℝ := fun t => (1 / 8 : ℝ) * (t - b) ^ 2 - InfoGeometry.bregmanDiv fermiDual t b
  have hg_b : g b = 0 := by simp [g, InfoGeometry.bregmanDiv_self]
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g ((1 / 4 : ℝ) * (t - b) - (fermiOcc t - fermiOcc b)) t := by
    intro t
    have hsub : HasDerivAt (fun x : ℝ => x - b) 1 t := (hasDerivAt_id t).sub_const b
    have h1 : HasDerivAt (fun x : ℝ => (1 / 8 : ℝ) * (x - b) ^ 2) ((1 / 4 : ℝ) * (t - b)) t := by
      have hsq : HasDerivAt (fun x : ℝ => (x - b) ^ 2) (2 * (t - b) ^ 1 * 1) t := hsub.pow 2
      convert hsq.const_mul (1 / 8 : ℝ) using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ => InfoGeometry.bregmanDiv fermiDual x b)
        (fermiOcc t - fermiOcc b) t := by
      have hd := hasDerivAt_fermiDual t
      have hlin : HasDerivAt (fun x : ℝ => fermiDual b + fermiOcc b * (x - b)) (fermiOcc b) t := by
        simpa using (hsub.const_mul (fermiOcc b)).const_add (fermiDual b)
      convert hd.sub hlin using 1
      ext x
      unfold InfoGeometry.bregmanDiv
      rw [deriv_fermiDual]
      simp only [Pi.sub_apply]
      ring
    convert h1.sub h2 using 1
  have hg_nonneg : 0 ≤ g a := by
    rcases le_total b a with hba | hab
    · have hmono : MonotoneOn g (Set.Ici b) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici b)
        · exact fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
        · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          rw [(hg_deriv t).deriv]
          exact sub_nonneg.mpr (fermiOcc_sub_le_quarter_mul (le_of_lt ht))
      simpa [hg_b] using hmono (le_refl b) hba hba
    · have hanti : AntitoneOn g (Set.Iic b) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic b)
        · exact fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
        · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Iic] at ht
          rw [(hg_deriv t).deriv]
          exact sub_nonpos.mpr (quarter_mul_le_fermiOcc_sub (le_of_lt ht))
      simpa [hg_b] using hanti hab (le_refl b) hab
  dsimp [g] at hg_nonneg
  linarith

/-- Total dual Bregman divergence across `(θ_p, θ_n)` for a two-species grand-canonical system. -/
def dualBregmanTwoSpecies {n_p n_n : ℕ}
    (ε_p : Fin n_p → ℝ) (ε_n : Fin n_n → ℝ) (T μ_p' μ_n' μ_p μ_n : ℝ) : ℝ :=
  (∑ i : Fin n_p,
    InfoGeometry.bregmanDiv fermiDual ((μ_p' - ε_p i) / T) ((μ_p - ε_p i) / T)) +
  (∑ j : Fin n_n,
    InfoGeometry.bregmanDiv fermiDual ((μ_n' - ε_n j) / T) ((μ_n - ε_n j) / T))

/-- Quadratic chemical-potential shift bound across `(Δμ_p, Δμ_n)`:
`D_Ω(θ', θ) ≤ (n_p Δμ_p² + n_n Δμ_n²) / (8 T²)`. -/
theorem dualBregmanTwoSpecies_le_quad {n_p n_n : ℕ}
    (ε_p : Fin n_p → ℝ) (ε_n : Fin n_n → ℝ) {T : ℝ} (hT : 0 < T)
    (μ_p' μ_n' μ_p μ_n : ℝ) :
    dualBregmanTwoSpecies ε_p ε_n T μ_p' μ_n' μ_p μ_n ≤
      ((n_p : ℝ) * (μ_p' - μ_p) ^ 2 + (n_n : ℝ) * (μ_n' - μ_n) ^ 2) / (8 * T ^ 2) := by
  unfold dualBregmanTwoSpecies
  have hp :
      (∑ i : Fin n_p,
        InfoGeometry.bregmanDiv fermiDual ((μ_p' - ε_p i) / T) ((μ_p - ε_p i) / T)) ≤
      ∑ _i : Fin n_p, (1 / 8 : ℝ) * ((μ_p' - μ_p) / T) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hdiff : (μ_p' - ε_p i) / T - (μ_p - ε_p i) / T = (μ_p' - μ_p) / T := by
      field_simp [hT.ne']
      ring
    simpa [hdiff] using
      dualBregmanScalar_le_one_eighth_sq ((μ_p' - ε_p i) / T) ((μ_p - ε_p i) / T)
  have hn :
      (∑ j : Fin n_n,
        InfoGeometry.bregmanDiv fermiDual ((μ_n' - ε_n j) / T) ((μ_n - ε_n j) / T)) ≤
      ∑ _j : Fin n_n, (1 / 8 : ℝ) * ((μ_n' - μ_n) / T) ^ 2 := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hdiff : (μ_n' - ε_n j) / T - (μ_n - ε_n j) / T = (μ_n' - μ_n) / T := by
      field_simp [hT.ne']
      ring
    simpa [hdiff] using
      dualBregmanScalar_le_one_eighth_sq ((μ_n' - ε_n j) / T) ((μ_n - ε_n j) / T)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hp hn
  have hcomb :
      (n_p : ℝ) * ((1 / 8 : ℝ) * ((μ_p' - μ_p) / T) ^ 2) +
        (n_n : ℝ) * ((1 / 8 : ℝ) * ((μ_n' - μ_n) / T) ^ 2) =
      ((n_p : ℝ) * (μ_p' - μ_p) ^ 2 + (n_n : ℝ) * (μ_n' - μ_n) ^ 2) / (8 * T ^ 2) := by
    field_simp [hT.ne']
  linarith

private theorem hasDerivAt_bregmanDiv_fermiDual_right (a t : ℝ) :
    HasDerivAt (fun x : ℝ => InfoGeometry.bregmanDiv fermiDual a x)
      (-(bkmMetric (fermiOcc t) * (a - t))) t := by
  have h_eq : (fun x : ℝ => InfoGeometry.bregmanDiv fermiDual a x) =
      (fun x : ℝ => fermiDual a - fermiDual x - fermiOcc x * (a - x)) := by
    funext x
    unfold InfoGeometry.bregmanDiv
    rw [deriv_fermiDual]
  rw [h_eq]
  have h1 : HasDerivAt (fun x : ℝ => fermiDual a - fermiDual x) (-fermiOcc t) t := by
    simpa using (hasDerivAt_fermiDual t).const_sub (fermiDual a)
  have h2 : HasDerivAt (fun x : ℝ => fermiOcc x * (a - x))
      (bkmMetric (fermiOcc t) * (a - t) + fermiOcc t * (-1)) t := by
    have hax : HasDerivAt (fun x : ℝ => a - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub a
    exact (hasDerivAt_fermiOcc t).mul hax
  convert h1.sub h2 using 1
  ring

theorem bregmanDiv_fermiDual_strictAnti_left (a : ℝ) :
    StrictAntiOn (fun x : ℝ => InfoGeometry.bregmanDiv fermiDual a x) (Set.Iic a) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic a)
  · exact fun x _ => (hasDerivAt_bregmanDiv_fermiDual_right a x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Iic] at hx
    rw [(hasDerivAt_bregmanDiv_fermiDual_right a x).deriv]
    have hbkm : 0 < bkmMetric (fermiOcc x) :=
      bkmMetric_pos (fermiOcc_pos x) (fermiOcc_lt_one x)
    have hax : 0 < a - x := sub_pos.mpr hx
    nlinarith

theorem bregmanDiv_fermiDual_strictMono_right (a : ℝ) :
    StrictMonoOn (fun x : ℝ => InfoGeometry.bregmanDiv fermiDual a x) (Set.Ici a) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici a)
  · exact fun x _ => (hasDerivAt_bregmanDiv_fermiDual_right a x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_bregmanDiv_fermiDual_right a x).deriv]
    have hbkm : 0 < bkmMetric (fermiOcc x) :=
      bkmMetric_pos (fermiOcc_pos x) (fermiOcc_lt_one x)
    have hax : a - x < 0 := sub_neg.mpr hx
    nlinarith

theorem bregmanDiv_fermiDual_lt_of_between {a w c : ℝ}
    (hbw : (c ≤ w ∧ w ≤ a) ∨ (a ≤ w ∧ w ≤ c)) (hwc : w ≠ c) :
    InfoGeometry.bregmanDiv fermiDual a w < InfoGeometry.bregmanDiv fermiDual a c := by
  rcases hbw with ⟨hcw, hwa⟩ | ⟨haw, hwc_le⟩
  · have hlt : c < w := lt_of_le_of_ne hcw hwc.symm
    exact bregmanDiv_fermiDual_strictAnti_left a (le_trans hcw hwa) hwa hlt
  · have hlt : w < c := lt_of_le_of_ne hwc_le hwc
    exact bregmanDiv_fermiDual_strictMono_right a haw (le_trans haw hwc_le) hlt

theorem bregmanDiv_fermiDual_le_of_between {a w c : ℝ}
    (hbw : (c ≤ w ∧ w ≤ a) ∨ (a ≤ w ∧ w ≤ c)) :
    InfoGeometry.bregmanDiv fermiDual a w ≤ InfoGeometry.bregmanDiv fermiDual a c := by
  by_cases hwc : w = c
  · rw [hwc]
  · exact (bregmanDiv_fermiDual_lt_of_between hbw hwc).le

/-- **Strict Warm-Start Contraction Theorem**: if warm-start chemical potentials `(μ_p_warm, μ_n_warm)`
lie componentwise between the cold start `(μ_p_cold, μ_n_cold)` and the target `(μ_p*, μ_n*)`
with at least one active species strictly closer to the target, then the initial dual Bregman
divergence strictly decreases: `D_Ω(θ*, θ_warm) < D_Ω(θ*, θ_cold)`. -/
theorem warmStart_strict_bregman_improvement {n_p n_n : ℕ}
    (ε_p : Fin n_p → ℝ) (ε_n : Fin n_n → ℝ) {T : ℝ} (hT : 0 < T)
    (μ_p_star μ_n_star μ_p_warm μ_n_warm μ_p_cold μ_n_cold : ℝ)
    (hp_bw : (μ_p_cold ≤ μ_p_warm ∧ μ_p_warm ≤ μ_p_star) ∨
             (μ_p_star ≤ μ_p_warm ∧ μ_p_warm ≤ μ_p_cold))
    (hn_bw : (μ_n_cold ≤ μ_n_warm ∧ μ_n_warm ≤ μ_n_star) ∨
             (μ_n_star ≤ μ_n_warm ∧ μ_n_warm ≤ μ_n_cold))
    (hstrict : (0 < n_p ∧ μ_p_warm ≠ μ_p_cold) ∨ (0 < n_n ∧ μ_n_warm ≠ μ_n_cold)) :
    dualBregmanTwoSpecies ε_p ε_n T μ_p_star μ_n_star μ_p_warm μ_n_warm <
      dualBregmanTwoSpecies ε_p ε_n T μ_p_star μ_n_star μ_p_cold μ_n_cold := by
  have hdiv_bw : ∀ {a w c e : ℝ},
      ((c ≤ w ∧ w ≤ a) ∨ (a ≤ w ∧ w ≤ c)) →
      (((c - e) / T ≤ (w - e) / T ∧ (w - e) / T ≤ (a - e) / T) ∨
       ((a - e) / T ≤ (w - e) / T ∧ (w - e) / T ≤ (c - e) / T)) := by
    intro a w c e h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      exact ⟨div_le_div_of_nonneg_right (sub_le_sub_right h1 e) hT.le,
             div_le_div_of_nonneg_right (sub_le_sub_right h2 e) hT.le⟩
    · right
      exact ⟨div_le_div_of_nonneg_right (sub_le_sub_right h1 e) hT.le,
             div_le_div_of_nonneg_right (sub_le_sub_right h2 e) hT.le⟩
  have hp_le :
      (∑ i : Fin n_p,
        InfoGeometry.bregmanDiv fermiDual ((μ_p_star - ε_p i) / T) ((μ_p_warm - ε_p i) / T)) ≤
      (∑ i : Fin n_p,
        InfoGeometry.bregmanDiv fermiDual ((μ_p_star - ε_p i) / T) ((μ_p_cold - ε_p i) / T)) :=
    Finset.sum_le_sum fun i _ => bregmanDiv_fermiDual_le_of_between (hdiv_bw hp_bw)
  have hn_le :
      (∑ j : Fin n_n,
        InfoGeometry.bregmanDiv fermiDual ((μ_n_star - ε_n j) / T) ((μ_n_warm - ε_n j) / T)) ≤
      (∑ j : Fin n_n,
        InfoGeometry.bregmanDiv fermiDual ((μ_n_star - ε_n j) / T) ((μ_n_cold - ε_n j) / T)) :=
    Finset.sum_le_sum fun j _ => bregmanDiv_fermiDual_le_of_between (hdiv_bw hn_bw)
  unfold dualBregmanTwoSpecies
  rcases hstrict with ⟨hp_pos, hp_ne⟩ | ⟨hn_pos, hn_ne⟩
  · have hne : (Finset.univ : Finset (Fin n_p)).Nonempty := ⟨⟨0, hp_pos⟩, Finset.mem_univ _⟩
    have hp_lt :
        (∑ i : Fin n_p,
          InfoGeometry.bregmanDiv fermiDual ((μ_p_star - ε_p i) / T) ((μ_p_warm - ε_p i) / T)) <
        (∑ i : Fin n_p,
          InfoGeometry.bregmanDiv fermiDual ((μ_p_star - ε_p i) / T) ((μ_p_cold - ε_p i) / T)) := by
      refine Finset.sum_lt_sum_of_nonempty hne fun i _ => ?_
      apply bregmanDiv_fermiDual_lt_of_between (hdiv_bw hp_bw)
      intro hdiv_eq
      apply hp_ne
      have hmul := congrArg (fun x => x * T) hdiv_eq
      simp only [div_mul_cancel₀ _ hT.ne'] at hmul
      linarith
    linarith
  · have hne : (Finset.univ : Finset (Fin n_n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
    have hn_lt :
        (∑ j : Fin n_n,
          InfoGeometry.bregmanDiv fermiDual ((μ_n_star - ε_n j) / T) ((μ_n_warm - ε_n j) / T)) <
        (∑ j : Fin n_n,
          InfoGeometry.bregmanDiv fermiDual ((μ_n_star - ε_n j) / T) ((μ_n_cold - ε_n j) / T)) := by
      refine Finset.sum_lt_sum_of_nonempty hne fun j _ => ?_
      apply bregmanDiv_fermiDual_lt_of_between (hdiv_bw hn_bw)
      intro hdiv_eq
      apply hn_ne
      have hmul := congrArg (fun x => x * T) hdiv_eq
      simp only [div_mul_cancel₀ _ hT.ne'] at hmul
      linarith
    linarith

end InfoGeometry.Nuclear.DikinBKMChemicalPotentialWarmStart

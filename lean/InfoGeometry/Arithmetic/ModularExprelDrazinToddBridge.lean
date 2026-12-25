/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.DrazinPeirceSpectralResolvent
import InfoGeometry.Arithmetic.FiveGeneralizationsSpectralSynthesis
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modular Exponential Regularization–Drazin–Bernoulli–Todd Correspondence

Unifies the canonical analytic regularization `exprel(x) = (e^x - 1)/x` (with
`exprel(0) = 1`) across four domains:

1. **Analytic Regularization of the Modular Generator**:
   Exact integral representation `exprel(x) = ∫₀¹ e^{tx} dt`, continuity at `0`,
   strict positivity on `ℝ`, reflection symmetry `exprel(-x) = e^{-x} exprel(x)`,
   and convergent power series `∑_{n≥0} x^n / (n + 1)!`.
2. **Kubo–Mori Logarithmic Mean & Relative Modular Operator**:
   `bkmWeight p q = q · exprel(ln p - ln q)` and its reciprocal
   `(bkmWeight p q)⁻¹ = q⁻¹ · (exprel(ln p - ln q))⁻¹`, uniting the primal
   susceptibility operator and dual entropy Hessian across the zero-frequency kernel.
3. **Bernoulli–Todd Characteristic Power Series**:
   `dexpInv(x) = (exprel(x))⁻¹ = x / (e^x - 1)` and `toddSeries(x) = e^x · dexpInv(x)
   = x / (1 - e^{-x})`, proving `toddSeries(0) = 1`, `toddSeries(x) > 0`,
   `toddSeries(x) - toddSeries(-x) = x`, and the modular duality
   `toddSeries(ln p - ln q) = p · (bkmWeight p q)⁻¹`.
4. **Finite Diagonal Matrix Drazin–Exprel–Todd Correspondence**:
   For any diagonal modular generator `G = diag(g)` with Drazin witness `G^D`
   and radical projector `Q = I - G G^D`:
   - `diagExprel g = G^D (e^G - I) + Q` (kernel contributes identity response `Q`),
   - `diagExprel g * Q = Q`,
   - `diagTodd g * diagExprel g = diag(e^g)`.
5. **OpenGauss T16 Non-Commutativity Witness** in `Mat₂(ℝ)`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Arithmetic.ModularExprelDrazinToddBridge

open Matrix MeasureTheory
open scoped BigOperators
open InfoGeometry.Canonical.DrazinPeirceSpectralResolvent
open InfoGeometry.Arithmetic.FiveGeneralizationsSpectralSynthesis

/-! ## 1. Scalar `exprel` Analytic Regularization -/

section ScalarExprel

/-- Canonical analytic regularization `exprel(x) = (e^x - 1)/x` with `exprel(0) = 1`. -/
def exprel (x : ℝ) : ℝ :=
  if x = 0 then 1 else (Real.exp x - 1) / x

@[simp] theorem exprel_zero : exprel 0 = 1 := by simp [exprel]

theorem exprel_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    exprel x = (Real.exp x - 1) / x := by simp [exprel, hx]

theorem exprel_mul (x : ℝ) : exprel x * x = Real.exp x - 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [exprel_of_ne_zero hx, div_mul_cancel₀ _ hx]

theorem exprel_pos (x : ℝ) : 0 < exprel x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [exprel_of_ne_zero hx]
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hlt)) hlt
    · exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hgt)) hgt

theorem exprel_neg (x : ℝ) : exprel (-x) = Real.exp (-x) * exprel x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    rw [exprel_of_ne_zero hnx, exprel_of_ne_zero hx]
    have hexp : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    field_simp [hx]
    linarith

/-- Exact integral representation: `exprel(x) = ∫₀¹ e^{tx} dt` for all `x ∈ ℝ`. -/
theorem exprel_eq_integral (x : ℝ) :
    exprel x = ∫ t in (0 : ℝ)..(1 : ℝ), Real.exp (t * x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [exprel_of_ne_zero hx]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Real.exp (s * x) / x) (Real.exp (t * x)) t := by
      intro t _
      have harg : HasDerivAt (fun s : ℝ => s * x) x t := by
        simpa [one_mul] using (hasDerivAt_id t).mul_const x
      have h := harg.exp.div_const x
      refine h.congr_deriv ?_
      field_simp [hx]
    have hcont : ContinuousOn (fun t : ℝ => Real.exp (t * x)) (Set.uIcc (0 : ℝ) 1) :=
      (Real.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp [sub_div]

/-- Continuity of `exprel` at the removable singularity `x = 0`. -/
theorem exprel_continuousAt_zero : ContinuousAt exprel 0 := by
  rw [ContinuousAt, exprel_zero]
  have hd : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
  have hslope : Filter.Tendsto (fun x : ℝ => (Real.exp x - 1) / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    refine hd.tendsto_slope_zero.congr fun x => ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  rw [Metric.tendsto_nhdsWithin_nhds] at hslope
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hslope ε hε
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun x hx => ?_⟩
  by_cases h0 : x = 0
  · subst h0; simpa using hε
  · simpa [exprel, h0] using h h0 hx

/-- Exact convergent power series `∑_{n=0}^∞ x^n / (n + 1)! = exprel(x)`. -/
theorem exprel_hasSum (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / ((n + 1).factorial : ℝ)) (exprel x) := by
  by_cases hx : x = 0
  · subst hx
    rw [exprel_zero]
    have h := hasSum_single (0 : ℕ) (f := fun n : ℕ => (0 : ℝ) ^ n / ((n + 1).factorial : ℝ))
      (fun n hn => by simp [zero_pow hn])
    simpa using h
  · rw [exprel_of_ne_zero hx]
    have hexp : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
      have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
      simpa [Real.exp_eq_exp_ℝ] using h
    have htail : HasSum (fun n : ℕ => x ^ (n + 1) / ((n + 1).factorial : ℝ)) (Real.exp x - 1) := by
      have hsub := (hasSum_nat_add_iff' 1).mpr hexp
      simpa [Finset.sum_range_one] using hsub
    have hdiv := htail.div_const x
    refine hdiv.congr_fun fun n => ?_
    rw [pow_succ]
    field_simp [hx]

end ScalarExprel

/-! ## 2. Kubo–Mori Logarithmic Mean & Relative Modular Operator -/

section KuboMoriLogMean

/-- Exact identity connecting the Bogoliubov–Kubo–Mori logarithmic mean weight
to `exprel` of the relative modular generator `G = ln p - ln q`. -/
theorem bkmWeight_eq_mul_exprel {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    bkmWeight p q = q * exprel (Real.log p - Real.log q) := by
  unfold bkmWeight exprel
  by_cases h : p = q
  · subst h; simp
  · have hlog_ne : Real.log p - Real.log q ≠ 0 :=
      sub_ne_zero.mpr fun hl => h (Real.log_injOn_pos hp hq hl)
    simp only [h, hlog_ne, ↓reduceIte]
    rw [Real.exp_sub, Real.exp_log hp, Real.exp_log hq]
    field_simp [hq.ne', hlog_ne]

/-- Dual entropy-Hessian identity: `(bkmWeight p q)⁻¹ = q⁻¹ · (exprel(ln p - ln q))⁻¹`. -/
theorem bkmWeight_inv_eq_exprel_inv {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (bkmWeight p q)⁻¹ = (exprel (Real.log p - Real.log q))⁻¹ * q⁻¹ := by
  rw [bkmWeight_eq_mul_exprel hp hq, _root_.mul_inv_rev]

end KuboMoriLogMean

/-! ## 3. Bernoulli–Todd Characteristic Power Series -/

section BernoulliTodd

/-- Inverse differential of the exponential map `dexp⁻¹(x) = x / (e^x - 1)` (`1` at `0`). -/
def dexpInv (x : ℝ) : ℝ := (exprel x)⁻¹

/-- Characteristic Todd power series `Td(x) = e^x · exprel(x)⁻¹ = x / (1 - e^{-x})`. -/
def toddSeries (x : ℝ) : ℝ := Real.exp x * dexpInv x

@[simp] theorem toddSeries_zero : toddSeries 0 = 1 := by
  simp [toddSeries, dexpInv]

theorem toddSeries_pos (x : ℝ) : 0 < toddSeries x :=
  mul_pos (Real.exp_pos x) (inv_pos.mpr (exprel_pos x))

theorem dexpInv_mul_exprel (x : ℝ) : dexpInv x * exprel x = 1 :=
  inv_mul_cancel₀ (exprel_pos x).ne'

theorem toddSeries_eq_div {x : ℝ} (hx : x ≠ 0) :
    toddSeries x = x / (1 - Real.exp (-x)) := by
  unfold toddSeries dexpInv
  rw [exprel_of_ne_zero hx, inv_div]
  have h1 : Real.exp x * (x / (Real.exp x - 1)) = x / (1 - Real.exp (-x)) := by
    have hexp_pos : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    have hmul : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hne1 : Real.exp x - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hx (Real.exp_injective (by rwa [Real.exp_zero])))
    have hne2 : 1 - Real.exp (-x) ≠ 0 :=
      sub_ne_zero.mpr (fun h => hx (by linarith [Real.exp_injective (by rw [Real.exp_zero]; exact h.symm : Real.exp (-x) = Real.exp 0)]))
    field_simp [hne1, hne2]
    linarith [mul_sub (Real.exp x) (1 : ℝ) (Real.exp (-x))]
  exact h1

theorem toddSeries_neg (x : ℝ) : toddSeries (-x) = dexpInv x := by
  unfold toddSeries dexpInv
  rw [exprel_neg, _root_.mul_inv_rev, ← mul_assoc]
  rw [show Real.exp (-x) * (exprel x)⁻¹ * (Real.exp (-x))⁻¹ =
      (Real.exp (-x) * (Real.exp (-x))⁻¹) * (exprel x)⁻¹ by ring,
    mul_inv_cancel₀ (Real.exp_pos (-x)).ne', one_mul]

/-- Exact Todd antisymmetry identity: `Td(x) - Td(-x) = x` (reflecting the `-1/2` Bernoulli term). -/
theorem toddSeries_sub_toddSeries_neg (x : ℝ) :
    toddSeries x - toddSeries (-x) = x := by
  rw [toddSeries_neg]
  unfold toddSeries dexpInv
  have h1 : Real.exp x * (exprel x)⁻¹ - (exprel x)⁻¹ = (Real.exp x - 1) * (exprel x)⁻¹ := by ring
  rw [h1, ← exprel_mul x, mul_comm (exprel x) x, mul_assoc,
      mul_inv_cancel₀ (exprel_pos x).ne', mul_one]

/-- Exact duality between the Todd characteristic series and the Kubo–Mori Hessian:
`Td(ln p - ln q) = p · (bkmWeight p q)⁻¹`. -/
theorem toddSeries_bkm_duality {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    toddSeries (Real.log p - Real.log q) = p * (bkmWeight p q)⁻¹ := by
  rw [bkmWeight_inv_eq_exprel_inv hp hq]
  unfold toddSeries dexpInv
  rw [Real.exp_sub, Real.exp_log hp, Real.exp_log hq]
  ring

end BernoulliTodd

/-! ## 4. Matrix Drazin–Exprel–Todd Correspondence -/

section MatrixDrazinExprelTodd

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical index-1 Drazin witness for any diagonal real matrix `G = diag(g)`. -/
def diagDrazin (g : ι → ℝ) : DrazinWitness (Matrix.diagonal g) where
  inverse := Matrix.diagonal (fun i => if g i = 0 then 0 else (g i)⁻¹)
  index := 1
  commute := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; ring
  reflexive := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    by_cases hi : g i = 0
    · simp [hi]
    · simp only [hi, ↓reduceIte, inv_mul_cancel₀ hi, one_mul]
  power := by
    rw [show (1 + 1 : ℕ) = 2 from rfl, sq, pow_one,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    by_cases hi : g i = 0
    · simp [hi]
    · simp only [hi, ↓reduceIte, mul_assoc, mul_inv_cancel₀ hi, mul_one]

/-- Diagonal matrix `exprel(G) = diag(exprel(g_i))`. -/
def diagExprel (g : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i => exprel (g i))

/-- Diagonal matrix `Td(G) = diag(Td(g_i))`. -/
def diagTodd (g : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i => toddSeries (g i))

/-- **Drazin–Exprel Decomposition Theorem**:
`exprel(G) = G^D (e^G - I) + Q`, where `Q = I - G G^D` is the Drazin radical projector. -/
theorem diagExprel_eq_drazin_decomp (g : ι → ℝ) :
    diagExprel g =
      (diagDrazin g).inverse * (Matrix.diagonal (fun i => Real.exp (g i)) - 1) +
        (diagDrazin g).radical := by
  have h1 : (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ => (1 : ℝ)) :=
    (Matrix.diagonal_one).symm
  unfold diagExprel DrazinWitness.radical DrazinWitness.stable diagDrazin
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      Matrix.diagonal_mul_diagonal, Matrix.one_apply_eq]
    by_cases hi : g i = 0
    · simp [hi]
    · simp [hi, exprel, div_eq_inv_mul]
  · simp [hij, Matrix.diagonal_mul_diagonal]

/-- The Drazin radical sector contributes the exact identity response under `exprel(G)`. -/
theorem diagExprel_on_radical (g : ι → ℝ) :
    diagExprel g * (diagDrazin g).radical = (diagDrazin g).radical := by
  unfold diagExprel DrazinWitness.radical DrazinWitness.stable diagDrazin
  rw [show (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ => (1 : ℝ)) from Matrix.diagonal_one.symm]
  have hsub : Matrix.diagonal (fun _ : ι => (1 : ℝ)) -
      Matrix.diagonal g * Matrix.diagonal (fun i => if g i = 0 then 0 else (g i)⁻¹) =
      Matrix.diagonal (fun i => if g i = 0 then 1 else 0) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : g i = 0
      · simp [hi]
      · simp [hi]
    · simp [hij]
  rw [hsub, Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  by_cases hi : g i = 0
  · simp [hi]
  · simp [hi]

/-- **Drazin–Todd Matrix Identity**: `Td(G) · exprel(G) = e^G` on the full space
(including the zero-frequency Drazin radical). -/
theorem diagTodd_mul_diagExprel (g : ι → ℝ) :
    diagTodd g * diagExprel g = Matrix.diagonal (fun i => Real.exp (g i)) := by
  unfold diagTodd diagExprel
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  unfold toddSeries
  rw [mul_assoc, dexpInv_mul_exprel, mul_one]

end MatrixDrazinExprelTodd

/-! ## 5. OpenGauss T16 Non-Commutativity Witness -/

section NonCommutativityWitness

/-- Concrete non-commuting witness in `Mat₂(ℝ)` (OpenGauss T16). -/
def exprelMatE1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- Concrete non-commuting witness in `Mat₂(ℝ)` (OpenGauss T16). -/
def exprelMatE2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

theorem exprel_mat2R_noncomm_witness :
    exprelMatE1 * exprelMatE2 ≠ exprelMatE2 * exprelMatE1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [exprelMatE1, exprelMatE2, Matrix.mul_apply, Fin.sum_univ_two] at h01

end NonCommutativityWitness

end InfoGeometry.Arithmetic.ModularExprelDrazinToddBridge

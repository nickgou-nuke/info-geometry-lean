/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.ModularKuboMoriDrazinCorrespondence

open Matrix MeasureTheory
open scoped BigOperators

/-! ### 1. Modular Logarithmic Mean & Removable Singularity at Δ = 1 -/

/-- Kubo–Mori integral mean `∫₀¹ a^t b^{1-t} dt` for `a, b > 0`. -/
def bkmIntegralMean (a b : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, a ^ t * b ^ (1 - t)

/-- Regularized logarithmic mean `(a - b) / (log a - log b)` with removable singularity `a` at `a = b`. -/
def logMean (a b : ℝ) : ℝ :=
  if a = b then a else (a - b) / (Real.log a - Real.log b)

@[simp]
theorem logMean_self (a : ℝ) : logMean a a = a := by
  simp [logMean]

theorem logMean_symm (a b : ℝ) : logMean a b = logMean b a := by
  unfold logMean
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := Ne.symm hab
    simp only [hab, hba, ↓reduceIte]
    have h1 : b - a = -(a - b) := by ring
    have h2 : Real.log b - Real.log a = -(Real.log a - Real.log b) := by ring
    rw [h1, h2, neg_div_neg_eq]

/-- **Obligation 1 & 3**: The Kubo–Mori integral `∫₀¹ a^t b^{1-t} dt` equals `logMean a b`,
    and at `a = b` (`Δ = 1`) the singularity is removable with value `a`. -/
theorem bkmIntegralMean_eq_logMean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bkmIntegralMean a b = logMean a b := by
  unfold bkmIntegralMean logMean
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have hconst : ∀ t ∈ Set.uIcc (0 : ℝ) 1, a ^ t * a ^ (1 - t) = a := fun t _ => by
      rw [← Real.rpow_add ha, add_sub_cancel, Real.rpow_one]
    rw [intervalIntegral.integral_congr hconst]
    simp
  · simp only [hab, ↓reduceIte]
    let c : ℝ := Real.log a - Real.log b
    have hc : c ≠ 0 := by
      intro h0
      apply hab
      exact Real.log_injOn_pos ha hb (sub_eq_zero.mp h0)
    have hfn : ∀ t : ℝ, a ^ t * b ^ (1 - t) = b * Real.exp (t * c) := fun t => by
      calc a ^ t * b ^ (1 - t)
          = Real.exp (Real.log a * t) * Real.exp (Real.log b * (1 - t)) := by
              rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb]
        _ = Real.exp (Real.log b + t * c) := by
              rw [← Real.exp_add]
              congr 1
              dsimp [c]
              ring
        _ = b * Real.exp (t * c) := by
              rw [Real.exp_add, Real.exp_log hb]
    simp_rw [hfn]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => (b / c) * Real.exp (u * c)) (b * Real.exp (t * c)) t := by
      intro t _
      have hl : HasDerivAt (fun u : ℝ => u * c) c t := by
        simpa using (hasDerivAt_id t).mul_const c
      have he := hl.exp.const_mul (b / c)
      convert he using 1
      field_simp [hc]
    have hcont : Continuous (fun t : ℝ => b * Real.exp (t * c)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (μ := volume) 0 1)]
    have hexp1 : Real.exp (1 * c) = a / b := by
      dsimp [c]
      rw [one_mul, Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
    rw [hexp1, zero_mul, Real.exp_zero]
    dsimp [c] at *
    field_simp [hc, hb.ne']

/-- **Obligation 2 (Positivity)**: `logMean a b > 0` for `a, b > 0`. -/
theorem logMean_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < logMean a b := by
  unfold logMean
  by_cases hab : a = b
  · subst hab; simpa using ha
  · simp only [hab, ↓reduceIte]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hnum : a - b < 0 := sub_neg.mpr hlt
      have hden : Real.log a - Real.log b < 0 := sub_neg.mpr (Real.log_lt_log ha hlt)
      exact div_pos_of_neg_of_neg hnum hden
    · have hnum : 0 < a - b := sub_pos.mpr hgt
      have hden : 0 < Real.log a - Real.log b := sub_pos.mpr (Real.log_lt_log hb hgt)
      exact div_pos hnum hden

/-- **Modular operator factorization**: `logMean a b = b * logMean (a / b) 1`,
    realizing `K_ρ = R_ρ (Δ_ρ - I) / log Δ_ρ`. -/
theorem logMean_modular_factorization {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logMean a b = b * logMean (a / b) 1 := by
  unfold logMean
  by_cases hab : a = b
  · subst hab
    simp [hb.ne']
  · have hdiv : a / b ≠ 1 := by
      intro h1
      exact hab ((div_eq_one_iff_eq hb.ne').mp h1)
    simp only [hab, hdiv, ↓reduceIte, Real.log_one, sub_zero, Real.log_div ha.ne' hb.ne']
    field_simp [hb.ne']

/-! ### 2. Kubo–Mori Susceptibility Operator, Positivity & Classical Limit -/

/-- Kubo–Mori susceptibility operator `K_ρ(X)` in the spectral eigenbasis of `ρ = diag(p)`. -/
def bkmOperatorEigen {n : ℕ} (p : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (logMean (p i) (p j) : ℂ) * X i j

/-- Kubo–Mori inner product `⟨X, K_ρ(Y)⟩_HS = Tr(Xᴴ K_ρ(Y))`. -/
def bkmInner {n : ℕ} (p : Fin n → ℝ) (X Y : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  Matrix.trace (Xᴴ * bkmOperatorEigen p Y)

theorem bkmInner_self_eq_sum {n : ℕ} (p : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :
    bkmInner p X X =
      ∑ i : Fin n, ∑ j : Fin n, ((logMean (p i) (p j) * Complex.normSq (X j i) : ℝ) : ℂ) := by
  unfold bkmInner bkmOperatorEigen
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [logMean_symm (p j) (p i)]
  have hconj : star (X j i) * X j i = (Complex.normSq (X j i) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  calc star (X j i) * ((logMean (p i) (p j) : ℂ) * X j i)
      = (logMean (p i) (p j) : ℂ) * (star (X j i) * X j i) := by ring
    _ = ((logMean (p i) (p j) * Complex.normSq (X j i) : ℝ) : ℂ) := by
        rw [hconj, Complex.ofReal_mul]

/-- **Obligation 2 (Strict Positivity of Kubo–Mori Metric)**:
    For faithful spectrum `p i > 0` and nonzero `X`, `Re ⟨X, K_ρ(X)⟩ > 0`. -/
theorem bkmInner_self_pos {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ≠ 0) :
    0 < (bkmInner p X X).re := by
  rw [bkmInner_self_eq_sum, Complex.re_sum]
  have hnn : ∀ i : Fin n, 0 ≤ (∑ j : Fin n, ((logMean (p i) (p j) * Complex.normSq (X j i) : ℝ) : ℂ)).re := by
    intro i
    rw [Complex.re_sum]
    exact Finset.sum_nonneg fun j _ => by
      rw [Complex.ofReal_re]
      exact mul_nonneg (logMean_pos (hp i) (hp j)).le (Complex.normSq_nonneg _)
  have hne : ∃ i j : Fin n, X j i ≠ 0 := by
    by_contra h
    push Not at h
    apply hX
    ext j i
    exact h i j
  obtain ⟨i₀, j₀, hij⟩ := hne
  have hterm : 0 < ((logMean (p i₀) (p j₀) * Complex.normSq (X j₀ i₀) : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    exact mul_pos (logMean_pos (hp i₀) (hp j₀)) (Complex.normSq_pos.mpr hij)
  have hrow : 0 < (∑ j : Fin n, ((logMean (p i₀) (p j) * Complex.normSq (X j i₀) : ℝ) : ℂ)).re := by
    rw [Complex.re_sum]
    refine lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun j =>
        ((logMean (p i₀) (p j) * Complex.normSq (X j i₀) : ℝ) : ℂ).re)
        (fun j _ => by
          rw [Complex.ofReal_re]
          exact mul_nonneg (logMean_pos (hp i₀) (hp j)).le (Complex.normSq_nonneg _))
        (Finset.mem_univ j₀))
  exact lt_of_lt_of_le hrow (Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i₀))

/-- **Obligation 2 (Commuting Classical Limit)**:
    When `X = diag(d)` commutes with `ρ = diag(p)`, `K_ρ(X) = diag(p * d)` and
    `⟨diag(d₁), K_ρ(diag(d₂))⟩ = ∑ i, p_i * star(d₁_i) * d₂_i`. -/
theorem bkmOperatorEigen_diagonal {n : ℕ} (p : Fin n → ℝ) (d : Fin n → ℂ) :
    bkmOperatorEigen p (Matrix.diagonal d) = Matrix.diagonal (fun i => (p i : ℂ) * d i) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [bkmOperatorEigen]
  · simp [bkmOperatorEigen, hij]

private lemma scalar_star_mul_reassoc (p a b : ℂ) :
    star a * (p * b) = p * star a * b := by
  ring

theorem bkmInner_diagonal_classical_limit {n : ℕ} (p : Fin n → ℝ) (d₁ d₂ : Fin n → ℂ) :
    bkmInner p (Matrix.diagonal d₁) (Matrix.diagonal d₂) =
      ∑ i : Fin n, (p i : ℂ) * star (d₁ i) * d₂ i := by
  unfold bkmInner
  rw [bkmOperatorEigen_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.star_apply]
  exact scalar_star_mul_reassoc (p i : ℂ) (d₁ i) (d₂ i)

/-! ### 3. Drazin–Peirce Compressed Curvature & Maurer–Cartan Equivariance -/

/-- Compressed Peirce curvature `F_P(A, B) = P (B Q A - A Q B) P` where `Q = 1 - P`. -/
def compressedCurvature {n : ℕ} (P A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  let Q := (1 : Matrix (Fin n) (Fin n) ℂ) - P
  P * (B * Q * A - A * Q * B) * P

/-- **Obligation 4 (Drazin–Peirce Commutator Curvature Identity)**:
    For any idempotent projector `P * P = P` (such as `P = H * H^D`),
    `P [[A, P], [B, P]] P = P B Q A P - P A Q B P = compressedCurvature P A B`. -/
theorem drazin_peirce_curvature_eq_commutator {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℂ} (hP : P * P = P)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    P * ((A * P - P * A) * (B * P - P * B) - (B * P - P * B) * (A * P - P * A)) * P =
      compressedCurvature P A B := by
  unfold compressedCurvature
  have hP2 : ∀ X : Matrix (Fin n) (Fin n) ℂ, P * (P * X) = P * X := fun X => by
    rw [← Matrix.mul_assoc, hP]
  have hP3 : ∀ X : Matrix (Fin n) (Fin n) ℂ, X * (P * P) = X * P := fun X => by
    rw [hP]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc, hP, hP2, hP3]
  abel

/-- If `A` commutes with `P`, its Drazin–Peirce compressed curvature vanishes. -/
theorem compressedCurvature_zero_of_commute {n : ℕ}
    {P A B : Matrix (Fin n) (Fin n) ℂ} (hP : P * P = P) (hAP : A * P = P * A) :
    compressedCurvature P A B = 0 := by
  rw [← drazin_peirce_curvature_eq_commutator hP, hAP, sub_self, Matrix.zero_mul,
    Matrix.mul_zero, sub_self, Matrix.mul_zero, Matrix.zero_mul]

/-- **Obligation 5 (Maurer–Cartan Frame Equivariance & Trace Invariance)**:
    Under an invertible frame transformation `U` (`U * U⁻¹ = 1`, `U⁻¹ * U = 1`),
    compressed curvature transforms by conjugation and its trace is invariant. -/
theorem compressedCurvature_frame_equivariant {n : ℕ}
    (U P A B : Matrix (Fin n) (Fin n) ℂ)
    (hU1 : U * U⁻¹ = 1) (hU2 : U⁻¹ * U = 1) :
    compressedCurvature (U * P * U⁻¹) (U * A * U⁻¹) (U * B * U⁻¹) =
      U * compressedCurvature P A B * U⁻¹ := by
  unfold compressedCurvature
  have hQ : (1 : Matrix (Fin n) (Fin n) ℂ) - U * P * U⁻¹ = U * (1 - P) * U⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU1]
  rw [hQ]
  have hcancel : ∀ M : Matrix (Fin n) (Fin n) ℂ, M * U⁻¹ * U = M := fun M => by
    rw [Matrix.mul_assoc, hU2, Matrix.mul_one]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc,
    hcancel]

theorem trace_compressedCurvature_frame_invariant {n : ℕ}
    (U P A B : Matrix (Fin n) (Fin n) ℂ)
    (hU1 : U * U⁻¹ = 1) (hU2 : U⁻¹ * U = 1) :
    Matrix.trace (compressedCurvature (U * P * U⁻¹) (U * A * U⁻¹) (U * B * U⁻¹)) =
      Matrix.trace (compressedCurvature P A B) := by
  rw [compressedCurvature_frame_equivariant U P A B hU1 hU2,
    Matrix.trace_mul_cycle, hU2, Matrix.one_mul]

end InfoGeometry.Canonical.ModularKuboMoriDrazinCorrespondence

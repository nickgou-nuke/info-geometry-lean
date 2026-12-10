/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import InfoGeometry.Canonical.EntropicPDHGLambertWBridge

/-!
# Matrix-Level Entropic PDHG Operator-Norm Bound and Noncommutative Spectral Lift

This module lifts the scalar results of `EntropicPDHGLambertWBridge` and
`FMDPDHGStepTheorems` to real `n × n` symmetric matrices under the Frobenius inner
product `⟪A, B⟫_F = tr(Aᵀ B)`:

1. **Exact Trace-Constraint Frobenius Operator-Norm Bound (`frob_trace_operator_norm_sq`):**
   Proves `∑ α, (tr(O_αᵀ ρ))² ≤ (∑ α, ‖O_α‖_F²) * ‖ρ‖_F²`, together with the
   exact `trace_id_frob_norm_sq : ‖(1 : Matrix n n ℝ)‖_F² = Fintype.card n` scaling
   for the baryon-number constraint `N̂ = I_n`, and derives the strict Chambolle--Pock
   PDHG metric coercivity inequality `fmd_pdhg_baryon_plus_constraints_step_bound`
   whenever `τ * σ * (Fintype.card n + ∑ α, ‖P_α‖_F²) < 1`.

2. **Orthogonal Invariance & Noncommutative Matrix Klein--Lambert-$W$ Optimality:**
   Proves orthogonal invariance of `‖·‖_F²`, doubly-stochastic eigenvector overlap
   weights `(W_ij)²` with `W = Uᵀ V`, the noncommutative matrix Klein inequality
   `matrixKleinInequality` for non-commuting positive-definite spectra `ρ` and `ρ*`,
   and the global strong-convexity optimality inequality
   `symmetric_matrix_lambertW_prox_strongConvex_optimality` instantiated via
   `Matrix.IsHermitian.spectral_theorem`.
-/

noncomputable section

namespace InfoGeometry.Canonical.MatrixPDHGSpectralLift

open scoped BigOperators Matrix
open NormedSpace
open InfoGeometry.Canonical.FMDPDHGStepTheorems
open InfoGeometry.Canonical.EntropicPDHGLambertWBridge

section FrobeniusNormAndPDHG

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Frobenius inner product `⟪A, B⟫_F = tr(Aᵀ B)` on real `n × n` matrices. -/
def frobInner (A B : Matrix n n ℝ) : ℝ :=
  Matrix.trace (Aᵀ * B)

/-- Squared Frobenius norm `‖A‖_F² = tr(Aᵀ A)`. -/
def frobNormSq (A : Matrix n n ℝ) : ℝ :=
  frobInner A A

theorem frobInner_eq_sum (A B : Matrix n n ℝ) :
    frobInner A B = ∑ i : n, ∑ j : n, A i j * B i j := by
  simp only [frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem frobNormSq_eq_sum (A : Matrix n n ℝ) :
    frobNormSq A = ∑ i : n, ∑ j : n, (A i j) ^ 2 := by
  simp only [frobNormSq, frobInner_eq_sum, sq]

theorem frobInner_symm (A B : Matrix n n ℝ) :
    frobInner A B = frobInner B A := by
  simp only [frobInner_eq_sum, mul_comm]

theorem frobInner_add_left (A B C : Matrix n n ℝ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  simp only [frobInner, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]

theorem frobInner_sub_left (A B C : Matrix n n ℝ) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  simp only [frobInner, Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub]

theorem frobInner_add_right (A B C : Matrix n n ℝ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp only [frobInner, Matrix.mul_add, Matrix.trace_add]

theorem frobInner_sub_right (A B C : Matrix n n ℝ) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  simp only [frobInner, Matrix.mul_sub, Matrix.trace_sub]

theorem frobInner_smul_left (c : ℝ) (A B : Matrix n n ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  simp only [frobInner, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem frobInner_smul_right (c : ℝ) (A B : Matrix n n ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  simp only [frobInner, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem frobNormSq_nonneg (A : Matrix n n ℝ) : 0 ≤ frobNormSq A := by
  rw [frobNormSq_eq_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobNormSq_eq_zero_iff (A : Matrix n n ℝ) : frobNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [frobNormSq_eq_sum] at h
    ext i j
    have hi : ∑ j' : n, (A i j') ^ 2 = 0 := by
      have h0 := Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
        Finset.sum_nonneg fun j' _ => sq_nonneg (A i' j')) |>.mp h i (Finset.mem_univ i)
      exact h0
    have hj : (A i j) ^ 2 = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => sq_nonneg (A i j')) |>.mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  · intro h
    subst h
    simp [frobNormSq, frobInner]

/-- **Exact Baryon-Number (`N̂ = I_n`) Frobenius Scaling**: `‖I_n‖_F² = n`.
This accounts for the mandatory `n` factor when bounding `τ * σ * ‖K‖_{F→2}² < 1`. -/
theorem trace_id_frob_norm_sq :
    frobNormSq (1 : Matrix n n ℝ) = (Fintype.card n : ℝ) := by
  simp [frobNormSq, frobInner]

/-- Frobenius Cauchy--Schwarz for any trace pairing `tr(Oᵀ ρ)`. -/
theorem frob_trace_cauchy_schwarz (O ρ : Matrix n n ℝ) :
    (Matrix.trace (Oᵀ * ρ)) ^ 2 ≤ frobNormSq O * frobNormSq ρ := by
  have h1 : Matrix.trace (Oᵀ * ρ) =
      ∑ p : n × n, O p.1 p.2 * ρ p.1 p.2 := by
    rw [← frobInner, frobInner_eq_sum, Fintype.sum_prod_type]
  have hO : frobNormSq O = ∑ p : n × n, (O p.1 p.2) ^ 2 := by
    rw [frobNormSq_eq_sum, Fintype.sum_prod_type]
  have hρ : frobNormSq ρ = ∑ p : n × n, (ρ p.1 p.2) ^ 2 := by
    rw [frobNormSq_eq_sum, Fintype.sum_prod_type]
  rw [h1, hO, hρ]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : n × n => O p.1 p.2)
    (fun p : n × n => ρ p.1 p.2)

/-- **Frobenius Operator-Norm Bound for Multi-Constraint Trace Operators**:
for any finite family `O : Fin m → Matrix n n ℝ`, the map `ρ ↦ (tr(O_αᵀ ρ))_α`
satisfies `‖K(ρ)‖₂² ≤ (∑ α, ‖O_α‖_F²) * ‖ρ‖_F²`. -/
theorem frob_trace_operator_norm_sq {m : ℕ}
    (O : Fin m → Matrix n n ℝ) (ρ : Matrix n n ℝ) :
    ∑ α : Fin m, (Matrix.trace ((O α)ᵀ * ρ)) ^ 2 ≤
      (∑ α : Fin m, frobNormSq (O α)) * frobNormSq ρ := by
  calc
    ∑ α : Fin m, (Matrix.trace ((O α)ᵀ * ρ)) ^ 2
        ≤ ∑ α : Fin m, (frobNormSq (O α) * frobNormSq ρ) := by
          refine Finset.sum_le_sum fun α _ => frob_trace_cauchy_schwarz (O α) ρ
    _ = (∑ α : Fin m, frobNormSq (O α)) * frobNormSq ρ := by
          rw [← Finset.sum_mul]

/-- **Certified Baryon + Symmetry Chambolle--Pock Step-Size Coercivity**:
for the combined FMD constraint map `K(ρ) = (tr(ρ), (tr(P_αᵀ ρ))_{α < m})`, if
`τ * σ * (Fintype.card n + ∑ α, ‖P_α‖_F²) < 1`, then the PDHG metric form is
strictly positive definite in `‖ρ‖_F²`. -/
theorem fmd_pdhg_baryon_plus_constraints_step_bound {m : ℕ}
    (P : Fin m → Matrix n n ℝ) (ρ : Matrix n n ℝ) (y₀ : ℝ) (y : Fin m → ℝ)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : τ * σ * ((Fintype.card n : ℝ) + ∑ α : Fin m, frobNormSq (P α)) < 1) :
    0 < 1 - τ * σ * ((Fintype.card n : ℝ) + ∑ α : Fin m, frobNormSq (P α)) ∧
      ((1 - τ * σ * ((Fintype.card n : ℝ) + ∑ α : Fin m, frobNormSq (P α))) / (2 * τ)) *
        frobNormSq ρ ≤
      frobNormSq ρ / (2 * τ) + (y₀ ^ 2 + ∑ α : Fin m, (y α) ^ 2) / (2 * σ) -
        (y₀ * Matrix.trace ρ + ∑ α : Fin m, y α * Matrix.trace ((P α)ᵀ * ρ)) := by
  let L2 : ℝ := (Fintype.card n : ℝ) + ∑ α : Fin m, frobNormSq (P α)
  constructor
  · nlinarith [hstep]
  ·
    have htr0 : (Matrix.trace ρ) ^ 2 ≤ (Fintype.card n : ℝ) * frobNormSq ρ := by
      have h := frob_trace_cauchy_schwarz (1 : Matrix n n ℝ) ρ
      simpa [trace_id_frob_norm_sq] using h
    have htrP : ∑ α : Fin m, (Matrix.trace ((P α)ᵀ * ρ)) ^ 2 ≤
        (∑ α : Fin m, frobNormSq (P α)) * frobNormSq ρ :=
      frob_trace_operator_norm_sq P ρ
    have hK : (Matrix.trace ρ) ^ 2 + ∑ α : Fin m, (Matrix.trace ((P α)ᵀ * ρ)) ^ 2 ≤
        L2 * frobNormSq ρ := by
      dsimp [L2]
      linarith [show ((Fintype.card n : ℝ) + ∑ α : Fin m, frobNormSq (P α)) * frobNormSq ρ =
        (Fintype.card n : ℝ) * frobNormSq ρ +
          (∑ α : Fin m, frobNormSq (P α)) * frobNormSq ρ by ring]
    have hy0 : 0 ≤ (σ / 2) * (Matrix.trace ρ) ^ 2 - y₀ * Matrix.trace ρ + y₀ ^ 2 / (2 * σ) := by
      have hsq : 0 ≤ (Real.sqrt (σ / 2) * Matrix.trace ρ - y₀ / Real.sqrt (2 * σ)) ^ 2 :=
        sq_nonneg _
      have h2 : Real.sqrt (σ / 2) ^ 2 = σ / 2 := Real.sq_sqrt (by positivity)
      have h3 : Real.sqrt (2 * σ) ^ 2 = 2 * σ := Real.sq_sqrt (by positivity)
      have h2s : Real.sqrt (2 * σ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hprod : Real.sqrt (σ / 2) * (1 / Real.sqrt (2 * σ)) = 1 / 2 := by
        have hp : Real.sqrt (σ / 2) = Real.sqrt (2 * σ) / 2 := by
          rw [show σ / 2 = (2 * σ) / 4 by ring, Real.sqrt_div (by positivity)]
          norm_num
        rw [hp]
        field_simp [h2s]
      have hid :
          (Real.sqrt (σ / 2) * Matrix.trace ρ - y₀ / Real.sqrt (2 * σ)) ^ 2 =
            (σ / 2) * (Matrix.trace ρ) ^ 2 - y₀ * Matrix.trace ρ + y₀ ^ 2 / (2 * σ) := by
        calc
          (Real.sqrt (σ / 2) * Matrix.trace ρ - y₀ / Real.sqrt (2 * σ)) ^ 2
              = Real.sqrt (σ / 2) ^ 2 * (Matrix.trace ρ) ^ 2 -
                  2 * (Real.sqrt (σ / 2) * (1 / Real.sqrt (2 * σ))) * y₀ * Matrix.trace ρ +
                  y₀ ^ 2 / Real.sqrt (2 * σ) ^ 2 := by ring
          _ = (σ / 2) * (Matrix.trace ρ) ^ 2 - y₀ * Matrix.trace ρ + y₀ ^ 2 / (2 * σ) := by
                rw [h2, h3, hprod]
                ring
      linarith
    have hyα : ∀ α : Fin m,
        0 ≤ (σ / 2) * (Matrix.trace ((P α)ᵀ * ρ)) ^ 2 -
          y α * Matrix.trace ((P α)ᵀ * ρ) + (y α) ^ 2 / (2 * σ) := by
      intro α
      have hsq : 0 ≤ (Real.sqrt (σ / 2) * Matrix.trace ((P α)ᵀ * ρ) -
          y α / Real.sqrt (2 * σ)) ^ 2 := sq_nonneg _
      have h2 : Real.sqrt (σ / 2) ^ 2 = σ / 2 := Real.sq_sqrt (by positivity)
      have h3 : Real.sqrt (2 * σ) ^ 2 = 2 * σ := Real.sq_sqrt (by positivity)
      have h2s : Real.sqrt (2 * σ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hprod : Real.sqrt (σ / 2) * (1 / Real.sqrt (2 * σ)) = 1 / 2 := by
        have hp : Real.sqrt (σ / 2) = Real.sqrt (2 * σ) / 2 := by
          rw [show σ / 2 = (2 * σ) / 4 by ring, Real.sqrt_div (by positivity)]
          norm_num
        rw [hp]
        field_simp [h2s]
      have hid :
          (Real.sqrt (σ / 2) * Matrix.trace ((P α)ᵀ * ρ) - y α / Real.sqrt (2 * σ)) ^ 2 =
            (σ / 2) * (Matrix.trace ((P α)ᵀ * ρ)) ^ 2 -
              y α * Matrix.trace ((P α)ᵀ * ρ) + (y α) ^ 2 / (2 * σ) := by
        calc
          (Real.sqrt (σ / 2) * Matrix.trace ((P α)ᵀ * ρ) - y α / Real.sqrt (2 * σ)) ^ 2
              = Real.sqrt (σ / 2) ^ 2 * (Matrix.trace ((P α)ᵀ * ρ)) ^ 2 -
                  2 * (Real.sqrt (σ / 2) * (1 / Real.sqrt (2 * σ))) * y α *
                    Matrix.trace ((P α)ᵀ * ρ) +
                  (y α) ^ 2 / Real.sqrt (2 * σ) ^ 2 := by ring
          _ = (σ / 2) * (Matrix.trace ((P α)ᵀ * ρ)) ^ 2 -
                y α * Matrix.trace ((P α)ᵀ * ρ) + (y α) ^ 2 / (2 * σ) := by
                rw [h2, h3, hprod]
                ring
      linarith
    have hySum :
        0 ≤ (σ / 2) * (∑ α : Fin m, (Matrix.trace ((P α)ᵀ * ρ)) ^ 2) -
          (∑ α : Fin m, y α * Matrix.trace ((P α)ᵀ * ρ)) +
          (∑ α : Fin m, (y α) ^ 2) / (2 * σ) := by
      have hs := Finset.sum_nonneg fun α (_ : α ∈ Finset.univ) => hyα α
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_div] at hs
      exact hs
    have hquad :
        y₀ * Matrix.trace ρ + ∑ α : Fin m, y α * Matrix.trace ((P α)ᵀ * ρ) ≤
          (σ / 2) * L2 * frobNormSq ρ +
            (y₀ ^ 2 + ∑ α : Fin m, (y α) ^ 2) / (2 * σ) := by
      have hKs := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ σ / 2)
      have hsplit : (y₀ ^ 2 + ∑ α : Fin m, (y α) ^ 2) / (2 * σ) =
          y₀ ^ 2 / (2 * σ) + (∑ α : Fin m, (y α) ^ 2) / (2 * σ) := by ring
      linarith
    have hcoef : ((1 - τ * σ * L2) / (2 * τ)) * frobNormSq ρ =
        frobNormSq ρ / (2 * τ) - (σ / 2) * L2 * frobNormSq ρ := by
      have hτne : τ ≠ 0 := hτ.ne'
      field_simp [hτne]
    change ((1 - τ * σ * L2) / (2 * τ)) * frobNormSq ρ ≤ _
    linarith
end FrobeniusNormAndPDHG

section SpectralLiftAndKleinInequality

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Predicate that a real `n × n` matrix `U` is orthogonal (`Uᵀ U = 1` and `U Uᵀ = 1`). -/
def IsOrthogonalMatrix (U : Matrix n n ℝ) : Prop :=
  Uᵀ * U = 1 ∧ U * Uᵀ = 1

theorem isOrthogonalMatrix_unitary {U : Matrix n n ℝ} (hU : U ∈ Matrix.unitaryGroup n ℝ) :
    IsOrthogonalMatrix U := by
  rcases Matrix.mem_unitaryGroup_iff.mp hU with h1
  rcases Matrix.mem_unitaryGroup_iff'.mp hU with h2
  have hstar : (starRingEnd ℝ) = RingHom.id ℝ := rfl
  refine ⟨?_, ?_⟩
  · simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose, hstar] using h2
  · simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose, hstar] using h1

theorem frobInner_conj_orthogonal {U : Matrix n n ℝ} (hU : IsOrthogonalMatrix U)
    (A B : Matrix n n ℝ) :
    frobInner (U * A * Uᵀ) (U * B * Uᵀ) = frobInner A B := by
  rcases hU with ⟨hUtU, _hUUt⟩
  simp only [frobInner]
  calc
    Matrix.trace ((U * A * Uᵀ)ᵀ * (U * B * Uᵀ))
        = Matrix.trace (U * (Aᵀ * (Uᵀ * U) * B) * Uᵀ) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Matrix.trace (U * (Aᵀ * B) * Uᵀ) := by rw [hUtU, Matrix.mul_one]
    _ = Matrix.trace (Uᵀ * (U * (Aᵀ * B))) := Matrix.trace_mul_comm _ Uᵀ
    _ = Matrix.trace ((Uᵀ * U) * (Aᵀ * B)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Aᵀ * B) := by rw [hUtU, Matrix.one_mul]

theorem frobNormSq_conj_orthogonal {U : Matrix n n ℝ} (hU : IsOrthogonalMatrix U)
    (A : Matrix n n ℝ) :
    frobNormSq (U * A * Uᵀ) = frobNormSq A :=
  frobInner_conj_orthogonal hU A A

theorem isOrthogonalMatrix_transpose_mul {U V : Matrix n n ℝ}
    (hU : IsOrthogonalMatrix U) (hV : IsOrthogonalMatrix V) :
    IsOrthogonalMatrix (Uᵀ * V) := by
  rcases hU with ⟨hUtU, hUUt⟩
  rcases hV with ⟨hVtV, hVVt⟩
  constructor
  · calc (Uᵀ * V)ᵀ * (Uᵀ * V)
        = Vᵀ * (U * Uᵀ) * V := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Vᵀ * V := by rw [hUUt, Matrix.mul_one]
    _ = 1 := hVtV
  · calc (Uᵀ * V) * (Uᵀ * V)ᵀ
        = Uᵀ * (V * Vᵀ) * U := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Uᵀ * U := by rw [hVVt, Matrix.mul_one]
    _ = 1 := hUtU

theorem orthogonal_row_sq_sum_eq_one {W : Matrix n n ℝ} (hW : IsOrthogonalMatrix W) (i : n) :
    ∑ j : n, (W i j) ^ 2 = 1 := by
  have h1 : (W * Wᵀ) i i = 1 := by rw [hW.2]; simp
  simpa [Matrix.mul_apply, sq] using h1

theorem orthogonal_col_sq_sum_eq_one {W : Matrix n n ℝ} (hW : IsOrthogonalMatrix W) (j : n) :
    ∑ i : n, (W i j) ^ 2 = 1 := by
  have h1 : (Wᵀ * W) j j = 1 := by rw [hW.1]; simp
  simpa [Matrix.mul_apply, sq] using h1

private lemma trace_orth_diag_mul_diag (W : Matrix n n ℝ) (lam g : n → ℝ) :
    Matrix.trace (W * Matrix.diagonal lam * Wᵀ * Matrix.diagonal g) =
      ∑ i : n, ∑ j : n, (W i j) ^ 2 * (lam j * g i) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    ∑ x : n, (∑ x_1 : n, (∑ x_2 : n, W i x_2 * if x_2 = x_1 then lam x_2 else 0) * W x x_1) *
        (if x = i then g x else 0)
        = (∑ x_1 : n, (∑ x_2 : n, W i x_2 * if x_2 = x_1 then lam x_2 else 0) * W i x_1) *
            g i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hx
            simp [hx]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
    _ = (∑ j : n, W i j * lam j * W i j) * g i := by
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hk
            simp [hk]
          · intro hj
            exact absurd (Finset.mem_univ j) hj
    _ = ∑ j : n, W i j ^ 2 * (lam j * g i) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring

/-- Exact Frobenius pairing between non-commuting orthogonally diagonalized matrices:
`⟪V diag(lam) Vᵀ, U diag(g) Uᵀ⟫_F = ∑ i, ∑ j, (W i j)² * (lam j * g i)` for `W = Uᵀ V`. -/
theorem frobInner_conj_diagonal_orthogonal
    (U V : Matrix n n ℝ) (lam g : n → ℝ) :
    frobInner (V * Matrix.diagonal lam * Vᵀ) (U * Matrix.diagonal g * Uᵀ) =
      ∑ i : n, ∑ j : n, ((Uᵀ * V) i j) ^ 2 * (lam j * g i) := by
  have hWtr :
      frobInner (V * Matrix.diagonal lam * Vᵀ) (U * Matrix.diagonal g * Uᵀ) =
        Matrix.trace ((Uᵀ * V) * Matrix.diagonal lam * (Uᵀ * V)ᵀ * Matrix.diagonal g) := by
    have hWt : (Uᵀ * V)ᵀ = Vᵀ * U := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hVt : (V * Matrix.diagonal lam * Vᵀ)ᵀ = V * Matrix.diagonal lam * Vᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    simp only [frobInner]
    rw [hVt, hWt]
    calc
      Matrix.trace (V * Matrix.diagonal lam * Vᵀ * (U * Matrix.diagonal g * Uᵀ))
          = Matrix.trace ((V * Matrix.diagonal lam * Vᵀ * (U * Matrix.diagonal g)) * Uᵀ) := by
              simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Uᵀ * (V * Matrix.diagonal lam * Vᵀ * (U * Matrix.diagonal g))) :=
              Matrix.trace_mul_comm _ Uᵀ
      _ = Matrix.trace (Uᵀ * V * Matrix.diagonal lam * (Vᵀ * U) * Matrix.diagonal g) := by
            simp only [Matrix.mul_assoc]
  rw [hWtr]
  exact trace_orth_diag_mul_diag (Uᵀ * V) lam g

/-- **Noncommutative Matrix Klein Inequality**: for arbitrary non-commuting
positive-definite real matrices `ρ = V diag(lam) Vᵀ` (`lam > 0`) and
`ρ* = U diag(ν*) Uᵀ` (`ν* > 0`),
`0 ≤ ∑ lam_j log lam_j - ∑ ν*_i log ν*_i - ⟪ρ - ρ*, U diag(1 + log ν*) Uᵀ⟫_F`. -/
theorem matrixKleinInequality
    {U V : Matrix n n ℝ} (hU : IsOrthogonalMatrix U) (hV : IsOrthogonalMatrix V)
    {lam νStar : n → ℝ} (hlam : ∀ j, 0 < lam j) (hν : ∀ i, 0 < νStar i) :
    0 ≤ (∑ j : n, lam j * Real.log (lam j)) -
        (∑ i : n, νStar i * Real.log (νStar i)) -
        frobInner (V * Matrix.diagonal lam * Vᵀ - U * Matrix.diagonal νStar * Uᵀ)
          (U * Matrix.diagonal (fun i => 1 + Real.log (νStar i)) * Uᵀ) := by
  let W : Matrix n n ℝ := Uᵀ * V
  have hW : IsOrthogonalMatrix W := isOrthogonalMatrix_transpose_mul hU hV
  let g : n → ℝ := fun i => 1 + Real.log (νStar i)
  have hρg :
      frobInner (V * Matrix.diagonal lam * Vᵀ) (U * Matrix.diagonal g * Uᵀ) =
        ∑ i : n, ∑ j : n, (W i j) ^ 2 * (lam j * g i) :=
    frobInner_conj_diagonal_orthogonal U V lam g
  have hσg :
      frobInner (U * Matrix.diagonal νStar * Uᵀ) (U * Matrix.diagonal g * Uᵀ) =
        ∑ i : n, νStar i * g i := by
    rw [frobInner_conj_orthogonal hU]
    simp [frobInner_eq_sum, Matrix.diagonal_apply]
  have hsum_lam :
      ∑ j : n, lam j * Real.log (lam j) =
        ∑ i : n, ∑ j : n, (W i j) ^ 2 * (lam j * Real.log (lam j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, orthogonal_col_sq_sum_eq_one hW j, one_mul]
  have hsum_ν :
      ∑ i : n, νStar i * Real.log (νStar i) =
        ∑ i : n, ∑ j : n, (W i j) ^ 2 * (νStar i * Real.log (νStar i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, orthogonal_row_sq_sum_eq_one hW i, one_mul]
  have hsum_σg :
      ∑ i : n, νStar i * g i =
        ∑ i : n, ∑ j : n, (W i j) ^ 2 * (νStar i * g i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, orthogonal_row_sq_sum_eq_one hW i, one_mul]
  have hpointwise : ∀ i j : n,
      0 ≤ (W i j) ^ 2 * (lam j * Real.log (lam j) - νStar i * Real.log (νStar i) -
        (lam j - νStar i) * g i) := by
    intro i j
    refine mul_nonneg (sq_nonneg _) ?_
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hν i) (hlam j))
    have hmul := mul_le_mul_of_nonneg_left hlog (hlam j).le
    rw [Real.log_div (hν i).ne' (hlam j).ne'] at hmul
    have hdiv : lam j * (νStar i / lam j - 1) = νStar i - lam j := by
      field_simp [(hlam j).ne']
    rw [hdiv] at hmul
    have hg : (lam j - νStar i) * g i = (lam j - νStar i) + (lam j - νStar i) * Real.log (νStar i) := by
      dsimp [g]; ring
    have hgoal : 0 ≤ lam j * Real.log (lam j) - νStar i * Real.log (νStar i) - (lam j - νStar i) * g i := by linarith
    exact hgoal
  have htot := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hpointwise i j
  rw [frobInner_sub_left, hρg, hσg, hsum_lam, hsum_ν, hsum_σg]
  simp only [← Finset.sum_sub_distrib]
  have hsub_eq : ∀ (w l_val nu_val l_log nu_log g_val : ℝ), w * l_log - w * nu_log - (w * (l_val * g_val) - w * (nu_val * g_val)) = w * (l_log - nu_log - (l_val - nu_val) * g_val) := by intro w lv nv ll nl gv; ring
  convert htot using 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    hsub_eq ((W i j) ^ 2) (lam j) (νStar i) (lam j * Real.log (lam j)) (νStar i * Real.log (νStar i)) (g i)

private lemma real_spectral_eq {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal hM.eigenvalues *
      (hM.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  have hs := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  have hstar : (starRingEnd ℝ) = RingHom.id ℝ := rfl
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose, hstar] using hs

/-- **Noncommutative Matrix Lambert-$W_0$ Strong-Convexity Global Optimality**:
Given any real symmetric matrix `M` with spectral decomposition
`M = U diag(d) Uᵀ` (`U = hM.eigenvectorUnitary`) and optimal eigenvalues `νStar`
satisfying the scalar KKT equation `entropyProxEquation (τ / β) (d i) (νStar i)`,
the matrix `ρStar = U diag(νStar) Uᵀ` globally minimizes the Frobenius-proximal
von Neumann free energy over **all** positive-definite symmetric matrices `ρ`
(including matrices `ρ` that do not commute with `M`), with quadratic curvature
gap `‖ρ - ρ*‖_F² / (2τ)`. -/
theorem symmetric_matrix_lambertW_prox_strongConvex_optimality
    {M ρ : Matrix n n ℝ} (hM : M.IsHermitian) (hρ : ρ.IsHermitian)
    (hρPos : ∀ j : n, 0 < hρ.eigenvalues j)
    {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β)
    {νStar : n → ℝ}
    (hStat : ∀ i : n, entropyProxEquation (τ / β) (hM.eigenvalues i) (νStar i)) :
    frobNormSq (ρ - (hM.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal νStar *
        (hM.eigenvectorUnitary : Matrix n n ℝ)ᵀ) / (2 * τ) ≤
      (frobNormSq (ρ - M) / (2 * τ) +
          (∑ j : n, hρ.eigenvalues j * Real.log (hρ.eigenvalues j)) / β) -
        (frobNormSq (((hM.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal νStar *
            (hM.eigenvectorUnitary : Matrix n n ℝ)ᵀ) - M) / (2 * τ) +
          (∑ i : n, νStar i * Real.log (νStar i)) / β) := by
  let U : Matrix n n ℝ := (hM.eigenvectorUnitary : Matrix n n ℝ)
  let V : Matrix n n ℝ := (hρ.eigenvectorUnitary : Matrix n n ℝ)
  let ρStar : Matrix n n ℝ := U * Matrix.diagonal νStar * Uᵀ
  have hU : IsOrthogonalMatrix U := isOrthogonalMatrix_unitary hM.eigenvectorUnitary.prop
  have hV : IsOrthogonalMatrix V := isOrthogonalMatrix_unitary hρ.eigenvectorUnitary.prop
  have hM_spec : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := real_spectral_eq hM
  have hρ_spec : ρ = V * Matrix.diagonal hρ.eigenvalues * Vᵀ := real_spectral_eq hρ
  have hν_pos : ∀ i, 0 < νStar i := fun i => (hStat i).1
  have hklein := matrixKleinInequality hU hV hρPos hν_pos
  have hklein' : 0 ≤ ((∑ j : n, hρ.eigenvalues j * Real.log (hρ.eigenvalues j)) -
      (∑ i : n, νStar i * Real.log (νStar i)) -
      frobInner (ρ - ρStar) (U * Matrix.diagonal (fun i => 1 + Real.log (νStar i)) * Uᵀ)) / β :=
    div_nonneg (by simpa [← hρ_spec, ρStar] using hklein) hβ.le
  have hthree :
      frobNormSq (ρ - M) - frobNormSq (ρStar - M) - frobNormSq (ρ - ρStar) =
        2 * frobInner (ρ - ρStar) (ρStar - M) := by
    have hsplit : ρ - M = (ρ - ρStar) + (ρStar - M) := by abel
    rw [hsplit]
    simp only [frobNormSq, frobInner_add_left, frobInner_add_right, frobInner_symm (ρStar - M) (ρ - ρStar)]
    rw [two_mul]
    abel
  have hDiffMat :
      (ρStar - M) = U * Matrix.diagonal (fun i => νStar i - hM.eigenvalues i) * Uᵀ := by
    conv_lhs => rw [hM_spec]
    dsimp [ρStar]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  have hKktDiagZero :
      (1 / τ) • Matrix.diagonal (fun i => νStar i - hM.eigenvalues i) +
        (1 / β) • Matrix.diagonal (fun i => 1 + Real.log (νStar i)) = 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.zero_apply,
      smul_eq_mul]
    split_ifs with hij
    · subst hij
      have hEq : νStar i + (τ / β) * (1 + Real.log (νStar i)) = hM.eigenvalues i :=
        (hStat i).2
      have hτne : τ ≠ 0 := hτ.ne'
      have hβne : β ≠ 0 := hβ.ne'
      field_simp [hτne, hβne]
      have hmul := congrArg (fun x => x * β) hEq
      have hr : (νStar i + (τ / β) * (1 + Real.log (νStar i))) * β =
          νStar i * β + τ * (1 + Real.log (νStar i)) := by
        field_simp [hβne]
      rw [hr] at hmul
      linarith
    · simp
  have hLinearZero :
      frobInner (ρ - ρStar) (ρStar - M) / τ +
        frobInner (ρ - ρStar) (U * Matrix.diagonal (fun i => 1 + Real.log (νStar i)) * Uᵀ) / β = 0 := by
    have h1 :
        frobInner (ρ - ρStar) (ρStar - M) / τ =
          frobInner (ρ - ρStar)
            (U * ((1 / τ) • Matrix.diagonal (fun i => νStar i - hM.eigenvalues i)) * Uᵀ) := by
      rw [hDiffMat, div_eq_inv_mul, ← one_div, ← frobInner_smul_right,
        Matrix.mul_smul, Matrix.smul_mul]
    have h2 :
        frobInner (ρ - ρStar) (U * Matrix.diagonal (fun i => 1 + Real.log (νStar i)) * Uᵀ) / β =
          frobInner (ρ - ρStar)
            (U * ((1 / β) • Matrix.diagonal (fun i => 1 + Real.log (νStar i))) * Uᵀ) := by
      rw [div_eq_inv_mul, ← one_div, ← frobInner_smul_right,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [h1, h2, ← frobInner_add_right, ← Matrix.add_mul, ← Matrix.mul_add, hKktDiagZero]
    simp [frobInner]
  have hDiffThree :
      (frobNormSq (ρ - M) - frobNormSq (ρStar - M) - frobNormSq (ρ - ρStar)) / (2 * τ) =
        frobInner (ρ - ρStar) (ρStar - M) / τ := by
    rw [hthree]
    have hτne : τ ≠ 0 := hτ.ne'
    field_simp [hτne]
  have hGoal :
      frobNormSq (ρ - ρStar) / (2 * τ) ≤
        (frobNormSq (ρ - M) / (2 * τ) +
            (∑ j : n, hρ.eigenvalues j * Real.log (hρ.eigenvalues j)) / β) -
          (frobNormSq (ρStar - M) / (2 * τ) +
            (∑ i : n, νStar i * Real.log (νStar i)) / β) := by
    have hsub1 :
        frobNormSq (ρ - M) / (2 * τ) - frobNormSq (ρStar - M) / (2 * τ) -
            frobNormSq (ρ - ρStar) / (2 * τ) =
          frobInner (ρ - ρStar) (ρStar - M) / τ := by
      linarith [show (frobNormSq (ρ - M) - frobNormSq (ρStar - M) - frobNormSq (ρ - ρStar)) / (2 * τ) =
        frobNormSq (ρ - M) / (2 * τ) - frobNormSq (ρStar - M) / (2 * τ) -
          frobNormSq (ρ - ρStar) / (2 * τ) by ring]
    have hsub2 :
        ((∑ j : n, hρ.eigenvalues j * Real.log (hρ.eigenvalues j)) -
            (∑ i : n, νStar i * Real.log (νStar i)) -
            frobInner (ρ - ρStar) (U * Matrix.diagonal (fun i => 1 + Real.log (νStar i)) * Uᵀ)) / β =
          (∑ j : n, hρ.eigenvalues j * Real.log (hρ.eigenvalues j)) / β -
            (∑ i : n, νStar i * Real.log (νStar i)) / β -
            frobInner (ρ - ρStar)
              (U * Matrix.diagonal (fun i => 1 + Real.log (νStar i)) * Uᵀ) / β := by
      ring
    linarith
  simpa [ρStar] using hGoal

end SpectralLiftAndKleinInequality

section LogTraceNormalization

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- Shift a real symmetric log-matrix by the scalar needed to give its
exponential a prescribed positive trace. -/
def logTraceNormalizedExponent (L : Matrix n n ℝ) (mass : ℝ) : Matrix n n ℝ :=
  L + Real.log (mass / Matrix.trace (NormedSpace.exp L)) • (1 : Matrix n n ℝ)

/-- The exponential of a real symmetric matrix is positive definite. The
proof writes it as `exp (L / 2)ᵀ * exp (L / 2)` and uses invertibility of the
matrix exponential. -/
private theorem exp_posDef_of_isSymm {L : Matrix n n ℝ} (hL : L.IsSymm) :
    (NormedSpace.exp L).PosDef := by
  let H : Matrix n n ℝ := (1 / 2 : ℝ) • L
  have hH : H.IsSymm := hL.smul (1 / 2 : ℝ)
  have hExpSymm : (NormedSpace.exp H).IsSymm := Matrix.IsSymm.exp hH
  have hExpUnit : IsUnit (NormedSpace.exp H) := Matrix.isUnit_exp H
  have hExpInjective : Function.Injective (NormedSpace.exp H).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hExpUnit
  have hGram : ((NormedSpace.exp H)ᴴ * NormedSpace.exp H).PosDef :=
    Matrix.PosDef.conjTranspose_mul_self (NormedSpace.exp H) hExpInjective
  have hHalf : H + H = L := by
    ext i j
    simp [H]
    ring
  have hExp : (NormedSpace.exp L : Matrix n n ℝ) = NormedSpace.exp H * NormedSpace.exp H := by
    rw [← hHalf]
    exact Matrix.exp_add_of_commute H H (Commute.refl H)
  have hStar : (NormedSpace.exp H)ᴴ = (NormedSpace.exp H)ᵀ := by
    ext i j
    simp [Matrix.conjTranspose]
  have hEquiv : (NormedSpace.exp H : Matrix n n ℝ) * NormedSpace.exp H =
      (NormedSpace.exp H)ᴴ * NormedSpace.exp H := by
    rw [hStar, hExpSymm.eq]
  rw [hExp, hEquiv]
  exact hGram

/-- Exact log-space trace normalization: shifting `L` by
`log (mass / tr (exp L)) I` scales its exponential by that positive scalar. -/
theorem exp_logTraceNormalizedExponent_eq_smul
    (L : Matrix n n ℝ) (hL : L.IsSymm) (mass : ℝ) (hmass : 0 < mass) :
    (NormedSpace.exp (logTraceNormalizedExponent L mass) : Matrix n n ℝ) =
      (mass / Matrix.trace (NormedSpace.exp L)) • NormedSpace.exp L := by
  let z : ℝ := Matrix.trace (NormedSpace.exp L)
  have hz : 0 < z := by
    dsimp [z]
    exact (exp_posDef_of_isSymm hL).trace_pos
  let c : ℝ := Real.log (mass / z)
  have hcomm : Commute L (c • (1 : Matrix n n ℝ)) :=
    (Commute.one_right L).smul_right c
  rw [logTraceNormalizedExponent, Matrix.exp_add_of_commute L (c • (1 : Matrix n n ℝ)) hcomm]
  have hscalar : (NormedSpace.exp (c • (1 : Matrix n n ℝ)) : Matrix n n ℝ) =
      Real.exp c • (1 : Matrix n n ℝ) := by
    have hdiag : c • (1 : Matrix n n ℝ) = Matrix.diagonal (fun _ : n => c) := by
      ext i j
      simp [Matrix.one_apply, Matrix.diagonal_apply]
    rw [hdiag, Matrix.exp_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [Real.exp_eq_exp_ℝ]
  rw [hscalar]
  have hexp : Real.exp c = mass / z := by
    dsimp [c]
    exact Real.exp_log (div_pos hmass hz)
  rw [hexp]
  simp [z]

/-- The shifted exponential is positive definite and has exactly the requested
trace. This is a finite real symmetric matrix identity, not a claim about a
particular GPU implementation or a coupled Euler-angle solver. -/
theorem logTraceNormalizedExponent_exp_posDef_and_trace
    (L : Matrix n n ℝ) (hL : L.IsSymm) (mass : ℝ) (hmass : 0 < mass) :
    (NormedSpace.exp (logTraceNormalizedExponent L mass) : Matrix n n ℝ).PosDef ∧
      Matrix.trace (NormedSpace.exp (logTraceNormalizedExponent L mass)) = mass := by
  have hz : 0 < Matrix.trace (NormedSpace.exp L) :=
    (exp_posDef_of_isSymm hL).trace_pos
  rw [exp_logTraceNormalizedExponent_eq_smul L hL mass hmass]
  constructor
  · exact (exp_posDef_of_isSymm hL).smul (div_pos hmass hz)
  · rw [Matrix.trace_smul, smul_eq_mul]
    field_simp [hz.ne']

end LogTraceNormalization

end InfoGeometry.Canonical.MatrixPDHGSpectralLift

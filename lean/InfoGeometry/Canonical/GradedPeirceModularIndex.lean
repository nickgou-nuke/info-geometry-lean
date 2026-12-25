/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.DrazinPeirceSpectralResolvent
import InfoGeometry.Canonical.ArithmeticModularFredholmFamily
import InfoGeometry.Canonical.Berezinian

noncomputable section
namespace InfoGeometry.Canonical.GradedPeirceModularIndex
open Matrix GradedSpectralResolvent DrazinPeirceSpectralResolvent
open InfoGeometry.Canonical.ModularFiniteQuillenMetric
open InfoGeometry.Canonical.ArithmeticModularFredholmFamily
open InfoGeometry.Canonical.PrimeExponentialHessian

section Blocks
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def block (E : Matrix ι ι 𝕜) (O : Matrix κ κ 𝕜) : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜 :=
  Matrix.fromBlocks E 0 0 O

def evenProjector : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜 := block 1 0
def oddProjector : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜 := block 0 1

def grading : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜 := block 1 (-1)

theorem block_mul (A B : Matrix ι ι 𝕜) (C D : Matrix κ κ 𝕜) :
    block A C * block B D = block (A*B) (C*D) := by
  simp [block, Matrix.fromBlocks_multiply]

theorem grading_square :
    (grading : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜) * grading = 1 := by
  rw [grading, block_mul]
  simp [block, Matrix.fromBlocks_one]

theorem peirce_projectors :
    (evenProjector : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜) * evenProjector = evenProjector ∧
    (oddProjector : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜) * oddProjector = oddProjector ∧
    (evenProjector : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜) * oddProjector = 0 := by
  simp only [evenProjector, oddProjector, block_mul, Matrix.mul_zero, Matrix.zero_mul, mul_one, one_mul]
  simp [block, Matrix.fromBlocks_zero]

theorem block_pencil (E : Matrix ι ι 𝕜) (O : Matrix κ κ 𝕜) (z : 𝕜) :
    pencil (block E O) z = block (pencil E z) (pencil O z) := by
  ext i j
  cases i <;> cases j <;> simp [pencil, block, Matrix.smul_apply, Matrix.one_apply]

def blockCertificate (E : Matrix ι ι 𝕜) (O : Matrix κ κ 𝕜) (z : 𝕜)
    (CE : InverseCertificate (pencil E z)) (CO : InverseCertificate (pencil O z)) :
    InverseCertificate (pencil (block E O) z) where
  inverse := block CE.inverse CO.inverse
  left := by rw [block_pencil, block_mul, CE.left, CO.left, block, Matrix.fromBlocks_one]
  right := by rw [block_pencil, block_mul, CE.right, CO.right, block, Matrix.fromBlocks_one]

theorem block_trace (E : Matrix ι ι 𝕜) (O : Matrix κ κ 𝕜) :
    (block E O).trace = E.trace + O.trace := by
  simp [Matrix.trace, Matrix.diag, block, Fintype.sum_sum_type]

theorem weighted_trace (E : Matrix ι ι 𝕜) (O : Matrix κ κ 𝕜) :
    (grading * block E O).trace = supertrace E O := by
  rw [grading, block_mul, one_mul, neg_mul, one_mul, block_trace, Matrix.trace_neg]
  simp [supertrace, sub_eq_add_neg]

/-- The supertrace is an ordinary trace against the grading operator
on the genuine full Peirce block resolvent. -/
theorem full_peirce_trace_resolvent (E : Matrix ι ι 𝕜) (O : Matrix κ κ 𝕜) (z : 𝕜)
    (CE : InverseCertificate (pencil E z)) (CO : InverseCertificate (pencil O z)) :
    deriv (spectralBerezinian E O) z / spectralBerezinian E O z =
      (grading * (blockCertificate E O z CE CO).inverse).trace := by
  rw [spectral_log_derivative E O z CE CO]
  exact (weighted_trace CE.inverse CO.inverse).symm

end Blocks

section Modular

abbrev Mode (m : ℕ) := Unit ⊕ Fin m

def modeValues (m : ℕ) (H : ℝ) : Mode m → ℝ :=
  Sum.elim (fun _ => H) (fun _ => 0)

def modularMatrix (m : ℕ) (H : ℝ) : Matrix (Mode m) (Mode m) ℝ :=
  Matrix.diagonal (modeValues m H)

def coordinates {m : ℕ} (x : ℝ × (Fin m → ℝ)) : Mode m → ℝ :=
  Sum.elim (fun _ => x.1) x.2

/-- This is the matrix of the prior actual square modular block, not a
new unrelated scalar surrogate. -/
theorem modular_matrix_realizes (m : ℕ) (H : ℝ) (x : ℝ × (Fin m → ℝ)) :
    modularMatrix m H *ᵥ coordinates x = coordinates (modularBlock m m H x) := by
  funext i
  rw [modularMatrix, Matrix.mulVec_diagonal, modular_block_apply]
  cases i <;> simp [coordinates, modeValues]

theorem modular_pencil (m : ℕ) (H z : ℝ) :
    pencil (modularMatrix m H) z =
      Matrix.diagonal (fun i : Mode m => z - modeValues m H i) := by
  ext i j
  by_cases h : i = j <;> simp [pencil, modularMatrix, Matrix.one_apply, Matrix.diagonal_apply, h]

def modularCertificate (m : ℕ) (H z : ℝ) (hz : z ≠ 0) (hH : z ≠ H) :
    InverseCertificate (pencil (modularMatrix m H) z) where
  inverse := Matrix.diagonal (fun i : Mode m => (z-modeValues m H i)⁻¹)
  left := by
    rw [modular_pencil, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    cases i <;> simp [modeValues, hz, sub_ne_zero.mpr hH]
  right := by
    rw [modular_pencil, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    cases i <;> simp [modeValues, hz, sub_ne_zero.mpr hH]

theorem modular_resolvent_trace (m : ℕ) (H z : ℝ) (hz : z ≠ 0) (hH : z ≠ H) :
    (modularCertificate m H z hz hH).inverse.trace = (z-H)⁻¹ + (m:ℝ)*z⁻¹ := by
  change (Matrix.diagonal (fun i : Mode m => (z-modeValues m H i)⁻¹)).trace = _
  rw [Matrix.trace_diagonal, Fintype.sum_sum_type]
  simp [modeValues, nsmul_eq_mul]

theorem modular_spectralDet (m : ℕ) (H z : ℝ) :
    spectralDet (modularMatrix m H) z = (z-H)*z^m := by
  rw [spectralDet, modular_pencil, Matrix.det_diagonal, Fintype.prod_sum_type]
  simp [modeValues]

private lemma scalar_index_pole (a b c d : ℝ) :
    (a + b * d⁻¹) - (a + c * d⁻¹) = (b - c) / d := by ring

/-- The same active mode in the two grades cancels exactly, leaving the
Fredholm index as the coefficient of the zero-mode resolvent pole. -/
theorem modular_graded_index_pole (m n : ℕ) (H z : ℝ) (hz : z ≠ 0) (hH : z ≠ H) :
    deriv (spectralBerezinian (modularMatrix m H) (modularMatrix n H)) z /
      spectralBerezinian (modularMatrix m H) (modularMatrix n H) z =
        ((modularCLM m n H).index : ℝ) / z := by
  rw [spectral_log_derivative _ _ z (modularCertificate m H z hz hH)
    (modularCertificate n H z hz hH)]
  unfold supertrace
  rw [modular_resolvent_trace, modular_resolvent_trace, modular_clm_index]
  push_cast
  exact scalar_index_pole _ _ _ _

theorem arithmetic_prime_index_pole (P : PrimeFamily) (m n : ℕ) (t z : ℝ)
    (hz : z ≠ 0) (hH : z ≠ P.hessian t) :
    deriv (spectralBerezinian (modularMatrix m (P.hessian t))
      (modularMatrix n (P.hessian t))) z /
      spectralBerezinian (modularMatrix m (P.hessian t)) (modularMatrix n (P.hessian t)) z =
      ((primeFredholm P m n t).index : ℝ) / z :=
  modular_graded_index_pole m n (P.hessian t) z hz hH

/-- Drazin inverse for the actual active-mode modular matrix. -/
def modularDrazin (m : ℕ) (H : ℝ) (hH : H ≠ 0) : DrazinWitness (modularMatrix m H) where
  inverse := modularMatrix m H⁻¹
  index := 1
  commute := by
    unfold modularMatrix
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  reflexive := by
    unfold modularMatrix
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    cases i <;> simp [modeValues, hH]
  power := by
    unfold modularMatrix
    rw [Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal, Matrix.diagonal_pow]
    congr 1
    funext i
    cases i <;> simp [modeValues, pow_succ, hH]

theorem modular_radical_trace (m : ℕ) (H : ℝ) (hH : H ≠ 0) :
    (modularDrazin m H hH).radical.trace = m := by
  change (1-modularMatrix m H * modularMatrix m H⁻¹).trace = _
  rw [Matrix.trace_sub, Matrix.trace_one]
  unfold modularMatrix
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fintype.sum_sum_type]
  simp [modeValues, hH, Fintype.card_sum]

theorem modular_drazin_index (m n : ℕ) (H : ℝ) (hH : H ≠ 0) :
    supertrace (modularDrazin m H hH).radical (modularDrazin n H hH).radical =
      ((modularCLM m n H).index : ℝ) := by
  rw [supertrace, modular_radical_trace, modular_radical_trace, modular_clm_index]
  push_cast
  rfl

theorem real_spectralBer_owner {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (E : Matrix ι ι ℝ) (O : Matrix κ κ ℝ)
    (z : ℝ) (hz : spectralDet O z ≠ 0) :
    spectralBerezinian E O z =
      InfoGeometry.Canonical.Berezinian.ber (spectralDet E z) (spectralDet O z) hz := rfl

end Modular
end InfoGeometry.Canonical.GradedPeirceModularIndex

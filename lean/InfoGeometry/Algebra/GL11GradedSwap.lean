/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Kronecker
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.LinearAlgebra.Matrix.Notation
import InfoGeometry.Algebra.SupermatrixKoszul
import InfoGeometry.Superalgebra.GLpqRootWeightLattices
import InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge

/-!
# The finite `ℂ^(1|1)` graded swap

This file fixes the standard two-site tensor basis

`(00, 01, 10, 11)`.

The local parity is `Γ = diag(1,-1)`.  The graded swap acts by

`τ̂ (eᵢ ⊗ eⱼ) = (-1)^(|i||j|) eⱼ ⊗ eᵢ`.

Consequently it agrees with the ordinary swap on `00`, `01`, and `10`, and
negates the odd--odd vector `11`.  All results are direct finite matrix
theorems; no integrability or continuum-limit claim is made here.
-/

namespace InfoGeometry.Algebra.GL11GradedSwap

open Matrix
open scoped Kronecker Matrix

/-- The local `1|1` parity matrix `diag(1,-1)`. -/
def localParity : Matrix (Fin 2) (Fin 2) ℂ :=
  InfoGeometry.Algebra.SupermatrixKoszul.parityBlock

/-- Total parity `Γ ⊗ Γ` in the standard basis `(00,01,10,11)`. -/
def totalParity : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, -1, 0, 0;
     0, 0, -1, 0;
     0, 0, 0, 1]

/-- Ordinary two-site swap in the standard tensor basis. -/
def ordinarySwap : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, 0, 1, 0;
     0, 1, 0, 0;
     0, 0, 0, 1]

/-- Koszul graded swap on `ℂ^(1|1) ⊗ ℂ^(1|1)`. -/
def gradedSwap : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, 0, 1, 0;
     0, 1, 0, 0;
     0, 0, 0, -1]

/-- The local parity is involutive. -/
theorem localParity_sq :
    localParity * localParity = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [localParity, InfoGeometry.Algebra.SupermatrixKoszul.parityBlock,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- Tensor-basis index `0` decodes as the even-even pair `(0,0)`. -/
@[simp]
theorem finProdFinEquiv_symm_zero :
    (finProdFinEquiv.symm (0 : Fin 4) : Fin 2 × Fin 2) = (0, 0) := by
  decide

/-- Tensor-basis index `1` decodes as the even-odd pair `(0,1)`. -/
@[simp]
theorem finProdFinEquiv_symm_one :
    (finProdFinEquiv.symm (1 : Fin 4) : Fin 2 × Fin 2) = (0, 1) := by
  decide

/-- Tensor-basis index `2` decodes as the odd-even pair `(1,0)`. -/
@[simp]
theorem finProdFinEquiv_symm_two :
    (finProdFinEquiv.symm (2 : Fin 4) : Fin 2 × Fin 2) = (1, 0) := by
  decide

/-- Tensor-basis index `3` decodes as the odd-odd pair `(1,1)`. -/
@[simp]
theorem finProdFinEquiv_symm_three :
    (finProdFinEquiv.symm (3 : Fin 4) : Fin 2 × Fin 2) = (1, 1) := by
  decide

/-- The displayed total parity is exactly the Kronecker product `Γ ⊗ Γ`. -/
theorem totalParity_eq_kronecker :
    totalParity =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (localParity ⊗ₖ localParity) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [totalParity, localParity,
      InfoGeometry.Algebra.SupermatrixKoszul.parityBlock, finProdFinEquiv,
      Fin.divNat, Fin.modNat]

/-- The graded swap fixes the even--even basis vector `|00⟩`. -/
theorem gradedSwap_mulVec_00 :
    gradedSwap.mulVec ![(1 : ℂ), 0, 0, 0] = ![(1 : ℂ), 0, 0, 0] := by
  funext i
  fin_cases i <;>
    simp [gradedSwap, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The graded swap sends `|01⟩` to `|10⟩`. -/
theorem gradedSwap_mulVec_01 :
    gradedSwap.mulVec ![(0 : ℂ), 1, 0, 0] = ![(0 : ℂ), 0, 1, 0] := by
  funext i
  fin_cases i <;>
    simp [gradedSwap, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The graded swap sends `|10⟩` to `|01⟩`. -/
theorem gradedSwap_mulVec_10 :
    gradedSwap.mulVec ![(0 : ℂ), 0, 1, 0] = ![(0 : ℂ), 1, 0, 0] := by
  funext i
  fin_cases i <;>
    simp [gradedSwap, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The odd--odd basis vector acquires the Koszul sign. -/
theorem gradedSwap_mulVec_11 :
    gradedSwap.mulVec ![(0 : ℂ), 0, 0, 1] = ![(0 : ℂ), 0, 0, -1] := by
  funext i
  fin_cases i <;>
    simp [gradedSwap, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The graded swap is an involution. -/
theorem gradedSwap_sq :
    gradedSwap * gradedSwap = (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gradedSwap, Matrix.mul_apply, Fin.sum_univ_four]

/-- The graded swap preserves total parity. -/
theorem gradedSwap_commutes_totalParity :
    gradedSwap * totalParity = totalParity * gradedSwap := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gradedSwap, totalParity, Matrix.mul_apply, Fin.sum_univ_four]

/-- The Koszul swap is genuinely different from the ordinary swap. -/
theorem gradedSwap_ne_ordinarySwap :
    gradedSwap ≠ ordinarySwap := by
  intro h
  have h33 := congrFun (congrFun h (3 : Fin 4)) (3 : Fin 4)
  change (-1 : ℂ) = 1 at h33
  norm_num at h33

section GLpqSuperalgebraAndRootLatticeBridge

open InfoGeometry.Superalgebra.GLpqRootWeightLattices
open InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge

/-- Canonical basis identification `Fin 1 ⊕ Fin 1 ≃ Fin 2` for `ℂ^(1|1)`. -/
def gl11BasisEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv

private theorem gl11BasisEquiv_symm_zero :
    gl11BasisEquiv.symm (0 : Fin 2) = Sum.inl 0 := by decide

private theorem gl11BasisEquiv_symm_one :
    gl11BasisEquiv.symm (1 : Fin 2) = Sum.inr 0 := by decide

/-- The diagonal of `localParity` matches the `ℤ₂` superalgebra grading `glpqParity` on `gl(1|1)`. -/
theorem localParity_diag_eq_glpqParity (i : Fin 2) :
    localParity i i = if glpqParity (gl11BasisEquiv.symm i) = 0 then (1 : ℂ) else -1 := by
  fin_cases i <;>
    simp [localParity, InfoGeometry.Algebra.SupermatrixKoszul.parityBlock,
      gl11BasisEquiv_symm_zero, gl11BasisEquiv_symm_one, glpqParity]

/-- `localParity` is the complexified `gl(1|1)` signature/grading operator `η_{1,1}`. -/
theorem localParity_eq_reindex_etaPQ :
    localParity =
      Matrix.reindex gl11BasisEquiv gl11BasisEquiv ((etaPQ 1 1).map (Int.cast : ℤ → ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [localParity, InfoGeometry.Algebra.SupermatrixKoszul.parityBlock,
      gl11BasisEquiv_symm_zero, gl11BasisEquiv_symm_one, etaPQ]

/-- Supertrace on `GLpqSuperalgebra 1 1 ℂ` equals `tr(localParity * X)`. -/
theorem supertrace_eq_trace_localParity_mul (X : GLpqSuperalgebra 1 1 ℂ) :
    supertrace X =
      Matrix.trace (localParity * Matrix.reindex gl11BasisEquiv gl11BasisEquiv X) := by
  simp [supertrace, Matrix.trace, Fin.sum_univ_two, localParity,
    InfoGeometry.Algebra.SupermatrixKoszul.parityBlock, Matrix.vecMul, dotProduct,
    gl11BasisEquiv_symm_zero, gl11BasisEquiv_symm_one, sub_eq_add_neg]

/-- Even `gl(1|1)` supermatrices reindex to diagonal `evenBlock` matrices. -/
theorem reindex_glpqEvenPart_eq_evenBlock (X : GLpqSuperalgebra 1 1 ℂ) :
    Matrix.reindex gl11BasisEquiv gl11BasisEquiv (glpqEvenPart X) =
      InfoGeometry.Algebra.SupermatrixKoszul.evenBlock
        (X (Sum.inl 0) (Sum.inl 0)) (X (Sum.inr 0) (Sum.inr 0)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gl11BasisEquiv_symm_zero, gl11BasisEquiv_symm_one, glpqEvenPart,
      InfoGeometry.Algebra.SupermatrixKoszul.evenBlock]

/-- Odd `gl(1|1)` supermatrices reindex to off-diagonal `oddBlock` matrices. -/
theorem reindex_glpqOddPart_eq_oddBlock (X : GLpqSuperalgebra 1 1 ℂ) :
    Matrix.reindex gl11BasisEquiv gl11BasisEquiv (glpqOddPart X) =
      InfoGeometry.Algebra.SupermatrixKoszul.oddBlock
        (X (Sum.inl 0) (Sum.inr 0)) (X (Sum.inr 0) (Sum.inl 0)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gl11BasisEquiv_symm_zero, gl11BasisEquiv_symm_one, glpqOddPart,
      InfoGeometry.Algebra.SupermatrixKoszul.oddBlock]

/-- Entrywise identification of `gradedSwap` with the Koszul parity sign `(-1)^(|u||v|)` from `glpqParity`. -/
theorem gradedSwap_entry_eq_koszulSign (i j : Fin 4) :
    gradedSwap i j =
      let p : Fin 2 × Fin 2 := finProdFinEquiv.symm j
      if i = finProdFinEquiv p.swap then
        (if glpqParity (gl11BasisEquiv.symm p.1) = 1 ∧
            glpqParity (gl11BasisEquiv.symm p.2) = 1
          then (-1 : ℂ) else 1)
      else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [gradedSwap, gl11BasisEquiv_symm_zero, gl11BasisEquiv_symm_one, glpqParity,
      finProdFinEquiv, Fin.divNat, Fin.modNat]

/-- The `gl(1|1)` isotropic root Gram matrix `!![0, 2; 2, 0]` is twice the `sl(2|1)` hyperbolic cell `gramC2`. -/
theorem gl11RootGram_eq_two_smul_gramC2 :
    gl11RootGram = (2 : ℤ) • gramC2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gl11RootGram, gramC2]

/-- `gl11RootGram` is symmetric and even on the diagonal, yet non-unimodular (`det = -4`) in `ℤ^{1,1}`. -/
theorem gl11RootGram_even_symm_nonunimodular :
    gl11RootGramᵀ = gl11RootGram ∧
    (∀ i : Fin 2, 2 ∣ gl11RootGram i i) ∧
    gl11RootGram.det = -4 ∧
    (gl11RootGram.det ≠ 1 ∧ gl11RootGram.det ≠ -1) := by
  refine ⟨?_, ?_, gl11RootGram_det, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [gl11RootGram]
  · intro i; fin_cases i <;> simp [gl11RootGram]
  · rw [gl11RootGram_det]; constructor <;> omega

/-- By contrast, `sl(2|1)` Model II `gramC2 = !![0, 1; 1, 0]` is even, symmetric, and unimodular (`det = -1`). -/
theorem sl21_gramC2_even_symm_unimodular :
    gramC2ᵀ = gramC2 ∧
    (∀ i : Fin 2, 2 ∣ gramC2 i i) ∧
    gramC2.det = -1 := by
  have h := sl21OddGram_even_symm_unimodular 1
  refine ⟨h.1, ?_, h.2.2⟩
  intro i
  fin_cases i
  · exact h.2.1.1
  · exact h.2.1.2

/-- Explicit root-lattice contrast between non-unimodular `gl(1|1)` (`det = -4`, index-2 in `ℤ^{1,1}`)
    and unimodular self-dual `sl(2|1)` (`gramC2`, `det = -1`). -/
theorem gl11_vs_sl21_lattice_contrast :
    gl11RootGram = (2 : ℤ) • gramC2 ∧
    gl11RootGram.det = -4 ∧
    gramC2.det = -1 ∧
    (∀ n m : ℤ,
      dotProduct ![n, m] (gl11RootGram *ᵥ ![n, m]) =
        2 * dotProduct ![n, m] (gramC2 *ᵥ ![n, m])) ∧
    (gl11RootGram.map (Int.cast : ℤ → ℚ) * gl11DualGramQ = 1) := by
  refine ⟨gl11RootGram_eq_two_smul_gramC2, gl11RootGram_det, sl21_gramC2_even_symm_unimodular.2.2,
    ?_, gl11RootGram_mul_dual_eq_one⟩
  intro n m
  simp [gl11RootGram, gramC2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

end GLpqSuperalgebraAndRootLatticeBridge

section T16MatrixWitnesses

def mat2CA : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def mat2CB : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem mat2C_mul_noncomm : mat2CA * mat2CB ≠ mat2CB * mat2CA := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp [mat2CA, mat2CB, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Non-commutativity witness involving `localParity` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem localParity_mul_noncomm : localParity * mat2CA ≠ mat2CA * localParity := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp [localParity, InfoGeometry.Algebra.SupermatrixKoszul.parityBlock, mat2CA,
    Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

def mat4CA : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

def mat4CB : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 4) (Fin 4) ℂ`. -/
theorem mat4C_mul_noncomm : mat4CA * mat4CB ≠ mat4CB * mat4CA := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 0) h
  simp [mat4CA, mat4CB, Matrix.mul_apply, Fin.sum_univ_four] at h00

/-- Non-commutativity witness involving `gradedSwap` in `Matrix (Fin 4) (Fin 4) ℂ`. -/
theorem gradedSwap_mul_noncomm : gradedSwap * mat4CA ≠ mat4CA * gradedSwap := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 1) h
  simp [gradedSwap, mat4CA, Matrix.mul_apply, Fin.sum_univ_four] at h01

end T16MatrixWitnesses

end InfoGeometry.Algebra.GL11GradedSwap

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

set_option autoImplicit false

/-!
# Finite-Stage Casimir Charges and Commuting Cartan Matrices

This module formalizes:
1. **Finite-Spectrum Casimir Charges**:
   The higher Casimir conserved invariants $I_k(\theta) = 2 \sum_{i=1}^n \theta_i^{2k}$ for $\mathfrak{gl}(n)$,
   their specializations to quadratic and quartic Casimirs ($k = 1, 2$),
   and Weyl reflection / sign invariance $I_k(-\theta) = I_k(\theta)$.
2. **Finite-Stage Embeddings & Invariance**:
   The stage embedding $\mathrm{embed}_n : R^n \to R^{n+1}$ by appending zero,
   the finite iterate `embedChain`, and preservation of each higher Casimir
   at every finite stage reached by that iterate.
3. **Commuting Cartan Matrices**:
   The doubled Cartan diagonal operator carrier $H(\theta) \in \mathrm{Mat}_{2n}(R)$,
   its abelian subalgebra commutativity $[H(\theta_1), H(\theta_2)] = 0$,
   and the vanishing commutator of any two such Cartan matrices.
4. **Matrix Trace Identities**:
   Evaluation on the fundamental $2 \times 2$ Cartan block, trace powers $\mathrm{tr}(H^2) = 2\theta^2$
   and $\mathrm{tr}(H^4) = 2\theta^4$, matching the spectrum Casimir charges in dimension 1.
-/

namespace Experimental.Sandbox.Integrable.SatoCasimirColimitHierarchy

open Matrix
open scoped BigOperators

variable {R : Type*} [CommRing R]

/-! ### Section 1: Finite Spectrum & Higher Casimirs -/

/-- Finite spectrum configuration of dimension `n` over commutative ring `R`. -/
abbrev Spectrum (n : ℕ) (R : Type*) := Fin n → R

/-- The $k$-th higher Casimir conserved charge:
$$I_k(\theta) = 2 \sum_{i \in \mathrm{Fin}\,n} \theta_i^{2k}.$$ -/
def casimirCharge (k : ℕ) {n : ℕ} (θ : Fin n → R) : R :=
  2 * ∑ i : Fin n, (θ i) ^ (2 * k)

/-- Quadratic Casimir charge ($k = 1$): $I_1(\theta) = 2 \sum \theta_i^2$. -/
theorem casimirTwo_eq {n : ℕ} (θ : Fin n → R) :
    casimirCharge 1 θ = 2 * ∑ i : Fin n, (θ i) ^ 2 := by
  dsimp [casimirCharge]

/-- Quartic Casimir charge ($k = 2$): $I_2(\theta) = 2 \sum \theta_i^4$. -/
theorem casimirFour_eq {n : ℕ} (θ : Fin n → R) :
    casimirCharge 2 θ = 2 * ∑ i : Fin n, (θ i) ^ 4 := by
  dsimp [casimirCharge]

/-- Even powers absorb signs in any ring: $(-x)^{2k} = x^{2k}$. -/
lemma neg_pow_two_mul (x : R) (k : ℕ) : (-x) ^ (2 * k) = x ^ (2 * k) := by
  rw [pow_mul, neg_sq, ← pow_mul]

/-- Weyl reflection invariance of individual coordinate flip:
negating the $j$-th spectrum coordinate preserves every higher Casimir charge. -/
theorem casimirCharge_neg_coord (k : ℕ) {n : ℕ} (θ : Fin n → R) (j : Fin n) :
    casimirCharge k (fun i => if i = j then -θ i else θ i) = casimirCharge k θ := by
  dsimp [casimirCharge]
  congr 1
  apply Fintype.sum_congr
  intro i
  split_ifs with h
  · rw [h, neg_pow_two_mul]
  · rfl

/-- Total sign inversion invariance: $I_k(-\theta) = I_k(\theta)$. -/
theorem casimirCharge_neg_all (k : ℕ) {n : ℕ} (θ : Fin n → R) :
    casimirCharge k (-θ) = casimirCharge k θ := by
  dsimp [casimirCharge]
  congr 1
  apply Fintype.sum_congr
  intro i
  exact neg_pow_two_mul (θ i) k

/-! ### Section 2: Inductive Tower Bonding Maps & Invariance -/

/-- Canonical bonding map embedding spectrum $R^n \hookrightarrow R^{n+1}$ by appending zero. -/
def embed (n : ℕ) (θ : Fin n → R) : Fin (n + 1) → R :=
  Fin.snoc θ (0 : R)

/-- Single-step Casimir conservation along the inductive tower:
appending zero preserves every positive higher Casimir charge $I_k$ ($k > 0$). -/
theorem casimirCharge_embed (k : ℕ) (hk : 0 < k) {n : ℕ} (θ : Fin n → R) :
    casimirCharge k (embed n θ) = casimirCharge k θ := by
  dsimp [casimirCharge, embed]
  have hk_ne : k ≠ 0 := Nat.ne_of_gt hk
  have h2k : 2 * k ≠ 0 := Nat.mul_ne_zero (by decide) hk_ne
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_pow h2k, add_zero]

/-- Multi-step embedding from stage `n` to stage `n + m`. -/
def embedChain (n : ℕ) : (m : ℕ) → (Fin n → R) → (Fin (n + m) → R)
  | 0, θ => θ
  | m + 1, θ => embed (n + m) (embedChain n m θ)

/-- Every finite iterate of the stage embedding preserves each positive-degree
Casimir charge. -/
theorem casimirCharge_embedChain (k : ℕ) (hk : 0 < k) {n : ℕ} (m : ℕ) (θ : Fin n → R) :
    casimirCharge k (embedChain n m θ) = casimirCharge k θ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [embedChain]
    rw [casimirCharge_embed k hk, ih]

/-! ### Section 3: Integrability & Commuting Flows -/

/-- Doubled Cartan diagonal operator carrier in $\mathrm{Mat}_{2n}(R)$:
$$H(\theta) = \begin{pmatrix} \mathrm{diag}(\theta) & 0 \\ 0 & \mathrm{diag}(-\theta) \end{pmatrix}.$$ -/
def cartanDiagonal {n : ℕ} (θ : Fin n → R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.fromBlocks (Matrix.diagonal θ) 0 0 (Matrix.diagonal (-θ))

/-- Integrability: all doubled Cartan diagonal operators commute. -/
theorem cartanDiagonal_comm {n : ℕ} (θ₁ θ₂ : Fin n → R) :
    cartanDiagonal θ₁ * cartanDiagonal θ₂ = cartanDiagonal θ₂ * cartanDiagonal θ₁ := by
  dsimp [cartanDiagonal]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have h1 : Matrix.diagonal θ₁ * Matrix.diagonal θ₂ = Matrix.diagonal θ₂ * Matrix.diagonal θ₁ := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact mul_comm (θ₁ i) (θ₂ i)
  have h2 : Matrix.diagonal (-θ₁) * Matrix.diagonal (-θ₂) = Matrix.diagonal (-θ₂) * Matrix.diagonal (-θ₁) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact mul_comm (-θ₁ i) (-θ₂ i)
  rw [h1, h2]

/-- Vanishing of the Cartan Lie bracket: $[H(\theta_1), H(\theta_2)] = 0$. -/
theorem cartan_bracket_zero {n : ℕ} (θ₁ θ₂ : Fin n → R) :
    cartanDiagonal θ₁ * cartanDiagonal θ₂ - cartanDiagonal θ₂ * cartanDiagonal θ₁ = 0 := by
  rw [cartanDiagonal_comm, sub_self]

/-! ### Section 4: Matrix Trace Casimir Agreement -/

/-- The fundamental $2 \times 2$ Cartan block for a single spectrum value $\theta$. -/
def mat2Cartan (θ : R) : Matrix (Fin 2) (Fin 2) R :=
  !![θ, 0;
     0, -θ]

/-- The ambient matrix carrier is noncommutative whenever its coefficient ring is nontrivial.
This does not contradict the commuting Cartan diagonal subfamily above. -/
theorem mat2_noncommutative [Nontrivial R] :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h (0 : Fin 2)) (0 : Fin 2)
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Matrix multiplication identity for the squared $2 \times 2$ Cartan block. -/
theorem mat2_mul_self (θ : R) :
    mat2Cartan θ * mat2Cartan θ = !![θ ^ 2, 0; 0, θ ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> (
    simp [mat2Cartan, Matrix.mul_apply, Fin.sum_univ_two]
    try ring
  )

/-- Quadratic trace agreement: $\mathrm{tr}(H(\theta)^2) = 2\theta^2$. -/
theorem mat2_trace_sq (θ : R) :
    Matrix.trace (mat2Cartan θ * mat2Cartan θ) = 2 * θ ^ 2 := by
  rw [mat2_mul_self, Matrix.trace_fin_two_of]
  ring

/-- Matrix multiplication identity for the quartic $2 \times 2$ Cartan block. -/
theorem mat2_mul_sq_sq (θ : R) :
    (mat2Cartan θ * mat2Cartan θ) * (mat2Cartan θ * mat2Cartan θ) = !![θ ^ 4, 0; 0, θ ^ 4] := by
  rw [mat2_mul_self]
  ext i j
  fin_cases i <;> fin_cases j <;> (
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    try ring
  )

/-- Quartic trace agreement: $\mathrm{tr}(H(\theta)^4) = 2\theta^4$. -/
theorem mat2_trace_pow4 (θ : R) :
    Matrix.trace ((mat2Cartan θ * mat2Cartan θ) * (mat2Cartan θ * mat2Cartan θ)) = 2 * θ ^ 4 := by
  rw [mat2_mul_sq_sq, Matrix.trace_fin_two_of]
  ring

/-- Dimension-1 Casimir charge agreement for $k = 1$: $I_1(\theta) = 2\theta^2$. -/
theorem casimirTwo_dim1_eq (θ : R) :
    casimirCharge 1 (fun (_ : Fin 1) => θ) = 2 * θ ^ 2 := by
  dsimp [casimirCharge]
  rw [Fin.sum_univ_one]
  try ring

/-- Dimension-1 Casimir charge agreement for $k = 2$: $I_2(\theta) = 2\theta^4$. -/
theorem casimirFour_dim1_eq (θ : R) :
    casimirCharge 2 (fun (_ : Fin 1) => θ) = 2 * θ ^ 4 := by
  dsimp [casimirCharge]
  rw [Fin.sum_univ_one]
  try ring

end Experimental.Sandbox.Integrable.SatoCasimirColimitHierarchy

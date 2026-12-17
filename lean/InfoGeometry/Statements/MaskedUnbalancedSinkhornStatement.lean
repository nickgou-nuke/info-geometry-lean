/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic

/-!
# Pure-Mathlib Contract: Masked Unbalanced Sinkhorn, Convolved Dictionaries & Backfitted NMU

Zero-internal-import mathematical statement for independent external auditing.
-/

namespace InfoGeometry.Statements

open scoped BigOperators

/-- Standalone claim over finite index types (`Type`):
1. Two-sided diagonal Sinkhorn scaling `diag(u) * S * diag(v)` strictly preserves zero entries
   outside any mask `E : A → B → Prop`.
2. Convolving a column-stochastic template matrix `W` by a column-stochastic detector kernel `K`
   preserves entrywise nonnegativity and exact unit column sums (`∑ i, (K * W) i a = 1`).
3. Updating a single edge `S[a₀, b₀] ← s'` within the backfitting residual cap
   `s' * U i a₀ * V j b₀ ≤ M i j - (U S Vᵀ)_{ij} + S a₀ b₀ * U i a₀ * V j b₀` preserves
   global entrywise underapproximation `≤ M i j`. -/
def MaskedUnbalancedSinkhornClaim : Prop :=
  (∀ {A B : Type} (E : A → B → Prop) (S : Matrix A B ℝ) (u : A → ℝ) (v : B → ℝ),
    (∀ a b, ¬ E a b → S a b = 0) →
    (∀ a b, ¬ E a b → u a * S a b * v b = 0)) ∧
  (∀ {I KIdx A : Type} [Fintype I] [Fintype KIdx] [Fintype A]
    (K : Matrix I KIdx ℝ) (W : Matrix KIdx A ℝ),
    (∀ i k, 0 ≤ K i k) → (∀ k, ∑ i : I, K i k = 1) →
    (∀ k a, 0 ≤ W k a) → (∀ a, ∑ k : KIdx, W k a = 1) →
    (∀ i a, 0 ≤ (K * W) i a) ∧ (∀ a, ∑ i : I, (K * W) i a = 1)) ∧
  (∀ {I J A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M : Matrix I J ℝ) (U : Matrix I A ℝ) (S : Matrix A B ℝ) (V : Matrix J B ℝ)
    (a₀ : A) (b₀ : B) (s' : ℝ),
    (∀ i j, s' * U i a₀ * V j b₀ ≤
      M i j - (∑ a : A, ∑ b : B, (U i a * S a b) * V j b) + S a₀ b₀ * U i a₀ * V j b₀) →
    (∀ i j,
      (∑ a : A, ∑ b : B,
        (U i a * (if a = a₀ ∧ b = b₀ then s' else S a b)) * V j b) ≤ M i j))

end InfoGeometry.Statements

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.EmergentSpacetimeSuperPoincareBridge
import InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge
import InfoGeometry.Quantum.PauliSoldering
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Super-Poincaré 4×4 Witness and Conformal Exponential Truncations

## i. Overview

This module formalizes R1 and R2 from the Super-Poincaré / conformal truncation
verification suite:
1. **BUCKET 1 — Algebraic Super-Poincaré 4×4 Witness (R1)**: Ring-polymorphic
   strictly upper-triangular 4×4 witness matrices `Q₁ = E₀₁ + E₂₃`, `Q₂ = E₁₃`,
   `P = E₀₃` over any ring `R`, together with full nilpotency, non-commutativity,
   anticommutator closure, centrality of `P`, index-lowering grading, and exact
   specialization to `superQ1Mat`, `superQ2Mat`, `superPMat` over `ℤ`.
2. **BUCKET 2 — Spinor/Twistor Rep Order-1 Exponential Truncation (R2, su(2,2))**:
   Pauli-basis conformal translation generators `P_μ^{(4)} = bruhatUpper4 (σ_μ)`
   satisfying pairwise vanishing `P_μ^{(4)} P_ν^{(4)} = 0`, arbitrary-order
   Taylor truncation `∑_{k=0}^N (1/k!) X^k = I₄ + X` for `N ≥ 1`, unit
   determinant, and homomorphism closure.
3. **BUCKET 3 — Embedding-Space Vector Rep Order-2 Truncation (R2, so(2,4))**:
   Split-signature 6×6 generators `P_μ^{(6)} = so24Trans6 (e_μ)` acting on the
   null cone `(n_-, n_+, e_μ)`, satisfying `(P_μ^{(6)} P_ν^{(6)}) n_- = -η_{μν} n_+`,
   `(x^μ P_μ^{(6)})² n_- = -x² n_+`, triple vanishing, arbitrary-order Taylor
   truncation for `N ≥ 2`, and the exact conformal light-cone lift.

## ii. Key results

- `super_q1_sq_zero`, `super_q2_sq_zero`, `super_p_sq_zero`: Nilpotency of `Q₁, Q₂, P`.
- `super_q1_q2_noncomm`, `super_anticomm_q1_q2`: Non-commutativity and `{Q₁, Q₂} = P ≠ 0`.
- `super_comm_q1_p`, `super_comm_q2_p`: Centrality `[Q₁, P] = [Q₂, P] = 0`.
- `bruhat_upper4_trunc_exp_eq`: Order-1 truncation of `truncExpMat (bruhatUpper4 X) N`.
- `so24_trans6_trunc_exp_eq`: Order-2 truncation of `truncExpMat (so24Trans6 x) N`.
- `so24_exp6_lightcone_lift_basis`: Exact conformal light-cone lift on `(n_-, e_μ, n_+)`.

## iii. Table of contents

- Section 1: Repaired 4×4 Super-Poincaré Witness (R1)
- Section 2: Order-1 Conformal Truncation in 4×4 Spinor Rep (R2)
- Section 3: Order-2 Conformal Truncation in 6×6 Vector Rep (R2)

## iv. References

- `InfoGeometry.Canonical.EmergentSpacetimeSuperPoincareBridge`
- `InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge`
- `InfoGeometry.Quantum.PauliSoldering`
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.SuperPoincareConformalTruncationBridge

open InfoGeometry.Canonical.EmergentSpacetimeSuperPoincare
open InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge
open InfoGeometry.Quantum.PauliSoldering
open scoped Matrix

/-! ## 1. Repaired 4×4 Super-Poincaré Witness (R1) -/

section SuperPoincareWitness

/-- Elementary `4 × 4` matrix unit `E_{ab}` over an arbitrary ring `R`. -/
def eMat4 {R : Type*} [Ring R] (a b : Fin 4) : Matrix (Fin 4) (Fin 4) R :=
  fun i j => if i = a ∧ j = b then 1 else 0

/-- First supercharge generator `Q₁ = E₀₁ + E₂₃` over any ring `R`. -/
def superQ1 {R : Type*} [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  eMat4 0 1 + eMat4 2 3

/-- Second supercharge generator `Q₂ = E₁₃` over any ring `R`. -/
def superQ2 {R : Type*} [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  eMat4 1 3

/-- Composite translation generator `P = E₀₃` over any ring `R`. -/
def superP {R : Type*} [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  eMat4 0 3

/-- Noncommutative commutator `[X, Y] = X * Y - Y * X` over any ring `R`. -/
def commNC {A : Type*} [Ring A] (X Y : A) : A :=
  X * Y - Y * X

/-- Specialization of `superQ1` to `ℤ` equals `superQ1Mat`. -/
lemma super_q1_int_eq_super_q1_mat :
    (superQ1 : Matrix (Fin 4) (Fin 4) ℤ) = superQ1Mat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [superQ1, eMat4, superQ1Mat]

/-- Specialization of `superQ2` to `ℤ` equals `superQ2Mat`. -/
lemma super_q2_int_eq_super_q2_mat :
    (superQ2 : Matrix (Fin 4) (Fin 4) ℤ) = superQ2Mat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [superQ2, eMat4, superQ2Mat]

/-- Specialization of `superP` to `ℤ` equals `superPMat`. -/
lemma super_p_int_eq_super_p_mat :
    (superP : Matrix (Fin 4) (Fin 4) ℤ) = superPMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [superP, eMat4, superPMat]

/-- Nilpotency of the first supercharge: `Q₁² = 0` over any ring `R`. -/
lemma super_q1_sq_zero {R : Type*} [Ring R] :
    (superQ1 : Matrix (Fin 4) (Fin 4) R) * superQ1 = 0 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [superQ1, eMat4]

/-- Nilpotency of the second supercharge: `Q₂² = 0` over any ring `R`. -/
lemma super_q2_sq_zero {R : Type*} [Ring R] :
    (superQ2 : Matrix (Fin 4) (Fin 4) R) * superQ2 = 0 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [superQ2, eMat4]

/-- Nilpotency of the composite momentum: `P² = 0` over any ring `R`. -/
lemma super_p_sq_zero {R : Type*} [Ring R] :
    (superP : Matrix (Fin 4) (Fin 4) R) * superP = 0 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [superP, eMat4]

/-- Product identity `Q₁ * Q₂ = P` over any ring `R`. -/
lemma super_q1_mul_q2 {R : Type*} [Ring R] :
    (superQ1 : Matrix (Fin 4) (Fin 4) R) * superQ2 = superP := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [superQ1, superQ2, superP, eMat4]

/-- Reverse product vanishing: `Q₂ * Q₁ = 0` over any ring `R`. -/
lemma super_q2_mul_q1 {R : Type*} [Ring R] :
    (superQ2 : Matrix (Fin 4) (Fin 4) R) * superQ1 = 0 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [superQ1, superQ2, eMat4]

/-- The composite translation witness `P = E₀₃` is nonzero over any nontrivial ring `R`. -/
lemma super_p_ne_zero {R : Type*} [Ring R] [Nontrivial R] :
    (superP : Matrix (Fin 4) (Fin 4) R) ≠ 0 := by
  intro h
  have h03 := congrArg (fun M => M 0 3) h
  simp [superP, eMat4] at h03

/-- Explicit `4 × 4` non-commutativity witness over any nontrivial ring `R`:
`Q₁ * Q₂ ≠ Q₂ * Q₁`. -/
lemma super_q1_q2_noncomm {R : Type*} [Ring R] [Nontrivial R] :
    (superQ1 : Matrix (Fin 4) (Fin 4) R) * superQ2 ≠ superQ2 * superQ1 := by
  rw [super_q1_mul_q2, super_q2_mul_q1]
  exact super_p_ne_zero

/-- Supercharge anticommutator closure: `{Q₁, Q₂} = P` over any ring `R`. -/
lemma super_anticomm_q1_q2 {R : Type*} [Ring R] :
    anticommNC (superQ1 : Matrix (Fin 4) (Fin 4) R) superQ2 = superP := by
  rw [anticommNC, super_q1_mul_q2, super_q2_mul_q1, add_zero]

/-- The supercharge anticommutator `{Q₁, Q₂}` is nonzero over any nontrivial ring `R`. -/
lemma super_anticomm_q1_q2_ne_zero {R : Type*} [Ring R] [Nontrivial R] :
    anticommNC (superQ1 : Matrix (Fin 4) (Fin 4) R) superQ2 ≠ 0 := by
  rw [super_anticomm_q1_q2]
  exact super_p_ne_zero

/-- Annihilation identity `Q₁ * P = 0` over any ring `R`. -/
lemma super_q1_mul_p {R : Type*} [Ring R] :
    (superQ1 : Matrix (Fin 4) (Fin 4) R) * superP = 0 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [superQ1, superP, eMat4]

/-- Annihilation identity `P * Q₁ = 0` over any ring `R`. -/
lemma super_p_mul_q1 {R : Type*} [Ring R] :
    (superP : Matrix (Fin 4) (Fin 4) R) * superQ1 = 0 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [superQ1, superP, eMat4]

/-- Annihilation identity `Q₂ * P = 0` over any ring `R`. -/
lemma super_q2_mul_p {R : Type*} [Ring R] :
    (superQ2 : Matrix (Fin 4) (Fin 4) R) * superP = 0 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [superQ2, superP, eMat4]

/-- Annihilation identity `P * Q₂ = 0` over any ring `R`. -/
lemma super_p_mul_q2 {R : Type*} [Ring R] :
    (superP : Matrix (Fin 4) (Fin 4) R) * superQ2 = 0 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [superQ2, superP, eMat4]

/-- Centrality of `P` with respect to `Q₁`: `[Q₁, P] = 0` over any ring `R`. -/
lemma super_comm_q1_p {R : Type*} [Ring R] :
    commNC (superQ1 : Matrix (Fin 4) (Fin 4) R) superP = 0 := by
  rw [commNC, super_q1_mul_p, super_p_mul_q1, sub_zero]

/-- Centrality of `P` with respect to `Q₂`: `[Q₂, P] = 0` over any ring `R`. -/
lemma super_comm_q2_p {R : Type*} [Ring R] :
    commNC (superQ2 : Matrix (Fin 4) (Fin 4) R) superP = 0 := by
  rw [commNC, super_q2_mul_p, super_p_mul_q2, sub_zero]

/-- Every nonzero entry of `Q₁` is strictly upper-triangular (`i < j`,
lowering `3 → 2` and `1 → 0`). -/
lemma super_q1_strictly_upper {R : Type*} [Ring R] (i j : Fin 4)
    (hij : (superQ1 : Matrix (Fin 4) (Fin 4) R) i j ≠ 0) : i < j := by
  fin_cases i <;> fin_cases j <;> simp [superQ1, eMat4] at hij ⊢

/-- Every nonzero entry of `Q₂` is strictly upper-triangular (`i < j`, lowering `3 → 1`). -/
lemma super_q2_strictly_upper {R : Type*} [Ring R] (i j : Fin 4)
    (hij : (superQ2 : Matrix (Fin 4) (Fin 4) R) i j ≠ 0) : i < j := by
  fin_cases i <;> fin_cases j <;> simp [superQ2, eMat4] at hij ⊢

/-- Every nonzero entry of `P` is strictly upper-triangular (`i < j`, lowering `3 → 0`). -/
lemma super_p_strictly_upper {R : Type*} [Ring R] (i j : Fin 4)
    (hij : (superP : Matrix (Fin 4) (Fin 4) R) i j ≠ 0) : i < j := by
  fin_cases i <;> fin_cases j <;> simp [superP, eMat4] at hij ⊢

/-- Index-lowering ladder witness: `Q₁ (Q₂ e₃) = P e₃ = e₀` while `Q₂ (Q₁ e₃) = 0`. -/
lemma super_ladder_lowering_e3 {R : Type*} [Ring R] :
    (superQ1 : Matrix (Fin 4) (Fin 4) R) *ᵥ
        ((superQ2 : Matrix (Fin 4) (Fin 4) R) *ᵥ Pi.single 3 (1 : R)) =
        Pi.single 0 (1 : R) ∧
      (superQ2 : Matrix (Fin 4) (Fin 4) R) *ᵥ
        ((superQ1 : Matrix (Fin 4) (Fin 4) R) *ᵥ Pi.single 3 (1 : R)) = 0 := by
  constructor
  · rw [Matrix.mulVec_mulVec, super_q1_mul_q2]
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    fin_cases i <;> simp [superP, eMat4]
  · rw [Matrix.mulVec_mulVec, super_q2_mul_q1, Matrix.zero_mulVec]

/-- Concrete `ℤ` matrix witness completion: `superPMat² = 0`. -/
lemma super_p_mat_sq_zero : superPMat * superPMat = 0 := by
  rw [← super_p_int_eq_super_p_mat]
  exact super_p_sq_zero

/-- Concrete `ℤ` matrix witness completion: `superQ2Mat * superQ1Mat = 0`. -/
lemma super_q2_mat_mul_q1_mat : superQ2Mat * superQ1Mat = 0 := by
  rw [← super_q1_int_eq_super_q1_mat, ← super_q2_int_eq_super_q2_mat]
  exact super_q2_mul_q1

/-- Concrete `ℤ` matrix witness completion: `superQ1Mat * superPMat = 0` and
`superPMat * superQ1Mat = 0`. -/
lemma super_q1_mat_annihilates_p_mat :
    superQ1Mat * superPMat = 0 ∧ superPMat * superQ1Mat = 0 := by
  rw [← super_q1_int_eq_super_q1_mat, ← super_p_int_eq_super_p_mat]
  exact ⟨super_q1_mul_p, super_p_mul_q1⟩

/-- Concrete `ℤ` matrix witness completion: `superQ2Mat * superPMat = 0` and
`superPMat * superQ2Mat = 0`. -/
lemma super_q2_mat_annihilates_p_mat :
    superQ2Mat * superPMat = 0 ∧ superPMat * superQ2Mat = 0 := by
  rw [← super_q2_int_eq_super_q2_mat, ← super_p_int_eq_super_p_mat]
  exact ⟨super_q2_mul_p, super_p_mul_q2⟩

end SuperPoincareWitness

/-! ## 2. Order-1 Conformal Truncation in 4×4 Spinor Rep (R2) -/

section ConformalTruncation4

/-- Truncated matrix exponential series `∑_{k=0}^N (1 / k!) • A^k`. -/
def truncExpMat {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
    (A : Matrix ι ι K) (N : ℕ) : Matrix ι ι K :=
  ∑ k ∈ Finset.range (N + 1), ((Nat.factorial k : K)⁻¹) • (A ^ k)

/-- Indexed Pauli basis matrix `σ_μ` for `μ ∈ Fin 4`. -/
def pauliMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => σ0
  | 1 => σ1
  | 2 => σ2
  | 3 => σ3

/-- Conformal translation generator `P_μ^{(4)} = bruhatUpper4 (σ_μ)` in `Mat₄(ℂ)`. -/
def confGen4 (μ : Fin 4) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  bruhatUpper4 (pauliMat μ)

/-- Explicit `2 × 2` non-commutativity witness in `Mat₂(ℂ)`: `σ₁ * σ₂ ≠ σ₂ * σ₁`. -/
lemma pauli_sigma1_sigma2_noncomm : σ1 * σ2 ≠ σ2 * σ1 := by
  intro h
  have h00 := congrArg (fun M => M 0 0) h
  simp [σ1, σ2, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have him := congrArg Complex.im h00
  norm_num at him

/-- Explicit `4 × 4` block non-commutativity witness in `Mat_{2⊕2}(ℂ)`:
`bruhatUpper4 σ0 * bruhatLower4 σ0 ≠ bruhatLower4 σ0 * bruhatUpper4 σ0`. -/
lemma bruhat4_c_noncomm :
    bruhatUpper4 σ0 * bruhatLower4 σ0 ≠ bruhatLower4 σ0 * bruhatUpper4 σ0 := by
  intro h
  have h00 := congrArg (fun M => M (Sum.inl 0) (Sum.inl 0)) h
  simp [bruhatUpper4, bruhatLower4, σ0, Matrix.fromBlocks_multiply] at h00

/-- Linear combination of `P_μ^{(4)}` equals `bruhatUpper4 (solder x)`. -/
lemma conf_gen4_linear_combination (x : Fin 4 → ℂ) :
    (∑ μ : Fin 4, x μ • confGen4 μ) =
      bruhatUpper4 (InfoGeometry.Quantum.PauliSoldering.solder (x 0, x 1, x 2, x 3)) := by
  rw [Fin.sum_univ_four]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [confGen4, bruhatUpper4, pauliMat, InfoGeometry.Quantum.PauliSoldering.solder]

/-- Pairwise product of any two `4 × 4` conformal translation generators vanishes:
`P_μ^{(4)} * P_ν^{(4)} = 0`. -/
lemma conf_gen4_mul_zero (μ ν : Fin 4) : confGen4 μ * confGen4 ν = 0 := by
  rw [confGen4, confGen4]
  exact bruhat_upper4_mul_zero (pauliMat μ) (pauliMat ν)

/-- Every power `k ≥ 2` of `bruhatUpper4 X` vanishes identically. -/
lemma bruhat_upper4_pow_eq_zero {R : Type*} [CommRing R] (X : Matrix (Fin 2) (Fin 2) R)
    {k : ℕ} (hk : 2 ≤ k) : (bruhatUpper4 X) ^ k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
      rw [zero_add, pow_two]
      exact bruhat_upper4_mul_zero X X
  | succ m ih =>
      rw [Nat.add_right_comm m 1 2, pow_succ, ih (by omega), zero_mul]

/-- Order-1 truncation of the matrix exponential series in the `4 × 4` spinor rep:
for every `N ≥ 1`, `truncExpMat (bruhatUpper4 X) N = bruhatExpUpper4 X`. -/
lemma bruhat_upper4_trunc_exp_eq (X : Matrix (Fin 2) (Fin 2) ℂ)
    {N : ℕ} (hN : 1 ≤ N) :
    truncExpMat (bruhatUpper4 X) N = bruhatExpUpper4 X := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [truncExpMat]
  induction m with
  | zero =>
      rw [zero_add, Finset.sum_range_succ, Finset.sum_range_one]
      simp [Nat.factorial_zero, Nat.factorial_one, pow_zero, pow_one, bruhatExpUpper4]
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have hpow : (bruhatUpper4 X) ^ (m + (1 + 1)) = 0 :=
        bruhat_upper4_pow_eq_zero X (by omega)
      rw [hpow, smul_zero, add_zero]
      have hih := ih (by omega)
      simpa [Nat.add_assoc] using hih

/-- Pauli-contracted order-1 exponential truncation for `N ≥ 1`. -/
lemma conf_gen4_trunc_exp_eq (x : Fin 4 → ℂ) {N : ℕ} (hN : 1 ≤ N) :
    truncExpMat (∑ μ : Fin 4, x μ • confGen4 μ) N =
      bruhatExpUpper4
        (InfoGeometry.Quantum.PauliSoldering.solder (x 0, x 1, x 2, x 3)) := by
  rw [conf_gen4_linear_combination]
  exact bruhat_upper4_trunc_exp_eq _ hN

/-- Every order-1 Bruhat translation matrix `bruhatExpUpper4 X` has unit determinant. -/
lemma bruhat_exp_upper4_det_one {R : Type*} [CommRing R] (X : Matrix (Fin 2) (Fin 2) R) :
    (bruhatExpUpper4 X).det = 1 := by
  have hblk : bruhatExpUpper4 X = Matrix.fromBlocks 1 X 0 1 := by
    simp [bruhatExpUpper4, bruhatUpper4, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

/-- Order-1 truncated exponential homomorphism law for `N, M, K ≥ 1`. -/
lemma bruhat_upper4_trunc_exp_mul (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    {N M K : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hK : 1 ≤ K) :
    truncExpMat (bruhatUpper4 X) N * truncExpMat (bruhatUpper4 Y) M =
      truncExpMat (bruhatUpper4 (X + Y)) K := by
  rw [bruhat_upper4_trunc_exp_eq X hN, bruhat_upper4_trunc_exp_eq Y hM,
    bruhat_upper4_trunc_exp_eq (X + Y) hK]
  exact bruhat_exp_upper4_hom X Y

end ConformalTruncation4

/-! ## 3. Order-2 Conformal Truncation in 6×6 Vector Rep (R2) -/

section ConformalTruncation6

/-- Past null light-cone basis vector `n_- = e₄` in `Fin 6 → ℚ`. -/
def lcVecMinus : Fin 6 → ℚ :=
  Pi.single 4 1

/-- Future null light-cone basis vector `n_+ = e₅` in `Fin 6 → ℚ`. -/
def lcVecPlus : Fin 6 → ℚ :=
  Pi.single 5 1

/-- Spacetime embedding basis vector `e_μ` (`μ ∈ Fin 4`) in `Fin 6 → ℚ`. -/
def lcBasisVec (μ : Fin 4) : Fin 6 → ℚ :=
  Pi.single (Fin.castAdd 2 μ) 1

/-- Conformal translation basis generator `P_μ^{(6)} = so24Trans6 (e_μ)` in `Mat₆(ℚ)`. -/
def confGen6 (μ : Fin 4) : Matrix (Fin 6) (Fin 6) ℚ :=
  so24Trans6 (Pi.single μ 1)

/-- Explicit `6 × 6` non-commutativity witness: `P₀^{(6)}` and `J₂₄` do not commute. -/
lemma conf_gen6_metric_noncomm :
    confGen6 0 * so24Metric6 ≠ so24Metric6 * confGen6 0 := by
  intro h
  have h05 := congrArg (fun M => M 0 5) h
  simp [confGen6, Matrix.mul_apply, Fin.sum_univ_six, so24Trans6, so24Metric6, eta13] at h05

/-- Light-cone metric swaps `n_-` and `n_+`: `J₂₄ *ᵥ n_- = n_+`. -/
lemma so24_metric6_mul_minus : so24Metric6 *ᵥ lcVecMinus = lcVecPlus := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  fin_cases i <;> simp [so24Metric6, lcVecMinus, lcVecPlus]

/-- Light-cone metric swaps `n_+` and `n_-`: `J₂₄ *ᵥ n_+ = n_-`. -/
lemma so24_metric6_mul_plus : so24Metric6 *ᵥ lcVecPlus = lcVecMinus := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  fin_cases i <;> simp [so24Metric6, lcVecMinus, lcVecPlus]

/-- Light-cone normalization `n_-ᵀ J₂₄ n_+ = 1`. -/
lemma so24_metric6_pair_minus_plus :
    dotProduct lcVecMinus (so24Metric6 *ᵥ lcVecPlus) = 1 := by
  rw [so24_metric6_mul_plus, dotProduct, Fin.sum_univ_six]
  simp [lcVecMinus]

/-- Nullity of `n_-`: `n_-ᵀ J₂₄ n_- = 0`. -/
lemma so24_metric6_pair_minus_minus :
    dotProduct lcVecMinus (so24Metric6 *ᵥ lcVecMinus) = 0 := by
  rw [so24_metric6_mul_minus, dotProduct, Fin.sum_univ_six]
  simp [lcVecMinus, lcVecPlus]

/-- Nullity of `n_+`: `n_+ᵀ J₂₄ n_+ = 0`. -/
lemma so24_metric6_pair_plus_plus :
    dotProduct lcVecPlus (so24Metric6 *ᵥ lcVecPlus) = 0 := by
  rw [so24_metric6_mul_plus, dotProduct, Fin.sum_univ_six]
  simp [lcVecMinus, lcVecPlus]

/-- Linear combination of `P_μ^{(6)}` equals `so24Trans6 x`. -/
lemma conf_gen6_linear_combination (x : Fin 4 → ℚ) :
    (∑ μ : Fin 4, x μ • confGen6 μ) = so24Trans6 x := by
  ext i j
  rw [Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [confGen6, so24Trans6, eta13]

/-- Each basis generator `P_μ^{(6)}` is `J₂₄`-skew-adjoint. -/
lemma conf_gen6_metric_skew (μ : Fin 4) :
    (confGen6 μ)ᵀ * so24Metric6 + so24Metric6 * confGen6 μ = 0 := by
  rw [confGen6]
  exact so24_trans6_metric_skew (Pi.single μ 1)

/-- Second-order light-cone action of basis generators:
`(P_μ^{(6)} P_ν^{(6)}) *ᵥ n_- = -(η_{μν}) • n_+`. -/
lemma conf_gen6_mul_mul_minus (μ ν : Fin 4) :
    (confGen6 μ * confGen6 ν) *ᵥ lcVecMinus =
      (if μ = ν then -eta13 μ else 0) • lcVecPlus := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  fin_cases μ <;> fin_cases ν <;> fin_cases i <;>
    simp [confGen6, so24_trans6_mul_entry, minkowskiInner4Q, lcVecMinus, lcVecPlus, eta13]

/-- Quadratic light-cone action of `T(x) = so24Trans6 x`:
`T(x)² *ᵥ n_- = (-minkowskiSq4Q x) • n_+`. -/
lemma so24_trans6_sq_mul_minus (x : Fin 4 → ℚ) :
    (so24Trans6 x * so24Trans6 x) *ᵥ lcVecMinus = (-minkowskiSq4Q x) • lcVecPlus := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  fin_cases i <;> simp [so24_trans6_sq_entry, lcVecMinus, lcVecPlus]

/-- Every triple product of `6 × 6` basis generators vanishes:
`P_μ^{(6)} P_ν^{(6)} P_ρ^{(6)} = 0`. -/
lemma conf_gen6_triple_zero (μ ν ρ : Fin 4) :
    confGen6 μ * confGen6 ν * confGen6 ρ = 0 := by
  rw [confGen6, confGen6, confGen6]
  exact so24_trans6_triple_zero _ _ _

/-- Every power `k ≥ 3` of `so24Trans6 x` vanishes identically. -/
lemma so24_trans6_pow_eq_zero (x : Fin 4 → ℚ) {k : ℕ} (hk : 3 ≤ k) :
    (so24Trans6 x) ^ k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
      rw [zero_add, pow_succ, pow_two]
      exact so24_trans6_cube_zero x
  | succ m ih =>
      rw [Nat.add_right_comm m 1 3, pow_succ, ih (by omega), zero_mul]

/-- Order-2 truncation of the matrix exponential series in `𝔰𝔬(2, 4)`:
for every `N ≥ 2`, `truncExpMat (so24Trans6 x) N = so24Exp6 x`. -/
lemma so24_trans6_trunc_exp_eq (x : Fin 4 → ℚ) {N : ℕ} (hN : 2 ≤ N) :
    truncExpMat (so24Trans6 x) N = so24Exp6 x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [truncExpMat]
  induction m with
  | zero =>
      rw [zero_add, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hfac0 : Nat.factorial 0 = 1 := rfl
      have hfac1 : Nat.factorial 1 = 1 := rfl
      have hfac2 : Nat.factorial 2 = 2 := rfl
      simp [hfac0, hfac1, hfac2, pow_zero, pow_one, pow_two, so24Exp6, add_assoc]
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have hpow : (so24Trans6 x) ^ (m + (1 + 2)) = 0 :=
        so24_trans6_pow_eq_zero x (by omega)
      rw [hpow, smul_zero, add_zero]
      have hih := ih (by omega)
      simpa [Nat.add_assoc] using hih

/-- Basis-contracted order-2 exponential truncation for `N ≥ 2`. -/
lemma conf_gen6_trunc_exp_eq (x : Fin 4 → ℚ) {N : ℕ} (hN : 2 ≤ N) :
    truncExpMat (∑ μ : Fin 4, x μ • confGen6 μ) N = so24Exp6 x := by
  rw [conf_gen6_linear_combination]
  exact so24_trans6_trunc_exp_eq x hN

/-- Order-2 truncated exponential homomorphism law in `𝔰𝔬(2, 4)` for `N, M, K ≥ 2`. -/
lemma so24_trans6_trunc_exp_mul (x y : Fin 4 → ℚ)
    {N M K : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) (hK : 2 ≤ K) :
    truncExpMat (so24Trans6 x) N * truncExpMat (so24Trans6 y) M =
      truncExpMat (so24Trans6 (x + y)) K := by
  rw [so24_trans6_trunc_exp_eq x hN, so24_trans6_trunc_exp_eq y hM,
    so24_trans6_trunc_exp_eq (x + y) hK]
  exact so24_exp6_hom x y

/-- Exact conformal light-cone lift expressed directly in the null-cone basis
`(n_-, e_μ, n_+)`: `exp(T(x)) n_- = n_- + ∑_μ x_μ e_μ - (1/2) x² n_+`. -/
lemma so24_exp6_lightcone_lift_basis (x : Fin 4 → ℚ) :
    so24Exp6 x *ᵥ lcVecMinus =
      lcVecMinus + (∑ μ : Fin 4, x μ • lcBasisVec μ) -
        ((1 / 2 : ℚ) * minkowskiSq4Q x) • lcVecPlus := by
  rw [lcVecMinus, so24_exp6_lightcone_lift]
  ext i
  rw [Fin.sum_univ_four]
  fin_cases i <;> simp [lcVecPlus, lcBasisVec]

end ConformalTruncation6

end InfoGeometry.PureMath.SuperPoincareConformalTruncationBridge

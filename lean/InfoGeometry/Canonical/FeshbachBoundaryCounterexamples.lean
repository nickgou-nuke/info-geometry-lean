/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Feshbach–Okubo Boundary Counterexamples & Sesquilinear Positivity

This module isolates three algebraic boundaries adjacent to the minimal
left-supported Feshbach Gram identity `(P + R)^* (P + R) = P + R^* R`:

1. **One-Sided `(1 - P) * R = R` Without `R * P = R` Fails Idempotence &
   Model-Space Confinement:**
   * `one_sided_idempotence_defect`: over any ring `[Ring A]` (zero axioms),
     `P^2 = P` and `(1 - P) * R = R` imply
     `(P + R)^2 - (P + R) = R * P - R + R * R`.
   * `one_sided_scaled_complement_defect`: taking `R = 2 * (1 - P)` satisfies
     `(1 - P) * R = R` identically yet `(P + R)^2 - (P + R) = 2 * (1 - P)`.
   * Explicit `2 × 2` integer matrix witnesses `matRZ_scaled` (breaking
     idempotence) and `matRZ_leak` (breaking `[P, Rᵀ * R] = 0`).

2. **Bilinear Transpose (`Pᵀ = P`) vs. Sesquilinear Adjoint (`Pᴴ = P`) Over `ℂ`:**
   * On `M₂(ℂ)` with `matPC = !![1, 0; 0, 0]` and `matRC = !![0, 0; Complex.I, 0]`,
     all two-sided Feshbach corner equations hold (`matPC^2 = matPC`,
     `matPCᵀ = matPC`, `(1 - matPC) * matRC = matRC`, `matRC * matPC = matRC`),
     yet the bilinear transpose Gram operator collapses identically to zero
     (`(matPC + matRC)ᵀ * (matPC + matRC) = 0`), an Exceptional-Point
     singularity.
   * Under the sesquilinear adjoint (`conjTranspose`), `(matPC + matRC)ᴴ *
     (matPC + matRC) = (2 : ℂ) • matPC ≠ 0`, and for general `Fin n × Fin n`
     complex matrices `hermitian_gram_re_ge_model_norm_sq` establishes
     `Re ⟨v, (P + R)ᴴ (P + R) v⟩ = ‖P v‖² + ‖R v‖² ≥ ‖P v‖²`.
-/

namespace InfoGeometry.Canonical.FeshbachBoundaryCounterexamples

open scoped BigOperators Matrix

section AbstractOneSidedDefect

/-- Exact idempotence defect when `P^2 = P` and `(1 - P) * R = R` hold without
the right-domain anchor `R * P = R` (zero-axiom ring identity). -/
theorem one_sided_idempotence_defect {A : Type*} [Ring A] (P R : A)
    (hP : P * P = P) (hleft : (1 - P) * R = R) :
    (P + R) * (P + R) - (P + R) = R * P - R + R * R := by
  have hPR : P * R = 0 := by
    calc
      P * R = R - (1 - P) * R := by noncomm_ring
      _ = 0 := by rw [hleft, sub_self]
  calc
    (P + R) * (P + R) - (P + R)
        = (P * P - P) + P * R + (R * P - R) + R * R := by noncomm_ring
    _ = R * P - R + R * R := by rw [hP, hPR, sub_self]; noncomm_ring

/-- Any idempotent `P` admits `R = 2 * (1 - P)` satisfying left complementary
support `(1 - P) * R = R` while breaking wave-operator idempotence by `2 * (1 - P)`. -/
theorem one_sided_scaled_complement_defect {A : Type*} [Ring A] (P : A)
    (hP : P * P = P) :
    (1 - P) * ((2 : A) * (1 - P)) = (2 : A) * (1 - P) ∧
      (P + (2 : A) * (1 - P)) * (P + (2 : A) * (1 - P)) - (P + (2 : A) * (1 - P)) =
        (2 : A) * (1 - P) := by
  have hQP : (1 - P) * (1 - P) = 1 - P := by
    calc
      (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP]; abel
  have hcomm : (1 - P) * (2 : A) = (2 : A) * (1 - P) := by noncomm_ring
  have hleft : (1 - P) * ((2 : A) * (1 - P)) = (2 : A) * (1 - P) := by
    calc
      (1 - P) * ((2 : A) * (1 - P)) = ((1 - P) * (2 : A)) * (1 - P) := by
        rw [← mul_assoc]
      _ = (2 : A) * ((1 - P) * (1 - P)) := by rw [hcomm, mul_assoc]
      _ = (2 : A) * (1 - P) := by rw [hQP]
  constructor
  · exact hleft
  · rw [one_sided_idempotence_defect P ((2 : A) * (1 - P)) hP hleft]
    have hRP : ((2 : A) * (1 - P)) * P = 0 := by
      calc
        ((2 : A) * (1 - P)) * P = (2 : A) * (P - P * P) := by noncomm_ring
        _ = 0 := by rw [hP, sub_self, mul_zero]
    have hRR : ((2 : A) * (1 - P)) * ((2 : A) * (1 - P)) = (4 : A) * (1 - P) := by
      calc
        ((2 : A) * (1 - P)) * ((2 : A) * (1 - P))
            = (2 : A) * (((1 - P) * (2 : A)) * (1 - P)) := by simp only [mul_assoc]
        _ = (2 : A) * ((2 : A) * ((1 - P) * (1 - P))) := by rw [hcomm, mul_assoc]
        _ = (2 : A) * ((2 : A) * (1 - P)) := by rw [hQP]
        _ = (4 : A) * (1 - P) := by noncomm_ring
    rw [hRP, hRR]
    noncomm_ring

/-- Concrete `2 × 2` integer projector `diag(1, 0)`. -/
def matPZ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 0]

/-- Concrete scaled complementary correction `diag(0, 2) = 2 * (1 - matPZ)`. -/
def matRZ_scaled : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 0, 2]

/-- Concrete one-sided correction with nonzero `Q`-corner leakage `(1, 1)`-entry. -/
def matRZ_leak : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 1, 1]

/-- The complementary projector itself: it lacks the right anchor, but its
Gram correction remains in the complementary corner. This shows that the
right-anchor hypothesis is sufficient for corner support in general, not a
necessary condition for each individual correction. -/
def matRZ_complement : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 0, 1]

theorem matPZ_idemp : matPZ * matPZ = matPZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matPZ]

theorem matPZ_transpose : matPZᵀ = matPZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matPZ]

theorem matRZ_scaled_left : (1 - matPZ) * matRZ_scaled = matRZ_scaled := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matPZ, matRZ_scaled, Matrix.mul_apply, Fin.sum_univ_two]

theorem matPZ_add_matRZ_scaled_not_idemp :
    (matPZ + matRZ_scaled) * (matPZ + matRZ_scaled) ≠ matPZ + matRZ_scaled := by
  intro h
  have h11 := congr_fun (congr_fun h 1) 1
  norm_num [matPZ, matRZ_scaled, Matrix.mul_apply, Fin.sum_univ_two] at h11

theorem matRZ_leak_left : (1 - matPZ) * matRZ_leak = matRZ_leak := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matPZ, matRZ_leak, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit non-commutativity witness in `M₂(ℤ)`: `matPZ * matRZ_leak ≠ matRZ_leak * matPZ`. -/
theorem matPZ_mul_matRZ_leak_ne : matPZ * matRZ_leak ≠ matRZ_leak * matPZ := by
  intro h
  have h10 := congr_fun (congr_fun h 1) 0
  norm_num [matPZ, matRZ_leak, Matrix.mul_apply, Fin.sum_univ_two] at h10

theorem matRZ_leak_gram_not_commute :
    matPZ * (matRZ_leakᵀ * matRZ_leak) ≠ (matRZ_leakᵀ * matRZ_leak) * matPZ := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  norm_num [matPZ, matRZ_leak, Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem matRZ_complement_left :
    (1 - matPZ) * matRZ_complement = matRZ_complement := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [matPZ, matRZ_complement, Matrix.mul_apply, Fin.sum_univ_two]

theorem matRZ_complement_not_right_anchor :
    matRZ_complement * matPZ ≠ matRZ_complement := by
  intro h
  have h11 := congr_fun (congr_fun h 1) 1
  norm_num [matPZ, matRZ_complement, Matrix.mul_apply, Fin.sum_univ_two] at h11

/-- Absence of the right anchor does not force Gram leakage: for the
complementary projector, `RᵀR` still commutes with the model projector. The
separate `matRZ_leak_gram_not_commute` theorem shows that leakage can occur. -/
theorem matRZ_complement_gram_commutes :
    matPZ * (matRZ_complementᵀ * matRZ_complement) =
      (matRZ_complementᵀ * matRZ_complement) * matPZ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [matPZ, matRZ_complement, Matrix.mul_apply, Fin.sum_univ_two]

end AbstractOneSidedDefect

section ComplexExceptionalPoint

/-- Model-space projector `diag(1, 0)` over `ℂ`. -/
def matPC : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- Complex exceptional-point wave correction `[[0, 0], [i, 0]]`. -/
def matRC : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; Complex.I, 0]

theorem matPC_idemp : matPC * matPC = matPC := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matPC]

theorem matPC_transpose : matPCᵀ = matPC := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matPC]

theorem matPC_conjTranspose : matPCᴴ = matPC := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matPC]

theorem matRC_left : (1 - matPC) * matRC = matRC := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matPC, matRC, Matrix.mul_apply, Fin.sum_univ_two]

theorem matRC_right : matRC * matPC = matRC := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matPC, matRC]

/-- Explicit non-commutativity witness in `M₂(ℂ)`: `matPC * matRC ≠ matRC * matPC`. -/
theorem matPC_mul_matRC_ne : matPC * matRC ≠ matRC * matPC := by
  intro h
  have h10 := congr_fun (congr_fun h 1) 0
  simp [matPC, matRC, Matrix.mul_apply, Fin.sum_univ_two] at h10
  exact Complex.I_ne_zero h10.symm

/-- Explicit non-commutativity witness for general `Matrix (Fin n) (Fin n) ℂ` (`n ≥ 2`). -/
theorem exists_noncomm_complex_matrix (n : ℕ) (hn : 2 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℂ, A * B ≠ B * A := by
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hn1 : 1 < n := lt_of_lt_of_le (by norm_num) hn
  let i0 : Fin n := ⟨0, hn0⟩
  let i1 : Fin n := ⟨1, hn1⟩
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => if i = i0 ∧ j = i0 then 1 else 0
  let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => if i = i0 ∧ j = i1 then 1 else 0
  refine ⟨A, B, fun h => ?_⟩
  have h01 := congr_fun (congr_fun h i0) i1
  have hL : (A * B) i0 i1 = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i0]
    · simp [A, B]
    · intro k _ hk
      simp [A, B, hk]
    · intro hmem; exact absurd (Finset.mem_univ i0) hmem
  have hR : (B * A) i0 i1 = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : i1 ≠ i0 := fun heq => by
      have hv := congr_arg Fin.val heq
      norm_num [i0, i1] at hv
    simp [A, B, hne]
  rw [hL, hR] at h01
  norm_num at h01

theorem matPC_add_matRC_ne_zero : matPC + matRC ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  norm_num [matPC, matRC] at h00

/-- **Complex Bilinear Transpose Exceptional-Point Collapse**:
even when `P^2 = P`, `Pᵀ = P`, `(1 - P)R = R`, and `RP = R` all hold over `ℂ`,
the bilinear transpose Gram operator `(P + R)ᵀ * (P + R)` vanishes identically at
`matRC = i * E₁₀` while `P + R ≠ 0`. -/
theorem transpose_gram_exceptional_point_collapse :
    (matPC + matRC)ᵀ * (matPC + matRC) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matPC, matRC, Matrix.mul_apply, Fin.sum_univ_two]

/-- Under the sesquilinear conjugate-transpose adjoint (`ᴴ`), the same complex
Feshbach wave operator produces a strictly positive model-space Gram operator
`2 • matPC`. -/
theorem hermitian_gram_at_exceptional_point :
    (matPC + matRC)ᴴ * (matPC + matRC) = (2 : ℂ) • matPC := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matPC, matRC, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

theorem hermitian_gram_at_exceptional_point_ne_zero :
    (matPC + matRC)ᴴ * (matPC + matRC) ≠ 0 := by
  rw [hermitian_gram_at_exceptional_point]
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  norm_num [matPC] at h00

private lemma hermitian_graph_gram_eq {n : ℕ} (P R : Matrix (Fin n) (Fin n) ℂ)
    (hPconj : Pᴴ = P) (hleft : (1 - P) * R = R) :
    (P + R)ᴴ * (P + R) = Pᴴ * P + Rᴴ * R := by
  have hPR : P * R = 0 := by
    calc
      P * R = R - (1 - P) * R := by noncomm_ring
      _ = 0 := by rw [hleft, sub_self]
  have hRPconj : Rᴴ * P = 0 := by
    have h := congrArg Matrix.conjTranspose hPR
    simpa [Matrix.conjTranspose_mul, hPconj] using h
  rw [Matrix.conjTranspose_add]
  calc
    (Pᴴ + Rᴴ) * (P + R) = Pᴴ * P + Pᴴ * R + Rᴴ * P + Rᴴ * R := by noncomm_ring
    _ = Pᴴ * P + Rᴴ * R := by rw [hPconj, hPR, hRPconj]; abel

private lemma conj_dot_mulVec_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    star v ⬝ᵥ ((Aᴴ * B).mulVec v) = star (A.mulVec v) ⬝ᵥ (B.mulVec v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  congr 1
  ext j
  simp [Matrix.vecMul, dotProduct, Matrix.mulVec, mul_comm]

/-- Sesquilinear Gram quadratic form splits orthogonally into `‖P v‖² + ‖R v‖²`
over `ℂ` with no cross-term cancellation or Exceptional-Point collapse. -/
theorem hermitian_gram_quad_form {n : ℕ} (P R : Matrix (Fin n) (Fin n) ℂ)
    (hPconj : Pᴴ = P) (hleft : (1 - P) * R = R)
    (v : Fin n → ℂ) :
    star v ⬝ᵥ (((P + R)ᴴ * (P + R)).mulVec v) =
      star (P.mulVec v) ⬝ᵥ (P.mulVec v) + star (R.mulVec v) ⬝ᵥ (R.mulVec v) := by
  rw [hermitian_graph_gram_eq P R hPconj hleft, Matrix.add_mulVec, dotProduct_add,
    conj_dot_mulVec_eq P P v, conj_dot_mulVec_eq R R v]

/-- Real part of the sesquilinear Gram quadratic form equals `‖P v‖² + ‖R v‖²`
and therefore dominates `‖P v‖²` pointwise on every vector `v : Fin n → ℂ`. -/
theorem hermitian_gram_re_ge_model_norm_sq {n : ℕ} (P R : Matrix (Fin n) (Fin n) ℂ)
    (hPconj : Pᴴ = P) (hleft : (1 - P) * R = R)
    (v : Fin n → ℂ) :
    (∑ i : Fin n, ‖(P.mulVec v) i‖ ^ 2) ≤
      (star v ⬝ᵥ (((P + R)ᴴ * (P + R)).mulVec v)).re := by
  rw [hermitian_gram_quad_form P R hPconj hleft v, Complex.add_re]
  have hre : ∀ w : Fin n → ℂ, (star w ⬝ᵥ w).re = ∑ i : Fin n, ‖w i‖ ^ 2 := by
    intro w
    simp only [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (star (w i) * w i).re = ‖w i‖ ^ 2
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre (P.mulVec v), hre (R.mulVec v)]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)

end ComplexExceptionalPoint

end InfoGeometry.Canonical.FeshbachBoundaryCounterexamples

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Cl(5,5) Superalgebra Symmetry Obstruction, Cartan Divergence, & Operator Audits

This module provides a self-contained, multi-CAS cross-verified Lean 4 formalization of:

1. **Exact `32 × 32` Real Kronecker Realization of `Cl(5,5)` (`Mat32`):**
   - Generators `E32 k`, `F32 k` (`k : Fin 5`) satisfying `{G32 a, G32 b} = (2 * eta55 a) • 1` on
     diagonal and `0` off-diagonal for `eta55 = (+1^5, -1^5)`.
   - Exact chirality volume element `omega55 = ∏ k, E32 k * F32 k` (`omega55^2 = 1`, `trace = 0`,
     `{omega55, G32 a} = 0`).
   - Charge-conjugation matrices `BPlus` (`BPlus^2 = 1`, `BPlus^T = BPlus`, `BPlus * G a = (G a)^T * BPlus`)
     and `BMinus` (`BMinus^2 = -1`, `BMinus^T = -BMinus`, `BMinus * G a = -(G a)^T * BMinus`).
   - Symmetry, chirality-preservation, and trace-orthonormality (`Tr(M_a * M_b) = 32 δ_{ab}`) of
     the Majorana–Weyl bilinear intertwiner `chiralIntertwiner a = BPlus * G32 a`.
2. **Exact `e_{7(7)}` Bosonic-vs-Superalgebra Obstruction:**
   - Because `chiralIntertwiner a` is symmetric and `eps2` is antisymmetric, any bilinear form
     `S (α, s) (β, t) = ∑ a, (eps2 α β * chiralIntertwiner a s t) • P a` that is symmetric under
     `(α, s) ↔ (β, t)` forces `P b = 0` identically for all `b : Fin 10`. Thus the `e_{7(7)}`
     5-grading bracket `[Q_+, Q_+] -> P_+` is strictly a bosonic Lie commutator, not a
     fermionic anticommutator.
3. **Vector (`10 × 10`) vs. Clifford (`32 × 32`) Cartan Anticommutator Split & CAR Audits:**
   - Commuting `so(5)_+ ⊕ so(5)_-` bivector subalgebras (`E32 i * E32 j` vs `F32 k * F32 l`) via
     universal `[E32 p, F32 q]_+ = 0`.
   - `10 × 10` Cartan generators (`[H10 i, H10 j] = 0`, `{H10 i, H10 j} = 0` for `i ≠ j`,
     `∑ H10_k^2 = 1`) versus `32 × 32` Cartan generators (`[H32 i, H32 j] = 0`, `{H32 k, H32 k} = (1/2) • 1`,
     `{H32 i, H32 j} = (1/2) • (F32 i * E32 i * F32 j * E32 j) ≠ 0` for `i ≠ j`), plus exact
     Clifford intertwining `[H32 k, G32 a] = γ(H10 k (·, a))`.
   - Concrete 3-mode `8 × 8` complex CAR counterexamples refuting the broken oscillator formulas:
     `[Lf_01, tLf_12] ≠ 0`, `psiDag k * psiDag k + psiAnn k * psiAnn k = 0`, and
     `{psiDag i, psiDag j} = 0`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.Cl55SuperalgebraSymmetryObstructionBridge

open scoped Matrix Kronecker BigOperators

/-! ## 1. Base `2 × 2` Algebra and 5-Fold Kronecker Infrastructure -/

local notation "Mat2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "SpinIdx5" => (Fin 2 × (Fin 2 × (Fin 2 × (Fin 2 × Fin 2))))
local notation "Mat32" => Matrix (Fin 2 × (Fin 2 × (Fin 2 × (Fin 2 × Fin 2)))) (Fin 2 × (Fin 2 × (Fin 2 × (Fin 2 × Fin 2)))) ℝ

def sp2 : Mat2 := !![0, 1; 1, 0]
def sm2 : Mat2 := !![0, -1; 1, 0]
def tau2 : Mat2 := !![1, 0; 0, -1]

lemma sp2_sq : sp2 * sp2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sp2]

lemma sm2_sq : sm2 * sm2 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sm2]

lemma tau2_sq : tau2 * tau2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [tau2]

lemma sp2_mul_sm2 : sp2 * sm2 = tau2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sp2, sm2, tau2]

lemma sm2_mul_sp2 : sm2 * sp2 = -tau2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sp2, sm2, tau2]

theorem sp2_sm2_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨sp2, sm2, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [sp2, sm2, Matrix.mul_apply, Fin.sum_univ_two] at h00

lemma tau2_mul_sp2 : tau2 * sp2 = -sm2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sp2, sm2, tau2]

lemma sp2_mul_tau2 : sp2 * tau2 = sm2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sp2, sm2, tau2]

lemma tau2_mul_sm2 : tau2 * sm2 = -sp2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sp2, sm2, tau2]

lemma sm2_mul_tau2 : sm2 * tau2 = sp2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sp2, sm2, tau2]

lemma sp2_transpose : sp2ᵀ = sp2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sp2]

lemma sm2_transpose : sm2ᵀ = -sm2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sm2]

lemma tau2_transpose : tau2ᵀ = tau2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [tau2]

lemma trace_one2 : Matrix.trace (1 : Mat2) = 2 := by
  simp [Matrix.trace]

lemma trace_sp2 : Matrix.trace sp2 = 0 := by
  norm_num [Matrix.trace, Fin.sum_univ_two, sp2]

lemma trace_sm2 : Matrix.trace sm2 = 0 := by
  norm_num [Matrix.trace, Fin.sum_univ_two, sm2]

lemma trace_tau2 : Matrix.trace tau2 = 0 := by
  norm_num [Matrix.trace, Fin.sum_univ_two, tau2]

def kron5 (A B C D E : Mat2) : Mat32 :=
  A ⊗ₖ (B ⊗ₖ (C ⊗ₖ (D ⊗ₖ E)))

lemma kron5_mul (A B C D E A' B' C' D' E' : Mat2) :
    kron5 A B C D E * kron5 A' B' C' D' E' =
      kron5 (A * A') (B * B') (C * C') (D * D') (E * E') := by
  simp only [kron5, ← Matrix.mul_kronecker_mul]

lemma kron5_one : kron5 1 1 1 1 1 = (1 : Mat32) := by
  simp only [kron5, Matrix.one_kronecker_one]

lemma kron5_transpose (A B C D E : Mat2) :
    (kron5 A B C D E)ᵀ = kron5 Aᵀ Bᵀ Cᵀ Dᵀ Eᵀ := by
  simp only [kron5, Matrix.kroneckerMap_transpose]

lemma kron5_trace (A B C D E : Mat2) :
    Matrix.trace (kron5 A B C D E) =
      Matrix.trace A * (Matrix.trace B * (Matrix.trace C * (Matrix.trace D * Matrix.trace E))) := by
  simp only [kron5, Matrix.trace_kronecker]

lemma kron5_smul_left (c : ℝ) (A B C D E : Mat2) :
    kron5 (c • A) B C D E = c • kron5 A B C D E := by
  simp only [kron5, Matrix.smul_kronecker]

lemma kron5_neg_0 (A B C D E : Mat2) : kron5 (-A) B C D E = -kron5 A B C D E := by
  ext i j; simp [kron5]

lemma kron5_neg_1 (A B C D E : Mat2) : kron5 A (-B) C D E = -kron5 A B C D E := by
  ext i j; simp [kron5]

lemma kron5_neg_2 (A B C D E : Mat2) : kron5 A B (-C) D E = -kron5 A B C D E := by
  ext i j; simp [kron5]

lemma kron5_neg_3 (A B C D E : Mat2) : kron5 A B C (-D) E = -kron5 A B C D E := by
  ext i j; simp [kron5]

lemma kron5_neg_4 (A B C D E : Mat2) : kron5 A B C D (-E) = -kron5 A B C D E := by
  ext i j; simp [kron5]

/-! ## 2. `32 × 32` `Cl(5,5)` Generators, Chirality, & Charge Conjugation `B±` -/

def E32 : Fin 5 → Mat32
  | ⟨0, _⟩ => kron5 sp2 1 1 1 1
  | ⟨1, _⟩ => kron5 tau2 sp2 1 1 1
  | ⟨2, _⟩ => kron5 tau2 tau2 sp2 1 1
  | ⟨3, _⟩ => kron5 tau2 tau2 tau2 sp2 1
  | ⟨4, _⟩ => kron5 tau2 tau2 tau2 tau2 sp2

def F32 : Fin 5 → Mat32
  | ⟨0, _⟩ => kron5 sm2 1 1 1 1
  | ⟨1, _⟩ => kron5 tau2 sm2 1 1 1
  | ⟨2, _⟩ => kron5 tau2 tau2 sm2 1 1
  | ⟨3, _⟩ => kron5 tau2 tau2 tau2 sm2 1
  | ⟨4, _⟩ => kron5 tau2 tau2 tau2 tau2 sm2

def eta55 (a : Fin 10) : ℝ :=
  if a.val < 5 then 1 else -1

def G32 (a : Fin 10) : Mat32 :=
  if h : a.val < 5 then E32 ⟨a.val, h⟩ else F32 ⟨a.val - 5, by omega⟩

theorem E32_sq (k : Fin 5) : E32 k * E32 k = 1 := by
  fin_cases k <;>
    simp [E32, kron5_mul, sp2_sq, tau2_sq, kron5_one]

theorem F32_sq (k : Fin 5) : F32 k * F32 k = -1 := by
  fin_cases k <;>
    simp [F32, kron5_mul, sm2_sq, tau2_sq, kron5_neg_0, kron5_neg_1, kron5_neg_2, kron5_neg_3,
      kron5_neg_4, kron5_one]

theorem E32_anticomm_ne {i j : Fin 5} (hij : i ≠ j) :
    E32 i * E32 j + E32 j * E32 i = 0 := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | simp [E32, kron5_mul, tau2_sq, tau2_mul_sp2, sp2_mul_tau2,
        kron5_neg_0, kron5_neg_1, kron5_neg_2, kron5_neg_3]

theorem F32_anticomm_ne {i j : Fin 5} (hij : i ≠ j) :
    F32 i * F32 j + F32 j * F32 i = 0 := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | simp [F32, kron5_mul, tau2_sq, tau2_mul_sm2, sm2_mul_tau2,
        kron5_neg_0, kron5_neg_1, kron5_neg_2, kron5_neg_3]

theorem E32_anticomm_F32 (i j : Fin 5) : E32 i * F32 j + F32 j * E32 i = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [E32, F32, kron5_mul, tau2_sq, sp2_mul_sm2, sm2_mul_sp2,
      tau2_mul_sp2, sp2_mul_tau2, tau2_mul_sm2, sm2_mul_tau2,
      kron5_neg_0, kron5_neg_1, kron5_neg_2, kron5_neg_3, kron5_neg_4]

/-- Full `Cl(5,5)` Clifford anticommutation relation `{G32 a, G32 b} = (2 * eta55 a) • 1`
on the diagonal and `0` off-diagonal. -/
theorem cl55_clifford_relation (a b : Fin 10) :
    G32 a * G32 b + G32 b * G32 a = if a = b then (2 * eta55 a) • (1 : Mat32) else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    by_cases ha : a.val < 5
    · simp only [G32, eta55, ha, ↓reduceDIte, ↓reduceIte, mul_one, E32_sq, two_smul]
    · simp only [G32, eta55, ha, ↓reduceDIte, ↓reduceIte, F32_sq]
      ext i j; simp; ring
  · simp only [hab, ↓reduceIte]
    by_cases ha : a.val < 5 <;> by_cases hb : b.val < 5
    · have hne : (⟨a.val, ha⟩ : Fin 5) ≠ ⟨b.val, hb⟩ := by
        intro h; apply hab; apply Fin.ext; simpa using congrArg Fin.val h
      simp only [G32, ha, hb, ↓reduceDIte]
      exact E32_anticomm_ne hne
    · simp only [G32, ha, hb, ↓reduceDIte]
      exact E32_anticomm_F32 _ _
    · simp only [G32, ha, hb, ↓reduceDIte]
      rw [add_comm]
      exact E32_anticomm_F32 _ _
    · have hne : (⟨a.val - 5, by omega⟩ : Fin 5) ≠ ⟨b.val - 5, by omega⟩ := by
        intro h; apply hab; apply Fin.ext
        have hv := congrArg Fin.val h
        dsimp at hv; omega
      simp only [G32, ha, hb, ↓reduceDIte]
      exact F32_anticomm_ne hne

theorem G32_transpose (a : Fin 10) : (G32 a)ᵀ = eta55 a • G32 a := by
  fin_cases a <;>
    simp [G32, eta55, E32, F32, kron5_transpose, sp2_transpose, sm2_transpose, tau2_transpose,
      kron5_neg_0, kron5_neg_1, kron5_neg_2, kron5_neg_3, kron5_neg_4]

def omega55 : Mat32 := kron5 tau2 tau2 tau2 tau2 tau2

lemma E32_mul_F32 (k : Fin 5) :
    E32 k * F32 k =
      match k with
      | ⟨0, _⟩ => kron5 tau2 1 1 1 1
      | ⟨1, _⟩ => kron5 1 tau2 1 1 1
      | ⟨2, _⟩ => kron5 1 1 tau2 1 1
      | ⟨3, _⟩ => kron5 1 1 1 tau2 1
      | ⟨4, _⟩ => kron5 1 1 1 1 tau2 := by
  fin_cases k <;> simp [E32, F32, kron5_mul, tau2_sq, sp2_mul_sm2]

theorem omega55_eq_prod :
    omega55 = (E32 0 * F32 0) * (E32 1 * F32 1) * (E32 2 * F32 2) *
      (E32 3 * F32 3) * (E32 4 * F32 4) := by
  simp only [E32_mul_F32, kron5_mul, mul_one, one_mul, omega55]

theorem omega55_sq : omega55 * omega55 = 1 := by
  simp [omega55, kron5_mul, tau2_sq, kron5_one]

theorem omega55_trace : Matrix.trace omega55 = 0 := by
  simp [omega55, kron5_trace, trace_tau2]

theorem omega55_anticomm_G32 (a : Fin 10) : omega55 * G32 a + G32 a * omega55 = 0 := by
  fin_cases a <;>
    simp [omega55, G32, E32, F32, kron5_mul, tau2_sq, sp2_mul_tau2, tau2_mul_sp2,
      sm2_mul_tau2, tau2_mul_sm2, kron5_neg_0, kron5_neg_1, kron5_neg_2, kron5_neg_3, kron5_neg_4]

/-- Symmetric charge-conjugation intertwiner `B_+ = E_0 E_1 E_2 E_3 E_4`. -/
def BPlus : Mat32 := E32 0 * E32 1 * E32 2 * E32 3 * E32 4

/-- Antisymmetric charge-conjugation intertwiner `B_- = F_0 F_1 F_2 F_3 F_4`. -/
def BMinus : Mat32 := F32 0 * F32 1 * F32 2 * F32 3 * F32 4

lemma BPlus_kron5 : BPlus = kron5 sp2 sm2 sp2 sm2 sp2 := by
  simp [BPlus, E32, kron5_mul, sp2_mul_tau2, sm2_mul_tau2]

lemma BMinus_kron5 : BMinus = kron5 sm2 sp2 sm2 sp2 sm2 := by
  simp [BMinus, F32, kron5_mul, sm2_mul_tau2, sp2_mul_tau2]

theorem BPlus_sq : BPlus * BPlus = 1 := by
  simp [BPlus_kron5, kron5_mul, sp2_sq, sm2_sq, kron5_neg_1, kron5_neg_3, kron5_one]

theorem BMinus_sq : BMinus * BMinus = -1 := by
  simp [BMinus_kron5, kron5_mul, sp2_sq, sm2_sq, kron5_neg_0, kron5_neg_2, kron5_neg_4, kron5_one]

theorem BPlus_transpose : BPlusᵀ = BPlus := by
  simp [BPlus_kron5, kron5_transpose, sp2_transpose, sm2_transpose, kron5_neg_1, kron5_neg_3]

theorem BMinus_transpose : BMinusᵀ = -BMinus := by
  simp [BMinus_kron5, kron5_transpose, sp2_transpose, sm2_transpose,
    kron5_neg_0, kron5_neg_2, kron5_neg_4]

theorem BPlus_intertwines_G32 (a : Fin 10) : BPlus * G32 a = (G32 a)ᵀ * BPlus := by
  rw [G32_transpose]
  fin_cases a <;>
    simp [BPlus_kron5, G32, E32, F32, eta55, kron5_mul, sp2_sq, sm2_sq,
      sp2_mul_tau2, tau2_mul_sp2, sm2_mul_tau2, tau2_mul_sm2, sp2_mul_sm2, sm2_mul_sp2,
      kron5_neg_0, kron5_neg_1, kron5_neg_2, kron5_neg_3, kron5_neg_4]

theorem BMinus_intertwines_G32 (a : Fin 10) : BMinus * G32 a = -(G32 a)ᵀ * BMinus := by
  rw [G32_transpose]
  fin_cases a <;>
    simp [BMinus_kron5, G32, E32, F32, eta55, kron5_mul, sp2_sq, sm2_sq,
      sp2_mul_tau2, tau2_mul_sp2, sm2_mul_tau2, tau2_mul_sm2, sp2_mul_sm2, sm2_mul_sp2,
      kron5_neg_0, kron5_neg_1, kron5_neg_2, kron5_neg_3, kron5_neg_4]

theorem BPlus_swaps_chirality : BPlus * omega55 + omega55 * BPlus = 0 := by
  simp [BPlus_kron5, omega55, kron5_mul, sp2_mul_tau2, tau2_mul_sp2, sm2_mul_tau2, tau2_mul_sm2,
    kron5_neg_0, kron5_neg_1, kron5_neg_2, kron5_neg_3, kron5_neg_4]

theorem BMinus_swaps_chirality : BMinus * omega55 + omega55 * BMinus = 0 := by
  simp [BMinus_kron5, omega55, kron5_mul, sp2_mul_tau2, tau2_mul_sp2, sm2_mul_tau2, tau2_mul_sm2,
    kron5_neg_0, kron5_neg_1, kron5_neg_2, kron5_neg_3, kron5_neg_4]

/-- Chiral Majorana–Weyl bilinear form `M^A = B_+ Γ^A : 16' ⊗ 16' → 10` (symmetric in spinors). -/
def chiralIntertwiner (a : Fin 10) : Mat32 := BPlus * G32 a

theorem chiralIntertwiner_symmetric (a : Fin 10) :
    (chiralIntertwiner a)ᵀ = chiralIntertwiner a := by
  unfold chiralIntertwiner
  rw [Matrix.transpose_mul, BPlus_transpose, ← BPlus_intertwines_G32]

theorem chiralIntertwiner_preserves_chirality (a : Fin 10) :
    chiralIntertwiner a * omega55 = omega55 * chiralIntertwiner a := by
  unfold chiralIntertwiner
  have hG : G32 a * omega55 = -(omega55 * G32 a) := eq_neg_of_add_eq_zero_right (omega55_anticomm_G32 a)
  have hB : BPlus * omega55 = -(omega55 * BPlus) := eq_neg_of_add_eq_zero_left BPlus_swaps_chirality
  calc
    (BPlus * G32 a) * omega55 = BPlus * (G32 a * omega55) := by rw [Matrix.mul_assoc]
    _ = -(BPlus * (omega55 * G32 a)) := by rw [hG, Matrix.mul_neg]
    _ = -((BPlus * omega55) * G32 a) := by rw [← Matrix.mul_assoc]
    _ = omega55 * (BPlus * G32 a) := by rw [hB, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

lemma trace_kron5_unit_32 : Matrix.trace (kron5 1 1 1 1 1) = 32 := by
  rw [kron5_trace]
  norm_num [trace_one2]

lemma trace_G32_mul_G32 (a b : Fin 10) :
    Matrix.trace (G32 a * G32 b) = if a = b then 32 * eta55 a else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    by_cases ha : a.val < 5
    · simp only [G32, eta55, ha, ↓reduceDIte, ↓reduceIte, mul_one, E32_sq, ← kron5_one]
      exact trace_kron5_unit_32
    · simp only [G32, eta55, ha, ↓reduceDIte, ↓reduceIte, F32_sq, Matrix.trace_neg, ← kron5_one,
        trace_kron5_unit_32]
      ring
  · simp only [hab, ↓reduceIte]
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hab
      | simp [G32, E32, F32, kron5_mul, kron5_trace, tau2_sq,
          sp2_mul_sm2, sm2_mul_sp2, sp2_mul_tau2, tau2_mul_sp2, sm2_mul_tau2, tau2_mul_sm2,
          trace_sp2, trace_sm2, trace_tau2]

lemma eta55_sq (a : Fin 10) : eta55 a * eta55 a = 1 := by
  by_cases ha : a.val < 5 <;> simp [eta55, ha]

private lemma mul_sq_one_step {R : Type*} [Ring R] [Module ℝ R] [IsScalarTower ℝ R R]
    (c : ℝ) (A B C : R) (hB : B * B = 1) :
    (c • (A * B)) * (B * C) = c • (A * C) := by
  rw [smul_mul_assoc, mul_assoc A B (B * C), ← mul_assoc B B C, hB, one_mul]

theorem chiralIntertwiner_trace_gram (a b : Fin 10) :
    Matrix.trace (chiralIntertwiner a * chiralIntertwiner b) = if a = b then 32 else 0 := by
  have hflip : chiralIntertwiner a = eta55 a • (G32 a * BPlus) := by
    rw [← chiralIntertwiner_symmetric a]
    unfold chiralIntertwiner
    rw [Matrix.transpose_mul, BPlus_transpose, G32_transpose, Matrix.smul_mul]
  have hstep : chiralIntertwiner a * chiralIntertwiner b = eta55 a • (G32 a * G32 b) := by
    rw [hflip]
    unfold chiralIntertwiner
    exact mul_sq_one_step (eta55 a) (G32 a) BPlus (G32 b) BPlus_sq
  rw [hstep, Matrix.trace_smul, smul_eq_mul, trace_G32_mul_G32]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    calc
      eta55 a * (32 * eta55 a) = 32 * (eta55 a * eta55 a) := by ring
      _ = 32 := by rw [eta55_sq, mul_one]
  · simp [hab]

theorem chiralIntertwiner_linearIndependent (c : Fin 10 → ℝ)
    (hc : ∑ a : Fin 10, c a • chiralIntertwiner a = 0) : ∀ b : Fin 10, c b = 0 := by
  intro b
  have hmul : (∑ a : Fin 10, c a • chiralIntertwiner a) * chiralIntertwiner b = 0 := by
    rw [hc, Matrix.zero_mul]
  rw [Finset.sum_mul] at hmul
  have htr : Matrix.trace (∑ a : Fin 10, (c a • chiralIntertwiner a) * chiralIntertwiner b) = 0 := by
    rw [hmul, Matrix.trace_zero]
  rw [Matrix.trace_sum] at htr
  have hsum : ∑ a : Fin 10, c a * Matrix.trace (chiralIntertwiner a * chiralIntertwiner b) = 0 := by
    simpa [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] using htr
  simp only [chiralIntertwiner_trace_gram, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hsum
  linarith

/-! ## 3. Exact `e_{7(7)}` Bosonic-vs-Superalgebra Symmetry Obstruction -/

/-- Canonical `SL(2, ℝ)` symplectic pairing `ε_{αβ}` (`ε_{01} = 1`, `ε_{10} = -1`). -/
def eps2 (α β : Fin 2) : ℝ :=
  if α = 0 ∧ β = 1 then 1 else if α = 1 ∧ β = 0 then -1 else 0

theorem eps2_antisymm (α β : Fin 2) : eps2 α β = -eps2 β α := by
  fin_cases α <;> fin_cases β <;> norm_num [eps2]

/-- Because `eps2` is antisymmetric in `(α, β)` and `chiralIntertwiner a` is symmetric in `(s, t)`,
the `e_{7(7)}` `(16', 2) × (16', 2) → 10` pairing `eps2 α β * (B_+ Γ^a)_{s t}` is strictly
antisymmetric under simultaneous exchange `(α, s) ↔ (β, t)`. -/
theorem antisym_sym_pairing_antisymm (a : Fin 10) (α β : Fin 2) (s t : SpinIdx5) :
    eps2 α β * chiralIntertwiner a s t = -(eps2 β α * chiralIntertwiner a t s) := by
  have hM : chiralIntertwiner a t s = chiralIntertwiner a s t := by
    have := congrArg (fun M : Mat32 => M s t) (chiralIntertwiner_symmetric a)
    simpa [Matrix.transpose_apply] using this
  rw [eps2_antisymm α β, hM]
  ring

/-- **THEOREM (`e_{7(7)}` Superalgebra Obstruction)**:
In any real vector space `V`, if a bilinear map `S : (Fin 2 × SpinIdx5) → (Fin 2 × SpinIdx5) → V`
is symmetric (`S p q = S q p`, e.g. a fermionic anticommutator `{Q_{+α}^s, Q_{+β}^t}`) and equals
`∑ a, (eps2 α β * (B_+ Γ^a)_{s t}) • P a`, then `P b = 0` for all `b : Fin 10`.
Hence the `e_{7(7)}` 5-grading `(16', 2)_{+1} × (16', 2)_{+1} → 10_{+2}` bracket is strictly a
bosonic Lie commutator, not a fermionic supercharge anticommutator. -/
theorem e7_superalgebra_obstruction_forces_P_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : (Fin 2 × SpinIdx5) → (Fin 2 × SpinIdx5) → V)
    (hsym : ∀ p q, S p q = S q p)
    (P : Fin 10 → V)
    (heq : ∀ α β s t,
      S (α, s) (β, t) = ∑ a : Fin 10, (eps2 α β * chiralIntertwiner a s t) • P a) :
    ∀ b : Fin 10, P b = 0 := by
  have hsum : ∀ s t : SpinIdx5, ∑ a : Fin 10, chiralIntertwiner a s t • P a = 0 := by
    intro s t
    have h01 := heq 0 1 s t
    have h10 := heq 1 0 t s
    have hs := hsym (0, s) (1, t)
    rw [h01, h10] at hs
    have hL : ∑ a : Fin 10, (eps2 0 1 * chiralIntertwiner a s t) • P a =
        ∑ a : Fin 10, chiralIntertwiner a s t • P a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have he : eps2 0 1 = 1 := by norm_num [eps2]
      rw [he, one_mul]
    have hR : ∑ a : Fin 10, (eps2 1 0 * chiralIntertwiner a t s) • P a =
        - ∑ a : Fin 10, chiralIntertwiner a s t • P a := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have he : eps2 1 0 = -1 := by norm_num [eps2]
      have hM : chiralIntertwiner a t s = chiralIntertwiner a s t := by
        have := congrArg (fun M : Mat32 => M s t) (chiralIntertwiner_symmetric a)
        simpa [Matrix.transpose_apply] using this
      rw [he, hM, neg_one_mul, neg_smul]
    rw [hL, hR] at hs
    set X : V := ∑ a : Fin 10, chiralIntertwiner a s t • P a
    have h2 : (2 : ℝ) • X = 0 := by
      rw [two_smul]
      calc
        X + X = X + (-X) := by rw [← hs]
        _ = 0 := add_neg_cancel X
    calc
      X = (1 : ℝ) • X := (one_smul ℝ X).symm
      _ = ((2⁻¹ : ℝ) * 2) • X := by rw [inv_mul_cancel₀ (by norm_num)]
      _ = (2⁻¹ : ℝ) • ((2 : ℝ) • X) := mul_smul _ _ _
      _ = 0 := by rw [h2, smul_zero]
  intro b
  have hzero : ∑ s : SpinIdx5, ∑ t : SpinIdx5,
      chiralIntertwiner b t s • ∑ a : Fin 10, chiralIntertwiner a s t • P a = 0 := by
    simp_rw [hsum, smul_zero, Finset.sum_const_zero]
  simp_rw [Finset.smul_sum, smul_smul] at hzero
  have hrewrite :
      (∑ s : SpinIdx5, ∑ t : SpinIdx5, ∑ a : Fin 10,
        (chiralIntertwiner b t s * chiralIntertwiner a s t) • P a) =
      ∑ a : Fin 10,
        (∑ s : SpinIdx5, ∑ t : SpinIdx5, chiralIntertwiner a s t * chiralIntertwiner b t s) • P a := by
    calc
      ∑ s : SpinIdx5, ∑ t : SpinIdx5, ∑ a : Fin 10,
          (chiralIntertwiner b t s * chiralIntertwiner a s t) • P a
          = ∑ s : SpinIdx5, ∑ a : Fin 10, ∑ t : SpinIdx5,
              (chiralIntertwiner a s t * chiralIntertwiner b t s) • P a := by
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
                rw [mul_comm]
      _ = ∑ a : Fin 10, ∑ s : SpinIdx5, ∑ t : SpinIdx5,
              (chiralIntertwiner a s t * chiralIntertwiner b t s) • P a := Finset.sum_comm
      _ = ∑ a : Fin 10,
            (∑ s : SpinIdx5, ∑ t : SpinIdx5, chiralIntertwiner a s t * chiralIntertwiner b t s) • P a := by
              refine Finset.sum_congr rfl fun a _ => ?_
              simp_rw [Finset.sum_smul]
  rw [hrewrite] at hzero
  have htr : ∀ a : Fin 10,
      (∑ s : SpinIdx5, ∑ t : SpinIdx5, chiralIntertwiner a s t * chiralIntertwiner b t s) =
        Matrix.trace (chiralIntertwiner a * chiralIntertwiner b) := by
    intro a
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp only [htr, chiralIntertwiner_trace_gram, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at hzero
  calc
    P b = (1 : ℝ) • P b := (one_smul ℝ (P b)).symm
    _ = ((32⁻¹ : ℝ) * 32) • P b := by rw [inv_mul_cancel₀ (by norm_num)]
    _ = (32⁻¹ : ℝ) • ((32 : ℝ) • P b) := mul_smul _ _ _
    _ = 0 := by rw [hzero, smul_zero]

/-! ## 4. Vector vs. Clifford Cartan Divergence, Commuting `so(5)_+ ⊕ so(5)_-`, & CAR Audits -/

/-- Commuting `so(5)_+ ⊕ so(5)_-` bivector subalgebras inside `Cl^0(5,5)`:
every even generator `E_i E_j` commutes with every even generator `F_k F_l`. -/
theorem cl55_so5_plus_minus_commute (i j k l : Fin 5) :
    (E32 i * E32 j) * (F32 k * F32 l) = (F32 k * F32 l) * (E32 i * E32 j) := by
  have hef : ∀ p q : Fin 5, E32 p * F32 q = -(F32 q * E32 p) :=
    fun p q => eq_neg_of_add_eq_zero_left (E32_anticomm_F32 p q)
  calc
    (E32 i * E32 j) * (F32 k * F32 l)
        = E32 i * (E32 j * F32 k) * F32 l := by noncomm_ring
    _ = -(E32 i * (F32 k * E32 j) * F32 l) := by rw [hef j k]; noncomm_ring
    _ = -((E32 i * F32 k) * E32 j * F32 l) := by noncomm_ring
    _ = (F32 k * E32 i) * E32 j * F32 l := by rw [hef i k]; noncomm_ring
    _ = F32 k * E32 i * (E32 j * F32 l) := by noncomm_ring
    _ = -(F32 k * E32 i * (F32 l * E32 j)) := by rw [hef j l]; noncomm_ring
    _ = -(F32 k * (E32 i * F32 l) * E32 j) := by noncomm_ring
    _ = (F32 k * (F32 l * E32 i) * E32 j) := by rw [hef i l]; noncomm_ring
    _ = (F32 k * F32 l) * (E32 i * E32 j) := by noncomm_ring

/-- Split Cartan generators `H10 k` in the `10 × 10` vector representation `ℝ^{5,5}`. -/
def H10 (k : Fin 5) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j =>
    if (i.val = k.val ∧ j.val = k.val + 5) ∨ (i.val = k.val + 5 ∧ j.val = k.val) then 1 else 0

/-- Spinor Cartan generators `H32 k = (1/2) F_k E_k = -(1/2) E_k F_k` in `M_32(ℝ)`. -/
def H32 (k : Fin 5) : Mat32 := (1 / 2 : ℝ) • (F32 k * E32 k)

lemma F32_mul_E32 (k : Fin 5) : F32 k * E32 k = -(E32 k * F32 k) :=
  eq_neg_of_add_eq_zero_right (E32_anticomm_F32 k k)

private lemma H10_mul_of_ne {i j : Fin 5} (hij : i ≠ j) : H10 i * H10 j = 0 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.zero_apply, H10, Matrix.of_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  split_ifs with h1 h2
  · exfalso
    rcases h1 with ⟨_, hc1⟩ | ⟨_, hc1⟩ <;> rcases h2 with ⟨hc2, _⟩ | ⟨hc2, _⟩ <;>
      apply hij <;> apply Fin.ext <;> omega
  · simp
  · simp
  · simp

theorem H10_comm (i j : Fin 5) : H10 i * H10 j = H10 j * H10 i := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [H10_mul_of_ne hij, H10_mul_of_ne (Ne.symm hij)]

theorem H10_diag_noncomm :
    ∃ A B : Matrix (Fin 10) (Fin 10) ℝ, A * B ≠ B * A := by
  let P0 : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0
  refine ⟨H10 0, P0, ?_⟩
  intro h
  have h05 := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ => M 0 5) h
  norm_num [H10, P0, Matrix.mul_apply, Fin.sum_univ_succ] at h05

theorem H10_anticomm_offdiag_zero {i j : Fin 5} (hij : i ≠ j) :
    H10 i * H10 j + H10 j * H10 i = 0 := by
  rw [H10_mul_of_ne hij, H10_mul_of_ne (Ne.symm hij), add_zero]

theorem H10_sum_sq : ∑ k : Fin 5, H10 k * H10 k = (1 : Matrix (Fin 10) (Fin 10) ℝ) := by
  ext a b
  simp only [Matrix.sum_apply, Fin.sum_univ_five, Matrix.mul_apply, Matrix.one_apply, H10,
    Matrix.of_apply]
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_succ]

theorem H32_comm (i j : Fin 5) : H32 i * H32 j = H32 j * H32 i := by
  unfold H32
  simp only [Matrix.smul_mul, Matrix.mul_smul, F32_mul_E32, E32_mul_F32]
  fin_cases i <;> fin_cases j <;>
    simp [kron5_mul, tau2_sq]

theorem H32_anticomm_diag (k : Fin 5) :
    H32 k * H32 k + H32 k * H32 k = (1 / 2 : ℝ) • (1 : Mat32) := by
  unfold H32
  have hsq : (F32 k * E32 k) * (F32 k * E32 k) = (1 : Mat32) := by
    rw [F32_mul_E32, E32_mul_F32]
    fin_cases k <;>
      simp [kron5_mul, tau2_sq, kron5_one]
  rw [Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul, ← two_smul ℝ, smul_smul]
  norm_num

theorem H32_anticomm_offdiag_eq (i j : Fin 5) :
    H32 i * H32 j + H32 j * H32 i =
      (1 / 2 : ℝ) • ((F32 i * E32 i) * (F32 j * E32 j)) := by
  rw [← H32_comm i j, ← two_smul ℝ]
  unfold H32
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
  norm_num

theorem H32_anticomm_offdiag_ne_zero {i j : Fin 5} (hij : i ≠ j) :
    H32 i * H32 j + H32 j * H32 i ≠ 0 := by
  rw [H32_anticomm_offdiag_eq]
  intro hzero
  let z0 : SpinIdx5 := (0, (0, 0, 0, 0))
  have hent := congrArg (fun M : Mat32 => M z0 z0) hzero
  have hfe_val : ∀ k : Fin 5, (F32 k * E32 k) =
      -(match k with
        | ⟨0, _⟩ => kron5 tau2 1 1 1 1
        | ⟨1, _⟩ => kron5 1 tau2 1 1 1
        | ⟨2, _⟩ => kron5 1 1 tau2 1 1
        | ⟨3, _⟩ => kron5 1 1 1 tau2 1
        | ⟨4, _⟩ => kron5 1 1 1 1 tau2) := by
    intro k
    rw [F32_mul_E32, E32_mul_F32]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hent
  have hneg : ∀ M N : Mat32, (-M) * (-N) = M * N := fun M N => by simp
  rw [hfe_val i, hfe_val j, hneg] at hent
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (dsimp at hent
       simp only [kron5_mul, mul_one, one_mul] at hent
       simp [kron5, tau2, z0, Matrix.of_apply] at hent
       try norm_num at hent)

theorem H32_intertwines_H10 (k : Fin 5) (a : Fin 10) :
    H32 k * G32 a - G32 a * H32 k = ∑ b : Fin 10, H10 k b a • G32 b := by
  have hL : H32 k * G32 a - G32 a * H32 k =
      if a.val = k.val then G32 ⟨k.val + 5, by omega⟩
      else if a.val = k.val + 5 then G32 ⟨k.val, by omega⟩
      else 0 := by
    unfold H32
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, F32_mul_E32, E32_mul_F32]
    fin_cases k <;> fin_cases a <;>
      simp [G32, E32, F32, kron5_mul, tau2_sq, sp2_mul_tau2, tau2_mul_sp2,
        sm2_mul_tau2, tau2_mul_sm2, kron5_neg_0, kron5_neg_1, kron5_neg_2, kron5_neg_3,
        kron5_neg_4] <;>
      ext i j <;> simp <;> ring
  have hR : (∑ b : Fin 10, H10 k b a • G32 b) =
      if a.val = k.val then G32 ⟨k.val + 5, by omega⟩
      else if a.val = k.val + 5 then G32 ⟨k.val, by omega⟩
      else 0 := by
    fin_cases k <;> fin_cases a <;>
      simp [H10, Fin.sum_univ_succ]
  exact hL.trans hR.symm

/-! ### 3-Mode `8 × 8` Complex CAR Audit of Pasted Oscillator Formulas -/

local notation "Mat2C" => Matrix (Fin 2) (Fin 2) ℂ
local notation "FockIdx3" => (Fin 2 × (Fin 2 × Fin 2))
local notation "Mat8C" => Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ

def sz3 : Mat2C := !![1, 0; 0, -1]
def cd3 : Mat2C := !![0, 0; 1, 0]
def ca3 : Mat2C := !![0, 1; 0, 0]

def kron3 (A B C : Mat2C) : Mat8C := A ⊗ₖ (B ⊗ₖ C)

lemma kron3_mul (A B C A' B' C' : Mat2C) :
    kron3 A B C * kron3 A' B' C' = kron3 (A * A') (B * B') (C * C') := by
  simp only [kron3, ← Matrix.mul_kronecker_mul]

lemma kron3_one : kron3 1 1 1 = (1 : Mat8C) := by
  simp only [kron3, Matrix.one_kronecker_one]

private lemma kron3_neg_0 (A B C : Mat2C) : kron3 (-A) B C = -kron3 A B C := by
  ext i j; simp [kron3, Matrix.kroneckerMap_apply]

private lemma kron3_neg_1 (A B C : Mat2C) : kron3 A (-B) C = -kron3 A B C := by
  ext i j; simp [kron3, Matrix.kroneckerMap_apply]

private lemma kron3_neg_2 (A B C : Mat2C) : kron3 A B (-C) = -kron3 A B C := by
  ext i j; simp [kron3, Matrix.kroneckerMap_apply]

private lemma kron3_add_0 (A A' B C : Mat2C) :
    kron3 A B C + kron3 A' B C = kron3 (A + A') B C := by
  ext i j; simp [kron3, Matrix.kroneckerMap_apply, add_mul]

private lemma kron3_add_1 (A B B' C : Mat2C) :
    kron3 A B C + kron3 A B' C = kron3 A (B + B') C := by
  ext i j; simp [kron3, Matrix.kroneckerMap_apply, add_mul, mul_add]

private lemma kron3_add_2 (A B C C' : Mat2C) :
    kron3 A B C + kron3 A B C' = kron3 A B (C + C') := by
  ext i j; simp [kron3, Matrix.kroneckerMap_apply, mul_add]

private lemma kron3_zero_0 (B C : Mat2C) : kron3 0 B C = 0 := by
  simp only [kron3, Matrix.zero_kronecker]

private lemma kron3_zero_1 (A C : Mat2C) : kron3 A 0 C = 0 := by
  simp only [kron3, Matrix.zero_kronecker, Matrix.kronecker_zero]

private lemma kron3_zero_2 (A B : Mat2C) : kron3 A B 0 = 0 := by
  simp only [kron3, Matrix.kronecker_zero]

def psiDag3 : Fin 3 → Mat8C
  | ⟨0, _⟩ => kron3 cd3 1 1
  | ⟨1, _⟩ => kron3 sz3 cd3 1
  | ⟨2, _⟩ => kron3 sz3 sz3 cd3

def psiAnn3 : Fin 3 → Mat8C
  | ⟨0, _⟩ => kron3 ca3 1 1
  | ⟨1, _⟩ => kron3 sz3 ca3 1
  | ⟨2, _⟩ => kron3 sz3 sz3 ca3

lemma cd3_ca3_anticomm : cd3 * ca3 + ca3 * cd3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [cd3, ca3]

lemma cd3_sq : cd3 * cd3 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [cd3]

lemma ca3_sq : ca3 * ca3 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [ca3]

lemma sz3_sq : sz3 * sz3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sz3]

lemma sz3_cd3 : sz3 * cd3 = -cd3 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sz3, cd3]

lemma cd3_sz3 : cd3 * sz3 = cd3 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sz3, cd3]

theorem sz3_cd3_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨sz3, cd3, ?_⟩
  intro h
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h
  norm_num [sz3, cd3, Matrix.mul_apply, Fin.sum_univ_two] at h10

lemma sz3_ca3 : sz3 * ca3 = ca3 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sz3, ca3]

lemma ca3_sz3 : ca3 * sz3 = -ca3 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [sz3, ca3]

private lemma ca3_cd3_anticomm : ca3 * cd3 + cd3 * ca3 = 1 := by
  rw [add_comm]
  exact cd3_ca3_anticomm

theorem car3_relations (i j : Fin 3) :
    psiAnn3 i * psiDag3 j + psiDag3 j * psiAnn3 i = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [psiAnn3, psiDag3, kron3_mul, sz3_sq, sz3_cd3, cd3_sz3,
      sz3_ca3, ca3_sz3, kron3_neg_0, kron3_neg_1,
      kron3_add_0, kron3_add_1, kron3_add_2, ca3_cd3_anticomm, kron3_one]

/-- Refutes `{Q_{+α}^a, Q_{+β}^b} = ε_{αβ} Γ^A P_+^A` for `Q_{+α}^a = ψ_a† a_α†`:
because creation operators anticommute identically, `{ψ_i†, ψ_j†} = 0`. -/
theorem pasted_Q_plus_anticomm_zero (i j : Fin 3) :
    psiDag3 i * psiDag3 j + psiDag3 j * psiDag3 i = 0 := by
  fin_cases i <;> fin_cases j <;>
    (dsimp [psiDag3]
     simp [kron3_mul, cd3_sq, sz3_sq, sz3_cd3, cd3_sz3,
       kron3_neg_0, kron3_neg_1, kron3_zero_0, kron3_zero_1, kron3_zero_2])

/-- Refutes the diagonal fermion term `(1/2)(ψ_k† ψ_k† + ψ_k ψ_k)` in `B_{k k}`: it is `0`. -/
theorem pasted_B_ferm_diag_zero (k : Fin 3) :
    psiDag3 k * psiDag3 k + psiAnn3 k * psiAnn3 k = 0 := by
  fin_cases k <;>
    (dsimp [psiDag3, psiAnn3]
     simp [kron3_mul, cd3_sq, ca3_sq, sz3_sq, kron3_zero_0, kron3_zero_1, kron3_zero_2])

/-- Refutes commutativity of the pasted fermion rotation pieces in `L_{01}` and `tilde L_{12}`:
because both use `ψ_a† ψ_b - ψ_b† ψ_a` on the same mode `1`, `[Lf_01, tLf_12] ≠ 0`. -/
theorem pasted_L_tildeL_noncomm_witness :
    let Lf01 : Mat8C :=
      (Complex.I / 2 : ℂ) • (psiDag3 0 * psiAnn3 1 - psiDag3 1 * psiAnn3 0)
    let tLf12 : Mat8C :=
      -(Complex.I / 2 : ℂ) • (psiDag3 1 * psiAnn3 2 - psiDag3 2 * psiAnn3 1)
    Lf01 * tLf12 - tLf12 * Lf01 ≠ 0 := by
  intro Lf01 tLf12 hzero
  -- Evaluate on vacuum-with-mode-0 vs mode-2 Fock basis states:
  -- |1,0,0⟩ = (1, (0, 0)), |0,0,1⟩ = (0, (0, 1))
  let s0 : FockIdx3 := (1, (0, 0))
  let s2 : FockIdx3 := (0, (0, 1))
  have hent := congrArg (fun M : Mat8C => M s0 s2) hzero
  simp only [Lf01, tLf12, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply, psiDag3, psiAnn3, kron3, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, s0, s2, sz3, cd3, ca3] at hent
  norm_num [Complex.I_sq] at hent

end InfoGeometry.Canonical.Cl55SuperalgebraSymmetryObstructionBridge

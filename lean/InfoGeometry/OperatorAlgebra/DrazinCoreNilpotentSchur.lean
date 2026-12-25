/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Drazin & Moore–Penrose Projectors, Inductive Newton–Schulz, and Schur Complement

Formalizes in native Mathlib v4.36.0 (`[Ring A]` / `[StarRing A]`):
1. **Drazin Core–Nilpotent Split** (`P_D = A * A_D`, `Q_D = 1 - A * A_D`):
   idempotency, orthogonality, centrality with `A`, invertibility of `A * P_D`
   on `P_D`, and nilpotency `(A * Q_D)^k = 0` (`1 ≤ k`) of the zero-volume radical.
2. **Inductive Newton–Schulz Contraction** (`nsStep A X = X * (2 - A * X)`):
   exact quadratic residual identity `1 - A * nsIter A X0 n = (1 - A * X0) ^ (2^n)`
   and inductive kernel annihilation (`A * v = 0 → nsIter A X0 n * v = 0`).
3. **Moore–Penrose Range/Kernel Split** (`P_MP = A * A_plus`, `Q_MP = 1 - A_plus * A`).
4. **Drazin Schur Complement Block-LDU** on 2×2 `Matrix (Fin 2) (Fin 2) A`.
-/

namespace InfoGeometry.OperatorAlgebra

section DrazinCoreNilpotent

variable {A : Type*} [Ring A]

/-- Drazin range (mass-carrying core) projector `P_D = A * A_D`. -/
def drazinRangeProj (a aD : A) : A := a * aD

/-- Drazin kernel (zero-volume nilpotent radical) projector `Q_D = 1 - A * A_D`. -/
def drazinKerProj (a aD : A) : A := 1 - a * aD

theorem drazin_proj_comm {a aD : A} (hcomm : a * aD = aD * a) :
    a * drazinRangeProj a aD = drazinRangeProj a aD * a ∧
    a * drazinKerProj a aD = drazinKerProj a aD * a := by
  unfold drazinRangeProj drazinKerProj
  refine ⟨?_, ?_⟩
  · calc a * (a * aD) = a * (aD * a) := by rw [hcomm]
      _ = (a * aD) * a := by simp only [mul_assoc]
  · calc a * (1 - a * aD) = a - a * (a * aD) := by noncomm_ring
      _ = a - a * (aD * a) := by rw [hcomm]
      _ = (1 - a * aD) * a := by noncomm_ring

theorem drazin_proj_idempotent {a aD : A}
    (h2 : aD * a * aD = aD) :
    drazinRangeProj a aD * drazinRangeProj a aD = drazinRangeProj a aD ∧
    drazinKerProj a aD * drazinKerProj a aD = drazinKerProj a aD := by
  have hP : drazinRangeProj a aD * drazinRangeProj a aD = drazinRangeProj a aD := by
    unfold drazinRangeProj
    calc (a * aD) * (a * aD)
        = a * (aD * a * aD) := by simp only [mul_assoc]
      _ = a * aD := by rw [h2]
  refine ⟨hP, ?_⟩
  unfold drazinKerProj
  have hP' : (a * aD) * (a * aD) = a * aD := hP
  calc (1 - a * aD) * (1 - a * aD)
      = 1 - 2 * (a * aD) + (a * aD) * (a * aD) := by noncomm_ring
    _ = 1 - 2 * (a * aD) + a * aD := by rw [hP']
    _ = 1 - a * aD := by noncomm_ring

theorem drazin_proj_orthogonal {a aD : A}
    (h2 : aD * a * aD = aD) :
    drazinRangeProj a aD * drazinKerProj a aD = 0 ∧
    drazinKerProj a aD * drazinRangeProj a aD = 0 := by
  have hP : (a * aD) * (a * aD) = a * aD := by
    calc (a * aD) * (a * aD) = a * (aD * a * aD) := by simp only [mul_assoc]
      _ = a * aD := by rw [h2]
  unfold drazinRangeProj drazinKerProj
  refine ⟨?_, ?_⟩
  · calc (a * aD) * (1 - a * aD) = a * aD - (a * aD) * (a * aD) := by noncomm_ring
      _ = a * aD - a * aD := by rw [hP]
      _ = 0 := sub_self _
  · calc (1 - a * aD) * (a * aD) = a * aD - (a * aD) * (a * aD) := by noncomm_ring
      _ = a * aD - a * aD := by rw [hP]
      _ = 0 := sub_self _

/-- **Exact Core–Nilpotent Split (`A = A*P_D + A*Q_D`, `(A*Q_D)^k = 0` for `1 ≤ k`):**
Separates the invertible mass-carrying core `A * P_D` from the nilpotent
zero-volume radical `A * Q_D` satisfying `(A * Q_D)^k = 0`. -/
theorem drazin_core_nilpotent_split {a aD : A} (k : ℕ) (hk : 1 ≤ k)
    (h1 : a ^ (k + 1) * aD = a ^ k)
    (h2 : aD * a * aD = aD)
    (hcomm : a * aD = aD * a) :
    a = a * drazinRangeProj a aD + a * drazinKerProj a aD ∧
    (a * drazinRangeProj a aD) * aD = drazinRangeProj a aD ∧
    (a * drazinKerProj a aD) ^ k = 0 := by
  have hsplit : a = a * drazinRangeProj a aD + a * drazinKerProj a aD := by
    unfold drazinRangeProj drazinKerProj
    noncomm_ring
  have hinv : (a * drazinRangeProj a aD) * aD = drazinRangeProj a aD := by
    unfold drazinRangeProj
    calc (a * (a * aD)) * aD
        = a * ((a * aD) * aD) := by simp only [mul_assoc]
      _ = a * ((aD * a) * aD) := by rw [hcomm]
      _ = a * (aD * a * aD) := by simp only [mul_assoc]
      _ = a * aD := by rw [h2]
  have hQ_idem : drazinKerProj a aD * drazinKerProj a aD = drazinKerProj a aD :=
    (drazin_proj_idempotent h2).2
  have hQ_comm : a * drazinKerProj a aD = drazinKerProj a aD * a :=
    (drazin_proj_comm hcomm).2
  have hpow : ∀ n : ℕ, 1 ≤ n → (a * drazinKerProj a aD) ^ n = a ^ n * drazinKerProj a aD := by
    intro n hn
    induction n with
    | zero => contradiction
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · rw [pow_succ, ih hm, pow_succ]
        calc (a ^ m * drazinKerProj a aD) * (a * drazinKerProj a aD)
            = a ^ m * (drazinKerProj a aD * a) * drazinKerProj a aD := by simp only [mul_assoc]
          _ = a ^ m * (a * drazinKerProj a aD) * drazinKerProj a aD := by rw [← hQ_comm]
          _ = (a ^ m * a) * (drazinKerProj a aD * drazinKerProj a aD) := by simp only [mul_assoc]
          _ = (a ^ m * a) * drazinKerProj a aD := by rw [hQ_idem]
  refine ⟨hsplit, hinv, ?_⟩
  rw [hpow k hk]
  unfold drazinKerProj
  calc a ^ k * (1 - a * aD)
      = a ^ k - (a ^ k * a) * aD := by noncomm_ring
    _ = a ^ k - a ^ (k + 1) * aD := by rw [← pow_succ]
    _ = a ^ k - a ^ k := by rw [h1]
    _ = 0 := sub_self _

end DrazinCoreNilpotent

section InductiveNewtonSchulz

variable {A : Type*} [Ring A]

/-- One Newton–Schulz step `X_{t+1} = X_t * (2 - A * X_t)`. -/
def nsStep (a x : A) : A := x * (2 - a * x)

/-- Inductive Newton–Schulz sequence `nsIter a x0 n`. -/
def nsIter (a x0 : A) : ℕ → A
  | 0 => x0
  | n + 1 => nsStep a (nsIter a x0 n)

theorem ns_residual_sq (a x : A) :
    1 - a * nsStep a x = (1 - a * x) ^ 2 := by
  unfold nsStep
  rw [sq]
  noncomm_ring

theorem ns_iter_residual_pow (a x0 : A) :
    ∀ n : ℕ, 1 - a * nsIter a x0 n = (1 - a * x0) ^ (2 ^ n)
  | 0 => by simp [nsIter]
  | n + 1 => by
    change 1 - a * nsStep a (nsIter a x0 n) = (1 - a * x0) ^ (2 ^ (n + 1))
    rw [ns_residual_sq, ns_iter_residual_pow a x0 n, ← pow_mul, Nat.pow_succ]

/-- **Inductive Kernel Annihilation:**
If `x0 * v = 0` (e.g. `x0 = α • A^l` on `ker(A^l)`), then every Newton–Schulz
iterate `nsIter a x0 n` annihilates `v` on the right (`nsIter a x0 n * v = 0`). -/
theorem ns_iter_annihilates_kernel {a x0 v : A} (h0 : x0 * v = 0) :
    ∀ n : ℕ, nsIter a x0 n * v = 0
  | 0 => h0
  | n + 1 => by
    change nsStep a (nsIter a x0 n) * v = 0
    unfold nsStep
    calc (nsIter a x0 n * (2 - a * nsIter a x0 n)) * v
        = nsIter a x0 n * (2 * v) - nsIter a x0 n * a * (nsIter a x0 n * v) := by noncomm_ring
      _ = nsIter a x0 n * (2 * v) - nsIter a x0 n * a * 0 := by rw [ns_iter_annihilates_kernel h0 n]
      _ = 2 * (nsIter a x0 n * v) := by noncomm_ring
      _ = 2 * 0 := by rw [ns_iter_annihilates_kernel h0 n]
      _ = 0 := mul_zero 2

end InductiveNewtonSchulz

section MoorePenroseAndSchur

variable {A : Type*} [Ring A] [StarRing A]

/-- **Moore–Penrose Orthogonal Range/Kernel Split (`P_MP = A*A⁺`, `Q_MP = 1 - A⁺*A`):**
Both projectors are Hermitian idempotents, `P_MP * A = A`, and `A * Q_MP = 0`. -/
theorem mp_proj_orthogonal_split {a aPlus : A}
    (hp1 : a * aPlus * a = a)
    (hp2 : aPlus * a * aPlus = aPlus)
    (hp3 : star (a * aPlus) = a * aPlus)
    (hp4 : star (aPlus * a) = aPlus * a) :
    let pRange := a * aPlus
    let qKer := 1 - aPlus * a
    pRange * pRange = pRange ∧ star pRange = pRange ∧
    qKer * qKer = qKer ∧ star qKer = qKer ∧
    pRange * a = a ∧ a * qKer = 0 := by
  intro pRange qKer
  have hpR : pRange * pRange = pRange := by
    dsimp [pRange]
    calc (a * aPlus) * (a * aPlus) = (a * aPlus * a) * aPlus := by simp only [mul_assoc]
      _ = a * aPlus := by rw [hp1]
  have hq_idem : (aPlus * a) * (aPlus * a) = aPlus * a := by
    calc (aPlus * a) * (aPlus * a) = (aPlus * a * aPlus) * a := by simp only [mul_assoc]
      _ = aPlus * a := by rw [hp2]
  have hqK : qKer * qKer = qKer := by
    dsimp [qKer]
    calc (1 - aPlus * a) * (1 - aPlus * a)
        = 1 - 2 * (aPlus * a) + (aPlus * a) * (aPlus * a) := by noncomm_ring
      _ = 1 - 2 * (aPlus * a) + aPlus * a := by rw [hq_idem]
      _ = 1 - aPlus * a := by noncomm_ring
  have hqK_star : star qKer = qKer := by
    dsimp [qKer]
    rw [star_sub, star_one, hp4]
  have haQ : a * qKer = 0 := by
    dsimp [qKer]
    calc a * (1 - aPlus * a) = a - a * aPlus * a := by noncomm_ring
      _ = a - a := by rw [hp1]
      _ = 0 := sub_self a
  exact ⟨hpR, hp3, hqK, hqK_star, hp1, haQ⟩

/-- Explicit 2×2 block matrix constructor over `[Ring A]`. -/
def mat2 (a b c d : A) : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

omit [StarRing A] in
/-- **Drazin Schur Complement Block-LDU Factorization:**
On range-compatible blocks (`a0 * aD * b = b` and `c * aD * a0 = c`),
the singular 2×2 block matrix `mat2 a0 b c d` factors exactly through the
Drazin Schur complement `S_A = d - c * aD * b`. -/
theorem drazin_schur_block_ldu {a0 aD b c d : A}
    (hb : a0 * aD * b = b) (hc : c * aD * a0 = c) :
    mat2 a0 b c d =
      mat2 1 0 (c * aD) 1 * mat2 a0 0 0 (d - c * aD * b) * mat2 1 (aD * b) 0 1 := by
  ext i j
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]
  · calc b = a0 * aD * b := hb.symm
      _ = a0 * (aD * b) := mul_assoc _ _ _
  · exact hc.symm
  · calc d = c * (aD * b) + (d + -1 • (c * (aD * b))) := by abel
      _ = c * (aD * (a0 * aD * b)) + (d + -1 • (c * (aD * b))) := by rw [hb]
      _ = c * aD * a0 * (aD * b) + (d - c * aD * b) := by
          simp only [sub_eq_add_neg, neg_smul, one_smul, mul_assoc]

end MoorePenroseAndSchur

end InfoGeometry.OperatorAlgebra

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic
import InfoGeometry.Algebra.NoncommutativeCliffordPrimitives

/-!
# Inductive Newton–Schulz Drazin & Moore–Penrose Projector Split

Formalizes over arbitrary rings `[Ring R]` with zero wrappers or proof holes:
1. **Drazin Core–Nilpotent Split (`P = A * A_D`, `Q = 1 - P`)**:
   Idempotency, orthogonality, commutation `[A, P] = 0`, core-radical
   decomposition `A = A * P + A * Q`, nilpotency `(A * Q)^k = 0`, and
   kernel annihilation `A_D * Q = 0`.
2. **Moore–Penrose Range–Kernel Split (`P_range = A * A_plus`, `Q_ker = 1 - A_plus * A`)**:
   Self-adjoint idempotents and exact right-kernel / left-cokernel annihilation.
3. **Inductive Newton–Schulz Recurrence (`X_{t+1} = X_t * (2 - A * X_t)`)**:
   Quadratic residual contraction `1 - A * X_t = (1 - A * X_0)^(2^t)`,
   exact preservation of left/right kernel annihilators (`X_0 * Q = 0 → X_t * Q = 0`),
   and commutation preservation (`A * X_0 = X_0 * A → A * X_t = X_t * A`).
4. **Concrete `Fin 2 × Fin 2` Non-Vacuity Witness**.
-/

open Matrix
open InfoGeometry.Algebra.NoncommutativeCliffordPrimitives

namespace InfoGeometry.Algebra.IterativeDrazinMoorePenroseProjectorSplit

section DrazinCoreNilpotentSplit

variable {R : Type*} [Ring R]

/-- Drazin core projector `P = A * A_D` and nilpotent radical projector `Q = 1 - P`. -/
def drazinProj (A A_D : R) : R := A * A_D
def drazinNull (A A_D : R) : R := 1 - A * A_D

theorem drazinProj_idem (A A_D : R)
    (hweak : A_D * A * A_D = A_D) :
    drazinProj A A_D * drazinProj A A_D = drazinProj A A_D := by
  unfold drazinProj
  calc
    (A * A_D) * (A * A_D) = A * (A_D * A * A_D) := by noncomm_ring
    _ = A * A_D := by rw [hweak]

theorem drazinNull_idem (A A_D : R)
    (hweak : A_D * A * A_D = A_D) :
    drazinNull A A_D * drazinNull A A_D = drazinNull A A_D := by
  have hP := drazinProj_idem A A_D hweak
  unfold drazinProj at hP
  unfold drazinNull
  calc
    (1 - A * A_D) * (1 - A * A_D)
        = 1 - 2 * (A * A_D) + (A * A_D) * (A * A_D) := by noncomm_ring
    _ = 1 - 2 * (A * A_D) + A * A_D := by rw [hP]
    _ = 1 - A * A_D := by noncomm_ring

theorem drazinProj_orth (A A_D : R)
    (hweak : A_D * A * A_D = A_D) :
    drazinProj A A_D * drazinNull A A_D = 0 ∧
    drazinNull A A_D * drazinProj A A_D = 0 := by
  have hP := drazinProj_idem A A_D hweak
  unfold drazinProj at hP
  unfold drazinProj drazinNull
  refine ⟨?_, ?_⟩
  · calc (A * A_D) * (1 - A * A_D) = A * A_D - (A * A_D) * (A * A_D) := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  · calc (1 - A * A_D) * (A * A_D) = A * A_D - (A * A_D) * (A * A_D) := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]

theorem drazin_core_nilpotent_split (A A_D : R) (k : ℕ)
    (hk : 1 ≤ k)
    (hcomm : A * A_D = A_D * A)
    (hweak : A_D * A * A_D = A_D)
    (hnilp : A ^ k * (1 - A * A_D) = 0) :
    let P := drazinProj A A_D
    let Q := drazinNull A A_D
    A = A * P + A * Q ∧
    A * P = P * A ∧
    A_D * Q = 0 ∧
    (A * Q) ^ k = 0 := by
  intro P Q
  have hQ_idem := drazinNull_idem A A_D hweak
  have hAQ_comm : A * Q = Q * A := by
    dsimp [Q, drazinNull]
    calc
      A * (1 - A * A_D) = A - A * (A * A_D) := by noncomm_ring
      _ = A - A * (A_D * A) := by rw [hcomm]
      _ = (1 - A * A_D) * A := by noncomm_ring
  have hQm : ∀ m : ℕ, A * Q ^ m = Q ^ m * A := by
    intro m
    induction m with
    | zero => simp
    | succ n ihn =>
        calc
          A * Q ^ (n + 1) = (A * Q ^ n) * Q := by rw [pow_succ, mul_assoc]
          _ = Q ^ n * (A * Q) := by rw [ihn, mul_assoc]
          _ = Q ^ n * (Q * A) := by rw [hAQ_comm]
          _ = Q ^ (n + 1) * A := by rw [pow_succ, mul_assoc]
  have hpow_split : ∀ m : ℕ, (A * Q) ^ m = A ^ m * Q ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        calc
          (A * Q) ^ (m + 1) = (A * Q) ^ m * (A * Q) := pow_succ _ m
          _ = (A ^ m * Q ^ m) * (A * Q) := by rw [ih]
          _ = A ^ m * (Q ^ m * A) * Q := by noncomm_ring
          _ = A ^ m * (A * Q ^ m) * Q := by rw [hQm m]
          _ = (A ^ m * A) * (Q ^ m * Q) := by noncomm_ring
          _ = A ^ (m + 1) * Q ^ (m + 1) := by rw [pow_succ, pow_succ]
  have hQ_pow : ∀ m : ℕ, 1 ≤ m → Q ^ m = Q := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
        cases m with
        | zero => simp
        | succ n =>
            rw [pow_succ, ih (by omega)]
            exact hQ_idem
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [P, Q, drazinProj, drazinNull]
    noncomm_ring
  · dsimp [P, drazinProj]
    calc A * (A * A_D) = A * (A_D * A) := by rw [hcomm]
      _ = (A * A_D) * A := by noncomm_ring
  · dsimp [Q, drazinNull]
    calc A_D * (1 - A * A_D) = A_D - (A_D * A * A_D) := by noncomm_ring
      _ = 0 := by rw [hweak, sub_self]
  · rw [hpow_split k, hQ_pow k hk]
    exact hnilp

end DrazinCoreNilpotentSplit

section MoorePenroseSplit

variable {R : Type*} [Ring R] [StarRing R]

def mpRangeProj (A A_plus : R) : R := A * A_plus
def mpKernelProj (A A_plus : R) : R := 1 - A_plus * A

theorem mp_range_and_kernel_projectors (A A_plus : R)
    (h1 : A * A_plus * A = A)
    (h2 : A_plus * A * A_plus = A_plus)
    (h3 : star (A * A_plus) = A * A_plus)
    (h4 : star (A_plus * A) = A_plus * A) :
    let P_r := mpRangeProj A A_plus
    let Q_k := mpKernelProj A A_plus
    P_r * P_r = P_r ∧
    Q_k * Q_k = Q_k ∧
    star P_r = P_r ∧
    star Q_k = Q_k ∧
    A * Q_k = 0 ∧
    (1 - P_r) * A = 0 := by
  intro P_r Q_k
  refine ⟨?_, ?_, h3, ?_, ?_, ?_⟩
  · dsimp [P_r, mpRangeProj]
    calc (A * A_plus) * (A * A_plus) = (A * A_plus * A) * A_plus := by noncomm_ring
      _ = A * A_plus := by rw [h1]
  · dsimp [Q_k, mpKernelProj]
    have hPA_idem : (A_plus * A) * (A_plus * A) = A_plus * A := by
      calc (A_plus * A) * (A_plus * A) = (A_plus * A * A_plus) * A := by noncomm_ring
        _ = A_plus * A := by rw [h2]
    calc (1 - A_plus * A) * (1 - A_plus * A)
        = 1 - 2 * (A_plus * A) + (A_plus * A) * (A_plus * A) := by noncomm_ring
      _ = 1 - A_plus * A := by rw [hPA_idem]; noncomm_ring
  · dsimp [Q_k, mpKernelProj]
    rw [star_sub, star_one, h4]
  · dsimp [Q_k, mpKernelProj]
    calc A * (1 - A_plus * A) = A - (A * A_plus * A) := by noncomm_ring
      _ = 0 := by rw [h1, sub_self]
  · dsimp [P_r, mpRangeProj]
    calc (1 - A * A_plus) * A = A - (A * A_plus * A) := by noncomm_ring
      _ = 0 := by rw [h1, sub_self]

end MoorePenroseSplit

section InductiveNewtonSchulz

variable {R : Type*} [Ring R]

/-- One quadratic Newton–Schulz step `X_{t+1} = X_t * (2 - A * X_t)`. -/
def schulzStep (A X : R) : R :=
  X * (2 - A * X)

/-- Inductive Newton–Schulz sequence starting from `X₀`. -/
def schulzSeq (A X₀ : R) : ℕ → R
  | 0 => X₀
  | t + 1 => schulzStep A (schulzSeq A X₀ t)

theorem schulz_residual_quadratic (A X : R) :
    1 - A * schulzStep A X = (1 - A * X) ^ 2 := by
  unfold schulzStep
  rw [sq]
  noncomm_ring

/-- **Quadratic Residual Contraction (`1 - A * X_t = (1 - A * X_0)^(2^t)`):**
On every active nonzero mode, the projector error contracts doubly exponentially. -/
theorem schulz_residual_pow (A X₀ : R) (t : ℕ) :
    1 - A * schulzSeq A X₀ t = (1 - A * X₀) ^ (2 ^ t) := by
  induction t with
  | zero => simp [schulzSeq]
  | succ n ih =>
      dsimp [schulzSeq]
      rw [schulz_residual_quadratic, ih, ← pow_mul, pow_succ]

/-- **Right-Kernel Annihilation Invariance:**
If the seed `X₀` annihilates a kernel/null projector `Q` on the right (`X₀ * Q = 0`),
then every Newton–Schulz iterate `X_t` annihilates `Q` identically (`X_t * Q = 0`). -/
theorem schulz_right_annihilator_preserved (A X₀ Q : R) (hQ : X₀ * Q = 0) :
    ∀ t : ℕ, schulzSeq A X₀ t * Q = 0 := by
  intro t
  induction t with
  | zero => exact hQ
  | succ n ih =>
      dsimp [schulzSeq, schulzStep]
      calc
        (schulzSeq A X₀ n * (2 - A * schulzSeq A X₀ n)) * Q
            = 2 * (schulzSeq A X₀ n * Q) -
              (schulzSeq A X₀ n * A) * (schulzSeq A X₀ n * Q) := by noncomm_ring
        _ = 0 := by rw [ih, mul_zero, mul_zero, sub_self]

/-- **Left-Kernel Annihilation Invariance:**
If `Q * X₀ = 0`, then `Q * X_t = 0` for all `t : ℕ`. -/
theorem schulz_left_annihilator_preserved (A X₀ Q : R) (hQ : Q * X₀ = 0) :
    ∀ t : ℕ, Q * schulzSeq A X₀ t = 0 := by
  intro t
  induction t with
  | zero => exact hQ
  | succ n ih =>
      dsimp [schulzSeq, schulzStep]
      calc
        Q * (schulzSeq A X₀ n * (2 - A * schulzSeq A X₀ n))
            = (Q * schulzSeq A X₀ n) * (2 - A * schulzSeq A X₀ n) := by noncomm_ring
        _ = 0 := by rw [ih, zero_mul]

/-- **Drazin Commutation Preservation:**
If `A` commutes with the seed `X₀` (e.g. `X₀ = α • A^l`), then `A` commutes
with every Newton–Schulz iterate `X_t` (`A * X_t = X_t * A`). -/
theorem schulz_commutes_preserved (A X₀ : R) (hcomm : A * X₀ = X₀ * A) :
    ∀ t : ℕ, A * schulzSeq A X₀ t = schulzSeq A X₀ t * A := by
  intro t
  induction t with
  | zero => exact hcomm
  | succ n ih =>
      dsimp [schulzSeq, schulzStep]
      calc
        A * (schulzSeq A X₀ n * (2 - A * schulzSeq A X₀ n))
            = (A * schulzSeq A X₀ n) * (2 - A * schulzSeq A X₀ n) := by noncomm_ring
        _ = (schulzSeq A X₀ n * A) * (2 - A * schulzSeq A X₀ n) := by rw [ih]
        _ = schulzSeq A X₀ n * (2 * A - A * (A * schulzSeq A X₀ n)) := by noncomm_ring
        _ = schulzSeq A X₀ n * (2 * A - A * (schulzSeq A X₀ n * A)) := by rw [ih]
        _ = (schulzSeq A X₀ n * (2 - A * schulzSeq A X₀ n)) * A := by noncomm_ring

end InductiveNewtonSchulz

section ConcreteWitness

/-- Concrete `Fin 2 × Fin 2` witness: `A = diag(2, 0)` (`det A = 0`), seed
`X₀ = diag(1/4, 0)` annihilates `Q = diag(0, 1)`, so `schulzSeq A X₀ 2 * Q = 0`
and the active mode contracts to `1 - 2 * X₂ = (1/2)^4 = 1/16`. -/
theorem concrete_schulz_projector_split_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := mat2 2 0 0 0
    let X₀ : Matrix (Fin 2) (Fin 2) ℝ := mat2 (1 / 4) 0 0 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 0 0 1
    A.det = 0 ∧
    schulzSeq A X₀ 2 * Q = 0 ∧
    (1 - A * schulzSeq A X₀ 2) 0 0 = (1 / 16 : ℝ) := by
  intro A X₀ Q
  have hQ0 : X₀ * Q = 0 := by apply ext_fin2 <;> norm_num [X₀, Q, mat2]
  have hres : (1 - A * schulzSeq A X₀ 2) = (1 - A * X₀) ^ (2 ^ 2) :=
    schulz_residual_pow A X₀ 2
  refine ⟨?_, schulz_right_annihilator_preserved A X₀ Q hQ0 2, ?_⟩
  · simp [A, mat2, Matrix.det_fin_two]
  · rw [hres]
    have h0 : 1 - A * X₀ = (mat2 (1 / 2) 0 0 1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      apply ext_fin2 <;> norm_num [A, X₀, mat2]
    rw [h0]
    norm_num [mat2, pow_succ]

end ConcreteWitness

end InfoGeometry.Algebra.IterativeDrazinMoorePenroseProjectorSplit

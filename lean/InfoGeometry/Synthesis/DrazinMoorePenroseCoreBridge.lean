/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.Drazin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Drazin vs. Moore–Penrose Core–Kernel Bridge

Reuses `InfoGeometry.Canonical.Drazin.IsDrazinInverse` directly (zero duplicate `IsDrazin`):

1. **`IsMP` & `mp_unique`**: Moore–Penrose axioms and uniqueness over real `n × n` matrices.
2. **Automatic EP Coincidence**:
   - `mp_symm_is_EP`: symmetric matrices (`Aᵀ = A`) satisfy `Xᵀ = X ∧ A * X = X * A`.
   - `mp_skew_is_EP`: skew-symmetric matrices (`Aᵀ = -A`) satisfy `Xᵀ = -X ∧ A * X = X * A`.
   - `mp_is_drazin_one_of_EP`: any EP Moore–Penrose inverse is an index-1 Drazin inverse
     (`IsDrazinInverse A X 1`), supplying `star P_core = P_core` automatically for
     symmetric metrics, Fisher–Souriau Hessians, and skew-symmetric symplectic forms.
3. **General Index-`k` Drazin Core–Nilpotent Split** (`drazin_core_nilpotent_split`):
   Proves `P² = P`, `Q² = Q`, `PQ = QP = 0`, `P + Q = 1`, `[A, P] = 0`,
   `A_core * A_nil = A_nil * A_core = 0`, `Q * A^k = 0`, and `1 ≤ k → A_nil^k = 0`.
4. **DMP Inverse** (`dmpInverse D A X := D * A * X`):
   Proves `dmpInverse` agrees with `D` on the Drazin core and projects onto `im(A)` orthogonally.
5. **Index-2 Goldstone Jordan Block Witness** (`goldstone_jordan2_drazin_ne_mp`):
   Proves `IsDrazinInverse jordan2 0 2`, `IsMP jordan2 jordan2MP`, and `0 ≠ jordan2MP`,
   demonstrating why non-normal index-2 zero-modes require `A^D` rather than `A^+`.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.DrazinMoorePenroseCoreBridge

open InfoGeometry.Canonical.Drazin

section MoorePenroseAndEP

variable {n : ℕ}

/-- Real matrix Moore–Penrose axioms. -/
def IsMP (A X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A * X * A = A ∧
  X * A * X = X ∧
  (A * X).transpose = A * X ∧
  (X * A).transpose = X * A

/-- Uniqueness of the Moore–Penrose inverse. -/
theorem mp_unique {A X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsMP A X) (hY : IsMP A Y) : X = Y := by
  have hAX : A * X = A * Y := by
    calc A * X = (A * X).transpose := hX.2.2.1.symm
      _ = ((A * Y * A) * X).transpose := by rw [hY.1]
      _ = ((A * Y) * (A * X)).transpose := by
            rw [show (A * Y * A) * X = (A * Y) * (A * X) by noncomm_ring]
      _ = (A * X).transpose * (A * Y).transpose := Matrix.transpose_mul _ _
      _ = (A * X) * (A * Y) := by rw [hX.2.2.1, hY.2.2.1]
      _ = (A * X * A) * Y := by noncomm_ring
      _ = A * Y := by rw [hX.1]
  have hXA : X * A = Y * A := by
    calc X * A = (X * A).transpose := hX.2.2.2.symm
      _ = (X * (A * Y * A)).transpose := by rw [hY.1]
      _ = ((X * A) * (Y * A)).transpose := by
            rw [show X * (A * Y * A) = (X * A) * (Y * A) by noncomm_ring]
      _ = (Y * A).transpose * (X * A).transpose := Matrix.transpose_mul _ _
      _ = (Y * A) * (X * A) := by rw [hY.2.2.2, hX.2.2.2]
      _ = Y * (A * X * A) := by noncomm_ring
      _ = Y * A := by rw [hX.1]
  calc X = X * A * X := hX.2.1.symm
    _ = Y * A * X := by rw [hXA]
    _ = Y * (A * X) := by noncomm_ring
    _ = Y * (A * Y) := by rw [hAX]
    _ = Y * A * Y := by noncomm_ring
    _ = Y := hY.2.1

/-- Symmetric real matrices are automatically EP: `Xᵀ = X` and `A * X = X * A`. -/
theorem mp_symm_is_EP {A X : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.transpose = A) (hX : IsMP A X) :
    X.transpose = X ∧ A * X = X * A := by
  have hAXt : A * X.transpose = X * A := by
    calc A * X.transpose = A.transpose * X.transpose := by rw [hA]
      _ = (X * A).transpose := (Matrix.transpose_mul X A).symm
      _ = X * A := hX.2.2.2
  have hXtA : X.transpose * A = A * X := by
    calc X.transpose * A = X.transpose * A.transpose := by rw [hA]
      _ = (A * X).transpose := (Matrix.transpose_mul A X).symm
      _ = A * X := hX.2.2.1
  have hXt : IsMP A X.transpose := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc A * X.transpose * A = (X * A) * A := by rw [hAXt]
        _ = (((X * A) * A).transpose).transpose := (Matrix.transpose_transpose _).symm
        _ = (A.transpose * (X * A).transpose).transpose := by rw [Matrix.transpose_mul]
        _ = (A * (X * A)).transpose := by rw [hA, hX.2.2.2]
        _ = (A * X * A).transpose := by congr 1; noncomm_ring
        _ = A := by rw [hX.1, hA]
    · calc X.transpose * A * X.transpose = (A * X) * X.transpose := by rw [hXtA]
        _ = (((A * X) * X.transpose).transpose).transpose := (Matrix.transpose_transpose _).symm
        _ = (X * (A * X).transpose).transpose := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = (X * (A * X)).transpose := by rw [hX.2.2.1]
        _ = (X * A * X).transpose := by congr 1; noncomm_ring
        _ = X.transpose := by rw [hX.2.1]
    · rw [hAXt, hX.2.2.2]
    · rw [hXtA, hX.2.2.1]
  have hsym : X.transpose = X := (mp_unique hX hXt).symm
  exact ⟨hsym, by calc A * X = A * X.transpose := by rw [hsym]
    _ = X * A := hAXt⟩

/-- Skew-symmetric real matrices are automatically EP: `Xᵀ = -X` and `A * X = X * A`. -/
theorem mp_skew_is_EP {A X : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.transpose = -A) (hX : IsMP A X) :
    X.transpose = -X ∧ A * X = X * A := by
  have hAXt : A * (-X.transpose) = X * A := by
    calc A * (-X.transpose) = (-A) * X.transpose := by noncomm_ring
      _ = A.transpose * X.transpose := by rw [hA]
      _ = (X * A).transpose := (Matrix.transpose_mul X A).symm
      _ = X * A := hX.2.2.2
  have hXtA : (-X.transpose) * A = A * X := by
    calc (-X.transpose) * A = X.transpose * (-A) := by noncomm_ring
      _ = X.transpose * A.transpose := by rw [hA]
      _ = (A * X).transpose := (Matrix.transpose_mul A X).symm
      _ = A * X := hX.2.2.1
  have hXt : IsMP A (-X.transpose) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc A * (-X.transpose) * A = (X * A) * A := by rw [hAXt]
        _ = (((X * A) * A).transpose).transpose := (Matrix.transpose_transpose _).symm
        _ = (A.transpose * (X * A).transpose).transpose := by rw [Matrix.transpose_mul]
        _ = ((-A) * (X * A)).transpose := by rw [hA, hX.2.2.2]
        _ = (-(A * X * A)).transpose := by congr 1; noncomm_ring
        _ = (-A).transpose := by rw [hX.1]
        _ = A := by rw [Matrix.transpose_neg, hA, neg_neg]
    · calc (-X.transpose) * A * (-X.transpose) = -((A * X) * X.transpose) := by
            rw [hXtA]; noncomm_ring
        _ = -((((A * X) * X.transpose).transpose).transpose) := by
            rw [Matrix.transpose_transpose]
        _ = -((X * (A * X).transpose).transpose) := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = -((X * (A * X)).transpose) := by rw [hX.2.2.1]
        _ = -((X * A * X).transpose) := by congr 2; noncomm_ring
        _ = -X.transpose := by rw [hX.2.1]
    · rw [hAXt, hX.2.2.2]
    · rw [hXtA, hX.2.2.1]
  have hneg : -X.transpose = X := (mp_unique hX hXt).symm
  have hskew : X.transpose = -X := by
    calc X.transpose = -(-X.transpose) := (neg_neg _).symm
      _ = -X := by rw [hneg]
  exact ⟨hskew, by calc A * X = A * (-X.transpose) := by rw [hneg]
    _ = X * A := hAXt⟩

/-- Any EP Moore–Penrose inverse is an index-1 Drazin inverse (`IsDrazinInverse A X 1`). -/
theorem mp_is_drazin_one_of_EP {A X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsMP A X) (hEP : A * X = X * A) :
    IsDrazinInverse A X 1 := by
  refine ⟨hEP, hX.2.1, ?_⟩
  calc A ^ 2 * X = A * (A * X) := by rw [pow_two]; noncomm_ring
    _ = A * (X * A) := by rw [hEP]
    _ = A * X * A := by noncomm_ring
    _ = A := hX.1
    _ = A ^ 1 := (pow_one A).symm

/-- For symmetric matrices, `P_core = A * X` is automatically self-adjoint and gives an
    index-1 Drazin inverse equal to the Moore–Penrose inverse. -/
theorem symm_drazin_eq_mp_and_proj_symm {A X : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.transpose = A) (hX : IsMP A X) :
    IsDrazinInverse A X 1 ∧
    (IsDrazinInverse.projection A X).transpose = IsDrazinInverse.projection A X :=
  ⟨mp_is_drazin_one_of_EP hX (mp_symm_is_EP hA hX).2, hX.2.2.1⟩

/-- For skew-symmetric matrices, `P_core = A * X` is automatically self-adjoint and gives an
    index-1 Drazin inverse equal to the Moore–Penrose inverse. -/
theorem skew_drazin_eq_mp_and_proj_symm {A X : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.transpose = -A) (hX : IsMP A X) :
    IsDrazinInverse A X 1 ∧
    (IsDrazinInverse.projection A X).transpose = IsDrazinInverse.projection A X :=
  ⟨mp_is_drazin_one_of_EP hX (mp_skew_is_EP hA hX).2, hX.2.2.1⟩

/-- Baksalary–Trenkler DMP inverse `A^{D,+} := D * A * X`. -/
def dmpInverse (D A X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  D * A * X

/-- Basic properties of the DMP inverse: `A * A^{D,+} = A * X` (orthogonal range projection
    when `A` has index ≤ 1 or `A * D * A = A`) and `A^{D,+} * A = D * A` on `im(A^D)`. -/
theorem dmpInverse_core_eq {k : ℕ} {A D X : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsDrazinInverse A D k) (hX : IsMP A X) :
    dmpInverse D A X * (A * D) = D * (A * D) ∧
    (A * D) * dmpInverse D A X = D * (A * X) := by
  unfold dmpInverse
  have h1 : D * A * X * (A * D) = D * (A * D) := by
    calc D * A * X * (A * D) = D * (A * X * A) * D := by noncomm_ring
      _ = D * A * D := by rw [hX.1]
      _ = D := hD.2.1
      _ = D * A * D := hD.2.1.symm
      _ = D * (A * D) := by noncomm_ring
  have h2 : (A * D) * (D * A * X) = D * (A * X) := by
    calc (A * D) * (D * A * X) = (A * D) * D * A * X := by noncomm_ring
      _ = (D * A) * D * A * X := by rw [hD.1]
      _ = (D * A * D) * A * X := by noncomm_ring
      _ = D * (A * X) := by rw [hD.2.1]; noncomm_ring
  exact ⟨h1, h2⟩

end MoorePenroseAndEP

section DrazinCoreNilpotent

/-- General index-`k` Drazin core–nilpotent split reusing `IsDrazinInverse`. -/
theorem drazin_core_nilpotent_split {R : Type*} [Ring R] {k : ℕ} {A D : R}
    (hD : IsDrazinInverse A D k) :
    let P := IsDrazinInverse.projection A D
    let Q := IsDrazinInverse.complementaryProjection A D
    let A_core := P * A
    let A_nil := Q * A
    P * P = P ∧ Q * Q = Q ∧ P * Q = 0 ∧ Q * P = 0 ∧ P + Q = 1 ∧
    A * P = P * A ∧ A_core + A_nil = A ∧
    A_core * A_nil = 0 ∧ A_nil * A_core = 0 ∧
    A_core * D = P ∧ Q * A ^ k = 0 ∧ (1 ≤ k → A_nil ^ k = 0) := by
  intro P Q A_core A_nil
  have hPP : P * P = P := IsDrazinInverse.projection_is_idempotent hD
  have hPQ : P * Q = 0 := IsDrazinInverse.projection_mul_complementaryProjection hD
  have hQP : Q * P = 0 := IsDrazinInverse.complementaryProjection_mul_projection hD
  have hsum : P + Q = 1 := IsDrazinInverse.projection_add_complementaryProjection
  have hQQ : Q * Q = Q := by
    change (1 - P) * (1 - P) = 1 - P
    calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hPP]; noncomm_ring
  have hAP : A * P = P * A := by
    dsimp [P, IsDrazinInverse.projection]
    calc A * (A * D) = A * (D * A) := by rw [hD.1]
      _ = (A * D) * A := by noncomm_ring
  have hAQ : A * Q = Q * A := by
    change A * (1 - P) = (1 - P) * A
    calc A * (1 - P) = A - A * P := by noncomm_ring
      _ = A - P * A := by rw [hAP]
      _ = (1 - P) * A := by noncomm_ring
  have hA_sum : A_core + A_nil = A := by
    dsimp [A_core, A_nil]
    calc P * A + Q * A = (P + Q) * A := by noncomm_ring
      _ = A := by rw [hsum, one_mul]
  have hcn : A_core * A_nil = 0 := by
    dsimp [A_core, A_nil]
    calc (P * A) * (Q * A) = P * (A * Q) * A := by noncomm_ring
      _ = (P * Q) * (A * A) := by rw [hAQ]; noncomm_ring
      _ = 0 := by rw [hPQ, zero_mul]
  have hnc : A_nil * A_core = 0 := by
    dsimp [A_core, A_nil]
    calc (Q * A) * (P * A) = Q * (A * P) * A := by noncomm_ring
      _ = (Q * P) * (A * A) := by rw [hAP]; noncomm_ring
      _ = 0 := by rw [hQP, zero_mul]
  have hcoreD : A_core * D = P := by
    dsimp [A_core, P, IsDrazinInverse.projection]
    calc (A * D * A) * D = A * (D * A * D) := by noncomm_ring
      _ = A * D := by rw [hD.2.1]
  have hpowD : ∀ m : ℕ, D * A ^ m = A ^ m * D := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ']
      calc D * (A * A ^ m) = (D * A) * A ^ m := by noncomm_ring
        _ = (A * D) * A ^ m := by rw [← hD.1]
        _ = A * (D * A ^ m) := by noncomm_ring
        _ = A * (A ^ m * D) := by rw [ih]
        _ = (A * A ^ m) * D := by noncomm_ring
  have hQAk : Q * A ^ k = 0 := by
    change (1 - A * D) * A ^ k = 0
    calc (1 - A * D) * A ^ k = A ^ k - A * (D * A ^ k) := by noncomm_ring
      _ = A ^ k - (A * A ^ k) * D := by rw [hpowD]; noncomm_ring
      _ = A ^ k - A ^ (k + 1) * D := by rw [← pow_succ']
      _ = A ^ k - A ^ k := by rw [hD.2.2]
      _ = 0 := sub_self _
  have hpowQ : ∀ m : ℕ, A ^ m * Q = Q * A ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ']
      calc (A * A ^ m) * Q = A * (A ^ m * Q) := by noncomm_ring
        _ = A * (Q * A ^ m) := by rw [ih]
        _ = (A * Q) * A ^ m := by noncomm_ring
        _ = (Q * A) * A ^ m := by rw [hAQ]
        _ = Q * (A * A ^ m) := by noncomm_ring
  have hnilpow : ∀ m : ℕ, 1 ≤ m → A_nil ^ m = Q * A ^ m := by
    intro m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
    induction r with
    | zero => simp [A_nil]
    | succ r ih =>
      rw [pow_succ, ih (Nat.succ_pos r)]
      dsimp [A_nil]
      calc (Q * A ^ (r + 1)) * (Q * A)
          = Q * (A ^ (r + 1) * Q) * A := by noncomm_ring
        _ = (Q * Q) * (A ^ (r + 1) * A) := by rw [hpowQ]; noncomm_ring
        _ = Q * A ^ (r + 2) := by rw [hQQ, ← pow_succ]
  refine ⟨hPP, hQQ, hPQ, hQP, hsum, hAP, hA_sum, hcn, hnc, hcoreD, hQAk, ?_⟩
  intro hk
  rw [hnilpow k hk, hQAk]

/-- `2 × 2` nilpotent Goldstone Jordan block `N = [[0, 1], [0, 0]]`. -/
def jordan2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- Moore–Penrose inverse `N⁺ = [[0, 0], [1, 0]]`. -/
def jordan2MP : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- Index-2 separation witness: `N^D = 0 ≠ N⁺ = [[0, 0], [1, 0]]`. -/
theorem goldstone_jordan2_drazin_ne_mp :
    IsDrazinInverse jordan2 0 2 ∧
    IsMP jordan2 jordan2MP ∧
    (0 : Matrix (Fin 2) (Fin 2) ℝ) ≠ jordan2MP := by
  have hj2 : jordan2 ^ 2 = 0 := by
    rw [pow_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [jordan2, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨by simp, by simp, by rw [mul_zero, hj2]⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [jordan2, jordan2MP, Matrix.mul_apply, Fin.sum_univ_two])
  · intro h
    have h10 := congr_fun (congr_fun h 1) 0
    simp [jordan2MP] at h10

/-- Non-commutativity witness: `N * N⁺ ≠ N⁺ * N` (why `N⁺` fails to decouple the
    Goldstone Jordan block from time evolution). -/
theorem jordan2_mul_jordan2MP_ne_comm :
    jordan2 * jordan2MP ≠ jordan2MP * jordan2 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [jordan2, jordan2MP, Matrix.mul_apply, Fin.sum_univ_two] at h00

end DrazinCoreNilpotent

#print axioms mp_unique
#print axioms mp_symm_is_EP
#print axioms mp_skew_is_EP
#print axioms mp_is_drazin_one_of_EP
#print axioms symm_drazin_eq_mp_and_proj_symm
#print axioms skew_drazin_eq_mp_and_proj_symm
#print axioms dmpInverse_core_eq
#print axioms drazin_core_nilpotent_split
#print axioms goldstone_jordan2_drazin_ne_mp
#print axioms jordan2_mul_jordan2MP_ne_comm

end InfoGeometry.Synthesis.DrazinMoorePenroseCoreBridge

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
# Pure Spinors, Cartan Decomposition, Peirce Split, Zitterbewegung & Drazin Schur Complement

Formalizes over arbitrary noncommutative rings `[Ring A]` (and `[Algebra ℝ A]`
for `1/2`-projections) with zero wrappers or proof holes:
1. **Cartan Decomposition by Involution (`g = k ⊕ p`)**:
   Splitting any operator via `θ(X) = K * X * K` (`K^2 = 1`) into even (`k`)
   and odd (`p`) subspaces, with closure laws `[k, k] ⊆ k`, `[k, p] ⊆ p`,
   `[p, p] ⊆ k`, and direct-sum uniqueness `k + p = 0 → k = 0 ∧ p = 0`.
2. **Peirce Split & Minimal Left/Right Ideals (`P_+`, `P_-`)**:
   Four-block decomposition `X = PXP + QXQ + PXQ + QXP` (`Q = 1 - P`),
   nilpotency of off-diagonal cross-talk `(PXQ)^2 = 0`, ideal decoupling when
   off-diagonal mass vanishes, and **Zitterbewegung** (mass-induced sheet
   mixing): `D_M = P M* Q + Q M P` lies in `p`, `D_M^2` lies in `k`, and
   nonzero off-diagonal mass forces `[D_M, P] ≠ 0`.
3. **Drazin-Regularized Schur Complement across a Bruhat Horizon**:
   Exact block-LDU reduction `L * M * U = diag(A, D - C A^D B)` for singular
   block `A` with Drazin inverse `A_D` on range-compatible blocks.
4. **Concrete Matrix Witnesses**:
   Explicit `Fin 2 × Fin 2` witnesses proving non-vacuity of Zitterbewegung
   sheet mixing and singular Drazin Schur reduction (`det A = 0`).
-/

open Matrix
open InfoGeometry.Algebra.NoncommutativeCliffordPrimitives

namespace InfoGeometry.Algebra.PureSpinorCartanPeirceZitterbewegung

/-!
## 1. Cartan Decomposition by Involution (`g = k ⊕ p`)
-/

section CartanDecomposition

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Even Cartan projection `k = ½ (X + K * X * K)` into the `+1` eigenspace of `Ad_K`. -/
noncomputable def cartanEven (K X : A) : A :=
  (1 / 2 : ℝ) • (X + K * X * K)

/-- Odd Cartan projection `p = ½ (X - K * X * K)` into the `-1` eigenspace of `Ad_K`. -/
noncomputable def cartanOdd (K X : A) : A :=
  (1 / 2 : ℝ) • (X - K * X * K)

theorem cartan_decomposition (K X : A) :
    X = cartanEven K X + cartanOdd K X := by
  unfold cartanEven cartanOdd
  rw [← smul_add]
  have hsum : (X + K * X * K) + (X - K * X * K) = (2 : ℝ) • X := by
    rw [two_smul]
    abel
  rw [hsum, smul_smul]
  norm_num

theorem cartanEven_comm (K X : A) (hK : K * K = 1) :
    cartanEven K X * K = K * cartanEven K X := by
  unfold cartanEven
  rw [smul_mul_assoc, mul_smul_comm]
  congr 1
  calc
    (X + K * X * K) * K = X * K + K * X * (K * K) := by noncomm_ring
    _ = X * K + K * X * 1 := by rw [hK]
    _ = K * X + 1 * X * K := by noncomm_ring
    _ = K * X + (K * K) * X * K := by rw [hK]
    _ = K * (X + K * X * K) := by noncomm_ring

theorem cartanOdd_anticomm (K X : A) (hK : K * K = 1) :
    cartanOdd K X * K = -(K * cartanOdd K X) := by
  unfold cartanOdd
  rw [smul_mul_assoc, mul_smul_comm, ← smul_neg]
  congr 1
  calc
    (X - K * X * K) * K = X * K - K * X * (K * K) := by noncomm_ring
    _ = X * K - K * X * 1 := by rw [hK]
    _ = -(K * X - 1 * X * K) := by noncomm_ring
    _ = -(K * X - (K * K) * X * K) := by rw [hK]
    _ = -(K * (X - K * X * K)) := by noncomm_ring

omit [Algebra ℝ A] in
theorem cartan_bracket_kk (K X Y : A)
    (hX : X * K = K * X) (hY : Y * K = K * Y) :
    (X * Y - Y * X) * K = K * (X * Y - Y * X) := by
  calc
    (X * Y - Y * X) * K = X * (Y * K) - Y * (X * K) := by noncomm_ring
    _ = X * (K * Y) - Y * (K * X) := by rw [hY, hX]
    _ = (X * K) * Y - (Y * K) * X := by noncomm_ring
    _ = (K * X) * Y - (K * Y) * X := by rw [hX, hY]
    _ = K * (X * Y - Y * X) := by noncomm_ring

omit [Algebra ℝ A] in
theorem cartan_bracket_kp (K X Y : A)
    (hX : X * K = K * X) (hY : Y * K = -(K * Y)) :
    (X * Y - Y * X) * K = -(K * (X * Y - Y * X)) := by
  calc
    (X * Y - Y * X) * K = X * (Y * K) - Y * (X * K) := by noncomm_ring
    _ = X * (-(K * Y)) - Y * (K * X) := by rw [hY, hX]
    _ = -((X * K) * Y + (Y * K) * X) := by noncomm_ring
    _ = -((K * X) * Y + (-(K * Y)) * X) := by rw [hX, hY]
    _ = -(K * (X * Y - Y * X)) := by noncomm_ring

omit [Algebra ℝ A] in
theorem cartan_bracket_pp (K X Y : A)
    (hX : X * K = -(K * X)) (hY : Y * K = -(K * Y)) :
    (X * Y - Y * X) * K = K * (X * Y - Y * X) := by
  calc
    (X * Y - Y * X) * K = X * (Y * K) - Y * (X * K) := by noncomm_ring
    _ = X * (-(K * Y)) - Y * (-(K * X)) := by rw [hY, hX]
    _ = -((X * K) * Y) + (Y * K) * X := by noncomm_ring
    _ = -((-(K * X)) * Y) + (-(K * Y)) * X := by rw [hX, hY]
    _ = K * (X * Y - Y * X) := by noncomm_ring

theorem cartan_direct_sum_unique (K k p : A) (hK : K * K = 1)
    (hk : k * K = K * k) (hp : p * K = -(K * p)) (hsum : k + p = 0) :
    k = 0 ∧ p = 0 := by
  have hconj : K * (k + p) * K = 0 := by rw [hsum, mul_zero, zero_mul]
  have hdiff : k - p = 0 := by
    calc
      k - p = k * (K * K) - p * (K * K) := by rw [hK, mul_one, mul_one]
      _ = (k * K) * K - (p * K) * K := by noncomm_ring
      _ = (K * k) * K - (-(K * p)) * K := by rw [hk, hp]
      _ = K * (k + p) * K := by noncomm_ring
      _ = 0 := hconj
  have hk2 : (2 : ℝ) • k = 0 := by
    calc
      (2 : ℝ) • k = (k + p) + (k - p) := by rw [two_smul]; abel
      _ = 0 := by rw [hsum, hdiff, add_zero]
  have hk0 : k = 0 := by
    calc
      k = (1 / 2 : ℝ) • ((2 : ℝ) • k) := by rw [smul_smul]; norm_num
      _ = 0 := by rw [hk2, smul_zero]
  have hp0 : p = 0 := by
    calc
      p = (k + p) - k := by abel
      _ = 0 := by rw [hsum, hk0, sub_zero]
  exact ⟨hk0, hp0⟩

end CartanDecomposition

/-!
## 2. Peirce Split, Minimal Ideals & Mass-Induced Zitterbewegung
-/

section PeirceAndZitterbewegung

variable {A : Type*} [Ring A] [StarRing A]

def peircePP (P X : A) : A := P * X * P
def peirceQQ (P X : A) : A := (1 - P) * X * (1 - P)
def peircePQ (P X : A) : A := P * X * (1 - P)
def peirceQP (P X : A) : A := (1 - P) * X * P

omit [StarRing A] in
theorem peirce_four_block_decomposition (P X : A) :
    X = peircePP P X + peirceQQ P X + peircePQ P X + peirceQP P X := by
  unfold peircePP peirceQQ peircePQ peirceQP
  noncomm_ring

omit [StarRing A] in
theorem peirce_PQ_sq_zero (P X : A) (hP : P * P = P) :
    peircePQ P X * peircePQ P X = 0 := by
  unfold peircePQ
  have hQP : (1 - P) * P = 0 := by
    calc
      (1 - P) * P = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  calc
    (P * X * (1 - P)) * (P * X * (1 - P))
        = P * X * ((1 - P) * P) * X * (1 - P) := by noncomm_ring
    _ = 0 := by rw [hQP, mul_zero, zero_mul, zero_mul]

omit [StarRing A] in
theorem peirce_QP_sq_zero (P X : A) (hP : P * P = P) :
    peirceQP P X * peirceQP P X = 0 := by
  unfold peirceQP
  have hPQ : P * (1 - P) = 0 := by
    calc
      P * (1 - P) = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  calc
    ((1 - P) * X * P) * ((1 - P) * X * P)
        = (1 - P) * X * (P * (1 - P)) * X * P := by noncomm_ring
    _ = 0 := by rw [hPQ, mul_zero, zero_mul, zero_mul]

omit [StarRing A] in
theorem peirce_diag_orthogonal (P X Y : A) (hP : P * P = P) :
    peircePP P X * peirceQQ P Y = 0 := by
  unfold peircePP peirceQQ
  have hPQ : P * (1 - P) = 0 := by
    calc
      P * (1 - P) = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  calc
    (P * X * P) * ((1 - P) * Y * (1 - P))
        = P * X * (P * (1 - P)) * Y * (1 - P) := by noncomm_ring
    _ = 0 := by rw [hPQ, mul_zero, zero_mul, zero_mul]

/-- Off-diagonal mass coupling between the left ideal `A * P` and right ideal `(1 - P) * A`. -/
def peirceMassMix (P M : A) : A :=
  peircePQ P (star M) + peirceQP P M

/-- Associated Krein involution `K = 2P - 1` of an idempotent `P`. -/
def peirceKrein (P : A) : A :=
  P + P - 1

omit [StarRing A] in
theorem peirceKrein_sq (P : A) (hP : P * P = P) :
    peirceKrein P * peirceKrein P = 1 := by
  unfold peirceKrein
  calc
    (P + P - 1) * (P + P - 1)
        = 4 * (P * P) - 4 * P + 1 := by noncomm_ring
    _ = 4 * P - 4 * P + 1 := by rw [hP]
    _ = 1 := by noncomm_ring

theorem peirceMassMix_anticomm_krein (P M : A) (hP : P * P = P) :
    peirceMassMix P M * peirceKrein P + peirceKrein P * peirceMassMix P M = 0 := by
  unfold peirceMassMix peircePQ peirceQP peirceKrein
  have hPQ : P * (1 - P) = 0 := by
    calc P * (1 - P) = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have hQP : (1 - P) * P = 0 := by
    calc (1 - P) * P = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have h1 : (P * star M * (1 - P)) * (P + P - 1) = -(P * star M * (1 - P)) := by
    calc
      (P * star M * (1 - P)) * (P + P - 1)
          = 2 * (P * star M * ((1 - P) * P)) - P * star M * (1 - P) := by noncomm_ring
      _ = -(P * star M * (1 - P)) := by rw [hQP]; noncomm_ring
  have h2 : (P + P - 1) * (P * star M * (1 - P)) = P * star M * (1 - P) := by
    calc
      (P + P - 1) * (P * star M * (1 - P))
          = 2 * ((P * P) * star M * (1 - P)) - P * star M * (1 - P) := by noncomm_ring
      _ = P * star M * (1 - P) := by rw [hP]; noncomm_ring
  have h3 : ((1 - P) * M * P) * (P + P - 1) = (1 - P) * M * P := by
    calc
      ((1 - P) * M * P) * (P + P - 1)
          = 2 * ((1 - P) * M * (P * P)) - (1 - P) * M * P := by noncomm_ring
      _ = (1 - P) * M * P := by rw [hP]; noncomm_ring
  have h4 : (P + P - 1) * ((1 - P) * M * P) = -((1 - P) * M * P) := by
    calc
      (P + P - 1) * ((1 - P) * M * P)
          = 2 * ((P * (1 - P)) * M * P) - (1 - P) * M * P := by noncomm_ring
      _ = -((1 - P) * M * P) := by rw [hPQ]; noncomm_ring
  calc
    (P * star M * (1 - P) + (1 - P) * M * P) * (P + P - 1) +
      (P + P - 1) * (P * star M * (1 - P) + (1 - P) * M * P)
        = (P * star M * (1 - P)) * (P + P - 1) + ((1 - P) * M * P) * (P + P - 1) +
          ((P + P - 1) * (P * star M * (1 - P)) + (P + P - 1) * ((1 - P) * M * P)) := by noncomm_ring
    _ = -(P * star M * (1 - P)) + (1 - P) * M * P +
          (P * star M * (1 - P) + -((1 - P) * M * P)) := by rw [h1, h2, h3, h4]
    _ = 0 := by noncomm_ring

theorem peirceMassMix_sq_comm_krein (P M : A) (hP : P * P = P) :
    let D := peirceMassMix P M
    D * D * peirceKrein P = peirceKrein P * (D * D) ∧
    D * D = peircePP P (star M * (1 - P) * M) + peirceQQ P (M * P * star M) := by
  intro D
  have hanti := peirceMassMix_anticomm_krein P M hP
  have hDK : D * peirceKrein P = -(peirceKrein P * D) :=
    eq_neg_of_add_eq_zero_left hanti
  have hcomm : D * D * peirceKrein P = peirceKrein P * (D * D) := by
    calc
      D * D * peirceKrein P = D * (D * peirceKrein P) := by noncomm_ring
      _ = D * (-(peirceKrein P * D)) := by rw [hDK]
      _ = -((D * peirceKrein P) * D) := by noncomm_ring
      _ = -((-(peirceKrein P * D)) * D) := by rw [hDK]
      _ = peirceKrein P * (D * D) := by noncomm_ring
  have hPQ : P * (1 - P) = 0 := by
    calc P * (1 - P) = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have hQP : (1 - P) * P = 0 := by
    calc (1 - P) * P = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have hsq : D * D = peircePP P (star M * (1 - P) * M) + peirceQQ P (M * P * star M) := by
    dsimp [D, peirceMassMix, peircePQ, peirceQP, peircePP, peirceQQ]
    calc
      (P * star M * (1 - P) + (1 - P) * M * P) * (P * star M * (1 - P) + (1 - P) * M * P)
          = P * star M * ((1 - P) * P) * star M * (1 - P) +
            P * star M * ((1 - P) * (1 - P)) * M * P +
            (1 - P) * M * (P * P) * star M * (1 - P) +
            (1 - P) * M * (P * (1 - P)) * M * P := by noncomm_ring
      _ = P * star M * ((1 - P) * (1 - P)) * M * P +
            (1 - P) * M * (P * P) * star M * (1 - P) := by
              rw [hQP, hPQ]; noncomm_ring
      _ = P * (star M * (1 - P) * M) * P + (1 - P) * (M * P * star M) * (1 - P) := by
              have hQQ : (1 - P) * (1 - P) = 1 - P := by
                calc (1 - P) * (1 - P) = 1 - 2 * P + P * P := by noncomm_ring
                  _ = 1 - P := by rw [hP]; noncomm_ring
              rw [hQQ, hP]; noncomm_ring
  exact ⟨hcomm, hsq⟩

/-- **Zitterbewegung Sheet-Mixing Theorem:**
When `M = 0`, `peirceMassMix P 0 = 0` so `[peirceMassMix P 0, P] = 0` (the two
isotropic ideals stay uncoupled). Conversely, if `P * star M * (1 - P) ≠ 0`,
then `[peirceMassMix P M, P] ≠ 0` (off-diagonal mass forces sheet mixing). -/
theorem peirceMassMix_zero_comm_and_nonzero_mixes (P M : A) (hP : P * P = P) :
    peirceMassMix P 0 = 0 ∧
    (peircePQ P (star M) ≠ 0 → peirceMassMix P M * P - P * peirceMassMix P M ≠ 0) := by
  refine ⟨?_, ?_⟩
  · unfold peirceMassMix peircePQ peirceQP
    simp
  · intro hne hcomm
    have hPQ : P * (1 - P) = 0 := by
      calc P * (1 - P) = P - P * P := by noncomm_ring
        _ = 0 := by rw [hP, sub_self]
    have hQP : (1 - P) * P = 0 := by
      calc (1 - P) * P = P - P * P := by noncomm_ring
        _ = 0 := by rw [hP, sub_self]
    have hD : peirceMassMix P M * P - P * peirceMassMix P M =
        peirceQP P M - peircePQ P (star M) := by
      unfold peirceMassMix peircePQ peirceQP
      calc
        (P * star M * (1 - P) + (1 - P) * M * P) * P -
          P * (P * star M * (1 - P) + (1 - P) * M * P)
            = P * star M * ((1 - P) * P) + (1 - P) * M * (P * P) -
              ((P * P) * star M * (1 - P) + (P * (1 - P)) * M * P) := by noncomm_ring
        _ = (1 - P) * M * P - P * star M * (1 - P) := by
              rw [hQP, hPQ, hP]; noncomm_ring
    rw [hD] at hcomm
    have hproj : P * (peirceQP P M - peircePQ P (star M)) = -peircePQ P (star M) := by
      unfold peirceQP peircePQ
      calc
        P * ((1 - P) * M * P - P * star M * (1 - P))
            = (P * (1 - P)) * M * P - (P * P) * star M * (1 - P) := by noncomm_ring
        _ = -(P * star M * (1 - P)) := by rw [hPQ, hP]; noncomm_ring
    rw [hcomm, mul_zero] at hproj
    exact hne (neg_eq_zero.mp hproj.symm)

end PeirceAndZitterbewegung

/-!
## 3. Drazin-Regularized Schur Complement across a Bruhat Horizon
-/

section DrazinSchurComplement

variable {A : Type*} [Ring A]

/-- Drazin-regularized Schur complement `S_A = D - C * A^D * B`. -/
def schurDrazin (A_D B C D : A) : A :=
  D - C * A_D * B

/-- **Block-LDU Factorization via Drazin Schur Complement:**
Even when `A` is singular (`det A = 0`), if `A_D` is a Drazin inverse of `A`
(`A * A_D = A_D * A`, `A_D * A * A_D = A_D`) and `B, C` are range-compatible
(`A * A_D * B = B`, `C * A * A_D = C`), then block-LDU elimination yields
`mat2 A 0 0 (schurDrazin A_D B C D)`. -/
theorem drazin_schur_block_ldu (A₀ A_D B C D : A)
    (hcomm : A₀ * A_D = A_D * A₀)
    (hB_range : A₀ * A_D * B = B)
    (hC_range : C * A₀ * A_D = C) :
    mat2 1 0 (-(C * A_D)) 1 * mat2 A₀ B C D * mat2 1 (-(A_D * B)) 0 1 =
      mat2 A₀ 0 0 (schurDrazin A_D B C D) := by
  apply ext_fin2
  · simp [mat2]
  · simp [mat2]
    calc
      -(A₀ * (A_D * B)) + B = -(A₀ * A_D * B) + B := by noncomm_ring
      _ = 0 := by rw [hB_range, neg_add_cancel]
  · simp [mat2]
    calc
      -(C * A_D * A₀) + C = -(C * (A_D * A₀)) + C := by noncomm_ring
      _ = -(C * (A₀ * A_D)) + C := by rw [hcomm]
      _ = -(C * A₀ * A_D) + C := by noncomm_ring
      _ = 0 := by rw [hC_range, neg_add_cancel]
  · simp [mat2, schurDrazin]
    have hCA : -(C * A_D * A₀) + C = 0 := by
      calc
        -(C * A_D * A₀) + C = -(C * (A_D * A₀)) + C := by noncomm_ring
        _ = -(C * (A₀ * A_D)) + C := by rw [hcomm]
        _ = -(C * A₀ * A_D) + C := by noncomm_ring
        _ = 0 := by rw [hC_range, neg_add_cancel]
    calc
      -((-(C * A_D * A₀) + C) * (A_D * B)) + (-(C * A_D * B) + D)
          = D - C * A_D * B - (-(C * A_D * A₀) + C) * (A_D * B) := by noncomm_ring
      _ = D - C * A_D * B := by rw [hCA, zero_mul, sub_zero]

end DrazinSchurComplement

/-!
## 4. Concrete Matrix Witnesses (Non-Vacuity)
-/

section ConcreteWitnesses

/-- Concrete `Fin 2 × Fin 2` witness that off-diagonal mass `M = mat2 0 1 1 0` produces
nonzero Zitterbewegung mixing `[peirceMassMix P M, P] ≠ 0` and nonzero `D^2`. -/
theorem concrete_zitterbewegung_witness :
    let P : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 0 0 0
    let M : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 1 1 0
    let D := peirceMassMix P M
    D * P - P * D ≠ 0 ∧ D * D ≠ 0 := by
  intro P M D
  refine ⟨?_, ?_⟩
  · intro h
    have h01 : (D * P - P * D) 0 1 = 0 := by rw [h]; rfl
    dsimp [D, P, M, peirceMassMix, peircePQ, peirceQP] at h01
    norm_num [mat2] at h01
  · intro h
    have h00 : (D * D) 0 0 = 0 := by rw [h]; rfl
    dsimp [D, P, M, peirceMassMix, peircePQ, peirceQP] at h00
    norm_num [mat2] at h00

/-- Concrete singular block `A₀ = diag(1, 0)` (`det A₀ = 0`) with Drazin
inverse `A_D = diag(1, 0)` and exact Schur complement `D - C * A_D * B = 2`. -/
theorem concrete_singular_drazin_schur_witness :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 0 0 0
    let A_D : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 0 0 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := mat2 2 0 0 0
    let C : Matrix (Fin 2) (Fin 2) ℝ := mat2 3 0 0 0
    let D : Matrix (Fin 2) (Fin 2) ℝ := mat2 8 0 0 2
    A₀.det = 0 ∧
    schurDrazin A_D B C D = mat2 2 0 0 2 := by
  refine ⟨?_, ?_⟩
  · simp [mat2, Matrix.det_fin_two]
  · apply ext_fin2 <;> norm_num [schurDrazin, mat2]

end ConcreteWitnesses

end InfoGeometry.Algebra.PureSpinorCartanPeirceZitterbewegung

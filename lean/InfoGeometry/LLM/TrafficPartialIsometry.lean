/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Singular.MoorePenrose
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Traffic Partial Isometry and Supported Modular Action

Establishes the finite algebraic backbone of the support-restricted modular
operator `Δ_P(X) = L * X * R⁺`, where `L = P * Pᵀ`, `R = Pᵀ * P`, and `R⁺`
is a certified Moore–Penrose inverse (`IsMoorePenroseInverse R R⁺`) from
`InfoGeometry.Singular.MoorePenrose`:

1. `moorePenrose_unique`: uniqueness of Moore–Penrose inverses in any star ring,
   forcing `R⁺ᵀ = R⁺` whenever `Rᵀ = R` and `R⁺ = R` for symmetric idempotents.
2. `modularOp_self`: `Δ_P(P) = P` unconditionally for every matrix `P` and every
   certified Moore–Penrose inverse `R⁺` of `R = Pᵀ * P`.
3. `supported_identity_iff_partialIsometry`: assuming `P` admits a nonzero
   fixed mode `u` of `L = P * Pᵀ` (which holds for every normalized traffic matrix
   via `u = √m`), `Δ_P` acts as the identity on `S_P = {L * Y * R}` iff
   `P * Pᵀ * P = P` (equivalently `R^2 = R` or `L^2 = L`).
-/

namespace InfoGeometry.LLM.TrafficPartialIsometry

open scoped BigOperators Matrix
open InfoGeometry.Singular.MoorePenrose

section MoorePenroseAlgebra

/-- Moore–Penrose inverses are unique in any star ring. -/
theorem moorePenrose_unique {S : Type*} [Ring S] [StarRing S] {A B₁ B₂ : S}
    (h₁ : IsMoorePenroseInverse A B₁) (h₂ : IsMoorePenroseInverse A B₂) :
    B₁ = B₂ := by
  have hAB1_star : star (A * B₁) = A * B₁ := h₁.2.2.1
  have hB1A_star : star (B₁ * A) = B₁ * A := h₁.2.2.2
  have hAB2_star : star (A * B₂) = A * B₂ := h₂.2.2.1
  have hB2A_star : star (B₂ * A) = B₂ * A := h₂.2.2.2
  have hAB : A * B₁ = A * B₂ := by
    calc
      A * B₁ = (A * B₂ * A) * B₁ := by rw [h₂.1]
      _ = (A * B₂) * (A * B₁) := by simp only [mul_assoc]
      _ = star (A * B₂) * star (A * B₁) := by rw [hAB2_star, hAB1_star]
      _ = star ((A * B₁) * (A * B₂)) := by rw [← star_mul (A * B₁) (A * B₂)]
      _ = star ((A * B₁ * A) * B₂) := by simp only [mul_assoc]
      _ = star (A * B₂) := by rw [h₁.1]
      _ = A * B₂ := hAB2_star
  have hBA : B₁ * A = B₂ * A := by
    calc
      B₁ * A = B₁ * (A * B₂ * A) := by rw [h₂.1]
      _ = (B₁ * A) * (B₂ * A) := by simp only [mul_assoc]
      _ = star (B₁ * A) * star (B₂ * A) := by rw [hB1A_star, hB2A_star]
      _ = star (B₂ * (A * B₁ * A)) := by
        rw [← star_mul (B₂ * A) (B₁ * A)]
        simp only [mul_assoc]
      _ = star (B₂ * A) := by rw [h₁.1]
      _ = B₂ * A := hB2A_star
  calc
    B₁ = B₁ * A * B₁ := h₁.2.1.symm
    _ = (B₂ * A) * B₁ := by rw [hBA]
    _ = B₂ * (A * B₁) := by simp only [mul_assoc]
    _ = B₂ * (A * B₂) := by rw [hAB]
    _ = B₂ * A * B₂ := by simp only [mul_assoc]
    _ = B₂ := h₂.2.1

/-- Over `ℝ`, the Moore–Penrose inverse of a symmetric matrix is symmetric. -/
theorem moorePenrose_transpose_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : Aᵀ = A) (hmp : IsMoorePenroseInverse A B) :
    Bᵀ = B := by
  have hmp_t : IsMoorePenroseInverse A Bᵀ := by
    refine IsMoorePenroseInverse.mk ?_ ?_ ?_ ?_
    · calc
        A * Bᵀ * A = Aᵀ * Bᵀ * Aᵀ := by rw [hA]
        _ = (A * B * A)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_mul]; simp only [mul_assoc]
        _ = Aᵀ := by rw [hmp.1]
        _ = A := hA
    · calc
        Bᵀ * A * Bᵀ = Bᵀ * Aᵀ * Bᵀ := by rw [hA]
        _ = (B * A * B)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_mul]; simp only [mul_assoc]
        _ = Bᵀ := by rw [hmp.2.1]
    · have hBA : star (B * A) = B * A := hmp.2.2.2
      change (A * Bᵀ)ᵀ = A * Bᵀ
      calc
        (A * Bᵀ)ᵀ = B * Aᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = B * A := by rw [hA]
        _ = (B * A)ᵀ := hBA.symm
        _ = Aᵀ * Bᵀ := Matrix.transpose_mul B A
        _ = A * Bᵀ := by rw [hA]
    · have hAB : star (A * B) = A * B := hmp.2.2.1
      change (Bᵀ * A)ᵀ = Bᵀ * A
      calc
        (Bᵀ * A)ᵀ = Aᵀ * B := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = A * B := by rw [hA]
        _ = (A * B)ᵀ := hAB.symm
        _ = Bᵀ * Aᵀ := Matrix.transpose_mul A B
        _ = Bᵀ * A := by rw [hA]
  exact moorePenrose_unique hmp_t hmp

/-- The unique Moore–Penrose inverse of a symmetric idempotent matrix is itself. -/
theorem moorePenrose_eq_self_of_idem {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : Aᵀ = A) (hidem : A * A = A)
    (hmp : IsMoorePenroseInverse A B) :
    B = A := by
  have hself : IsMoorePenroseInverse A A :=
    IsMoorePenroseInverse.selfAdjointIdempotent_self_isMoorePenrose hidem hA
  exact moorePenrose_unique hmp hself

end MoorePenroseAlgebra

section GramAndFrobenius

/-- Left Gram matrix `L = P * Pᵀ`. -/
def leftGram {I J : Type*} [Fintype J] (P : Matrix I J ℝ) : Matrix I I ℝ := P * Pᵀ

/-- Right Gram matrix `R = Pᵀ * P`. -/
def rightGram {I J : Type*} [Fintype I] (P : Matrix I J ℝ) : Matrix J J ℝ := Pᵀ * P

/-- Frobenius inner product `⟨A, B⟩_F = tr(Aᵀ * B)`. -/
def frobInner {I J : Type*} [Fintype I] [Fintype J] (A B : Matrix I J ℝ) : ℝ :=
  Matrix.trace (Aᵀ * B)

/-- Partial-isometry condition `P * Pᵀ * P = P`. -/
def IsPartialIsometry {I J : Type*} [Fintype I] [Fintype J] (P : Matrix I J ℝ) : Prop :=
  P * Pᵀ * P = P

/-- Operator support subspace `S_P = {L * Y * R : Y ∈ ℝ^{I × J}}`. -/
def InSupport {I J : Type*} [Fintype I] [Fintype J] (P X : Matrix I J ℝ) : Prop :=
  ∃ Y : Matrix I J ℝ, leftGram P * Y * rightGram P = X

/-- Support-restricted modular operator `Δ_P(X) = L * X * R⁺`. -/
def modularOp {I J : Type*} [Fintype I] [Fintype J]
    (P : Matrix I J ℝ) (Rpinv : Matrix J J ℝ) (X : Matrix I J ℝ) : Matrix I J ℝ :=
  leftGram P * X * Rpinv

theorem leftGram_transpose {I J : Type*} [Fintype J] (P : Matrix I J ℝ) :
    (leftGram P)ᵀ = leftGram P := by
  simp [leftGram, Matrix.transpose_mul]

theorem rightGram_transpose {I J : Type*} [Fintype I] (P : Matrix I J ℝ) :
    (rightGram P)ᵀ = rightGram P := by
  simp [rightGram, Matrix.transpose_mul]

theorem leftGram_isHermitian {I J : Type*} [Fintype J] (P : Matrix I J ℝ) :
    (leftGram P).IsHermitian :=
  leftGram_transpose P

theorem rightGram_isHermitian {I J : Type*} [Fintype I] (P : Matrix I J ℝ) :
    (rightGram P).IsHermitian :=
  rightGram_transpose P

theorem leftGram_posSemidef {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (P : Matrix I J ℝ) : (leftGram P).PosSemidef := by
  simpa [leftGram] using (Matrix.PosSemidef.one (n := J) (R := ℝ)).mul_mul_conjTranspose_same P

theorem rightGram_posSemidef {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (P : Matrix I J ℝ) : (rightGram P).PosSemidef := by
  simpa [rightGram] using (Matrix.PosSemidef.one (n := I) (R := ℝ)).conjTranspose_mul_mul_same P

theorem frobInner_eq_sum {I J : Type*} [Fintype I] [Fintype J] (A B : Matrix I J ℝ) :
    frobInner A B = ∑ i : I, ∑ j : J, A i j * B i j := by
  unfold frobInner Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem frobInner_symm {I J : Type*} [Fintype I] [Fintype J] (A B : Matrix I J ℝ) :
    frobInner A B = frobInner B A := by
  rw [frobInner_eq_sum, frobInner_eq_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm (A i j) (B i j)

theorem frobInner_self_nonneg {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℝ) :
    0 ≤ frobInner A A := by
  rw [frobInner_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j)

theorem frobInner_self_eq_zero_iff {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℝ) :
    frobInner A A = 0 ↔ A = 0 := by
  rw [frobInner_eq_sum]
  constructor
  · intro h
    have hi : ∀ i ∈ (Finset.univ : Finset I), ∑ j : J, A i j * A i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j)).mp h
    ext i j
    have hj : ∀ j ∈ (Finset.univ : Finset J), A i j * A i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (A i j)).mp
        (hi i (Finset.mem_univ i))
    exact mul_self_eq_zero.mp (hj j (Finset.mem_univ j))
  · rintro rfl
    simp

/-- Symmetric matrix square vanishing on a product forces the single product to vanish. -/
theorem eq_zero_of_symm_sq_mul_eq_zero {n m : Type*} [Fintype n] [Fintype m]
    {L : Matrix n n ℝ} {A : Matrix n m ℝ}
    (hL : Lᵀ = L) (hsq : L * L * A = 0) : L * A = 0 := by
  rw [← frobInner_self_eq_zero_iff]
  unfold frobInner
  have htr : Matrix.trace ((L * A)ᵀ * (L * A)) = Matrix.trace (Aᵀ * (L * L * A)) := by
    rw [Matrix.transpose_mul, hL]
    simp only [Matrix.mul_assoc]
  rw [htr, hsq, Matrix.mul_zero, Matrix.trace_zero]

end GramAndFrobenius

section PartialIsometryEquivalences

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Algebraic characterizations of `P * Pᵀ * P = P`. -/
theorem partialIsometry_iff_rightGram_idem (P : Matrix I J ℝ) :
    IsPartialIsometry P ↔ rightGram P * rightGram P = rightGram P := by
  constructor
  · intro h
    calc
      rightGram P * rightGram P = Pᵀ * (P * Pᵀ * P) := by
        simp only [rightGram, Matrix.mul_assoc]
      _ = Pᵀ * P := by rw [h]
      _ = rightGram P := rfl
  · intro hR
    have hdiff : P * rightGram P - P = 0 := by
      rw [← frobInner_self_eq_zero_iff]
      unfold frobInner
      have hexp :
          (P * rightGram P - P)ᵀ * (P * rightGram P - P) =
            rightGram P * rightGram P * rightGram P - 2 • (rightGram P * rightGram P) +
              rightGram P := by
        rw [Matrix.transpose_sub, Matrix.transpose_mul, rightGram_transpose]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, rightGram, two_smul]
        abel_nf
      rw [hexp, hR, hR, two_smul]
      simp only [Matrix.trace_sub, Matrix.trace_add]
      ring
    have hP : P * rightGram P = P := sub_eq_zero.mp hdiff
    simpa [IsPartialIsometry, rightGram, Matrix.mul_assoc] using hP

theorem partialIsometry_iff_leftGram_idem (P : Matrix I J ℝ) :
    IsPartialIsometry P ↔ leftGram P * leftGram P = leftGram P := by
  constructor
  · intro h
    calc
      leftGram P * leftGram P = (P * Pᵀ * P) * Pᵀ := by
        simp only [leftGram, Matrix.mul_assoc]
      _ = P * Pᵀ := by rw [h]
      _ = leftGram P := rfl
  · intro hL
    have hdiff : leftGram P * P - P = 0 := by
      rw [← frobInner_self_eq_zero_iff]
      unfold frobInner
      have hexp :
          Matrix.trace ((leftGram P * P - P)ᵀ * (leftGram P * P - P)) =
            Matrix.trace (leftGram P * leftGram P * leftGram P) -
              2 * Matrix.trace (leftGram P * leftGram P) + Matrix.trace (leftGram P) := by
        rw [Matrix.transpose_sub, Matrix.transpose_mul, leftGram_transpose]
        have h1 :
            (Pᵀ * leftGram P - Pᵀ) * (leftGram P * P - P) =
              Pᵀ * leftGram P * leftGram P * P - Pᵀ * leftGram P * P -
                Pᵀ * leftGram P * P + Pᵀ * P := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
          abel
        rw [h1, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
        have ht1 :
            Matrix.trace (Pᵀ * leftGram P * leftGram P * P) =
              Matrix.trace (leftGram P * leftGram P * leftGram P) := by
          rw [Matrix.mul_assoc Pᵀ, Matrix.mul_assoc (leftGram P), Matrix.trace_mul_comm]
          simp only [leftGram, Matrix.mul_assoc]
        have ht2 :
            Matrix.trace (Pᵀ * leftGram P * P) = Matrix.trace (leftGram P * leftGram P) := by
          rw [Matrix.mul_assoc Pᵀ, Matrix.trace_mul_comm]
          simp only [leftGram, Matrix.mul_assoc]
        have ht3 : Matrix.trace (Pᵀ * P) = Matrix.trace (leftGram P) :=
          Matrix.trace_mul_comm Pᵀ P
        rw [ht1, ht2, ht3]
        ring
      rw [hexp, hL, hL]
      ring
    simpa [IsPartialIsometry, leftGram] using sub_eq_zero.mp hdiff

section ModularProperties

variable [DecidableEq J]
variable (P : Matrix I J ℝ) (Rpinv : Matrix J J ℝ)

/-- Right projector `E = R * R⁺` absorbs `P` on the right unconditionally. -/
theorem mul_rightProj_eq (hmp : IsMoorePenroseInverse (rightGram P) Rpinv) :
    P * (rightGram P * Rpinv) = P := by
  set E := rightGram P * Rpinv
  have hER : E * rightGram P = rightGram P := hmp.1
  have hE_sym : Eᵀ = E := hmp.2.2.1
  have hdiff : P - P * E = 0 := by
    rw [← frobInner_self_eq_zero_iff]
    unfold frobInner
    have hP_sub : P - P * E = P * (1 - E) := by rw [Matrix.mul_sub, Matrix.mul_one]
    rw [hP_sub, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hE_sym]
    have hmul :
        (1 - E) * Pᵀ * (P * (1 - E)) =
          ((1 - E) * rightGram P) * (1 - E) := by
      simp only [rightGram, Matrix.mul_assoc]
    have hkill : (1 - E) * rightGram P = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hER, sub_self]
    rw [hmul, hkill, Matrix.zero_mul, Matrix.trace_zero]
  exact (sub_eq_zero.mp hdiff).symm

/-- `Δ_P(P) = P` unconditionally at every rank. -/
theorem modularOp_self (hmp : IsMoorePenroseInverse (rightGram P) Rpinv) :
    modularOp P Rpinv P = P := by
  calc
    modularOp P Rpinv P = P * Pᵀ * P * Rpinv := rfl
    _ = P * (rightGram P * Rpinv) := by simp only [rightGram, Matrix.mul_assoc]
    _ = P := mul_rightProj_eq P Rpinv hmp

/-- If `P` is a partial isometry, `Δ_P` fixes every element of `S_P`. -/
theorem modularOp_eq_id_on_support_of_partialIsometry
    (hmp : IsMoorePenroseInverse (rightGram P) Rpinv) (hiso : IsPartialIsometry P)
    {X : Matrix I J ℝ} (hX : InSupport P X) :
    modularOp P Rpinv X = X := by
  rcases hX with ⟨Y, rfl⟩
  have hR_idem : rightGram P * rightGram P = rightGram P :=
    (partialIsometry_iff_rightGram_idem P).mp hiso
  have hL_idem : leftGram P * leftGram P = leftGram P :=
    (partialIsometry_iff_leftGram_idem P).mp hiso
  have hRpinv_eq : Rpinv = rightGram P :=
    moorePenrose_eq_self_of_idem (rightGram_transpose P) hR_idem hmp
  calc
    modularOp P Rpinv (leftGram P * Y * rightGram P)
        = (leftGram P * leftGram P) * Y * (rightGram P * Rpinv) := by
            simp only [modularOp, Matrix.mul_assoc]
    _ = leftGram P * Y * (rightGram P * rightGram P) := by rw [hL_idem, hRpinv_eq]
    _ = leftGram P * Y * rightGram P := by rw [hR_idem]

private lemma mul_vecMulVec_local {m n o : Type*} [Fintype n]
    (A : Matrix m n ℝ) (u : n → ℝ) (v : o → ℝ) :
    A * Matrix.vecMulVec u v = Matrix.vecMulVec (A *ᵥ u) v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma vecMulVec_mul_of_symm {m n : Type*} [Fintype n]
    (u : m → ℝ) (v : n → ℝ) {B : Matrix n n ℝ} (hB : Bᵀ = B) :
    Matrix.vecMulVec u v * B = Matrix.vecMulVec u (B *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hjk : B k j = B j k := congrFun (congrFun hB j) k
  rw [hjk]
  ring

/-- Assuming a nonzero stationary mode `L *ᵥ u = u` (present whenever `P` comes
from normalizing a probability matrix via `u = √m`), identity action of `Δ_P` on
`S_P` forces `P * Pᵀ * P = P`. -/
theorem partialIsometry_of_modularOp_eq_id_on_support
    (hmp : IsMoorePenroseInverse (rightGram P) Rpinv)
    (hu : ∃ u : I → ℝ, u ≠ 0 ∧ (leftGram P).mulVec u = u)
    (hid : ∀ X : Matrix I J ℝ, InSupport P X → modularOp P Rpinv X = X) :
    IsPartialIsometry P := by
  rcases hu with ⟨u, hu_ne, hu_fix⟩
  have hRpinv_sym : Rpinvᵀ = Rpinv := moorePenrose_transpose_eq (rightGram_transpose P) hmp
  have h_eq : ∀ y : J → ℝ, (Rpinv *ᵥ ((rightGram P) *ᵥ y)) = (rightGram P) *ᵥ y := by
    intro y
    let Y : Matrix I J ℝ := Matrix.vecMulVec u y
    have hmem : InSupport P (leftGram P * Y * rightGram P) := ⟨Y, rfl⟩
    have hact := hid (leftGram P * Y * rightGram P) hmem
    have hsup :
        leftGram P * Y * rightGram P = Matrix.vecMulVec u ((rightGram P) *ᵥ y) := by
      rw [mul_vecMulVec_local, hu_fix, vecMulVec_mul_of_symm u y (rightGram_transpose P)]
    have hmod :
        modularOp P Rpinv (leftGram P * Y * rightGram P) =
          Matrix.vecMulVec u (Rpinv *ᵥ ((rightGram P) *ᵥ y)) := by
      unfold modularOp
      rw [hsup, mul_vecMulVec_local, hu_fix, vecMulVec_mul_of_symm u _ hRpinv_sym]
    rw [hmod, hsup] at hact
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : I, u i₀ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hu_ne (funext hnone)
    ext j
    have hij := congrFun (congrFun hact i₀) j
    simp only [Matrix.vecMulVec_apply] at hij
    exact mul_left_cancel₀ hi₀ hij
  have hR_eq : Rpinv * rightGram P = rightGram P := by
    ext j k
    have hcol := congrFun (h_eq (Pi.single k 1)) j
    have hlhs : (Rpinv *ᵥ ((rightGram P) *ᵥ Pi.single k 1)) j = (Rpinv * rightGram P) j k := by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply]
    have hrhs : ((rightGram P) *ᵥ Pi.single k 1) j = rightGram P j k := by
      simp [Matrix.mulVec_single]
    rw [← hlhs, ← hrhs]
    exact hcol
  have hR_idem : rightGram P * rightGram P = rightGram P := by
    calc
      rightGram P * rightGram P
          = (Rpinv * rightGram P) * (Rpinv * rightGram P) := by rw [hR_eq]
      _ = (Rpinv * rightGram P * Rpinv) * rightGram P := by simp only [Matrix.mul_assoc]
      _ = Rpinv * rightGram P := by rw [hmp.2.1]
      _ = rightGram P := hR_eq
  exact (partialIsometry_iff_rightGram_idem P).mpr hR_idem

/-- Zero-support-defect equivalence on matrices admitting a nonzero `L`-fixed mode:
`Δ_P` acts as the identity on `S_P` iff `P` is a partial isometry (`P * Pᵀ * P = P`). -/
theorem supported_identity_iff_partialIsometry
    (hmp : IsMoorePenroseInverse (rightGram P) Rpinv)
    (hu : ∃ u : I → ℝ, u ≠ 0 ∧ (leftGram P).mulVec u = u) :
    (∀ X : Matrix I J ℝ, InSupport P X → modularOp P Rpinv X = X) ↔
      IsPartialIsometry P :=
  ⟨partialIsometry_of_modularOp_eq_id_on_support P Rpinv hmp hu,
   fun hiso _ hX => modularOp_eq_id_on_support_of_partialIsometry P Rpinv hmp hiso hX⟩

end ModularProperties

end PartialIsometryEquivalences

end InfoGeometry.LLM.TrafficPartialIsometry

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

/-!
# Graded Bilinear Orthogonality, Abelian-Ideal Degeneracy, and Radical Pairings

Pure-algebraic theorems in `InfoGeometry.PureMath`:
1. Orthogonality of invariant bilinear forms under integer grading derivations,
   isotropicity of positive-grade ideals, and opposite-grade non-degeneracy.
2. Vanishing of the trace form on any abelian ideal of a semidirect block
   adjoint representation over a commutative ring.
3. Explicit comparison of the two 5-dimensional nilpotent Lie algebras over `ℤ`:
   the 3-step algebra `n5` (2-dimensional center, lower central series `5 → 3 → 2 → 0`)
   and the 2-step algebra `heis5` (1-dimensional center, lower central series `5 → 1 → 0`),
   both with identically vanishing trace form.
4. Orthogonal idempotent decompositions for an involution (`K^2 = 1`, 2 eigenspaces)
   and a tripotent (`D^3 = D`, 3 eigenspaces generating a 5-grading under `ad_D`),
   plus square-zero property on the extreme grade-shift block `P_+ X P_-`.
5. Conjugate symplectic pairings on a square-zero radical element (`p` vs. `u = ival • p`)
   and strict positivity of the repulsive inverse-square expression `p^2 / 2 + c / y^2`.
-/

namespace InfoGeometry.PureMath.GradedKillingRadicalPairing

open scoped Matrix

/-! ### 1. Graded Invariant Bilinear Form Orthogonality -/

theorem graded_bilinear_sum_mul_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (adD : V →ₗ[ℝ] V) (K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h_inv : ∀ X Y : V, K (adD X) Y + K X (adD Y) = 0)
    (X Y : V) (i j : ℤ)
    (hX : adD X = (i : ℝ) • X)
    (hY : adD Y = (j : ℝ) • Y) :
    ((i + j : ℤ) : ℝ) * K X Y = 0 := by
  have h := h_inv X Y
  rw [hX, hY] at h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  push_cast
  linarith [h]

theorem graded_bilinear_eq_zero_of_add_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (adD : V →ₗ[ℝ] V) (K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h_inv : ∀ X Y : V, K (adD X) Y + K X (adD Y) = 0)
    (X Y : V) (i j : ℤ)
    (hX : adD X = (i : ℝ) • X)
    (hY : adD Y = (j : ℝ) • Y)
    (hne : i + j ≠ 0) :
    K X Y = 0 := by
  have hmul := graded_bilinear_sum_mul_eq_zero adD K h_inv X Y i j hX hY
  have hcast : ((i + j : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hne
  exact (mul_eq_zero.mp hmul).resolve_left hcast

theorem positive_grade_isotropic {V : Type*} [AddCommGroup V] [Module ℝ V]
    (adD : V →ₗ[ℝ] V) (K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h_inv : ∀ X Y : V, K (adD X) Y + K X (adD Y) = 0)
    (X Y : V) (i j : ℤ)
    (hX : adD X = (i : ℝ) • X)
    (hY : adD Y = (j : ℝ) • Y)
    (hi : 0 < i) (hj : 0 < j) :
    K X Y = 0 :=
  have hpos : 0 < i + j := add_pos hi hj
  graded_bilinear_eq_zero_of_add_ne_zero adD K h_inv X Y i j hX hY (ne_of_gt hpos)

theorem graded_nondeg_opposite_grade_exists {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m : ℕ} (K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (X : V)
    (f : Fin m → V) (g : Fin m → ℤ) (k : ℤ)
    (h_orth : ∀ b : Fin m, k + g b ≠ 0 → K X (f b) = 0)
    (h_ex : ∃ b : Fin m, K X (f b) ≠ 0) :
    ∃ b : Fin m, g b = -k ∧ K X (f b) ≠ 0 := by
  obtain ⟨b, hb⟩ := h_ex
  refine ⟨b, ?_, hb⟩
  by_contra hne
  have hsum : k + g b ≠ 0 := by omega
  exact hb (h_orth b hsum)

/-! ### 2. Semidirect Abelian-Ideal Trace Degeneracy -/

theorem mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem semidirect_abelian_ideal_trace_zero
    {R α β : Type*} [CommRing R] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (C : Matrix β α R) (L : Matrix α α R) (M : Matrix β α R) (N : Matrix β β R) :
    (Matrix.fromBlocks (0 : Matrix α α R) (0 : Matrix α β R) C (0 : Matrix β β R) *
     Matrix.fromBlocks L (0 : Matrix α β R) M N).trace = 0 := by
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
    Finset.sum_const_zero, add_zero]

/-! ### 3. Explicit 5D Nilradicals: 3-Step `n5` vs. 2-Step `heis5` -/

abbrev Mat5Z := Matrix (Fin 5) (Fin 5) ℤ

/-- Adjoint matrices of the 3-step nilpotent 5D algebra `n5`
in basis `(u1, u2, z, w1, w2)` with `[u1, u2] = z`, `[u1, z] = w1`, `[u2, z] = w2`. -/
def n5Ad : Fin 5 → Mat5Z
  | 0 => Matrix.of fun i j =>
      if i = 2 ∧ j = 1 then 1 else if i = 3 ∧ j = 2 then 1 else 0
  | 1 => Matrix.of fun i j =>
      if i = 2 ∧ j = 0 then -1 else if i = 4 ∧ j = 2 then 1 else 0
  | 2 => Matrix.of fun i j =>
      if i = 3 ∧ j = 0 then -1 else if i = 4 ∧ j = 1 then -1 else 0
  | 3 => 0
  | 4 => 0

/-- Adjoint matrices of the 2-step nilpotent 5D Heisenberg algebra `heis5`
in basis `(p1, q1, p2, q2, z)` with `[p1, q1] = z`, `[p2, q2] = z`. -/
def heis5Ad : Fin 5 → Mat5Z
  | 0 => Matrix.of fun i j => if i = 4 ∧ j = 1 then 1 else 0
  | 1 => Matrix.of fun i j => if i = 4 ∧ j = 0 then -1 else 0
  | 2 => Matrix.of fun i j => if i = 4 ∧ j = 3 then 1 else 0
  | 3 => Matrix.of fun i j => if i = 4 ∧ j = 2 then -1 else 0
  | 4 => 0

theorem mat5_int_noncomm :
    ∃ A B : Matrix (Fin 5) (Fin 5) ℤ, A * B ≠ B * A := by
  refine ⟨n5Ad 0, n5Ad 1, ?_⟩
  intro h
  have h30 := congrArg (fun M : Mat5Z => M 3 0) h
  revert h30
  decide

theorem n5_killing_zero (a b : Fin 5) :
    (n5Ad a * n5Ad b).trace = 0 := by
  fin_cases a <;> fin_cases b <;> rfl

theorem n5_center_dim_two :
    n5Ad 3 = 0 ∧ n5Ad 4 = 0 ∧ n5Ad 0 ≠ 0 ∧ n5Ad 1 ≠ 0 ∧ n5Ad 2 ≠ 0 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro h
    have h21 := congrArg (fun M : Mat5Z => M 2 1) h
    revert h21; decide
  · intro h
    have h20 := congrArg (fun M : Mat5Z => M 2 0) h
    revert h20; decide
  · intro h
    have h30 := congrArg (fun M : Mat5Z => M 3 0) h
    revert h30; decide

theorem n5_not_two_step :
    n5Ad 0 * n5Ad 1 ≠ 0 := by
  intro h
  have h30 := congrArg (fun M : Mat5Z => M 3 0) h
  revert h30
  decide

private lemma n5_ad_image_ge_two (c : Fin 5) (k j : Fin 5) (hk : k.val < 2) :
    n5Ad c k j = 0 := by
  revert hk
  fin_cases c <;> fin_cases k <;> fin_cases j <;> simp [n5Ad]

private lemma n5Ad_eq_zero_of_not_step (c i j : Fin 5)
    (h : ¬ ((i = 2 ∧ (j = 0 ∨ j = 1)) ∨ ((i = 3 ∨ i = 4) ∧ j.val ≤ 2))) :
    n5Ad c i j = 0 := by
  fin_cases c <;> simp only [n5Ad, Matrix.of_apply, Matrix.zero_apply]
  · split_ifs with h1 h2
    · exact (h (Or.inl ⟨h1.1, Or.inr h1.2⟩)).elim
    · exact (h (Or.inr ⟨Or.inl h2.1, by simp [h2.2]⟩)).elim
    · rfl
  · split_ifs with h1 h2
    · exact (h (Or.inl ⟨h1.1, Or.inl h1.2⟩)).elim
    · exact (h (Or.inr ⟨Or.inr h2.1, by simp [h2.2]⟩)).elim
    · rfl
  · split_ifs with h1 h2
    · exact (h (Or.inr ⟨Or.inl h1.1, by simp [h1.2]⟩)).elim
    · exact (h (Or.inr ⟨Or.inr h2.1, by simp [h2.2]⟩)).elim
    · rfl

private lemma n5_ad_pair_image_ge_three (a b : Fin 5) (i k : Fin 5) (hi : i.val < 3) :
    (n5Ad a * n5Ad b) i k = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j.val ≤ 1
  · have hbj : n5Ad b j k = 0 :=
      n5Ad_eq_zero_of_not_step b j k (by
        rintro (⟨h2, _⟩ | ⟨h34 | h34, _⟩) <;> subst_vars <;> omega)
    rw [hbj, mul_zero]
  · have hai : n5Ad a i j = 0 :=
      n5Ad_eq_zero_of_not_step a i j (by
        rintro (⟨_, h01 | h01⟩ | ⟨h34 | h34, _⟩) <;> subst_vars <;> omega)
    rw [hai, zero_mul]

private lemma n5_ad_pair_kills_ge_two (a b : Fin 5) (i k : Fin 5) (hk : 2 ≤ k.val) :
    (n5Ad a * n5Ad b) i k = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j.val ≤ 1
  · have hbj : n5Ad b j k = 0 :=
      n5Ad_eq_zero_of_not_step b j k (by
        rintro (⟨h2, _⟩ | ⟨h34 | h34, _⟩) <;> subst_vars <;> omega)
    rw [hbj, mul_zero]
  · by_cases hgt : 2 < j.val
    · have hai : n5Ad a i j = 0 :=
        n5Ad_eq_zero_of_not_step a i j (by
          rintro (⟨_, h01 | h01⟩ | ⟨_, hle2⟩) <;> subst_vars <;> omega)
      rw [hai, zero_mul]
    · have hbj : n5Ad b j k = 0 :=
        n5Ad_eq_zero_of_not_step b j k (by
          rintro (⟨_, h01 | h01⟩ | ⟨_, hle2⟩) <;> subst_vars <;> omega)
      rw [hbj, mul_zero]

theorem n5_three_step_nilpotent (a b c : Fin 5) :
    n5Ad a * n5Ad b * n5Ad c = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k.val < 2
  · rw [n5_ad_image_ge_two c k j hk, mul_zero]
  · rw [n5_ad_pair_kills_ge_two a b i k (Nat.le_of_not_lt hk), zero_mul]

theorem n5_ad_image_strictly_lower (a b : Fin 5) (i j : Fin 5) (hi : i.val < 3) :
    (n5Ad a * n5Ad b) i j = 0 :=
  n5_ad_pair_image_ge_three a b i j hi

theorem heis5_killing_zero (a b : Fin 5) :
    (heis5Ad a * heis5Ad b).trace = 0 := by
  fin_cases a <;> fin_cases b <;> rfl

theorem heis5_center_dim_one :
    heis5Ad 4 = 0 ∧ heis5Ad 0 ≠ 0 ∧ heis5Ad 1 ≠ 0 ∧ heis5Ad 2 ≠ 0 ∧ heis5Ad 3 ≠ 0 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro h
    have h41 := congrArg (fun M : Mat5Z => M 4 1) h
    revert h41; decide
  · intro h
    have h40 := congrArg (fun M : Mat5Z => M 4 0) h
    revert h40; decide
  · intro h
    have h43 := congrArg (fun M : Mat5Z => M 4 3) h
    revert h43; decide
  · intro h
    have h42 := congrArg (fun M : Mat5Z => M 4 2) h
    revert h42; decide

theorem heis5_two_step_nilpotent (a b : Fin 5) :
    heis5Ad a * heis5Ad b = 0 := by
  ext i k
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases k <;> rfl

/-! ### 4. Involution (2-Eigenspace) vs. Tripotent (3-Eigenspace / 5-Grading) -/

theorem involution_conjugation_three_grade {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : K * K = 1) :
    let P_plus : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (1 + K)
    let P_minus : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (1 - K)
    P_plus * P_plus = P_plus ∧
    P_minus * P_minus = P_minus ∧
    P_plus * P_minus = 0 ∧
    P_minus * P_plus = 0 ∧
    P_plus + P_minus = 1 ∧
    P_plus - P_minus = K := by
  intro P_plus P_minus
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    have hmul : (1 + K) * (1 + K) = (2 : ℝ) • (1 + K) := by
      calc (1 + K) * (1 + K) = 1 + K + K + K * K := by noncomm_ring
        _ = 1 + K + K + 1 := by rw [hK]
        _ = (2 : ℝ) • (1 + K) := by
            ext r s; simp [Matrix.smul_apply, Matrix.add_apply]; ring
    have hcalc : P_plus * P_plus = (1 / 4 : ℝ) • ((1 + K) * (1 + K)) := by
      dsimp only [P_plus]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      norm_num
    rw [hcalc, hmul]
    dsimp only [P_plus]
    simp [Matrix.smul_apply, Matrix.add_apply]
    ring
  · ext i j
    have hmul : (1 - K) * (1 - K) = (2 : ℝ) • (1 - K) := by
      calc (1 - K) * (1 - K) = 1 - K - K + K * K := by noncomm_ring
        _ = 1 - K - K + 1 := by rw [hK]
        _ = (2 : ℝ) • (1 - K) := by
            ext r s; simp [Matrix.smul_apply, Matrix.sub_apply]; ring
    have hcalc : P_minus * P_minus = (1 / 4 : ℝ) • ((1 - K) * (1 - K)) := by
      dsimp only [P_minus]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      norm_num
    rw [hcalc, hmul]
    dsimp only [P_minus]
    simp [Matrix.smul_apply, Matrix.sub_apply]
    ring
  · have hmul : (1 + K) * (1 - K) = 0 := by
      calc (1 + K) * (1 - K) = 1 - K * K := by noncomm_ring
        _ = 0 := by rw [hK, sub_self]
    have hcalc : P_plus * P_minus = (1 / 4 : ℝ) • ((1 + K) * (1 - K)) := by
      dsimp only [P_plus, P_minus]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      norm_num
    rw [hcalc, hmul, smul_zero]
  · have hmul : (1 - K) * (1 + K) = 0 := by
      calc (1 - K) * (1 + K) = 1 - K * K := by noncomm_ring
        _ = 0 := by rw [hK, sub_self]
    have hcalc : P_minus * P_plus = (1 / 4 : ℝ) • ((1 - K) * (1 + K)) := by
      dsimp only [P_plus, P_minus]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      norm_num
    rw [hcalc, hmul, smul_zero]
  · ext i j
    dsimp only [P_plus, P_minus]
    simp [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply]
    ring
  · ext i j
    dsimp only [P_plus, P_minus]
    simp [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply]
    ring

theorem tripotent_five_grade_projectors {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D * D * D = D) :
    let P_plus : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (D * D + D)
    let P_minus : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (D * D - D)
    let P_zero : Matrix (Fin n) (Fin n) ℝ := 1 - D * D
    P_plus * P_plus = P_plus ∧
    P_minus * P_minus = P_minus ∧
    P_zero * P_zero = P_zero ∧
    P_plus * P_minus = 0 ∧
    P_plus * P_zero = 0 ∧
    P_minus * P_zero = 0 ∧
    P_plus + P_minus + P_zero = 1 ∧
    P_plus - P_minus = D := by
  intro P_plus P_minus P_zero
  have hD4 : D * D * (D * D) = D * D := by
    calc D * D * (D * D) = (D * D * D) * D := by noncomm_ring
      _ = D * D := by rw [hD]
  have hD3l : D * (D * D) = D := by
    calc D * (D * D) = D * D * D := by noncomm_ring
      _ = D := hD
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hmul : (D * D + D) * (D * D + D) = (2 : ℝ) • (D * D + D) := by
      calc (D * D + D) * (D * D + D)
          = D * D * (D * D) + D * D * D + D * (D * D) + D * D := by noncomm_ring
        _ = D * D + D + D + D * D := by rw [hD4, hD, hD3l]
        _ = (2 : ℝ) • (D * D + D) := by
            ext i j; simp [Matrix.smul_apply, Matrix.add_apply]; ring
    have hcalc : P_plus * P_plus = (1 / 4 : ℝ) • ((D * D + D) * (D * D + D)) := by
      dsimp only [P_plus]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      norm_num
    rw [hcalc, hmul]
    ext i j
    dsimp only [P_plus]
    simp [Matrix.smul_apply, Matrix.add_apply]
    ring
  · have hmul : (D * D - D) * (D * D - D) = (2 : ℝ) • (D * D - D) := by
      calc (D * D - D) * (D * D - D)
          = D * D * (D * D) - D * D * D - D * (D * D) + D * D := by noncomm_ring
        _ = D * D - D - D + D * D := by rw [hD4, hD, hD3l]
        _ = (2 : ℝ) • (D * D - D) := by
            ext i j; simp [Matrix.smul_apply, Matrix.sub_apply]; ring
    have hcalc : P_minus * P_minus = (1 / 4 : ℝ) • ((D * D - D) * (D * D - D)) := by
      dsimp only [P_minus]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      norm_num
    rw [hcalc, hmul]
    ext i j
    dsimp only [P_minus]
    simp [Matrix.smul_apply, Matrix.sub_apply]
    ring
  · dsimp only [P_zero]
    calc (1 - D * D) * (1 - D * D)
        = 1 - D * D - D * D + D * D * (D * D) := by noncomm_ring
      _ = 1 - D * D - D * D + D * D := by rw [hD4]
      _ = 1 - D * D := by noncomm_ring
  · have hmul : (D * D + D) * (D * D - D) = 0 := by
      calc (D * D + D) * (D * D - D)
          = D * D * (D * D) - D * D * D + D * (D * D) - D * D := by noncomm_ring
        _ = D * D - D + D - D * D := by rw [hD4, hD, hD3l]
        _ = 0 := by noncomm_ring
    have hcalc : P_plus * P_minus = (1 / 4 : ℝ) • ((D * D + D) * (D * D - D)) := by
      dsimp only [P_plus, P_minus]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      norm_num
    rw [hcalc, hmul, smul_zero]
  · have hmul : (D * D + D) * (1 - D * D) = 0 := by
      calc (D * D + D) * (1 - D * D)
          = D * D - D * D * (D * D) + D - D * (D * D) := by noncomm_ring
        _ = D * D - D * D + D - D := by rw [hD4, hD3l]
        _ = 0 := by noncomm_ring
    dsimp only [P_plus, P_zero]
    rw [Matrix.smul_mul, hmul, smul_zero]
  · have hmul : (D * D - D) * (1 - D * D) = 0 := by
      calc (D * D - D) * (1 - D * D)
          = D * D - D * D * (D * D) - D + D * (D * D) := by noncomm_ring
        _ = D * D - D * D - D + D := by rw [hD4, hD3l]
        _ = 0 := by noncomm_ring
    dsimp only [P_minus, P_zero]
    rw [Matrix.smul_mul, hmul, smul_zero]
  · ext i j
    dsimp only [P_plus, P_minus, P_zero]
    simp [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply]
    ring
  · ext i j
    dsimp only [P_plus, P_minus]
    simp [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply]
    ring

theorem grade_two_shift_sq_zero {n : ℕ}
    (P_plus P_minus X : Matrix (Fin n) (Fin n) ℝ)
    (h_orth : P_minus * P_plus = 0) :
    (P_plus * X * P_minus) * (P_plus * X * P_minus) = 0 := by
  calc (P_plus * X * P_minus) * (P_plus * X * P_minus)
      = P_plus * X * (P_minus * P_plus) * X * P_minus := by noncomm_ring
    _ = P_plus * X * 0 * X * P_minus := by rw [h_orth]
    _ = 0 := by simp

/-! ### 5. Conjugate Symplectic Radical Pairing & Repulsive Inverse-Square Barrier -/

theorem symplectic_radical_conjugate_pairing {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (N : V →ₗ[ℝ] V)
    (hN2 : ∀ v : V, N (N v) = 0)
    (ival : ℝ) (hival : ival ≠ 0)
    (q p : V)
    (hq : N q = 0)
    (hp : N p = ival⁻¹ • q)
    (hω : ω q p = 1) :
    let u : V := ival • p
    N u = q ∧
    N (N p) = 0 ∧
    N (N u) = 0 ∧
    ω (N p) p = ival⁻¹ ∧
    ω (N u) u = ival ∧
    ω (N p) p * ω (N u) u = 1 := by
  intro u
  have hNu : N u = q := by
    dsimp only [u]
    rw [map_smul, hp, smul_smul, mul_inv_cancel₀ hival, one_smul]
  have hNNp : N (N p) = 0 := hN2 p
  have hNNu : N (N u) = 0 := by rw [hNu, hq]
  have hωp : ω (N p) p = ival⁻¹ := by
    rw [hp, map_smul, LinearMap.smul_apply, smul_eq_mul, hω, mul_one]
  have hωu : ω (N u) u = ival := by
    rw [hNu]
    dsimp only [u]
    rw [map_smul, smul_eq_mul, hω, mul_one]
  refine ⟨hNu, hNNp, hNNu, hωp, hωu, ?_⟩
  rw [hωp, hωu, inv_mul_cancel₀ hival]

theorem inverse_square_barrier_strict_pos (p y c : ℝ) (hc : 0 < c) (hy : y ≠ 0) :
    0 < (1 / 2 : ℝ) * p ^ 2 + c / y ^ 2 ∧
    c / y ^ 2 ≤ (1 / 2 : ℝ) * p ^ 2 + c / y ^ 2 := by
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  have hc_div : 0 < c / y ^ 2 := div_pos hc hy2
  have hp2 : 0 ≤ (1 / 2 : ℝ) * p ^ 2 := by positivity
  exact ⟨by linarith [hc_div, hp2], by linarith [hp2]⟩

theorem quad_mul_op_sq_ne_zero (y : ℝ) (hy : y ≠ 0) :
    ((1 / 2 : ℝ) * y ^ 2) ^ 2 ≠ 0 := by
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  have hpos : 0 < (1 / 2 : ℝ) * y ^ 2 := by linarith [hy2]
  exact pow_ne_zero 2 (ne_of_gt hpos)

end InfoGeometry.PureMath.GradedKillingRadicalPairing

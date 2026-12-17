/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Noncommutative Discrete `ℤ_M` Fourier Peirce Projectors

Over any field `K`, any associative `K`-algebra `[Ring A] [Algebra K A]`, any modulus
`M : ℕ` with `(M : K) ≠ 0`, a primitive `M`-th root of unity `hω : IsPrimitiveRoot ω M`,
and any finite-order operator `U : A` with `hU : U ^ M = 1`, define the discrete Fourier
Peirce family:

`fourierPeirceProj ω U j := (M : K)⁻¹ • ∑ k : Fin M, (ω ^ (k.val * j.val))⁻¹ • U ^ k.val`.

We prove unconditionally (without assuming commutativity of `A` or diagonalization):
1. **Eigenprojection Law**: `U * fourierPeirceProj ω U j = ω ^ j.val • fourierPeirceProj ω U j`
   and `U ^ r * fourierPeirceProj ω U j = ω ^ (r * j.val) • fourierPeirceProj ω U j`.
2. **Complete Orthogonal Peirce System**:
   - `fourierPeirceProj_idempotent` (`P_j ^ 2 = P_j`),
   - `fourierPeirceProj_orthogonal` (`i ≠ j → P_i * P_j = 0`),
   - `sum_fourierPeirceProj_eq_one` (`∑ j, P_j = 1`).
3. **Spectral & Peirce Block Decomposition**:
   - `spectral_decomposition_of_finite_order` (`U = ∑ j, ω ^ j.val • P_j`),
   - `peirce_block_sum_eq_self` (`∑ i, ∑ j, P_i * X * P_j = X`),
   - `comm_with_U_peirce_block_diagonal` (`U * X = X * U → i ≠ j → P_i * X * P_j = 0`).
-/

namespace InfoGeometry.OperatorAlgebra.DiscreteFourierPeirceProjectors

open scoped BigOperators

section FourierPeirce

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Discrete `ℤ_M` Fourier Peirce projector onto eigenspace `ω ^ j` of `U` (`U ^ M = 1`). -/
def fourierPeirceProj {M : ℕ} (ω : K) (U : A) (j : Fin M) : A :=
  ((M : K)⁻¹) • ∑ k : Fin M, (ω ^ (k.val * j.val))⁻¹ • U ^ k.val

private lemma pow_inv_mul_pow_ne_one {M : ℕ} {ω : K} (hω : IsPrimitiveRoot ω M)
    {a b : ℕ} (ha : a < M) (hb : b < M) (hab : a ≠ b) :
    (ω ^ a)⁻¹ * ω ^ b ≠ 1 := by
  have hM0 : M ≠ 0 := by omega
  have hω0 : ω ≠ 0 := hω.ne_zero hM0
  have ha0 : ω ^ a ≠ 0 := pow_ne_zero a hω0
  intro heq
  have hpow : ω ^ b = ω ^ a := by
    calc
      ω ^ b = ω ^ a * ((ω ^ a)⁻¹ * ω ^ b) := by
        rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
      _ = ω ^ a * 1 := by rw [heq]
      _ = ω ^ a := mul_one _
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hd0 : b - a ≠ 0 := by omega
    have hdM : b - a < M := lt_of_le_of_lt (Nat.sub_le b a) hb
    have h1 : ω ^ (b - a) = 1 := by
      apply mul_left_cancel₀ ha0
      rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, hpow]
    exact hω.pow_ne_one_of_pos_of_lt hd0 hdM h1
  · have hd0 : a - b ≠ 0 := by omega
    have hdM : a - b < M := lt_of_le_of_lt (Nat.sub_le a b) ha
    have h1 : ω ^ (a - b) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero b hω0)
      rw [← pow_add, Nat.add_sub_cancel' hgt.le, mul_one, hpow]
    exact hω.pow_ne_one_of_pos_of_lt hd0 hdM h1

private lemma geom_sum_root_eq_ite {M : ℕ} {ω : K} (hω : IsPrimitiveRoot ω M)
    {a b : ℕ} (ha : a < M) (hb : b < M) :
    ∑ k : Fin M, ((ω ^ a)⁻¹ * ω ^ b) ^ k.val = if a = b then (M : K) else 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  by_cases hab : a = b
  · subst hab
    have hM0 : M ≠ 0 := by omega
    have ha0 : ω ^ a ≠ 0 := pow_ne_zero a (hω.ne_zero hM0)
    simp [inv_mul_cancel₀ ha0]
  · simp only [hab, ↓reduceIte]
    set z : K := (ω ^ a)⁻¹ * ω ^ b
    have hzM : z ^ M = 1 := by
      dsimp [z]
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm a M, mul_comm b M, pow_mul, pow_mul,
        hω.pow_eq_one, one_pow, one_pow, inv_one, one_mul]
    have hz1 : z ≠ 1 := pow_inv_mul_pow_ne_one hω ha hb hab
    have hsub : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    apply mul_left_cancel₀ hsub
    rw [mul_zero, mul_neg_geom_sum, hzM, sub_self]

private lemma geom_sum_inv_root_eq_ite {M : ℕ} {ω : K} (hω : IsPrimitiveRoot ω M)
    {k : ℕ} (hk : k < M) :
    ∑ j : Fin M, (ω ^ k)⁻¹ ^ j.val = if k = 0 then (M : K) else 0 := by
  have h1 : ∀ j : Fin M, ((ω ^ k)⁻¹ ^ j.val : K) = ((ω ^ 0)⁻¹ * ω ^ k)⁻¹ ^ j.val := by
    intro j
    simp
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · simp only [hk0, ↓reduceIte]
    rw [Fin.sum_univ_eq_sum_range]
    set z : K := (ω ^ k)⁻¹
    have hzM : z ^ M = 1 := by
      dsimp [z]
      rw [inv_pow, ← pow_mul, mul_comm k M, pow_mul, hω.pow_eq_one, one_pow, inv_one]
    have hz1 : z ≠ 1 := by
      dsimp [z]
      intro h
      have hk_one : ω ^ k = 1 := inv_eq_one.mp h
      exact hω.pow_ne_one_of_pos_of_lt hk0 hk hk_one
    have hsub : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    apply mul_left_cancel₀ hsub
    rw [mul_zero, mul_neg_geom_sum, hzM, sub_self]

/-- **Eigenprojection Equation**: left multiplication by `U` scales `P_j` by `ω ^ j`. -/
theorem mul_fourierPeirceProj {M : ℕ} {ω : K} (hω : IsPrimitiveRoot ω M)
    {U : A} (hU : U ^ M = 1) (j : Fin M) :
    U * fourierPeirceProj ω U j = ω ^ j.val • fourierPeirceProj ω U j := by
  by_cases hM0 : M = 0
  · exact Fin.elim0 (hM0 ▸ j)
  have hω0 : ω ≠ 0 := hω.ne_zero hM0
  let f : ℕ → A := fun k => (ω ^ (k * j.val))⁻¹ • U ^ k
  have hfM : f M = f 0 := by
    dsimp [f]
    rw [pow_mul, hω.pow_eq_one, one_pow, inv_one, hU, zero_mul, pow_zero, inv_one, pow_zero]
  have hshift : ∑ k ∈ Finset.range M, f (k + 1) = ∑ k ∈ Finset.range M, f k := by
    apply add_right_cancel (b := f 0)
    calc
      (∑ k ∈ Finset.range M, f (k + 1)) + f 0
          = ∑ k ∈ Finset.range (M + 1), f k := (Finset.sum_range_succ' f M).symm
      _ = (∑ k ∈ Finset.range M, f k) + f M := Finset.sum_range_succ f M
      _ = (∑ k ∈ Finset.range M, f k) + f 0 := by rw [hfM]
  have hterm : ∀ k : ℕ, U * f k = ω ^ j.val • f (k + 1) := by
    intro k
    dsimp [f]
    rw [mul_smul_comm, smul_smul, ← pow_succ']
    have hcoeff : ω ^ j.val * (ω ^ ((k + 1) * j.val))⁻¹ = (ω ^ (k * j.val))⁻¹ := by
      have hj0 : ω ^ j.val ≠ 0 := pow_ne_zero j.val hω0
      have hkj0 : ω ^ (k * j.val) ≠ 0 := pow_ne_zero (k * j.val) hω0
      rw [add_mul, one_mul, pow_add]
      field_simp [hj0, hkj0]
    rw [hcoeff]
  unfold fourierPeirceProj
  rw [Fin.sum_univ_eq_sum_range f M]
  change U * ((M : K)⁻¹ • ∑ k ∈ Finset.range M, f k) =
    ω ^ j.val • ((M : K)⁻¹ • ∑ k ∈ Finset.range M, f k)
  rw [mul_smul_comm, Finset.mul_sum]
  simp_rw [hterm]
  rw [← Finset.smul_sum, hshift, smul_comm]

theorem pow_mul_fourierPeirceProj {M : ℕ} {ω : K} (hω : IsPrimitiveRoot ω M)
    {U : A} (hU : U ^ M = 1) (j : Fin M) (r : ℕ) :
    U ^ r * fourierPeirceProj ω U j = ω ^ (r * j.val) • fourierPeirceProj ω U j := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    calc
      U ^ (r + 1) * fourierPeirceProj ω U j
          = U * (U ^ r * fourierPeirceProj ω U j) := by rw [pow_succ', mul_assoc]
      _ = U * (ω ^ (r * j.val) • fourierPeirceProj ω U j) := by rw [ih]
      _ = ω ^ (r * j.val) • (U * fourierPeirceProj ω U j) := by rw [mul_smul_comm]
      _ = ω ^ (r * j.val) • (ω ^ j.val • fourierPeirceProj ω U j) := by
          rw [mul_fourierPeirceProj hω hU j]
      _ = ω ^ ((r + 1) * j.val) • fourierPeirceProj ω U j := by
          rw [smul_smul, ← pow_add, add_mul, one_mul]

/-- Combined idempotency and mutual orthogonality law:
`P_i * P_j = if i = j then P_j else 0`. -/
theorem fourierPeirceProj_mul_eq_ite {M : ℕ} (hM : (M : K) ≠ 0) {ω : K}
    (hω : IsPrimitiveRoot ω M) {U : A} (hU : U ^ M = 1) (i j : Fin M) :
    fourierPeirceProj ω U i * fourierPeirceProj ω U j =
      if i = j then fourierPeirceProj ω U j else 0 := by
  have hmul : fourierPeirceProj ω U i * fourierPeirceProj ω U j =
      ((M : K)⁻¹ * ∑ k : Fin M, ((ω ^ i.val)⁻¹ * ω ^ j.val) ^ k.val) •
        fourierPeirceProj ω U j := by
    conv_lhs => arg 1; unfold fourierPeirceProj
    rw [smul_mul_assoc, Finset.sum_mul]
    have hterm : ∀ k : Fin M,
        ((ω ^ (k.val * i.val))⁻¹ • U ^ k.val) * fourierPeirceProj ω U j =
          ((ω ^ i.val)⁻¹ * ω ^ j.val) ^ k.val • fourierPeirceProj ω U j := by
      intro k
      rw [smul_mul_assoc, pow_mul_fourierPeirceProj hω hU j k.val, smul_smul]
      congr 1
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm i.val k.val, mul_comm j.val k.val]
    rw [Finset.sum_congr rfl fun k _ => hterm k]
    rw [← Finset.sum_smul, smul_smul]
  rw [hmul, geom_sum_root_eq_ite hω i.isLt j.isLt]
  by_cases hij : i = j
  · subst hij
    simp [inv_mul_cancel₀ hM]
  · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [hij, hval]

theorem fourierPeirceProj_idempotent {M : ℕ} (hM : (M : K) ≠ 0) {ω : K}
    (hω : IsPrimitiveRoot ω M) {U : A} (hU : U ^ M = 1) (j : Fin M) :
    fourierPeirceProj ω U j * fourierPeirceProj ω U j = fourierPeirceProj ω U j := by
  rw [fourierPeirceProj_mul_eq_ite hM hω hU j j]
  simp

theorem fourierPeirceProj_orthogonal {M : ℕ} (hM : (M : K) ≠ 0) {ω : K}
    (hω : IsPrimitiveRoot ω M) {U : A} (hU : U ^ M = 1) {i j : Fin M} (hij : i ≠ j) :
    fourierPeirceProj ω U i * fourierPeirceProj ω U j = 0 := by
  rw [fourierPeirceProj_mul_eq_ite hM hω hU i j]
  simp [hij]

/-- **Completeness of the Fourier Peirce Lattice**: `∑ j : Fin M, P_j = 1`. -/
theorem sum_fourierPeirceProj_eq_one {M : ℕ} (hM : (M : K) ≠ 0) {ω : K}
    (hω : IsPrimitiveRoot ω M) (U : A) :
    ∑ j : Fin M, fourierPeirceProj ω U j = 1 := by
  have hM0 : M ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero] at hM
    exact hM rfl
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
  unfold fourierPeirceProj
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hinner : ∀ k : Fin M,
      (∑ j : Fin M, (ω ^ (k.val * j.val))⁻¹ • U ^ k.val) =
        (if k.val = 0 then (M : K) else 0) • U ^ k.val := by
    intro k
    rw [← Finset.sum_smul]
    congr 1
    have heq : ∀ j : Fin M, (ω ^ (k.val * j.val))⁻¹ = (ω ^ k.val)⁻¹ ^ j.val := by
      intro j
      rw [pow_mul, inv_pow]
    simp_rw [heq]
    exact geom_sum_inv_root_eq_ite hω k.isLt
  simp_rw [hinner]
  have hzero : (⟨0, hMpos⟩ : Fin M) ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ _
  rw [← Finset.add_sum_erase Finset.univ _ hzero]
  have hrest : ∑ k ∈ Finset.univ.erase (⟨0, hMpos⟩ : Fin M),
      (if k.val = 0 then (M : K) else 0) • U ^ k.val = 0 := by
    refine Finset.sum_eq_zero fun (k : Fin M) hk => ?_
    have hk0 : k ≠ ⟨0, hMpos⟩ := (Finset.mem_erase.mp hk).1
    have hkval : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
    simp [hkval]
  rw [hrest, add_zero]
  simp only [↓reduceIte, pow_zero, smul_smul, inv_mul_cancel₀ hM, one_smul]

/-- **Spectral Decomposition of Any Finite-Order Noncommutative Operator**:
`U = ∑ j : Fin M, ω ^ j • P_j`. -/
theorem spectral_decomposition_of_finite_order {M : ℕ} (hM : (M : K) ≠ 0) {ω : K}
    (hω : IsPrimitiveRoot ω M) {U : A} (hU : U ^ M = 1) :
    U = ∑ j : Fin M, ω ^ j.val • fourierPeirceProj ω U j := by
  calc
    U = U * 1 := (mul_one U).symm
    _ = U * ∑ j : Fin M, fourierPeirceProj ω U j := by rw [sum_fourierPeirceProj_eq_one hM hω U]
    _ = ∑ j : Fin M, U * fourierPeirceProj ω U j := Finset.mul_sum _ _ _
    _ = ∑ j : Fin M, ω ^ j.val • fourierPeirceProj ω U j := by
        refine Finset.sum_congr rfl fun j _ => mul_fourierPeirceProj hω hU j

/-- **Complete Two-Sided Peirce Block Decomposition**:
every `X : A` decomposes as `∑ i, ∑ j, P_i * X * P_j`. -/
theorem peirce_block_sum_eq_self {M : ℕ} (hM : (M : K) ≠ 0) {ω : K}
    (hω : IsPrimitiveRoot ω M) (U X : A) :
    ∑ i : Fin M, ∑ j : Fin M, fourierPeirceProj ω U i * X * fourierPeirceProj ω U j = X := by
  have h1 : ∀ i : Fin M,
      (∑ j : Fin M, fourierPeirceProj ω U i * X * fourierPeirceProj ω U j) =
        fourierPeirceProj ω U i * X := by
    intro i
    rw [← Finset.mul_sum, sum_fourierPeirceProj_eq_one hM hω U, mul_one]
  simp_rw [h1, ← Finset.sum_mul, sum_fourierPeirceProj_eq_one hM hω U, one_mul]

/-- Any operator `X` commuting with `U` is strictly block-diagonal in the Fourier Peirce lattice:
`P_i * X * P_j = 0` for `i ≠ j`. -/
theorem comm_with_U_peirce_block_diagonal {M : ℕ} (hM : (M : K) ≠ 0) {ω : K}
    (hω : IsPrimitiveRoot ω M) {U X : A} (hU : U ^ M = 1) (hcomm : U * X = X * U)
    {i j : Fin M} (hij : i ≠ j) :
    fourierPeirceProj ω U i * X * fourierPeirceProj ω U j = 0 := by
  have hXPi : ∀ k : ℕ, U ^ k * X = X * U ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        U ^ (k + 1) * X = U * (U ^ k * X) := by rw [pow_succ', mul_assoc]
        _ = U * (X * U ^ k) := by rw [ih]
        _ = (U * X) * U ^ k := by rw [mul_assoc]
        _ = (X * U) * U ^ k := by rw [hcomm]
        _ = X * U ^ (k + 1) := by rw [mul_assoc, ← pow_succ']
  have hcommP : fourierPeirceProj ω U i * X = X * fourierPeirceProj ω U i := by
    unfold fourierPeirceProj
    rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, hXPi k.val]
  rw [hcommP, mul_assoc, fourierPeirceProj_orthogonal hM hω hU hij, mul_zero]

end FourierPeirce

end InfoGeometry.OperatorAlgebra.DiscreteFourierPeirceProjectors

end

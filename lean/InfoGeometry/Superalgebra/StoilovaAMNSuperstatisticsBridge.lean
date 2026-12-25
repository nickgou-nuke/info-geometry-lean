/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.Algebra.SupergradedBracket
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NoncommRing

/-!
This file proves finite associative-ring identities for the concrete matrix units
and Peirce corners appearing in the paper. It does not formalize the full
classification of basic classical Lie superalgebras, the supertrace-zero
subalgebra, or the claim that every candidate GQS is physically realizable.

1. For `aPlus i = e_{i+1, 0}` and `aMinus j = e_{0, j+1}` in
   `Matrix (Fin (N + 1)) (Fin (N + 1)) R` (with `N` the number of odd
   coordinates), it proves the displayed Eq. (1.2) anticommutator and
   Jacobson triple identities, using the explicit parity inputs of
   `InfoGeometry.Algebra.SupergradedBracket`: odd--odd for the inner bracket
   and even--odd for the outer bracket. These are identities in the
   associative matrix ring; this file does not instantiate a full
   `LieSuperalgebra` structure or prove generation of `sl(1|N)`. For the
   `A(m|n) = sl(m+1|n+1)` block convention it also proves Eq. (3.4) in the
   same finite matrix carrier, with a zero-based root-pair parity that is even
   on the first `m` pairs and odd on the remaining `n+1`. The generic Boolean
   parity lemmas are likewise only associative-matrix calculations.
2. For any `F : TripotentFrame A`, it proves products of the two `gradeP1`
   Peirce wings and their `gradeM1` counterparts, then derives the corresponding
   parity-controlled superbracket closure and vanishing statements. These are
   algebraic corner identities; the Boolean parity inputs are not an assignment
   of parities to all paper root vectors. In the paper's grading convention,
   the matrix witness uses `-F.J`: the owner names the same corners `gradeP1`
   and `gradeP2` as the positive `ad F.J` grades, whereas the paper's Eq. (3.7)
   example calls them `G₋₁` and `G₋₂`.
3. `peirceRank1TripotentFrame` is a finite matrix witness with `P₀ = e_{ii}`.
   The additional basis lemmas identify all four matrix-unit families in its
   two `gradeP1` and two `gradeM1` wings. For `k < i < p`, they prove the
   same-side and opposite-side quadratic bracket vanishings and the nonzero
   bracket `e_{k i}` with `e_{i p}` equals `e_{k p}` in `gradeP2`. This proves
   the stated finite matrix-unit correspondences, not equality of the full
   Lie-superalgebra subspaces or a classification theorem.
4. The final section rewrites the existing `TripotentFrame.superPoincareTrans`
   multiplication in these wings. Its product statements are finite algebraic
   identities, conditional on their displayed scalar hypotheses; no topology,
   Bruhat cell, or Lie-group structure is constructed here.
-/

open Matrix
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Algebra.SupergradedBracket

namespace InfoGeometry.Superalgebra.StoilovaAMNSuperstatisticsBridge

section ASuperstatistics

variable {R : Type*} [Ring R] {N : ℕ}

/-- Eq. (1.2) creation matrix unit `a⁺_i = e_{i+1, 0}` for the `1|N` indexing. -/
def aPlus (i : Fin N) : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.single i.succ (0 : Fin (N + 1)) 1

/-- Eq. (1.2) annihilation matrix unit `a⁻_j = e_{0, j+1}` for the `1|N` indexing. -/
def aMinus (j : Fin N) : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.single (0 : Fin (N + 1)) j.succ 1

private lemma single_mul_single_eq {α : Type*} [Fintype α] [DecidableEq α]
    (a b c d : α) :
    (Matrix.single a b (1 : R)) * (Matrix.single c d (1 : R)) =
      if b = c then Matrix.single a d (1 : R) else 0 := by
  by_cases hbc : b = c
  · subst c
    simp [Matrix.single_mul_single_same]
  · rw [Matrix.single_mul_single_of_ne (1 : R) a b c hbc (1 : R)]
    simp [hbc]

theorem aPlus_mul_aPlus (i j : Fin N) :
    (aPlus i : Matrix (Fin (N + 1)) (Fin (N + 1)) R) * aPlus j = 0 := by
  unfold aPlus
  rw [single_mul_single_eq]
  simp [(Fin.succ_ne_zero j).symm]

theorem aMinus_mul_aMinus (i j : Fin N) :
    (aMinus i : Matrix (Fin (N + 1)) (Fin (N + 1)) R) * aMinus j = 0 := by
  unfold aMinus
  rw [single_mul_single_eq]
  simp [Fin.succ_ne_zero i]

/-- **Eq. (1.2) Quadratic Vanishing**: `{a⁺_i, a⁺_j} = 0` and `{a⁻_i, a⁻_j} = 0`. -/
theorem aPlus_anticomm (i j : Fin N) :
    superBracket true true (aPlus i : Matrix (Fin (N + 1)) (Fin (N + 1)) R) (aPlus j) = 0 := by
  rw [superBracket_odd_odd]
  unfold anticommutator
  rw [aPlus_mul_aPlus, aPlus_mul_aPlus, add_zero]

theorem aMinus_anticomm (i j : Fin N) :
    superBracket true true (aMinus i : Matrix (Fin (N + 1)) (Fin (N + 1)) R) (aMinus j) = 0 := by
  rw [superBracket_odd_odd]
  unfold anticommutator
  rw [aMinus_mul_aMinus, aMinus_mul_aMinus, add_zero]

/-- **Eq. (1.2) Jacobson Triple Relation (`+`)**:
`[{a⁺_i, a⁻_j}, a⁺_k] = δ_{jk} a⁺_i - δ_{ij} a⁺_k`. -/
theorem aSuper_jacobson_plus (i j k : Fin N) :
    superBracket false true
      (superBracket true true (aPlus i : Matrix (Fin (N + 1)) (Fin (N + 1)) R) (aMinus j))
      (aPlus k) =
      (if j = k then aPlus i else 0) - (if i = j then aPlus k else 0) := by
  rw [superBracket_even_left, superBracket_odd_odd]
  unfold InfoGeometry.Algebra.SupergradedBracket.commutator
    InfoGeometry.Algebra.SupergradedBracket.anticommutator aPlus aMinus
  simp only [add_mul, mul_add, single_mul_single_eq, ↓reduceIte, ite_mul, mul_ite,
    zero_mul, mul_zero]
  simp only [(Fin.succ_ne_zero i).symm, (Fin.succ_ne_zero k).symm, ↓reduceIte, zero_add]
  by_cases hij : i = j <;> by_cases hjk : j = k
  · subst hij; subst hjk; simp
  · subst hij; simp [hjk]
  · subst hjk; simp [hij, Ne.symm hij]
  · simp [hij, hjk, Ne.symm hij]

/-- **Eq. (1.2) Jacobson Triple Relation (`-`)**:
`[{a⁺_i, a⁻_j}, a⁻_k] = -δ_{ik} a⁻_j + δ_{ij} a⁻_k`. -/
theorem aSuper_jacobson_minus (i j k : Fin N) :
    superBracket false true
      (superBracket true true (aPlus i : Matrix (Fin (N + 1)) (Fin (N + 1)) R) (aMinus j))
      (aMinus k) =
      -(if i = k then aMinus j else 0) + (if i = j then aMinus k else 0) := by
  rw [superBracket_even_left, superBracket_odd_odd]
  unfold InfoGeometry.Algebra.SupergradedBracket.commutator
    InfoGeometry.Algebra.SupergradedBracket.anticommutator aPlus aMinus
  simp only [add_mul, mul_add, single_mul_single_eq, ↓reduceIte, ite_mul, mul_ite,
    zero_mul, mul_zero]
  simp only [Fin.succ_ne_zero, ↓reduceIte, zero_add]
  by_cases hij : i = j <;> by_cases hik : i = k
  · subst hij; subst hik; simp
  · subst hij; simp [hik, Ne.symm hik, sub_eq_add_neg, add_comm]
  · subst hik; simp [hij, Ne.symm hij, sub_eq_add_neg]
  · simp [hij, hik, Ne.symm hij, Ne.symm hik]

/-- Parity of the `j`th creation/annihilation pair in the `A(m|n)` block
matrix realization: the first `m` pairs are even and the remaining `n + 1`
pairs are odd. Here `j` is a zero-based `Fin (m + n + 1)` index. -/
def aMNParity (m : ℕ) (j : Fin N) : Bool := decide (m ≤ j.val)

private lemma aPlus_mul_aMinus_matrixUnit (i j : Fin N) :
    (aPlus i : Matrix (Fin (N + 1)) (Fin (N + 1)) R) * aMinus j =
      Matrix.single i.succ j.succ 1 := by
  unfold aPlus aMinus
  rw [single_mul_single_eq]
  simp

private lemma aMinus_mul_aPlus_matrixUnit (i j : Fin N) :
    (aMinus j : Matrix (Fin (N + 1)) (Fin (N + 1)) R) * aPlus i =
      if j = i then Matrix.single 0 0 1 else 0 := by
  unfold aPlus aMinus
  rw [single_mul_single_eq]
  simp

private lemma matrixUnit_ij_mul_aPlus (i j k : Fin N) :
    Matrix.single i.succ j.succ (1 : R) *
        (aPlus k : Matrix (Fin (N + 1)) (Fin (N + 1)) R) =
      if j = k then aPlus i else 0 := by
  unfold aPlus
  rw [single_mul_single_eq]
  simp

private lemma aPlus_mul_matrixUnit_ij (i j k : Fin N) :
    (aPlus k : Matrix (Fin (N + 1)) (Fin (N + 1)) R) *
        Matrix.single i.succ j.succ (1 : R) = 0 := by
  unfold aPlus
  rw [single_mul_single_eq]
  have hne : (0 : Fin (N + 1)) ≠ i.succ := Ne.symm (Fin.succ_ne_zero i)
  simp [hne]

private lemma matrixUnit_ij_mul_aMinus (i j k : Fin N) :
    Matrix.single i.succ j.succ (1 : R) *
        (aMinus k : Matrix (Fin (N + 1)) (Fin (N + 1)) R) = 0 := by
  unfold aMinus
  rw [single_mul_single_eq]
  simp [Fin.succ_ne_zero]

private lemma aMinus_mul_matrixUnit_ij (i j k : Fin N) :
    (aMinus k : Matrix (Fin (N + 1)) (Fin (N + 1)) R) *
        Matrix.single i.succ j.succ (1 : R) =
      if k = i then aMinus j else 0 := by
  unfold aMinus
  rw [single_mul_single_eq]
  simp

private lemma matrixUnit_00_mul_aPlus (k : Fin N) :
    Matrix.single (0 : Fin (N + 1)) 0 (1 : R) *
        (aPlus k : Matrix (Fin (N + 1)) (Fin (N + 1)) R) = 0 := by
  unfold aPlus
  rw [single_mul_single_eq]
  simp [eq_comm, Fin.succ_ne_zero]

private lemma aPlus_mul_matrixUnit_00 (k : Fin N) :
    (aPlus k : Matrix (Fin (N + 1)) (Fin (N + 1)) R) *
        Matrix.single (0 : Fin (N + 1)) 0 1 = aPlus k := by
  unfold aPlus
  rw [single_mul_single_eq]
  simp

private lemma matrixUnit_00_mul_aMinus (k : Fin N) :
    Matrix.single (0 : Fin (N + 1)) 0 (1 : R) *
        (aMinus k : Matrix (Fin (N + 1)) (Fin (N + 1)) R) = aMinus k := by
  unfold aMinus
  rw [single_mul_single_eq]
  simp

private lemma aMinus_mul_matrixUnit_00 (k : Fin N) :
    (aMinus k : Matrix (Fin (N + 1)) (Fin (N + 1)) R) *
        Matrix.single (0 : Fin (N + 1)) 0 1 = 0 := by
  unfold aMinus
  rw [single_mul_single_eq]
  simp [Fin.succ_ne_zero]

private lemma root_inner_superBracket (parity : Fin N → Bool) (i j : Fin N) :
    superBracket (parity i) (parity j)
      (aPlus i : Matrix (Fin (N + 1)) (Fin (N + 1)) R) (aMinus j) =
      Matrix.single i.succ j.succ 1 +
        (if i = j then
          if parity i then Matrix.single 0 0 1 else -Matrix.single 0 0 1
         else 0) := by
  by_cases hij : i = j
  · subst j
    cases parity i <;>
      simp [superBracket, InfoGeometry.Algebra.SupergradedBracket.commutator,
        anticommutator,
        aPlus_mul_aMinus_matrixUnit, aMinus_mul_aPlus_matrixUnit,
        sub_eq_add_neg]
  · cases parity i <;> cases parity j <;>
      simp [superBracket, InfoGeometry.Algebra.SupergradedBracket.commutator,
        anticommutator,
        aPlus_mul_aMinus_matrixUnit, aMinus_mul_aPlus_matrixUnit,
        hij, eq_comm, sub_eq_add_neg]

private lemma root_outer_superBracket_aPlus (px py : Bool) (i j k : Fin N) :
    superBracket px py (Matrix.single i.succ j.succ (1 : R))
      (aPlus k : Matrix (Fin (N + 1)) (Fin (N + 1)) R) =
      if j = k then aPlus i else 0 := by
  by_cases hodd : px && py
  · unfold superBracket
    rw [ite_eq_left hodd]
    unfold InfoGeometry.Algebra.SupergradedBracket.anticommutator
    rw [matrixUnit_ij_mul_aPlus, aPlus_mul_matrixUnit_ij]
    simp
  · unfold superBracket
    rw [ite_eq_right hodd]
    unfold InfoGeometry.Algebra.SupergradedBracket.commutator
    rw [matrixUnit_ij_mul_aPlus, aPlus_mul_matrixUnit_ij]
    simp

private lemma root_outer_superBracket_aMinus (px py : Bool) (i j k : Fin N) :
    superBracket px py (Matrix.single i.succ j.succ (1 : R))
      (aMinus k : Matrix (Fin (N + 1)) (Fin (N + 1)) R) =
      if i = k then if px && py then aMinus j else -aMinus j else 0 := by
  by_cases hodd : px && py
  · unfold superBracket
    rw [ite_eq_left hodd]
    unfold InfoGeometry.Algebra.SupergradedBracket.anticommutator
    rw [matrixUnit_ij_mul_aMinus, aMinus_mul_matrixUnit_ij]
    by_cases hik : i = k
    · subst k
      simp [hodd]
    · have hki : k ≠ i := fun h => hik h.symm
      simp [hik, hki]
  · unfold superBracket
    rw [ite_eq_right hodd]
    unfold InfoGeometry.Algebra.SupergradedBracket.commutator
    rw [matrixUnit_ij_mul_aMinus, aMinus_mul_matrixUnit_ij]
    by_cases hik : i = k
    · subst k
      simp [hodd]
    · have hki : k ≠ i := fun h => hik h.symm
      simp [hik, hki]

private lemma root_diagonal_commutator_aPlus (p : Bool) (i k : Fin N) :
    InfoGeometry.Algebra.SupergradedBracket.commutator
        (Matrix.single i.succ i.succ (1 : R) +
          (if p then Matrix.single (0 : Fin (N + 1)) 0 1
           else -Matrix.single 0 0 1))
        (aPlus k : Matrix (Fin (N + 1)) (Fin (N + 1)) R) =
      (if p then -aPlus k else aPlus k) +
        (if i = k then aPlus i else 0) := by
  cases p
  · simp [Bool.false_eq_true]
    rw [← sub_eq_add_neg]
    change
      (Matrix.single i.succ i.succ (1 : R) - Matrix.single (0 : Fin (N + 1)) 0 1) *
          (aPlus k : Matrix (Fin (N + 1)) (Fin (N + 1)) R) -
        (aPlus k : Matrix (Fin (N + 1)) (Fin (N + 1)) R) *
          (Matrix.single i.succ i.succ (1 : R) - Matrix.single 0 0 1) =
        aPlus k + (if i = k then aPlus i else 0)
    rw [sub_mul, mul_sub, matrixUnit_ij_mul_aPlus, matrixUnit_00_mul_aPlus,
      aPlus_mul_matrixUnit_ij, aPlus_mul_matrixUnit_00]
    noncomm_ring
  · change
      (Matrix.single i.succ i.succ (1 : R) + Matrix.single (0 : Fin (N + 1)) 0 1) *
          (aPlus k : Matrix (Fin (N + 1)) (Fin (N + 1)) R) -
        (aPlus k : Matrix (Fin (N + 1)) (Fin (N + 1)) R) *
          (Matrix.single i.succ i.succ (1 : R) + Matrix.single 0 0 1) =
        -aPlus k + (if i = k then aPlus i else 0)
    rw [add_mul, mul_add, matrixUnit_ij_mul_aPlus, matrixUnit_00_mul_aPlus,
      aPlus_mul_matrixUnit_ij, aPlus_mul_matrixUnit_00]
    noncomm_ring

private lemma root_diagonal_commutator_aMinus (p : Bool) (i k : Fin N) :
    InfoGeometry.Algebra.SupergradedBracket.commutator
        (Matrix.single i.succ i.succ (1 : R) +
          (if p then Matrix.single (0 : Fin (N + 1)) 0 1
           else -Matrix.single 0 0 1))
        (aMinus k : Matrix (Fin (N + 1)) (Fin (N + 1)) R) =
      (if p then aMinus k else -aMinus k) +
        (if i = k then -aMinus i else 0) := by
  cases p
  · simp [Bool.false_eq_true]
    rw [← sub_eq_add_neg]
    change
      (Matrix.single i.succ i.succ (1 : R) - Matrix.single (0 : Fin (N + 1)) 0 1) *
          (aMinus k : Matrix (Fin (N + 1)) (Fin (N + 1)) R) -
        (aMinus k : Matrix (Fin (N + 1)) (Fin (N + 1)) R) *
          (Matrix.single i.succ i.succ (1 : R) - Matrix.single 0 0 1) =
        -aMinus k + (if i = k then -aMinus i else 0)
    rw [sub_mul, mul_sub, matrixUnit_ij_mul_aMinus, matrixUnit_00_mul_aMinus,
      aMinus_mul_matrixUnit_ij, aMinus_mul_matrixUnit_00]
    by_cases hik : i = k
    · subst k
      simp
      noncomm_ring
    · have hki : k ≠ i := fun h => hik h.symm
      simp [hik, hki]
  · change
      (Matrix.single i.succ i.succ (1 : R) + Matrix.single (0 : Fin (N + 1)) 0 1) *
          (aMinus k : Matrix (Fin (N + 1)) (Fin (N + 1)) R) -
        (aMinus k : Matrix (Fin (N + 1)) (Fin (N + 1)) R) *
          (Matrix.single i.succ i.succ (1 : R) + Matrix.single 0 0 1) =
        aMinus k + (if i = k then -aMinus i else 0)
    rw [add_mul, mul_add, matrixUnit_ij_mul_aMinus, matrixUnit_00_mul_aMinus,
      aMinus_mul_matrixUnit_ij, aMinus_mul_matrixUnit_00]
    by_cases hik : i = k
    · subst k
      simp
    · have hki : k ≠ i := fun h => hik h.symm
      simp [hik, hki]

/-- Matrix-unit form of the positive Eq. (3.4) triple relation, with an
arbitrary parity function on the root pairs. The outer parity is the sum
modulo two of the inner pair parities. -/
theorem root_jacobson_plus (parity : Fin N → Bool) (i j k : Fin N) :
    superBracket (Bool.xor (parity i) (parity j)) (parity k)
      (superBracket (parity i) (parity j)
        (aPlus i : Matrix (Fin (N + 1)) (Fin (N + 1)) R) (aMinus j))
      (aPlus k) =
      (if i = j then if parity i then -aPlus k else aPlus k else 0) +
      (if j = k then aPlus i else 0) := by
  rw [root_inner_superBracket]
  by_cases hij : i = j
  · subst j
    simp [superBracket_even_left]
    exact root_diagonal_commutator_aPlus (R := R) (N := N) (parity i) i k
  · rw [ite_eq_right hij]
    simp only [add_zero]
    rw [root_outer_superBracket_aPlus (R := R) (N := N)]
    simp [hij]

/-- Matrix-unit form of the negative Eq. (3.4) triple relation, with an
arbitrary parity function on the root pairs. The second sign is the parity
of the inner bracket multiplied by the parity of the final root vector. -/
theorem root_jacobson_minus (parity : Fin N → Bool) (i j k : Fin N) :
    superBracket (Bool.xor (parity i) (parity j)) (parity k)
      (superBracket (parity i) (parity j)
        (aPlus i : Matrix (Fin (N + 1)) (Fin (N + 1)) R) (aMinus j))
      (aMinus k) =
      (if i = j then if parity i then aMinus k else -aMinus k else 0) +
      (if i = k then
        if Bool.xor (parity i) (parity j) && parity k
        then aMinus j else -aMinus j
       else 0) := by
  rw [root_inner_superBracket]
  by_cases hij : i = j
  · subst j
    simp [superBracket_even_left]
    exact root_diagonal_commutator_aMinus (R := R) (N := N) (parity i) i k
  · rw [ite_eq_right hij]
    simp only [add_zero]
    rw [root_outer_superBracket_aMinus (R := R) (N := N)]
    simp [hij]

/-- **Stoilova--Van der Jeugt Eq. (3.4), positive triple.** For the `A(m|n)`
matrix realization, the root-pair parity is zero on the first `m` pairs and
one on the remaining `n + 1`. -/
theorem aMN_jacobson_plus (m n : ℕ) (i j k : Fin (m + n + 1)) :
    superBracket (Bool.xor (aMNParity m i) (aMNParity m j)) (aMNParity m k)
      (superBracket (aMNParity m i) (aMNParity m j)
        (aPlus i : Matrix (Fin ((m + n + 1) + 1))
          (Fin ((m + n + 1) + 1)) R) (aMinus j))
      (aPlus k) =
      (if i = j then if aMNParity m i then -aPlus k else aPlus k else 0) +
      (if j = k then aPlus i else 0) := by
  exact root_jacobson_plus (aMNParity m) i j k

/-- **Stoilova--Van der Jeugt Eq. (3.4), negative triple.** The second
coefficient records `(-1)^((p_i xor p_j) p_k)`, where `p_r` is the parity
of the `r`th root pair. -/
theorem aMN_jacobson_minus (m n : ℕ) (i j k : Fin (m + n + 1)) :
    superBracket (Bool.xor (aMNParity m i) (aMNParity m j)) (aMNParity m k)
      (superBracket (aMNParity m i) (aMNParity m j)
        (aPlus i : Matrix (Fin ((m + n + 1) + 1))
          (Fin ((m + n + 1) + 1)) R) (aMinus j))
      (aMinus k) =
      (if i = j then if aMNParity m i then aMinus k else -aMinus k else 0) +
      (if i = k then
        if Bool.xor (aMNParity m i) (aMNParity m j) && aMNParity m k
        then aMinus j else -aMinus j
       else 0) := by
  exact root_jacobson_minus (aMNParity m) i j k

/-- **Transposed convention check**:
For the alternative assignment `b⁺_j = e_{0, j+1}` (`aMinus j`) and
`b⁻_k = e_{k+1, 0}` (`aPlus k`), the exact bracket is
`[{b⁺_j, b⁻_k}, b⁻_l] = δ_{jl} b⁻_k - δ_{jk} b⁻_l`. This is the negative of
the Eq. (1.2)-shaped minus relation after transposing the creation and
annihilation roles; it is a convention check, not a second sign claimed for
the paper's fixed convention. -/
theorem transposed_jacobson_minus (j k l : Fin N) :
    superBracket false true
      (superBracket true true (aMinus j : Matrix (Fin (N + 1)) (Fin (N + 1)) R) (aPlus k))
      (aPlus l) =
      (if j = l then aPlus k else 0) - (if j = k then aPlus l else 0) := by
  calc
    superBracket false true (superBracket true true (aMinus j) (aPlus k)) (aPlus l) =
        superBracket false true (superBracket true true (aPlus k) (aMinus j)) (aPlus l) := by
      rw [superBracket_even_left, superBracket_odd_odd, superBracket_odd_odd]
      exact congrArg
        (fun x : Matrix (Fin (N + 1)) (Fin (N + 1)) R =>
          InfoGeometry.Algebra.SupergradedBracket.commutator x (aPlus l))
        (add_comm _ _)
    _ = (if j = l then aPlus k else 0) - (if k = j then aPlus l else 0) :=
      aSuper_jacobson_plus k j l
    _ = (if j = l then aPlus k else 0) - (if j = k then aPlus l else 0) := by
      simp only [eq_comm (a := k) (b := j)]

end ASuperstatistics

section TripotentStep2PeirceWings

variable {A : Type*} [Ring A] (F : TripotentFrame A)

/-- Left `+1` Peirce wing (`P₊ X P₀`), corresponding to the first half of the
page-7 Step 2 generator list (the paper uses one-based `k ≤ i`). -/
def wingPlusLeft (X : A) : A := F.Pp * X * F.P0

/-- Right `+1` Peirce wing (`P₀ X P₋`), corresponding to the second half of
the page-7 Step 2 generator list. -/
def wingPlusRight (X : A) : A := F.P0 * X * F.Pm

/-- Left `-1` Peirce wing (`P₀ X P₊`), dual to the first half of the page-7
Step 2 generator list. -/
def wingMinusLeft (X : A) : A := F.P0 * X * F.Pp

/-- Right `-1` Peirce wing (`P₋ X P₀`), dual to the second half of the page-7
Step 2 generator list. -/
def wingMinusRight (X : A) : A := F.Pm * X * F.P0

theorem wingPlusLeft_mul_self (X Y : A) :
    wingPlusLeft F X * wingPlusLeft F Y = 0 := by
  unfold wingPlusLeft
  calc F.Pp * X * F.P0 * (F.Pp * Y * F.P0)
      = F.Pp * X * (F.P0 * F.Pp) * Y * F.P0 := by noncomm_ring
    _ = 0 := by rw [F.P0_Pp]; noncomm_ring

theorem wingPlusRight_mul_self (X Y : A) :
    wingPlusRight F X * wingPlusRight F Y = 0 := by
  unfold wingPlusRight
  calc F.P0 * X * F.Pm * (F.P0 * Y * F.Pm)
      = F.P0 * X * (F.Pm * F.P0) * Y * F.Pm := by noncomm_ring
    _ = 0 := by rw [F.Pm_P0]; noncomm_ring

theorem wingMinusLeft_mul_self (X Y : A) :
    wingMinusLeft F X * wingMinusLeft F Y = 0 := by
  unfold wingMinusLeft
  calc F.P0 * X * F.Pp * (F.P0 * Y * F.Pp)
      = F.P0 * X * (F.Pp * F.P0) * Y * F.Pp := by noncomm_ring
    _ = 0 := by rw [F.Pp_P0]; noncomm_ring

theorem wingMinusRight_mul_self (X Y : A) :
    wingMinusRight F X * wingMinusRight F Y = 0 := by
  unfold wingMinusRight
  calc F.Pm * X * F.P0 * (F.Pm * Y * F.P0)
      = F.Pm * X * (F.P0 * F.Pm) * Y * F.P0 := by noncomm_ring
    _ = 0 := by rw [F.P0_Pm]; noncomm_ring

/-- Cross-wing closure into the paper's `G₋₂` corner in the page-7 length-5
example:
The owner calls the source/target corners `gradeP1` and `gradeP2`; for this
matrix realization the paper's degrees are the `ad (-J)` degrees. -/
theorem wingPlusLeft_mul_wingPlusRight (X Y : A) :
    wingPlusLeft F X * wingPlusRight F Y = F.gradeP2 (X * F.P0 * Y) := by
  unfold wingPlusLeft wingPlusRight TripotentFrame.gradeP2
  calc F.Pp * X * F.P0 * (F.P0 * Y * F.Pm)
      = F.Pp * (X * (F.P0 * F.P0) * Y) * F.Pm := by noncomm_ring
    _ = F.Pp * (X * F.P0 * Y) * F.Pm := by rw [F.P0_idem]

theorem wingPlusRight_mul_wingPlusLeft (X Y : A) :
    wingPlusRight F X * wingPlusLeft F Y = 0 := by
  unfold wingPlusRight wingPlusLeft
  calc F.P0 * X * F.Pm * (F.Pp * Y * F.P0)
      = F.P0 * X * (F.Pm * F.Pp) * Y * F.P0 := by noncomm_ring
    _ = 0 := by rw [F.hmp]; noncomm_ring

/-- Opposite-side vanishing from the page-7 length-5 example, with the paper's
one-based indices satisfying `k ≤ i < l`:
Products between opposite-side `+1` and `-1` Peirce wings vanish identically in both orders. -/
theorem wingPlusLeft_mul_wingMinusRight (X Y : A) :
    wingPlusLeft F X * wingMinusRight F Y = 0 := by
  unfold wingPlusLeft wingMinusRight
  calc F.Pp * X * F.P0 * (F.Pm * Y * F.P0)
      = F.Pp * X * (F.P0 * F.Pm) * Y * F.P0 := by noncomm_ring
    _ = 0 := by rw [F.P0_Pm]; noncomm_ring

theorem wingMinusRight_mul_wingPlusLeft (X Y : A) :
    wingMinusRight F X * wingPlusLeft F Y = 0 := by
  unfold wingMinusRight wingPlusLeft
  calc F.Pm * X * F.P0 * (F.Pp * Y * F.P0)
      = F.Pm * X * (F.P0 * F.Pp) * Y * F.P0 := by noncomm_ring
    _ = 0 := by rw [F.P0_Pp]; noncomm_ring

theorem wingPlusRight_mul_wingMinusLeft (X Y : A) :
    wingPlusRight F X * wingMinusLeft F Y = 0 := by
  unfold wingPlusRight wingMinusLeft
  calc F.P0 * X * F.Pm * (F.P0 * Y * F.Pp)
      = F.P0 * X * (F.Pm * F.P0) * Y * F.Pp := by noncomm_ring
    _ = 0 := by rw [F.Pm_P0]; noncomm_ring

theorem wingMinusLeft_mul_wingPlusRight (X Y : A) :
    wingMinusLeft F X * wingPlusRight F Y = 0 := by
  unfold wingMinusLeft wingPlusRight
  calc F.P0 * X * F.Pp * (F.P0 * Y * F.Pm)
      = F.P0 * X * (F.Pp * F.P0) * Y * F.Pm := by noncomm_ring
    _ = 0 := by rw [F.Pp_P0]; noncomm_ring

private lemma superBracket_eq_of_mul_eq_rev_zero (px py : Bool) (x y z : A)
    (hxy : x * y = z) (hyx : y * x = 0) :
    superBracket px py x y = z := by
  cases px <;> cases py <;>
    simp [superBracket, anticommutator,
      InfoGeometry.Algebra.SupergradedBracket.commutator, hxy, hyx]

private lemma superBracket_zero_of_products_zero (px py : Bool) (x y : A)
    (hxy : x * y = 0) (hyx : y * x = 0) :
    superBracket px py x y = 0 := by
  exact superBracket_eq_of_mul_eq_rev_zero px py x y 0 hxy hyx

/-- Cross-wing closure holds for the parity-controlled superbracket as well as
for multiplication: the reverse product vanishes, so every parity choice gives
the same `gradeP2` corner. -/
theorem wingPlusLeft_superBracket_wingPlusRight (px py : Bool) (X Y : A) :
    superBracket px py (wingPlusLeft F X) (wingPlusRight F Y) =
      F.gradeP2 (X * F.P0 * Y) := by
  exact superBracket_eq_of_mul_eq_rev_zero px py _ _ _
    (wingPlusLeft_mul_wingPlusRight F X Y)
    (wingPlusRight_mul_wingPlusLeft F Y X)

/-- Same-left-wing superbrackets vanish for either parity assignment. -/
theorem wingPlusLeft_superBracket_self_zero (px py : Bool) (X Y : A) :
    superBracket px py (wingPlusLeft F X) (wingPlusLeft F Y) = 0 := by
  exact superBracket_zero_of_products_zero px py _ _
    (wingPlusLeft_mul_self F X Y) (wingPlusLeft_mul_self F Y X)

/-- Same-right-wing superbrackets vanish for either parity assignment. -/
theorem wingPlusRight_superBracket_self_zero (px py : Bool) (X Y : A) :
    superBracket px py (wingPlusRight F X) (wingPlusRight F Y) = 0 := by
  exact superBracket_zero_of_products_zero px py _ _
    (wingPlusRight_mul_self F X Y) (wingPlusRight_mul_self F Y X)

/-- Same-left dual-wing superbrackets vanish for either parity assignment. -/
theorem wingMinusLeft_superBracket_self_zero (px py : Bool) (X Y : A) :
    superBracket px py (wingMinusLeft F X) (wingMinusLeft F Y) = 0 := by
  exact superBracket_zero_of_products_zero px py _ _
    (wingMinusLeft_mul_self F X Y) (wingMinusLeft_mul_self F Y X)

/-- Same-right dual-wing superbrackets vanish for either parity assignment. -/
theorem wingMinusRight_superBracket_self_zero (px py : Bool) (X Y : A) :
    superBracket px py (wingMinusRight F X) (wingMinusRight F Y) = 0 := by
  exact superBracket_zero_of_products_zero px py _ _
    (wingMinusRight_mul_self F X Y) (wingMinusRight_mul_self F Y X)

/-- Opposite-side superbrackets of the first positive and second negative
wings vanish; both matrix products vanish by the Peirce orthogonality. -/
theorem wingPlusLeft_superBracket_wingMinusRight_zero (px py : Bool) (X Y : A) :
    superBracket px py (wingPlusLeft F X) (wingMinusRight F Y) = 0 := by
  exact superBracket_zero_of_products_zero px py _ _
    (wingPlusLeft_mul_wingMinusRight F X Y)
    (wingMinusRight_mul_wingPlusLeft F Y X)

/-- Opposite-side superbrackets of the second positive and first negative
wings vanish; both matrix products vanish by the Peirce orthogonality. -/
theorem wingPlusRight_superBracket_wingMinusLeft_zero (px py : Bool) (X Y : A) :
    superBracket px py (wingPlusRight F X) (wingMinusLeft F Y) = 0 := by
  exact superBracket_zero_of_products_zero px py _ _
    (wingPlusRight_mul_wingMinusLeft F X Y)
    (wingMinusLeft_mul_wingPlusRight F Y X)

/-- The reverse ordering of the preceding opposite-side bracket also vanishes. -/
theorem wingMinusLeft_superBracket_wingPlusRight_zero (px py : Bool) (X Y : A) :
    superBracket px py (wingMinusLeft F X) (wingPlusRight F Y) = 0 := by
  exact superBracket_zero_of_products_zero px py _ _
    (wingMinusLeft_mul_wingPlusRight F X Y)
    (wingPlusRight_mul_wingMinusLeft F Y X)

/-- **Parametric Rank-1 Middle-Block `TripotentFrame`** in `Matrix (Fin (N + 1)) (Fin (N + 1)) R`,
realizing `P₊ = ∑_{k < i} e_{kk}`, `P₀ = e_{ii}`, `P₋ = ∑_{i < k} e_{kk}` (Eq. 3.7 & 3.10). -/
def peirceRank1TripotentFrame (R : Type*) [Ring R] (N : ℕ) (i : Fin (N + 1)) :
    TripotentFrame (Matrix (Fin (N + 1)) (Fin (N + 1)) R) where
  Pp := Matrix.diagonal (fun k => if k < i then 1 else 0)
  Pm := Matrix.diagonal (fun k => if i < k then 1 else 0)
  hpp := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext k
    split_ifs <;> simp
  hmm := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext k
    split_ifs <;> simp
  hpm := by
    rw [Matrix.diagonal_mul_diagonal]
    ext r s
    by_cases hrs : r = s
    · subst hrs
      simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply]
      by_cases h1 : r < i
      · have h2 : ¬(i < r) := not_lt.mpr (le_of_lt h1)
        simp [h1, h2]
      · simp [h1]
    · simp [hrs]
  hmp := by
    rw [Matrix.diagonal_mul_diagonal]
    ext r s
    by_cases hrs : r = s
    · subst hrs
      simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply]
      by_cases h1 : i < r
      · have h2 : ¬(r < i) := not_lt.mpr (le_of_lt h1)
        simp [h1, h2]
      · simp [h1]
    · simp [hrs]

theorem peirceRank1TripotentFrame_P0 {R : Type*} [Ring R] (N : ℕ) (i : Fin (N + 1)) :
    (peirceRank1TripotentFrame R N i).P0 =
      Matrix.diagonal (fun k => if k = i then (1 : R) else 0) := by
  unfold TripotentFrame.P0 peirceRank1TripotentFrame
  ext r s
  by_cases hrs : r = s
  · subst hrs
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
    rcases lt_trichotomy r i with hlt | heq | hgt
    · have hne : r ≠ i := ne_of_lt hlt
      have hnot : ¬(i < r) := not_lt.mpr (le_of_lt hlt)
      simp [hlt, hne, hnot]
    · subst heq
      simp
    · have hne : r ≠ i := ne_of_gt hgt
      have hnot : ¬(r < i) := not_lt.mpr (le_of_lt hgt)
      simp [hgt, hne, hnot]
  · simp [hrs]

/-- In the rank-one-middle-block witness, `e_{k i}` is the left `G₋₁` matrix
unit, expressed as a fixed point of the corresponding `gradeP1` Peirce wing. -/
theorem peirceRank1_left_wing_matrixUnit {R : Type*} [Ring R] (N : ℕ)
    (i k : Fin (N + 1)) (hki : k < i) :
    wingPlusLeft (peirceRank1TripotentFrame R N i) (Matrix.single k i (1 : R)) =
      Matrix.single k i (1 : R) := by
  unfold wingPlusLeft
  rw [peirceRank1TripotentFrame_P0]
  unfold peirceRank1TripotentFrame
  ext r c
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply]
  by_cases hr : r = k
  · subst r
    by_cases hc : c = i
    · subst c
      simp [hki]
    · have hci : i ≠ c := Ne.symm hc
      simp [hci]
  · have hkr : k ≠ r := Ne.symm hr
    by_cases hc : c = i
    · subst c
      simp [hkr]
    · have hci : i ≠ c := Ne.symm hc
      simp [hkr, hci]

/-- In the rank-one-middle-block witness, `e_{i p}` is the right `G₋₁` matrix
unit, expressed as a fixed point of the corresponding `gradeP1` Peirce wing. -/
theorem peirceRank1_right_wing_matrixUnit {R : Type*} [Ring R] (N : ℕ)
    (i p : Fin (N + 1)) (hip : i < p) :
    wingPlusRight (peirceRank1TripotentFrame R N i) (Matrix.single i p (1 : R)) =
      Matrix.single i p (1 : R) := by
  unfold wingPlusRight
  rw [peirceRank1TripotentFrame_P0]
  unfold peirceRank1TripotentFrame
  ext r c
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply]
  by_cases hr : r = i
  · subst r
    by_cases hc : c = p
    · subst c
      simp [hip]
    · have hpc : p ≠ c := Ne.symm hc
      simp [hpc]
  · have hir : i ≠ r := Ne.symm hr
    by_cases hc : c = p
    · subst c
      simp [hir]
    · have hpc : p ≠ c := Ne.symm hc
      simp [hir, hpc]

/-- In the rank-one-middle-block witness, `e_{i k}` is the left dual wing
`P₀ X P₊`, corresponding to the Eq. (3.10) creation unit for `k < i`. -/
theorem peirceRank1_left_dual_wing_matrixUnit {R : Type*} [Ring R] (N : ℕ)
    (i k : Fin (N + 1)) (hki : k < i) :
    wingMinusLeft (peirceRank1TripotentFrame R N i) (Matrix.single i k (1 : R)) =
      Matrix.single i k (1 : R) := by
  unfold wingMinusLeft
  rw [peirceRank1TripotentFrame_P0]
  unfold peirceRank1TripotentFrame
  ext r c
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply]
  by_cases hr : r = i
  · subst r
    by_cases hc : c = k
    · subst c
      simp [hki]
    · have hkc : k ≠ c := Ne.symm hc
      simp [hkc]
  · have hir : i ≠ r := Ne.symm hr
    by_cases hc : c = k
    · subst c
      simp [hir]
    · have hkc : k ≠ c := Ne.symm hc
      simp [hir, hkc]

/-- In the rank-one-middle-block witness, `e_{p i}` is the right dual wing
`P₋ X P₀`, corresponding to the Eq. (3.10) creation unit for `i < p`. -/
theorem peirceRank1_right_dual_wing_matrixUnit {R : Type*} [Ring R] (N : ℕ)
    (i p : Fin (N + 1)) (hip : i < p) :
    wingMinusRight (peirceRank1TripotentFrame R N i) (Matrix.single p i (1 : R)) =
      Matrix.single p i (1 : R) := by
  unfold wingMinusRight
  rw [peirceRank1TripotentFrame_P0]
  unfold peirceRank1TripotentFrame
  ext r c
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply]
  by_cases hr : r = p
  · subst r
    by_cases hc : c = i
    · subst c
      simp [hip]
    · have hic : i ≠ c := Ne.symm hc
      simp [hic]
  · have hpr : p ≠ r := Ne.symm hr
    by_cases hc : c = i
    · subst c
      simp [hpr]
    · have hic : i ≠ c := Ne.symm hc
      simp [hpr, hic]

/-- Every top-to-bottom matrix unit `e_{k p}` with `k < i < p` is fixed by
the `gradeP2` Peirce projection. -/
theorem peirceRank1_gradeP2_matrixUnit {R : Type*} [Ring R] (N : ℕ)
    (i k p : Fin (N + 1)) (hki : k < i) (hip : i < p) :
    (peirceRank1TripotentFrame R N i).gradeP2 (Matrix.single k p (1 : R)) =
      Matrix.single k p (1 : R) := by
  unfold TripotentFrame.gradeP2 peirceRank1TripotentFrame
  ext r c
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply]
  by_cases hr : r = k
  · subst r
    by_cases hc : c = p
    · subst c
      simp [hki, hip]
    · have hpc : p ≠ c := Ne.symm hc
      simp [hpc]
  · have hkr : k ≠ r := Ne.symm hr
    by_cases hc : c = p
    · subst c
      simp [hkr]
    · have hpc : p ≠ c := Ne.symm hc
      simp [hkr, hpc]

/-- The two page-7 `G₋₁` matrix units compose to `e_{k p}`, the corresponding
Eq. (3.7) `G₋₂` matrix unit. -/
theorem peirceRank1_cross_matrixUnit_product {R : Type*} [Ring R] (N : ℕ)
    (i k p : Fin (N + 1)) (hki : k < i) (hip : i < p) :
    wingPlusLeft (peirceRank1TripotentFrame R N i) (Matrix.single k i (1 : R)) *
        wingPlusRight (peirceRank1TripotentFrame R N i) (Matrix.single i p (1 : R)) =
      Matrix.single k p (1 : R) := by
  rw [peirceRank1_left_wing_matrixUnit (R := R) N i k hki,
    peirceRank1_right_wing_matrixUnit (R := R) N i p hip]
  simp

/-- The two page-7 `G₋₁` matrix units (using the index split in Eq. (3.10))
have the corresponding nonzero superbracket in the paper's `G₋₂` corner. The
reverse product is zero, so this matrix identity is independent of the parity labels. -/
theorem peirceRank1_cross_matrixUnit_superBracket {R : Type*} [Ring R] (N : ℕ)
    (i k p : Fin (N + 1)) (hki : k < i) (hip : i < p) (px py : Bool) :
    superBracket px py (Matrix.single k i (1 : R)) (Matrix.single i p (1 : R)) =
      Matrix.single k p (1 : R) := by
  calc
    superBracket px py (Matrix.single k i (1 : R)) (Matrix.single i p (1 : R)) =
        superBracket px py
          (wingPlusLeft (peirceRank1TripotentFrame R N i)
            (Matrix.single k i (1 : R)))
          (wingPlusRight (peirceRank1TripotentFrame R N i)
            (Matrix.single i p (1 : R))) := by
          rw [peirceRank1_left_wing_matrixUnit (R := R) N i k hki,
            peirceRank1_right_wing_matrixUnit (R := R) N i p hip]
    _ = (peirceRank1TripotentFrame R N i).gradeP2
          (Matrix.single k i (1 : R) *
            (peirceRank1TripotentFrame R N i).P0 *
            Matrix.single i p (1 : R)) :=
          wingPlusLeft_superBracket_wingPlusRight
            (peirceRank1TripotentFrame R N i) px py
            (Matrix.single k i (1 : R)) (Matrix.single i p (1 : R))
    _ = Matrix.single k p (1 : R) := by
          have hP0 : (peirceRank1TripotentFrame R N i).P0 =
              Matrix.single i i (1 : R) := by
            rw [peirceRank1TripotentFrame_P0]
            ext r c
            by_cases hrc : r = c
            · subst c
              rw [Matrix.diagonal_apply_eq]
              simp only [Matrix.single_apply]
              by_cases hri : r = i
              · subst r
                simp
              · have hir : i ≠ r := Ne.symm hri
                simp [hri, hir]
            · rw [Matrix.diagonal_apply_ne _ hrc]
              by_cases hir : i = r
              · subst r
                have hic : i ≠ c := by
                  intro hic
                  exact hrc hic
                simp [hic]
              · simp [hir]
          have hleft : Matrix.single k i (1 : R) * Matrix.single i i (1 : R) =
              Matrix.single k i (1 : R) := by
            rw [single_mul_single_eq]
            simp
          have hprod : (Matrix.single k i (1 : R) * Matrix.single i i (1 : R)) *
              Matrix.single i p (1 : R) = Matrix.single k p (1 : R) := by
            rw [hleft, single_mul_single_eq]
            simp
          rw [hP0, hprod]
          exact peirceRank1_gradeP2_matrixUnit (R := R) N i k p hki hip

/-- The four same-side quadratic superbracket relations listed after Eq. (3.10)
on page 7 hold for the rank-one-middle-block matrix units. The result is
uniform in parity because the relevant products vanish in both orders. -/
theorem peirceRank1_same_side_superBrackets_zero {R : Type*} [Ring R] (N : ℕ)
    (i k l p q : Fin (N + 1)) (hki : k < i) (hli : l < i)
    (hip : i < p) (hiq : i < q) :
    (∀ px py : Bool, superBracket px py
      (Matrix.single i k (1 : R)) (Matrix.single i l (1 : R)) = 0) ∧
    (∀ px py : Bool, superBracket px py
      (Matrix.single k i (1 : R)) (Matrix.single l i (1 : R)) = 0) ∧
    (∀ px py : Bool, superBracket px py
      (Matrix.single p i (1 : R)) (Matrix.single q i (1 : R)) = 0) ∧
    (∀ px py : Bool, superBracket px py
      (Matrix.single i p (1 : R)) (Matrix.single i q (1 : R)) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro px py
    rw [← peirceRank1_left_dual_wing_matrixUnit (R := R) N i k hki,
      ← peirceRank1_left_dual_wing_matrixUnit (R := R) N i l hli]
    exact wingMinusLeft_superBracket_self_zero
      (peirceRank1TripotentFrame R N i) px py _ _
  · intro px py
    rw [← peirceRank1_left_wing_matrixUnit (R := R) N i k hki,
      ← peirceRank1_left_wing_matrixUnit (R := R) N i l hli]
    exact wingPlusLeft_superBracket_self_zero
      (peirceRank1TripotentFrame R N i) px py _ _
  · intro px py
    rw [← peirceRank1_right_dual_wing_matrixUnit (R := R) N i p hip,
      ← peirceRank1_right_dual_wing_matrixUnit (R := R) N i q hiq]
    exact wingMinusRight_superBracket_self_zero
      (peirceRank1TripotentFrame R N i) px py _ _
  · intro px py
    rw [← peirceRank1_right_wing_matrixUnit (R := R) N i p hip,
      ← peirceRank1_right_wing_matrixUnit (R := R) N i q hiq]
    exact wingPlusRight_superBracket_self_zero
      (peirceRank1TripotentFrame R N i) px py _ _

/-- The two opposite-side mixed quadratic superbrackets listed after Eq. (3.10)
on page 7 vanish when one index is below and the other above the rank-one middle coordinate. -/
theorem peirceRank1_opposite_side_superBrackets_zero {R : Type*} [Ring R] (N : ℕ)
    (i k p : Fin (N + 1)) (hki : k < i) (hip : i < p) :
    (∀ px py : Bool, superBracket px py
      (Matrix.single k i (1 : R)) (Matrix.single p i (1 : R)) = 0) ∧
    (∀ px py : Bool, superBracket px py
      (Matrix.single i k (1 : R)) (Matrix.single i p (1 : R)) = 0) := by
  refine ⟨?_, ?_⟩
  · intro px py
    rw [← peirceRank1_left_wing_matrixUnit (R := R) N i k hki,
      ← peirceRank1_right_dual_wing_matrixUnit (R := R) N i p hip]
    exact wingPlusLeft_superBracket_wingMinusRight_zero
      (peirceRank1TripotentFrame R N i) px py _ _
  · intro px py
    rw [← peirceRank1_left_dual_wing_matrixUnit (R := R) N i k hki,
      ← peirceRank1_right_wing_matrixUnit (R := R) N i p hip]
    exact wingMinusLeft_superBracket_wingPlusRight_zero
      (peirceRank1TripotentFrame R N i) px py _ _

/-- Reversing the sign of the owner grading element makes its positive Peirce
grades the negative grades used in the paper's Eq. (3.7) convention. -/
theorem paper_adNegJ_grades (F : TripotentFrame A) (X : A) :
    ((-F.J) * F.gradeP1 X - F.gradeP1 X * (-F.J) = -F.gradeP1 X) ∧
    ((-F.J) * F.gradeP2 X - F.gradeP2 X * (-F.J) = -(2 * F.gradeP2 X)) := by
  have h := F.adJ_eigenvalues X
  constructor
  · calc (-F.J) * F.gradeP1 X - F.gradeP1 X * (-F.J)
        = -(F.J * F.gradeP1 X - F.gradeP1 X * F.J) := by noncomm_ring
      _ = -F.gradeP1 X := by rw [h.2.1]
  · calc (-F.J) * F.gradeP2 X - F.gradeP2 X * (-F.J)
        = -(F.J * F.gradeP2 X - F.gradeP2 X * F.J) := by noncomm_ring
      _ = -(2 * F.gradeP2 X) := by rw [h.1]

end TripotentStep2PeirceWings

section SuperPoincareConnection

variable {A : Type*} [Ring A] (F : TripotentFrame A)

/-- `gradeP1` decomposes into the two `Eq. (3.10)` Peirce wings `wingPlusLeft + wingPlusRight`. -/
theorem gradeP1_eq_wings (X : A) :
    F.gradeP1 X = wingPlusLeft F X + wingPlusRight F X := by
  rfl

/-- `gradeM1` decomposes into the two `Eq. (3.10)` dual Peirce wings `wingMinusLeft + wingMinusRight`. -/
theorem gradeM1_eq_wings (X : A) :
    F.gradeM1 X = wingMinusLeft F X + wingMinusRight F X := by
  rfl

/-- The owner's `gradeP1` product reduces to the left × right cross-wing term.
This term is in the owner's `gradeP2` corner; with the paper's `-J` convention
it has degree `-2`. -/
theorem gradeP1_mul_eq_wingPlusLeft_mul_wingPlusRight (X Y : A) :
    F.gradeP1 X * F.gradeP1 Y = wingPlusLeft F X * wingPlusRight F Y := by
  rw [gradeP1_eq_wings, gradeP1_eq_wings]
  simp only [add_mul, mul_add, wingPlusLeft_mul_self, wingPlusRight_mul_self,
    wingPlusRight_mul_wingPlusLeft, add_zero, zero_add]

/-- Algebraic expansion of the existing `superPoincareTrans` element into the
two Eq. (3.10) wings and their grade-`2` cross term. No topological Bruhat
structure is part of this statement. -/
theorem superPoincareTrans_eq_wings (half Θ X : A) :
    F.superPoincareTrans half Θ X =
      1 + wingPlusLeft F Θ + wingPlusRight F Θ + F.gradeP2 X +
        half * (wingPlusLeft F Θ * wingPlusRight F Θ) := by
  unfold TripotentFrame.superPoincareTrans
  rw [gradeP1_mul_eq_wingPlusLeft_mul_wingPlusRight, gradeP1_eq_wings]
  abel

/-- Product formula for two left-wing inputs to `superPoincareTrans`.
Under the displayed scalar hypotheses, the mixed quadratic correction vanishes
and the frame parameter adds. -/
theorem superPoincareTrans_leftWing_mul (half Θ₁ X₁ Θ₂ X₂ : A)
    (h_two : half + half = 1)
    (h_comm : ∀ Z : A, half * Z = Z * half) :
    F.superPoincareTrans half (wingPlusLeft F Θ₁) X₁ *
        F.superPoincareTrans half (wingPlusLeft F Θ₂) X₂ =
      F.superPoincareTrans half (wingPlusLeft F (Θ₁ + Θ₂)) (X₁ + X₂) := by
  rw [F.superPoincareTrans_mul half (wingPlusLeft F Θ₁) X₁ (wingPlusLeft F Θ₂) X₂ h_two h_comm]
  have h1 : wingPlusLeft F Θ₁ * F.P0 * wingPlusLeft F Θ₂ = 0 := by
    unfold wingPlusLeft
    calc F.Pp * Θ₁ * F.P0 * F.P0 * (F.Pp * Θ₂ * F.P0)
        = F.Pp * Θ₁ * F.P0 * (F.P0 * F.Pp) * Θ₂ * F.P0 := by noncomm_ring
      _ = 0 := by rw [F.P0_Pp]; noncomm_ring
  have h2 : wingPlusLeft F Θ₂ * F.P0 * wingPlusLeft F Θ₁ = 0 := by
    unfold wingPlusLeft
    calc F.Pp * Θ₂ * F.P0 * F.P0 * (F.Pp * Θ₁ * F.P0)
        = F.Pp * Θ₂ * F.P0 * (F.P0 * F.Pp) * Θ₁ * F.P0 := by noncomm_ring
      _ = 0 := by rw [F.P0_Pp]; noncomm_ring
  have hadd : wingPlusLeft F Θ₁ + wingPlusLeft F Θ₂ = wingPlusLeft F (Θ₁ + Θ₂) := by
    unfold wingPlusLeft; noncomm_ring
  rw [h1, h2, sub_self, mul_zero, add_zero, hadd]

/-- Product formula for two right-wing inputs to `superPoincareTrans` under the
same scalar hypotheses as the left-wing formula. -/
theorem superPoincareTrans_rightWing_mul (half Θ₁ X₁ Θ₂ X₂ : A)
    (h_two : half + half = 1)
    (h_comm : ∀ Z : A, half * Z = Z * half) :
    F.superPoincareTrans half (wingPlusRight F Θ₁) X₁ *
        F.superPoincareTrans half (wingPlusRight F Θ₂) X₂ =
      F.superPoincareTrans half (wingPlusRight F (Θ₁ + Θ₂)) (X₁ + X₂) := by
  rw [F.superPoincareTrans_mul half (wingPlusRight F Θ₁) X₁ (wingPlusRight F Θ₂) X₂ h_two h_comm]
  have h1 : wingPlusRight F Θ₁ * F.P0 * wingPlusRight F Θ₂ = 0 := by
    unfold wingPlusRight
    calc F.P0 * Θ₁ * F.Pm * F.P0 * (F.P0 * Θ₂ * F.Pm)
        = F.P0 * Θ₁ * (F.Pm * F.P0) * F.P0 * Θ₂ * F.Pm := by noncomm_ring
      _ = 0 := by rw [F.Pm_P0]; noncomm_ring
  have h2 : wingPlusRight F Θ₂ * F.P0 * wingPlusRight F Θ₁ = 0 := by
    unfold wingPlusRight
    calc F.P0 * Θ₂ * F.Pm * F.P0 * (F.P0 * Θ₁ * F.Pm)
        = F.P0 * Θ₂ * (F.Pm * F.P0) * F.P0 * Θ₁ * F.Pm := by noncomm_ring
      _ = 0 := by rw [F.Pm_P0]; noncomm_ring
  have hadd : wingPlusRight F Θ₁ + wingPlusRight F Θ₂ = wingPlusRight F (Θ₁ + Θ₂) := by
    unfold wingPlusRight; noncomm_ring
  rw [h1, h2, sub_self, mul_zero, add_zero, hadd]

/-- Product formula for a left-wing and right-wing input to
`superPoincareTrans`. The correction term is the displayed cross-wing product;
this statement alone does not assert a central-extension structure. -/
theorem superPoincareTrans_crossWing_mul (half Θ₁ X₁ Θ₂ X₂ : A)
    (h_two : half + half = 1)
    (h_comm : ∀ Z : A, half * Z = Z * half) :
    F.superPoincareTrans half (wingPlusLeft F Θ₁) X₁ *
        F.superPoincareTrans half (wingPlusRight F Θ₂) X₂ =
      F.superPoincareTrans half (wingPlusLeft F Θ₁ + wingPlusRight F Θ₂)
        (X₁ + X₂ + half * (wingPlusLeft F Θ₁ * wingPlusRight F Θ₂)) := by
  rw [F.superPoincareTrans_mul half (wingPlusLeft F Θ₁) X₁ (wingPlusRight F Θ₂) X₂ h_two h_comm]
  have h1 : wingPlusLeft F Θ₁ * F.P0 * wingPlusRight F Θ₂ =
      wingPlusLeft F Θ₁ * wingPlusRight F Θ₂ := by
    unfold wingPlusLeft wingPlusRight
    calc F.Pp * Θ₁ * F.P0 * F.P0 * (F.P0 * Θ₂ * F.Pm)
        = F.Pp * Θ₁ * (F.P0 * F.P0) * (F.P0 * Θ₂ * F.Pm) := by noncomm_ring
      _ = F.Pp * Θ₁ * F.P0 * (F.P0 * Θ₂ * F.Pm) := by rw [F.P0_idem]
  have h2 : wingPlusRight F Θ₂ * F.P0 * wingPlusLeft F Θ₁ = 0 := by
    unfold wingPlusRight wingPlusLeft
    calc F.P0 * Θ₂ * F.Pm * F.P0 * (F.Pp * Θ₁ * F.P0)
        = F.P0 * Θ₂ * (F.Pm * F.P0) * F.Pp * Θ₁ * F.P0 := by noncomm_ring
      _ = 0 := by rw [F.Pm_P0]; noncomm_ring
  rw [h1, h2, sub_zero]

end SuperPoincareConnection

end InfoGeometry.Superalgebra.StoilovaAMNSuperstatisticsBridge

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.OrthosymplecticSuperOscillatorBridge
import InfoGeometry.Nuclear.FeshbachSchurTripotentBridge
import InfoGeometry.Quantum.AltlandZirnbauerKTheoryBridge
import InfoGeometry.Algebra.Cl11OSp12
import InfoGeometry.Algebraic.QLambdaScaledModeAndSupercharge
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tight-Binding Super-Topological Matter and Orthosymplectic Structure (Drissi–Saidi 2023, Sec. 5–7)

This module formalizes the lattice tight-binding supercharge, Bose–Fermi quartic compensation,
Feshbach–Schur block determinant law, Altland–Zirnbauer symmetry classification, MacMahon
partition sector counting, and 2-band topological supermodels from Sections 5–7 of:
L. B. Drissi & E. H. Saidi, *"From orthosymplectic structure to super topological matter"*,
Nuclear Physics B 989 (2023), 116128.

## Main mathematical results & error catches

1. **Lattice supercharge nilpotence (`Sec. 5.1`)**:
   - Linearized lattice supercharge `Q = ∑ A, (c†_A * B_A + c_A * D_A)` over
     `SuperHeisenbergSurface` with `B_A = ∑ B, q1 A B • b_B + q2 A B • b†_B` and
     `D_A = ∑ B, q3 A B • b_B + q4 A B • b†_B`.
   - Eq. (5.32) commutator vanishing (`q1 * q2ᵀ` symmetric, `q3 * q4ᵀ` symmetric,
     `q1 * q4ᵀ = q2 * q3ᵀ`) is **necessary** (`Q^2 = ∑ D_A * B_A` only reduces to the
     bosonic cross-term under Eq. 5.32) but **not sufficient**: an explicit `N = 1`
     Fock counterexample (`q1 = q3 = 1, q2 = q4 = 0`) satisfies Eq. (5.32) yet `Q^2 ≠ 0`.
   - Full sufficiency is established when Eq. (5.32) is paired with `∑ D_A * B_A = 0`
     (guaranteed by `q3ᵀ * q1 = 0`, `q4ᵀ * q2 = 0`, `q3ᵀ * q2 + (q4ᵀ * q1)ᵀ = 0`,
     and `trace (q3ᵀ * q2) = 0`).
2. **Bose–Fermi quartic compensation & Feshbach determinant (`Sec. 5.2`)**:
   - `h_b q = qᴴ * q` and `h_f q = q * Zmat N * qᴴ` with `Zmat N = diag(I_N, -I_N)`.
   - `h_tot q = fromBlocks (h_b q) 0 0 (h_f q)` satisfies
     `(h_tot q).det = (-1 : ℂ)^N * (q.det * star q.det)^2`, connected directly to
     `FeshbachSchurTripotentBridge.feshbach_det_eq_schur_mul_P`, plus the `N = 1` four-fold
     zero-mode degeneracy at `q = 0`.
   - The three coupling invariance families `U_L * q * U_Rᴴ = q`: diagonal `U(N)`,
     block-diagonal `∏ U(n_i)`, and non-diagonal `U(N)` / `U(1,1) ⊗ I_N` preservation.
3. **Spinless TPC symmetries, Eq. (6.7) correction, Sylvester isospectrality, & MacMahon (`Sec. 6`)**:
   - Spinless `T`, `P`, `C` actions on `q_k` induce exact signs on `h_f`, `h_b`, and `Z * h_b`.
   - **Eq. (6.7) sign correction**: `X * h_b * X = + h_b` unconditionally, whereas
     `X * (Z * h_b) * X = - (Z * h_b)` and `X * h_f * X = - h_f`; we provide an explicit
     counterexample showing the literal `C`-line minus sign fails for un-signed `h_b`.
   - Pauli decomposition Eq. (5.27) for `N = 1`, Sylvester charpoly equality
     `(q * Z * qᴴ).charpoly = (Z * qᴴ * q).charpoly` via `Matrix.charpoly_mul_comm`,
     classification into `AltlandZirnbauerKTheoryBridge.AZClass` (`A`, `AI`, `D`, `BDI`, `AIII`),
     and MacMahon count `2 * Nat.card (Nat.Partition N)` bridged to `Nat.Partition.hasProd_genFun`.
4. **Constructive `q_k = V_k * D_half` & 2-band PH/TR supermodels (`Sec. 7`)**:
   - `h_b = D_half * D_half` is independent of the unitary factor `V_k`.
   - For the 2-band supermodel `(d_x, d_y, d_z)` with `ε^2 = d_x^2 + d_y^2 + d_z^2` and
     `r = √(d_x^2 + d_y^2) ≠ 0`, `V_k` is unitary, `h_f = d_x σ₁ + d_y σ₂ + d_z σ₃`,
     `det q_k = - ε`, and at high-symmetry momenta `k* ∈ {0, π}^2` the odd components satisfy
     `d_x(k*) = d_y(k*) = 0`, obstructing global single-valuedness of `V_k`.
   - `[bucket_3_open_debt]`: Smooth `T^{2m}` Chern and Fu–Kane differential/integral
     invariants require manifold/cohomology calculus beyond this algebraic milestone and
     remain explicitly open.
-/

namespace InfoGeometry.CondensedMatter.SuperTightBindingOSpBridge

open scoped BigOperators Matrix ComplexConjugate
open Matrix
open InfoGeometry.Algebraic.OrthosymplecticSuperOscillatorBridge
open InfoGeometry.Nuclear.FeshbachSchurTripotentBridge
open InfoGeometry.Quantum.AltlandZirnbauerKTheoryBridge

/-! ## 0. Block Super-Indices, `Z`, `X`, and Pauli Matrices (with T16 Witnesses) -/

/-- The `(2N) × (2N)` orthosymplectic sign/metric matrix `Z = diag(I_N, -I_N)`. -/
def Zmat (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℂ) 0 0 (-1 : Matrix (Fin N) (Fin N) ℂ)

/-- The `(2N) × (2N)` off-diagonal particle-hole / chiral swap matrix `X = [[0, I_N], [I_N, 0]]`. -/
def Xmat (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  Matrix.fromBlocks (0 : Matrix (Fin N) (Fin N) ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)
    (1 : Matrix (Fin N) (Fin N) ℂ) (0 : Matrix (Fin N) (Fin N) ℂ)

@[simp] theorem Zmat_mul_Zmat (N : ℕ) : Zmat N * Zmat N = 1 := by
  unfold Zmat
  rw [Matrix.fromBlocks_multiply]
  simp [← Matrix.fromBlocks_one]

@[simp] theorem Zmat_conjTranspose (N : ℕ) : (Zmat N)ᴴ = Zmat N := by
  unfold Zmat
  rw [Matrix.fromBlocks_conjTranspose]
  simp

@[simp] theorem Zmat_map_star (N : ℕ) : (Zmat N).map star = Zmat N := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Zmat, Matrix.one_apply]

@[simp] theorem Zmat_det (N : ℕ) : (Zmat N).det = (-1 : ℂ) ^ N := by
  unfold Zmat
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_neg, Matrix.det_one]
  simp

@[simp] theorem Xmat_mul_Xmat (N : ℕ) : Xmat N * Xmat N = 1 := by
  unfold Xmat
  rw [Matrix.fromBlocks_multiply]
  simp [← Matrix.fromBlocks_one]

@[simp] theorem Xmat_conjTranspose (N : ℕ) : (Xmat N)ᴴ = Xmat N := by
  unfold Xmat
  rw [Matrix.fromBlocks_conjTranspose]
  simp

@[simp] theorem Xmat_map_star (N : ℕ) : (Xmat N).map star = Xmat N := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Xmat, Matrix.one_apply]

theorem Xmat_mul_Zmat (N : ℕ) : Xmat N * Zmat N = - (Zmat N * Xmat N) := by
  unfold Xmat Zmat
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_neg]

theorem Xmat_conj_Zmat (N : ℕ) : Xmat N * Zmat N * Xmat N = - Zmat N := by
  rw [Xmat_mul_Zmat, Matrix.neg_mul, Matrix.mul_assoc, Xmat_mul_Xmat, Matrix.mul_one]

/-- Entrywise conjugation `A.map star` commutes with matrix multiplication. -/
theorem matMapStar_mul {n m p : Type*} [Fintype m]
    (A : Matrix n m ℂ) (B : Matrix m p ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  simp [Matrix.mul_apply, star_sum]

theorem matMapStar_conjTranspose {n m : Type*}
    (A : Matrix n m ℂ) :
    (Aᴴ).map star = (A.map star)ᴴ := by
  ext i j
  simp

/-- T16 non-commutativity witness for `Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ` (`N ≥ 1`). -/
theorem matrix_sum_noncomm (N : ℕ) [NeZero N] :
    Xmat N * Zmat N ≠ Zmat N * Xmat N := by
  intro h
  have h01 := congr_fun (congr_fun h (Sum.inl 0)) (Sum.inr 0)
  simp [Xmat, Zmat, Matrix.fromBlocks_multiply, Matrix.one_apply] at h01
  norm_num at h01

/-- T16 non-commutativity witness for `Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ`. -/
theorem matrix_sum1_noncomm : Xmat 1 * Zmat 1 ≠ Zmat 1 * Xmat 1 :=
  matrix_sum_noncomm 1

/-- T16 non-commutativity witness for `Matrix (Fin N) (Fin N) ℂ` (`N = 2`). -/
theorem matrix_fin2_noncomm :
    (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, 0] ≠
    !![1, 0; 0, 0] * !![0, 1; 0, 0] := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp at h01

/-- T16 non-commutativity witness for `Matrix ((Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N)) ... ℂ`. -/
theorem matrix_block4_noncomm (N : ℕ) [NeZero N] :
    let I2 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ := 1
    let Z2 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ := 0
    let B1 : Matrix ((Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N)) ((Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N)) ℂ :=
      Matrix.fromBlocks Z2 I2 I2 Z2
    let B2 : Matrix ((Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N)) ((Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N)) ℂ :=
      Matrix.fromBlocks I2 Z2 Z2 (-I2)
    B1 * B2 ≠ B2 * B1 := by
  intro I2 Z2 B1 B2 h
  have h01 := congr_fun (congr_fun h (Sum.inl (Sum.inl 0))) (Sum.inr (Sum.inl 0))
  simp [B1, B2, I2, Z2, Matrix.fromBlocks_multiply, Matrix.one_apply] at h01
  norm_num at h01

/-! ## 1. Lattice Supercharge `Q_k`, Eq. (5.32) Necessity vs Sufficiency (Sec. 5.1) -/

/-- Canonical embedding `Fin N ⊕ Fin N ≃ Fin (2 * N)`. -/
def sumFinEquivTwoMul (N : ℕ) : Fin N ⊕ Fin N ≃ Fin (2 * N) :=
  finSumFinEquiv.trans (finCongr (two_mul N).symm)

section LatticeSupercharge

variable {N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]

/-- Mode `B_A = ∑ B, q1 A B • b_B + q2 A B • b†_B` from Sec. 5.1. -/
noncomputable def latticeB (S : SuperHeisenbergSurface (2 * N) (2 * N) A)
    (q1 q2 : Matrix (Fin N) (Fin N) ℂ) (idx : Fin N) : A :=
  let e := sumFinEquivTwoMul N
  ∑ j : Fin N, (q1 idx j • S.b (e (Sum.inl j)) + q2 idx j • S.bdag (e (Sum.inl j)))

/-- Mode `D_A = ∑ B, q3 A B • b_B + q4 A B • b†_B` from Sec. 5.1. -/
noncomputable def latticeD (S : SuperHeisenbergSurface (2 * N) (2 * N) A)
    (q3 q4 : Matrix (Fin N) (Fin N) ℂ) (idx : Fin N) : A :=
  let e := sumFinEquivTwoMul N
  ∑ j : Fin N, (q3 idx j • S.b (e (Sum.inl j)) + q4 idx j • S.bdag (e (Sum.inl j)))

/-- Linearized lattice supercharge `Q = ∑ A, (c†_A * B_A + c_A * D_A)`. -/
noncomputable def latticeSupercharge (S : SuperHeisenbergSurface (2 * N) (2 * N) A)
    (q1 q2 q3 q4 : Matrix (Fin N) (Fin N) ℂ) : A :=
  let e := sumFinEquivTwoMul N
  ∑ idx : Fin N,
    (S.cdag (e (Sum.inl idx)) * latticeB S q1 q2 idx +
     S.c (e (Sum.inl idx)) * latticeD S q3 q4 idx)

/-- Eq. (5.32) symmetry and cross-coupling conditions on `(q1, q2, q3, q4)`. -/
def Eq532Conditions (q1 q2 q3 q4 : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (q1 * q2ᵀ)ᵀ = q1 * q2ᵀ ∧
  (q3 * q4ᵀ)ᵀ = q3 * q4ᵀ ∧
  q1 * q4ᵀ = q2 * q3ᵀ

/-- Helper commutator of linear combinations of bosonic modes. -/
theorem bosonic_linear_comm (S : SuperHeisenbergSurface (2 * N) (2 * N) A)
    (u1 u2 v1 v2 : Fin N → ℂ) :
    let e := sumFinEquivTwoMul N
    let X : A := ∑ j : Fin N, (u1 j • S.b (e (Sum.inl j)) + u2 j • S.bdag (e (Sum.inl j)))
    let Y : A := ∑ k : Fin N, (v1 k • S.b (e (Sum.inl k)) + v2 k • S.bdag (e (Sum.inl k)))
    X * Y - Y * X = (∑ j : Fin N, (u1 j * v2 j - u2 j * v1 j)) • (1 : A) := by
  intro e X Y
  have h1 : ∀ j k : Fin N,
      (u1 j • S.b (e (Sum.inl j)) + u2 j • S.bdag (e (Sum.inl j))) *
        (v1 k • S.b (e (Sum.inl k)) + v2 k • S.bdag (e (Sum.inl k))) -
      (v1 k • S.b (e (Sum.inl k)) + v2 k • S.bdag (e (Sum.inl k))) *
        (u1 j • S.b (e (Sum.inl j)) + u2 j • S.bdag (e (Sum.inl j))) =
      if j = k then (u1 j * v2 j - u2 j * v1 j) • (1 : A) else 0 := by
    intro j k
    have hbb : S.b (e (Sum.inl j)) * S.b (e (Sum.inl k)) =
        S.b (e (Sum.inl k)) * S.b (e (Sum.inl j)) :=
      sub_eq_zero.mp (S.bb_comm _ _)
    have hbd : S.bdag (e (Sum.inl j)) * S.bdag (e (Sum.inl k)) =
        S.bdag (e (Sum.inl k)) * S.bdag (e (Sum.inl j)) :=
      sub_eq_zero.mp (S.bdag_bdag_comm _ _)
    have hjk : e (Sum.inl j) = e (Sum.inl k) ↔ j = k := by
      simp [e.apply_eq_iff_eq]
    have hkj : e (Sum.inl k) = e (Sum.inl j) ↔ k = j := by
      simp [e.apply_eq_iff_eq]
    have hcomm1 : S.b (e (Sum.inl j)) * S.bdag (e (Sum.inl k)) =
        S.bdag (e (Sum.inl k)) * S.b (e (Sum.inl j)) +
        (if j = k then (1 : A) else 0) := by
      have h := S.b_bdag_comm (e (Sum.inl j)) (e (Sum.inl k))
      simp only [hjk] at h
      exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
    have hcomm2 : S.b (e (Sum.inl k)) * S.bdag (e (Sum.inl j)) =
        S.bdag (e (Sum.inl j)) * S.b (e (Sum.inl k)) +
        (if k = j then (1 : A) else 0) := by
      have h := S.b_bdag_comm (e (Sum.inl k)) (e (Sum.inl j))
      simp only [hkj] at h
      exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
    by_cases hjk' : j = k
    · subst hjk'
      simp only [ite_true] at hcomm1 hcomm2 ⊢
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        smul_smul, hbb, hbd, hcomm1, mul_one, smul_add, sub_smul]
      module
    · have hkj' : k ≠ j := fun h => hjk' h.symm
      simp only [hjk', hkj', ite_false] at hcomm1 hcomm2 ⊢
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        smul_smul, hbb, hbd, hcomm1, hcomm2, add_zero]
      module
  dsimp only [X, Y]
  have hcomm_sum :
      (∑ j : Fin N, (u1 j • S.b (e (Sum.inl j)) + u2 j • S.bdag (e (Sum.inl j)))) *
        (∑ k : Fin N, (v1 k • S.b (e (Sum.inl k)) + v2 k • S.bdag (e (Sum.inl k)))) -
      (∑ k : Fin N, (v1 k • S.b (e (Sum.inl k)) + v2 k • S.bdag (e (Sum.inl k)))) *
        (∑ j : Fin N, (u1 j • S.b (e (Sum.inl j)) + u2 j • S.bdag (e (Sum.inl j)))) =
      ∑ j : Fin N, ∑ k : Fin N,
        ((u1 j • S.b (e (Sum.inl j)) + u2 j • S.bdag (e (Sum.inl j))) *
          (v1 k • S.b (e (Sum.inl k)) + v2 k • S.bdag (e (Sum.inl k))) -
         (v1 k • S.b (e (Sum.inl k)) + v2 k • S.bdag (e (Sum.inl k))) *
          (u1 j • S.b (e (Sum.inl j)) + u2 j • S.bdag (e (Sum.inl j)))) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
  rw [hcomm_sum]
  simp_rw [h1, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true, Finset.sum_smul]

/-- Under Eq. (5.32), the bosonic linear modes pairwise commute:
`[B_i, B_j] = 0`, `[D_i, D_j] = 0`, and `[B_i, D_j] = 0`. -/
theorem eq532_implies_BD_comm (S : SuperHeisenbergSurface (2 * N) (2 * N) A)
    {q1 q2 q3 q4 : Matrix (Fin N) (Fin N) ℂ} (h532 : Eq532Conditions q1 q2 q3 q4) :
    (∀ i j : Fin N, latticeB S q1 q2 i * latticeB S q1 q2 j =
        latticeB S q1 q2 j * latticeB S q1 q2 i) ∧
    (∀ i j : Fin N, latticeD S q3 q4 i * latticeD S q3 q4 j =
        latticeD S q3 q4 j * latticeD S q3 q4 i) ∧
    (∀ i j : Fin N, latticeB S q1 q2 i * latticeD S q3 q4 j =
        latticeD S q3 q4 j * latticeB S q1 q2 i) := by
  rcases h532 with ⟨h12, h34, h14⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    apply sub_eq_zero.mp
    rw [latticeB, latticeB, bosonic_linear_comm]
    have hij := congr_fun (congr_fun h12 i) j
    simp only [Matrix.transpose_apply, Matrix.mul_apply] at hij
    have hzero : (∑ k : Fin N, (q1 i k * q2 j k - q2 i k * q1 j k)) = 0 := by
      simp_rw [Finset.sum_sub_distrib]
      have hLHS : ∑ k : Fin N, q1 i k * q2 j k = ∑ x : Fin N, q1 j x * q2 i x := by
        simpa [mul_comm] using hij.symm
      rw [hLHS]
      have hRHS : ∑ x : Fin N, q1 j x * q2 i x = ∑ k : Fin N, q2 i k * q1 j k :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hRHS, sub_self]
    rw [hzero, zero_smul]
  · intro i j
    apply sub_eq_zero.mp
    rw [latticeD, latticeD, bosonic_linear_comm]
    have hij := congr_fun (congr_fun h34 i) j
    simp only [Matrix.transpose_apply, Matrix.mul_apply] at hij
    have hzero : (∑ k : Fin N, (q3 i k * q4 j k - q4 i k * q3 j k)) = 0 := by
      simp_rw [Finset.sum_sub_distrib]
      have hLHS : ∑ k : Fin N, q3 i k * q4 j k = ∑ x : Fin N, q3 j x * q4 i x := by
        simpa [mul_comm] using hij.symm
      rw [hLHS]
      have hRHS : ∑ x : Fin N, q3 j x * q4 i x = ∑ k : Fin N, q4 i k * q3 j k :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hRHS, sub_self]
    rw [hzero, zero_smul]
  · intro i j
    apply sub_eq_zero.mp
    rw [latticeB, latticeD, bosonic_linear_comm]
    have hij := congr_fun (congr_fun h14 i) j
    simp only [Matrix.transpose_apply, Matrix.mul_apply] at hij
    have hzero : (∑ k : Fin N, (q1 i k * q4 j k - q2 i k * q3 j k)) = 0 := by
      simp_rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hij
    rw [hzero, zero_smul]

/-- Every bosonic mode `latticeB` and `latticeD` commutes with all fermionic modes `c`, `c†`. -/
theorem latticeB_comm_fermi (S : SuperHeisenbergSurface (2 * N) (2 * N) A)
    (q1 q2 : Matrix (Fin N) (Fin N) ℂ) (idx : Fin N) (β : Fin (2 * N)) :
    latticeB S q1 q2 idx * S.c β = S.c β * latticeB S q1 q2 idx ∧
    latticeB S q1 q2 idx * S.cdag β = S.cdag β * latticeB S q1 q2 idx := by
  unfold latticeB
  constructor
  · rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    rw [S.b_c_comm, S.bdag_c_comm]
  · rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    rw [S.b_cdag_comm, S.bdag_cdag_comm]

theorem latticeD_comm_fermi (S : SuperHeisenbergSurface (2 * N) (2 * N) A)
    (q3 q4 : Matrix (Fin N) (Fin N) ℂ) (idx : Fin N) (β : Fin (2 * N)) :
    latticeD S q3 q4 idx * S.c β = S.c β * latticeD S q3 q4 idx ∧
    latticeD S q3 q4 idx * S.cdag β = S.cdag β * latticeD S q3 q4 idx := by
  unfold latticeD
  constructor
  · rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    rw [S.b_c_comm, S.bdag_c_comm]
  · rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    rw [S.b_cdag_comm, S.bdag_cdag_comm]

/-- **Eq. (5.32) Reduction Theorem**:
Under Eq. (5.32), the square of the lattice supercharge collapses purely to the
bosonic cross-term `Q^2 = ∑ idx, latticeD idx * latticeB idx`.
Hence `Q^2 = 0` iff this bosonic quadratic sum vanishes (showing Eq. 5.32 is
necessary for canceling the `c†c†`, `cc`, and off-diagonal `c†c` terms, but
NOT sufficient without `∑ D_A * B_A = 0`). -/
theorem latticeSupercharge_sq_eq_sum_DB (S : SuperHeisenbergSurface (2 * N) (2 * N) A)
    {q1 q2 q3 q4 : Matrix (Fin N) (Fin N) ℂ} (h532 : Eq532Conditions q1 q2 q3 q4) :
    latticeSupercharge S q1 q2 q3 q4 * latticeSupercharge S q1 q2 q3 q4 =
      ∑ idx : Fin N, latticeD S q3 q4 idx * latticeB S q1 q2 idx := by
  have ⟨hBB, hDD, hBD⟩ := eq532_implies_BD_comm S h532
  let e := sumFinEquivTwoMul N
  let B := latticeB S q1 q2
  let D := latticeD S q3 q4
  change (∑ i : Fin N, (S.cdag (e (Sum.inl i)) * B i + S.c (e (Sum.inl i)) * D i)) *
      (∑ j : Fin N, (S.cdag (e (Sum.inl j)) * B j + S.c (e (Sum.inl j)) * D j)) =
    ∑ i : Fin N, D i * B i
  have hterm : ∀ i j : Fin N,
      (S.cdag (e (Sum.inl i)) * B i + S.c (e (Sum.inl i)) * D i) *
        (S.cdag (e (Sum.inl j)) * B j + S.c (e (Sum.inl j)) * D j) +
      (S.cdag (e (Sum.inl j)) * B j + S.c (e (Sum.inl j)) * D j) *
        (S.cdag (e (Sum.inl i)) * B i + S.c (e (Sum.inl i)) * D i) =
      if i = j then (2 : ℂ) • (D i * B i) else 0 := by
    intro i j
    have hBi_c := (latticeB_comm_fermi S q1 q2 i (e (Sum.inl j))).1
    have hBi_cdag := (latticeB_comm_fermi S q1 q2 i (e (Sum.inl j))).2
    have hBj_c := (latticeB_comm_fermi S q1 q2 j (e (Sum.inl i))).1
    have hBj_cdag := (latticeB_comm_fermi S q1 q2 j (e (Sum.inl i))).2
    have hDi_c := (latticeD_comm_fermi S q3 q4 i (e (Sum.inl j))).1
    have hDi_cdag := (latticeD_comm_fermi S q3 q4 i (e (Sum.inl j))).2
    have hDj_c := (latticeD_comm_fermi S q3 q4 j (e (Sum.inl i))).1
    have hDj_cdag := (latticeD_comm_fermi S q3 q4 j (e (Sum.inl i))).2
    have hcdag_anti : S.cdag (e (Sum.inl j)) * S.cdag (e (Sum.inl i)) =
        - (S.cdag (e (Sum.inl i)) * S.cdag (e (Sum.inl j))) :=
      eq_neg_of_add_eq_zero_right (S.cdag_cdag_anticomm (e (Sum.inl i)) (e (Sum.inl j)))
    have hc_anti : S.c (e (Sum.inl j)) * S.c (e (Sum.inl i)) =
        - (S.c (e (Sum.inl i)) * S.c (e (Sum.inl j))) :=
      eq_neg_of_add_eq_zero_right (S.cc_anticomm (e (Sum.inl i)) (e (Sum.inl j)))
    have hijk : e (Sum.inl i) = e (Sum.inl j) ↔ i = j := by simp [e.apply_eq_iff_eq]
    have hcar1 : S.cdag (e (Sum.inl i)) * S.c (e (Sum.inl j)) +
        S.c (e (Sum.inl j)) * S.cdag (e (Sum.inl i)) =
        if i = j then (1 : A) else 0 := by
      have h := S.c_cdag_anticomm (e (Sum.inl j)) (e (Sum.inl i))
      have hji : e (Sum.inl j) = e (Sum.inl i) ↔ i = j := by
        simp [e.apply_eq_iff_eq, eq_comm]
      simp only [hji] at h
      simpa [add_comm] using h
    have hcar2 : S.c (e (Sum.inl i)) * S.cdag (e (Sum.inl j)) +
        S.cdag (e (Sum.inl j)) * S.c (e (Sum.inl i)) =
        if i = j then (1 : A) else 0 := by
      have h := S.c_cdag_anticomm (e (Sum.inl i)) (e (Sum.inl j))
      simp only [hijk] at h
      exact h
    have hmain :
        (S.cdag (e (Sum.inl i)) * B i + S.c (e (Sum.inl i)) * D i) *
          (S.cdag (e (Sum.inl j)) * B j + S.c (e (Sum.inl j)) * D j) +
        (S.cdag (e (Sum.inl j)) * B j + S.c (e (Sum.inl j)) * D j) *
          (S.cdag (e (Sum.inl i)) * B i + S.c (e (Sum.inl i)) * D i) =
        (S.cdag (e (Sum.inl i)) * S.c (e (Sum.inl j)) +
          S.c (e (Sum.inl j)) * S.cdag (e (Sum.inl i))) * (D j * B i) +
        (S.c (e (Sum.inl i)) * S.cdag (e (Sum.inl j)) +
          S.cdag (e (Sum.inl j)) * S.c (e (Sum.inl i))) * (D i * B j) := by
      calc (S.cdag (e (Sum.inl i)) * B i + S.c (e (Sum.inl i)) * D i) *
            (S.cdag (e (Sum.inl j)) * B j + S.c (e (Sum.inl j)) * D j) +
          (S.cdag (e (Sum.inl j)) * B j + S.c (e (Sum.inl j)) * D j) *
            (S.cdag (e (Sum.inl i)) * B i + S.c (e (Sum.inl i)) * D i)
          = (S.cdag (e (Sum.inl i)) * (B i * S.cdag (e (Sum.inl j))) * B j +
              S.cdag (e (Sum.inl i)) * (B i * S.c (e (Sum.inl j))) * D j +
              S.c (e (Sum.inl i)) * (D i * S.cdag (e (Sum.inl j))) * B j +
              S.c (e (Sum.inl i)) * (D i * S.c (e (Sum.inl j))) * D j) +
            (S.cdag (e (Sum.inl j)) * (B j * S.cdag (e (Sum.inl i))) * B i +
              S.cdag (e (Sum.inl j)) * (B j * S.c (e (Sum.inl i))) * D i +
              S.c (e (Sum.inl j)) * (D j * S.cdag (e (Sum.inl i))) * B i +
              S.c (e (Sum.inl j)) * (D j * S.c (e (Sum.inl i))) * D i) := by noncomm_ring
        _ = (S.cdag (e (Sum.inl i)) * S.cdag (e (Sum.inl j)) * (B i * B j) +
              S.cdag (e (Sum.inl i)) * S.c (e (Sum.inl j)) * (B i * D j) +
              S.c (e (Sum.inl i)) * S.cdag (e (Sum.inl j)) * (D i * B j) +
              S.c (e (Sum.inl i)) * S.c (e (Sum.inl j)) * (D i * D j)) +
            (S.cdag (e (Sum.inl j)) * S.cdag (e (Sum.inl i)) * (B j * B i) +
              S.cdag (e (Sum.inl j)) * S.c (e (Sum.inl i)) * (B j * D i) +
              S.c (e (Sum.inl j)) * S.cdag (e (Sum.inl i)) * (D j * B i) +
              S.c (e (Sum.inl j)) * S.c (e (Sum.inl i)) * (D j * D i)) := by
              rw [hBi_cdag, hBi_c, hDi_cdag, hDi_c, hBj_cdag, hBj_c, hDj_cdag, hDj_c]
              noncomm_ring
        _ = (S.cdag (e (Sum.inl i)) * S.c (e (Sum.inl j)) +
              S.c (e (Sum.inl j)) * S.cdag (e (Sum.inl i))) * (D j * B i) +
            (S.c (e (Sum.inl i)) * S.cdag (e (Sum.inl j)) +
              S.cdag (e (Sum.inl j)) * S.c (e (Sum.inl i))) * (D i * B j) := by
              rw [hcdag_anti, hc_anti, hBB i j, hDD i j, hBD i j, hBD j i]
              noncomm_ring
    rw [hmain, hcar1, hcar2]
    by_cases h : i = j
    · subst h
      simp [two_smul]
    · simp [h]
  let T : Fin N → A := fun i => S.cdag (e (Sum.inl i)) * B i + S.c (e (Sum.inl i)) * D i
  have hdouble : (2 : ℂ) • (∑ i : Fin N, T i) * (∑ j : Fin N, T j) =
      (2 : ℂ) • ∑ i : Fin N, D i * B i := by
    calc (2 : ℂ) • (∑ i : Fin N, T i) * (∑ j : Fin N, T j)
        = (∑ i : Fin N, T i) * (∑ j : Fin N, T j) +
          (∑ j : Fin N, T j) * (∑ i : Fin N, T i) := by rw [two_smul, add_mul]
      _ = ∑ i : Fin N, ∑ j : Fin N, (T i * T j + T j * T i) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          conv_lhs => arg 2; rw [Finset.sum_comm]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
      _ = ∑ i : Fin N, ∑ j : Fin N, (if i = j then (2 : ℂ) • (D i * B i) else 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
      _ = ∑ i : Fin N, (2 : ℂ) • (D i * B i) := by simp [Finset.sum_ite_eq]
      _ = (2 : ℂ) • ∑ i : Fin N, D i * B i := by rw [← Finset.smul_sum]
  have hhalf := congr_arg (fun x => ((2 : ℂ)⁻¹) • x) hdouble
  simpa [smul_smul, Algebra.smul_mul_assoc] using hhalf

/-- **Sufficient Matrix Condition for `∑ D_A * B_A = 0`**:
When `q3ᵀ * q1 = 0`, `q4ᵀ * q2 = 0`, `q3ᵀ * q2 + (q4ᵀ * q1)ᵀ = 0`, and `trace (q3ᵀ * q2) = 0`,
the bosonic cross-sum `∑ D_A * B_A` vanishes identically. -/
theorem sum_latticeD_mul_latticeB_eq_zero (S : SuperHeisenbergSurface (2 * N) (2 * N) A)
    {q1 q2 q3 q4 : Matrix (Fin N) (Fin N) ℂ}
    (h31 : q3ᵀ * q1 = 0)
    (h42 : q4ᵀ * q2 = 0)
    (hcross : q3ᵀ * q2 + (q4ᵀ * q1)ᵀ = 0)
    (htr : Matrix.trace (q3ᵀ * q2) = 0) :
    ∑ idx : Fin N, latticeD S q3 q4 idx * latticeB S q1 q2 idx = 0 := by
  let e := sumFinEquivTwoMul N
  have hexpand : ∑ idx : Fin N, latticeD S q3 q4 idx * latticeB S q1 q2 idx =
      (∑ j : Fin N, ∑ k : Fin N, (q3ᵀ * q1) j k • (S.b (e (Sum.inl j)) * S.b (e (Sum.inl k)))) +
      (∑ j : Fin N, ∑ k : Fin N, (q4ᵀ * q2) j k • (S.bdag (e (Sum.inl j)) * S.bdag (e (Sum.inl k)))) +
      (∑ j : Fin N, ∑ k : Fin N, (q3ᵀ * q2 + (q4ᵀ * q1)ᵀ) j k • (S.bdag (e (Sum.inl k)) * S.b (e (Sum.inl j)))) +
      (Matrix.trace (q3ᵀ * q2)) • (1 : A) := by
    have hcomm : ∀ j k : Fin N,
        S.b (e (Sum.inl j)) * S.bdag (e (Sum.inl k)) =
          S.bdag (e (Sum.inl k)) * S.b (e (Sum.inl j)) + (if j = k then (1 : A) else 0) := by
      intro j k
      have h := S.b_bdag_comm (e (Sum.inl j)) (e (Sum.inl k))
      have hjk : e (Sum.inl j) = e (Sum.inl k) ↔ j = k := by simp [e.apply_eq_iff_eq]
      simp only [hjk] at h
      exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
    have hexp : ∀ idx j k : Fin N,
        (q3 idx j • S.b (e (Sum.inl j)) + q4 idx j • S.bdag (e (Sum.inl j))) *
          (q1 idx k • S.b (e (Sum.inl k)) + q2 idx k • S.bdag (e (Sum.inl k))) =
        (q3 idx j * q1 idx k) • (S.b (e (Sum.inl j)) * S.b (e (Sum.inl k))) +
        (q4 idx j * q2 idx k) • (S.bdag (e (Sum.inl j)) * S.bdag (e (Sum.inl k))) +
        (q3 idx j * q2 idx k) • (S.bdag (e (Sum.inl k)) * S.b (e (Sum.inl j))) +
        (q4 idx j * q1 idx k) • (S.bdag (e (Sum.inl j)) * S.b (e (Sum.inl k))) +
        (q3 idx j * q2 idx k) • (if j = k then (1 : A) else 0) := by
      intro idx j k
      have hterm :
          (q3 idx j • S.b (e (Sum.inl j)) + q4 idx j • S.bdag (e (Sum.inl j))) *
            (q1 idx k • S.b (e (Sum.inl k)) + q2 idx k • S.bdag (e (Sum.inl k))) =
          (q3 idx j * q1 idx k) • (S.b (e (Sum.inl j)) * S.b (e (Sum.inl k))) +
          (q3 idx j * q2 idx k) • (S.b (e (Sum.inl j)) * S.bdag (e (Sum.inl k))) +
          (q4 idx j * q1 idx k) • (S.bdag (e (Sum.inl j)) * S.b (e (Sum.inl k))) +
          (q4 idx j * q2 idx k) • (S.bdag (e (Sum.inl j)) * S.bdag (e (Sum.inl k))) := by
        rw [add_mul, mul_add, mul_add]
        simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
        module
      rw [hterm, hcomm j k, smul_add]
      abel
    have hraw :
        (∑ idx : Fin N, latticeD S q3 q4 idx * latticeB S q1 q2 idx) =
        (∑ idx : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (q3 idx j * q1 idx k) • (S.b (e (Sum.inl j)) * S.b (e (Sum.inl k)))) +
        (∑ idx : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (q4 idx j * q2 idx k) • (S.bdag (e (Sum.inl j)) * S.bdag (e (Sum.inl k)))) +
        (∑ idx : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (q3 idx j * q2 idx k) • (S.bdag (e (Sum.inl k)) * S.b (e (Sum.inl j)))) +
        (∑ idx : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (q4 idx j * q1 idx k) • (S.bdag (e (Sum.inl j)) * S.b (e (Sum.inl k)))) +
        (∑ idx : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (q3 idx j * q2 idx k) • (if j = k then (1 : A) else 0)) := by
      unfold latticeD latticeB
      calc (∑ idx : Fin N,
            (∑ j : Fin N, (q3 idx j • S.b (e (Sum.inl j)) + q4 idx j • S.bdag (e (Sum.inl j)))) *
            (∑ k : Fin N, (q1 idx k • S.b (e (Sum.inl k)) + q2 idx k • S.bdag (e (Sum.inl k)))))
          = ∑ idx : Fin N, ∑ j : Fin N, ∑ k : Fin N,
              (q3 idx j • S.b (e (Sum.inl j)) + q4 idx j • S.bdag (e (Sum.inl j))) *
              (q1 idx k • S.b (e (Sum.inl k)) + q2 idx k • S.bdag (e (Sum.inl k))) := by
            refine Finset.sum_congr rfl fun idx _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
        _ = ∑ idx : Fin N, ∑ j : Fin N, ∑ k : Fin N,
              ((q3 idx j * q1 idx k) • (S.b (e (Sum.inl j)) * S.b (e (Sum.inl k))) +
               (q4 idx j * q2 idx k) • (S.bdag (e (Sum.inl j)) * S.bdag (e (Sum.inl k))) +
               (q3 idx j * q2 idx k) • (S.bdag (e (Sum.inl k)) * S.b (e (Sum.inl j))) +
               (q4 idx j * q1 idx k) • (S.bdag (e (Sum.inl j)) * S.b (e (Sum.inl k))) +
               (q3 idx j * q2 idx k) • (if j = k then (1 : A) else 0)) := by
            refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => hexp idx j k
        _ = _ := by simp only [Finset.sum_add_distrib]
    rw [hraw]
    have s1 : (∑ idx : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (q3 idx j * q1 idx k) • (S.b (e (Sum.inl j)) * S.b (e (Sum.inl k)))) =
        ∑ j : Fin N, ∑ k : Fin N, (q3ᵀ * q1) j k • (S.b (e (Sum.inl j)) * S.b (e (Sum.inl k))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_smul]
      simp [Matrix.mul_apply]
    have s2 : (∑ idx : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (q4 idx j * q2 idx k) • (S.bdag (e (Sum.inl j)) * S.bdag (e (Sum.inl k)))) =
        ∑ j : Fin N, ∑ k : Fin N, (q4ᵀ * q2) j k • (S.bdag (e (Sum.inl j)) * S.bdag (e (Sum.inl k))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_smul]
      simp [Matrix.mul_apply]
    have s3 : (∑ idx : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (q3 idx j * q2 idx k) • (S.bdag (e (Sum.inl k)) * S.b (e (Sum.inl j)))) =
        ∑ j : Fin N, ∑ k : Fin N, (q3ᵀ * q2) j k • (S.bdag (e (Sum.inl k)) * S.b (e (Sum.inl j))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_smul]
      simp [Matrix.mul_apply]
    have s4 : (∑ idx : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (q4 idx j * q1 idx k) • (S.bdag (e (Sum.inl j)) * S.b (e (Sum.inl k)))) =
        ∑ j : Fin N, ∑ k : Fin N, (q4ᵀ * q1)ᵀ j k • (S.bdag (e (Sum.inl k)) * S.b (e (Sum.inl j))) := by
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_smul]
      exact congrArg (· • _) (by simp [Matrix.mul_apply, mul_comm])
    have s5 : (∑ idx : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (q3 idx j * q2 idx k) • (if j = k then (1 : A) else 0)) =
        (Matrix.trace (q3ᵀ * q2)) • (1 : A) := by
      simp_rw [smul_ite, smul_zero, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul]
      exact congrArg (· • _) (by simp [Matrix.trace, Matrix.diag, Matrix.mul_apply])
    rw [s1, s2, s3, s4, s5]
    have hcombine :
        (∑ j : Fin N, ∑ k : Fin N, (q3ᵀ * q2) j k • (S.bdag (e (Sum.inl k)) * S.b (e (Sum.inl j)))) +
        (∑ j : Fin N, ∑ k : Fin N, (q4ᵀ * q1)ᵀ j k • (S.bdag (e (Sum.inl k)) * S.b (e (Sum.inl j)))) =
        ∑ j : Fin N, ∑ k : Fin N, (q3ᵀ * q2 + (q4ᵀ * q1)ᵀ) j k • (S.bdag (e (Sum.inl k)) * S.b (e (Sum.inl j))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.add_apply, add_smul]
    rw [← hcombine]
    abel
  rw [hexpand, h31, h42, hcross, htr]
  simp

theorem latticeSupercharge_sq_eq_zero (S : SuperHeisenbergSurface (2 * N) (2 * N) A)
    {q1 q2 q3 q4 : Matrix (Fin N) (Fin N) ℂ}
    (h532 : Eq532Conditions q1 q2 q3 q4)
    (h31 : q3ᵀ * q1 = 0)
    (h42 : q4ᵀ * q2 = 0)
    (hcross : q3ᵀ * q2 + (q4ᵀ * q1)ᵀ = 0)
    (htr : Matrix.trace (q3ᵀ * q2) = 0) :
    latticeSupercharge S q1 q2 q3 q4 * latticeSupercharge S q1 q2 q3 q4 = 0 := by
  rw [latticeSupercharge_sq_eq_sum_DB S h532,
    sum_latticeD_mul_latticeB_eq_zero S h31 h42 hcross htr]

end LatticeSupercharge

/-- **Explicit `N = 1` Fock Counterexample Disproving Eq. (5.32) Sufficiency**:
On `fockSuperHeisenbergSurface 2 2`, choosing `q1 = 1, q3 = 1, q2 = 0, q4 = 0`
satisfies all three Eq. (5.32) conditions (`0ᵀ = 0`, `0ᵀ = 0`, `0 = 0`), yet
`Q^2 = (b₀)^2 ≠ 0` (witnessed on `X 0 ^ 2 ⊗ 1`). -/
theorem eq_5_32_counterexample_fock :
    let S := fockSuperHeisenbergSurface 2 2
    let q1 : Matrix (Fin 1) (Fin 1) ℂ := 1
    let q2 : Matrix (Fin 1) (Fin 1) ℂ := 0
    let q3 : Matrix (Fin 1) (Fin 1) ℂ := 1
    let q4 : Matrix (Fin 1) (Fin 1) ℂ := 0
    Eq532Conditions q1 q2 q3 q4 ∧
      latticeSupercharge S q1 q2 q3 q4 * latticeSupercharge S q1 q2 q3 q4 ≠ 0 := by
  intro S q1 q2 q3 q4
  refine ⟨⟨by simp [q1, q2], by simp [q3, q4], by simp [q1, q2, q3, q4]⟩, ?_⟩
  have hsq := latticeSupercharge_sq_eq_sum_DB S (q1 := q1) (q2 := q2) (q3 := q3) (q4 := q4)
    ⟨by simp [q1, q2], by simp [q3, q4], by simp [q1, q2, q3, q4]⟩
  rw [hsq]
  intro hzero
  let e := sumFinEquivTwoMul 1
  let b0 := S.b (e (Sum.inl 0))
  let bd0 := S.bdag (e (Sum.inl 0))
  have hb_sq : b0 * b0 = 0 := by
    simpa [latticeD, latticeB, q1, q2, q3, q4, e, b0] using hzero
  have hccr : b0 * bd0 = bd0 * b0 + 1 := by
    have h := S.b_bdag_comm (e (Sum.inl 0)) (e (Sum.inl 0))
    simp only [↓reduceIte] at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have hstep1 : b0 * (bd0 * bd0) = (bd0 * bd0) * b0 + (2 : ℂ) • bd0 := by
    calc b0 * (bd0 * bd0) = (b0 * bd0) * bd0 := by noncomm_ring
      _ = (bd0 * b0 + 1) * bd0 := by rw [hccr]
      _ = bd0 * (b0 * bd0) + bd0 := by noncomm_ring
      _ = bd0 * (bd0 * b0 + 1) + bd0 := by rw [hccr]
      _ = (bd0 * bd0) * b0 + (2 : ℂ) • bd0 := by rw [two_smul]; noncomm_ring
  have hstep2 : (4 : ℂ) • (bd0 * b0) + (2 : ℂ) • (1 : Module.End ℂ (FockSpace 2 2)) = 0 := by
    have h0 : b0 * (b0 * (bd0 * bd0)) = 0 := by
      calc b0 * (b0 * (bd0 * bd0)) = (b0 * b0) * (bd0 * bd0) := by noncomm_ring
        _ = 0 := by rw [hb_sq, zero_mul]
    rw [hstep1] at h0
    have h1 : b0 * ((bd0 * bd0) * b0 + (2 : ℂ) • bd0) =
        (4 : ℂ) • (bd0 * b0) + (2 : ℂ) • 1 := by
      calc b0 * ((bd0 * bd0) * b0 + (2 : ℂ) • bd0)
          = (b0 * (bd0 * bd0)) * b0 + (2 : ℂ) • (b0 * bd0) := by
            rw [mul_add, Algebra.mul_smul_comm, ← mul_assoc]
        _ = ((bd0 * bd0) * b0 + (2 : ℂ) • bd0) * b0 + (2 : ℂ) • (bd0 * b0 + 1) := by
            rw [hstep1, hccr]
        _ = (bd0 * bd0) * (b0 * b0) + (2 : ℂ) • (bd0 * b0) + (2 : ℂ) • (bd0 * b0) + (2 : ℂ) • 1 := by
            rw [add_mul, Algebra.smul_mul_assoc, smul_add]; noncomm_ring
        _ = (4 : ℂ) • (bd0 * b0) + (2 : ℂ) • 1 := by
            rw [hb_sq, mul_zero, zero_add]
            module
    exact h1.symm.trans h0
  have h4b : (4 : ℂ) • b0 = 0 := by
    have hcomm : b0 * ((4 : ℂ) • (bd0 * b0) + (2 : ℂ) • 1) -
        ((4 : ℂ) • (bd0 * b0) + (2 : ℂ) • 1) * b0 = 0 := by
      rw [hstep2, mul_zero, zero_mul]
      exact sub_self (0 : Module.End ℂ (FockSpace 2 2))
    have hexp : b0 * ((4 : ℂ) • (bd0 * b0) + (2 : ℂ) • 1) -
        ((4 : ℂ) • (bd0 * b0) + (2 : ℂ) • 1) * b0 = (4 : ℂ) • b0 := by
      calc b0 * ((4 : ℂ) • (bd0 * b0) + (2 : ℂ) • 1) -
            ((4 : ℂ) • (bd0 * b0) + (2 : ℂ) • 1) * b0
          = (4 : ℂ) • (b0 * bd0 * b0 - bd0 * (b0 * b0)) := by
            simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
              mul_one, one_mul, mul_assoc]
            module
        _ = (4 : ℂ) • ((bd0 * b0 + 1) * b0 - bd0 * 0) := by rw [hccr, hb_sq]
        _ = (4 : ℂ) • (bd0 * (b0 * b0) + b0) := by noncomm_ring
        _ = (4 : ℂ) • b0 := by rw [hb_sq, mul_zero, zero_add]
    exact hexp.symm.trans hcomm
  have hb0 : b0 = 0 := by
    have := congr_arg ((4 : ℂ)⁻¹ • ·) h4b
    simpa [smul_smul] using this
  have h10 : (1 : Module.End ℂ (FockSpace 2 2)) = 0 := by
    have h := hccr
    rw [hb0, zero_mul, mul_zero, zero_add] at h
    exact h.symm
  have hv : (1 : Module.End ℂ (FockSpace 2 2))
      ((1 : MvPolynomial (Fin 2) ℂ) ⊗ₜ[ℂ] (1 : CliffordAlgebra 0)) = 0 := by
    rw [h10, LinearMap.zero_apply]
  rw [Module.End.one_apply] at hv
  let φ : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] ℂ :=
    (MvPolynomial.aeval (0 : Fin 2 → ℂ)).toLinearMap
  let ψ : CliffordAlgebra (0 : QuadraticForm ℂ (Fin 2 → ℂ)) →ₗ[ℂ] ℂ :=
    (CliffordAlgebra.lift (0 : QuadraticForm ℂ (Fin 2 → ℂ)) ⟨0, by intro; simp⟩).toLinearMap
  have hmap := congr_arg (TensorProduct.AlgebraTensorModule.map φ ψ) hv
  simp [φ, ψ] at hmap

/-! ## 2. Bose–Fermi Quartic Compensation, Feshbach Determinant, & Invariance Families (Sec. 5.1.2, 5.2) -/

/-- Fermionic quadratic block `h_f(q) = q * Z * qᴴ`. -/
def h_f {N : ℕ} (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  q * Zmat N * qᴴ

/-- Bosonic quadratic block `h_b(q) = qᴴ * q`. -/
def h_b {N : ℕ} (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  qᴴ * q

/-- Total decoupled Bose–Fermi quadratic matrix `h_tot = diag(h_b, h_f)`. -/
def h_tot {N : ℕ} (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    Matrix ((Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N)) ((Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N)) ℂ :=
  Matrix.fromBlocks (h_b q) 0 0 (h_f q)

theorem h_f_hermitian {N : ℕ} (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    (h_f q)ᴴ = h_f q := by
  unfold h_f
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Zmat_conjTranspose, Matrix.mul_assoc]

theorem h_b_hermitian {N : ℕ} (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    (h_b q)ᴴ = h_b q := by
  unfold h_b
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem h_tot_hermitian {N : ℕ} (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    (h_tot q)ᴴ = h_tot q := by
  unfold h_tot
  rw [Matrix.fromBlocks_conjTranspose, h_b_hermitian, h_f_hermitian]
  simp

theorem h_b_det {N : ℕ} (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    (h_b q).det = star q.det * q.det := by
  unfold h_b
  rw [Matrix.det_mul, Matrix.det_conjTranspose]

theorem h_f_det {N : ℕ} (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    (h_f q).det = (-1 : ℂ) ^ N * (q.det * star q.det) := by
  unfold h_f
  rw [Matrix.det_mul, Matrix.det_mul, Zmat_det, Matrix.det_conjTranspose]
  ring

/-- **Bose–Fermi Block Determinant Law**:
`det h_tot = (-1)^N * |det q|^4`. -/
theorem h_tot_det {N : ℕ} (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    (h_tot q).det = (-1 : ℂ) ^ N * (q.det * star q.det) ^ 2 := by
  unfold h_tot
  rw [Matrix.det_fromBlocks_zero₂₁, h_b_det, h_f_det]
  ring

/-- Connection to `FeshbachSchurTripotentBridge.feshbach_det_eq_schur_mul_P` for invertible `q`. -/
theorem h_tot_det_via_feshbach {N : ℕ} (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (hq : q.det ≠ 0) :
    let R_PP := (h_f q)⁻¹
    (h_tot q).det = (feshbachEffectiveH (h_b q) 0 R_PP 0).det * (h_f q).det ∧
    (h_tot q).det = (-1 : ℂ) ^ N * (q.det * star q.det) ^ 2 := by
  intro R_PP
  have hdet_ne : (h_f q).det ≠ 0 := by
    rw [h_f_det]
    exact mul_ne_zero (pow_ne_zero N (by norm_num))
      (mul_ne_zero hq (star_ne_zero.mpr hq))
  have hinv : IsUnit (h_f q).det := Ne.isUnit hdet_ne
  have hR_left : R_PP * h_f q = 1 := Matrix.nonsing_inv_mul (h_f q) hinv
  have hR_right : h_f q * R_PP = 1 := Matrix.mul_nonsing_inv (h_f q) hinv
  refine ⟨?_, h_tot_det q⟩
  exact feshbach_det_eq_schur_mul_P (h_b q) 0 0 (h_f q) R_PP hR_left hR_right

/-- **`N = 1` Four-Fold Massless Degeneracy**: at the Dirac point `q = 0`, all 4
modes of `h_tot` are zero modes. -/
theorem n1_fourfold_zero_mode :
    ∀ v : (Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1) → ℂ,
      h_tot (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) *ᵥ v = 0 := by
  intro v
  have h0 : h_tot (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) = 0 := by
    simp [h_tot, h_b, h_f, Matrix.fromBlocks_zero]
  rw [h0, Matrix.zero_mulVec]

/-- Gauge equivariance of `h_b` and `h_f` under `(U_L, U_R)` with `U_Lᴴ * U_L = 1` and
`U_Rᴴ * Z * U_R = Z`. -/
theorem bosonic_fermionic_gauge_equivariance {N : ℕ}
    (q U_L U_R : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (hUL : U_Lᴴ * U_L = 1)
    (hUR_Z : U_Rᴴ * Zmat N * U_R = Zmat N) :
    h_b (U_L * q * U_Rᴴ) = U_R * h_b q * U_Rᴴ ∧
    h_f (U_L * q * U_Rᴴ) = U_L * h_f q * U_Lᴴ := by
  constructor
  · unfold h_b
    calc (U_L * q * U_Rᴴ)ᴴ * (U_L * q * U_Rᴴ)
        = U_R * qᴴ * (U_Lᴴ * U_L) * q * U_Rᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = U_R * (qᴴ * q) * U_Rᴴ := by
          rw [hUL, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  · unfold h_f
    calc (U_L * q * U_Rᴴ) * Zmat N * (U_L * q * U_Rᴴ)ᴴ
        = U_L * q * (U_Rᴴ * Zmat N * U_R) * qᴴ * U_Lᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = U_L * (q * Zmat N * qᴴ) * U_Lᴴ := by
          rw [hUR_Z]
          simp only [Matrix.mul_assoc]

/-- **Coupling Invariance Families I & II**:
Any block-diagonal `U_R = diag(U₁, U₂)` with `U₁, U₂` unitary preserves `Zmat N` (`U_Rᴴ * Z * U_R = Z`).
When `U_L * q = q * U_R` (including Family I `U_L = U_R = diag(U, U)` and Family II
block-diagonal `∏ U(n_i)`), `U_L * q * U_Rᴴ = q`, leaving `h_b` and `h_f` invariant. -/
theorem block_diag_preserves_Zmat {N : ℕ}
    (U1 U2 : Matrix (Fin N) (Fin N) ℂ)
    (hU1 : U1ᴴ * U1 = 1) (hU2 : U2ᴴ * U2 = 1) :
    let U_R := Matrix.fromBlocks U1 0 0 U2
    U_Rᴴ * Zmat N * U_R = Zmat N := by
  intro U_R
  unfold U_R Zmat
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [hU1, hU2]

theorem coupling_invariance_family_I_II {N : ℕ}
    (q U_L U_R : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (hinter : U_L * q = q * U_R) (hUR : U_R * U_Rᴴ = 1) :
    U_L * q * U_Rᴴ = q := by
  calc U_L * q * U_Rᴴ = q * (U_R * U_Rᴴ) := by rw [hinter, Matrix.mul_assoc]
    _ = q := by rw [hUR, Matrix.mul_one]

/-- **Coupling Invariance Family III (Non-diagonal `U(1,1) ⊗ I_N` / `U(N,N)` preservation)**:
A non-diagonal 2-block transformation `U_R = [[μ • 1, ρ • 1], [ς • 1, ν • 1]]` satisfies
`U_Rᴴ * Z * U_R = Z` when `|μ|^2 - |ς|^2 = 1`, `|ν|^2 - |ρ|^2 = 1`, `star μ * ρ = star ς * ν`,
and unitary `(μ, ρ, ς, ν)` intertwines scalar `q = c • 1`. -/
theorem family_III_nondiag_Z_invariance {N : ℕ} (μ ρ ς ν : ℂ)
    (h1 : star μ * μ - star ς * ς = 1)
    (h2 : star ν * ν - star ρ * ρ = 1)
    (h12 : star μ * ρ - star ς * ν = 0) :
    let U_R : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
      Matrix.fromBlocks (μ • 1) (ρ • 1) (ς • 1) (ν • 1)
    U_Rᴴ * Zmat N * U_R = Zmat N := by
  intro U_R
  unfold U_R Zmat
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have h21 : star ρ * μ - star ν * ς = 0 := by
    have := congr_arg star h12
    simpa [star_sub, star_mul, star_star, mul_comm] using this
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.mul_apply, Matrix.one_apply]
  · by_cases hij : i = j
    · subst hij
      simpa [← sub_eq_add_neg, mul_comm] using h1
    · simp [hij]
  · by_cases hij : i = j
    · subst hij
      simpa only [ite_true, ← sub_eq_add_neg, Complex.star_def, mul_comm] using h12
    · simp [hij]
  · by_cases hij : i = j
    · subst hij
      simpa only [ite_true, ← sub_eq_add_neg, Complex.star_def, mul_comm] using h21
    · simp [hij]
  · by_cases hij : i = j
    · subst hij
      have h2' : star ρ * ρ - star ν * ν = -1 := by
        calc star ρ * ρ - star ν * ν = -(star ν * ν - star ρ * ρ) := by ring
          _ = -1 := by rw [h2]
      simpa only [ite_true, ← sub_eq_add_neg, Complex.star_def, mul_comm] using h2'
    · simp [hij]

/-! ## 3. Spinless TPC Symmetries, Eq. (6.7) Sign Correction, Sylvester, AZClass, & MacMahon (Sec. 6) -/

section SpinlessTPC

variable {N : ℕ} {K : Type*} (negK : K → K)

/-- Spinless time-reversal symmetry on momentum coupling `q : K → ...`: `q(k)* = q(-k)`. -/
def HasSpinlessT (q : K → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) : Prop :=
  ∀ k, (q k).map star = q (negK k)

/-- Spinless particle-hole symmetry on `q`: `X * q(k)* * X = q(-k)`. -/
def HasSpinlessP (q : K → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) : Prop :=
  ∀ k, Xmat N * (q k).map star * Xmat N = q (negK k)

/-- Spinless chiral (sublattice) symmetry on `q`: `X * q(k) * X = q(k)`. -/
def HasSpinlessC (q : K → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) : Prop :=
  ∀ k, Xmat N * q k * Xmat N = q k

/-- Induced spinless TPC laws on `h_f`, `h_b`, and `Z * h_b`.
**Error catch (Eq. 6.7)**: under `C` (`X q_k X = q_k`), `h_f` and `Z * h_b` flip sign (`-`),
whereas `h_b` stays positive (`+ h_b`)! -/
theorem tpc_induced_on_hf_hb_Zhb
    (q : K → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    (HasSpinlessT negK q → ∀ k,
      (h_f (q k)).map star = h_f (q (negK k)) ∧
      (h_b (q k)).map star = h_b (q (negK k)) ∧
      (Zmat N * h_b (q k)).map star = Zmat N * h_b (q (negK k))) ∧
    (HasSpinlessP negK q → ∀ k,
      Xmat N * (h_f (q k)).map star * Xmat N = - h_f (q (negK k)) ∧
      Xmat N * (h_b (q k)).map star * Xmat N = h_b (q (negK k)) ∧
      Xmat N * (Zmat N * h_b (q k)).map star * Xmat N = - (Zmat N * h_b (q (negK k)))) ∧
    (HasSpinlessC q → ∀ k,
      Xmat N * h_f (q k) * Xmat N = - h_f (q k) ∧
      Xmat N * h_b (q k) * Xmat N = h_b (q k) ∧
      Xmat N * (Zmat N * h_b (q k)) * Xmat N = - (Zmat N * h_b (q k))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hT k
    have hq : (q k).map star = q (negK k) := hT k
    have hqh : ((q k)ᴴ).map star = (q (negK k))ᴴ := by
      rw [matMapStar_conjTranspose, hq]
    refine ⟨?_, ?_, ?_⟩
    · unfold h_f
      rw [matMapStar_mul, matMapStar_mul, Zmat_map_star, hq, hqh]
    · unfold h_b
      rw [matMapStar_mul, hqh, hq]
    · rw [matMapStar_mul, Zmat_map_star, show (h_b (q k)).map star = h_b (q (negK k)) from by
        unfold h_b; rw [matMapStar_mul, hqh, hq]]
  · intro hP k
    have hq : Xmat N * (q k).map star * Xmat N = q (negK k) := hP k
    have hqh : Xmat N * ((q k)ᴴ).map star * Xmat N = (q (negK k))ᴴ := by
      calc Xmat N * ((q k)ᴴ).map star * Xmat N
          = (Xmat N * (q k).map star * Xmat N)ᴴ := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              Xmat_conjTranspose, matMapStar_conjTranspose,
              Matrix.mul_assoc]
        _ = (q (negK k))ᴴ := by rw [hq]
    have hX2 := Xmat_mul_Xmat N
    have hhb : Xmat N * (h_b (q k)).map star * Xmat N = h_b (q (negK k)) := by
      unfold h_b
      rw [matMapStar_mul, ← hqh, ← hq]
      generalize Xmat N = X at hX2 ⊢
      generalize ((q k)ᴴ).map star = A
      generalize (q k).map star = B
      calc X * (A * B) * X
          = X * A * (X * X) * B * X := by rw [hX2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (X * A * X) * (X * B * X) := by simp only [Matrix.mul_assoc]
    have hXZ := Xmat_conj_Zmat N
    refine ⟨?_, hhb, ?_⟩
    · unfold h_f
      rw [matMapStar_mul, matMapStar_mul, Zmat_map_star, ← hqh, ← hq]
      have hmid : (Xmat N * (q k).map star * Xmat N) * (Xmat N * Zmat N * Xmat N) *
          (Xmat N * ((q k)ᴴ).map star * Xmat N) =
          Xmat N * ((q k).map star * Zmat N * ((q k)ᴴ).map star) * Xmat N := by
        generalize Xmat N = X at hX2 ⊢
        generalize (q k).map star = A
        generalize ((q k)ᴴ).map star = B
        generalize Zmat N = Z
        calc (X * A * X) * (X * Z * X) * (X * B * X)
            = X * A * (X * X) * Z * (X * X) * B * X := by simp only [Matrix.mul_assoc]
          _ = X * (A * Z * B) * X := by rw [hX2, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hXZ] at hmid
      simpa [Matrix.mul_neg, Matrix.neg_mul] using hmid.symm
    · rw [matMapStar_mul, Zmat_map_star, ← hhb]
      have hmid : (Xmat N * Zmat N * Xmat N) * (Xmat N * (h_b (q k)).map star * Xmat N) =
          Xmat N * (Zmat N * (h_b (q k)).map star) * Xmat N := by
        generalize Xmat N = X at hX2 ⊢
        generalize Zmat N = Z
        generalize (h_b (q k)).map star = B
        calc (X * Z * X) * (X * B * X)
            = X * Z * (X * X) * B * X := by simp only [Matrix.mul_assoc]
          _ = X * (Z * B) * X := by rw [hX2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hXZ] at hmid
      simpa [Matrix.mul_neg, Matrix.neg_mul] using hmid.symm
  · intro hC k
    have hq : Xmat N * q k * Xmat N = q k := hC k
    have hqh : Xmat N * (q k)ᴴ * Xmat N = (q k)ᴴ := by
      calc Xmat N * (q k)ᴴ * Xmat N = (Xmat N * q k * Xmat N)ᴴ := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              Xmat_conjTranspose, Matrix.mul_assoc]
        _ = (q k)ᴴ := by rw [hq]
    have hX2 := Xmat_mul_Xmat N
    have hXZ := Xmat_conj_Zmat N
    have hhb : Xmat N * h_b (q k) * Xmat N = h_b (q k) := by
      unfold h_b
      calc Xmat N * ((q k)ᴴ * q k) * Xmat N
          = (Xmat N * (q k)ᴴ * Xmat N) * (Xmat N * q k * Xmat N) := by
            generalize Xmat N = X at hX2 ⊢
            generalize (q k)ᴴ = A
            generalize q k = B
            calc X * (A * B) * X
                = X * A * (X * X) * B * X := by rw [hX2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = (X * A * X) * (X * B * X) := by simp only [Matrix.mul_assoc]
        _ = (q k)ᴴ * q k := by rw [hqh, hq]
    refine ⟨?_, hhb, ?_⟩
    · unfold h_f
      have hmid : (Xmat N * q k * Xmat N) * (Xmat N * Zmat N * Xmat N) *
          (Xmat N * (q k)ᴴ * Xmat N) =
          Xmat N * (q k * Zmat N * (q k)ᴴ) * Xmat N := by
        have hgen : ∀ (X A Z B : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ),
            X * X = 1 → (X * A * X) * (X * Z * X) * (X * B * X) = X * (A * Z * B) * X := by
          intro X A Z B h
          calc (X * A * X) * (X * Z * X) * (X * B * X)
              = X * A * (X * X) * Z * (X * X) * B * X := by simp only [Matrix.mul_assoc]
            _ = X * (A * Z * B) * X := by rw [h, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        exact hgen _ _ _ _ hX2
      rw [hXZ, hq, hqh] at hmid
      calc Xmat N * (q k * Zmat N * (q k)ᴴ) * Xmat N
          = (q k) * (-Zmat N) * (q k)ᴴ := by rw [← hmid]
        _ = -(q k * Zmat N * (q k)ᴴ) := by simp [Matrix.mul_neg, Matrix.neg_mul]
    · have hmid : (Xmat N * Zmat N * Xmat N) * (Xmat N * h_b (q k) * Xmat N) =
          Xmat N * (Zmat N * h_b (q k)) * Xmat N := by
        have hgen : ∀ (X Z B : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ),
            X * X = 1 → (X * Z * X) * (X * B * X) = X * (Z * B) * X := by
          intro X Z B h
          calc (X * Z * X) * (X * B * X)
              = X * Z * (X * X) * B * X := by simp only [Matrix.mul_assoc]
            _ = X * (Z * B) * X := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        exact hgen _ _ _ hX2
      rw [hXZ, hhb] at hmid
      exact hmid.symm.trans (Matrix.neg_mul _ _)

end SpinlessTPC

/-- **Explicit Counterexample Catching the Eq. (6.7) `C`-line Sign Typo**:
For `q = 1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ`, `X q X = q`, and
`X * h_b q * X = + h_b q ≠ - h_b q`, proving that the minus sign in Eq. (6.7) applies
to `Z * h_b` and `h_f`, not to un-signed `h_b`. -/
theorem eq_6_7_hb_sign_counterexample :
    let q : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := 1
    Xmat 1 * q * Xmat 1 = q ∧
    Xmat 1 * h_b q * Xmat 1 ≠ - h_b q := by
  intro q
  refine ⟨by simp [q], ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h (Sum.inl 0)) (Sum.inl 0)
  simp [q, h_b] at h00
  norm_num at h00

/-- **Sylvester Charpoly / Isospectrality Theorem**:
`h_f(q) = q * Z * qᴴ` and `Z * h_b(q) = Z * qᴴ * q` have the exact same characteristic
polynomial (same nonzero spectrum). -/
theorem hf_charpoly_eq_Z_mul_hb {N : ℕ} (q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    (h_f q).charpoly = (Zmat N * h_b q).charpoly := by
  unfold h_f h_b
  rw [Matrix.mul_assoc q (Zmat N) qᴴ, Matrix.charpoly_mul_comm, Matrix.mul_assoc]

/-! ### Pauli Decomposition Eq. (5.27) for `N = 1` -/

def σ₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := Matrix.fromBlocks 1 0 0 1
def σ₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := Xmat 1
def σ₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := Matrix.fromBlocks 0 (-Complex.I • 1) (Complex.I • 1) 0
def σ₃ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := Zmat 1

theorem pauli_expansion_unique (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) :
    M = ((M (Sum.inl 0) (Sum.inl 0) + M (Sum.inr 0) (Sum.inr 0)) / 2) • σ₀ +
        ((M (Sum.inl 0) (Sum.inr 0) + M (Sum.inr 0) (Sum.inl 0)) / 2) • σ₁ +
        ((Complex.I * (M (Sum.inl 0) (Sum.inr 0) - M (Sum.inr 0) (Sum.inl 0))) / 2) • σ₂ +
        ((M (Sum.inl 0) (Sum.inl 0) - M (Sum.inr 0) (Sum.inr 0)) / 2) • σ₃ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [σ₀, σ₁, σ₂, σ₃, Xmat, Zmat] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-! ### Altland–Zirnbauer Classification of Spinless TPC Classes & MacMahon Count -/

/-- Spinless Altland–Zirnbauer class determined by `(hasT, hasP, hasC)`:
connects directly to `AltlandZirnbauerKTheoryBridge.AZClass`. -/
def spinlessAZClass (hasT hasP hasC : Bool) : AZClass :=
  match hasT, hasP, hasC with
  | false, false, false => .A
  | false, false, true  => .AIII
  | true,  false, _     => .AI
  | false, true,  _     => .D
  | true,  true,  _     => .BDI

theorem spinlessAZClass_isValid (hasT hasP hasC : Bool) :
    (azSignature (spinlessAZClass hasT hasP hasC)).IsValid :=
  azSignature_isValid _

theorem spinlessAZClass_signatures :
    azSignature (spinlessAZClass false false false) = ⟨.absent, .absent, false⟩ ∧
    azSignature (spinlessAZClass false false true)  = ⟨.absent, .absent, true⟩ ∧
    azSignature (spinlessAZClass true  false false) = ⟨.plus,   .absent, false⟩ ∧
    azSignature (spinlessAZClass false true  false) = ⟨.absent, .plus,   false⟩ ∧
    azSignature (spinlessAZClass true  true  true)  = ⟨.plus,   .plus,   true⟩ := by
  decide

/-- **MacMahon Partition Sector Count & Generating Function**:
Each of the `2` chirality sectors (`+` / `-`) carries `Nat.card (Nat.Partition N)`
partition states, giving `2 * Nat.card (Nat.Partition N)` total states and matching
Mathlib's Euler/MacMahon product generating function `Nat.Partition.hasProd_genFun`. -/
theorem macMahon_sector_count (N : ℕ) :
    Nat.card (Bool × Nat.Partition N) = 2 * Nat.card (Nat.Partition N) := by
  rw [Nat.card_prod, show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card, Fintype.card_bool]]

theorem macMahon_partition_genFun {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasProd (fun i : ℕ => (1 - x ^ (i + 1))⁻¹)
      (∑' n : ℕ, (Nat.card (Nat.Partition n) : ℝ) * x ^ n) := by
  have h1sub_pos : ∀ i : ℕ, 0 < 1 - x ^ (i + 1) := fun i =>
    sub_pos.mpr (pow_lt_one₀ hx0 hx1 (Nat.succ_ne_zero i))
  have hterm_ge1 : ∀ i : ℕ, 1 ≤ (1 - x ^ (i + 1))⁻¹ := fun i => by
    rw [one_le_inv₀ (h1sub_pos i)]
    linarith [pow_nonneg hx0 (i + 1)]
  -- For any M, encode partitions with all parts ≤ M by multiplicity vectors f : Fin M → ℕ.
  let wt (M : ℕ) (f : Fin M → ℕ) : ℕ := ∑ i : Fin M, (i.1 + 1) * f i
  have hfin_prod : ∀ M : ℕ,
      ∏ i ∈ Finset.range M, (1 - x ^ (i + 1))⁻¹ = ∑' f : Fin M → ℕ, x ^ wt M f ∧
      Summable (fun f : Fin M → ℕ => x ^ wt M f) := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty]
      have hwt : ∀ f : Fin 0 → ℕ, x ^ wt 0 f = 1 := fun _ => by simp [wt]
      constructor
      · rw [tsum_congr hwt, tsum_fintype]
        simp
      · exact (hasSum_fintype _).summable
    | succ M ih =>
      rcases ih with ⟨hprod_eq, hsum_M⟩
      have hgeo : HasSum (fun c : ℕ => (x ^ (M + 1)) ^ c) (1 - x ^ (M + 1))⁻¹ :=
        hasSum_geometric_of_lt_one (pow_nonneg hx0 _) (pow_lt_one₀ hx0 hx1 (Nat.succ_ne_zero M))
      have hsum_geo : Summable (fun c : ℕ => (x ^ (M + 1)) ^ c) := hgeo.summable
      let e : (Fin M → ℕ) × ℕ ≃ (Fin (M + 1) → ℕ) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun g => (Fin.init g, g (Fin.last M))
          left_inv := fun ⟨f, c⟩ => by ext i <;> simp [Fin.init, Fin.snoc_castSucc, Fin.snoc_last]
          right_inv := fun g => Fin.snoc_init_self g }
      have hwt_e : ∀ p : (Fin M → ℕ) × ℕ,
          x ^ wt (M + 1) (e p) = x ^ wt M p.1 * (x ^ (M + 1)) ^ p.2 := by
        intro ⟨f, c⟩
        change x ^ (∑ i : Fin (M + 1), (i.1 + 1) * Fin.snoc (α := fun _ => ℕ) f c i) =
          x ^ (∑ i : Fin M, (i.1 + 1) * f i) * (x ^ (M + 1)) ^ c
        rw [Fin.sum_univ_castSucc, Fin.snoc_last]
        simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.val_last, pow_add, pow_mul]
      have hsp : Summable (fun p : (Fin M → ℕ) × ℕ => x ^ wt M p.1 * (x ^ (M + 1)) ^ p.2) :=
        hsum_M.mul_of_nonneg hsum_geo (fun f => pow_nonneg hx0 (wt M f))
          (fun c => pow_nonneg (pow_nonneg hx0 (M + 1)) c)
      have hpair :
          Summable (fun p : (Fin M → ℕ) × ℕ => x ^ wt M p.1 * (x ^ (M + 1)) ^ p.2) ∧
          (∑' f : Fin M → ℕ, x ^ wt M f) * (∑' c : ℕ, (x ^ (M + 1)) ^ c) =
            ∑' p : (Fin M → ℕ) × ℕ, x ^ wt M p.1 * (x ^ (M + 1)) ^ p.2 :=
        ⟨hsp, hsum_M.tsum_mul_tsum hsum_geo hsp⟩
      have hsum_succ : Summable (fun g : Fin (M + 1) → ℕ => x ^ wt (M + 1) g) := by
        rw [← e.summable_iff]
        simpa [Function.comp_def, hwt_e] using hpair.1
      constructor
      · rw [Finset.prod_range_succ, hprod_eq, ← hgeo.tsum_eq]
        rw [← e.tsum_eq]
        simp_rw [hwt_e]
        exact hpair.2
      · exact hsum_succ
  -- Upper bound on partial products: ∏_{i < M} (1 - x^(i+1))⁻¹ ≤ exp(∑' i, x^(i+1) / (1 - x))
  have hbound : ∃ B : ℝ, ∀ M : ℕ, ∏ i ∈ Finset.range M, (1 - x ^ (i + 1))⁻¹ ≤ B := by
    refine ⟨Real.exp (x / (1 - x) ^ 2), fun M => ?_⟩
    have hstep : ∀ i : ℕ, (1 - x ^ (i + 1))⁻¹ ≤ Real.exp (x ^ (i + 1) / (1 - x)) := by
      intro i
      have hpos : 0 < 1 - x ^ (i + 1) := h1sub_pos i
      have hpow_le : x ^ (i + 1) ≤ x := by
        calc x ^ (i + 1) = x ^ i * x := pow_succ x i
          _ ≤ 1 * x := mul_le_mul_of_nonneg_right (pow_le_one₀ hx0 hx1.le) hx0
          _ = x := one_mul x
      have hle : (1 - x ^ (i + 1))⁻¹ ≤ 1 + x ^ (i + 1) / (1 - x) := by
        have h1 : (1 - x ^ (i + 1))⁻¹ = 1 + x ^ (i + 1) / (1 - x ^ (i + 1)) := by
          field_simp [hpos.ne']; ring
        rw [h1]
        gcongr
      exact hle.trans (by rw [add_comm]; exact Real.add_one_le_exp _)
    calc ∏ i ∈ Finset.range M, (1 - x ^ (i + 1))⁻¹
        ≤ ∏ i ∈ Finset.range M, Real.exp (x ^ (i + 1) / (1 - x)) := by
          refine Finset.prod_le_prod₀ (fun i _ => inv_nonneg.mpr (h1sub_pos i).le) (fun i _ => hstep i)
      _ = Real.exp (∑ i ∈ Finset.range M, x ^ (i + 1) / (1 - x)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (x / (1 - x) ^ 2) := by
          apply Real.exp_le_exp.mpr
          have h1x : 0 < 1 - x := sub_pos.mpr hx1
          rw [← Finset.sum_div]
          calc (∑ i ∈ Finset.range M, x ^ (i + 1)) / (1 - x)
              = (x * ∑ i ∈ Finset.range M, x ^ i) / (1 - x) := by
                congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']
            _ ≤ (x * (1 - x)⁻¹) / (1 - x) := by
                gcongr
                have hgs := hasSum_geometric_of_lt_one hx0 hx1
                exact hgs.summable.sum_le_tsum (Finset.range M) (fun i _ => pow_nonneg hx0 i)
                  |>.trans_eq hgs.tsum_eq
            _ = x / (1 - x) ^ 2 := by field_simp [h1x.ne']
  -- Injection from partitions with parts ≤ M into (Fin M → ℕ) preserving weight, and vice versa.
  let toPart (M : ℕ) (f : Fin M → ℕ) : Nat.Partition (wt M f) :=
    { parts := ∑ i : Fin M, Multiset.replicate (f i) (i.1 + 1)
      parts_pos := by
        intro m hm
        rw [Multiset.mem_sum] at hm
        rcases hm with ⟨i, _, hi⟩
        rw [Multiset.eq_of_mem_replicate hi]
        exact Nat.succ_pos i.1
      parts_sum := by
        simp only [Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul, wt]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _ }
  have htoPart_inj : ∀ M : ℕ, Function.Injective (fun f : Fin M → ℕ => (⟨wt M f, toPart M f⟩ : Σ n, Nat.Partition n)) := by
    intro M f g hfg
    have hparts : (toPart M f).parts = (toPart M g).parts := by
      have := congrArg (fun s : Σ n, Nat.Partition n => s.2.parts) hfg
      simpa using this
    funext i
    have hc := congrArg (Multiset.count (i.1 + 1)) hparts
    simp only [toPart, Multiset.count_sum', Multiset.count_replicate] at hc
    have hsimp : ∀ h : Fin M → ℕ,
        ∑ j : Fin M, (if j.1 + 1 = i.1 + 1 then h j else 0) = h i := fun h => by
      rw [Finset.sum_eq_single i]
      · exact if_pos rfl
      · intro j _ hji; exact if_neg (fun he => hji (Fin.ext (Nat.succ.inj he)))
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    exact (hsimp f).symm.trans (hc.trans (hsimp g))
  let fromPart (M n : ℕ) (p : Nat.Partition n) (hp : ∀ m ∈ p.parts, m ≤ M) :
      { f : Fin M → ℕ // wt M f = n } :=
    ⟨fun i => p.parts.count (i.1 + 1), by
      have hsum : (∑ i : Fin M, (i.1 + 1) * p.parts.count (i.1 + 1)) = p.parts.sum := by
        have hdecomp : p.parts = ∑ i : Fin M, Multiset.replicate (p.parts.count (i.1 + 1)) (i.1 + 1) := by
          ext m
          simp only [Multiset.count_sum', Multiset.count_replicate]
          by_cases hm : m ∈ p.parts
          · have hm_pos : 0 < m := p.parts_pos hm
            have hm_le : m ≤ M := hp m hm
            let idx : Fin M := ⟨m - 1, by omega⟩
            rw [Finset.sum_eq_single idx]
            · simp [idx, Nat.sub_add_cancel hm_pos]
            · intro j _ hji
              simp [show j.1 + 1 ≠ m from fun he => hji (Fin.ext (by dsimp only [idx]; omega))]
            · intro h; exact (h (Finset.mem_univ idx)).elim
          · rw [Multiset.count_eq_zero.mpr hm]
            symm
            apply Finset.sum_eq_zero
            intro j _
            split_ifs with hj
            · rw [hj]; exact Multiset.count_eq_zero.mpr hm
            · rfl
        conv_rhs => rw [hdecomp]
        simp only [Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      exact hsum.trans p.parts_sum⟩
  -- For every finite set of n ∈ range M, ∑_{n < M} p(n) * x^n ≤ ∏_{i < M} (1 - x^(i+1))⁻¹.
  have hsum_le_prod : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, (Nat.card (Nat.Partition n) : ℝ) * x ^ n ≤
        ∏ i ∈ Finset.range M, (1 - x ^ (i + 1))⁻¹ := by
    intro M
    rw [(hfin_prod M).1]
    have hsum_M := (hfin_prod M).2
    letI : ∀ n, Fintype (Nat.Partition n) := fun n => Fintype.ofFinite _
    let S : Finset (Σ n, Nat.Partition n) := (Finset.range M).sigma (fun n => Finset.univ)
    let g : (Σ n, Nat.Partition n) → (Fin M → ℕ) := fun ⟨n, p⟩ =>
      if h : n < M then
        (fromPart M n p (fun m hm => by
          have := Multiset.le_sum_of_mem hm
          rw [p.parts_sum] at this
          omega)).1
      else 0
    have hg_inj : Set.InjOn g S := by
      intro ⟨n₁, p₁⟩ h₁ ⟨n₂, p₂⟩ h₂ hEq
      have hn₁ : n₁ < M := Finset.mem_range.mp (Finset.mem_sigma.mp h₁).1
      have hn₂ : n₂ < M := Finset.mem_range.mp (Finset.mem_sigma.mp h₂).1
      dsimp only [g] at hEq
      rw [dif_pos hn₁, dif_pos hn₂] at hEq
      have hwt₁ := (fromPart M n₁ p₁ (fun m hm => by
        have := Multiset.le_sum_of_mem hm; rw [p₁.parts_sum] at this; omega)).2
      have hwt₂ := (fromPart M n₂ p₂ (fun m hm => by
        have := Multiset.le_sum_of_mem hm; rw [p₂.parts_sum] at this; omega)).2
      have hneq : n₁ = n₂ := by rw [← hwt₁, ← hwt₂, hEq]
      subst hneq
      congr 1
      apply Nat.Partition.ext
      ext m
      by_cases hm : m ≤ n₁
      · by_cases hm0 : m = 0
        · subst hm0
          have h1 : 0 ∉ p₁.parts := fun h => absurd (p₁.parts_pos h) (lt_irrefl 0)
          have h2 : 0 ∉ p₂.parts := fun h => absurd (p₂.parts_pos h) (lt_irrefl 0)
          rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2]
        · let idx : Fin M := ⟨m - 1, by omega⟩
          have hc := congrFun hEq idx
          simpa [fromPart, idx, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)] using hc
      · have h1 : m ∉ p₁.parts := fun h => hm (p₁.parts_sum ▸ Multiset.le_sum_of_mem h)
        have h2 : m ∉ p₂.parts := fun h => hm (p₂.parts_sum ▸ Multiset.le_sum_of_mem h)
        rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2]
    have hrew : ∑ n ∈ Finset.range M, (Nat.card (Nat.Partition n) : ℝ) * x ^ n =
        ∑ s ∈ S, x ^ wt M (g s) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnM : n < M := Finset.mem_range.mp hn
      have hterm : ∀ p : Nat.Partition n, x ^ wt M (g ⟨n, p⟩) = x ^ n := fun p => by
        dsimp only [g]
        rw [dif_pos hnM]
        rw [(fromPart M n p (fun m hm => by
          have := Multiset.le_sum_of_mem hm; rw [p.parts_sum] at this; omega)).2]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    rw [hrew, ← Finset.sum_image (f := fun f => x ^ wt M f) hg_inj]
    exact hsum_M.sum_le_tsum (S.image g) (fun _ _ => pow_nonneg hx0 _)
  -- Summability of p(n) * x^n and equality of limit with ∑' n, p(n) * x^n.
  rcases hbound with ⟨B, hB⟩
  have hsum_part : Summable (fun n : ℕ => (Nat.card (Nat.Partition n) : ℝ) * x ^ n) :=
    summable_of_sum_range_le (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 n))
      (fun M => (hsum_le_prod M).trans (hB M))
  have hprod_le_sum : ∀ M : ℕ,
      ∏ i ∈ Finset.range M, (1 - x ^ (i + 1))⁻¹ ≤
        ∑' n : ℕ, (Nat.card (Nat.Partition n) : ℝ) * x ^ n := by
    intro M
    rw [(hfin_prod M).1]
    refine (hfin_prod M).2.tsum_le_of_sum_le fun T => ?_
    letI : ∀ n, Fintype (Nat.Partition n) := fun n => Fintype.ofFinite _
    let K : ℕ := T.sup (wt M) + 1
    let phi : (Fin M → ℕ) → Σ n, Nat.Partition n := fun f => ⟨wt M f, toPart M f⟩
    have hsub : T.image phi ⊆ (Finset.range K).sigma (fun _ => Finset.univ) := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨f, hf, rfl⟩
      exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := wt M) hf)),
        Finset.mem_univ _⟩
    calc ∑ f ∈ T, x ^ wt M f
        = ∑ s ∈ T.image phi, x ^ s.1 := by
          rw [Finset.sum_image (fun f _ g _ h => htoPart_inj M h)]
      _ ≤ ∑ s ∈ (Finset.range K).sigma (fun _ => Finset.univ), x ^ s.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hx0 _)
      _ = ∑ n ∈ Finset.range K, (Nat.card (Nat.Partition n) : ℝ) * x ^ n := by
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun n _ => ?_
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      _ ≤ ∑' n : ℕ, (Nat.card (Nat.Partition n) : ℝ) * x ^ n :=
          hsum_part.sum_le_tsum (Finset.range K) (fun n _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 n))
  have htend_prod : Filter.Tendsto (fun M => ∏ i ∈ Finset.range M, (1 - x ^ (i + 1))⁻¹)
      Filter.atTop (nhds (∑' n : ℕ, (Nat.card (Nat.Partition n) : ℝ) * x ^ n)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hsum_part.hasSum.tendsto_sum_nat tendsto_const_nhds
      hsum_le_prod hprod_le_sum
  -- Upgrade convergence of partial products of terms ≥ 1 to unconditional HasProd.
  have hlog_sum : Summable (fun i : ℕ => Real.log (1 - x ^ (i + 1))⁻¹) := by
    refine summable_of_sum_range_le (c := Real.log (max 1 (∑' n : ℕ, (Nat.card (Nat.Partition n) : ℝ) * x ^ n)))
      (fun i => Real.log_nonneg (hterm_ge1 i)) fun M => ?_
    rw [← Real.log_prod (fun i _ => (inv_pos.mpr (h1sub_pos i)).ne')]
    exact Real.log_le_log (Finset.prod_pos fun i _ => inv_pos.mpr (h1sub_pos i))
      ((hprod_le_sum M).trans (le_max_right _ _))
  have hexp_hasProd : HasProd (fun i : ℕ => Real.exp (Real.log (1 - x ^ (i + 1))⁻¹))
      (Real.exp (∑' i : ℕ, Real.log (1 - x ^ (i + 1))⁻¹)) :=
    hlog_sum.hasSum.rexp
  have hhasProd : HasProd (fun i : ℕ => (1 - x ^ (i + 1))⁻¹)
      (Real.exp (∑' i : ℕ, Real.log (1 - x ^ (i + 1))⁻¹)) := by
    convert hexp_hasProd using 1
    funext i
    exact (Real.exp_log (inv_pos.mpr (h1sub_pos i))).symm
  have hlim_eq : Real.exp (∑' i : ℕ, Real.log (1 - x ^ (i + 1))⁻¹) =
      ∑' n : ℕ, (Nat.card (Nat.Partition n) : ℝ) * x ^ n :=
    tendsto_nhds_unique hhasProd.tendsto_prod_nat htend_prod
  rwa [hlim_eq] at hhasProd

/-! ## 4. Constructive `q_k = V_k * D_half` and 2-Band Topological Supermodels (Sec. 7) -/

/-- **Constructive Polar Decomposition (`Sec. 7`)**:
Given `q = V * D_half` with `V` unitary (`Vᴴ * V = 1`) and `D_half` Hermitian (`D_halfᴴ = D_half`),
the bosonic Hamiltonian `h_b q = D_half * D_half` is completely independent of `V`. -/
theorem constructive_hb_independent_of_V {N : ℕ}
    (V D_half : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (hV : Vᴴ * V = 1) (hD : D_halfᴴ = D_half) :
    h_b (V * D_half) = D_half * D_half ∧
    h_f (V * D_half) = V * (D_half * Zmat N * D_half) * Vᴴ := by
  constructor
  · unfold h_b
    calc (V * D_half)ᴴ * (V * D_half) = D_halfᴴ * (Vᴴ * V) * D_half := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = D_half * D_half := by rw [hV, hD, Matrix.mul_one]
  · unfold h_f
    rw [Matrix.conjTranspose_mul, hD]
    simp only [Matrix.mul_assoc]

section TwoBandSupermodel

/-- Unitary gauge factor `V_k` for the 2-band supermodel `(d_x, d_y, d_z)` with
`ε = √(d_x^2 + d_y^2 + d_z^2)` and `r = √(d_x^2 + d_y^2) ≠ 0`. -/
noncomputable def twoBandV (dx dy dz : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  let r := Real.sqrt (dx ^ 2 + dy ^ 2)
  let eps := Real.sqrt (dx ^ 2 + dy ^ 2 + dz ^ 2)
  let α : ℂ := ((Real.sqrt ((eps + dz) / (2 * eps)) : ℝ) : ℂ)
  let β : ℂ := ((Real.sqrt ((eps - dz) / (2 * eps)) : ℝ) : ℂ)
  let ζ : ℂ := ((dx : ℂ) + Complex.I * (dy : ℂ)) / (r : ℂ)
  Matrix.fromBlocks (α • 1) ((- star ζ * β) • 1) ((ζ * β) • 1) (α • 1)

/-- `D_half = √ε • Z` for the 2-band supermodel. -/
noncomputable def twoBandDhalf (dx dy dz : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  let eps := Real.sqrt (dx ^ 2 + dy ^ 2 + dz ^ 2)
  ((Real.sqrt eps : ℝ) : ℂ) • Zmat 1

/-- Constructive lattice supercharge coupling `q_k = V_k * D_half`. -/
noncomputable def twoBandQ (dx dy dz : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  twoBandV dx dy dz * twoBandDhalf dx dy dz

/-- **2-Band Supermodel Exact Properties (`Sec. 7`)**:
Away from the Dirac-string poles `d_x^2 + d_y^2 = 0`:
1. `V_k` is unitary (`V_kᴴ * V_k = 1`, `V_k * V_kᴴ = 1`) and `det V_k = 1`;
2. `h_b(q_k) = ε • 1` (`V_k`-independent);
3. `h_f(q_k) = d_x • σ₁ + d_y • σ₂ + d_z • σ₃`;
4. `det q_k = - ε`. -/
private lemma mkTwoBandV_unitary_det (α β ζ : ℂ)
    (hα : star α = α) (hβ : star β = β)
    (hζ1 : star ζ * ζ = 1) (hζ2 : ζ * star ζ = 1)
    (hsum : α ^ 2 + β ^ 2 = 1) :
    let V : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
      Matrix.fromBlocks (α • 1) ((-star ζ * β) • 1) ((ζ * β) • 1) (α • 1)
    Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ V.det = 1 := by
  intro V
  have h1 : Vᴴ * V = 1 := by
    dsimp only [V]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.mul_one, ← add_smul, hα, star_mul, star_neg, star_star, hβ]
    have h11 : α * α + ζ * β * (β * star ζ) = 1 := by
      calc α * α + ζ * β * (β * star ζ) = α ^ 2 + (ζ * star ζ) * β ^ 2 := by ring
        _ = 1 := by rw [hζ2, one_mul]; exact hsum
    have h12 : -star ζ * β * α + α * (β * star ζ) = 0 := by ring
    have h21 : α * (β * -ζ) + ζ * β * α = 0 := by ring
    have h22 : -star ζ * β * (β * -ζ) + α * α = 1 := by
      calc -star ζ * β * (β * -ζ) + α * α = α ^ 2 + (star ζ * ζ) * β ^ 2 := by ring
        _ = 1 := by rw [hζ1, one_mul]; exact hsum
    rw [h11, h12, h21, h22]
    simp [Matrix.fromBlocks_one]
  have h2 : V * Vᴴ = 1 := by
    dsimp only [V]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.mul_one, ← add_smul, hα, star_mul, star_neg, star_star, hβ]
    have h11 : α * α + β * -ζ * (-star ζ * β) = 1 := by
      calc α * α + β * -ζ * (-star ζ * β) = α ^ 2 + (star ζ * ζ) * β ^ 2 := by ring
        _ = 1 := by rw [hζ1, one_mul]; exact hsum
    have h12 : β * star ζ * α + α * (-star ζ * β) = 0 := by ring
    have h21 : α * (ζ * β) + β * -ζ * α = 0 := by ring
    have h22 : β * star ζ * (ζ * β) + α * α = 1 := by
      calc β * star ζ * (ζ * β) + α * α = α ^ 2 + (ζ * star ζ) * β ^ 2 := by ring
        _ = 1 := by rw [hζ2, one_mul]; exact hsum
    rw [h11, h12, h21, h22]
    simp [Matrix.fromBlocks_one]
  have hdet : V.det = 1 := by
    rw [← Matrix.det_reindex_self (finSumFinEquiv (m := 1) (n := 1)) V, Matrix.det_fin_two]
    have hs0 : (finSumFinEquiv (m := 1) (n := 1)).symm (0 : Fin 2) = Sum.inl 0 := by decide
    have hs1 : (finSumFinEquiv (m := 1) (n := 1)).symm (1 : Fin 2) = Sum.inr 0 := by decide
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hs0, hs1, V,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    calc α * α - (-star ζ * β) * (ζ * β)
        = α ^ 2 + (star ζ * ζ) * β ^ 2 := by ring
      _ = 1 := by rw [hζ1, one_mul]; exact hsum
  exact ⟨h1, h2, hdet⟩

private lemma mkTwoBandV_conj_Z (α β ζ : ℂ)
    (hα : star α = α) (hβ : star β = β) (hζ2 : ζ * star ζ = 1) :
    let V : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
      Matrix.fromBlocks (α • 1) ((-star ζ * β) • 1) ((ζ * β) • 1) (α • 1)
    V * Zmat 1 * Vᴴ =
      ((2 * α * β) * star ζ / 2 + (2 * α * β) * ζ / 2) • σ₁ +
      (Complex.I * ((2 * α * β) * star ζ / 2 - (2 * α * β) * ζ / 2)) • σ₂ +
      (α ^ 2 - β ^ 2) • σ₃ := by
  intro V
  have hLHS : V * Zmat 1 * Vᴴ =
      Matrix.fromBlocks
        ((α ^ 2 - β ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (((2 * α * β) * star ζ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (((2 * α * β) * ζ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
        ((-(α ^ 2 - β ^ 2)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    dsimp only [V, Zmat]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul,
      smul_neg, ← neg_smul, add_zero, zero_add, ← add_smul, hα, star_mul, star_neg, star_star, hβ]
    congr 1
    · congr 1
      calc α * α + β * -ζ * -(-star ζ * β)
          = α ^ 2 - (ζ * star ζ) * β ^ 2 := by
            simp only [mul_neg, neg_mul, neg_neg, sq, sub_eq_add_neg]; ac_rfl
        _ = α ^ 2 - β ^ 2 := by rw [hζ2, one_mul]
    · congr 1; simp only [mul_neg, neg_mul, neg_neg, two_mul, add_mul]; ac_rfl
    · congr 1; simp only [mul_neg, neg_mul, neg_neg, two_mul, add_mul]; ac_rfl
    · congr 1
      calc β * star ζ * (ζ * β) + α * -α
          = (ζ * star ζ) * β ^ 2 - α ^ 2 := by
            simp only [mul_neg, sq, sub_eq_add_neg]; ac_rfl
        _ = -(α ^ 2 - β ^ 2) := by rw [hζ2, one_mul, neg_sub]
  rw [hLHS]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [σ₁, σ₂, σ₃, Xmat, Zmat, Matrix.fromBlocks] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem twoBand_supermodel_properties {dx dy dz : ℝ} (hr2 : 0 < dx ^ 2 + dy ^ 2) :
    let eps := Real.sqrt (dx ^ 2 + dy ^ 2 + dz ^ 2)
    let V := twoBandV dx dy dz
    let q := twoBandQ dx dy dz
    Vᴴ * V = 1 ∧
    V * Vᴴ = 1 ∧
    V.det = 1 ∧
    h_b q = (eps : ℂ) • 1 ∧
    h_f q = (dx : ℂ) • σ₁ + (dy : ℂ) • σ₂ + (dz : ℂ) • σ₃ ∧
    q.det = - (eps : ℂ) := by
  intro eps V q
  have hr_pos : 0 < Real.sqrt (dx ^ 2 + dy ^ 2) := Real.sqrt_pos.mpr hr2
  have heps2_pos : 0 < dx ^ 2 + dy ^ 2 + dz ^ 2 := add_pos_of_pos_of_nonneg hr2 (sq_nonneg dz)
  have heps_pos : 0 < eps := Real.sqrt_pos.mpr heps2_pos
  have heps_sq : eps ^ 2 = dx ^ 2 + dy ^ 2 + dz ^ 2 := Real.sq_sqrt heps2_pos.le
  have hr_sq : Real.sqrt (dx ^ 2 + dy ^ 2) ^ 2 = dx ^ 2 + dy ^ 2 := Real.sq_sqrt hr2.le
  have hdz_le_eps : |dz| ≤ eps := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    linarith [sq_nonneg dx, sq_nonneg dy]
  have heps_add_dz : 0 ≤ (eps + dz) / (2 * eps) := by
    have h1 : 0 ≤ eps + dz := by linarith [(abs_le.mp hdz_le_eps).1]
    exact div_nonneg h1 (by linarith)
  have heps_sub_dz : 0 ≤ (eps - dz) / (2 * eps) := by
    have h1 : 0 ≤ eps - dz := by linarith [(abs_le.mp hdz_le_eps).2]
    exact div_nonneg h1 (by linarith)
  let r := Real.sqrt (dx ^ 2 + dy ^ 2)
  let αr := Real.sqrt ((eps + dz) / (2 * eps))
  let βr := Real.sqrt ((eps - dz) / (2 * eps))
  let α : ℂ := (αr : ℂ)
  let β : ℂ := (βr : ℂ)
  let ζ : ℂ := ((dx : ℂ) + Complex.I * (dy : ℂ)) / (r : ℂ)
  have hα_sq : αr ^ 2 = (eps + dz) / (2 * eps) := Real.sq_sqrt heps_add_dz
  have hβ_sq : βr ^ 2 = (eps - dz) / (2 * eps) := Real.sq_sqrt heps_sub_dz
  have hαβ_sum : α ^ 2 + β ^ 2 = 1 := by
    have hrsum : αr ^ 2 + βr ^ 2 = 1 := by
      rw [hα_sq, hβ_sq]
      field_simp [heps_pos.ne']
      ring
    have := congrArg (fun x : ℝ => (x : ℂ)) hrsum
    simpa [α, β] using this
  have hαβ_diff : α ^ 2 - β ^ 2 = (dz : ℂ) / (eps : ℂ) := by
    have hrdiff : αr ^ 2 - βr ^ 2 = dz / eps := by
      rw [hα_sq, hβ_sq]
      field_simp [heps_pos.ne']
      ring
    have := congrArg (fun x : ℝ => (x : ℂ)) hrdiff
    simpa [α, β] using this
  have h2αβ : 2 * α * β = (r : ℂ) / (eps : ℂ) := by
    have hprod_nonneg : 0 ≤ ((eps + dz) / (2 * eps)) * ((eps - dz) / (2 * eps)) :=
      mul_nonneg heps_add_dz heps_sub_dz
    have hr2αβ : 2 * αr * βr = r / eps := by
      have hsq : (2 * αr * βr) ^ 2 = (r / eps) ^ 2 := by
        calc (2 * αr * βr) ^ 2 = 4 * αr ^ 2 * βr ^ 2 := by ring
          _ = 4 * ((eps + dz) / (2 * eps)) * ((eps - dz) / (2 * eps)) := by rw [hα_sq, hβ_sq]
          _ = (eps ^ 2 - dz ^ 2) / eps ^ 2 := by field_simp [heps_pos.ne']; ring
          _ = (dx ^ 2 + dy ^ 2) / eps ^ 2 := by rw [heps_sq]; ring
          _ = (r / eps) ^ 2 := by rw [div_pow, hr_sq]
      have hl : 0 ≤ 2 * αr * βr := by positivity
      have hr' : 0 ≤ r / eps := by positivity
      exact (sq_eq_sq₀ hl hr').mp hsq
    have := congrArg (fun x : ℝ => (x : ℂ)) hr2αβ
    simpa [α, β] using this
  have hζ_norm : star ζ * ζ = 1 := by
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hstarζ : star ζ = ((dx : ℂ) - Complex.I * (dy : ℂ)) / (r : ℂ) := by
      simp [ζ, star_div₀, Complex.conj_I]
      ring
    rw [hstarζ]
    have hnum : ((dx : ℂ) - Complex.I * (dy : ℂ)) * ((dx : ℂ) + Complex.I * (dy : ℂ)) =
        (r : ℂ) ^ 2 := by
      have : (dx : ℂ) ^ 2 + (dy : ℂ) ^ 2 = (r : ℂ) ^ 2 := by exact_mod_cast hr_sq.symm
      calc ((dx : ℂ) - Complex.I * (dy : ℂ)) * ((dx : ℂ) + Complex.I * (dy : ℂ))
          = (dx : ℂ) ^ 2 - (Complex.I * (dy : ℂ)) ^ 2 := by ring
        _ = (dx : ℂ) ^ 2 + (dy : ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
        _ = (r : ℂ) ^ 2 := this
    calc (((dx : ℂ) - Complex.I * (dy : ℂ)) / (r : ℂ)) *
          (((dx : ℂ) + Complex.I * (dy : ℂ)) / (r : ℂ))
        = (((dx : ℂ) - Complex.I * (dy : ℂ)) * ((dx : ℂ) + Complex.I * (dy : ℂ))) / (r : ℂ) ^ 2 := by ring
      _ = (r : ℂ) ^ 2 / (r : ℂ) ^ 2 := by rw [hnum]
      _ = 1 := div_self (pow_ne_zero 2 hr_ne)
  have hζ_norm' : ζ * star ζ = 1 := by rw [mul_comm, hζ_norm]
  have hstar_α : star α = α := Complex.conj_ofReal αr
  have hstar_β : star β = β := Complex.conj_ofReal βr
  obtain ⟨hV1, hV2, hVdet⟩ := mkTwoBandV_unitary_det α β ζ hstar_α hstar_β hζ_norm hζ_norm' hαβ_sum
  -- Check `D_half` Hermitian and square
  have hD_herm : (twoBandDhalf dx dy dz)ᴴ = twoBandDhalf dx dy dz := by
    unfold twoBandDhalf
    rw [Matrix.conjTranspose_smul, Zmat_conjTranspose, Complex.star_def, Complex.conj_ofReal]
  have hD_sq : twoBandDhalf dx dy dz * twoBandDhalf dx dy dz = (eps : ℂ) • 1 := by
    unfold twoBandDhalf
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Zmat_mul_Zmat, smul_smul]
    have hsq_eps : ((Real.sqrt eps : ℝ) : ℂ) * ((Real.sqrt eps : ℝ) : ℂ) = (eps : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt heps_pos.le
    rw [hsq_eps]
  have hhb : h_b q = (eps : ℂ) • 1 := by
    have hconstr := (constructive_hb_independent_of_V V (twoBandDhalf dx dy dz) hV1 hD_herm).1
    simpa [q, twoBandQ, hD_sq] using hconstr
  have hDZD : twoBandDhalf dx dy dz * Zmat 1 * twoBandDhalf dx dy dz = (eps : ℂ) • Zmat 1 := by
    unfold twoBandDhalf
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Zmat_mul_Zmat, Matrix.one_mul, smul_smul]
    have hsq_eps : ((Real.sqrt eps : ℝ) : ℂ) * ((Real.sqrt eps : ℝ) : ℂ) = (eps : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt heps_pos.le
    rw [hsq_eps]
  have hhf : h_f q = (dx : ℂ) • σ₁ + (dy : ℂ) • σ₂ + (dz : ℂ) • σ₃ := by
    have hconstr := (constructive_hb_independent_of_V V (twoBandDhalf dx dy dz) hV1 hD_herm).2
    change h_f (V * twoBandDhalf dx dy dz) = _
    rw [hconstr, hDZD, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    have heps_ne : (eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr heps_pos.ne'
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hVZV : V * Zmat 1 * Vᴴ = ((dx : ℂ) / (eps : ℂ)) • σ₁ +
        ((dy : ℂ) / (eps : ℂ)) • σ₂ + ((dz : ℂ) / (eps : ℂ)) • σ₃ := by
      have hconj := mkTwoBandV_conj_Z α β ζ hstar_α hstar_β hζ_norm'
      have hstarζ : star ζ = ((dx : ℂ) - Complex.I * (dy : ℂ)) / (r : ℂ) := by
        simp [ζ, star_div₀, Complex.conj_I]; ring
      have hc1 : (2 * α * β) * star ζ / 2 + (2 * α * β) * ζ / 2 = (dx : ℂ) / (eps : ℂ) := by
        rw [h2αβ, hstarζ]; dsimp only [ζ]; field_simp [heps_ne, hr_ne]; ring
      have hc2 : Complex.I * ((2 * α * β) * star ζ / 2 - (2 * α * β) * ζ / 2) = (dy : ℂ) / (eps : ℂ) := by
        rw [h2αβ, hstarζ]; dsimp only [ζ]; field_simp [heps_ne, hr_ne]; ring_nf; simp [Complex.I_sq]
      rw [hc1, hc2, hαβ_diff] at hconj
      exact hconj
    rw [hVZV, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    simp [mul_div_cancel₀ _ heps_ne]
  have hqdet : q.det = - (eps : ℂ) := by
    change (V * twoBandDhalf dx dy dz).det = - (eps : ℂ)
    rw [Matrix.det_mul, show V.det = 1 from hVdet, one_mul]
    unfold twoBandDhalf
    rw [Matrix.det_smul, Zmat_det]
    have hcard : Fintype.card (Fin 1 ⊕ Fin 1) = 2 := by simp
    rw [hcard]
    have hsq_eps : ((Real.sqrt eps : ℝ) : ℂ) ^ 2 = (eps : ℂ) := by
      exact_mod_cast Real.sq_sqrt heps_pos.le
    rw [hsq_eps]
    ring
  exact ⟨hV1, hV2, hVdet, hhb, hhf, hqdet⟩

/-- **High-Symmetry Momentum Obstruction (`k* ∈ {0, π}^2`)**:
In the 2-band topological supermodel with odd hopping terms `d_x(kx, ky) = Real.sin kx` and
`d_y(kx, ky) = Real.sin ky`, all four time-reversal-invariant / high-symmetry momenta
`k* ∈ {0, π}^2` force `d_x(k*) = 0` and `d_y(k*) = 0`, obstructing the global
single-valued unitary gauge `V_k`. -/
theorem twoBand_high_symmetry_obstruction (kx ky : ℝ)
    (hkx : kx = 0 ∨ kx = Real.pi) (hky : ky = 0 ∨ ky = Real.pi) :
    Real.sin kx = 0 ∧ Real.sin ky = 0 ∧ Real.sin kx ^ 2 + Real.sin ky ^ 2 = 0 := by
  have hsx : Real.sin kx = 0 := by
    rcases hkx with rfl | rfl <;> simp
  have hsy : Real.sin ky = 0 := by
    rcases hky with rfl | rfl <;> simp
  exact ⟨hsx, hsy, by simp [hsx, hsy]⟩

end TwoBandSupermodel

end InfoGeometry.CondensedMatter.SuperTightBindingOSpBridge

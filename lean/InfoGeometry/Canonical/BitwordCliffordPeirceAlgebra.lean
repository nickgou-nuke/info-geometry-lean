/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.LinearAlgebra.Matrix.ToLin
import InfoGeometry.Algebra.Clifford.HestenesBivectorSpinLift
import InfoGeometry.Clifford.Cl11GradedMorita

set_option autoImplicit false

/-!
# Bitword Peirce, Carry, and Jordan–Wigner Algebra

This module distinguishes two related carriers. Local bit-register operators are
embedded in the **ungraded** tensor-product action on the `2^N` basis words
`Fin N → Fin 2`; Jordan–Wigner generators separately provide a representation
of the graded Clifford relations. The presence of the latter does not make
operators on distinct register sites Koszul-graded tensor factors. In
particular, the phase/register tensor action is ungraded so that the phase
operator commutes with bit flips.

1. **Single-Bit `M₂(ℝ) ≅ Cl(1, 1)` Peirce/Pauli/Carry Units:**
   * Diagonal bit projectors `bitP0`, `bitP1` (`bitP0² = bitP0`, `bitP1² = bitP1`,
     `bitP0 * bitP1 = 0`, `bitP0 + bitP1 = 1`);
   * Split-signature involutions `bitX`, `bitZ` (`bitX² = bitZ² = 1`) and chiral
     complex-structure generator `bitJ` (`bitJ² = -1`), pairwise anticommuting;
   * Nilpotent carry/borrow ladder `bitEPlus`, `bitEMinus` (`E±² = 0`,
     `E+ * E- = bitP0`, `E- * E+ = bitP1`);
   * Direct bridge to `InfoGeometry.Algebra.Clifford` (`IsKreinInvolution`,
     `IsChiralBivector`, `projPlus`, `projMinus`).

2. **`N`-Bit Site Algebra (`bitOp k`) & Cross-Site Commutativity:**
   * Functorial algebra homomorphisms `bitOpAlgHom k : Matrix (Fin 2) (Fin 2) ℝ →ₐ[ℝ] Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ`;
   * Pairwise commutativity across distinct bit positions `j ≠ k`;
   * Nilpotent inter-bit carry shift `carryOp j k := bitOp k bitEMinus * bitOp j bitEPlus`
     (`carryOp j k ^ 2 = 0` for `j ≠ k`).

3. **Jordan–Wigner `Cl(N, N)` Representation (`jwPlus`, `jwMinus`):**
   * Exact Clifford relations `jwPlus k ^ 2 = 1`, `jwMinus k ^ 2 = -1`, and full
     anticommutation across all `N` signed pairs.
-/

namespace InfoGeometry.Canonical.BitwordCliffordPeirceAlgebra

open scoped BigOperators Matrix
open InfoGeometry.Algebra.Clifford

section SingleBitM2

/-- Bit-0 diagonal Peirce projector `[[1, 0], [0, 0]]`. -/
def bitP0 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- Bit-1 diagonal Peirce projector `[[0, 0], [0, 1]]`. -/
def bitP1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]

/-- Bit-flip / Krein sheet-swap involution `X = [[0, 1], [1, 0]]`. -/
def bitX : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Diagonal parity Krein involution `Z = [[1, 0], [0, -1]]`. -/
def bitZ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- Nilpotent carry-up matrix unit `E₊ = [[0, 1], [0, 0]]`. -/
def bitEPlus : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- Nilpotent borrow/carry-down matrix unit `E₋ = [[0, 0], [1, 0]]`. -/
def bitEMinus : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- Chiral complex-structure bivector `J = [[0, -1], [1, 0]]`. -/
def bitJ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- Oblique single-bit reset `|0⟩⟨0| + |0⟩⟨1|`: both bit basis states
are sent to the zero-bit basis state. -/
def bitReset0 : Matrix (Fin 2) (Fin 2) ℝ := bitP0 + bitEPlus

theorem bitReset0_sq : bitReset0 * bitReset0 = bitReset0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bitReset0, bitP0, bitEPlus, Matrix.mul_apply]

theorem bitReset0_not_symmetric : bitReset0 0 1 ≠ bitReset0 1 0 := by
  norm_num [bitReset0, bitP0, bitEPlus]

theorem bitP0_mul_self : bitP0 * bitP0 = bitP0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bitP0, Matrix.mul_apply]

theorem bitP1_mul_self : bitP1 * bitP1 = bitP1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bitP1, Matrix.mul_apply]

theorem bitP0_mul_bitP1 : bitP0 * bitP1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bitP0, bitP1, Matrix.mul_apply]

theorem bitP1_mul_bitP0 : bitP1 * bitP0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bitP0, bitP1, Matrix.mul_apply]

theorem bitP0_add_bitP1 : bitP0 + bitP1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bitP0, bitP1]

theorem bitX_mul_self : bitX * bitX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bitX, Matrix.mul_apply]

theorem bitZ_mul_self : bitZ * bitZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bitZ, Matrix.mul_apply]

theorem bitJ_mul_self : bitJ * bitJ = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bitJ, Matrix.mul_apply]

/-- The native `Cl(1,1) ≃ₐ[ℝ] M₂(ℝ)` representation already owned by
`Cl11GradedMorita` sends its positive generator to this register bit flip. -/
theorem bitX_eq_cl11_positive_generator :
    InfoGeometry.Clifford.Cl11GradedMorita.cl11StandardEquiv
      (CliffordAlgebra.ι InfoGeometry.Clifford.Cl11Matrix.q11 (1, 0)) = bitX := by
  rw [InfoGeometry.Clifford.Cl11GradedMorita.cl11StandardEquiv_iota_pos]
  rfl

/-- The native negative generator is the signed nilpotent ladder `bitJ` in
the present bit-register basis. -/
theorem bitJ_eq_cl11_negative_generator :
    InfoGeometry.Clifford.Cl11GradedMorita.cl11StandardEquiv
      (CliffordAlgebra.ι InfoGeometry.Clifford.Cl11Matrix.q11 (0, 1)) = bitJ := by
  rw [InfoGeometry.Clifford.Cl11GradedMorita.cl11StandardEquiv_iota_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bitJ, InfoGeometry.Clifford.Cl11Matrix.Eminus]

/-- The split volume element maps to the diagonal register parity operator. -/
theorem bitZ_eq_cl11_volume :
    InfoGeometry.Clifford.Cl11GradedMorita.cl11StandardEquiv
      InfoGeometry.Clifford.Cl11Matrix.J1_cl = bitZ := by
  rw [InfoGeometry.Clifford.Cl11GradedMorita.cl11StandardEquiv_J1_cl]
  rfl

theorem bitX_anticomm_bitZ : bitX * bitZ + bitZ * bitX = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bitX, bitZ]

theorem bitX_anticomm_bitJ : bitX * bitJ + bitJ * bitX = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bitX, bitJ]

theorem bitZ_anticomm_bitJ : bitZ * bitJ + bitJ * bitZ = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bitZ, bitJ]

theorem bitEPlus_sq_zero : bitEPlus * bitEPlus = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bitEPlus, Matrix.mul_apply]

theorem bitEMinus_sq_zero : bitEMinus * bitEMinus = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bitEMinus, Matrix.mul_apply]

theorem bitEPlus_mul_bitEMinus : bitEPlus * bitEMinus = bitP0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bitEPlus, bitEMinus, bitP0, Matrix.mul_apply]

theorem bitEMinus_mul_bitEPlus : bitEMinus * bitEPlus = bitP1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bitEPlus, bitEMinus, bitP1, Matrix.mul_apply]

theorem bitEPlus_bitEMinus_sum : bitEPlus * bitEMinus + bitEMinus * bitEPlus = 1 := by
  rw [bitEPlus_mul_bitEMinus, bitEMinus_mul_bitEPlus, bitP0_add_bitP1]

theorem bitP0_eq_half_one_add_bitZ : ((1 / 2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) + bitZ)) = bitP0 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [bitP0, bitZ]

theorem bitP1_eq_half_one_sub_bitZ : ((1 / 2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) - bitZ)) = bitP1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [bitP1, bitZ]

theorem isKreinInvolution_bitZ :
    IsKreinInvolution (Matrix.toLin' bitZ) := by
  change Matrix.toLin' bitZ ∘ₗ Matrix.toLin' bitZ = LinearMap.id
  rw [← Matrix.toLin'_mul, bitZ_mul_self, Matrix.toLin'_one]

theorem isKreinInvolution_bitX :
    IsKreinInvolution (Matrix.toLin' bitX) := by
  change Matrix.toLin' bitX ∘ₗ Matrix.toLin' bitX = LinearMap.id
  rw [← Matrix.toLin'_mul, bitX_mul_self, Matrix.toLin'_one]

theorem isChiralBivector_bitJ :
    IsChiralBivector (Matrix.toLin' bitJ) := by
  change Matrix.toLin' bitJ ∘ₗ Matrix.toLin' bitJ = -LinearMap.id
  rw [← Matrix.toLin'_mul, bitJ_mul_self, map_neg, Matrix.toLin'_one]

theorem projPlus_bitZ_eq_bitP0 :
    projPlus (Matrix.toLin' bitZ) (1 / 2 : ℝ) = Matrix.toLin' bitP0 := by
  dsimp [projPlus]
  change (1 / 2 : ℝ) • (LinearMap.id + Matrix.toLin' bitZ) = Matrix.toLin' bitP0
  rw [← Matrix.toLin'_one, ← map_add, ← map_smul, bitP0_eq_half_one_add_bitZ]

theorem projMinus_bitZ_eq_bitP1 :
    projMinus (Matrix.toLin' bitZ) (1 / 2 : ℝ) = Matrix.toLin' bitP1 := by
  dsimp [projMinus]
  change (1 / 2 : ℝ) • (LinearMap.id - Matrix.toLin' bitZ) = Matrix.toLin' bitP1
  rw [← Matrix.toLin'_one, ← map_sub, ← map_smul, bitP1_eq_half_one_sub_bitZ]

end SingleBitM2

section NBitWordAlgebra

/-- Embed a local single-bit `M₂(ℝ)` operator at bit position `k : Fin N` inside
the `N`-bit word algebra `Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ` (acting as identity on all other bits `j ≠ k`). -/
def bitOp {N : ℕ} (k : Fin N) (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ :=
  Matrix.of fun u v => if ∀ j : Fin N, j ≠ k → u j = v j then A (u k) (v k) else 0

theorem bitOp_zero {N : ℕ} (k : Fin N) : bitOp k (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  ext u v
  simp [bitOp]

private lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private lemma bitOp_apply_of_pos {N : ℕ} {k : Fin N} {A : Matrix (Fin 2) (Fin 2) ℝ}
    {u v : Fin N → Fin 2} (h : ∀ j : Fin N, j ≠ k → u j = v j) :
    bitOp k A u v = A (u k) (v k) := by
  dsimp [bitOp]
  split_ifs with h'
  · rfl
  · exact absurd h h'

private lemma bitOp_apply_of_neg {N : ℕ} {k : Fin N} {A : Matrix (Fin 2) (Fin 2) ℝ}
    {u v : Fin N → Fin 2} (h : ¬ ∀ j : Fin N, j ≠ k → u j = v j) :
    bitOp k A u v = 0 := by
  dsimp [bitOp]
  split_ifs with h'
  · exact absurd h' h
  · rfl

theorem bitOp_one {N : ℕ} (k : Fin N) : bitOp k (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp [bitOp]
  · have hex : ∃ j : Fin N, u j ≠ v j := by
      by_contra h
      push Not at h
      exact huv (funext h)
    rcases hex with ⟨j, hj⟩
    by_cases hjk : j = k
    · by_cases hrest : ∀ m : Fin N, m ≠ k → u m = v m
      · rw [bitOp_apply_of_pos hrest]; simp [huv, hjk ▸ hj]
      · simp [bitOp_apply_of_neg hrest, huv]
    · have hnot : ¬ (∀ m : Fin N, m ≠ k → u m = v m) := fun h => hj (h j hjk)
      simp [bitOp_apply_of_neg hnot, huv]

theorem bitOp_add {N : ℕ} (k : Fin N) (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    bitOp k (A + B) = bitOp k A + bitOp k B := by
  ext u v
  dsimp [bitOp]
  split_ifs with h <;> simp

theorem bitOp_neg {N : ℕ} (k : Fin N) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    bitOp k (-A) = -bitOp k A := by
  ext u v
  dsimp [bitOp]
  split_ifs with h <;> simp

theorem bitOp_sub {N : ℕ} (k : Fin N) (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    bitOp k (A - B) = bitOp k A - bitOp k B := by
  ext u v
  dsimp [bitOp]
  split_ifs with h <;> simp

theorem bitOp_smul {N : ℕ} (k : Fin N) (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    bitOp k (c • A) = c • bitOp k A := by
  ext u v
  dsimp [bitOp]
  split_ifs with h <;> simp

private lemma update_eq_self_of_forall_ne {N : ℕ} (k : Fin N) (u w : Fin N → Fin 2)
    (hw : ∀ j : Fin N, j ≠ k → u j = w j) :
    Function.update u k (w k) = w := by
  ext j
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [Function.update, hjk, hw j hjk]

theorem bitOp_mul {N : ℕ} (k : Fin N) (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    bitOp k (A * B) = bitOp k A * bitOp k B := by
  ext u v
  rw [Matrix.mul_apply]
  by_cases huv : ∀ j : Fin N, j ≠ k → u j = v j
  · have hzero : ∀ w : Fin N → Fin 2,
        w ∉ ({Function.update u k 0, Function.update u k 1} : Finset (Fin N → Fin 2)) →
        bitOp k A u w * bitOp k B w v = 0 := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      by_cases huw : ∀ j : Fin N, j ≠ k → u j = w j
      · have hwk := update_eq_self_of_forall_ne k u w huw
        exfalso
        rcases fin2_cases (w k) with h | h
        · exact hw.1 (by rw [← h, hwk])
        · exact hw.2 (by rw [← h, hwk])
      · rw [bitOp_apply_of_neg huw, zero_mul]
    have hsum :
        (∑ w : Fin N → Fin 2, bitOp k A u w * bitOp k B w v) =
          bitOp k A u (Function.update u k 0) * bitOp k B (Function.update u k 0) v +
          bitOp k A u (Function.update u k 1) * bitOp k B (Function.update u k 1) v := by
      rw [← Finset.sum_subset (Finset.subset_univ ({Function.update u k 0, Function.update u k 1}))
        (fun w _ hw => hzero w hw)]
      have hne : Function.update u k (0 : Fin 2) ≠ Function.update u k 1 := by
        intro heq
        have hk := congr_fun heq k
        simp at hk
      rw [Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton]
    have h0 : bitOp k A u (Function.update u k 0) * bitOp k B (Function.update u k 0) v =
        A (u k) 0 * B 0 (v k) := by
      have ha : ∀ j : Fin N, j ≠ k → u j = Function.update u k 0 j := fun j hj => by
        simp [Function.update, hj]
      have hb : ∀ j : Fin N, j ≠ k → Function.update u k 0 j = v j := fun j hj => by
        simp [Function.update, hj, huv j hj]
      rw [bitOp_apply_of_pos ha, bitOp_apply_of_pos hb]
      simp [Function.update]
    have h1 : bitOp k A u (Function.update u k 1) * bitOp k B (Function.update u k 1) v =
        A (u k) 1 * B 1 (v k) := by
      have ha : ∀ j : Fin N, j ≠ k → u j = Function.update u k 1 j := fun j hj => by
        simp [Function.update, hj]
      have hb : ∀ j : Fin N, j ≠ k → Function.update u k 1 j = v j := fun j hj => by
        simp [Function.update, hj, huv j hj]
      rw [bitOp_apply_of_pos ha, bitOp_apply_of_pos hb]
      simp [Function.update]
    rw [hsum, h0, h1, bitOp_apply_of_pos huv, Matrix.mul_apply, Fin.sum_univ_two]
  · have hzero : ∀ w : Fin N → Fin 2, bitOp k A u w * bitOp k B w v = 0 := by
      intro w
      by_cases huw : ∀ j : Fin N, j ≠ k → u j = w j
      · have hwv : ¬ (∀ j : Fin N, j ≠ k → w j = v j) := fun h =>
          huv (fun j hj => (huw j hj).trans (h j hj))
        rw [bitOp_apply_of_neg hwv, mul_zero]
      · rw [bitOp_apply_of_neg huw, zero_mul]
    rw [Finset.sum_congr rfl (fun w _ => hzero w), Finset.sum_const_zero, bitOp_apply_of_neg huv]

/-- Functorial `ℝ`-algebra embedding of the `k`-th single-bit algebra `M₂(ℝ)` into
the `N`-bit word algebra `Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ`. -/
def bitOpAlgHom {N : ℕ} (k : Fin N) : Matrix (Fin 2) (Fin 2) ℝ →ₐ[ℝ] Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ where
  toFun := bitOp k
  map_one' := bitOp_one k
  map_mul' := bitOp_mul k
  map_zero' := bitOp_zero k
  map_add' := bitOp_add k
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, bitOp_smul, bitOp_one]

/-- Operators on distinct bit positions `j ≠ k` commute identically inside `Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ`. -/
theorem bitOp_comm_of_ne {N : ℕ} {j k : Fin N} (hjk : j ≠ k)
    (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    bitOp j A * bitOp k B = bitOp k B * bitOp j A := by
  ext u v
  rw [Matrix.mul_apply, Matrix.mul_apply]
  let w0 : Fin N → Fin 2 := Function.update u j (v j)
  let w1 : Fin N → Fin 2 := Function.update u k (v k)
  have hLHS : ∀ w : Fin N → Fin 2, w ≠ w0 → bitOp j A u w * bitOp k B w v = 0 := by
    intro w hw
    by_cases huw : ∀ m : Fin N, m ≠ j → u m = w m
    · by_cases hwv : ∀ m : Fin N, m ≠ k → w m = v m
      · exfalso; apply hw; ext m
        by_cases hmj : m = j
        · rw [hmj]; simp [w0, hwv j hjk]
        · simp [w0, hmj, huw m hmj]
      · simp [bitOp, hwv]
    · simp [bitOp, huw]
  have hRHS : ∀ w : Fin N → Fin 2, w ≠ w1 → bitOp k B u w * bitOp j A w v = 0 := by
    intro w hw
    by_cases huw : ∀ r : Fin N, r ≠ k → u r = w r
    · by_cases hwv : ∀ r : Fin N, r ≠ j → w r = v r
      · exfalso; apply hw; ext r
        by_cases hrk : r = k
        · rw [hrk]; simp [w1, hwv k hjk.symm]
        · simp [w1, hrk, huw r hrk]
      · simp [bitOp, hwv]
    · simp [bitOp, huw]
  rw [Finset.sum_eq_single_of_mem w0 (Finset.mem_univ w0) (fun w _ hw => hLHS w hw)]
  rw [Finset.sum_eq_single_of_mem w1 (Finset.mem_univ w1) (fun w _ hw => hRHS w hw)]
  by_cases huv : ∀ m : Fin N, m ≠ j → m ≠ k → u m = v m
  · have ha1 : ∀ m : Fin N, m ≠ j → u m = w0 m := fun m hm => by simp [w0, hm]
    have hb1 : ∀ m : Fin N, m ≠ k → w0 m = v m := fun m hm => by
      by_cases hmj : m = j
      · rw [hmj]; simp [w0]
      · simp [w0, hmj, huv m hmj hm]
    have hb2 : ∀ m : Fin N, m ≠ k → u m = w1 m := fun m hm => by simp [w1, hm]
    have ha2 : ∀ m : Fin N, m ≠ j → w1 m = v m := fun m hm => by
      by_cases hmk : m = k
      · rw [hmk]; simp [w1]
      · simp [w1, hmk, huv m hm hmk]
    have h1L : bitOp j A u w0 = A (u j) (v j) := by
      rw [bitOp_apply_of_pos ha1]; simp [w0]
    have h1R : bitOp k B w0 v = B (u k) (v k) := by
      rw [bitOp_apply_of_pos hb1]; simp [w0, Function.update_of_ne hjk.symm]
    have h2L : bitOp k B u w1 = B (u k) (v k) := by
      rw [bitOp_apply_of_pos hb2]; simp [w1]
    have h2R : bitOp j A w1 v = A (u j) (v j) := by
      rw [bitOp_apply_of_pos ha2]; simp [w1, Function.update_of_ne hjk]
    rw [h1L, h1R, h2L, h2R, mul_comm]
  · push Not at huv
    rcases huv with ⟨m, hmj, hmk, hne⟩
    have hnot1 : ¬ (∀ r : Fin N, r ≠ k → w0 r = v r) := by
      intro h; apply hne
      have := h m hmk
      simpa [w0, hmj] using this
    have hnot2 : ¬ (∀ r : Fin N, r ≠ j → w1 r = v r) := by
      intro h; apply hne
      have := h m hmj
      simpa [w1, hmk] using this
    rw [bitOp_apply_of_neg hnot1, bitOp_apply_of_neg hnot2, mul_zero, mul_zero]

/-- The phase factor is represented as the first coordinate in an ordinary
matrix tensor register; payload bits occupy the remaining coordinates. This
is an ungraded tensor action, so the phase operator commutes with every
payload operator. -/
def phaseRegisterOp {N : ℕ} (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin (N + 1) → Fin 2) (Fin (N + 1) → Fin 2) ℝ :=
  bitOp 0 A

/-- Lift a payload bit operator past the separate phase coordinate. -/
def payloadRegisterOp {N : ℕ} (k : Fin N)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin (N + 1) → Fin 2) (Fin (N + 1) → Fin 2) ℝ :=
  bitOp k.succ A

/-- Untwisted phase and payload actions commute in the actual register
representation. In particular this rules out a Koszul sign between a phase
matrix and a payload bit flip. -/
theorem phaseRegisterOp_comm_payloadRegisterOp {N : ℕ}
    (A B : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin N) :
    phaseRegisterOp A * payloadRegisterOp k B =
      payloadRegisterOp k B * phaseRegisterOp A := by
  apply bitOp_comm_of_ne
  intro h
  have hval := congrArg Fin.val h
  simp at hval

/-- The real complex-structure matrix on the phase coordinate commutes with
every payload bit-flip matrix. -/
theorem bitJ_phase_comm_payload_bitX {N : ℕ} (k : Fin N) :
    phaseRegisterOp bitJ * payloadRegisterOp k bitX =
      payloadRegisterOp k bitX * phaseRegisterOp bitJ :=
  phaseRegisterOp_comm_payloadRegisterOp bitJ bitX k

/-- Bit-0 masking projector at bit position `k`. -/
def bitProj0 {N : ℕ} (k : Fin N) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ := bitOp k bitP0

/-- Bit-1 masking projector at bit position `k`. -/
def bitProj1 {N : ℕ} (k : Fin N) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ := bitOp k bitP1

/-- Register-space operation that clears bit `k` and leaves other bits fixed. -/
def bitResetOp {N : ℕ} (k : Fin N) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ := bitOp k bitReset0

theorem bitResetOp_sq {N : ℕ} (k : Fin N) :
    bitResetOp k * bitResetOp k = bitResetOp k := by
  rw [bitResetOp, ← bitOp_mul, bitReset0_sq]

/-- On computational basis states, the register reset clears exactly bit `k`.
This is the vector-level action corresponding to the oblique operator
`bitResetOp k`; it does not assert that the reset is self-adjoint. -/
theorem bitResetOp_mulVec_single {N : ℕ} (k : Fin N) (v : Fin N → Fin 2) :
    Matrix.mulVec (bitResetOp k)
      (Pi.single (M := fun _ => ℝ) v 1) =
        Pi.single (M := fun _ => ℝ) (Function.update v k 0) 1 := by
  rw [Matrix.mulVec_single_one]
  ext u
  change bitResetOp k u v =
    Pi.single (M := fun _ => ℝ) (Function.update v k 0) 1 u
  by_cases hrest : ∀ j : Fin N, j ≠ k → u j = v j
  · by_cases hzero : u k = 0
    · have hu : u = Function.update v k 0 := by
        ext j
        by_cases hj : j = k
        · subst j
          simp [hzero]
        · simp [Function.update, hj, hrest j hj]
      subst u
      rw [bitResetOp, bitOp_apply_of_pos]
      · have hk : Function.update v k 0 k = 0 := by simp
        rw [hk]
        rcases fin2_cases (v k) with hv | hv <;>
          simp [bitReset0, bitP0, bitEPlus, hv]
      · intro j hj
        simp [hj]
    · have hbit : u k = 1 := by
        rcases fin2_cases (u k) with h | h
        · exact (hzero h).elim
        · exact h
      rw [bitResetOp, bitOp_apply_of_pos hrest]
      have hneq : u ≠ Function.update v k 0 := by
        intro heq
        have hk := congrFun heq k
        simp only [Function.update_self] at hk
        exact hzero hk
      rcases fin2_cases (v k) with hv | hv <;>
        simp [bitReset0, bitP0, bitEPlus, hbit, hv, hneq]
  · have hu : u ≠ Function.update v k 0 := by
      intro heq
      apply hrest
      intro j hj
      have h := congrFun heq j
      simpa [Function.update, hj] using h
    rw [bitResetOp, bitOp_apply_of_neg hrest]
    simp [hu]

/-- Ordered composition of bit-reset operators at the sites listed in `ks`.
Using a list records the composition order without assuming that arbitrary
register operators commute. -/
def bitResetListOp {N : ℕ} (ks : List (Fin N)) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ :=
  (ks.map bitResetOp).prod

/-- The computational word obtained by resetting each listed site. Repeated
sites cause no change after their first reset. -/
def bitResetWord {N : ℕ} (ks : List (Fin N)) (v : Fin N → Fin 2) : Fin N → Fin 2 :=
  ks.foldr (fun k w => Function.update w k 0) v

/-- Every coordinate listed in a reset sequence has value zero afterward. -/
theorem bitResetWord_eq_zero_at_mem {N : ℕ} (ks : List (Fin N))
    (v : Fin N → Fin 2) {k : Fin N} (hk : k ∈ ks) :
    bitResetWord ks v k = 0 := by
  induction ks with
  | nil => simp at hk
  | cons j ks ih =>
      simp only [List.mem_cons] at hk
      simp only [bitResetWord, List.foldr_cons]
      rcases hk with rfl | hk
      · simp
      · by_cases hne : k = j
        · subst k
          simp
        · rw [Function.update_of_ne hne]
          change bitResetWord ks v k = 0
          exact ih hk

/-- A coordinate absent from the reset list retains its original bit. -/
theorem bitResetWord_eq_self_of_not_mem {N : ℕ} (ks : List (Fin N))
    (v : Fin N → Fin 2) {k : Fin N} (hk : k ∉ ks) :
    bitResetWord ks v k = v k := by
  induction ks with
  | nil => rfl
  | cons j ks ih =>
      simp only [List.mem_cons, not_or] at hk
      simp only [bitResetWord, List.foldr_cons]
      rw [Function.update_of_ne hk.1]
      exact ih hk.2

/-- The value of a word after a reset sequence is exactly the original value
outside the reset positions and zero at every listed position. -/
theorem bitResetWord_apply {N : ℕ} (ks : List (Fin N)) (v : Fin N → Fin 2)
    (k : Fin N) :
    bitResetWord ks v k = if k ∈ ks then 0 else v k := by
  by_cases hk : k ∈ ks
  · rw [bitResetWord_eq_zero_at_mem ks v hk]
    simp [hk]
  · rw [bitResetWord_eq_self_of_not_mem ks v hk]
    simp [hk]

/-- Boolean keep-mask action on a computational word. This is a function on
the `N` bit coordinates, distinct from an operator on the `2^N` dimensional
register state space. -/
def bitMaskWord {N : ℕ} (keep : Fin N → Bool) (v : Fin N → Fin 2) :
    Fin N → Fin 2 := fun k => if keep k then v k else 0

/-- A list of reset positions realizes the complementary Boolean keep-mask.
Thus oblique reset operators implement bit clearing, while the Boolean mask
itself remains an `N`-coordinate operation. -/
theorem bitResetWord_eq_bitMaskWord {N : ℕ} (ks : List (Fin N))
    (keep : Fin N → Bool) (v : Fin N → Fin 2)
    (hkeep : ∀ k, k ∈ ks ↔ keep k = false) :
    bitResetWord ks v = bitMaskWord keep v := by
  funext k
  rw [bitResetWord_apply]
  by_cases hk : k ∈ ks
  · have hfalse := (hkeep k).mp hk
    simp [bitMaskWord, hk, hfalse]
  · have htrue : keep k = true := by
      cases h : keep k <;> simp_all
    simp [bitMaskWord, hk, htrue]

/-- If the reset sequence covers every bit position, it sends every
computational word to the all-zero register word. -/
theorem bitResetWord_eq_zero_of_cover {N : ℕ} (ks : List (Fin N))
    (v : Fin N → Fin 2) (hcover : ∀ k, k ∈ ks) :
    bitResetWord ks v = fun _ => 0 := by
  funext k
  exact bitResetWord_eq_zero_at_mem ks v (hcover k)

/-- The composed register operator resets precisely the listed sites on each
computational basis vector. This is the operator-space realization of
clearing a bit mask; the resulting vector is a basis state, not the zero
vector. -/
theorem bitResetListOp_mulVec_single {N : ℕ} (ks : List (Fin N)) (v : Fin N → Fin 2) :
    Matrix.mulVec (bitResetListOp ks)
      (Pi.single (M := fun _ => ℝ) v 1) =
        Pi.single (M := fun _ => ℝ) (bitResetWord ks v) 1 := by
  induction ks with
  | nil =>
      simp only [bitResetListOp, List.map_nil, List.prod_nil, bitResetWord,
        List.foldr_nil]
      exact Matrix.one_mulVec _
  | cons k ks ih =>
      simp only [bitResetListOp, List.map_cons, List.prod_cons]
      change Matrix.mulVec (bitResetOp k * bitResetListOp ks)
        (Pi.single (M := fun _ => ℝ) v 1) = _
      rw [← Matrix.mulVec_mulVec, ih, bitResetOp_mulVec_single]
      rfl

/-- The product of reset operators over a list covering every register bit
maps each computational basis vector to the vacuum basis vector. -/
theorem bitResetListOp_mulVec_single_eq_vacuum {N : ℕ} (ks : List (Fin N))
    (v : Fin N → Fin 2) (hcover : ∀ k, k ∈ ks) :
    Matrix.mulVec (bitResetListOp ks)
      (Pi.single (M := fun _ => ℝ) v 1) =
        Pi.single (M := fun _ => ℝ) (fun _ => 0) 1 := by
  rw [bitResetListOp_mulVec_single, bitResetWord_eq_zero_of_cover ks v hcover]

theorem bitProj0_mul_self {N : ℕ} (k : Fin N) : bitProj0 k * bitProj0 k = bitProj0 k := by
  simp [bitProj0, ← bitOp_mul, bitP0_mul_self]

theorem bitProj1_mul_self {N : ℕ} (k : Fin N) : bitProj1 k * bitProj1 k = bitProj1 k := by
  simp [bitProj1, ← bitOp_mul, bitP1_mul_self]

theorem bitProj0_mul_bitProj1 {N : ℕ} (k : Fin N) : bitProj0 k * bitProj1 k = 0 := by
  simp [bitProj0, bitProj1, ← bitOp_mul, bitP0_mul_bitP1, bitOp_zero]

theorem bitProj0_add_bitProj1 {N : ℕ} (k : Fin N) : bitProj0 k + bitProj1 k = 1 := by
  simp [bitProj0, bitProj1, ← bitOp_add, bitP0_add_bitP1, bitOp_one]

/-- Any ordered product of complementary projector factors over selected
register sites is the identity operator. A list is used so the product is
well-defined without imposing commutativity on the full matrix algebra. -/
theorem bitRegisterProjectorListProduct_eq_one {N : ℕ} (ks : List (Fin N)) :
    (ks.map fun k => bitProj0 k + bitProj1 k).prod =
      (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ) := by
  induction ks with
  | nil => simp
  | cons k ks ih => simp [bitProj0_add_bitProj1]

theorem bitOp_bitZ_isKreinInvolution {N : ℕ} (k : Fin N) :
    IsKreinInvolution (Matrix.toLin' (bitOp k bitZ)) := by
  change Matrix.toLin' (bitOp k bitZ) ∘ₗ Matrix.toLin' (bitOp k bitZ) = LinearMap.id
  rw [← Matrix.toLin'_mul, ← bitOp_mul, bitZ_mul_self, bitOp_one, Matrix.toLin'_one]

theorem bitOp_bitZ_projPlus_eq_bitProj0 {N : ℕ} (k : Fin N) :
    projPlus (Matrix.toLin' (bitOp k bitZ)) (1 / 2 : ℝ) = Matrix.toLin' (bitProj0 k) := by
  dsimp [projPlus, bitProj0]
  change (1 / 2 : ℝ) • (LinearMap.id + Matrix.toLin' (bitOp k bitZ)) =
    Matrix.toLin' (bitOp k bitP0)
  rw [← Matrix.toLin'_one, ← bitOp_one k, ← map_add, ← map_smul,
    ← bitOp_add, ← bitOp_smul, bitP0_eq_half_one_add_bitZ]

theorem bitOp_bitZ_projMinus_eq_bitProj1 {N : ℕ} (k : Fin N) :
    projMinus (Matrix.toLin' (bitOp k bitZ)) (1 / 2 : ℝ) = Matrix.toLin' (bitProj1 k) := by
  dsimp [projMinus, bitProj1]
  change (1 / 2 : ℝ) • (LinearMap.id - Matrix.toLin' (bitOp k bitZ)) =
    Matrix.toLin' (bitOp k bitP1)
  rw [← Matrix.toLin'_one, ← bitOp_one k, ← map_sub, ← map_smul,
    ← bitOp_sub, ← bitOp_smul, bitP1_eq_half_one_sub_bitZ]

/-- Inter-bit carry-transfer operator `E₋^{(k)} ⊗ E₊^{(j)}` across distinct bit positions
`j ≠ k`. -/
def carryOp {N : ℕ} (j k : Fin N) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ :=
  bitOp k bitEMinus * bitOp j bitEPlus

/-- Any single-bit-pair carry transfer operator `carryOp j k` (`j ≠ k`) is strictly
nilpotent (`carryOp j k ^ 2 = 0`). -/
theorem carryOp_sq_zero {N : ℕ} {j k : Fin N} (hjk : j ≠ k) :
    carryOp j k * carryOp j k = 0 := by
  dsimp [carryOp]
  calc
    (bitOp k bitEMinus * bitOp j bitEPlus) * (bitOp k bitEMinus * bitOp j bitEPlus)
        = bitOp k bitEMinus * (bitOp j bitEPlus * bitOp k bitEMinus) * bitOp j bitEPlus := by
          simp only [Matrix.mul_assoc]
    _ = bitOp k bitEMinus * (bitOp k bitEMinus * bitOp j bitEPlus) * bitOp j bitEPlus := by
          rw [bitOp_comm_of_ne hjk]
    _ = (bitOp k bitEMinus * bitOp k bitEMinus) * (bitOp j bitEPlus * bitOp j bitEPlus) := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by
          rw [← bitOp_mul, bitEMinus_sq_zero, bitOp_zero, Matrix.zero_mul]

end NBitWordAlgebra

section JordanWignerCliffordNN

/-- Jordan–Wigner parity sign of bits strictly below `k`. -/
def jwSign {N : ℕ} (u : Fin N → Fin 2) (k : Fin N) : ℝ :=
  ∏ j ∈ Finset.univ.filter (· < k), if u j = 0 then (1 : ℝ) else -1

/-- Diagonal Jordan–Wigner sign matrix `Z_{<k} = ∏_{j < k} Z_j` inside `Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ`. -/
def jwString {N : ℕ} (k : Fin N) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ :=
  Matrix.diagonal (fun u => jwSign u k)

/-- Plus-signature Clifford generator `γ₊(k) = Z_{<k} X_k` (`γ₊(k)² = +I`). -/
def jwPlus {N : ℕ} (k : Fin N) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ :=
  jwString k * bitOp k bitX

/-- Minus-signature Clifford generator `γ₋(k) = Z_{<k} J_k` (`γ₋(k)² = -I`). -/
def jwMinus {N : ℕ} (k : Fin N) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ :=
  jwString k * bitOp k bitJ

private theorem jwSign_sq {N : ℕ} (u : Fin N → Fin 2) (k : Fin N) :
    jwSign u k * jwSign u k = 1 := by
  dsimp [jwSign]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  split_ifs <;> norm_num

theorem jwString_sq {N : ℕ} (k : Fin N) : jwString k * jwString k = 1 := by
  ext u v
  dsimp [jwString]
  rw [Matrix.diagonal_mul_diagonal]
  by_cases huv : u = v
  · subst huv; simp [jwSign_sq]
  · simp [Matrix.diagonal, huv]

theorem jwString_comm_bitOp_of_le {N : ℕ} {k m : Fin N} (hkm : k ≤ m)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    jwString k * bitOp m A = bitOp m A * jwString k := by
  ext u v
  dsimp [jwString]
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases huv : ∀ j : Fin N, j ≠ m → u j = v j
  · have hsign : jwSign u k = jwSign v k := by
      dsimp [jwSign]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjk : j < k := (Finset.mem_filter.mp hj).2
      have hjm : j ≠ m := ne_of_lt (lt_of_lt_of_le hjk hkm)
      rw [huv j hjm]
    rw [hsign, mul_comm]
  · simp [bitOp, huv]

theorem jwString_anticomm_bitOp_offdiag_of_lt {N : ℕ} {j k : Fin N} (hjk : j < k)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA0 : A 0 0 = 0) (hA1 : A 1 1 = 0) :
    jwString k * bitOp j A = -(bitOp j A * jwString k) := by
  ext u v
  rw [Matrix.neg_apply]
  dsimp [jwString]
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases huv : ∀ m : Fin N, m ≠ j → u m = v m
  · by_cases hbit : u j = v j
    · have hzeroA : A (u j) (v j) = 0 := by
        rw [← hbit]
        rcases fin2_cases (u j) with hu0 | hu1
        · rw [hu0]; exact hA0
        · rw [hu1]; exact hA1
      rw [bitOp_apply_of_pos huv, hzeroA, mul_zero, zero_mul, neg_zero]
    · have hjmem : j ∈ Finset.univ.filter (· < k) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩
      have hrest :
          (∏ m ∈ (Finset.univ.filter (· < k)).erase j,
              if u m = 0 then (1 : ℝ) else -1) =
            (∏ m ∈ (Finset.univ.filter (· < k)).erase j,
              if v m = 0 then (1 : ℝ) else -1) := by
        refine Finset.prod_congr rfl fun m hm => ?_
        have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
        rw [huv m hmj]
      have hsign : jwSign u k = -(jwSign v k) := by
        dsimp [jwSign]
        rw [← Finset.mul_prod_erase _ _ hjmem, ← Finset.mul_prod_erase _ _ hjmem, hrest]
        rcases fin2_cases (u j) with hu0 | hu1 <;>
          rcases fin2_cases (v j) with hv0 | hv1
        · exfalso; exact hbit (hu0.trans hv0.symm)
        · simp [hu0, hv1]
        · simp [hu1, hv0]
        · exfalso; exact hbit (hu1.trans hv1.symm)
      rw [hsign]
      ring
  · simp [bitOp, huv]

theorem jwPlus_sq {N : ℕ} (k : Fin N) : jwPlus k * jwPlus k = 1 := by
  dsimp [jwPlus]
  calc
    (jwString k * bitOp k bitX) * (jwString k * bitOp k bitX)
        = jwString k * (bitOp k bitX * jwString k) * bitOp k bitX := by
          simp only [Matrix.mul_assoc]
    _ = jwString k * (jwString k * bitOp k bitX) * bitOp k bitX := by
          rw [← jwString_comm_bitOp_of_le (le_refl k) bitX]
    _ = (jwString k * jwString k) * (bitOp k bitX * bitOp k bitX) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [jwString_sq, ← bitOp_mul, bitX_mul_self, bitOp_one, Matrix.one_mul]

theorem jwMinus_sq {N : ℕ} (k : Fin N) : jwMinus k * jwMinus k = -1 := by
  dsimp [jwMinus]
  calc
    (jwString k * bitOp k bitJ) * (jwString k * bitOp k bitJ)
        = jwString k * (bitOp k bitJ * jwString k) * bitOp k bitJ := by
          simp only [Matrix.mul_assoc]
    _ = jwString k * (jwString k * bitOp k bitJ) * bitOp k bitJ := by
          rw [← jwString_comm_bitOp_of_le (le_refl k) bitJ]
    _ = (jwString k * jwString k) * (bitOp k bitJ * bitOp k bitJ) := by
          simp only [Matrix.mul_assoc]
    _ = -1 := by
          rw [jwString_sq, ← bitOp_mul, bitJ_mul_self, bitOp_neg, bitOp_one, Matrix.one_mul]

theorem jwPlus_anticomm_jwMinus_same {N : ℕ} (k : Fin N) :
    jwPlus k * jwMinus k + jwMinus k * jwPlus k = 0 := by
  dsimp [jwPlus, jwMinus]
  have h1 :
      (jwString k * bitOp k bitX) * (jwString k * bitOp k bitJ) =
        bitOp k (bitX * bitJ) := by
    calc
      (jwString k * bitOp k bitX) * (jwString k * bitOp k bitJ)
          = jwString k * (bitOp k bitX * jwString k) * bitOp k bitJ := by
            simp only [Matrix.mul_assoc]
      _ = (jwString k * jwString k) * (bitOp k bitX * bitOp k bitJ) := by
            rw [← jwString_comm_bitOp_of_le (le_refl k) bitX]; simp only [Matrix.mul_assoc]
      _ = bitOp k (bitX * bitJ) := by
            rw [jwString_sq, Matrix.one_mul, ← bitOp_mul]
  have h2 :
      (jwString k * bitOp k bitJ) * (jwString k * bitOp k bitX) =
        bitOp k (bitJ * bitX) := by
    calc
      (jwString k * bitOp k bitJ) * (jwString k * bitOp k bitX)
          = jwString k * (bitOp k bitJ * jwString k) * bitOp k bitX := by
            simp only [Matrix.mul_assoc]
      _ = (jwString k * jwString k) * (bitOp k bitJ * bitOp k bitX) := by
            rw [← jwString_comm_bitOp_of_le (le_refl k) bitJ]; simp only [Matrix.mul_assoc]
      _ = bitOp k (bitJ * bitX) := by
            rw [jwString_sq, Matrix.one_mul, ← bitOp_mul]
  rw [h1, h2, ← bitOp_add, bitX_anticomm_bitJ, bitOp_zero]

private theorem jwProd_anticomm_of_lt {N : ℕ} {j k : Fin N} (hjk : j < k)
    (A B : Matrix (Fin 2) (Fin 2) ℝ) (hA0 : A 0 0 = 0) (hA1 : A 1 1 = 0) :
    (jwString j * bitOp j A) * (jwString k * bitOp k B) +
      (jwString k * bitOp k B) * (jwString j * bitOp j A) = 0 := by
  have hne : j ≠ k := ne_of_lt hjk
  have hL :
      (jwString j * bitOp j A) * (jwString k * bitOp k B) =
        -(jwString j * jwString k * bitOp j A * bitOp k B) := by
    calc
      (jwString j * bitOp j A) * (jwString k * bitOp k B)
          = jwString j * (bitOp j A * jwString k) * bitOp k B := by
            simp only [Matrix.mul_assoc]
      _ = jwString j * (-(jwString k * bitOp j A)) * bitOp k B := by
            rw [jwString_anticomm_bitOp_offdiag_of_lt hjk A hA0 hA1, neg_neg]
      _ = -(jwString j * jwString k * bitOp j A * bitOp k B) := by
            simp [Matrix.mul_assoc]
  have hR :
      (jwString k * bitOp k B) * (jwString j * bitOp j A) =
        jwString j * jwString k * bitOp j A * bitOp k B := by
    calc
      (jwString k * bitOp k B) * (jwString j * bitOp j A)
          = jwString k * (bitOp k B * jwString j) * bitOp j A := by
            simp only [Matrix.mul_assoc]
      _ = jwString k * (jwString j * bitOp k B) * bitOp j A := by
            rw [← jwString_comm_bitOp_of_le (le_of_lt hjk) B]
      _ = (jwString k * jwString j) * (bitOp k B * bitOp j A) := by
            simp only [Matrix.mul_assoc]
      _ = (jwString j * jwString k) * (bitOp j A * bitOp k B) := by
            have hdiag : jwString k * jwString j = jwString j * jwString k := by
              dsimp [jwString]
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              congr 1; ext u; ring
            rw [hdiag, bitOp_comm_of_ne hne.symm]
      _ = jwString j * jwString k * bitOp j A * bitOp k B := by
            simp only [Matrix.mul_assoc]
  rw [hL, hR, neg_add_cancel]

private theorem jwProd_anticomm_of_ne {N : ℕ} {j k : Fin N} (hne : j ≠ k)
    (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (hA0 : A 0 0 = 0) (hA1 : A 1 1 = 0)
    (hB0 : B 0 0 = 0) (hB1 : B 1 1 = 0) :
    (jwString j * bitOp j A) * (jwString k * bitOp k B) +
      (jwString k * bitOp k B) * (jwString j * bitOp j A) = 0 := by
  rcases lt_or_gt_of_ne hne with hjk | hkj
  · exact jwProd_anticomm_of_lt hjk A B hA0 hA1
  · rw [add_comm]
    exact jwProd_anticomm_of_lt hkj B A hB0 hB1

private lemma bitX_diag0 : bitX 0 0 = 0 := by simp [bitX]
private lemma bitX_diag1 : bitX 1 1 = 0 := by simp [bitX]
private lemma bitJ_diag0 : bitJ 0 0 = 0 := by simp [bitJ]
private lemma bitJ_diag1 : bitJ 1 1 = 0 := by simp [bitJ]

theorem jwPlus_anticomm_of_ne {N : ℕ} {j k : Fin N} (hne : j ≠ k) :
    jwPlus j * jwPlus k + jwPlus k * jwPlus j = 0 :=
  jwProd_anticomm_of_ne hne bitX bitX bitX_diag0 bitX_diag1 bitX_diag0 bitX_diag1

theorem jwMinus_anticomm_of_ne {N : ℕ} {j k : Fin N} (hne : j ≠ k) :
    jwMinus j * jwMinus k + jwMinus k * jwMinus j = 0 :=
  jwProd_anticomm_of_ne hne bitJ bitJ bitJ_diag0 bitJ_diag1 bitJ_diag0 bitJ_diag1

theorem jwPlus_anticomm_jwMinus_of_ne {N : ℕ} {j k : Fin N} (hne : j ≠ k) :
    jwPlus j * jwMinus k + jwMinus k * jwPlus j = 0 :=
  jwProd_anticomm_of_ne hne bitX bitJ bitX_diag0 bitX_diag1 bitJ_diag0 bitJ_diag1

end JordanWignerCliffordNN

section RectifiedBitwordOperators

/-- Read a finite register index as its low-to-high binary bit vector. The
carrier is still `Fin (2 ^ N)`; this map records its concrete binary
interpretation in the existing function-indexed register carrier. -/
def carryIndexBits (N : ℕ) (i : Fin (2 ^ N)) : Fin N → Fin 2 :=
  fun k => if i.val.testBit k.val then 1 else 0

/-- The numeric `N`-bit register indices and the function-indexed register
words are canonically equivalent by binary expansion. -/
noncomputable def carryIndexBitsEquiv (N : ℕ) : Fin (2 ^ N) ≃ (Fin N → Fin 2) := by
  have hinj : Function.Injective (carryIndexBits N) := by
    intro i j hij
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < N
    · have hbit := congrFun hij ⟨k, hk⟩
      by_cases hi : i.val.testBit k = true
      · by_cases hj : j.val.testBit k = true
        · have hj' : j.val.testBit k = true := hj
          rw [hi, hj']
        · simp [carryIndexBits, hi, hj] at hbit ⊢
      · have hi' : i.val.testBit k = false := Bool.eq_false_of_not_eq_true hi
        by_cases hj : j.val.testBit k = true
        · simp [carryIndexBits, hi', hj] at hbit ⊢
        · have hj' : j.val.testBit k = false := Bool.eq_false_of_not_eq_true hj
          rw [hi', hj']
    · have hNk : N ≤ k := le_of_not_gt hk
      have hpow : 2 ^ N ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hNk
      have hi : i.val.testBit k = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le i.isLt hpow)
      have hj : j.val.testBit k = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le j.isLt hpow)
      rw [hi, hj]
  have hcard : Fintype.card (Fin (2 ^ N)) = Fintype.card (Fin N → Fin 2) := by
    simp
  exact Equiv.ofBijective (carryIndexBits N)
    ((Fintype.bijective_iff_injective_and_card (carryIndexBits N)).mpr ⟨hinj, hcard⟩)

/-- On every retained position, the register equivalence reads exactly the
corresponding binary digit of the numeric index. -/
@[simp] theorem carryIndexBitsEquiv_apply (N : ℕ) (i : Fin (2 ^ N))
    (k : Fin N) : carryIndexBitsEquiv N i k = if i.val.testBit k.val then 1 else 0 := by
  change carryIndexBits N i k = _
  rfl

/-- Decoding the canonical numeric representative of a register word recovers
every bit coordinate, including leading zeroes. -/
theorem carryIndexBitsEquiv_symm_apply (N : ℕ) (w : Fin N → Fin 2) :
    carryIndexBitsEquiv N ((carryIndexBitsEquiv N).symm w) = w :=
  Equiv.apply_symm_apply _ _

/-- Oblique reset `bitReset0 = bitP0 + bitEPlus` maps any single-bit state vector
to `v 0 + v 1` on basis state `0` and zeroes basis state `1`. -/
theorem bitReset0_mulVec (v : Fin 2 → ℝ) :
    Matrix.mulVec bitReset0 v = ![v 0 + v 1, 0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, bitReset0, bitP0, bitEPlus]

/-- In the ungraded tensor product `M₂(ℝ)^⊗N`, phase and bit-flip operators on
distinct bit sites `j ≠ k` commute. -/
theorem ungraded_phase_comm_bitFlip {N : ℕ} {j k : Fin N} (hne : j ≠ k) :
    bitOp j bitJ * bitOp k bitX = bitOp k bitX * bitOp j bitJ :=
  bitOp_comm_of_ne hne bitJ bitX

/-- In the Koszul-graded Jordan–Wigner algebra `Cl(N, N)`, chiral phase generators
`jwMinus j` and bit-flip generators `jwPlus k` anticommute across every pair `(j, k)`. -/
theorem koszul_phase_anticomm_bitFlip {N : ℕ} (j k : Fin N) :
    jwMinus j * jwPlus k + jwPlus k * jwMinus j = 0 := by
  by_cases hjk : j = k
  · subst hjk
    rw [add_comm]
    exact jwPlus_anticomm_jwMinus_same j
  · rw [add_comm]
    exact jwPlus_anticomm_jwMinus_of_ne (Ne.symm hjk)

/-- Consequently `jwMinus j * jwPlus k` squares to `+1` for every `(j, k)`. -/
theorem koszul_phase_bitFlip_sq_eq_one {N : ℕ} (j k : Fin N) :
    (jwMinus j * jwPlus k) * (jwMinus j * jwPlus k) = 1 := by
  have hanti : jwPlus k * jwMinus j = -(jwMinus j * jwPlus k) :=
    eq_neg_of_add_eq_zero_right (koszul_phase_anticomm_bitFlip j k)
  calc
    (jwMinus j * jwPlus k) * (jwMinus j * jwPlus k)
        = jwMinus j * (jwPlus k * jwMinus j) * jwPlus k := by
          simp only [Matrix.mul_assoc]
    _ = jwMinus j * (-(jwMinus j * jwPlus k)) * jwPlus k := by
          rw [hanti]
    _ = -((jwMinus j * jwMinus j) * (jwPlus k * jwPlus k)) := by
          simp [Matrix.mul_assoc]
    _ = 1 := by
          rw [jwMinus_sq, jwPlus_sq, neg_mul, Matrix.one_mul, neg_neg]

/-- Two-bit carry transfer `carryOp 0 1` maps the basis state `![1, 0]` (`1`) to `![0, 1]` (`2`). -/
theorem carryOp_two_bit_transfers_10_to_01 :
    Matrix.mulVec (carryOp (0 : Fin 2) 1)
      (Pi.single (M := fun _ => ℝ) (![1, 0] : Fin 2 → Fin 2) 1) =
      Pi.single (M := fun _ => ℝ) (![0, 1] : Fin 2 → Fin 2) 1 := by
  ext u
  rw [Matrix.mulVec, dotProduct]
  have hsingle :
      ∀ v : Fin 2 → Fin 2, v ≠ ![1, 0] →
        carryOp (0 : Fin 2) 1 u v *
          Pi.single (M := fun _ => ℝ) (![1, 0] : Fin 2 → Fin 2) 1 v = 0 := by
    intro v hv
    simp [hv]
  rw [Finset.sum_eq_single_of_mem ![1, 0] (Finset.mem_univ _) (fun v _ hv => hsingle v hv)]
  simp only [Pi.single_apply, ↓reduceIte, mul_one]
  dsimp [carryOp]
  rw [Matrix.mul_apply]
  let mid : Fin 2 → Fin 2 := ![0, 0]
  have hmid :
      ∀ w : Fin 2 → Fin 2, w ≠ mid →
        bitOp (1 : Fin 2) bitEMinus u w * bitOp (0 : Fin 2) bitEPlus w ![1, 0] = 0 := by
    intro w hw
    by_cases hw1 : w 1 = 0
    · have hw0 : w 0 = 1 := by
        by_contra h0
        apply hw
        funext m
        fin_cases m
        · rcases fin2_cases (w 0) with ha | hb
          · simpa [mid] using congrArg Fin.val ha
          · exact False.elim (h0 hb)
        · simpa [mid] using hw1
      have hpos : ∀ m : Fin 2, m ≠ (0 : Fin 2) → w m = (![1, 0] : Fin 2 → Fin 2) m := by
        intro m hm
        fin_cases m
        · exact False.elim (hm rfl)
        · exact hw1
      rw [bitOp_apply_of_pos hpos]
      simp [bitEPlus, hw0]
    · have hneg : ¬ (∀ m : Fin 2, m ≠ (0 : Fin 2) → w m = (![1, 0] : Fin 2 → Fin 2) m) := by
        intro h
        exact hw1 (h 1 (by decide))
      rw [bitOp_apply_of_neg hneg, mul_zero]
  rw [Finset.sum_eq_single_of_mem mid (Finset.mem_univ mid) (fun w _ hw => hmid w hw)]
  have hRpos : ∀ m : Fin 2, m ≠ (0 : Fin 2) → mid m = (![1, 0] : Fin 2 → Fin 2) m := by
    intro m hm
    fin_cases m
    · exact False.elim (hm rfl)
    · rfl
  rw [bitOp_apply_of_pos hRpos]
  have hEPlus01 : bitEPlus (mid 0) ((![1, 0] : Fin 2 → Fin 2) 0) = 1 := by
    norm_num [mid, bitEPlus]
  rw [hEPlus01, mul_one]
  by_cases hu0 : u 0 = 0
  · have huLpos : ∀ m : Fin 2, m ≠ (1 : Fin 2) → u m = mid m := by
      intro m hm
      fin_cases m
      · exact hu0
      · exact False.elim (hm rfl)
    rw [bitOp_apply_of_pos huLpos]
    rcases fin2_cases (u 1) with hu1 | hu1
    · have hu_eq : u = ![0, 0] := by ext m; fin_cases m <;> simp [hu0, hu1]
      simp [hu_eq, mid, bitEMinus]
    · have hu_eq : u = ![0, 1] := by ext m; fin_cases m <;> simp [hu0, hu1]
      simp [hu_eq, mid, bitEMinus]
  · have huLneg : ¬ (∀ m : Fin 2, m ≠ (1 : Fin 2) → u m = mid m) := by
      intro h; exact hu0 (h 0 (by decide))
    have hu_ne : u ≠ ![0, 1] := by
      intro h; apply hu0; simpa using congr_fun h 0
    rw [bitOp_apply_of_neg huLneg]
    simp [hu_ne]

/-- Two-bit carry transfer `carryOp 0 1` annihilates the saturated state `![1, 1]` (`3`). -/
theorem carryOp_two_bit_annihilates_11 :
    Matrix.mulVec (carryOp (0 : Fin 2) 1)
      (Pi.single (M := fun _ => ℝ) (![1, 1] : Fin 2 → Fin 2) 1) = 0 := by
  ext u
  rw [Matrix.mulVec, dotProduct]
  have hsingle :
      ∀ v : Fin 2 → Fin 2, v ≠ ![1, 1] →
        carryOp (0 : Fin 2) 1 u v *
          Pi.single (M := fun _ => ℝ) (![1, 1] : Fin 2 → Fin 2) 1 v = 0 := by
    intro v hv
    simp [hv]
  rw [Finset.sum_eq_single_of_mem ![1, 1] (Finset.mem_univ _) (fun v _ hv => hsingle v hv)]
  simp only [Pi.single_apply, ↓reduceIte, mul_one]
  dsimp [carryOp]
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases hw1 : w 1 = 1
  · by_cases hpos : ∀ m : Fin 2, m ≠ (1 : Fin 2) → u m = w m
    · rw [bitOp_apply_of_pos hpos]
      have hEM : bitEMinus (u 1) (w 1) = 0 := by
        rcases fin2_cases (u 1) with hu | hu <;> simp [bitEMinus, hw1, hu]
      rw [hEM, zero_mul]
    · have hneg : ¬ (∀ m : Fin 2, m ≠ (1 : Fin 2) → u m = w m) := hpos
      rw [bitOp_apply_of_neg hneg, zero_mul]
  · have hneg : ¬ (∀ m : Fin 2, m ≠ (0 : Fin 2) → w m = (![1, 1] : Fin 2 → Fin 2) m) := by
      intro h
      exact hw1 (h 1 (by decide))
    rw [bitOp_apply_of_neg hneg, mul_zero]

/-- Unitary `N`-bit ripple incrementer `x ↦ (x + 1) mod 2^N` on `Fin (2 ^ N)`. -/
def carryInc (N : ℕ) : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ :=
  Matrix.of fun i j => if i.val = (j.val + 1) % 2 ^ N then 1 else 0

/-- Modular successor on the compact numeric register index. -/
def carrySuccIndex {N : ℕ} (i : Fin (2 ^ N)) : Fin (2 ^ N) :=
  ⟨(i.val + 1) % 2 ^ N, Nat.mod_lt _ (pow_pos (by decide) N)⟩

/-- Reindex the numeric incrementer onto the repository's function-indexed
binary-word carrier. This is the concrete bridge between the two register
presentations; it does not identify a Boolean mask with an operator. -/
noncomputable def carryIncOnWords (N : ℕ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ :=
  Matrix.reindex (carryIndexBitsEquiv N) (carryIndexBitsEquiv N) (carryInc N)

/-- Entry formula for the incrementer after transport to binary words. -/
theorem carryIncOnWords_apply {N : ℕ} (u v : Fin N → Fin 2) :
    carryIncOnWords N u v =
      if u = carryIndexBitsEquiv N
        (carrySuccIndex (N := N) ((carryIndexBitsEquiv N).symm v))
      then 1 else 0 := by
  let e := carryIndexBitsEquiv N
  have hcond :
      (e.symm u).val = ((e.symm v).val + 1) % 2 ^ N ↔
        u = e (carrySuccIndex (N := N) (e.symm v)) := by
    constructor
    · intro h
      have h' : e.symm u = carrySuccIndex (N := N) (e.symm v) := Fin.ext h
      calc
        u = e (e.symm u) := by simp
        _ = e (carrySuccIndex (N := N) (e.symm v)) := congrArg e h'
    · intro h
      have h' := congrArg e.symm h
      have h'' : e.symm u = carrySuccIndex (N := N) (e.symm v) := by
        simpa using h'
      exact congrArg Fin.val h''
  change (if (e.symm u).val = ((e.symm v).val + 1) % 2 ^ N then 1 else 0) = _
  simp [hcond, e]

/-- The transported incrementer sends each word basis vector to the word
obtained by decoding its numeric successor. In particular, the wrap from the
all-ones word is retained as a genuine register state transition. -/
theorem carryIncOnWords_mulVec_single {N : ℕ} (w : Fin N → Fin 2) :
    Matrix.mulVec (carryIncOnWords N) (Pi.single (M := fun _ => ℝ) w 1) =
      Pi.single (M := fun _ => ℝ)
        (carryIndexBitsEquiv N
          (carrySuccIndex (N := N) ((carryIndexBitsEquiv N).symm w))) 1 := by
  rw [Matrix.mulVec_single_one]
  ext u
  by_cases hu : u = carryIndexBitsEquiv N
      (carrySuccIndex (N := N) ((carryIndexBitsEquiv N).symm w))
  · subst u
    simp [carryIncOnWords_apply]
  · simp [carryIncOnWords_apply, hu]

private lemma succ_mod_pow2_inj {N : ℕ} {i j : Fin (2 ^ N)}
    (h : (i.val + 1) % 2 ^ N = (j.val + 1) % 2 ^ N) : i = j := by
  ext
  have hi := i.isLt
  have hj := j.isLt
  by_cases hi1 : i.val + 1 < 2 ^ N <;> by_cases hj1 : j.val + 1 < 2 ^ N
  · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at h; omega
  · have hj_eq : j.val + 1 = 2 ^ N := by omega
    rw [Nat.mod_eq_of_lt hi1, hj_eq, Nat.mod_self] at h
    omega
  · have hi_eq : i.val + 1 = 2 ^ N := by omega
    rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj1] at h
    omega
  · have hi_eq : i.val + 1 = 2 ^ N := by omega
    have hj_eq : j.val + 1 = 2 ^ N := by omega
    omega

theorem carryInc_transpose_mul_self (N : ℕ) :
    (carryInc N)ᵀ * carryInc N = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  let k0 : Fin (2 ^ N) := ⟨(i.val + 1) % 2 ^ N, Nat.mod_lt _ (pow_pos (by decide) N)⟩
  have hzero : ∀ k : Fin (2 ^ N), k ≠ k0 →
      (carryInc N)ᵀ i k * carryInc N k j = 0 := by
    intro k hk
    have hval : k.val ≠ (i.val + 1) % 2 ^ N := fun h => hk (Fin.ext h)
    simp [carryInc, hval]
  rw [Finset.sum_eq_single_of_mem k0 (Finset.mem_univ k0) (fun k _ hk => hzero k hk)]
  by_cases hij : i = j
  · subst hij; simp [carryInc, k0]
  · have hne : (i.val + 1) % 2 ^ N ≠ (j.val + 1) % 2 ^ N :=
      fun h => hij (succ_mod_pow2_inj h)
    simp [carryInc, k0, hij, hne]

theorem carryInc_mul_transpose_self (N : ℕ) :
    carryInc N * (carryInc N)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hpow : 0 < 2 ^ N := pow_pos (by decide) N
  let k0 : Fin (2 ^ N) := ⟨(i.val + (2 ^ N - 1)) % 2 ^ N, Nat.mod_lt _ hpow⟩
  have hk0_succ : (k0.val + 1) % 2 ^ N = i.val := by
    dsimp [k0]
    by_cases hi0 : i.val = 0
    · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega : 2 ^ N - 1 < 2 ^ N)]
      have hsum : 2 ^ N - 1 + 1 = 2 ^ N := by omega
      rw [hsum, Nat.mod_self]
    · have hi : i.val < 2 ^ N := i.isLt
      have hge : 2 ^ N ≤ i.val + (2 ^ N - 1) := by omega
      have hdiff : i.val + (2 ^ N - 1) - 2 ^ N = i.val - 1 := by omega
      have hmod1 : (i.val + (2 ^ N - 1)) % 2 ^ N = i.val - 1 := by
        rw [Nat.mod_eq_sub_mod hge, hdiff, Nat.mod_eq_of_lt (by omega : i.val - 1 < 2 ^ N)]
      rw [hmod1]
      have hsub1 : i.val - 1 + 1 = i.val := by omega
      rw [hsub1, Nat.mod_eq_of_lt hi]
  have hzero : ∀ k : Fin (2 ^ N), k ≠ k0 →
      carryInc N i k * (carryInc N)ᵀ k j = 0 := by
    intro k hk
    have hneq : i.val ≠ (k.val + 1) % 2 ^ N := by
      intro heq
      apply hk
      apply succ_mod_pow2_inj
      rw [hk0_succ]
      exact heq.symm
    simp [carryInc, hneq]
  rw [Finset.sum_eq_single_of_mem k0 (Finset.mem_univ k0) (fun k _ hk => hzero k hk)]
  by_cases hij : i = j
  · subst hij; simp [carryInc, hk0_succ]
  · have hij_val : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
    simp [carryInc, hij, hk0_succ, hij_val]

/-- The increment matrix sends each computational basis vector to the basis
vector indexed by its cyclic successor. This records the actual state action,
not just the orthogonality of the permutation matrix. -/
theorem carryInc_mulVec_single {N : ℕ} (j : Fin (2 ^ N)) :
    Matrix.mulVec (carryInc N)
        (Pi.single (M := fun _ => ℝ) j 1) =
      Pi.single (M := fun _ => ℝ)
        ⟨(j.val + 1) % 2 ^ N, Nat.mod_lt _ (pow_pos (by decide) N)⟩ 1 := by
  rw [Matrix.mulVec_single_one]
  ext i
  change carryInc N i j =
    Pi.single (M := fun _ => ℝ)
      ⟨(j.val + 1) % 2 ^ N, Nat.mod_lt _ (pow_pos (by decide) N)⟩ 1 i
  by_cases h : i.val = (j.val + 1) % 2 ^ N
  · have hi : i = ⟨(j.val + 1) % 2 ^ N,
        Nat.mod_lt _ (pow_pos (by decide) N)⟩ := Fin.ext h
    simp [carryInc, hi]
  · have hne : i ≠ ⟨(j.val + 1) % 2 ^ N,
        Nat.mod_lt _ (pow_pos (by decide) N)⟩ := by
      intro heq
      exact h (congrArg Fin.val heq)
    simp [carryInc, h, hne]

/-- Iterating the incrementer `n` times sends each computational basis vector
to the state whose numeric index is increased by `n` modulo `2^N`. -/
theorem carryInc_pow_mulVec_single {N : ℕ} (n : ℕ) (j : Fin (2 ^ N)) :
    Matrix.mulVec (carryInc N ^ n)
        (Pi.single (M := fun _ => ℝ) j 1) =
      Pi.single (M := fun _ => ℝ)
        ⟨(j.val + n) % 2 ^ N, Nat.mod_lt _ (pow_pos (by decide) N)⟩ 1 := by
  induction n generalizing j with
  | zero =>
      rw [pow_zero, Matrix.one_mulVec]
      congr 1
      apply Fin.ext
      exact (Nat.mod_eq_of_lt j.isLt).symm
  | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, carryInc_mulVec_single, ih]
      congr 1
      apply Fin.ext
      have hmod :
          (((j.val + 1) % 2 ^ N) + n) % 2 ^ N =
            (j.val + (n + 1)) % 2 ^ N := by
        calc
          (((j.val + 1) % 2 ^ N) + n) % 2 ^ N =
              (j.val + 1 + n) % 2 ^ N := by
                exact (Nat.mod_modEq (j.val + 1) (2 ^ N)).add
                  (Nat.ModEq.refl n)
          _ = (j.val + (n + 1)) % 2 ^ N := by
            congr 1
            rw [Nat.add_assoc, Nat.add_comm 1 n]
      exact hmod

/-- The cyclic incrementer has exact order dividing the number of register
states: one full traversal returns every basis vector and therefore the whole
matrix to the identity. -/
theorem carryInc_pow_numStates (N : ℕ) :
    carryInc N ^ (2 ^ N) = 1 := by
  have hstate (j : Fin (2 ^ N)) :
      ⟨(j.val + 2 ^ N) % 2 ^ N,
        Nat.mod_lt _ (pow_pos (by decide) N)⟩ = j := by
    apply Fin.ext
    change (j.val + 2 ^ N) % 2 ^ N = j.val
    calc
      (j.val + 2 ^ N) % 2 ^ N = j.val % 2 ^ N := Nat.add_mod_right _ _
      _ = j.val := Nat.mod_eq_of_lt j.isLt
  have hvec (j : Fin (2 ^ N)) :
      Matrix.mulVec (carryInc N ^ (2 ^ N))
          (Pi.single (M := fun _ => ℝ) j 1) =
        Pi.single (M := fun _ => ℝ) j 1 := by
    rw [carryInc_pow_mulVec_single]
    exact congrArg (fun k : Fin (2 ^ N) =>
      Pi.single (M := fun _ => ℝ) k 1) (hstate j)
  ext i j
  have hv := hvec j
  rw [Matrix.mulVec_single_one] at hv
  have hentry := congrFun hv i
  simpa [Matrix.one_apply, Pi.single_apply] using hentry


/-- LSB-even-to-even block of `carryInc (N + 1)` vanishes (parity bit always flips `0 → 1`). -/
theorem carryInc_succ_even_even {N : ℕ} (i j : Fin (2 ^ N)) :
    carryInc (N + 1)
        ⟨2 * i.val, by have := i.isLt; rw [pow_succ']; omega⟩
        ⟨2 * j.val, by have := j.isLt; rw [pow_succ']; omega⟩ = 0 := by
  have hj : 2 * j.val + 1 < 2 ^ (N + 1) := by
    have := j.isLt; rw [pow_succ']; omega
  have heq : 2 * i.val ≠ (2 * j.val + 1) % 2 ^ (N + 1) := by
    rw [Nat.mod_eq_of_lt hj]; omega
  simp [carryInc, heq]

/-- LSB-even input increments cleanly to LSB-odd on the identical upper register `(I_{2^N})`. -/
theorem carryInc_succ_even_odd {N : ℕ} (i j : Fin (2 ^ N)) :
    carryInc (N + 1)
        ⟨2 * i.val + 1, by have := i.isLt; rw [pow_succ']; omega⟩
        ⟨2 * j.val, by have := j.isLt; rw [pow_succ']; omega⟩ =
      (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ) i j := by
  have hj : 2 * j.val + 1 < 2 ^ (N + 1) := by
    have := j.isLt; rw [pow_succ']; omega
  rw [carryInc, Matrix.of_apply, Nat.mod_eq_of_lt hj, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [hij, hne]

/-- LSB-odd input carries into the upper `N`-bit register via recursive `carryInc N`. -/
theorem carryInc_succ_odd_even {N : ℕ} (i j : Fin (2 ^ N)) :
    carryInc (N + 1)
        ⟨2 * i.val, by have := i.isLt; rw [pow_succ']; omega⟩
        ⟨2 * j.val + 1, by have := j.isLt; rw [pow_succ']; omega⟩ =
      carryInc N i j := by
  have hmod : (2 * j.val + 1 + 1) % 2 ^ (N + 1) = 2 * ((j.val + 1) % 2 ^ N) := by
    have h2 : 2 * j.val + 1 + 1 = 2 * (j.val + 1) := by ring
    rw [h2, pow_succ', Nat.mul_mod_mul_left]
  simp only [carryInc, Matrix.of_apply, hmod]
  by_cases h : i.val = (j.val + 1) % 2 ^ N
  · simp [h]
  · simp [h]

/-- LSB-odd-to-odd block of `carryInc (N + 1)` vanishes (parity bit always flips `1 → 0`). -/
theorem carryInc_succ_odd_odd {N : ℕ} (i j : Fin (2 ^ N)) :
    carryInc (N + 1)
        ⟨2 * i.val + 1, by have := i.isLt; rw [pow_succ']; omega⟩
        ⟨2 * j.val + 1, by have := j.isLt; rw [pow_succ']; omega⟩ = 0 := by
  have hmod : (2 * j.val + 1 + 1) % 2 ^ (N + 1) = 2 * ((j.val + 1) % 2 ^ N) := by
    have h2 : 2 * j.val + 1 + 1 = 2 * (j.val + 1) := by ring
    rw [h2, pow_succ', Nat.mul_mod_mul_left]
  have heq : 2 * i.val + 1 ≠ (2 * j.val + 1 + 1) % 2 ^ (N + 1) := by
    rw [hmod]; omega
  simp [carryInc, heq]

/-- Reinsert the least significant bit in a numeric register index. The first
coordinate is the bit and the second is the upper register. -/
def carryIndexLSB {N : ℕ} (b : Fin 2) (i : Fin (2 ^ N)) :
    Fin (2 ^ (N + 1)) :=
  ⟨2 * i.val + b.val, by
    have hi := i.isLt
    have hb := b.isLt
    rw [pow_succ']
    omega⟩

/-- The recursive incrementer written as a two-by-two matrix of blocks. Rows
and columns are indexed by the least significant bit; each entry is an
operator on the remaining `N` bits. -/
def carryIncLSBBlocks (N : ℕ) :
    Matrix (Fin 2) (Fin 2) (Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ) :=
  Matrix.of fun r c =>
    if r = 0 then
      if c = 0 then 0 else carryInc N
    else if c = 0 then 1 else 0

/-- Exact block recurrence for the flat cyclic incrementer. In block form this
is `[[0, carryInc N], [I, 0]]`; the upper-right block carries through the
least-significant one bit. -/
theorem carryInc_succ_lsb_block_entry {N : ℕ}
    (r c : Fin 2) (i j : Fin (2 ^ N)) :
    carryInc (N + 1) (carryIndexLSB r i) (carryIndexLSB c j) =
      carryIncLSBBlocks N r c i j := by
  fin_cases r <;> fin_cases c
  · simpa [carryIndexLSB, carryIncLSBBlocks] using
      (carryInc_succ_even_even i j)
  · simpa [carryIndexLSB, carryIncLSBBlocks] using
      (carryInc_succ_odd_even i j)
  · simpa [carryIndexLSB, carryIncLSBBlocks] using
      (carryInc_succ_even_odd i j)
  · simpa [carryIndexLSB, carryIncLSBBlocks] using
      (carryInc_succ_odd_odd i j)

end RectifiedBitwordOperators

section ByteRadixAccumulator

/-- Modulus table mirrored from `ozaki2::kHostModuli` in
`tools/fmd_proto/ozaki2_crt_engine.cuh`, preserving its array order. The first
entry is the specialized radix-256 lane; the remaining entries are odd. -/
def ozaki2CRTModulus (i : Fin 16) : ℕ :=
  match i.val with
  | 0 => 256
  | 1 => 255
  | 2 => 253
  | 3 => 251
  | 4 => 247
  | 5 => 241
  | 6 => 239
  | 7 => 233
  | 8 => 229
  | 9 => 227
  | 10 => 223
  | 11 => 211
  | 12 => 199
  | 13 => 197
  | 14 => 193
  | 15 => 191
  | _ => 0

/-- Exact product of the sixteen moduli mirrored from the CUDA source table.
This is the reconstruction range available to the current CRT lane set. -/
theorem ozaki2CRTModulus_product :
    ∏ i : Fin 16, ozaki2CRTModulus i = 48573661604738456689050873890285909760 := by
  decide

/-- The source CRT table provides a strict 126-bit reconstruction range,
fitting in the unsigned 128-bit Garner accumulator. -/
theorem ozaki2CRTModulus_product_capacity :
    2 ^ 125 < (∏ i : Fin 16, ozaki2CRTModulus i) ∧
      (∏ i : Fin 16, ozaki2CRTModulus i) < 2 ^ 126 := by
  rw [ozaki2CRTModulus_product]
  norm_num

/-- Every active CUDA modulus lies in the range supported by the exact
32-bit floor-reciprocal Barrett proof. -/
theorem ozaki2CRTModulus_range (i : Fin 16) :
    2 ≤ ozaki2CRTModulus i ∧ ozaki2CRTModulus i ≤ 256 := by
  fin_cases i <;> norm_num [ozaki2CRTModulus]

/-- Every non-special modulus-table entry is below the signed-byte radix;
index zero is reserved for the separate modulus-256 branch. -/
theorem ozaki2CRTModulus_lt_256_of_ne_zero (i : Fin 16) (hi : i ≠ 0) :
    ozaki2CRTModulus i < 256 := by
  fin_cases i
  · exact absurd rfl hi
  all_goals norm_num [ozaki2CRTModulus]

/-- The sixteen distinct CRT moduli in the CUDA source table are pairwise
coprime. This is checked on the actual finite table, including its composite
entries 256, 255, 253, and 247. -/
theorem ozaki2CRTModulus_pairwise_coprime (i j : Fin 16) (hij : i ≠ j) :
    Nat.Coprime (ozaki2CRTModulus i) (ozaki2CRTModulus j) := by
  revert hij i j
  decide

/-- Residues modulo all sixteen source CRT moduli determine a unique natural
number in the canonical reconstruction interval. This is the uniqueness
property required of the Garner reconstruction result, independent of its
particular implementation. -/
theorem ozaki2CRT_residues_injective (x y : ℕ)
    (hx : x < ∏ i : Fin 16, ozaki2CRTModulus i)
    (hy : y < ∏ i : Fin 16, ozaki2CRTModulus i)
    (hres : ∀ i : Fin 16, x % ozaki2CRTModulus i = y % ozaki2CRTModulus i) :
    x = y := by
  let moduli : Fin 16 → ℕ := ozaki2CRTModulus
  have hpair : (List.ofFn moduli).Pairwise Nat.Coprime := by
    rw [List.pairwise_ofFn]
    intro i j hij
    exact ozaki2CRTModulus_pairwise_coprime i j (Fin.ne_of_lt hij)
  have hmod : x ≡ y [MOD (List.ofFn moduli).prod] := by
    apply (Nat.modEq_list_prod_iff hpair).2
    intro i
    change x % (List.ofFn moduli).get i = y % (List.ofFn moduli).get i
    rw [List.get_ofFn]
    exact hres i
  have hprod : (List.ofFn moduli).prod = ∏ i : Fin 16, ozaki2CRTModulus i := by
    dsimp [moduli]
    exact Fin.prod_ofFn ozaki2CRTModulus
  have hmod' : x ≡ y [MOD (∏ i : Fin 16, ozaki2CRTModulus i)] := by
    rw [← hprod]
    exact hmod
  exact hmod'.eq_of_lt_of_lt hx hy

/-- Nonnegative accumulator for the seven low bytes of a 56-bit mantissa,
weighted by residues modulo a modulus no larger than the byte radix. -/
def byteRadixAccumulator (bytes weights : Fin 7 → ℕ) : ℕ :=
  ∑ j : Fin 7, bytes j * weights j

/-- Mathematical unsigned four-lane dot product represented by the low packed
word consumed by the first CUDA `__dp4a` call. -/
def byteDot4Model (bytes weights : Fin 7 → ℕ) : ℕ :=
  bytes 0 * weights 0 + bytes 1 * weights 1 +
    bytes 2 * weights 2 + bytes 3 * weights 3

/-- Mathematical unsigned three-lane dot product represented by the high
packed word; its fourth byte lane is zero in the CUDA source. -/
def byteDot3Model (bytes weights : Fin 7 → ℕ) : ℕ :=
  bytes 4 * weights 4 + bytes 5 * weights 5 + bytes 6 * weights 6

/-- Little-endian packing of four unsigned byte values into a natural-number
model of a 32-bit word. The callers provide byte-range hypotheses below. -/
def bytePack4 (b : Fin 4 → ℕ) : ℕ :=
  b 0 + 256 * b 1 + 256 ^ 2 * b 2 + 256 ^ 3 * b 3

/-- Four byte-range lanes fit exactly in an unsigned 32-bit packed word. -/
theorem bytePack4_lt_twoPow32 (b : Fin 4 → ℕ) (hb : ∀ k, b k ≤ 255) :
    bytePack4 b < 2 ^ 32 := by
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  norm_num [bytePack4] at *
  omega

/-- The unsigned byte lane at position `k` of a packed word. -/
def byteLane4 (word : ℕ) (k : Fin 4) : ℕ :=
  word / 256 ^ k.val % 256

/-- Packing four byte-range values and extracting their unsigned lanes recovers
the original lane values. The proof uses fixed-radix arithmetic, not an axiom
about a device intrinsic. -/
theorem byteLane4_bytePack4 (b : Fin 4 → ℕ) (hb : ∀ k, b k ≤ 255)
    (k : Fin 4) : byteLane4 (bytePack4 b) k = b k := by
  fin_cases k
  · have h0 := hb 0
    have h1 := hb 1
    have h2 := hb 2
    have h3 := hb 3
    norm_num [byteLane4, bytePack4] at *
    omega
  · have h0 := hb 0
    have h1 := hb 1
    have h2 := hb 2
    have h3 := hb 3
    norm_num [byteLane4, bytePack4] at *
    omega
  · have h0 := hb 0
    have h1 := hb 1
    have h2 := hb 2
    have h3 := hb 3
    norm_num [byteLane4, bytePack4] at *
    omega
  · have h0 := hb 0
    have h1 := hb 1
    have h2 := hb 2
    have h3 := hb 3
    norm_num [byteLane4, bytePack4] at *
    omega

/-- Model of CUDA's unsigned `__dp4a` lane operation: four unsigned byte
products accumulated in an unsigned integer. The CUDA header maps the unsigned
overload to `dp4a.u32.u32`; this definition records that lane-level arithmetic. -/
def dp4aUnsignedModel (a b : ℕ) : ℕ :=
  ∑ k : Fin 4, byteLane4 a k * byteLane4 b k

/-- On packed four-byte inputs, the unsigned dot-product lane model equals the
sum of the four byte products. -/
theorem dp4aUnsignedModel_bytePack4 (a b : Fin 4 → ℕ)
    (ha : ∀ k, a k ≤ 255) (hb : ∀ k, b k ≤ 255) :
    dp4aUnsignedModel (bytePack4 a) (bytePack4 b) =
      ∑ k : Fin 4, a k * b k := by
  unfold dp4aUnsignedModel
  simp_rw [byteLane4_bytePack4 a ha, byteLane4_bytePack4 b hb]

/-- Low four lanes of the seven-byte fast-path input or radix table. -/
def byteLow4 (values : Fin 7 → ℕ) : Fin 4 → ℕ :=
  fun k => values ⟨k.val, by omega⟩

/-- High packed lanes contain bytes 4, 5, and 6 followed by a zero lane. -/
def byteHigh4 (values : Fin 7 → ℕ) : Fin 4 → ℕ :=
  fun k => if h : k.val < 3 then values ⟨k.val + 4, by omega⟩ else 0

/-- The two unsigned four-lane packed dot products reproduce exactly the
seven-term source accumulator: the high word's fourth lane contributes zero. -/
theorem dp4aUnsignedModel_byteRadixPair (bytes weights : Fin 7 → ℕ)
    (hbytes : ∀ j, bytes j ≤ 255) (hweights : ∀ j, weights j ≤ 255) :
    dp4aUnsignedModel (bytePack4 (byteLow4 bytes))
        (bytePack4 (byteLow4 weights)) +
      dp4aUnsignedModel (bytePack4 (byteHigh4 bytes))
        (bytePack4 (byteHigh4 weights)) =
      byteDot4Model bytes weights + byteDot3Model bytes weights := by
  have hloBytes : ∀ k, byteLow4 bytes k ≤ 255 := fun k => hbytes _
  have hloWeights : ∀ k, byteLow4 weights k ≤ 255 := fun k => hweights _
  have hhiBytes : ∀ k, byteHigh4 bytes k ≤ 255 := by
    intro k
    by_cases hk : k.val < 3
    · simp [byteHigh4, hk]
      exact hbytes _
    · simp [byteHigh4, hk]
  have hhiWeights : ∀ k, byteHigh4 weights k ≤ 255 := by
    intro k
    by_cases hk : k.val < 3
    · simp [byteHigh4, hk]
      exact hweights _
    · simp [byteHigh4, hk]
  rw [dp4aUnsignedModel_bytePack4 (byteLow4 bytes) (byteLow4 weights)
      hloBytes hloWeights,
    dp4aUnsignedModel_bytePack4 (byteHigh4 bytes) (byteHigh4 weights)
      hhiBytes hhiWeights]
  norm_num [byteLow4, byteHigh4, byteDot4Model, byteDot3Model,
    Fin.sum_univ_succ]; omega

/-- The two packed dot-product groups used by the source kernel sum to the
seven-term byte accumulator. This is the arithmetic refinement of its two
`__dp4a` accumulations; instruction-level signedness and overflow remain
separate implementation obligations. -/
theorem byteRadixAccumulator_eq_dp4a_pair (bytes weights : Fin 7 → ℕ) :
    byteRadixAccumulator bytes weights =
      byteDot4Model bytes weights + byteDot3Model bytes weights := by
  norm_num [byteRadixAccumulator, byteDot4Model, byteDot3Model,
    Fin.sum_univ_succ]; omega

/-- Positional integer represented by seven unsigned bytes in radix 256. -/
def byteRadixValue (bytes : Fin 7 → ℕ) : ℕ :=
  ∑ j : Fin 7, bytes j * 256 ^ j.val

/-- The `j`th little-endian byte of a nonnegative integer. This models the
unsigned shifts and byte extraction used by `prep_dp4a_mag` after the CUDA
fast-path check has established that the input is below `2^56`. -/
def byteDigit (u : ℕ) (j : Fin 7) : ℕ :=
  u / 256 ^ j.val % 256

/-- Every extracted base-256 digit is an unsigned byte. -/
theorem byteDigit_le_255 (u : ℕ) (j : Fin 7) : byteDigit u j ≤ 255 := by
  unfold byteDigit
  have h := Nat.mod_lt (u / 256 ^ j.val) (by norm_num : 0 < 256)
  omega

/-- Seven little-endian bytes reconstruct exactly every integer below
`2^56`. This is the arithmetic link from the `uint64_t` magnitude split in
`prep_dp4a_mag` to the positional-byte model used by the packed-dot proofs. -/
theorem byteRadixValue_byteDigit (u : ℕ) (hu : u < 2 ^ 56) :
    byteRadixValue (byteDigit u) = u := by
  have h0 := Nat.mod_add_div u 256
  have h1 := Nat.mod_add_div (u / 256) 256
  have h2 := Nat.mod_add_div (u / 256 ^ 2) 256
  have h3 := Nat.mod_add_div (u / 256 ^ 3) 256
  have h4 := Nat.mod_add_div (u / 256 ^ 4) 256
  have h5 := Nat.mod_add_div (u / 256 ^ 5) 256
  have h6 := Nat.mod_add_div (u / 256 ^ 6) 256
  have htop : u / 256 ^ 7 = 0 := by
    apply Nat.div_eq_of_lt
    simpa [show 256 ^ 7 = 2 ^ 56 by norm_num] using hu
  rw [byteRadixValue]
  norm_num [byteDigit, Nat.div_div_eq_div_mul, Fin.sum_univ_succ,
    show 256 ^ 7 = 2 ^ 56 by norm_num] at h0 h1 h2 h3 h4 h5 h6 htop ⊢
  omega

/-- The first four extracted digits are exactly the low 32-bit packed word
formed by the CUDA cast `(uint32_t)u`. -/
theorem bytePack4_lowDigits_eq_mod32 (u : ℕ) (hu : u < 2 ^ 56) :
    bytePack4 (byteLow4 (byteDigit u)) = u % 2 ^ 32 := by
  have hfull := byteRadixValue_byteDigit u hu
  norm_num [byteRadixValue, bytePack4, byteLow4, byteDigit,
    Fin.sum_univ_succ, Nat.div_div_eq_div_mul] at hfull ⊢
  omega

/-- The upper three extracted digits are exactly the high 24 bits of the
56-bit fast-path magnitude, packed as the CUDA value `(uint32_t)(u >> 32)`;
its fourth byte lane is zero. -/
theorem bytePack4_highDigits_eq_div32 (u : ℕ) (hu : u < 2 ^ 56) :
    bytePack4 (byteHigh4 (byteDigit u)) = u / 2 ^ 32 := by
  have hfull := byteRadixValue_byteDigit u hu
  have htop : u / 2 ^ 56 = 0 := by
    apply Nat.div_eq_of_lt
    exact hu
  norm_num [byteRadixValue, bytePack4, byteHigh4, byteDigit,
    Fin.sum_univ_succ, Nat.div_div_eq_div_mul] at hfull htop ⊢
  omega

/-- Replacing each radix weight by its residue modulo `p` preserves the value
of a seven-byte positional integer modulo `p`. This is the exact arithmetic
behind folding byte slices before the CRT reduction. -/
theorem byteRadixAccumulator_mod_eq_value (bytes : Fin 7 → ℕ) (p : ℕ) :
    byteRadixAccumulator bytes (fun j => 256 ^ j.val % p) % p =
      byteRadixValue bytes % p := by
  unfold byteRadixAccumulator byteRadixValue
  change (∑ j : Fin 7, bytes j * (256 ^ j.val % p)) ≡
    (∑ j : Fin 7, bytes j * 256 ^ j.val) [MOD p]
  apply Nat.ModEq.sum
  intro j hj
  exact (Nat.mod_modEq (256 ^ j.val) p).mul_left (bytes j)

/-- Seven unsigned byte products, with each weight a byte, fit in the stated
exact integer bound. This is the accumulator bound for the two packed
four-byte/three-byte dot products before modular reduction. -/
theorem byteRadixAccumulator_le (bytes weights : Fin 7 → ℕ)
    (hbytes : ∀ j, bytes j ≤ 255) (hweights : ∀ j, weights j ≤ 255) :
    byteRadixAccumulator bytes weights ≤ 7 * 255 * 255 := by
  unfold byteRadixAccumulator
  calc
    ∑ j : Fin 7, bytes j * weights j ≤ ∑ _j : Fin 7, 255 * 255 := by
      apply Finset.sum_le_sum
      intro j hj
      exact Nat.mul_le_mul (hbytes j) (hweights j)
    _ = 7 * 255 * 255 := by norm_num

/-- The byte-radix accumulator is strictly below the unsigned 32-bit range.
Consequently its mathematical sum cannot overflow the `uint32` accumulator
used by the byte-dot-product path. This bound alone does not establish the
correctness of a particular CUDA intrinsic or Barrett quotient. -/
theorem byteRadixAccumulator_lt_twoPow32 (bytes weights : Fin 7 → ℕ)
    (p : ℕ) (hp : p ≤ 256)
    (hbytes : ∀ j, bytes j ≤ 255) (hweights : ∀ j, weights j < p) :
    byteRadixAccumulator bytes weights < 2 ^ 32 := by
  have hweightsByte : ∀ j, weights j ≤ 255 := by
    intro j
    have hwt := lt_of_lt_of_le (hweights j) hp
    omega
  have h := byteRadixAccumulator_le bytes weights hbytes hweightsByte
  norm_num at h ⊢
  omega

/-- With byte coefficients and residue weights below a modulus at most 127,
the seven-term accumulator is at most 224910. This narrower bound does not
cover all active Ozaki CRT moduli, whose source table reaches 255. -/
theorem byteRadixAccumulator_le_224910 (bytes weights : Fin 7 → ℕ)
    (p : ℕ) (hp : p ≤ 127)
    (hbytes : ∀ j, bytes j ≤ 255) (hweights : ∀ j, weights j < p) :
    byteRadixAccumulator bytes weights ≤ 224910 := by
  have hweights' : ∀ j, weights j ≤ 126 := by
    intro j
    have hwt := lt_of_lt_of_le (hweights j) hp
    omega
  unfold byteRadixAccumulator
  calc
    ∑ j : Fin 7, bytes j * weights j ≤ ∑ _j : Fin 7, 255 * 126 := by
      apply Finset.sum_le_sum
      intro j hj
      exact Nat.mul_le_mul (hbytes j) (hweights' j)
    _ = 224910 := by norm_num

/-- The maximal nonnegative seven-byte dot-product accumulator times the
worst-case modulus correction factor is strictly below the 32-bit range. -/
theorem byteRadixAccumulator_barrett_product_lt_twoPow32
    (bytes weights : Fin 7 → ℕ) (p : ℕ) (hp : p ≤ 127)
    (hbytes : ∀ j, bytes j ≤ 255) (hweights : ∀ j, weights j < p) :
    byteRadixAccumulator bytes weights * p * (p - 1) < 2 ^ 32 := by
  have hacc := byteRadixAccumulator_le_224910 bytes weights p hp hbytes hweights
  have hpm : p - 1 ≤ 126 := by omega
  calc
    byteRadixAccumulator bytes weights * p * (p - 1) ≤ 224910 * 127 * 126 := by
      exact Nat.mul_le_mul (Nat.mul_le_mul hacc hp) hpm
    _ < 2 ^ 32 := by norm_num

/-- One-step Barrett correction applied after an approximate quotient has
produced a nonnegative remainder below `2p`. -/
def barrettCorrectOnce (r p : ℕ) : ℕ := if r < p then r else r - p

/-- The provisional remainder associated to a proposed quotient `q`. -/
def barrettResidual (u q p : ℕ) : ℕ := u - q * p

/-- Quotient estimate used by the source's floor-reciprocal Barrett step.
`B / p` is the stored reciprocal and the quotient is computed in radix `B`. -/
def reciprocalBarrettQuotient (u p B : ℕ) : ℕ := u * (B / p) / B

/-- For `0 < p ≤ B` and `u < B`, the floor-reciprocal quotient underestimates
the exact quotient by at most one. These are precisely the bounds needed for a
single conditional remainder correction. -/
theorem reciprocalBarrettQuotient_bounds (u p B : ℕ)
    (hp : 0 < p) (hpB : p ≤ B) (hu : u < B) :
    let q := reciprocalBarrettQuotient u p B
    q * p ≤ u ∧ u < (q + 2) * p := by
  let mu := B / p
  let q := u * mu / B
  have hBpos : 0 < B := lt_of_lt_of_le hp hpB
  have hmuPos : 0 < mu := by
    dsimp [mu]
    exact Nat.div_pos hpB hp
  have hmuMul : mu * p ≤ B := by
    dsimp [mu]
    exact Nat.div_mul_le_self B p
  have hqDiv : q * B ≤ u * mu := by
    dsimp [q]
    exact Nat.div_mul_le_self (u * mu) B
  have hscaled : q * p * B ≤ u * B := by
    calc
      q * p * B = q * B * p := by ring
      _ ≤ u * mu * p := Nat.mul_le_mul_right p hqDiv
      _ ≤ u * B := by nlinarith [Nat.mul_le_mul_left u hmuMul]
  have hqLower : q * p ≤ u := by
    exact Nat.le_of_mul_le_mul_right (by nlinarith [hscaled]) hBpos
  have hqUpper : q ≤ u / p := by
    apply (Nat.le_div_iff_mul_le hp).2
    exact hqLower
  have huDiv : u / p * p ≤ u := Nat.div_mul_le_self u p
  have huMod : u % p < p := Nat.mod_lt _ hp
  have hDivision : u / p * p + u % p = u := by
    simpa [Nat.mul_comm] using Nat.div_add_mod' u p
  have hBmod : B % p < p := Nat.mod_lt _ hp
  have hBdecomp : mu * p + B % p = B := by
    dsimp [mu]
    simpa [Nat.mul_comm] using Nat.div_add_mod' B p
  have hmuUpper : B < (mu + 1) * p := by
    calc
      B = mu * p + B % p := hBdecomp.symm
      _ < mu * p + p := Nat.add_lt_add_left hBmod _
      _ = (mu + 1) * p := by ring
  refine ⟨hqLower, ?_⟩
  have hq0leMu : u / p ≤ mu := by
    change u / p ≤ B / p
    exact Nat.div_le_div_right (Nat.le_of_lt hu)
  have hreciprocalRemainder : (u / p - 1) * B ≤ u * mu := by
    by_cases hq0 : u / p = 0
    · simp [hq0]
    · have hq0pos : 0 < u / p := Nat.pos_of_ne_zero hq0
      have hq0pred : (u / p - 1) + 1 = u / p := Nat.sub_add_cancel (by omega)
      have hpredLe : u / p - 1 ≤ mu := by omega
      have hpredProduct : (u / p - 1) * (B % p) ≤ mu * p :=
        Nat.mul_le_mul hpredLe hBmod.le
      have hUdecomp : u / p * p + u % p = u := hDivision
      nlinarith [hpredProduct, hBdecomp, hUdecomp]
  have hqMinusOne : u / p - 1 ≤ q := by
    dsimp [q]
    apply (Nat.le_div_iff_mul_le hBpos).2
    exact hreciprocalRemainder
  have hq0le : u / p ≤ q + 1 := by omega
  have huUpper : u < (u / p + 1) * p := by
    calc
      u = u / p * p + u % p := hDivision.symm
      _ < u / p * p + p := Nat.add_lt_add_left huMod _
      _ = (u / p + 1) * p := by ring
  have hfactor : u / p + 1 ≤ q + 2 := by omega
  exact lt_of_lt_of_le huUpper (Nat.mul_le_mul_right p hfactor)

/-- The 32-bit reciprocal used by the CUDA path: `floor(2^32 / p)`. -/
def barrettMu32 (p : ℕ) : ℕ := 2 ^ 32 / p

/-- Mathematical model of `__umulhi(u, mu32)`. -/
def barrettQuotient32 (u p : ℕ) : ℕ := u * barrettMu32 p / 2 ^ 32

/-- Ceiling reciprocal for the bounded byte-dot fast path. Unlike the existing
floor reciprocal, this is intended to give the exact quotient directly when
the input's reciprocal-rounding error is smaller than one divisor unit. -/
def barrettMu32Ceil (p : ℕ) : ℕ := (2 ^ 32 + p - 1) / p

/-- The ceiling reciprocal brackets the 32-bit radix from above, with an error
strictly smaller than the modulus. -/
theorem barrettMu32Ceil_mul_bounds (p : ℕ) (hp : 0 < p) :
    2 ^ 32 ≤ p * barrettMu32Ceil p ∧
      p * barrettMu32Ceil p < 2 ^ 32 + p := by
  let n : ℕ := 2 ^ 32 + p - 1
  have hdiv : n / p * p + n % p = n := by
    simpa [Nat.mul_comm] using Nat.div_add_mod' n p
  have hmod : n % p < p := Nat.mod_lt n hp
  have hmu : barrettMu32Ceil p * p = n / p * p := by
    simp [barrettMu32Ceil, n, Nat.mul_comm]
  have hn : n = 2 ^ 32 + p - 1 := rfl
  have hmu' : p * barrettMu32Ceil p = n / p * p := by
    calc
      p * barrettMu32Ceil p = barrettMu32Ceil p * p := Nat.mul_comm _ _
      _ = n / p * p := hmu
  rw [hmu']
  constructor <;> omega

/-- A ceiling reciprocal returns the exact natural quotient whenever the
scaled reciprocal error is below one radix unit. This is the zero-correction
property required to remove the conditional subtraction in the bounded fast
path. -/
theorem ceilReciprocalQuotient32_eq_div (u p mu : ℕ)
    (hp : 0 < p)
    (hmuLower : 2 ^ 32 ≤ p * mu)
    (herr : u * (p * mu - 2 ^ 32) < 2 ^ 32) :
    u * mu / 2 ^ 32 = u / p := by
  let q := u / p
  let r := u % p
  have hdivision : q * p + r = u := by
    dsimp [q, r]
    simpa [Nat.mul_comm] using Nat.div_add_mod' u p
  have hqLower : q * p ≤ u := by
    dsimp [q]
    exact Nat.div_mul_le_self u p
  have hr : r < p := by
    dsimp [r]
    exact Nat.mod_lt _ hp
  have hmuDelta : 2 ^ 32 + (p * mu - 2 ^ 32) = p * mu :=
    Nat.add_sub_of_le hmuLower
  have hqB : q * 2 ^ 32 ≤ u * mu := by
    calc
      q * 2 ^ 32 ≤ q * (p * mu) := Nat.mul_le_mul_left q hmuLower
      _ = (q * p) * mu := by ring
      _ ≤ u * mu := Nat.mul_le_mul_right mu hqLower
  have hgapFactor : 1 ≤ p - r := by omega
  have hgap : 2 ^ 32 ≤ (p - r) * 2 ^ 32 := by
    nlinarith
  have hupperScaled : u * mu * p < (q + 1) * 2 ^ 32 * p := by
    have hidentity :
        u * mu * p + (p - r) * 2 ^ 32 =
          (q + 1) * 2 ^ 32 * p + u * (p * mu - 2 ^ 32) := by
      have hpr : p - r + r = p := Nat.sub_add_cancel (Nat.le_of_lt hr)
      calc
        u * mu * p + (p - r) * 2 ^ 32 =
            u * (p * mu) + (p - r) * 2 ^ 32 := by ring
        _ = u * (2 ^ 32 + (p * mu - 2 ^ 32)) +
            (p - r) * 2 ^ 32 := by rw [hmuDelta]
        _ = (q + 1) * 2 ^ 32 * p + u * (p * mu - 2 ^ 32) := by
          rw [← hdivision]
          nlinarith [hpr]
    have hlt := Nat.add_lt_add_left (lt_of_lt_of_le herr hgap) (u * mu * p)
    rw [hidentity] at hlt
    exact Nat.lt_of_add_lt_add_right hlt
  have hupper : u * mu < (q + 1) * 2 ^ 32 := by
    apply (Nat.mul_lt_mul_right hp).mp
    simpa [Nat.mul_assoc] using hupperScaled
  have hBpos : 0 < 2 ^ 32 := by norm_num
  have hquot : u * mu / 2 ^ 32 = q := by
    apply (Nat.div_eq_iff hBpos).2
    constructor
    · exact hqB
    · omega
  simpa [q] using hquot

/-- The seven-byte `__dp4a` accumulator is small enough that the ceiling
reciprocal quotient is exact for every non-special modulus in the source CRT
table. No correction subtraction is needed after `__umulhi`. -/
theorem ozaki2CRT_ceilReciprocal32_exact (i : Fin 16) (u : ℕ)
    (hi : i ≠ 0) (hu : u ≤ 7 * 255 * 255) :
    u * barrettMu32Ceil (ozaki2CRTModulus i) / 2 ^ 32 =
      u / ozaki2CRTModulus i := by
  have hp := ozaki2CRTModulus_range i
  have hpPos : 0 < ozaki2CRTModulus i := by omega
  have hpUpper := ozaki2CRTModulus_lt_256_of_ne_zero i hi
  have hmu := barrettMu32Ceil_mul_bounds (ozaki2CRTModulus i) hpPos
  refine ceilReciprocalQuotient32_eq_div u (ozaki2CRTModulus i)
    (barrettMu32Ceil (ozaki2CRTModulus i)) hpPos hmu.1 ?_
  have hdelta :
      ozaki2CRTModulus i * barrettMu32Ceil (ozaki2CRTModulus i) - 2 ^ 32 <
        ozaki2CRTModulus i := by omega
  have hu' : u ≤ 455175 := by norm_num at hu ⊢; omega
  have hdelta' :
      ozaki2CRTModulus i * barrettMu32Ceil (ozaki2CRTModulus i) - 2 ^ 32 ≤ 254 := by
    omega
  calc
    u * (ozaki2CRTModulus i * barrettMu32Ceil (ozaki2CRTModulus i) - 2 ^ 32) ≤
        455175 * 254 := Nat.mul_le_mul hu' hdelta'
    _ < 2 ^ 32 := by norm_num

/-- The fast path's unsigned subtraction after `__umulhi` is exactly the
canonical remainder, not merely a congruent representative. -/
theorem ozaki2CRT_ceilReciprocal32_remainder (i : Fin 16) (u : ℕ)
    (hi : i ≠ 0) (hu : u ≤ 7 * 255 * 255) :
    u - (u * barrettMu32Ceil (ozaki2CRTModulus i) / 2 ^ 32) *
        ozaki2CRTModulus i = u % ozaki2CRTModulus i := by
  rw [ozaki2CRT_ceilReciprocal32_exact i u hi hu]
  have hdiv :
      u % ozaki2CRTModulus i +
          (u / ozaki2CRTModulus i) * ozaki2CRTModulus i = u := by
    simpa [Nat.mul_comm] using Nat.mod_add_div u (ozaki2CRTModulus i)
  omega

/-- The source-table ceiling reciprocal fits in the `uint32_t` parameter used
by CUDA's `__umulhi` fast path. -/
theorem barrettMu32Ceil_lt_radix (p : ℕ) (hp : 1 < p) :
    barrettMu32Ceil p < 2 ^ 32 := by
  apply (Nat.div_lt_iff_lt_mul (lt_trans Nat.zero_lt_one hp)).2
  dsimp [barrettMu32Ceil]
  omega

/-- Machine-width side conditions for the bounded CUDA path: the accumulator
and reciprocal fit in unsigned 32-bit words, and the exact quotient product
does not exceed the accumulator before subtraction. -/
theorem ozaki2CRT_ceilReciprocal32_machine_bounds (i : Fin 16) (u : ℕ)
    (hi : i ≠ 0) (hu : u ≤ 7 * 255 * 255) :
    u < 2 ^ 32 ∧ barrettMu32Ceil (ozaki2CRTModulus i) < 2 ^ 32 ∧
      (u * barrettMu32Ceil (ozaki2CRTModulus i) / 2 ^ 32) *
        ozaki2CRTModulus i ≤ u := by
  have hp := ozaki2CRTModulus_range i
  have hpGtOne : 1 < ozaki2CRTModulus i := by omega
  refine ⟨?_, barrettMu32Ceil_lt_radix _ hpGtOne, ?_⟩
  · norm_num at hu ⊢
    omega
  · rw [ozaki2CRT_ceilReciprocal32_exact i u hi hu]
    exact Nat.div_mul_le_self u (ozaki2CRTModulus i)

/-- If a proposed quotient is at most one below the exact quotient, its
provisional remainder is below `2p`. This is the numerical condition needed
for the kernel's single conditional subtraction. -/
theorem barrettResidual_lt_two_mul (u q p : ℕ)
    (hLower : q * p ≤ u) (hUpper : u < (q + 2) * p) :
    barrettResidual u q p < 2 * p := by
  have hUpper' : u < q * p + 2 * p := by
    calc
      u < (q + 2) * p := hUpper
      _ = q * p + 2 * p := by ring
  have hsub : (u - q * p) + q * p = u := Nat.sub_add_cancel hLower
  unfold barrettResidual
  omega

/-- Subtracting a whole multiple of the modulus preserves the residue, provided
the subtraction does not underflow. -/
theorem barrettResidual_mod (u q p : ℕ) (hLower : q * p ≤ u) :
    barrettResidual u q p % p = u % p := by
  unfold barrettResidual
  have hdecomp : u = (u - q * p) + q * p := (Nat.sub_add_cancel hLower).symm
  rw [hdecomp, Nat.add_mod]
  simp

/-- If the approximate quotient leaves a remainder below `2p`, one conditional
subtraction is enough to put it in the canonical range `[0,p)`. -/
theorem barrettCorrectOnce_lt (r p : ℕ) (hr : r < 2 * p) :
    barrettCorrectOnce r p < p := by
  unfold barrettCorrectOnce
  split_ifs with h
  · exact h
  · exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (by simpa [two_mul] using hr)

/-- The conditional subtraction does not change the residue modulo `p`. -/
theorem barrettCorrectOnce_mod (r p : ℕ) :
    barrettCorrectOnce r p % p = r % p := by
  unfold barrettCorrectOnce
  split_ifs with h
  · rfl
  · have hdecomp : r = (r - p) + p := by omega
    rw [hdecomp, Nat.add_mod, Nat.mod_self, Nat.add_zero]
    simp

/-- A quotient within one of the exact quotient, followed by one correction,
returns the canonical remainder of `u` modulo `p`. -/
theorem barrettCorrectOnce_barrettResidual_mod (u q p : ℕ)
    (hLower : q * p ≤ u) (hUpper : u < (q + 2) * p) :
    barrettCorrectOnce (barrettResidual u q p) p = u % p := by
  have hres := barrettResidual_lt_two_mul u q p hLower hUpper
  have hcorrect := barrettCorrectOnce_lt (barrettResidual u q p) p hres
  calc
    barrettCorrectOnce (barrettResidual u q p) p =
        barrettCorrectOnce (barrettResidual u q p) p % p :=
          (Nat.mod_eq_of_lt hcorrect).symm
    _ = barrettResidual u q p % p := barrettCorrectOnce_mod _ _
    _ = u % p := barrettResidual_mod u q p hLower

/-- The floor-reciprocal quotient used by the 32-bit kernel is the exact
quotient or one less whenever its input fits in 32 bits and the modulus is in
`[2, 256]`. This supplies the hypotheses required by the single-subtraction
Barrett correction. -/
theorem barrettQuotient32_bounds (u p : ℕ) (hpLower : 2 ≤ p)
    (hpUpper : p ≤ 256) (hu : u < 2 ^ 32) :
    barrettQuotient32 u p * p ≤ u ∧
      u < (barrettQuotient32 u p + 2) * p := by
  have hpB : p ≤ 2 ^ 32 := le_trans hpUpper (by norm_num)
  simpa [barrettQuotient32, barrettMu32, reciprocalBarrettQuotient] using
    reciprocalBarrettQuotient_bounds u p (2 ^ 32) (lt_of_lt_of_le (by norm_num) hpLower) hpB hu

/-- Mathematical model of the 64-bit reciprocal fallback used when the
exponent-aligned value does not fit the seven-byte fast path. -/
def barrettQuotient64 (u p : ℕ) : ℕ := u * (2 ^ 64 / p) / 2 ^ 64

/-- The 64-bit `umul64hi` floor-reciprocal quotient also needs at most one
conditional remainder subtraction for every input below `2^64`. -/
theorem barrettQuotient64_bounds (u p : ℕ) (hp : 0 < p)
    (hpB : p ≤ 2 ^ 64) (hu : u < 2 ^ 64) :
    barrettQuotient64 u p * p ≤ u ∧
      u < (barrettQuotient64 u p + 2) * p := by
  simpa [barrettQuotient64, reciprocalBarrettQuotient] using
    reciprocalBarrettQuotient_bounds u p (2 ^ 64) hp hpB hu

/-- End-to-end exactness of the mathematical 32-bit floor-reciprocal and
single-subtraction path for moduli up to the byte radix. -/
theorem barrettQuotient32_correct (u p : ℕ) (hpLower : 2 ≤ p)
    (hpUpper : p ≤ 256) (hu : u < 2 ^ 32) :
    barrettCorrectOnce
      (barrettResidual u (barrettQuotient32 u p) p) p = u % p := by
  have h := barrettQuotient32_bounds u p hpLower hpUpper hu
  exact barrettCorrectOnce_barrettResidual_mod u (barrettQuotient32 u p) p h.1 h.2

/-- Exactness of the 64-bit reciprocal fallback followed by its one correction. -/
theorem barrettQuotient64_correct (u p : ℕ) (hp : 0 < p)
    (hpB : p ≤ 2 ^ 64) (hu : u < 2 ^ 64) :
    barrettCorrectOnce (barrettResidual u (barrettQuotient64 u p) p) p = u % p := by
  have h := barrettQuotient64_bounds u p hp hpB hu
  exact barrettCorrectOnce_barrettResidual_mod u (barrettQuotient64 u p) p h.1 h.2

/-- End-to-end exact residue statement for the byte-radix input to the CUDA
floor-reciprocal Barrett path. When the seven bytes are accumulated against
their radix residues modulo `p`, the quotient approximation followed by the
kernel's single conditional subtraction returns the original positional
integer modulo `p`. This is the arithmetic statement; correspondence of a
specific packed `__dp4a` instruction to this sum remains a separate hardware
refinement obligation. -/
theorem byteRadixAccumulator_barrett_exact (bytes : Fin 7 → ℕ) (p : ℕ)
    (hpLower : 2 ≤ p) (hpUpper : p ≤ 256)
    (hbytes : ∀ j, bytes j ≤ 255) :
    barrettCorrectOnce
      (barrettResidual
        (byteRadixAccumulator bytes (fun j => 256 ^ j.val % p))
        (barrettQuotient32
          (byteRadixAccumulator bytes (fun j => 256 ^ j.val % p)) p)
        p)
      p = byteRadixValue bytes % p := by
  have hweights : ∀ j : Fin 7, 256 ^ j.val % p < p := by
    intro j
    exact Nat.mod_lt _ (by omega)
  have hacc := byteRadixAccumulator_lt_twoPow32 bytes
    (fun j => 256 ^ j.val % p) p hpUpper hbytes hweights
  rw [barrettQuotient32_correct _ _ hpLower hpUpper hacc]
  exact byteRadixAccumulator_mod_eq_value bytes p

/-- Exact byte-radix plus single-subtraction Barrett reduction for every
modulus in the checked CUDA CRT table. The packed-intrinsic correspondence is
not assumed by this arithmetic result. -/
theorem ozaki2CRT_byteRadix_barrett_exact (i : Fin 16) (bytes : Fin 7 → ℕ)
    (hbytes : ∀ j, bytes j ≤ 255) :
    barrettCorrectOnce
      (barrettResidual
        (byteRadixAccumulator bytes (fun j => 256 ^ j.val % ozaki2CRTModulus i))
        (barrettQuotient32
          (byteRadixAccumulator bytes
            (fun j => 256 ^ j.val % ozaki2CRTModulus i)) (ozaki2CRTModulus i))
        (ozaki2CRTModulus i))
      (ozaki2CRTModulus i) = byteRadixValue bytes % ozaki2CRTModulus i := by
  rcases ozaki2CRTModulus_range i with ⟨hlo, hhi⟩
  exact byteRadixAccumulator_barrett_exact bytes (ozaki2CRTModulus i) hlo hhi hbytes

/-- The two mathematical byte-dot groups used by the CUDA fast path fit in a
32-bit unsigned accumulator for every modulus in the source CRT table. This
connects the four-byte plus three-byte partition to the range hypothesis of
the floor-reciprocal Barrett theorem. It does not assert machine-instruction
semantics for `__dp4a`. -/
theorem ozaki2CRT_dp4a_pair_lt_twoPow32 (i : Fin 16) (bytes : Fin 7 → ℕ)
    (hbytes : ∀ j, bytes j ≤ 255) :
    byteDot4Model bytes (fun j => 256 ^ j.val % ozaki2CRTModulus i) +
        byteDot3Model bytes (fun j => 256 ^ j.val % ozaki2CRTModulus i) < 2 ^ 32 := by
  rw [← byteRadixAccumulator_eq_dp4a_pair]
  rcases ozaki2CRTModulus_range i with ⟨_, hmod⟩
  apply byteRadixAccumulator_lt_twoPow32 bytes
    (fun j => 256 ^ j.val % ozaki2CRTModulus i) (ozaki2CRTModulus i) hmod hbytes
  intro j
  exact Nat.mod_lt _ (by omega)

/-- End-to-end arithmetic statement for the two packed dot-product groups:
their exact integer sum, followed by the same floor-reciprocal quotient and
single correction used in the CUDA source, returns the seven-byte value modulo
the selected CRT modulus. -/
theorem ozaki2CRT_dp4a_pair_barrett_exact (i : Fin 16) (bytes : Fin 7 → ℕ)
    (hbytes : ∀ j, bytes j ≤ 255) :
    let weights := fun j => 256 ^ j.val % ozaki2CRTModulus i
    barrettCorrectOnce
      (barrettResidual
        (byteDot4Model bytes weights + byteDot3Model bytes weights)
        (barrettQuotient32
          (byteDot4Model bytes weights + byteDot3Model bytes weights)
          (ozaki2CRTModulus i))
        (ozaki2CRTModulus i))
      (ozaki2CRTModulus i) = byteRadixValue bytes % ozaki2CRTModulus i := by
  dsimp
  rw [← byteRadixAccumulator_eq_dp4a_pair]
  exact ozaki2CRT_byteRadix_barrett_exact i bytes hbytes

/-- Full mathematical packing refinement for the source fast path: packing
the low four and high three byte lanes, applying the unsigned four-lane dot
model twice, then the source Barrett quotient and one correction gives the
seven-byte integer modulo the selected CRT modulus. `bytePack4_lt_twoPow32`
shows both packed operands fit their `uint32_t` storage. -/
theorem ozaki2CRT_packedDp4a_barrett_exact (i : Fin 16) (bytes : Fin 7 → ℕ)
    (hbytes : ∀ j, bytes j ≤ 255) :
    let weights := fun j => 256 ^ j.val % ozaki2CRTModulus i
    let acc :=
      dp4aUnsignedModel (bytePack4 (byteLow4 bytes)) (bytePack4 (byteLow4 weights)) +
        dp4aUnsignedModel (bytePack4 (byteHigh4 bytes)) (bytePack4 (byteHigh4 weights))
    barrettCorrectOnce
      (barrettResidual acc (barrettQuotient32 acc (ozaki2CRTModulus i))
        (ozaki2CRTModulus i))
      (ozaki2CRTModulus i) = byteRadixValue bytes % ozaki2CRTModulus i := by
  dsimp
  have hweights : ∀ j : Fin 7, 256 ^ j.val % ozaki2CRTModulus i ≤ 255 := by
    intro j
    have hpos : 0 < ozaki2CRTModulus i :=
      lt_of_lt_of_le (by norm_num) (ozaki2CRTModulus_range i).1
    have hlt := Nat.mod_lt (256 ^ j.val) hpos
    rcases ozaki2CRTModulus_range i with ⟨_, hhi⟩
    omega
  rw [dp4aUnsignedModel_byteRadixPair bytes
    (fun j => 256 ^ j.val % ozaki2CRTModulus i) hbytes hweights]
  exact ozaki2CRT_dp4a_pair_barrett_exact i bytes hbytes

/-- Refinement of the packed two-`__dp4a` accumulator to the current
ceiling-reciprocal kernel path. For a non-special modulus, the unsigned
subtraction after `__umulhi` is exactly the seven-byte input's canonical
residue, with no conditional correction. The result is an arithmetic model;
the C++ intrinsic-to-model correspondence remains an implementation boundary. -/
theorem ozaki2CRT_packedDp4a_ceil_exact (i : Fin 16) (bytes : Fin 7 → ℕ)
    (hi : i ≠ 0) (hbytes : ∀ j, bytes j ≤ 255) :
    let weights := fun j => 256 ^ j.val % ozaki2CRTModulus i
    let acc :=
      dp4aUnsignedModel (bytePack4 (byteLow4 bytes))
          (bytePack4 (byteLow4 weights)) +
        dp4aUnsignedModel (bytePack4 (byteHigh4 bytes))
          (bytePack4 (byteHigh4 weights))
    acc - (acc * barrettMu32Ceil (ozaki2CRTModulus i) / 2 ^ 32) *
        ozaki2CRTModulus i =
      byteRadixValue bytes % ozaki2CRTModulus i := by
  dsimp
  let weights : Fin 7 → ℕ := fun j => 256 ^ j.val % ozaki2CRTModulus i
  let acc :=
    dp4aUnsignedModel (bytePack4 (byteLow4 bytes))
        (bytePack4 (byteLow4 weights)) +
      dp4aUnsignedModel (bytePack4 (byteHigh4 bytes))
        (bytePack4 (byteHigh4 weights))
  have hweights : ∀ j : Fin 7, weights j ≤ 255 := by
    intro j
    have hpos : 0 < ozaki2CRTModulus i :=
      lt_of_lt_of_le (by norm_num) (ozaki2CRTModulus_range i).1
    have hlt := Nat.mod_lt (256 ^ j.val) hpos
    rcases ozaki2CRTModulus_range i with ⟨_, hhi⟩
    dsimp [weights]
    omega
  have hpacked := dp4aUnsignedModel_byteRadixPair bytes weights hbytes hweights
  have haccEq : acc = byteRadixAccumulator bytes weights := by
    dsimp [acc]
    calc
      _ = byteDot4Model bytes weights + byteDot3Model bytes weights := hpacked
      _ = byteRadixAccumulator bytes weights :=
        (byteRadixAccumulator_eq_dp4a_pair bytes weights).symm
  have hacc :
      acc ≤ 7 * 255 * 255 := by
    rw [haccEq]
    exact byteRadixAccumulator_le bytes weights hbytes hweights
  have hrem := ozaki2CRT_ceilReciprocal32_remainder i acc hi hacc
  change acc - (acc * barrettMu32Ceil (ozaki2CRTModulus i) / 2 ^ 32) *
      ozaki2CRTModulus i = byteRadixValue bytes % ozaki2CRTModulus i
  rw [hrem, haccEq]
  exact byteRadixAccumulator_mod_eq_value bytes (ozaki2CRTModulus i)

/-- Natural-number model of the signed fast path: first reduce the bounded
packed accumulator with the exact ceiling-reciprocal subtraction, then restore
the input sign as the CUDA kernel does. -/
def barrettSignedResidue32Ceil (u p : ℕ) (negative : Bool) : ℕ :=
  let r := u - (u * barrettMu32Ceil p / 2 ^ 32) * p
  if negative && r != 0 then p - r else r

/-- Restore the sign of a nonnegative residue, as in
`sym_mod_dp4a_parts`: for a negative input, replace a nonzero residue `r`
with `p - r`, while preserving zero. This is a natural-number model of the
Euclidean residue before the final symmetric `int8_t` encoding. -/
def signedResidueFromMagnitude (magnitude p : ℕ) (negative : Bool) : ℕ :=
  let r := magnitude % p
  if negative && r != 0 then p - r else r

/-- The complete packed unsigned-dot, ceiling-reciprocal, and sign-restoration
arithmetic agrees with the canonical residue of a signed seven-byte input. -/
theorem ozaki2CRT_packedDp4a_ceil_signed_exact (i : Fin 16)
    (hi : i ≠ 0) (bytes : Fin 7 → ℕ) (hbytes : ∀ j, bytes j ≤ 255)
    (negative : Bool) :
    let weights := fun j => 256 ^ j.val % ozaki2CRTModulus i
    let acc :=
      dp4aUnsignedModel (bytePack4 (byteLow4 bytes))
          (bytePack4 (byteLow4 weights)) +
        dp4aUnsignedModel (bytePack4 (byteHigh4 bytes))
          (bytePack4 (byteHigh4 weights))
    barrettSignedResidue32Ceil acc (ozaki2CRTModulus i) negative =
      signedResidueFromMagnitude (byteRadixValue bytes)
        (ozaki2CRTModulus i) negative := by
  let weights : Fin 7 → ℕ := fun j => 256 ^ j.val % ozaki2CRTModulus i
  let acc :=
    dp4aUnsignedModel (bytePack4 (byteLow4 bytes))
        (bytePack4 (byteLow4 weights)) +
      dp4aUnsignedModel (bytePack4 (byteHigh4 bytes))
        (bytePack4 (byteHigh4 weights))
  have hrem := ozaki2CRT_packedDp4a_ceil_exact i bytes hi hbytes
  have hrem' :
      acc - (acc * barrettMu32Ceil (ozaki2CRTModulus i) / 2 ^ 32) *
          ozaki2CRTModulus i = byteRadixValue bytes % ozaki2CRTModulus i := by
    simpa [weights, acc] using hrem
  change barrettSignedResidue32Ceil acc (ozaki2CRTModulus i) negative =
    signedResidueFromMagnitude (byteRadixValue bytes)
      (ozaki2CRTModulus i) negative
  change (if negative &&
      (acc - (acc * barrettMu32Ceil (ozaki2CRTModulus i) / 2 ^ 32) *
        ozaki2CRTModulus i) != 0 then
        ozaki2CRTModulus i -
          (acc - (acc * barrettMu32Ceil (ozaki2CRTModulus i) / 2 ^ 32) *
            ozaki2CRTModulus i)
      else acc - (acc * barrettMu32Ceil (ozaki2CRTModulus i) / 2 ^ 32) *
        ozaki2CRTModulus i) =
    (if negative &&
        (byteRadixValue bytes % ozaki2CRTModulus i) != 0 then
      ozaki2CRTModulus i - (byteRadixValue bytes % ozaki2CRTModulus i)
     else byteRadixValue bytes % ozaki2CRTModulus i)

  exact congrArg (fun r : ℕ => if negative && r != 0 then
    ozaki2CRTModulus i - r else r) hrem'

/-- End-to-end model refinement for the source fast path: an unsigned
56-bit magnitude is split into its seven little-endian bytes, the low four and
high three bytes are packed and dotted against the modulus radix weights, and
the ceiling-reciprocal reduction plus sign restoration returns the magnitude's
canonical signed residue. This is arithmetic correspondence; it does not
claim to verify CUDA instruction semantics. -/
theorem ozaki2CRT_u56_packedDp4a_ceil_signed_exact (i : Fin 16)
    (hi : i ≠ 0) (u : ℕ) (hu : u < 2 ^ 56) (negative : Bool) :
    let bytes := byteDigit u
    let weights := fun j => 256 ^ j.val % ozaki2CRTModulus i
    let acc := dp4aUnsignedModel (bytePack4 (byteLow4 bytes))
        (bytePack4 (byteLow4 weights)) +
      dp4aUnsignedModel (bytePack4 (byteHigh4 bytes))
        (bytePack4 (byteHigh4 weights))
    barrettSignedResidue32Ceil acc (ozaki2CRTModulus i) negative =
      signedResidueFromMagnitude u (ozaki2CRTModulus i) negative := by
  simpa [byteRadixValue_byteDigit u hu] using
    ozaki2CRT_packedDp4a_ceil_signed_exact i hi (byteDigit u)
      (byteDigit_le_255 u) negative

/-- Sign restoration preserves canonicality for every positive modulus. -/
theorem signedResidueFromMagnitude_lt (magnitude p : ℕ) (negative : Bool)
    (hp : 0 < p) : signedResidueFromMagnitude magnitude p negative < p := by
  have hr : magnitude % p < p := Nat.mod_lt _ hp
  change (if negative && magnitude % p != 0 then
    p - magnitude % p else magnitude % p) < p
  split_ifs with h
  · have hrne : magnitude % p ≠ 0 := by
      intro hz
      simp [hz] at h
    omega
  · exact hr

/-- Floor-reciprocal reduction plus the source's sign-restoration branch. -/
def barrettSignedResidue32 (u p : ℕ) (negative : Bool) : ℕ :=
  let r := barrettCorrectOnce
    (barrettResidual u (barrettQuotient32 u p) p) p
  if negative && r != 0 then p - r else r

/-- Center a canonical natural residue using the threshold used by the CUDA
source, `rem > (modulus >> 1)`. For odd moduli this is the unique centered
representative in the symmetric interval. -/
def centeredResidueInt8 (r p : ℕ) : ℤ :=
  if r > p / 2 then (r : ℤ) - (p : ℤ) else (r : ℤ)

/-- For an odd modulus no larger than 255, every canonical residue centers in
the signed 8-bit range. This is the arithmetic condition needed for the
source's final `int8_t` conversion to preserve the centered value. -/
theorem centeredResidueInt8_bounds (r p : ℕ) (hpBound : p ≤ 255)
    (hr : r < p) :
    -(128 : ℤ) ≤ centeredResidueInt8 r p ∧ centeredResidueInt8 r p < 128 := by
  by_cases hcenter : r > p / 2
  · simp [centeredResidueInt8, hcenter]
    have hlt := lt_of_lt_of_le hr hpBound
    omega
  · simp [centeredResidueInt8, hcenter]
    have hlt := lt_of_lt_of_le hr hpBound
    omega

/-- Signed packed CRT refinement for an odd-modulus lane of the CUDA table.
The two packed unsigned dot products, single-correction floor-reciprocal
reduction, and source sign restoration produce the residue of the signed
seven-byte positional value. The special modulus-256 lane and the fallback
for values outside the seven-byte fast path have separate source branches;
this theorem does not identify C++ casts or device instructions with Lean. -/
theorem ozaki2CRT_packedDp4a_signed_barrett_exact (i : Fin 16)
    (bytes : Fin 7 → ℕ) (hbytes : ∀ j, bytes j ≤ 255)
    (negative : Bool) :
    barrettSignedResidue32
        (dp4aUnsignedModel (bytePack4 (byteLow4 bytes))
            (bytePack4 (byteLow4 (fun j => 256 ^ j.val % ozaki2CRTModulus i))) +
          dp4aUnsignedModel (bytePack4 (byteHigh4 bytes))
            (bytePack4 (byteHigh4 (fun j => 256 ^ j.val % ozaki2CRTModulus i))))
        (ozaki2CRTModulus i) negative =
      signedResidueFromMagnitude
        (byteRadixValue bytes) (ozaki2CRTModulus i) negative := by
  dsimp [barrettSignedResidue32, signedResidueFromMagnitude]
  rw [ozaki2CRT_packedDp4a_barrett_exact i bytes hbytes]

/-- Compose the packed-byte, Barrett, sign-restoration, and symmetric
representative stages. The output agrees exactly with centering the signed
seven-byte value's canonical residue; `centeredResidueInt8_bounds` then
certifies that the numeric value fits the source's final signed-byte type. -/
theorem ozaki2CRT_packedDp4a_centeredInt8_exact (i : Fin 16)
    (bytes : Fin 7 → ℕ) (hbytes : ∀ j, bytes j ≤ 255) (negative : Bool) :
    centeredResidueInt8
        (barrettSignedResidue32
          (dp4aUnsignedModel (bytePack4 (byteLow4 bytes))
              (bytePack4 (byteLow4 (fun j => 256 ^ j.val % ozaki2CRTModulus i))) +
            dp4aUnsignedModel (bytePack4 (byteHigh4 bytes))
              (bytePack4 (byteHigh4 (fun j => 256 ^ j.val % ozaki2CRTModulus i))))
          (ozaki2CRTModulus i) negative)
        (ozaki2CRTModulus i) =
      centeredResidueInt8
        (signedResidueFromMagnitude (byteRadixValue bytes)
          (ozaki2CRTModulus i) negative)
        (ozaki2CRTModulus i) := by
  rw [ozaki2CRT_packedDp4a_signed_barrett_exact i bytes hbytes negative]

/-- The source fast-path result after sign restoration and centering fits in
the signed 8-bit range for every non-special CRT modulus and every seven-byte
input. This is the numerical precondition for its final `int8_t` store. -/
theorem ozaki2CRT_packedDp4a_centeredInt8_fits (i : Fin 16) (hi : i ≠ 0)
    (bytes : Fin 7 → ℕ) (hbytes : ∀ j, bytes j ≤ 255) (negative : Bool) :
    (let weights := fun j => 256 ^ j.val % ozaki2CRTModulus i;
     let acc :=
       dp4aUnsignedModel (bytePack4 (byteLow4 bytes))
           (bytePack4 (byteLow4 weights)) +
         dp4aUnsignedModel (bytePack4 (byteHigh4 bytes))
           (bytePack4 (byteHigh4 weights));
     -(128 : ℤ) ≤ centeredResidueInt8
        (barrettSignedResidue32 acc (ozaki2CRTModulus i) negative)
        (ozaki2CRTModulus i) ∧
      centeredResidueInt8
        (barrettSignedResidue32 acc (ozaki2CRTModulus i) negative)
        (ozaki2CRTModulus i) < 128) := by
  dsimp
  rw [ozaki2CRT_packedDp4a_centeredInt8_exact i bytes hbytes negative]
  apply centeredResidueInt8_bounds
  · have hlt := ozaki2CRTModulus_lt_256_of_ne_zero i hi
    omega
  · exact signedResidueFromMagnitude_lt _ _ _ (by
      have h := ozaki2CRTModulus_range i
      omega)

end ByteRadixAccumulator

end InfoGeometry.Canonical.BitwordCliffordPeirceAlgebra

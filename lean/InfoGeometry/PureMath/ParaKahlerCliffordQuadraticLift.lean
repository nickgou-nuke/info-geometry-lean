/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

/-
  InfoGeometry/PureMath/ParaKahlerCliffordQuadraticLift.lean

  Pure-mathematics formalization over `ℚ` and `ℤ` of:
  1. The signature relation `etaCl43 = -etaImOct` between the split-octonion
     imaginary norm metric `diag(1,1,1,-1,-1,-1,-1)` and the `Cl(4,3)`
     anticommutator signature `diag(-1,-1,-1,1,1,1,1)`.
  2. The canonical quadratic bivector lift
       `bivectorLift A = (1/4) • ∑ i j, leftMulMatQ i.succ * ((A * etaCl43) i j • leftMulMatQ j.succ)`
     with exact `+1` vector intertwining `[bivectorLift A, L_k] = ∑ m, A m k • L_m`
     and exact `+1` Lie homomorphism `[bivectorLift A, bivectorLift B] = bivectorLift [A, B]`
     for all `so(3,4)`-skew matrices, its 21-dimensional basis, the 14-dimensional
     derivation algebra `isSplitOctDer` (`g_{2(2)}`), and the three subalgebras
     `so3Gen`, `so21Gen`, `euc2Gen`, alongside `[opK, opI] = 2 • opJ`.
  3. Operator associativity in `Mat_8` versus the octonion composition defect
     `(L_{e_i} L_{e_j} - L_{e_i * e_j}) x = -[e_i, e_j, x]`, `commutator_self_eq_zero`,
     `clifford_nested_comm_distinct_zero`, and why `gammaH = -L₁ L₂ L₃ = eta44 ≠ ±1`
     and `gammaHPrime = L₁ L₄ L₅ ≠ ±1` reflect the composition defect.
  4. Indefinite symmetry `opK` versus `eta44`: `opKᵀ * eta44 * opK = -eta44`
     and uniform `eta44 * L_iᵀ * eta44 = -L_i` versus non-uniform `opK * L_iᵀ * opK`.
  5. Two-mode interleaved split-Clifford generators in `Mat_4(ℚ)` (`η = diag(+1,-1,+1,-1)`),
     sheet raising/lowering generators `upperSheetGen`, `lowerSheetGen`, exact
     anticommutator relations, and separation between the sheet-flipping adjoint
     involution `adMat4 gradingCountOp` and the parity conjugation `parityInvolutionOp`.

  Zero sorry, zero custom axioms, zero physics prose.
-/

import InfoGeometry.PureMath.SplitOctonionHypercomplexBridge
import InfoGeometry.PureMath.SplitG22WignerLittleGroups
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace InfoGeometry.PureMath.ParaKahlerCliffordQuadraticLift

open scoped Matrix BigOperators

-- ============================================================================
-- Section 1: Rational Cl(4,3) Carriers, Metrics, and T16 Witnesses
-- ============================================================================

/-- Helper: integer-to-rational matrix map commutes with matrix multiplication. -/
theorem mat_map_int_cast_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n ℤ) (B : Matrix n p ℤ) :
    (A.map (Int.cast : ℤ → ℚ)) * (B.map (Int.cast : ℤ → ℚ)) =
      (A * B).map (Int.cast : ℤ → ℚ) := by
  ext i j
  simp [Matrix.mul_apply]

/-- Helper: integer-to-rational matrix map commutes with transpose. -/
theorem mat_map_int_cast_transpose {m n : Type*} (A : Matrix m n ℤ) :
    (A.map (Int.cast : ℤ → ℚ))ᵀ = Aᵀ.map (Int.cast : ℤ → ℚ) := by
  ext i j
  rfl

/-- Helper: integer-to-rational matrix map commutes with scalar multiplication. -/
theorem mat_map_int_cast_smul {m n : Type*} (c : ℤ) (A : Matrix m n ℤ) :
    (c : ℚ) • (A.map (Int.cast : ℤ → ℚ)) = (c • A).map (Int.cast : ℤ → ℚ) := by
  ext i j
  simp

/-- Rational left-multiplication operator `L_{e_i} ∈ Mat_8(ℚ)`. -/
def leftMulMatQ (i : Fin 8) : Matrix (Fin 8) (Fin 8) ℚ :=
  (SplitOctonionHypercomplexBridge.leftMulMat i).map (Int.cast : ℤ → ℚ)

/-- Rational `(4,4)` fundamental symmetry `η_{4,4} = diag(+1,+1,+1,+1,-1,-1,-1,-1)`. -/
def eta44Q : Matrix (Fin 8) (Fin 8) ℚ :=
  SplitOctonionHypercomplexBridge.eta44.map (Int.cast : ℤ → ℚ)

/-- Rational para-hypercomplex operators `(I, J, K)` and compact triple `(I₁, I₂, I₃)`. -/
def opIQ : Matrix (Fin 8) (Fin 8) ℚ := leftMulMatQ 1
def opJQ : Matrix (Fin 8) (Fin 8) ℚ := leftMulMatQ 4
def opKQ : Matrix (Fin 8) (Fin 8) ℚ := opIQ * opJQ
def opI1Q : Matrix (Fin 8) (Fin 8) ℚ := leftMulMatQ 1
def opI2Q : Matrix (Fin 8) (Fin 8) ℚ := leftMulMatQ 2
def opI3Q : Matrix (Fin 8) (Fin 8) ℚ := opI1Q * opI2Q

/-- Matrix commutator `[A, B] = A * B - B * A` in `Mat_8(ℚ)`. -/
def matComm8 (A B : Matrix (Fin 8) (Fin 8) ℚ) : Matrix (Fin 8) (Fin 8) ℚ :=
  A * B - B * A

/-- Matrix commutator `[A, B] = A * B - B * A` in `Mat_7(ℚ)`. -/
def matComm7 (A B : Matrix (Fin 7) (Fin 7) ℚ) : Matrix (Fin 7) (Fin 7) ℚ :=
  A * B - B * A

/-- Matrix commutator `[A, B] = A * B - B * A` in `Mat_4(ℚ)`. -/
def adMat4 (A B : Matrix (Fin 4) (Fin 4) ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  A * B - B * A

/-- Imaginary split-octonion norm metric `diag(+1,+1,+1,-1,-1,-1,-1)` of signature `(3,4)`. -/
def etaImOct : Matrix (Fin 7) (Fin 7) ℚ :=
  Matrix.diagonal fun i : Fin 7 => if i.val < 3 then (1 : ℚ) else -1

/-- `Cl(4,3)` anticommutator metric `diag(-1,-1,-1,+1,+1,+1,+1) = -etaImOct`. -/
def etaCl43 : Matrix (Fin 7) (Fin 7) ℚ := -etaImOct

theorem eta_cl43_eq_diagonal :
    etaCl43 = Matrix.diagonal fun i : Fin 7 => if i.val < 3 then (-1 : ℚ) else 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    fin_cases i <;> norm_num [etaCl43, etaImOct]
  · simp [etaCl43, etaImOct, hij]

theorem eta_im_oct_sq : etaImOct * etaImOct = 1 := by
  rw [etaImOct, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    fin_cases i <;> norm_num
  · simp [hij]

theorem eta_cl43_sq : etaCl43 * etaCl43 = 1 := by
  rw [etaCl43, Matrix.neg_mul, Matrix.mul_neg, neg_neg, eta_im_oct_sq]

theorem eta_im_oct_transpose : etaImOctᵀ = etaImOct := by
  simp [etaImOct]

theorem eta_cl43_transpose : etaCl43ᵀ = etaCl43 := by
  simp [etaCl43, eta_im_oct_transpose]

/-- Explicit T16 non-commutativity witness on `Matrix (Fin 8) (Fin 8) ℚ`. -/
theorem mat8_q_noncomm :
    ∃ A B : Matrix (Fin 8) (Fin 8) ℚ, A * B ≠ B * A := by
  refine ⟨leftMulMatQ 1, leftMulMatQ 2, ?_⟩
  intro h
  have h30 := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℚ => M 3 0) h
  simp only [leftMulMatQ, mat_map_int_cast_mul, Matrix.map_apply] at h30
  have h30z := Int.cast_injective h30
  revert h30z
  decide

/-- Explicit T16 non-commutativity witness on `Matrix (Fin 7) (Fin 7) ℤ`. -/
theorem mat7_z_noncomm :
    ∃ A B : Matrix (Fin 7) (Fin 7) ℤ, A * B ≠ B * A :=
  SplitG22WignerLittleGroups.mat7_noncomm

/-- Explicit T16 non-commutativity witness on `Matrix (Fin 7) (Fin 7) ℚ`. -/
theorem mat7_q_noncomm :
    ∃ A B : Matrix (Fin 7) (Fin 7) ℚ, A * B ≠ B * A := by
  refine ⟨SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.so3Gen 0),
    SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.so3Gen 1), ?_⟩
  intro h
  have h36 := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M 3 6) h
  simp only [SplitG22WignerLittleGroups.toMat7Q, mat_map_int_cast_mul, Matrix.map_apply] at h36
  have h36z := Int.cast_injective h36
  revert h36z
  decide

/-- Exact `Cl(4,3)` anticommutator `{L_i, L_j} = 2 (etaCl43)_{ij} I_8`. -/
theorem left_mul_q_anticomm_eta (i j : Fin 7) :
    leftMulMatQ i.succ * leftMulMatQ j.succ + leftMulMatQ j.succ * leftMulMatQ i.succ =
      (2 * etaCl43 i j) • (1 : Matrix (Fin 8) (Fin 8) ℚ) := by
  by_cases hij : i = j
  · subst hij
    have hsq := SplitOctonionHypercomplexBridge.left_mul_sq i
    have hq :
        leftMulMatQ i.succ * leftMulMatQ i.succ =
          if i.val < 3 then -(1 : Matrix (Fin 8) (Fin 8) ℚ) else 1 := by
      rw [leftMulMatQ, mat_map_int_cast_mul, hsq]
      split_ifs <;> (ext r c; simp [Matrix.one_apply])
    fin_cases i <;>
      · rw [hq, eta_cl43_eq_diagonal]
        ext r c
        by_cases hrc : r = c
        · simp [hrc]; norm_num
        · simp [hrc]
  · have hanti := SplitOctonionHypercomplexBridge.left_mul_anticomm i j hij
    have hq :
        leftMulMatQ i.succ * leftMulMatQ j.succ + leftMulMatQ j.succ * leftMulMatQ i.succ = 0 := by
      ext r c
      simp only [leftMulMatQ, Matrix.add_apply, mat_map_int_cast_mul, Matrix.map_apply,
        Matrix.zero_apply]
      have hrc := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ => M r c) hanti
      simp only [Matrix.add_apply, Matrix.zero_apply] at hrc
      exact_mod_cast hrc
    rw [hq, eta_cl43_eq_diagonal, Matrix.diagonal_apply_ne _ hij]
    simp

-- ============================================================================
-- Section 2: Canonical Quadratic Bivector Lift & so(3,4) Lie Homomorphism
-- ============================================================================

/-- Canonical quadratic bivector lift with `etaCl43` on the right:
    `bivectorLift A = (1/4) ∑ i j, L_i * ((A * etaCl43)_{ij} • L_j)`. -/
def bivectorLift (A : Matrix (Fin 7) (Fin 7) ℚ) : Matrix (Fin 8) (Fin 8) ℚ :=
  (1 / 4 : ℚ) • ∑ i : Fin 7, ∑ j : Fin 7,
    leftMulMatQ i.succ * ((A * etaCl43) i j • leftMulMatQ j.succ)

/-- Skew-adjointness predicate for `so(3,4)` relative to `etaImOct`. -/
def so34Skew (A : Matrix (Fin 7) (Fin 7) ℚ) : Prop :=
  Aᵀ * etaImOct + etaImOct * A = 0

theorem so34_skew_iff_eta_cl43 (A : Matrix (Fin 7) (Fin 7) ℚ) :
    so34Skew A ↔ Aᵀ * etaCl43 + etaCl43 * A = 0 := by
  simp only [so34Skew, etaCl43, Matrix.mul_neg, Matrix.neg_mul]
  constructor
  · intro h
    calc
      -(Aᵀ * etaImOct) + -(etaImOct * A)
        = -(Aᵀ * etaImOct + etaImOct * A) := by abel
      _ = 0 := by rw [h, neg_zero]
  · intro h
    have h1 : -(Aᵀ * etaImOct + etaImOct * A) = 0 := by
      calc
        -(Aᵀ * etaImOct + etaImOct * A)
          = -(Aᵀ * etaImOct) + -(etaImOct * A) := by abel
        _ = 0 := h
    exact neg_eq_zero.mp h1

theorem so34_skew_zero : so34Skew 0 := by
  simp [so34Skew]

theorem so34_skew_add {A B : Matrix (Fin 7) (Fin 7) ℚ}
    (hA : so34Skew A) (hB : so34Skew B) : so34Skew (A + B) := by
  simp only [so34Skew, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
  calc
    (Aᵀ * etaImOct + Bᵀ * etaImOct) + (etaImOct * A + etaImOct * B)
      = (Aᵀ * etaImOct + etaImOct * A) + (Bᵀ * etaImOct + etaImOct * B) := by abel
    _ = 0 + 0 := by rw [hA, hB]
    _ = 0 := add_zero 0

theorem so34_skew_smul (c : ℚ) {A : Matrix (Fin 7) (Fin 7) ℚ}
    (hA : so34Skew A) : so34Skew (c • A) := by
  simp only [so34Skew, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
  rw [← smul_add, hA, smul_zero]

theorem so34_skew_comm {A B : Matrix (Fin 7) (Fin 7) ℚ}
    (hA : so34Skew A) (hB : so34Skew B) : so34Skew (A * B - B * A) := by
  have hAt : Aᵀ * etaImOct = -etaImOct * A := by
    have h1 := eq_neg_of_add_eq_zero_left hA
    simpa [Matrix.neg_mul] using h1
  have hBt : Bᵀ * etaImOct = -etaImOct * B := by
    have h1 := eq_neg_of_add_eq_zero_left hB
    simpa [Matrix.neg_mul] using h1
  have hetaA : etaImOct * A = -Aᵀ * etaImOct := by
    have h1 := eq_neg_of_add_eq_zero_right hA
    simpa [Matrix.neg_mul] using h1
  have hetaB : etaImOct * B = -Bᵀ * etaImOct := by
    have h1 := eq_neg_of_add_eq_zero_right hB
    simpa [Matrix.neg_mul] using h1
  simp only [so34Skew, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub]
  calc
    (Bᵀ * Aᵀ * etaImOct - Aᵀ * Bᵀ * etaImOct) + (etaImOct * (A * B) - etaImOct * (B * A))
      = Bᵀ * (Aᵀ * etaImOct) - Aᵀ * (Bᵀ * etaImOct) +
          ((etaImOct * A) * B - (etaImOct * B) * A) := by
          simp only [Matrix.mul_assoc]
    _ = Bᵀ * (-etaImOct * A) - Aᵀ * (-etaImOct * B) +
          ((-Aᵀ * etaImOct) * B - (-Bᵀ * etaImOct) * A) := by
          rw [hAt, hBt, hetaA, hetaB]
    _ = -(Bᵀ * etaImOct) * A + (Aᵀ * etaImOct) * B -
          Aᵀ * (etaImOct * B) + Bᵀ * (etaImOct * A) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
          abel
    _ = -(-etaImOct * B) * A + (-etaImOct * A) * B -
          Aᵀ * (-Bᵀ * etaImOct) + Bᵀ * (-Aᵀ * etaImOct) := by
          rw [hAt, hBt, hetaA, hetaB]
    _ = etaImOct * (B * A) - etaImOct * (A * B) + Aᵀ * (Bᵀ * etaImOct) - Bᵀ * (Aᵀ * etaImOct) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, neg_neg]
          abel
    _ = etaImOct * (B * A) - etaImOct * (A * B) + Aᵀ * (-etaImOct * B) - Bᵀ * (-etaImOct * A) := by
          rw [hAt, hBt]
    _ = etaImOct * (B * A) - etaImOct * (A * B) - (Aᵀ * etaImOct) * B + (Bᵀ * etaImOct) * A := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
          abel
    _ = etaImOct * (B * A) - etaImOct * (A * B) - (-etaImOct * A) * B + (-etaImOct * B) * A := by
          rw [hAt, hBt]
    _ = 0 := by
          simp only [Matrix.neg_mul, Matrix.mul_assoc]
          abel

/-- For `so34Skew A`, the product `A * etaCl43` is skew-symmetric. -/
theorem mul_eta_cl43_skew {A : Matrix (Fin 7) (Fin 7) ℚ} (hA : so34Skew A) :
    (A * etaCl43)ᵀ = -(A * etaCl43) := by
  have hcl := (so34_skew_iff_eta_cl43 A).mp hA
  have h1 : Aᵀ * etaCl43 = -(etaCl43 * A) := eq_neg_of_add_eq_zero_left hcl
  calc
    (A * etaCl43)ᵀ = etaCl43ᵀ * Aᵀ := Matrix.transpose_mul A etaCl43
    _ = etaCl43 * Aᵀ := by rw [eta_cl43_transpose]
    _ = (etaCl43 * Aᵀ) * (etaCl43 * etaCl43) := by rw [eta_cl43_sq, Matrix.mul_one]
    _ = etaCl43 * (Aᵀ * etaCl43) * etaCl43 := by simp only [Matrix.mul_assoc]
    _ = etaCl43 * (-(etaCl43 * A)) * etaCl43 := by rw [h1]
    _ = -((etaCl43 * etaCl43) * A * etaCl43) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(A * etaCl43) := by rw [eta_cl43_sq, Matrix.one_mul]

/-- Equivalent form `etaCl43 * Aᵀ = -(A * etaCl43)` for `so34Skew A`. -/
theorem eta_cl43_mul_transpose_eq {A : Matrix (Fin 7) (Fin 7) ℚ} (hA : so34Skew A) :
    etaCl43 * Aᵀ = -(A * etaCl43) := by
  have h := mul_eta_cl43_skew hA
  rwa [Matrix.transpose_mul, eta_cl43_transpose] at h

theorem bivector_lift_zero : bivectorLift 0 = 0 := by
  simp [bivectorLift]

theorem bivector_lift_add (A B : Matrix (Fin 7) (Fin 7) ℚ) :
    bivectorLift (A + B) = bivectorLift A + bivectorLift B := by
  simp only [bivectorLift, Matrix.add_mul, Matrix.add_apply, add_smul, Matrix.mul_add,
    Finset.sum_add_distrib, smul_add]

theorem bivector_lift_smul (c : ℚ) (A : Matrix (Fin 7) (Fin 7) ℚ) :
    bivectorLift (c • A) = c • bivectorLift A := by
  simp only [bivectorLift, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  rw [smul_comm c (1 / 4 : ℚ)]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_smul, smul_smul]

/-- Quadratic commutator identity `[L_i * L_j, L_k] = 2 η_{jk} L_i - 2 η_{ik} L_j`. -/
theorem comm_left_mul_pair_single (i j k : Fin 7) :
    matComm8 (leftMulMatQ i.succ * leftMulMatQ j.succ) (leftMulMatQ k.succ) =
      (2 * etaCl43 j k) • leftMulMatQ i.succ - (2 * etaCl43 i k) • leftMulMatQ j.succ := by
  have hjk := left_mul_q_anticomm_eta j k
  have hik := left_mul_q_anticomm_eta i k
  have hjk' : leftMulMatQ j.succ * leftMulMatQ k.succ =
      (2 * etaCl43 j k) • (1 : Matrix (Fin 8) (Fin 8) ℚ) -
        leftMulMatQ k.succ * leftMulMatQ j.succ :=
    eq_sub_of_add_eq hjk
  have hik' : leftMulMatQ i.succ * leftMulMatQ k.succ =
      (2 * etaCl43 i k) • (1 : Matrix (Fin 8) (Fin 8) ℚ) -
        leftMulMatQ k.succ * leftMulMatQ i.succ :=
    eq_sub_of_add_eq hik
  calc
    matComm8 (leftMulMatQ i.succ * leftMulMatQ j.succ) (leftMulMatQ k.succ)
      = leftMulMatQ i.succ * (leftMulMatQ j.succ * leftMulMatQ k.succ) -
          leftMulMatQ k.succ * leftMulMatQ i.succ * leftMulMatQ j.succ := by
          simp only [matComm8, Matrix.mul_assoc]
    _ = leftMulMatQ i.succ * ((2 * etaCl43 j k) • (1 : Matrix (Fin 8) (Fin 8) ℚ) -
            leftMulMatQ k.succ * leftMulMatQ j.succ) -
          leftMulMatQ k.succ * leftMulMatQ i.succ * leftMulMatQ j.succ := by
          rw [hjk']
    _ = (2 * etaCl43 j k) • leftMulMatQ i.succ -
          (leftMulMatQ i.succ * leftMulMatQ k.succ + leftMulMatQ k.succ * leftMulMatQ i.succ) *
            leftMulMatQ j.succ := by
          simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc,
            Matrix.add_mul]
          abel
    _ = (2 * etaCl43 j k) • leftMulMatQ i.succ -
          ((2 * etaCl43 i k) • (1 : Matrix (Fin 8) (Fin 8) ℚ)) * leftMulMatQ j.succ := by
          rw [hik', sub_add_cancel]
    _ = (2 * etaCl43 j k) • leftMulMatQ i.succ - (2 * etaCl43 i k) • leftMulMatQ j.succ := by
          simp only [Matrix.smul_mul, Matrix.one_mul]

/-- Exact `+1` vector intertwining `[bivectorLift A, L_k] = ∑ m, A m k • L_m`
    for every `so(3,4)`-skew matrix `A`. -/
theorem bivector_lift_comm_left_mul {A : Matrix (Fin 7) (Fin 7) ℚ}
    (hA : so34Skew A) (k : Fin 7) :
    matComm8 (bivectorLift A) (leftMulMatQ k.succ) =
      ∑ m : Fin 7, A m k • leftMulMatQ m.succ := by
  have hskew : (A * etaCl43)ᵀ = -(A * etaCl43) := mul_eta_cl43_skew hA
  have hskew_entry : ∀ i j : Fin 7, (A * etaCl43) i j = -(A * etaCl43) j i := by
    intro i j
    have hij := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M j i) hskew
    simpa [Matrix.transpose_apply] using hij
  have hmul_eta : ∀ i : Fin 7, ∑ j : Fin 7, (A * etaCl43) i j * etaCl43 j k = A i k := by
    intro i
    calc
      ∑ j : Fin 7, (A * etaCl43) i j * etaCl43 j k = ((A * etaCl43) * etaCl43) i k := by
          simp [Matrix.mul_apply]
      _ = (A * (etaCl43 * etaCl43)) i k := by rw [Matrix.mul_assoc]
      _ = A i k := by rw [eta_cl43_sq, Matrix.mul_one]
  have hcomm_expand :
      matComm8 (bivectorLift A) (leftMulMatQ k.succ) =
        (1 / 4 : ℚ) • ∑ i : Fin 7, ∑ j : Fin 7,
          (A * etaCl43) i j •
            matComm8 (leftMulMatQ i.succ * leftMulMatQ j.succ) (leftMulMatQ k.succ) := by
    simp only [bivectorLift, matComm8, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← smul_sub]
  rw [hcomm_expand]
  have hstep :
      ∑ i : Fin 7, ∑ j : Fin 7,
          (A * etaCl43) i j •
            matComm8 (leftMulMatQ i.succ * leftMulMatQ j.succ) (leftMulMatQ k.succ) =
        (4 : ℚ) • ∑ m : Fin 7, A m k • leftMulMatQ m.succ := by
    have hsplit :
        (∑ i : Fin 7, ∑ j : Fin 7,
            (A * etaCl43) i j •
              matComm8 (leftMulMatQ i.succ * leftMulMatQ j.succ) (leftMulMatQ k.succ)) =
          (∑ i : Fin 7, ∑ j : Fin 7,
              ((A * etaCl43) i j * (2 * etaCl43 j k)) • leftMulMatQ i.succ) -
            (∑ i : Fin 7, ∑ j : Fin 7,
              ((A * etaCl43) i j * (2 * etaCl43 i k)) • leftMulMatQ j.succ) := by
      simp only [comm_left_mul_pair_single, smul_sub, smul_smul, Finset.sum_sub_distrib]
    rw [hsplit]
    have hfirst :
        (∑ i : Fin 7, ∑ j : Fin 7,
            ((A * etaCl43) i j * (2 * etaCl43 j k)) • leftMulMatQ i.succ) =
          (2 : ℚ) • ∑ i : Fin 7, A i k • leftMulMatQ i.succ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_smul, smul_smul]
      congr 1
      calc
        ∑ j : Fin 7, (A * etaCl43) i j * (2 * etaCl43 j k)
          = 2 * ∑ j : Fin 7, (A * etaCl43) i j * etaCl43 j k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              exact mul_left_comm ((A * etaCl43) i j) 2 (etaCl43 j k)
        _ = 2 * A i k := by rw [hmul_eta i]
    have hsecond :
        (∑ i : Fin 7, ∑ j : Fin 7,
            ((A * etaCl43) i j * (2 * etaCl43 i k)) • leftMulMatQ j.succ) =
          -((2 : ℚ) • ∑ j : Fin 7, A j k • leftMulMatQ j.succ) := by
      rw [Finset.sum_comm, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_smul, ← neg_smul, smul_smul]
      congr 1
      calc
        ∑ i : Fin 7, (A * etaCl43) i j * (2 * etaCl43 i k)
          = -(2 * ∑ i : Fin 7, (A * etaCl43) j i * etaCl43 i k) := by
              rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hskew_entry i j, neg_mul, mul_left_comm ((A * etaCl43) j i) 2 (etaCl43 i k)]
        _ = -2 * A j k := by rw [hmul_eta j, neg_mul]
    rw [hfirst, hsecond, sub_neg_eq_add, ← add_smul]
    norm_num
  rw [hstep, smul_smul]
  norm_num

/-- Exact `+1` Lie bracket homomorphism `[bivectorLift A, bivectorLift B] = bivectorLift (A * B - B * A)`
    for any `so(3,4)`-skew matrix `A` and arbitrary `B`. -/
theorem bivector_lift_lie_bracket {A : Matrix (Fin 7) (Fin 7) ℚ}
    (hA : so34Skew A) (B : Matrix (Fin 7) (Fin 7) ℚ) :
    matComm8 (bivectorLift A) (bivectorLift B) = bivectorLift (A * B - B * A) := by
  have hder : ∀ X Y Z : Matrix (Fin 8) (Fin 8) ℚ,
      matComm8 X (Y * Z) = matComm8 X Y * Z + Y * matComm8 X Z := by
    intro X Y Z
    simp only [matComm8, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hetaA : etaCl43 * Aᵀ = -(A * etaCl43) := eta_cl43_mul_transpose_eq hA
  have hBA_eta :
      ∀ a n : Fin 7, ∑ b : Fin 7, (B * etaCl43) a b * A n b = -((B * A * etaCl43) a n) := by
    intro a n
    calc
      ∑ b : Fin 7, (B * etaCl43) a b * A n b
        = ∑ b : Fin 7, (B * etaCl43) a b * Aᵀ b n := by
            refine Finset.sum_congr rfl fun b _ => by simp [Matrix.transpose_apply]
      _ = ((B * etaCl43) * Aᵀ) a n := by simp [Matrix.mul_apply]
      _ = (B * (etaCl43 * Aᵀ)) a n := by rw [Matrix.mul_assoc]
      _ = (B * -(A * etaCl43)) a n := by rw [hetaA]
      _ = -((B * A * etaCl43) a n) := by simp [Matrix.mul_assoc]
  have hAB_eta :
      ∀ m b : Fin 7, ∑ a : Fin 7, (B * etaCl43) a b * A m a = (A * B * etaCl43) m b := by
    intro m b
    calc
      ∑ a : Fin 7, (B * etaCl43) a b * A m a
        = ∑ a : Fin 7, A m a * (B * etaCl43) a b := by
            refine Finset.sum_congr rfl fun a _ => mul_comm _ _
      _ = (A * (B * etaCl43)) m b := by simp [Matrix.mul_apply]
      _ = (A * B * etaCl43) m b := by rw [Matrix.mul_assoc]
  have hcomm_B :
      matComm8 (bivectorLift A) (bivectorLift B) =
        (1 / 4 : ℚ) • ∑ a : Fin 7, ∑ b : Fin 7,
          (B * etaCl43) a b •
            matComm8 (bivectorLift A) (leftMulMatQ a.succ * leftMulMatQ b.succ) := by
    let X := bivectorLift A
    change matComm8 X (bivectorLift B) =
      (1 / 4 : ℚ) • ∑ a : Fin 7, ∑ b : Fin 7,
        (B * etaCl43) a b • matComm8 X (leftMulMatQ a.succ * leftMulMatQ b.succ)
    rw [bivectorLift, matComm8, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [matComm8, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  rw [hcomm_B]
  congr 1
  have hinner :
      (∑ a : Fin 7, ∑ b : Fin 7,
          (B * etaCl43) a b •
            matComm8 (bivectorLift A) (leftMulMatQ a.succ * leftMulMatQ b.succ)) =
        (∑ m : Fin 7, ∑ b : Fin 7,
            leftMulMatQ m.succ * ((A * B * etaCl43) m b • leftMulMatQ b.succ)) -
          (∑ a : Fin 7, ∑ n : Fin 7,
            leftMulMatQ a.succ * ((B * A * etaCl43) a n • leftMulMatQ n.succ)) := by
    have hsplit :
        (∑ a : Fin 7, ∑ b : Fin 7,
            (B * etaCl43) a b •
              matComm8 (bivectorLift A) (leftMulMatQ a.succ * leftMulMatQ b.succ)) =
          (∑ a : Fin 7, ∑ b : Fin 7, ∑ m : Fin 7,
              ((B * etaCl43) a b * A m a) • (leftMulMatQ m.succ * leftMulMatQ b.succ)) +
            (∑ a : Fin 7, ∑ b : Fin 7, ∑ n : Fin 7,
              ((B * etaCl43) a b * A n b) • (leftMulMatQ a.succ * leftMulMatQ n.succ)) := by
      simp only [hder, bivector_lift_comm_left_mul hA, Finset.sum_mul, Finset.mul_sum,
        Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_add, smul_smul,
        Finset.sum_add_distrib]
    rw [hsplit]
    have hterm1 :
        (∑ a : Fin 7, ∑ b : Fin 7, ∑ m : Fin 7,
            ((B * etaCl43) a b * A m a) • (leftMulMatQ m.succ * leftMulMatQ b.succ)) =
          ∑ m : Fin 7, ∑ b : Fin 7,
            leftMulMatQ m.succ * ((A * B * etaCl43) m b • leftMulMatQ b.succ) := by
      rw [Finset.sum_comm]
      calc
        ∑ b : Fin 7, ∑ a : Fin 7, ∑ m : Fin 7,
            ((B * etaCl43) a b * A m a) • (leftMulMatQ m.succ * leftMulMatQ b.succ)
          = ∑ b : Fin 7, ∑ m : Fin 7, ∑ a : Fin 7,
              ((B * etaCl43) a b * A m a) • (leftMulMatQ m.succ * leftMulMatQ b.succ) := by
              refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ m : Fin 7, ∑ b : Fin 7, ∑ a : Fin 7,
              ((B * etaCl43) a b * A m a) • (leftMulMatQ m.succ * leftMulMatQ b.succ) :=
              Finset.sum_comm
        _ = ∑ m : Fin 7, ∑ b : Fin 7,
              leftMulMatQ m.succ * ((A * B * etaCl43) m b • leftMulMatQ b.succ) := by
              refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => ?_
              rw [← Finset.sum_smul, hAB_eta m b, Matrix.mul_smul]
    have hterm2 :
        (∑ a : Fin 7, ∑ b : Fin 7, ∑ n : Fin 7,
            ((B * etaCl43) a b * A n b) • (leftMulMatQ a.succ * leftMulMatQ n.succ)) =
          -(∑ a : Fin 7, ∑ n : Fin 7,
            leftMulMatQ a.succ * ((B * A * etaCl43) a n • leftMulMatQ n.succ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.sum_smul, hBA_eta a n, neg_smul, Matrix.mul_smul]
    rw [hterm1, hterm2, sub_eq_add_neg]
  rw [hinner]
  simp only [Matrix.sub_mul, Matrix.sub_apply, sub_smul, Matrix.mul_sub,
    Finset.sum_sub_distrib]

/-- Closed `so(3,4)` Lie subalgebra embedding via `bivectorLift`. -/
theorem so34_bivector_lift_subalgebra {A B : Matrix (Fin 7) (Fin 7) ℚ}
    (hA : so34Skew A) (hB : so34Skew B) :
    so34Skew (A * B - B * A) ∧
      matComm8 (bivectorLift A) (bivectorLift B) = bivectorLift (A * B - B * A) :=
  ⟨so34_skew_comm hA hB, bivector_lift_lie_bracket hA B⟩

-- ============================================================================
-- Section 3: 21-Dimensional Basis of so(3,4)
-- ============================================================================

/-- Elementary skew-symmetric matrix `E_{ij} - E_{ji}` on `Fin 7`. -/
def skewPair7 (i j : Fin 7) : Matrix (Fin 7) (Fin 7) ℚ :=
  Matrix.of fun r c : Fin 7 =>
    (if r = i ∧ c = j then (1 : ℚ) else 0) - (if r = j ∧ c = i then 1 else 0)

theorem skew_pair7_transpose (i j : Fin 7) :
    (skewPair7 i j)ᵀ = -skewPair7 i j := by
  ext r c
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewPair7, Matrix.of_apply, and_comm]
  exact (neg_sub _ _).symm

/-- Elementary `so(3,4)` generator `M_{ij} = etaImOct * (E_{ij} - E_{ji})` for `i, j : Fin 7`. -/
def so34PairGen (i j : Fin 7) : Matrix (Fin 7) (Fin 7) ℚ :=
  etaImOct * skewPair7 i j

theorem so34_pair_gen_apply (i j r c : Fin 7) :
    so34PairGen i j r c =
      (if r.val < 3 then (1 : ℚ) else -1) *
        ((if r = i ∧ c = j then (1 : ℚ) else 0) - (if r = j ∧ c = i then 1 else 0)) := by
  simp [so34PairGen, etaImOct, Matrix.diagonal_mul, skewPair7]

theorem so34_pair_gen_skew (i j : Fin 7) : so34Skew (so34PairGen i j) := by
  rw [so34Skew, so34PairGen, Matrix.transpose_mul, eta_im_oct_transpose, skew_pair7_transpose]
  calc
    (-skewPair7 i j * etaImOct) * etaImOct + etaImOct * (etaImOct * skewPair7 i j)
      = -skewPair7 i j * (etaImOct * etaImOct) + (etaImOct * etaImOct) * skewPair7 i j := by
          simp only [Matrix.mul_assoc]
    _ = -skewPair7 i j * 1 + 1 * skewPair7 i j := by rw [eta_im_oct_sq]
    _ = 0 := by simp

/-- Ordered list of the 21 pairs `(i, j)` with `i < j` in `Fin 7`. -/
def so34IndexPairs : Fin 21 → Fin 7 × Fin 7
  | ⟨0, _⟩ => (0, 1) | ⟨1, _⟩ => (0, 2) | ⟨2, _⟩ => (0, 3) | ⟨3, _⟩ => (0, 4)
  | ⟨4, _⟩ => (0, 5) | ⟨5, _⟩ => (0, 6) | ⟨6, _⟩ => (1, 2) | ⟨7, _⟩ => (1, 3)
  | ⟨8, _⟩ => (1, 4) | ⟨9, _⟩ => (1, 5) | ⟨10, _⟩ => (1, 6) | ⟨11, _⟩ => (2, 3)
  | ⟨12, _⟩ => (2, 4) | ⟨13, _⟩ => (2, 5) | ⟨14, _⟩ => (2, 6) | ⟨15, _⟩ => (3, 4)
  | ⟨16, _⟩ => (3, 5) | ⟨17, _⟩ => (3, 6) | ⟨18, _⟩ => (4, 5) | ⟨19, _⟩ => (4, 6)
  | ⟨20, _⟩ => (5, 6)
  | ⟨n + 21, h⟩ => absurd h (by omega)

theorem so34_index_pairs_lt (a : Fin 21) :
    (so34IndexPairs a).1 < (so34IndexPairs a).2 := by
  fin_cases a <;> simp [so34IndexPairs]

theorem so34_index_pairs_inj : Function.Injective so34IndexPairs := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | cases hab

theorem so34_index_pairs_surj (r c : Fin 7) (hrc : r < c) :
    ∃ a : Fin 21, so34IndexPairs a = (r, c) := by
  fin_cases r <;> fin_cases c <;>
    first
    | exact absurd hrc (by decide)
    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩
    | exact ⟨8, rfl⟩ | exact ⟨9, rfl⟩ | exact ⟨10, rfl⟩ | exact ⟨11, rfl⟩
    | exact ⟨12, rfl⟩ | exact ⟨13, rfl⟩ | exact ⟨14, rfl⟩ | exact ⟨15, rfl⟩
    | exact ⟨16, rfl⟩ | exact ⟨17, rfl⟩ | exact ⟨18, rfl⟩ | exact ⟨19, rfl⟩
    | exact ⟨20, rfl⟩

/-- Complete 21-dimensional basis of `so(3,4)`. -/
def so34Basis (a : Fin 21) : Matrix (Fin 7) (Fin 7) ℚ :=
  so34PairGen (so34IndexPairs a).1 (so34IndexPairs a).2

theorem so34_basis_skew (a : Fin 21) : so34Skew (so34Basis a) :=
  so34_pair_gen_skew (so34IndexPairs a).1 (so34IndexPairs a).2

theorem so34_basis_linear_independent_q :
    ∀ c : Fin 21 → ℚ, (∑ a : Fin 21, c a • so34Basis a) = 0 → ∀ a : Fin 21, c a = 0 := by
  intro c hc a
  have hlt := so34_index_pairs_lt a
  have hcoord :
      (∑ x : Fin 21, c x • so34Basis x) (so34IndexPairs a).1 (so34IndexPairs a).2 =
        c a * (if (so34IndexPairs a).1.val < 3 then (1 : ℚ) else -1) := by
    rw [Matrix.sum_apply, Finset.sum_eq_single a]
    · simp [so34Basis, so34_pair_gen_apply, hlt.ne]
    · intro x _ hxa
      have hxlt := so34_index_pairs_lt x
      have hne : so34IndexPairs x ≠ so34IndexPairs a := fun h => hxa (so34_index_pairs_inj h)
      have h1 : ¬((so34IndexPairs a).1 = (so34IndexPairs x).1 ∧
          (so34IndexPairs a).2 = (so34IndexPairs x).2) := by
        intro ⟨h1, h2⟩
        exact hne (Prod.ext h1.symm h2.symm)
      have h2 : ¬((so34IndexPairs a).1 = (so34IndexPairs x).2 ∧
          (so34IndexPairs a).2 = (so34IndexPairs x).1) := by
        intro ⟨h1, h2⟩
        omega
      simp [so34Basis, so34_pair_gen_apply, h1, h2]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  have hval := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ =>
    M (so34IndexPairs a).1 (so34IndexPairs a).2) hc
  rw [hcoord] at hval
  have hdiag : (if (so34IndexPairs a).1.val < 3 then (1 : ℚ) else -1) ≠ 0 := by
    split_ifs <;> norm_num
  exact (mul_eq_zero.mp (by simpa using hval)).resolve_right hdiag

/-- Every `so34Skew` matrix lies in the `ℚ`-span of the 21 basis elements `so34Basis`. -/
theorem so34_skew_eq_sum_basis {A : Matrix (Fin 7) (Fin 7) ℚ} (hA : so34Skew A) :
    A = ∑ a : Fin 21,
      (etaImOct (so34IndexPairs a).1 (so34IndexPairs a).1 * A (so34IndexPairs a).1 (so34IndexPairs a).2) •
        so34Basis a := by
  have hskew : (etaImOct * A)ᵀ = -(etaImOct * A) := by
    calc
      (etaImOct * A)ᵀ = Aᵀ * etaImOctᵀ := Matrix.transpose_mul etaImOct A
      _ = Aᵀ * etaImOct := by rw [eta_im_oct_transpose]
      _ = -(etaImOct * A) := eq_neg_of_add_eq_zero_left hA
  have hskew_entry : ∀ i j : Fin 7, (etaImOct * A) i j = -(etaImOct * A) j i := by
    intro i j
    have hij := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M j i) hskew
    simpa [Matrix.transpose_apply] using hij
  have hdiag_zero : ∀ i : Fin 7, (etaImOct * A) i i = 0 := by
    intro i
    have hii := hskew_entry i i
    linarith
  have h_etaA :
      etaImOct * A = ∑ a : Fin 21,
        ((etaImOct * A) (so34IndexPairs a).1 (so34IndexPairs a).2) •
          skewPair7 (so34IndexPairs a).1 (so34IndexPairs a).2 := by
    ext r c
    rw [Matrix.sum_apply]
    rcases lt_trichotomy r c with hrc | rfl | hcr
    · obtain ⟨a₀, ha₀⟩ := so34_index_pairs_surj r c hrc
      rw [Finset.sum_eq_single a₀]
      · simp [ha₀, skewPair7, hrc.ne]
      · intro x _ hxa
        have hxlt := so34_index_pairs_lt x
        have hne : so34IndexPairs x ≠ (r, c) := fun h => hxa (so34_index_pairs_inj (h.trans ha₀.symm))
        have h1 : ¬(r = (so34IndexPairs x).1 ∧ c = (so34IndexPairs x).2) := by
          intro ⟨h1, h2⟩; exact hne (Prod.ext h1.symm h2.symm)
        have h2 : ¬(r = (so34IndexPairs x).2 ∧ c = (so34IndexPairs x).1) := by
          intro ⟨h1, h2⟩; omega
        simp [skewPair7, h1, h2]
      · intro ha; exact absurd (Finset.mem_univ a₀) ha
    · rw [hdiag_zero r, Finset.sum_eq_zero]
      intro x _
      have hxlt := so34_index_pairs_lt x
      have hne : ¬(r = (so34IndexPairs x).1 ∧ r = (so34IndexPairs x).2) := fun ⟨h1, h2⟩ =>
        hxlt.ne (h1.symm.trans h2)
      have hne2 : ¬(r = (so34IndexPairs x).2 ∧ r = (so34IndexPairs x).1) := fun ⟨h1, h2⟩ =>
        hxlt.ne (h2.symm.trans h1)
      simp [skewPair7, hne, hne2]
    · obtain ⟨a₀, ha₀⟩ := so34_index_pairs_surj c r hcr
      rw [hskew_entry r c, Finset.sum_eq_single a₀]
      · simp [ha₀, skewPair7, hcr.ne']
      · intro x _ hxa
        have hxlt := so34_index_pairs_lt x
        have hne : so34IndexPairs x ≠ (c, r) := fun h => hxa (so34_index_pairs_inj (h.trans ha₀.symm))
        have h1 : ¬(r = (so34IndexPairs x).1 ∧ c = (so34IndexPairs x).2) := by
          intro ⟨h1, h2⟩; omega
        have h2 : ¬(r = (so34IndexPairs x).2 ∧ c = (so34IndexPairs x).1) := by
          intro ⟨h1, h2⟩; exact hne (Prod.ext h2.symm h1.symm)
        simp [skewPair7, h1, h2]
      · intro ha; exact absurd (Finset.mem_univ a₀) ha
  calc
    A = (etaImOct * etaImOct) * A := by rw [eta_im_oct_sq, Matrix.one_mul]
    _ = etaImOct * (etaImOct * A) := by rw [Matrix.mul_assoc]
    _ = etaImOct * ∑ a : Fin 21,
          ((etaImOct * A) (so34IndexPairs a).1 (so34IndexPairs a).2) •
            skewPair7 (so34IndexPairs a).1 (so34IndexPairs a).2 := by
          congr 1
    _ = ∑ a : Fin 21,
          ((etaImOct * A) (so34IndexPairs a).1 (so34IndexPairs a).2) • so34Basis a := by
          rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.mul_smul]
          rfl
    _ = ∑ a : Fin 21,
          (etaImOct (so34IndexPairs a).1 (so34IndexPairs a).1 *
            A (so34IndexPairs a).1 (so34IndexPairs a).2) • so34Basis a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1
          simp [etaImOct, Matrix.diagonal_mul]

theorem so34_basis_bivector_lift_vector (a : Fin 21) (k : Fin 7) :
    matComm8 (bivectorLift (so34Basis a)) (leftMulMatQ k.succ) =
      ∑ m : Fin 7, so34Basis a m k • leftMulMatQ m.succ :=
  bivector_lift_comm_left_mul (so34_basis_skew a) k

theorem so34_basis_bivector_lift_bracket (a b : Fin 21) :
    matComm8 (bivectorLift (so34Basis a)) (bivectorLift (so34Basis b)) =
      bivectorLift (matComm7 (so34Basis a) (so34Basis b)) :=
  bivector_lift_lie_bracket (so34_basis_skew a) (so34Basis b)

-- ============================================================================
-- Section 4: Embedding g_{2(2)} = Der(O'), Subalgebra Lifts, and Mixed-Grade Triples
-- ============================================================================

/-- Every split-octonion derivation `isSplitOctDer A` is `etaImOct`-skew (`so34Skew`). -/
theorem is_split_oct_der_so34_skew (A : Matrix (Fin 7) (Fin 7) ℤ)
    (hA : SplitG22WignerLittleGroups.isSplitOctDer A) :
    so34Skew (SplitG22WignerLittleGroups.toMat7Q A) := by
  have hder0 : ∀ i j : Fin 7,
      SplitG22WignerLittleGroups.applyDer7 A
        (SplitG22WignerLittleGroups.splitOctMul
          (SplitG22WignerLittleGroups.octBasis i.succ)
          (SplitG22WignerLittleGroups.octBasis j.succ)) 0 = 0 := by
    intro i j
    rfl
  ext i j
  have hij := hA i j 0
  have hji := hA j i 0
  have hsum :
      SplitG22WignerLittleGroups.splitOctMul
          (SplitG22WignerLittleGroups.applyDer7 A (SplitG22WignerLittleGroups.octBasis i.succ))
          (SplitG22WignerLittleGroups.octBasis j.succ) 0 +
        SplitG22WignerLittleGroups.splitOctMul
          (SplitG22WignerLittleGroups.octBasis i.succ)
          (SplitG22WignerLittleGroups.applyDer7 A (SplitG22WignerLittleGroups.octBasis j.succ)) 0 +
        (SplitG22WignerLittleGroups.splitOctMul
          (SplitG22WignerLittleGroups.applyDer7 A (SplitG22WignerLittleGroups.octBasis j.succ))
          (SplitG22WignerLittleGroups.octBasis i.succ) 0 +
        SplitG22WignerLittleGroups.splitOctMul
          (SplitG22WignerLittleGroups.octBasis j.succ)
          (SplitG22WignerLittleGroups.applyDer7 A (SplitG22WignerLittleGroups.octBasis i.succ)) 0) = 0 := by
    rw [← hij, ← hji, hder0 i j, hder0 j i, add_zero]
  have hquad : ∀ (v : Fin 7 → ℤ) (b : Fin 7),
      SplitG22WignerLittleGroups.splitOctMul
        (fun k : Fin 8 => match k with | ⟨0, _⟩ => 0 | ⟨r + 1, _⟩ => v ⟨r, by omega⟩)
        (SplitG22WignerLittleGroups.octBasis b.succ) 0 +
      SplitG22WignerLittleGroups.splitOctMul
        (SplitG22WignerLittleGroups.octBasis b.succ)
        (fun k : Fin 8 => match k with | ⟨0, _⟩ => 0 | ⟨r + 1, _⟩ => v ⟨r, by omega⟩) 0 =
        -2 * (if b.val < 3 then (1 : ℤ) else -1) * v b := by
    intro v b
    fin_cases b <;>
      · simp [SplitG22WignerLittleGroups.splitOctMul, SplitG22WignerLittleGroups.quatMul,
          SplitG22WignerLittleGroups.octBasis]
        ring
  have happly : ∀ (a : Fin 7),
      SplitG22WignerLittleGroups.applyDer7 A (SplitG22WignerLittleGroups.octBasis a.succ) =
        fun k : Fin 8 => match k with
          | ⟨0, _⟩ => 0
          | ⟨r + 1, _⟩ => A ⟨r, by omega⟩ a := by
    intro a
    ext m
    rcases m with ⟨m, hm⟩
    cases m with
    | zero => rfl
    | succ r =>
      simp only [SplitG22WignerLittleGroups.applyDer7, SplitG22WignerLittleGroups.octBasis]
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca
        have hne : (c.succ : Fin 8) ≠ a.succ := fun h => hca (Fin.succ_inj.mp h)
        simp [hne]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
  rw [happly i, happly j] at hsum
  have h1 := hquad (fun r => A r i) j
  have h2 := hquad (fun r => A r j) i
  have heq :
      -2 * (if j.val < 3 then (1 : ℤ) else -1) * A j i +
        -2 * (if i.val < 3 then (1 : ℤ) else -1) * A i j = 0 := by
    linarith [h1, h2, hsum]
  have hint :
      (if j.val < 3 then (1 : ℤ) else -1) * A j i +
        (if i.val < 3 then (1 : ℤ) else -1) * A i j = 0 := by
    linarith [heq]
  have hq :
      ((A j i : ℚ) * (if j.val < 3 then (1 : ℚ) else -1) +
        (if i.val < 3 then (1 : ℚ) else -1) * (A i j : ℚ)) = 0 := by
    have hq0 :
        ((if j.val < 3 then (1 : ℚ) else -1) * (A j i : ℚ) +
          (if i.val < 3 then (1 : ℚ) else -1) * (A i j : ℚ)) = 0 := by
      exact_mod_cast hint
    linarith [hq0]
  simpa [so34Skew, etaImOct, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
    SplitG22WignerLittleGroups.toMat7Q, Matrix.map_apply] using hq

theorem is_split_oct_der_bivector_lift_bracket (A B : Matrix (Fin 7) (Fin 7) ℤ)
    (hA : SplitG22WignerLittleGroups.isSplitOctDer A)
    (hB : SplitG22WignerLittleGroups.isSplitOctDer B) :
    so34Skew (matComm7 (SplitG22WignerLittleGroups.toMat7Q A)
        (SplitG22WignerLittleGroups.toMat7Q B)) ∧
      matComm8 (bivectorLift (SplitG22WignerLittleGroups.toMat7Q A))
          (bivectorLift (SplitG22WignerLittleGroups.toMat7Q B)) =
        bivectorLift (matComm7 (SplitG22WignerLittleGroups.toMat7Q A)
          (SplitG22WignerLittleGroups.toMat7Q B)) :=
  so34_bivector_lift_subalgebra (is_split_oct_der_so34_skew A hA)
    (is_split_oct_der_so34_skew B hB)

/-- Explicit 14-dimensional integer basis of `Der(O') = g_{2(2)}`. -/
def g22DerBasis : Fin 14 → Matrix (Fin 7) (Fin 7) ℤ
  | ⟨0, _⟩ => !![0, 1, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 0, 0, 0]
  | ⟨1, _⟩ => !![0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, -1, 0, 0]
  | ⟨2, _⟩ => !![0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, -1, 0;
      1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0]
  | ⟨3, _⟩ => !![0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, -1;
      0, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0]
  | ⟨4, _⟩ => !![0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0;
      0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0]
  | ⟨5, _⟩ => !![0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0;
      0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0]
  | ⟨6, _⟩ => !![0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, -1, 0]
  | ⟨7, _⟩ => !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0;
      0, 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0]
  | ⟨8, _⟩ => !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, -1, 0, 0, 0;
      0, 0, -1, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0]
  | ⟨9, _⟩ => !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, -1;
      0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0]
  | ⟨10, _⟩ => !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0]
  | ⟨11, _⟩ => !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 1, 0, 0; 0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, -1, 0]
  | ⟨12, _⟩ => !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, -1; 0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0]
  | ⟨13, _⟩ => !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, -1, 0, 0, 0]
  | ⟨n + 14, h⟩ => absurd h (by omega)

private theorem g22_der_basis_0 : SplitG22WignerLittleGroups.isSplitOctDer (g22DerBasis 0) := by decide
private theorem g22_der_basis_1 : SplitG22WignerLittleGroups.isSplitOctDer (g22DerBasis 1) := by decide
private theorem g22_der_basis_2 : SplitG22WignerLittleGroups.isSplitOctDer (g22DerBasis 2) := by decide
private theorem g22_der_basis_3 : SplitG22WignerLittleGroups.isSplitOctDer (g22DerBasis 3) := by decide
private theorem g22_der_basis_4 : SplitG22WignerLittleGroups.isSplitOctDer (g22DerBasis 4) := by decide
private theorem g22_der_basis_5 : SplitG22WignerLittleGroups.isSplitOctDer (g22DerBasis 5) := by decide
private theorem g22_der_basis_6 : SplitG22WignerLittleGroups.isSplitOctDer (g22DerBasis 6) := by decide
private theorem g22_der_basis_7 : SplitG22WignerLittleGroups.isSplitOctDer (g22DerBasis 7) := by decide
private theorem g22_der_basis_8 : SplitG22WignerLittleGroups.isSplitOctDer (g22DerBasis 8) := by decide
private theorem g22_der_basis_9 : SplitG22WignerLittleGroups.isSplitOctDer (g22DerBasis 9) := by decide
private theorem g22_der_basis_10 : SplitG22WignerLittleGroups.isSplitOctDer (g22DerBasis 10) := by decide
private theorem g22_der_basis_11 : SplitG22WignerLittleGroups.isSplitOctDer (g22DerBasis 11) := by decide
private theorem g22_der_basis_12 : SplitG22WignerLittleGroups.isSplitOctDer (g22DerBasis 12) := by decide
private theorem g22_der_basis_13 : SplitG22WignerLittleGroups.isSplitOctDer (g22DerBasis 13) := by decide

theorem g22_der_basis_are_derivations (a : Fin 14) :
    SplitG22WignerLittleGroups.isSplitOctDer (g22DerBasis a) := by
  fin_cases a
  · exact g22_der_basis_0
  · exact g22_der_basis_1
  · exact g22_der_basis_2
  · exact g22_der_basis_3
  · exact g22_der_basis_4
  · exact g22_der_basis_5
  · exact g22_der_basis_6
  · exact g22_der_basis_7
  · exact g22_der_basis_8
  · exact g22_der_basis_9
  · exact g22_der_basis_10
  · exact g22_der_basis_11
  · exact g22_der_basis_12
  · exact g22_der_basis_13

theorem g22_der_basis_so34_skew (a : Fin 14) :
    so34Skew (SplitG22WignerLittleGroups.toMat7Q (g22DerBasis a)) :=
  is_split_oct_der_so34_skew (g22DerBasis a) (g22_der_basis_are_derivations a)

theorem g22_der_basis_linear_independent_q :
    ∀ c : Fin 14 → ℚ,
      (∑ a : Fin 14, c a • SplitG22WignerLittleGroups.toMat7Q (g22DerBasis a)) = 0 →
      ∀ a : Fin 14, c a = 0 := by
  intro c hc a
  have h01 := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M 0 1) hc
  have h02 := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M 0 2) hc
  have h03 := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M 0 3) hc
  have h04 := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M 0 4) hc
  have h05 := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M 0 5) hc
  have h06 := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M 0 6) hc
  have h12 := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M 1 2) hc
  have h13 := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M 1 3) hc
  have h14 := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M 1 4) hc
  have h15 := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M 1 5) hc
  have h16 := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M 1 6) hc
  have h34 := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M 3 4) hc
  have h35 := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M 3 5) hc
  have h36 := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℚ => M 3 6) hc
  simp [Fin.sum_univ_succ, SplitG22WignerLittleGroups.toMat7Q,
    g22DerBasis] at h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h34 h35 h36
  fin_cases a <;> assumption

theorem g22_der_basis_bivector_lift_bracket (a b : Fin 14) :
    so34Skew (matComm7 (SplitG22WignerLittleGroups.toMat7Q (g22DerBasis a))
        (SplitG22WignerLittleGroups.toMat7Q (g22DerBasis b))) ∧
      matComm8 (bivectorLift (SplitG22WignerLittleGroups.toMat7Q (g22DerBasis a)))
          (bivectorLift (SplitG22WignerLittleGroups.toMat7Q (g22DerBasis b))) =
        bivectorLift (matComm7 (SplitG22WignerLittleGroups.toMat7Q (g22DerBasis a))
          (SplitG22WignerLittleGroups.toMat7Q (g22DerBasis b))) :=
  is_split_oct_der_bivector_lift_bracket (g22DerBasis a) (g22DerBasis b)
    (g22_der_basis_are_derivations a) (g22_der_basis_are_derivations b)

/-- Lifted `so(3)`, `so(2,1)`, and `e(2)` generators from `SplitG22WignerLittleGroups`. -/
def so3BivectorLift (a : Fin 3) : Matrix (Fin 8) (Fin 8) ℚ :=
  bivectorLift (SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.so3Gen a))

def so21BivectorLift (a : Fin 3) : Matrix (Fin 8) (Fin 8) ℚ :=
  bivectorLift (SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.so21Gen a))

def euc2BivectorLift (a : Fin 3) : Matrix (Fin 8) (Fin 8) ℚ :=
  bivectorLift (SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.euc2Gen a))

theorem so3_bivector_lift_brackets :
    matComm8 (so3BivectorLift 0) (so3BivectorLift 1) = (-2 : ℚ) • so3BivectorLift 2 ∧
    matComm8 (so3BivectorLift 0) (so3BivectorLift 2) = (2 : ℚ) • so3BivectorLift 1 ∧
    matComm8 (so3BivectorLift 1) (so3BivectorLift 2) = (-2 : ℚ) • so3BivectorLift 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [so3BivectorLift, so3BivectorLift,
      (is_split_oct_der_bivector_lift_bracket _ _
        (SplitG22WignerLittleGroups.so3_are_derivations 0)
        (SplitG22WignerLittleGroups.so3_are_derivations 1)).2]
    have h := SplitG22WignerLittleGroups.so3_brackets.1
    have hq : matComm7 (SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.so3Gen 0))
        (SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.so3Gen 1)) =
        (-2 : ℚ) • SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.so3Gen 2) := by
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℤ => (M i j : ℚ)) h
      simpa [matComm7, SplitG22WignerLittleGroups.matComm, SplitG22WignerLittleGroups.toMat7Q,
        Matrix.mul_apply] using hij
    rw [hq, bivector_lift_smul]
    rfl
  · rw [so3BivectorLift, so3BivectorLift,
      (is_split_oct_der_bivector_lift_bracket _ _
        (SplitG22WignerLittleGroups.so3_are_derivations 0)
        (SplitG22WignerLittleGroups.so3_are_derivations 2)).2]
    have h := SplitG22WignerLittleGroups.so3_brackets.2.1
    have hq : matComm7 (SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.so3Gen 0))
        (SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.so3Gen 2)) =
        (2 : ℚ) • SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.so3Gen 1) := by
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℤ => (M i j : ℚ)) h
      simpa [matComm7, SplitG22WignerLittleGroups.matComm, SplitG22WignerLittleGroups.toMat7Q,
        Matrix.mul_apply] using hij
    rw [hq, bivector_lift_smul]
    rfl
  · rw [so3BivectorLift, so3BivectorLift,
      (is_split_oct_der_bivector_lift_bracket _ _
        (SplitG22WignerLittleGroups.so3_are_derivations 1)
        (SplitG22WignerLittleGroups.so3_are_derivations 2)).2]
    have h := SplitG22WignerLittleGroups.so3_brackets.2.2
    have hq : matComm7 (SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.so3Gen 1))
        (SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.so3Gen 2)) =
        (-2 : ℚ) • SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.so3Gen 0) := by
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℤ => (M i j : ℚ)) h
      simpa [matComm7, SplitG22WignerLittleGroups.matComm, SplitG22WignerLittleGroups.toMat7Q,
        Matrix.mul_apply] using hij
    rw [hq, bivector_lift_smul]
    rfl

theorem so21_bivector_lift_brackets :
    matComm8 (so21BivectorLift 0) (so21BivectorLift 1) = (-2 : ℚ) • so21BivectorLift 2 ∧
    matComm8 (so21BivectorLift 0) (so21BivectorLift 2) = (2 : ℚ) • so21BivectorLift 1 ∧
    matComm8 (so21BivectorLift 1) (so21BivectorLift 2) = (2 : ℚ) • so21BivectorLift 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [so21BivectorLift, so21BivectorLift,
      (is_split_oct_der_bivector_lift_bracket _ _
        (SplitG22WignerLittleGroups.so21_are_derivations 0)
        (SplitG22WignerLittleGroups.so21_are_derivations 1)).2]
    have h := SplitG22WignerLittleGroups.so21_brackets.1
    have hq : matComm7 (SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.so21Gen 0))
        (SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.so21Gen 1)) =
        (-2 : ℚ) • SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.so21Gen 2) := by
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℤ => (M i j : ℚ)) h
      simpa [matComm7, SplitG22WignerLittleGroups.matComm, SplitG22WignerLittleGroups.toMat7Q,
        Matrix.mul_apply] using hij
    rw [hq, bivector_lift_smul]
    rfl
  · rw [so21BivectorLift, so21BivectorLift,
      (is_split_oct_der_bivector_lift_bracket _ _
        (SplitG22WignerLittleGroups.so21_are_derivations 0)
        (SplitG22WignerLittleGroups.so21_are_derivations 2)).2]
    have h := SplitG22WignerLittleGroups.so21_brackets.2.1
    have hq : matComm7 (SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.so21Gen 0))
        (SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.so21Gen 2)) =
        (2 : ℚ) • SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.so21Gen 1) := by
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℤ => (M i j : ℚ)) h
      simpa [matComm7, SplitG22WignerLittleGroups.matComm, SplitG22WignerLittleGroups.toMat7Q,
        Matrix.mul_apply] using hij
    rw [hq, bivector_lift_smul]
    rfl
  · rw [so21BivectorLift, so21BivectorLift,
      (is_split_oct_der_bivector_lift_bracket _ _
        (SplitG22WignerLittleGroups.so21_are_derivations 1)
        (SplitG22WignerLittleGroups.so21_are_derivations 2)).2]
    have h := SplitG22WignerLittleGroups.so21_brackets.2.2
    have hq : matComm7 (SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.so21Gen 1))
        (SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.so21Gen 2)) =
        (2 : ℚ) • SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.so21Gen 0) := by
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℤ => (M i j : ℚ)) h
      simpa [matComm7, SplitG22WignerLittleGroups.matComm, SplitG22WignerLittleGroups.toMat7Q,
        Matrix.mul_apply] using hij
    rw [hq, bivector_lift_smul]
    rfl

theorem euc2_bivector_lift_brackets :
    matComm8 (euc2BivectorLift 0) (euc2BivectorLift 1) = euc2BivectorLift 2 ∧
    matComm8 (euc2BivectorLift 0) (euc2BivectorLift 2) = -euc2BivectorLift 1 ∧
    matComm8 (euc2BivectorLift 1) (euc2BivectorLift 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [euc2BivectorLift, euc2BivectorLift,
      (is_split_oct_der_bivector_lift_bracket _ _
        (SplitG22WignerLittleGroups.euc2_are_derivations 0)
        (SplitG22WignerLittleGroups.euc2_are_derivations 1)).2]
    have h := SplitG22WignerLittleGroups.euc2_brackets.1
    have hq : matComm7 (SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.euc2Gen 0))
        (SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.euc2Gen 1)) =
        SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.euc2Gen 2) := by
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℤ => (M i j : ℚ)) h
      simpa [matComm7, SplitG22WignerLittleGroups.matComm, SplitG22WignerLittleGroups.toMat7Q,
        Matrix.mul_apply] using hij
    rw [hq]
    rfl
  · rw [euc2BivectorLift, euc2BivectorLift,
      (is_split_oct_der_bivector_lift_bracket _ _
        (SplitG22WignerLittleGroups.euc2_are_derivations 0)
        (SplitG22WignerLittleGroups.euc2_are_derivations 2)).2]
    have h := SplitG22WignerLittleGroups.euc2_brackets.2.1
    have hq : matComm7 (SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.euc2Gen 0))
        (SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.euc2Gen 2)) =
        (-1 : ℚ) • SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.euc2Gen 1) := by
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℤ => (M i j : ℚ)) h
      simpa [matComm7, SplitG22WignerLittleGroups.matComm, SplitG22WignerLittleGroups.toMat7Q,
        Matrix.mul_apply] using hij
    rw [hq, bivector_lift_smul, neg_one_smul]
    rfl
  · rw [euc2BivectorLift, euc2BivectorLift,
      (is_split_oct_der_bivector_lift_bracket _ _
        (SplitG22WignerLittleGroups.euc2_are_derivations 1)
        (SplitG22WignerLittleGroups.euc2_are_derivations 2)).2]
    have h := SplitG22WignerLittleGroups.euc2_brackets.2.2
    have hq : matComm7 (SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.euc2Gen 1))
        (SplitG22WignerLittleGroups.toMat7Q (SplitG22WignerLittleGroups.euc2Gen 2)) = 0 := by
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℤ => (M i j : ℚ)) h
      simpa [matComm7, SplitG22WignerLittleGroups.matComm, SplitG22WignerLittleGroups.toMat7Q,
        Matrix.mul_apply] using hij
    rw [hq, bivector_lift_zero]

private theorem mixed_grade_triple_brackets_z :
    SplitOctonionHypercomplexBridge.opI * SplitOctonionHypercomplexBridge.opJ -
        SplitOctonionHypercomplexBridge.opJ * SplitOctonionHypercomplexBridge.opI =
      (2 : ℤ) • SplitOctonionHypercomplexBridge.opK ∧
    SplitOctonionHypercomplexBridge.opJ * SplitOctonionHypercomplexBridge.opK -
        SplitOctonionHypercomplexBridge.opK * SplitOctonionHypercomplexBridge.opJ =
      (-2 : ℤ) • SplitOctonionHypercomplexBridge.opI ∧
    SplitOctonionHypercomplexBridge.opK * SplitOctonionHypercomplexBridge.opI -
        SplitOctonionHypercomplexBridge.opI * SplitOctonionHypercomplexBridge.opK =
      (2 : ℤ) • SplitOctonionHypercomplexBridge.opJ ∧
    SplitOctonionHypercomplexBridge.opI1 * SplitOctonionHypercomplexBridge.opI2 -
        SplitOctonionHypercomplexBridge.opI2 * SplitOctonionHypercomplexBridge.opI1 =
      (2 : ℤ) • SplitOctonionHypercomplexBridge.opI3 ∧
    SplitOctonionHypercomplexBridge.opI2 * SplitOctonionHypercomplexBridge.opI3 -
        SplitOctonionHypercomplexBridge.opI3 * SplitOctonionHypercomplexBridge.opI2 =
      (2 : ℤ) • SplitOctonionHypercomplexBridge.opI1 ∧
    SplitOctonionHypercomplexBridge.opI3 * SplitOctonionHypercomplexBridge.opI1 -
        SplitOctonionHypercomplexBridge.opI1 * SplitOctonionHypercomplexBridge.opI3 =
      (2 : ℤ) • SplitOctonionHypercomplexBridge.opI2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- Exact CAS-corrected mixed-grade commutator `[opK, opI] = +2 • opJ` (not `-2 • opJ`)
    and full bracket tables for `(opI, opJ, opK)` and `(opI1, opI2, opI3)`. -/
theorem mixed_grade_triple_brackets :
    matComm8 opIQ opJQ = (2 : ℚ) • opKQ ∧
    matComm8 opJQ opKQ = (-2 : ℚ) • opIQ ∧
    matComm8 opKQ opIQ = (2 : ℚ) • opJQ ∧
    matComm8 opI1Q opI2Q = (2 : ℚ) • opI3Q ∧
    matComm8 opI2Q opI3Q = (2 : ℚ) • opI1Q ∧
    matComm8 opI3Q opI1Q = (2 : ℚ) • opI2Q := by
  have hz := mixed_grade_triple_brackets_z
  have hK : opKQ = SplitOctonionHypercomplexBridge.opK.map (Int.cast : ℤ → ℚ) := by
    simp [opKQ, opIQ, opJQ, leftMulMatQ, mat_map_int_cast_mul, SplitOctonionHypercomplexBridge.opK,
      SplitOctonionHypercomplexBridge.opI, SplitOctonionHypercomplexBridge.opJ]
  have hI3 : opI3Q = SplitOctonionHypercomplexBridge.opI3.map (Int.cast : ℤ → ℚ) := by
    simp [opI3Q, opI1Q, opI2Q, leftMulMatQ, mat_map_int_cast_mul,
      SplitOctonionHypercomplexBridge.opI3, SplitOctonionHypercomplexBridge.opI1,
      SplitOctonionHypercomplexBridge.opI2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext r c
    have hrc := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ => (M r c : ℚ)) hz.1
    simpa [matComm8, opIQ, opJQ, hK, leftMulMatQ, SplitOctonionHypercomplexBridge.opI,
      SplitOctonionHypercomplexBridge.opJ, mat_map_int_cast_mul, Matrix.mul_apply] using hrc
  · ext r c
    have hrc := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ => (M r c : ℚ)) hz.2.1
    simpa [matComm8, opIQ, opJQ, hK, leftMulMatQ, SplitOctonionHypercomplexBridge.opI,
      SplitOctonionHypercomplexBridge.opJ, mat_map_int_cast_mul, Matrix.mul_apply] using hrc
  · ext r c
    have hrc := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ => (M r c : ℚ)) hz.2.2.1
    simpa [matComm8, opIQ, opJQ, hK, leftMulMatQ, SplitOctonionHypercomplexBridge.opI,
      SplitOctonionHypercomplexBridge.opJ, mat_map_int_cast_mul, Matrix.mul_apply] using hrc
  · ext r c
    have hrc := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ => (M r c : ℚ)) hz.2.2.2.1
    simpa [matComm8, opI1Q, opI2Q, hI3, leftMulMatQ, SplitOctonionHypercomplexBridge.opI1,
      SplitOctonionHypercomplexBridge.opI2, mat_map_int_cast_mul, Matrix.mul_apply] using hrc
  · ext r c
    have hrc := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ => (M r c : ℚ)) hz.2.2.2.2.1
    simpa [matComm8, opI1Q, opI2Q, hI3, leftMulMatQ, SplitOctonionHypercomplexBridge.opI1,
      SplitOctonionHypercomplexBridge.opI2, mat_map_int_cast_mul, Matrix.mul_apply] using hrc
  · ext r c
    have hrc := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ => (M r c : ℚ)) hz.2.2.2.2.2
    simpa [matComm8, opI1Q, opI2Q, hI3, leftMulMatQ, SplitOctonionHypercomplexBridge.opI1,
      SplitOctonionHypercomplexBridge.opI2, mat_map_int_cast_mul, Matrix.mul_apply] using hrc

/-- Grade-2 bivector identification for `opKQ` and `opI3Q`:
    `opKQ = 2 • bivectorLift (so34PairGen 0 3)` and `opI3Q = -2 • bivectorLift (so34PairGen 0 1)`. -/
theorem grade2_identification_of_op_k_and_op_i3 :
    opKQ = (2 : ℚ) • bivectorLift (so34PairGen 0 3) ∧
    opI3Q = (-2 : ℚ) • bivectorLift (so34PairGen 0 1) := by
  have hM03 : ∀ r c : Fin 7,
      (so34PairGen 0 3 * etaCl43) r c =
        if r = 0 ∧ c = 3 then (1 : ℚ) else if r = 3 ∧ c = 0 then -1 else 0 := by
    intro r c
    fin_cases r <;> fin_cases c <;>
      simp [so34PairGen, skewPair7, etaImOct, etaCl43, Matrix.mul_apply, Fin.sum_univ_succ]
  have hM01 : ∀ r c : Fin 7,
      (so34PairGen 0 1 * etaCl43) r c =
        if r = 0 ∧ c = 1 then (-1 : ℚ) else if r = 1 ∧ c = 0 then 1 else 0 := by
    intro r c
    fin_cases r <;> fin_cases c <;>
      simp [so34PairGen, skewPair7, etaImOct, etaCl43, Matrix.mul_apply, Fin.sum_univ_succ]
  have hanti14 : leftMulMatQ 4 * leftMulMatQ 1 = -(leftMulMatQ 1 * leftMulMatQ 4) := by
    have h := left_mul_q_anticomm_eta 0 3
    have hd : etaCl43 0 3 = 0 := by rw [eta_cl43_eq_diagonal]; exact Matrix.diagonal_apply_ne _ (by decide)
    rw [hd, mul_zero, zero_smul] at h
    exact eq_neg_of_add_eq_zero_right h
  have hanti12 : leftMulMatQ 2 * leftMulMatQ 1 = -(leftMulMatQ 1 * leftMulMatQ 2) := by
    have h := left_mul_q_anticomm_eta 0 1
    have hd : etaCl43 0 1 = 0 := by rw [eta_cl43_eq_diagonal]; exact Matrix.diagonal_apply_ne _ (by decide)
    rw [hd, mul_zero, zero_smul] at h
    exact eq_neg_of_add_eq_zero_right h
  refine ⟨?_, ?_⟩
  · rw [bivectorLift]
    simp only [hM03, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
    norm_num [Matrix.smul_mul, Matrix.mul_smul, opKQ, opIQ, opJQ, hanti14]
    rw [smul_smul]
    norm_num
    rw [← two_smul ℚ, smul_smul]
    norm_num
  · rw [bivectorLift]
    simp only [hM01, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
    norm_num [Matrix.smul_mul, Matrix.mul_smul, opI3Q, opI1Q, opI2Q, hanti12]
    rw [smul_smul]
    norm_num
    rw [← two_smul ℚ, smul_smul]
    norm_num

-- ============================================================================
-- Section 5: Operator Associativity vs Composition Defect & Indefinite Symmetries
-- ============================================================================

/-- Left-multiplication operator composition in `Mat_8(ℚ)` is strictly associative. -/
theorem left_mul_op_assoc (i j k : Fin 7) :
    (leftMulMatQ i.succ * leftMulMatQ j.succ) * leftMulMatQ k.succ =
      leftMulMatQ i.succ * (leftMulMatQ j.succ * leftMulMatQ k.succ) :=
  Matrix.mul_assoc _ _ _

/-- Any ring element commutes with itself (`[A, A] = 0`). -/
theorem commutator_self_eq_zero {R : Type*} [Ring R] (A : R) :
    A * A - A * A = 0 :=
  sub_self (A * A)

/-- Explicit separation: `[L₁, L₁] = 0 ≠ L₂`. -/
theorem left_mul_self_comm_ne_e2 :
    leftMulMatQ 1 * leftMulMatQ 1 - leftMulMatQ 1 * leftMulMatQ 1 ≠ leftMulMatQ 2 := by
  intro h
  rw [commutator_self_eq_zero] at h
  have h20 := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℚ => M 2 0) h
  simp only [leftMulMatQ, Matrix.zero_apply, Matrix.map_apply] at h20
  have h20z : (0 : ℤ) = SplitOctonionHypercomplexBridge.leftMulMat 2 2 0 :=
    Int.cast_injective h20
  revert h20z
  decide

/-- For any three distinct imaginary indices `i, j, k : Fin 7`, the nested Clifford
    commutator `[[L_i, L_j], L_k]` vanishes identically. -/
theorem clifford_nested_comm_distinct_zero (i j k : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    matComm8 (matComm8 (leftMulMatQ i.succ) (leftMulMatQ j.succ)) (leftMulMatQ k.succ) = 0 := by
  have heta_ij : etaCl43 i j = 0 := by
    rw [eta_cl43_eq_diagonal, Matrix.diagonal_apply_ne _ hij]
  have heta_jk : etaCl43 j k = 0 := by
    rw [eta_cl43_eq_diagonal, Matrix.diagonal_apply_ne _ hjk]
  have heta_ik : etaCl43 i k = 0 := by
    rw [eta_cl43_eq_diagonal, Matrix.diagonal_apply_ne _ hik]
  have hij_anti :
      leftMulMatQ i.succ * leftMulMatQ j.succ + leftMulMatQ j.succ * leftMulMatQ i.succ = 0 := by
    simpa [heta_ij] using left_mul_q_anticomm_eta i j
  have hji : leftMulMatQ j.succ * leftMulMatQ i.succ = -(leftMulMatQ i.succ * leftMulMatQ j.succ) :=
    eq_neg_of_add_eq_zero_right hij_anti
  have hcomm_ij :
      matComm8 (leftMulMatQ i.succ) (leftMulMatQ j.succ) =
        (2 : ℚ) • (leftMulMatQ i.succ * leftMulMatQ j.succ) := by
    rw [matComm8, hji, sub_neg_eq_add, ← two_smul ℚ]
  rw [hcomm_ij, matComm8, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
  have hpair :
      matComm8 (leftMulMatQ i.succ * leftMulMatQ j.succ) (leftMulMatQ k.succ) = 0 := by
    rw [comm_left_mul_pair_single i j k, heta_jk, heta_ik]
    simp
  rw [matComm8] at hpair
  rw [hpair, smul_zero]

/-- Split-octonion associator `[x, y, z] = (x * y) * z - x * (y * z)` over `ℤ`. -/
def splitOctAssociator (x y z : Fin 8 → ℤ) : Fin 8 → ℤ := fun m =>
  SplitOctonionHypercomplexBridge.splitOctMul
      (SplitOctonionHypercomplexBridge.splitOctMul x y) z m -
    SplitOctonionHypercomplexBridge.splitOctMul x
      (SplitOctonionHypercomplexBridge.splitOctMul y z) m

/-- Left-multiplication operator `L_v = ∑ m, v m • L_{e_m}` for arbitrary `v : Fin 8 → ℤ`. -/
def leftMulOfVec (v : Fin 8 → ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  ∑ m : Fin 8, v m • SplitOctonionHypercomplexBridge.leftMulMat m

theorem left_mul_mul_vec (i : Fin 8) (x : Fin 8 → ℤ) :
    SplitOctonionHypercomplexBridge.leftMulMat i *ᵥ x =
      SplitOctonionHypercomplexBridge.splitOctMul
        (SplitOctonionHypercomplexBridge.octBasis i) x := by
  ext m
  fin_cases i <;> fin_cases m <;>
    simp [Matrix.mulVec, dotProduct,
      SplitOctonionHypercomplexBridge.leftMulMat, SplitOctonionHypercomplexBridge.octBasis,
      SplitOctonionHypercomplexBridge.splitOctMul, SplitOctonionHypercomplexBridge.quatMul]

theorem left_mul_of_vec_mul_vec (v x : Fin 8 → ℤ) :
    leftMulOfVec v *ᵥ x = SplitOctonionHypercomplexBridge.splitOctMul v x := by
  ext m
  calc
    (leftMulOfVec v *ᵥ x) m
      = ∑ i : Fin 8, v i * (SplitOctonionHypercomplexBridge.leftMulMat i *ᵥ x) m := by
          rw [leftMulOfVec, Matrix.sum_mulVec, Finset.sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    _ = ∑ i : Fin 8, v i * SplitOctonionHypercomplexBridge.splitOctMul
          (SplitOctonionHypercomplexBridge.octBasis i) x m := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [left_mul_mul_vec]
    _ = SplitOctonionHypercomplexBridge.splitOctMul v x m := by
          fin_cases m <;>
            · simp [Fin.sum_univ_eight, SplitOctonionHypercomplexBridge.octBasis,
                SplitOctonionHypercomplexBridge.splitOctMul,
                SplitOctonionHypercomplexBridge.quatMul]
              ring

/-- Exact composition defect identity:
    `(L_{e_i} L_{e_j} - L_{e_i * e_j}) x = -[e_i, e_j, x]`. -/
theorem left_mul_comp_defect_eq_associator (i j : Fin 7) (x : Fin 8 → ℤ) :
    ((SplitOctonionHypercomplexBridge.leftMulMat i.succ *
        SplitOctonionHypercomplexBridge.leftMulMat j.succ) -
      leftMulOfVec (SplitOctonionHypercomplexBridge.splitOctMul
        (SplitOctonionHypercomplexBridge.octBasis i.succ)
        (SplitOctonionHypercomplexBridge.octBasis j.succ))) *ᵥ x =
      fun m => -splitOctAssociator
        (SplitOctonionHypercomplexBridge.octBasis i.succ)
        (SplitOctonionHypercomplexBridge.octBasis j.succ) x m := by
  ext m
  simp only [Matrix.sub_mulVec, Pi.sub_apply, ← Matrix.mulVec_mulVec, left_mul_mul_vec,
    left_mul_of_vec_mul_vec, splitOctAssociator]
  ring

/-- Nonzero composition defect witness on `(e₁, e₅, e₆)`. -/
theorem left_mul_comp_defect_witness :
    ((SplitOctonionHypercomplexBridge.leftMulMat 1 *
        SplitOctonionHypercomplexBridge.leftMulMat 5) -
      leftMulOfVec (SplitOctonionHypercomplexBridge.splitOctMul
        (SplitOctonionHypercomplexBridge.octBasis 1)
        (SplitOctonionHypercomplexBridge.octBasis 5))) *ᵥ
        SplitOctonionHypercomplexBridge.octBasis 6 ≠ 0 := by
  rw [show (1 : Fin 8) = (0 : Fin 7).succ from rfl,
    show (5 : Fin 8) = (4 : Fin 7).succ from rfl,
    left_mul_comp_defect_eq_associator 0 4 (SplitOctonionHypercomplexBridge.octBasis 6)]
  intro h
  have h2 := congrFun h 2
  revert h2
  decide

/-- `gammaH = -L₁ L₂ L₃ = eta44 ≠ ±1` and `gammaHPrime = L₁ L₄ L₅ ≠ ±1`,
    explicitly witnessed via triple non-associative composition defect on `e₄` and `e₆`. -/
theorem gamma_h_and_gamma_h_prime_defect :
    SplitOctonionHypercomplexBridge.gammaH ≠ 1 ∧
    SplitOctonionHypercomplexBridge.gammaH ≠ -1 ∧
    SplitOctonionHypercomplexBridge.gammaHPrime ≠ 1 ∧
    SplitOctonionHypercomplexBridge.gammaHPrime ≠ -1 ∧
    SplitOctonionHypercomplexBridge.gammaH *ᵥ SplitOctonionHypercomplexBridge.octBasis 4 ≠
      -(leftMulOfVec (SplitOctonionHypercomplexBridge.splitOctMul
        (SplitOctonionHypercomplexBridge.splitOctMul
          (SplitOctonionHypercomplexBridge.octBasis 1)
          (SplitOctonionHypercomplexBridge.octBasis 2))
        (SplitOctonionHypercomplexBridge.octBasis 3)) *ᵥ
        SplitOctonionHypercomplexBridge.octBasis 4) ∧
    SplitOctonionHypercomplexBridge.gammaHPrime *ᵥ SplitOctonionHypercomplexBridge.octBasis 6 ≠
      leftMulOfVec (SplitOctonionHypercomplexBridge.splitOctMul
        (SplitOctonionHypercomplexBridge.splitOctMul
          (SplitOctonionHypercomplexBridge.octBasis 1)
          (SplitOctonionHypercomplexBridge.octBasis 4))
        (SplitOctonionHypercomplexBridge.octBasis 5)) *ᵥ
        SplitOctonionHypercomplexBridge.octBasis 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h44 := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ => M 4 4) h
    revert h44; decide
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ => M 0 0) h
    revert h00; decide
  · intro h
    have h22 := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ => M 2 2) h
    revert h22; decide
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ => M 0 0) h
    revert h00; decide
  · intro h
    have h4 := congrFun h 4
    revert h4; decide
  · intro h
    have h6 := congrFun h 6
    revert h6; decide

private theorem op_k_involution_and_skew_eta44_z :
    SplitOctonionHypercomplexBridge.opK * SplitOctonionHypercomplexBridge.opK = 1 ∧
    SplitOctonionHypercomplexBridge.opKᵀ = SplitOctonionHypercomplexBridge.opK ∧
    Matrix.trace SplitOctonionHypercomplexBridge.opK = 0 ∧
    SplitOctonionHypercomplexBridge.opKᵀ * SplitOctonionHypercomplexBridge.eta44 *
        SplitOctonionHypercomplexBridge.opK =
      -SplitOctonionHypercomplexBridge.eta44 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

/-- `opKQ` is a symmetric `(4,4)` involution anticonjugating `eta44Q` (`opKQᵀ * eta44Q * opKQ = -eta44Q`). -/
theorem op_k_involution_and_skew_eta44 :
    opKQ * opKQ = 1 ∧
    opKQᵀ = opKQ ∧
    Matrix.trace opKQ = 0 ∧
    opKQᵀ * eta44Q * opKQ = -eta44Q := by
  have hz := op_k_involution_and_skew_eta44_z
  have hK : opKQ = SplitOctonionHypercomplexBridge.opK.map (Int.cast : ℤ → ℚ) := by
    simp [opKQ, opIQ, opJQ, leftMulMatQ, mat_map_int_cast_mul, SplitOctonionHypercomplexBridge.opK,
      SplitOctonionHypercomplexBridge.opI, SplitOctonionHypercomplexBridge.opJ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hK, mat_map_int_cast_mul, hz.1]
    ext r c
    simp [Matrix.one_apply]
  · rw [hK, mat_map_int_cast_transpose, hz.2.1]
  · rw [hK, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.map_apply]
    have htr : ∑ i : Fin 8, (SplitOctonionHypercomplexBridge.opK i i : ℚ) =
        ((Matrix.trace SplitOctonionHypercomplexBridge.opK : ℤ) : ℚ) := by
      simp [Matrix.trace]
    rw [htr, hz.2.2.1, Int.cast_zero]
  · rw [hK, eta44Q, mat_map_int_cast_transpose, mat_map_int_cast_mul, mat_map_int_cast_mul,
      hz.2.2.2]
    ext r c; simp

private theorem eta44_conj_left_mul_transpose_z (i : Fin 7) :
    SplitOctonionHypercomplexBridge.eta44 *
        (SplitOctonionHypercomplexBridge.leftMulMat i.succ)ᵀ *
        SplitOctonionHypercomplexBridge.eta44 =
      -SplitOctonionHypercomplexBridge.leftMulMat i.succ := by
  revert i; decide

/-- `eta44Q` conjugates every `L_iᵀ` uniformly to `-L_i` for all `i : Fin 7`. -/
theorem eta44_conj_left_mul_transpose (i : Fin 7) :
    eta44Q * (leftMulMatQ i.succ)ᵀ * eta44Q = -leftMulMatQ i.succ := by
  have hz := eta44_conj_left_mul_transpose_z i
  rw [eta44Q, leftMulMatQ, mat_map_int_cast_transpose, mat_map_int_cast_mul,
    mat_map_int_cast_mul, hz]
  ext r c; simp

private theorem op_k_conj_left_mul_transpose_z (i : Fin 7) :
    SplitOctonionHypercomplexBridge.opK *
        (SplitOctonionHypercomplexBridge.leftMulMat i.succ)ᵀ *
        SplitOctonionHypercomplexBridge.opK =
      if i.val = 0 ∨ 4 ≤ i.val then SplitOctonionHypercomplexBridge.leftMulMat i.succ
      else -SplitOctonionHypercomplexBridge.leftMulMat i.succ := by
  revert i; decide

/-- `opKQ` conjugates `L_iᵀ` non-uniformly: `+L_i` for `i ∈ {0,4,5,6}` (`e₁,e₅,e₆,e₇`)
    and `-L_i` for `i ∈ {1,2,3}` (`e₂,e₃,e₄`). -/
theorem op_k_conj_left_mul_transpose (i : Fin 7) :
    opKQ * (leftMulMatQ i.succ)ᵀ * opKQ =
      if i.val = 0 ∨ 4 ≤ i.val then leftMulMatQ i.succ else -leftMulMatQ i.succ := by
  have hz := op_k_conj_left_mul_transpose_z i
  have hK : opKQ = SplitOctonionHypercomplexBridge.opK.map (Int.cast : ℤ → ℚ) := by
    simp [opKQ, opIQ, opJQ, leftMulMatQ, mat_map_int_cast_mul, SplitOctonionHypercomplexBridge.opK,
      SplitOctonionHypercomplexBridge.opI, SplitOctonionHypercomplexBridge.opJ]
  rw [hK, leftMulMatQ, mat_map_int_cast_transpose, mat_map_int_cast_mul, mat_map_int_cast_mul, hz]
  split_ifs <;> ext r c <;> simp

theorem op_k_ne_eta44_and_conj_differs :
    opKQ ≠ eta44Q ∧
    opKQ * (leftMulMatQ 1)ᵀ * opKQ ≠ eta44Q * (leftMulMatQ 1)ᵀ * eta44Q := by
  have hK : opKQ = SplitOctonionHypercomplexBridge.opK.map (Int.cast : ℤ → ℚ) := by
    simp [opKQ, opIQ, opJQ, leftMulMatQ, mat_map_int_cast_mul, SplitOctonionHypercomplexBridge.opK,
      SplitOctonionHypercomplexBridge.opI, SplitOctonionHypercomplexBridge.opJ]
  have hz1 : SplitOctonionHypercomplexBridge.opK 0 0 ≠
      SplitOctonionHypercomplexBridge.eta44 0 0 := by decide
  have hz2 :
      (SplitOctonionHypercomplexBridge.opK *
          (SplitOctonionHypercomplexBridge.leftMulMat 1)ᵀ *
          SplitOctonionHypercomplexBridge.opK) 0 1 ≠
        (SplitOctonionHypercomplexBridge.eta44 *
          (SplitOctonionHypercomplexBridge.leftMulMat 1)ᵀ *
          SplitOctonionHypercomplexBridge.eta44) 0 1 := by decide
  refine ⟨?_, ?_⟩
  · intro h
    have h00 : (SplitOctonionHypercomplexBridge.opK 0 0 : ℚ) =
        (SplitOctonionHypercomplexBridge.eta44 0 0 : ℚ) := by
      simpa [hK, eta44Q] using congrArg (fun M : Matrix (Fin 8) (Fin 8) ℚ => M 0 0) h
    exact hz1 (Int.cast_injective h00)
  · intro h
    have h01 : ((SplitOctonionHypercomplexBridge.opK *
            (SplitOctonionHypercomplexBridge.leftMulMat 1)ᵀ *
            SplitOctonionHypercomplexBridge.opK) 0 1 : ℚ) =
        ((SplitOctonionHypercomplexBridge.eta44 *
            (SplitOctonionHypercomplexBridge.leftMulMat 1)ᵀ *
            SplitOctonionHypercomplexBridge.eta44) 0 1 : ℚ) := by
      simpa [hK, eta44Q, leftMulMatQ, mat_map_int_cast_transpose, mat_map_int_cast_mul] using
        congrArg (fun M : Matrix (Fin 8) (Fin 8) ℚ => M 0 1) h
    exact hz2 (Int.cast_injective h01)

-- ============================================================================
-- Section 6: Interleaved Split-Clifford Generators & Sheet Involution vs Parity
-- ============================================================================

/-- Integer realization of 2-mode interleaved `Cl(2,2)` generators in `Mat_4(ℤ)`. -/
def interleavedGenZ : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ
  | ⟨0, _⟩ => !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
  | ⟨1, _⟩ => !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]
  | ⟨2, _⟩ => !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0]
  | ⟨3, _⟩ => !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

/-- Interleaved diagonal metric `η = diag(+1, -1, +1, -1)`. -/
def interleavedMetric : Fin 4 → ℚ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => -1

/-- Explicit 2-mode interleaved `Cl(2,2)` generators in `Mat_4(ℚ)`:
    `e₀ = σₓ ⊗ I₂`, `e₁ = ε ⊗ I₂`, `e₂ = σ_z ⊗ σₓ`, `e₃ = σ_z ⊗ ε`. -/
def interleavedGen (a : Fin 4) : Matrix (Fin 4) (Fin 4) ℚ :=
  (interleavedGenZ a).map (Int.cast : ℤ → ℚ)

/-- Explicit T16 non-commutativity witness on `Matrix (Fin 4) (Fin 4) ℤ`. -/
theorem mat4_z_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℤ, A * B ≠ B * A := by
  refine ⟨interleavedGenZ 0, interleavedGenZ 1, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ => M 0 0) h
  revert h00
  decide

/-- Explicit T16 non-commutativity witness on `Matrix (Fin 4) (Fin 4) ℚ`. -/
theorem mat4_q_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℚ, A * B ≠ B * A := by
  refine ⟨interleavedGen 0, interleavedGen 1, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 0 0) h
  simp only [interleavedGen, mat_map_int_cast_mul, Matrix.map_apply] at h00
  have h00z := Int.cast_injective h00
  revert h00z
  decide

private theorem interleaved_gen_z_transpose_even (r : Fin 2) :
    (interleavedGenZ ⟨2 * r.val, by omega⟩)ᵀ = interleavedGenZ ⟨2 * r.val, by omega⟩ := by
  revert r; decide

private theorem interleaved_gen_z_transpose_odd (r : Fin 2) :
    (interleavedGenZ ⟨2 * r.val + 1, by omega⟩)ᵀ = -interleavedGenZ ⟨2 * r.val + 1, by omega⟩ := by
  revert r; decide

theorem interleaved_gen_transpose_even (r : Fin 2) :
    (interleavedGen ⟨2 * r.val, by omega⟩)ᵀ = interleavedGen ⟨2 * r.val, by omega⟩ := by
  rw [interleavedGen, mat_map_int_cast_transpose, interleaved_gen_z_transpose_even r]

theorem interleaved_gen_transpose_odd (r : Fin 2) :
    (interleavedGen ⟨2 * r.val + 1, by omega⟩)ᵀ = -interleavedGen ⟨2 * r.val + 1, by omega⟩ := by
  rw [interleavedGen, mat_map_int_cast_transpose, interleaved_gen_z_transpose_odd r]
  ext i j; simp

private theorem interleaved_gen_z_anticomm (a b : Fin 4) :
    interleavedGenZ a * interleavedGenZ b + interleavedGenZ b * interleavedGenZ a =
      (if a = b then (if a.val % 2 = 0 then (2 : ℤ) else -2) else 0) •
        (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  revert a b; decide

theorem interleaved_gen_anticomm (a b : Fin 4) :
    interleavedGen a * interleavedGen b + interleavedGen b * interleavedGen a =
      (if a = b then 2 * interleavedMetric a else 0) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
  have hz := interleaved_gen_z_anticomm a b
  have hq :
      interleavedGen a * interleavedGen b + interleavedGen b * interleavedGen a =
        ((if a = b then (if a.val % 2 = 0 then (2 : ℤ) else -2) else 0 : ℤ) : ℚ) •
          (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ => (M i j : ℚ)) hz
    simpa [interleavedGen, mat_map_int_cast_mul, Matrix.mul_apply, Matrix.one_apply] using hij
  rw [hq]
  fin_cases a <;> fin_cases b <;>
    · ext i j
      by_cases hij : i = j <;> simp [interleavedMetric, hij]

/-- Lower isotropic sheet generator `α_r = (1/2) • (e_{2r} + e_{2r+1})`. -/
def lowerSheetGen (r : Fin 2) : Matrix (Fin 4) (Fin 4) ℚ :=
  (1 / 2 : ℚ) • (interleavedGen ⟨2 * r.val, by omega⟩ + interleavedGen ⟨2 * r.val + 1, by omega⟩)

/-- Upper isotropic sheet generator `α_r^T = (1/2) • (e_{2r} - e_{2r+1})`. -/
def upperSheetGen (r : Fin 2) : Matrix (Fin 4) (Fin 4) ℚ :=
  (1 / 2 : ℚ) • (interleavedGen ⟨2 * r.val, by omega⟩ - interleavedGen ⟨2 * r.val + 1, by omega⟩)

theorem upper_sheet_eq_lower_transpose (r : Fin 2) :
    upperSheetGen r = (lowerSheetGen r)ᵀ := by
  rw [lowerSheetGen, upperSheetGen, Matrix.transpose_smul, Matrix.transpose_add,
    interleaved_gen_transpose_even r, interleaved_gen_transpose_odd r, sub_eq_add_neg]

/-- Exact anticommutator relations for `(lowerSheetGen, upperSheetGen)`. -/
theorem sheet_anticomm_relations (r s : Fin 2) :
    lowerSheetGen r * lowerSheetGen s + lowerSheetGen s * lowerSheetGen r = 0 ∧
    upperSheetGen r * upperSheetGen s + upperSheetGen s * upperSheetGen r = 0 ∧
    lowerSheetGen r * upperSheetGen s + upperSheetGen s * lowerSheetGen r =
      (if r = s then (1 : ℚ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
  refine ⟨?_, ?_, ?_⟩ <;> fin_cases r <;> fin_cases s <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [lowerSheetGen, upperSheetGen, interleavedGen, interleavedGenZ, Matrix.mul_apply,
          Fin.sum_univ_four] <;> norm_num

/-- Grading count operator `N = ∑ r, upperSheetGen r * lowerSheetGen r`. -/
def gradingCountOp : Matrix (Fin 4) (Fin 4) ℚ :=
  ∑ r : Fin 2, upperSheetGen r * lowerSheetGen r

/-- Parity involution `P = (1 - 2 u₀ l₀) * (1 - 2 u₁ l₁)`. -/
def parityInvolutionOp : Matrix (Fin 4) (Fin 4) ℚ :=
  ((1 : Matrix (Fin 4) (Fin 4) ℚ) - (2 : ℚ) • (upperSheetGen 0 * lowerSheetGen 0)) *
    ((1 : Matrix (Fin 4) (Fin 4) ℚ) - (2 : ℚ) • (upperSheetGen 1 * lowerSheetGen 1))

theorem ad_grading_count_upper (r : Fin 2) :
    adMat4 gradingCountOp (upperSheetGen r) = upperSheetGen r := by
  fin_cases r <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [adMat4, gradingCountOp, upperSheetGen, lowerSheetGen, interleavedGen, interleavedGenZ,
          Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four] <;> norm_num

theorem ad_grading_count_lower (r : Fin 2) :
    adMat4 gradingCountOp (lowerSheetGen r) = -lowerSheetGen r := by
  fin_cases r <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [adMat4, gradingCountOp, upperSheetGen, lowerSheetGen, interleavedGen, interleavedGenZ,
          Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four] <;> norm_num

theorem ad_grading_count_sq_on_span (c d : Fin 2 → ℚ) :
    adMat4 gradingCountOp
        (adMat4 gradingCountOp
          ((∑ r : Fin 2, c r • upperSheetGen r) + (∑ r : Fin 2, d r • lowerSheetGen r))) =
      (∑ r : Fin 2, c r • upperSheetGen r) + (∑ r : Fin 2, d r • lowerSheetGen r) := by
  have hlin : ∀ X Y : Matrix (Fin 4) (Fin 4) ℚ,
      adMat4 gradingCountOp (X + Y) = adMat4 gradingCountOp X + adMat4 gradingCountOp Y := by
    intro X Y
    simp only [adMat4, Matrix.mul_add, Matrix.add_mul]
    abel
  have hsmul : ∀ (a : ℚ) (X : Matrix (Fin 4) (Fin 4) ℚ),
      adMat4 gradingCountOp (a • X) = a • adMat4 gradingCountOp X := by
    intro a X
    simp only [adMat4, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  have hneg : ∀ X : Matrix (Fin 4) (Fin 4) ℚ,
      adMat4 gradingCountOp (-X) = -adMat4 gradingCountOp X := by
    intro X
    simp only [adMat4, Matrix.mul_neg, Matrix.neg_mul]
    abel
  simp only [hlin, Fin.sum_univ_two, hsmul, ad_grading_count_upper, ad_grading_count_lower,
    hneg, smul_neg, neg_neg]

theorem parity_involution_sq :
    parityInvolutionOp * parityInvolutionOp = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [parityInvolutionOp, upperSheetGen, lowerSheetGen, interleavedGen, interleavedGenZ,
      Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem parity_involution_conj_lower (r : Fin 2) :
    parityInvolutionOp * lowerSheetGen r * parityInvolutionOp = -lowerSheetGen r := by
  fin_cases r <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [parityInvolutionOp, upperSheetGen, lowerSheetGen, interleavedGen, interleavedGenZ,
          Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem parity_involution_conj_upper (r : Fin 2) :
    parityInvolutionOp * upperSheetGen r * parityInvolutionOp = -upperSheetGen r := by
  fin_cases r <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [parityInvolutionOp, upperSheetGen, lowerSheetGen, interleavedGen, interleavedGenZ,
          Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- `adMat4 gradingCountOp` distinguishes the two sheets (`+1` on `upperSheetGen`, `-1` on `lowerSheetGen`),
    whereas `parityInvolutionOp` negates both sheets equally. -/
theorem parity_involution_ne_ad_grading_count :
    ∃ r : Fin 2,
      adMat4 gradingCountOp (upperSheetGen r) ≠
        parityInvolutionOp * upperSheetGen r * parityInvolutionOp := by
  refine ⟨0, ?_⟩
  rw [ad_grading_count_upper, parity_involution_conj_upper]
  intro h
  have h02 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 0 2) h
  simp [upperSheetGen, interleavedGen, interleavedGenZ] at h02
  norm_num at h02

#print axioms mat8_q_noncomm
#print axioms mat7_z_noncomm
#print axioms mat7_q_noncomm
#print axioms mat4_z_noncomm
#print axioms mat4_q_noncomm
#print axioms left_mul_q_anticomm_eta
#print axioms bivector_lift_comm_left_mul
#print axioms bivector_lift_lie_bracket
#print axioms so34_bivector_lift_subalgebra
#print axioms so34_basis_linear_independent_q
#print axioms so34_skew_eq_sum_basis
#print axioms is_split_oct_der_so34_skew
#print axioms g22_der_basis_are_derivations
#print axioms g22_der_basis_linear_independent_q
#print axioms g22_der_basis_bivector_lift_bracket
#print axioms so3_bivector_lift_brackets
#print axioms so21_bivector_lift_brackets
#print axioms euc2_bivector_lift_brackets
#print axioms mixed_grade_triple_brackets
#print axioms grade2_identification_of_op_k_and_op_i3
#print axioms left_mul_op_assoc
#print axioms commutator_self_eq_zero
#print axioms left_mul_self_comm_ne_e2
#print axioms clifford_nested_comm_distinct_zero
#print axioms left_mul_comp_defect_eq_associator
#print axioms left_mul_comp_defect_witness
#print axioms gamma_h_and_gamma_h_prime_defect
#print axioms op_k_involution_and_skew_eta44
#print axioms eta44_conj_left_mul_transpose
#print axioms op_k_conj_left_mul_transpose
#print axioms op_k_ne_eta44_and_conj_differs
#print axioms interleaved_gen_anticomm
#print axioms sheet_anticomm_relations
#print axioms ad_grading_count_sq_on_span
#print axioms parity_involution_conj_lower
#print axioms parity_involution_conj_upper
#print axioms parity_involution_ne_ad_grading_count

end InfoGeometry.PureMath.ParaKahlerCliffordQuadraticLift

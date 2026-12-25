/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases

set_option autoImplicit false

/-!
# Explicit `32 × 32` `Cl(5,5)` `3 + 2` Split, Six Even Sectors, and Cartan Pure-Spinor Quadrics

Self-contained, zero-wrapper formalization in `InfoGeometry.PureMath` over `ℚ`:
1. Five-fold Kronecker product `kron5` on `M32Q` with exact multiplication and trace factorization.
2. Explicit `32 × 32` `Cl(5,5)` generators `γ0..γ9`, chirality involution `gammaVol`,
   5 Witt CAR pairs `(aDag k, aAnn k)`, idempotent commuting projectors `numOp k`,
   and the `25`-scaled odd conjugation `glideOp * pPlus * glideInv = 25 • pMinus`.
3. Explicit `3 + 2` decomposition of `pPlus = (1/2) • (1 + gammaVol)` into six mutually
   orthogonal idempotent projectors (`sector00`, `sector20`, `sector11`, `sector02`,
   `sector31`, `sector22`) with exact traces `1, 3, 6, 1, 2, 3`, exact diagonal weights
   for `hyperOp = -(1/3) • (n₀+n₁+n₂) + (1/2) • (n₃+n₄)`, and vanishing of the linear,
   cubic, weak-weighted, and color-weighted trace sums on `pPlus`.
4. All 10 quadratic Cartan pure-spinor equations (5 Pfaffian + 5 incidence) on the
   exponential coordinates `ψ_B = (s0, b_{ij}, pfaff4_k / s0)`, plus the `n = 4` (1 quadric)
   and `n = 3` (0 quadrics) restrictions.
-/

namespace InfoGeometry.PureMath.Clifford55Split32PureSpinor

open scoped Matrix

/-! ### 1. Kronecker Product Algebra & Non-Commutativity Witnesses -/

def kronProd {α β γ δ : Type*} (A : Matrix α β ℚ) (B : Matrix γ δ ℚ) :
    Matrix (α × γ) (β × δ) ℚ :=
  Matrix.of fun (i, k) (j, l) => A i j * B k l

local infixr:100 " ⊗ₖ " => kronProd

lemma kronProd_mul {α γ : Type*} [Fintype α] [Fintype γ]
    (A1 A2 : Matrix α α ℚ) (B1 B2 : Matrix γ γ ℚ) :
    (A1 ⊗ₖ B1) * (A2 ⊗ₖ B2) = (A1 * A2) ⊗ₖ (B1 * B2) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [kronProd, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => by ring

lemma kronProd_trace {α γ : Type*} [Fintype α] [Fintype γ]
    (A : Matrix α α ℚ) (B : Matrix γ γ ℚ) :
    (A ⊗ₖ B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, kronProd, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]

lemma one_kronProd_one {α γ : Type*} [DecidableEq α] [DecidableEq γ] :
    ((1 : Matrix α α ℚ) ⊗ₖ (1 : Matrix γ γ ℚ)) = (1 : Matrix (α × γ) (α × γ) ℚ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h1 : i = j <;> by_cases h2 : k = l <;>
    simp [kronProd, Matrix.one_apply, h1, h2]

@[simp] lemma neg_kronProd {α β γ δ : Type*} (A : Matrix α β ℚ) (B : Matrix γ δ ℚ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by ext ⟨i, k⟩ ⟨j, l⟩; simp [kronProd]

@[simp] lemma kronProd_neg {α β γ δ : Type*} (A : Matrix α β ℚ) (B : Matrix γ δ ℚ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by ext ⟨i, k⟩ ⟨j, l⟩; simp [kronProd]

lemma add_kronProd {α β γ δ : Type*} (A1 A2 : Matrix α β ℚ) (B : Matrix γ δ ℚ) :
    (A1 + A2) ⊗ₖ B = A1 ⊗ₖ B + A2 ⊗ₖ B := by ext ⟨i, k⟩ ⟨j, l⟩; simp [kronProd, add_mul]

lemma kronProd_add {α β γ δ : Type*} (A : Matrix α β ℚ) (B1 B2 : Matrix γ δ ℚ) :
    A ⊗ₖ (B1 + B2) = A ⊗ₖ B1 + A ⊗ₖ B2 := by ext ⟨i, k⟩ ⟨j, l⟩; simp [kronProd, mul_add]

lemma sub_kronProd {α β γ δ : Type*} (A1 A2 : Matrix α β ℚ) (B : Matrix γ δ ℚ) :
    (A1 - A2) ⊗ₖ B = A1 ⊗ₖ B - A2 ⊗ₖ B := by ext ⟨i, k⟩ ⟨j, l⟩; simp [kronProd, sub_mul]

lemma kronProd_sub {α β γ δ : Type*} (A : Matrix α β ℚ) (B1 B2 : Matrix γ δ ℚ) :
    A ⊗ₖ (B1 - B2) = A ⊗ₖ B1 - A ⊗ₖ B2 := by ext ⟨i, k⟩ ⟨j, l⟩; simp [kronProd, mul_sub]

abbrev M2Q := Matrix (Fin 2) (Fin 2) ℚ
abbrev M32Q :=
  Matrix (Fin 2 × (Fin 2 × (Fin 2 × (Fin 2 × Fin 2))))
         (Fin 2 × (Fin 2 × (Fin 2 × (Fin 2 × Fin 2)))) ℚ

def matI2 : M2Q := !![1, 0; 0, 1]
def matX2 : M2Q := !![0, 1; 1, 0]
def matZ2 : M2Q := !![1, 0; 0, -1]
def matJ2 : M2Q := !![0, -1; 1, 0]
def e11 : M2Q := !![1, 0; 0, 0]
def e22 : M2Q := !![0, 0; 0, 1]
def e12 : M2Q := !![0, 1; 0, 0]
def e21 : M2Q := !![0, 0; 1, 0]

theorem mat2_q_noncomm : matX2 * matZ2 ≠ matZ2 * matX2 := by
  intro h
  have h01 := congrArg (fun M : M2Q => M 0 1) h
  norm_num [matX2, matZ2, Matrix.mul_apply, Fin.sum_univ_two] at h01

def kron5 (A B C D E : M2Q) : M32Q :=
  A ⊗ₖ (B ⊗ₖ (C ⊗ₖ (D ⊗ₖ E)))

@[simp]
lemma kron5_mul (A1 B1 C1 D1 E1 A2 B2 C2 D2 E2 : M2Q) :
    kron5 A1 B1 C1 D1 E1 * kron5 A2 B2 C2 D2 E2 =
      kron5 (A1 * A2) (B1 * B2) (C1 * C2) (D1 * D2) (E1 * E2) := by
  simp only [kron5, kronProd_mul]

@[simp]
lemma kron5_trace (A B C D E : M2Q) :
    (kron5 A B C D E).trace = A.trace * (B.trace * (C.trace * (D.trace * E.trace))) := by
  simp only [kron5, kronProd_trace]

@[simp]
lemma kron5_one : kron5 matI2 matI2 matI2 matI2 matI2 = (1 : M32Q) := by
  have hI : matI2 = (1 : M2Q) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [matI2]
  rw [hI]
  simp only [kron5, one_kronProd_one]

@[simp] lemma kron5_neg1 (A B C D E : M2Q) :
    kron5 (-A) B C D E = -kron5 A B C D E := by simp [kron5]
@[simp] lemma kron5_neg2 (A B C D E : M2Q) :
    kron5 A (-B) C D E = -kron5 A B C D E := by simp [kron5]
@[simp] lemma kron5_neg3 (A B C D E : M2Q) :
    kron5 A B (-C) D E = -kron5 A B C D E := by simp [kron5]
@[simp] lemma kron5_neg4 (A B C D E : M2Q) :
    kron5 A B C (-D) E = -kron5 A B C D E := by simp [kron5]
@[simp] lemma kron5_neg5 (A B C D E : M2Q) :
    kron5 A B C D (-E) = -kron5 A B C D E := by simp [kron5]

private lemma m2_basis_rels :
    matX2 * matX2 = matI2 ∧ matZ2 * matZ2 = matI2 ∧ matJ2 * matJ2 = -matI2 ∧
    matX2 * matZ2 = -(matZ2 * matX2) ∧ matZ2 * matX2 = -(matX2 * matZ2) ∧
    e21 * e21 = 0 ∧ e12 * e12 = 0 ∧
    e21 * e12 = e22 ∧ e12 * e21 = e11 ∧
    e11 * e11 = e11 ∧ e22 * e22 = e22 ∧
    e11 * e22 = 0 ∧ e22 * e11 = 0 ∧
    matZ2 * e21 = -e21 ∧ e21 * matZ2 = e21 ∧
    matZ2 * e12 = e12 ∧ e12 * matZ2 = -e12 ∧
    matZ2 * e11 = e11 ∧ matZ2 * e22 = -e22 ∧
    e11 * matZ2 = e11 ∧ e22 * matZ2 = -e22 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [matX2, matZ2, matJ2, matI2, e11, e22, e12, e21, Matrix.mul_apply, Fin.sum_univ_two]

private lemma m2_tr_rels :
    e11.trace = 1 ∧ e22.trace = 1 ∧ matI2.trace = 2 ∧ matZ2.trace = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, e11, e22, matI2, matZ2] <;> norm_num

/-! ### 2. Explicit `32 × 32` `Cl(5,5)` Generators, Witt CAR, and `glideOp` Parity -/

def γ0 : M32Q := kron5 matX2 matI2 matI2 matI2 matI2
def γ1 : M32Q := kron5 matZ2 matX2 matI2 matI2 matI2
def γ2 : M32Q := kron5 matZ2 matZ2 matX2 matI2 matI2
def γ3 : M32Q := kron5 matZ2 matZ2 matZ2 matX2 matI2
def γ4 : M32Q := kron5 matZ2 matZ2 matZ2 matZ2 matX2
def γ5 : M32Q := kron5 matJ2 matI2 matI2 matI2 matI2
def γ6 : M32Q := kron5 matZ2 matJ2 matI2 matI2 matI2
def γ7 : M32Q := kron5 matZ2 matZ2 matJ2 matI2 matI2
def γ8 : M32Q := kron5 matZ2 matZ2 matZ2 matJ2 matI2
def γ9 : M32Q := kron5 matZ2 matZ2 matZ2 matZ2 matJ2

def gammaVol : M32Q := kron5 matZ2 matZ2 matZ2 matZ2 matZ2
def pPlus : M32Q := (1 / 2 : ℚ) • ((1 : M32Q) + gammaVol)
def pMinus : M32Q := (1 / 2 : ℚ) • ((1 : M32Q) - gammaVol)

def aDag0 : M32Q := kron5 e21 matI2 matI2 matI2 matI2
def aAnn0 : M32Q := kron5 e12 matI2 matI2 matI2 matI2
def aDag1 : M32Q := kron5 matZ2 e21 matI2 matI2 matI2
def aAnn1 : M32Q := kron5 matZ2 e12 matI2 matI2 matI2

def num0 : M32Q := kron5 e22 matI2 matI2 matI2 matI2
def num1 : M32Q := kron5 matI2 e22 matI2 matI2 matI2
def num2 : M32Q := kron5 matI2 matI2 e22 matI2 matI2
def num3 : M32Q := kron5 matI2 matI2 matI2 e22 matI2
def num4 : M32Q := kron5 matI2 matI2 matI2 matI2 e22

def r5Op : M32Q := (3 : ℚ) • (1 : M32Q) + (4 : ℚ) • (γ3 * γ4)
def r5InvOp : M32Q := (3 : ℚ) • (1 : M32Q) - (4 : ℚ) • (γ3 * γ4)
def glideOp : M32Q := γ1 * r5Op
def glideInvOp : M32Q := r5InvOp * γ1

theorem m32_q_noncomm : γ0 * γ1 ≠ γ1 * γ0 := by
  intro h
  simp only [γ0, γ1, kron5_mul] at h
  have h00 := congrArg (fun M : M32Q => M (0, (0, (0, (0, 0)))) (1, (1, (0, (0, 0))))) h
  norm_num [kron5, kronProd, matX2, matZ2, matI2, Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem witt_car_active_relations :
    aDag0 * aDag0 = 0 ∧
    aAnn0 * aAnn0 = 0 ∧
    aDag1 * aDag1 = 0 ∧
    aAnn1 * aAnn1 = 0 ∧
    aDag0 * aAnn0 + aAnn0 * aDag0 = 1 ∧
    aDag1 * aAnn1 + aAnn1 * aDag1 = 1 ∧
    aDag0 * aAnn1 + aAnn1 * aDag0 = 0 ∧
    aDag0 * aDag1 + aDag1 * aDag0 = 0 := by
  obtain ⟨_, hZZ, _, _, _, he21sq, he12sq, he21e12, he12e21, _, _, _, _, hZe21, he21Z, _, _, _, _, _, _⟩ :=
    m2_basis_rels
  have hI_sum : e22 + e11 = matI2 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [e22, e11, matI2]
  have hII : matI2 * matI2 = matI2 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [matI2, Matrix.mul_apply, Fin.sum_univ_two]
  have hIe : ∀ M : M2Q, matI2 * M = M := by
    intro M; ext i j; fin_cases i <;> fin_cases j <;> simp [matI2, Matrix.mul_apply, Fin.sum_univ_two]
  have heI : ∀ M : M2Q, M * matI2 = M := by
    intro M; ext i j; fin_cases i <;> fin_cases j <;> simp [matI2, Matrix.mul_apply, Fin.sum_univ_two]
  have hZ0 : ∀ B C D E : M2Q, kron5 (0 : M2Q) B C D E = 0 := by
    intro B C D E; ext ⟨i,_⟩ ⟨j,_⟩; simp [kron5, kronProd]
  have hZ1 : ∀ A C D E : M2Q, kron5 A (0 : M2Q) C D E = 0 := by
    intro A C D E; ext ⟨_,⟨i,_⟩⟩ ⟨_,⟨j,_⟩⟩; simp [kron5, kronProd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [aDag0, he21sq, hZ0]
  · simp [aAnn0, he12sq, hZ0]
  · simp [aDag1, he21sq, hZ1]
  · simp [aAnn1, he12sq, hZ1]
  · simp only [aDag0, aAnn0, kron5_mul, he21e12, he12e21, hII]
    dsimp only [kron5]; rw [← add_kronProd, hI_sum]; exact kron5_one
  · simp only [aDag1, aAnn1, kron5_mul, hZZ, he21e12, he12e21, hII]
    dsimp only [kron5]; rw [← kronProd_add, ← add_kronProd, hI_sum]; exact kron5_one
  · simp only [aDag0, aAnn1, kron5_mul, hIe, heI, he21Z, hZe21, kron5_neg1]
    exact add_neg_cancel _
  · simp only [aDag0, aDag1, kron5_mul, hIe, heI, he21Z, hZe21, kron5_neg1]
    exact add_neg_cancel _

theorem gammaVol_involution_and_glide_swap :
    gammaVol * gammaVol = 1 ∧
    gammaVol * γ1 = -(γ1 * gammaVol) ∧
    gammaVol * glideOp = -(glideOp * gammaVol) ∧
    glideOp * glideInvOp = (25 : ℚ) • (1 : M32Q) ∧
    glideOp * pPlus * glideInvOp = (25 : ℚ) • pMinus := by
  have h := m2_basis_rels
  have hII : matI2 * matI2 = matI2 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [matI2, Matrix.mul_apply, Fin.sum_univ_two]
  have hIe : ∀ M : M2Q, matI2 * M = M := by
    intro M; ext i j; fin_cases i <;> fin_cases j <;> simp [matI2, Matrix.mul_apply, Fin.sum_univ_two]
  have heI : ∀ M : M2Q, M * matI2 = M := by
    intro M; ext i j; fin_cases i <;> fin_cases j <;> simp [matI2, Matrix.mul_apply, Fin.sum_univ_two]
  have hXX : matX2 * matX2 = matI2 := h.1
  have hZZ : matZ2 * matZ2 = matI2 := h.2.1
  have hZX : matZ2 * matX2 = -(matX2 * matZ2) := h.2.2.2.2.1
  have hXZ : matX2 * matZ2 = -(matZ2 * matX2) := h.2.2.2.1
  have hGsq : gammaVol * gammaVol = 1 := by simp [gammaVol, hZZ]
  have hG1 : gammaVol * γ1 = -(γ1 * gammaVol) := by
    simp only [gammaVol, γ1, kron5_mul, hZZ, hZX, hIe, heI, kron5_neg2]
  have hG3 : gammaVol * γ3 = -(γ3 * gammaVol) := by
    simp only [gammaVol, γ3, kron5_mul, hZZ, hZX, hIe, heI, kron5_neg4]
  have hG4 : gammaVol * γ4 = -(γ4 * gammaVol) := by
    simp only [gammaVol, γ4, kron5_mul, hZZ, hZX, hIe, heI, kron5_neg5]
  have h13 : γ1 * γ3 = -(γ3 * γ1) := by
    simp only [γ1, γ3, kron5_mul, hZZ, hXZ, hIe, heI, kron5_neg2]
  have h14 : γ1 * γ4 = -(γ4 * γ1) := by
    simp only [γ1, γ4, kron5_mul, hZZ, hXZ, hIe, heI, kron5_neg2]
  have h34 : γ3 * γ4 = -(γ4 * γ3) := by
    simp only [γ3, γ4, kron5_mul, hZZ, hXZ, hIe, heI, kron5_neg4]
  have h11 : γ1 * γ1 = 1 := by simp [γ1, hZZ, hXX, hII]
  have h33 : γ3 * γ3 = 1 := by simp [γ3, hZZ, hXX, hII]
  have h44 : γ4 * γ4 = 1 := by simp [γ4, hZZ, hXX, hII]
  have h34_sq : (γ3 * γ4) * (γ3 * γ4) = -1 := by
    have h43 : γ4 * γ3 = -(γ3 * γ4) := by rw [h34, neg_neg]
    calc (γ3 * γ4) * (γ3 * γ4) = γ3 * (γ4 * γ3) * γ4 := by noncomm_ring
      _ = γ3 * (-(γ3 * γ4)) * γ4 := by rw [h43]
      _ = -((γ3 * γ3) * (γ4 * γ4)) := by noncomm_ring
      _ = -1 := by rw [h33, h44]; noncomm_ring
  have hr25 : r5Op * r5InvOp = (25 : ℚ) • (1 : M32Q) := by
    dsimp only [r5Op, r5InvOp]
    calc ((3 : ℚ) • 1 + (4 : ℚ) • (γ3 * γ4)) * ((3 : ℚ) • 1 - (4 : ℚ) • (γ3 * γ4))
        = (9 : ℚ) • (1 : M32Q) - (16 : ℚ) • ((γ3 * γ4) * (γ3 * γ4)) := by
            ext i j; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add,
              Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one,
              Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      _ = (9 : ℚ) • (1 : M32Q) - (16 : ℚ) • (-1 : M32Q) := by rw [h34_sq]
      _ = (25 : ℚ) • (1 : M32Q) := by
            ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have h1_r5 : γ1 * r5Op = r5Op * γ1 := by
    have h1_34 : γ1 * (γ3 * γ4) = (γ3 * γ4) * γ1 := by
      calc γ1 * (γ3 * γ4) = (γ1 * γ3) * γ4 := by noncomm_ring
        _ = (-(γ3 * γ1)) * γ4 := by rw [h13]
        _ = -(γ3 * (γ1 * γ4)) := by noncomm_ring
        _ = -(γ3 * (-(γ4 * γ1))) := by rw [h14]
        _ = (γ3 * γ4) * γ1 := by noncomm_ring
    dsimp only [r5Op]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, h1_34]
  have hG_r5 : gammaVol * r5Op = r5Op * gammaVol := by
    have hG_34 : gammaVol * (γ3 * γ4) = (γ3 * γ4) * gammaVol := by
      calc gammaVol * (γ3 * γ4) = (gammaVol * γ3) * γ4 := by noncomm_ring
        _ = (-(γ3 * gammaVol)) * γ4 := by rw [hG3]
        _ = -(γ3 * (gammaVol * γ4)) := by noncomm_ring
        _ = -(γ3 * (-(γ4 * gammaVol))) := by rw [hG4]
        _ = (γ3 * γ4) * gammaVol := by noncomm_ring
    dsimp only [r5Op]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, hG_34]
  have hG_glide : gammaVol * glideOp = -(glideOp * gammaVol) := by
    dsimp only [glideOp]
    calc gammaVol * (γ1 * r5Op) = (gammaVol * γ1) * r5Op := by noncomm_ring
      _ = (-(γ1 * gammaVol)) * r5Op := by rw [hG1]
      _ = -(γ1 * (gammaVol * r5Op)) := by noncomm_ring
      _ = -(γ1 * (r5Op * gammaVol)) := by rw [hG_r5]
      _ = -(γ1 * r5Op * gammaVol) := by noncomm_ring
  have hgl25 : glideOp * glideInvOp = (25 : ℚ) • (1 : M32Q) := by
    dsimp only [glideOp, glideInvOp]
    calc (γ1 * r5Op) * (r5InvOp * γ1) = γ1 * (r5Op * r5InvOp) * γ1 := by noncomm_ring
      _ = γ1 * ((25 : ℚ) • (1 : M32Q)) * γ1 := by rw [hr25]
      _ = (25 : ℚ) • (γ1 * γ1) := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = (25 : ℚ) • (1 : M32Q) := by rw [h11]
  have hswap : glideOp * pPlus * glideInvOp = (25 : ℚ) • pMinus := by
    have hGgl : glideOp * gammaVol = -(gammaVol * glideOp) := by rw [hG_glide, neg_neg]
    dsimp only [pPlus, pMinus]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hGgl, Matrix.neg_mul]
    rw [show glideOp * glideInvOp = (25 : ℚ) • (1 : M32Q) from hgl25]
    rw [Matrix.mul_assoc gammaVol glideOp glideInvOp, hgl25]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.mul_smul, Matrix.mul_one, smul_eq_mul]
    ring
  exact ⟨hGsq, hG1, hG_glide, hgl25, hswap⟩

/-! ### 3. Explicit `3 + 2` Decomposition into Six Even Sectors & Anomaly Traces -/

def bp (b : Bool) : M2Q := if b then e22 else e11
@[simp] private lemma bp_false : bp false = e11 := rfl
@[simp] private lemma bp_true : bp true = e22 := rfl
def occProj (b0 b1 b2 b3 b4 : Bool) : M32Q :=
  kron5 (bp b0) (bp b1) (bp b2) (bp b3) (bp b4)

def sector00 : M32Q := occProj false false false false false
def sector20 : M32Q :=
  occProj true true false false false +
  occProj true false true false false +
  occProj false true true false false
def sector11 : M32Q :=
  occProj true false false true false +
  occProj true false false false true +
  occProj false true false true false +
  occProj false true false false true +
  occProj false false true true false +
  occProj false false true false true
def sector02 : M32Q := occProj false false false true true
def sector31 : M32Q :=
  occProj true true true true false +
  occProj true true true false true
def sector22 : M32Q :=
  occProj true true false true true +
  occProj true false true true true +
  occProj false true true true true

def hyperOp : M32Q :=
  (-(1 / 3 : ℚ)) • (num0 + num1 + num2) + (1 / 2 : ℚ) • (num3 + num4)

private lemma bp_trace (b : Bool) : (bp b).trace = 1 := by
  cases b <;> simp [bp, m2_tr_rels]

@[simp]
private lemma occProj_trace (b0 b1 b2 b3 b4 : Bool) :
    (occProj b0 b1 b2 b3 b4).trace = 1 := by
  simp [occProj, bp_trace]

private lemma bp_mul (a b : Bool) : bp a * bp b = if a = b then bp a else 0 := by
  cases a <;> cases b <;> simp [bp, m2_basis_rels]

theorem six_sectors_traces :
    sector00.trace = 1 ∧ sector20.trace = 3 ∧ sector11.trace = 6 ∧
    sector02.trace = 1 ∧ sector31.trace = 2 ∧ sector22.trace = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [sector00, sector20, sector11, sector02, sector31, sector22,
      Matrix.trace_add] <;> norm_num

private def bval (b : Bool) : ℚ := if b then 1 else 0
@[simp] private lemma bval_false : bval false = 0 := rfl
@[simp] private lemma bval_true : bval true = 1 := rfl

private lemma e22_mul_bp (b : Bool) : e22 * bp b = bval b • bp b := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [bp, bval, e22, e11, Matrix.mul_apply, Fin.sum_univ_two]

private lemma I2_mul_bp (b : Bool) : matI2 * bp b = bp b := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [bp, e22, e11, matI2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma hyperOp_mul_occProj (b0 b1 b2 b3 b4 : Bool) :
    hyperOp * occProj b0 b1 b2 b3 b4 =
      (-(1 / 3 : ℚ) * (bval b0 + bval b1 + bval b2) +
        (1 / 2 : ℚ) * (bval b3 + bval b4)) • occProj b0 b1 b2 b3 b4 := by
  have h0 : num0 * occProj b0 b1 b2 b3 b4 = bval b0 • occProj b0 b1 b2 b3 b4 := by
    simp only [num0, occProj, kron5_mul, e22_mul_bp, I2_mul_bp]
    ext ⟨i,k⟩ ⟨j,l⟩; simp [kron5, kronProd, mul_assoc]
  have h1 : num1 * occProj b0 b1 b2 b3 b4 = bval b1 • occProj b0 b1 b2 b3 b4 := by
    simp only [num1, occProj, kron5_mul, e22_mul_bp, I2_mul_bp]
    ext ⟨i,⟨k,m⟩⟩ ⟨j,⟨l,n⟩⟩; simp [kron5, kronProd]; ring
  have h2 : num2 * occProj b0 b1 b2 b3 b4 = bval b2 • occProj b0 b1 b2 b3 b4 := by
    simp only [num2, occProj, kron5_mul, e22_mul_bp, I2_mul_bp]
    ext ⟨i,⟨k,⟨m,r⟩⟩⟩ ⟨j,⟨l,⟨n,s⟩⟩⟩; simp [kron5, kronProd]; ring
  have h3 : num3 * occProj b0 b1 b2 b3 b4 = bval b3 • occProj b0 b1 b2 b3 b4 := by
    simp only [num3, occProj, kron5_mul, e22_mul_bp, I2_mul_bp]
    ext ⟨i,⟨k,⟨m,⟨r,u⟩⟩⟩⟩ ⟨j,⟨l,⟨n,⟨s,v⟩⟩⟩⟩; simp [kron5, kronProd]; ring
  have h4 : num4 * occProj b0 b1 b2 b3 b4 = bval b4 • occProj b0 b1 b2 b3 b4 := by
    simp only [num4, occProj, kron5_mul, e22_mul_bp, I2_mul_bp]
    ext ⟨i,⟨k,⟨m,⟨r,u⟩⟩⟩⟩ ⟨j,⟨l,⟨n,⟨s,v⟩⟩⟩⟩; simp [kron5, kronProd]; ring
  dsimp only [hyperOp]
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
    h0, h1, h2, h3, h4]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem six_sectors_hyper_eigenvalues :
    hyperOp * sector00 = (0 : ℚ) • sector00 ∧
    hyperOp * sector20 = (-(2 / 3 : ℚ)) • sector20 ∧
    hyperOp * sector11 = (1 / 6 : ℚ) • sector11 ∧
    hyperOp * sector02 = (1 : ℚ) • sector02 ∧
    hyperOp * sector31 = (-(1 / 2 : ℚ)) • sector31 ∧
    hyperOp * sector22 = (1 / 3 : ℚ) • sector22 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [sector00, sector20, sector11, sector02, sector31, sector22,
      Matrix.mul_add, hyperOp_mul_occProj, bval_false, bval_true] <;>
    ext i j <;> simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem six_sectors_sum_eq_p_plus :
    sector00 + sector20 + sector11 + sector02 + sector31 + sector22 = pPlus := by
  have hI : matI2 = e11 + e22 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [matI2, e11, e22]
  have hZ : matZ2 = e11 - e22 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [matZ2, e11, e22]
  have h1 : (1 : M32Q) = kron5 (e11 + e22) (e11 + e22) (e11 + e22) (e11 + e22) (e11 + e22) := by
    rw [← kron5_one, hI]
  have hG : gammaVol = kron5 (e11 - e22) (e11 - e22) (e11 - e22) (e11 - e22) (e11 - e22) := by
    dsimp only [gammaVol]; rw [hZ]
  dsimp only [pPlus, sector00, sector20, sector11, sector02, sector31, sector22, occProj]
  rw [h1, hG]
  simp only [bp_false, bp_true, kron5, add_kronProd, kronProd_add, sub_kronProd, kronProd_sub]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem six_sectors_anomaly_sums_zero :
    (pPlus * hyperOp).trace = 0 ∧
    (pPlus * (hyperOp * hyperOp * hyperOp)).trace = 0 ∧
    ((sector20 + sector11 + sector22) * hyperOp).trace = 0 ∧
    ((sector11 + sector31) * hyperOp).trace = 0 := by
  have hy := six_sectors_hyper_eigenvalues
  have ht := six_sectors_traces
  have hs := six_sectors_sum_eq_p_plus
  -- Commute hyperOp to the left in trace via trace_mul_comm
  have htr : ∀ (S : M32Q) (y : ℚ), hyperOp * S = y • S → (S * hyperOp).trace = y * S.trace := by
    intro S y hS
    rw [Matrix.trace_mul_comm, hS, Matrix.trace_smul, smul_eq_mul]
  have htr3 : ∀ (S : M32Q) (y : ℚ), hyperOp * S = y • S →
      (S * (hyperOp * hyperOp * hyperOp)).trace = y ^ 3 * S.trace := by
    intro S y hS
    have h2 : hyperOp * (hyperOp * S) = (y * y) • S := by
      rw [hS, Matrix.mul_smul, hS, smul_smul]
    have h3 : (hyperOp * hyperOp * hyperOp) * S = (y ^ 3) • S := by
      calc (hyperOp * hyperOp * hyperOp) * S
          = hyperOp * (hyperOp * (hyperOp * S)) := by noncomm_ring
        _ = hyperOp * ((y * y) • S) := by rw [h2]
        _ = (y * y) • (hyperOp * S) := Matrix.mul_smul _ _ _
        _ = (y * y) • (y • S) := by rw [hS]
        _ = (y ^ 3) • S := by rw [smul_smul]; congr 1; ring
    rw [Matrix.trace_mul_comm, h3, Matrix.trace_smul, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hs]
    simp only [Matrix.add_mul, Matrix.trace_add, htr _ _ hy.1, htr _ _ hy.2.1,
      htr _ _ hy.2.2.1, htr _ _ hy.2.2.2.1, htr _ _ hy.2.2.2.2.1, htr _ _ hy.2.2.2.2.2,
      ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2]
    norm_num
  · rw [← hs]
    simp only [Matrix.add_mul, Matrix.trace_add, htr3 _ _ hy.1, htr3 _ _ hy.2.1,
      htr3 _ _ hy.2.2.1, htr3 _ _ hy.2.2.2.1, htr3 _ _ hy.2.2.2.2.1, htr3 _ _ hy.2.2.2.2.2,
      ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2]
    norm_num
  · simp only [Matrix.add_mul, Matrix.trace_add,
      htr _ _ hy.2.1, htr _ _ hy.2.2.1, htr _ _ hy.2.2.2.2.2,
      ht.2.1, ht.2.2.1, ht.2.2.2.2.2]
    norm_num
  · simp only [Matrix.add_mul, Matrix.trace_add,
      htr _ _ hy.2.2.1, htr _ _ hy.2.2.2.2.1,
      ht.2.2.1, ht.2.2.2.2.1]
    norm_num

/-! ### 4. All 10 Cartan Pure-Spinor Quadrics on `ψ_B = (s0, b_{ij}, pfaff4_k / s0)` -/

theorem pure_spinor_ten_cartan_quadrics
    (s0 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 : ℚ) (hs0 : s0 ≠ 0) :
    let pf1 : ℚ := b23 * b45 - b24 * b35 + b25 * b34
    let pf2 : ℚ := -(b13 * b45 - b14 * b35 + b15 * b34)
    let pf3 : ℚ := b12 * b45 - b14 * b25 + b15 * b24
    let pf4 : ℚ := -(b12 * b35 - b13 * b25 + b15 * b23)
    let pf5 : ℚ := b12 * b34 - b13 * b24 + b14 * b23
    let v1 : ℚ := pf1 / s0
    let v2 : ℚ := pf2 / s0
    let v3 : ℚ := pf3 / s0
    let v4 : ℚ := pf4 / s0
    let v5 : ℚ := pf5 / s0
    (s0 * v1 - pf1 = 0 ∧ s0 * v2 - pf2 = 0 ∧ s0 * v3 - pf3 = 0 ∧
     s0 * v4 - pf4 = 0 ∧ s0 * v5 - pf5 = 0) ∧
    (b12 * v2 + b13 * v3 + b14 * v4 + b15 * v5 = 0 ∧
     -b12 * v1 + b23 * v3 + b24 * v4 + b25 * v5 = 0 ∧
     -b13 * v1 - b23 * v2 + b34 * v4 + b35 * v5 = 0 ∧
     -b14 * v1 - b24 * v2 - b34 * v3 + b45 * v5 = 0 ∧
     -b15 * v1 - b25 * v2 - b35 * v3 - b45 * v4 = 0) := by
  intro pf1 pf2 pf3 pf4 pf5 v1 v2 v3 v4 v5
  have hcancel : ∀ x : ℚ, s0 * (x / s0) = x := fun x => mul_div_cancel₀ x hs0
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · dsimp only [v1]; rw [hcancel, sub_self]
  · dsimp only [v2]; rw [hcancel, sub_self]
  · dsimp only [v3]; rw [hcancel, sub_self]
  · dsimp only [v4]; rw [hcancel, sub_self]
  · dsimp only [v5]; rw [hcancel, sub_self]
  · dsimp only [v2, v3, v4, v5, pf2, pf3, pf4, pf5]
    have : b12 * (-(b13 * b45 - b14 * b35 + b15 * b34)) +
           b13 * (b12 * b45 - b14 * b25 + b15 * b24) +
           b14 * (-(b12 * b35 - b13 * b25 + b15 * b23)) +
           b15 * (b12 * b34 - b13 * b24 + b14 * b23) = 0 := by ring
    calc b12 * (-(b13 * b45 - b14 * b35 + b15 * b34) / s0) +
         b13 * ((b12 * b45 - b14 * b25 + b15 * b24) / s0) +
         b14 * (-(b12 * b35 - b13 * b25 + b15 * b23) / s0) +
         b15 * ((b12 * b34 - b13 * b24 + b14 * b23) / s0)
        = (b12 * (-(b13 * b45 - b14 * b35 + b15 * b34)) +
           b13 * (b12 * b45 - b14 * b25 + b15 * b24) +
           b14 * (-(b12 * b35 - b13 * b25 + b15 * b23)) +
           b15 * (b12 * b34 - b13 * b24 + b14 * b23)) / s0 := by ring
      _ = 0 := by rw [this, zero_div]
  · dsimp only [v1, v3, v4, v5, pf1, pf3, pf4, pf5]
    have : -b12 * (b23 * b45 - b24 * b35 + b25 * b34) +
           b23 * (b12 * b45 - b14 * b25 + b15 * b24) +
           b24 * (-(b12 * b35 - b13 * b25 + b15 * b23)) +
           b25 * (b12 * b34 - b13 * b24 + b14 * b23) = 0 := by ring
    calc -b12 * ((b23 * b45 - b24 * b35 + b25 * b34) / s0) +
         b23 * ((b12 * b45 - b14 * b25 + b15 * b24) / s0) +
         b24 * (-(b12 * b35 - b13 * b25 + b15 * b23) / s0) +
         b25 * ((b12 * b34 - b13 * b24 + b14 * b23) / s0)
        = (-b12 * (b23 * b45 - b24 * b35 + b25 * b34) +
           b23 * (b12 * b45 - b14 * b25 + b15 * b24) +
           b24 * (-(b12 * b35 - b13 * b25 + b15 * b23)) +
           b25 * (b12 * b34 - b13 * b24 + b14 * b23)) / s0 := by ring
      _ = 0 := by rw [this, zero_div]
  · dsimp only [v1, v2, v4, v5, pf1, pf2, pf4, pf5]
    have : -b13 * (b23 * b45 - b24 * b35 + b25 * b34) -
           b23 * (-(b13 * b45 - b14 * b35 + b15 * b34)) +
           b34 * (-(b12 * b35 - b13 * b25 + b15 * b23)) +
           b35 * (b12 * b34 - b13 * b24 + b14 * b23) = 0 := by ring
    calc -b13 * ((b23 * b45 - b24 * b35 + b25 * b34) / s0) -
         b23 * (-(b13 * b45 - b14 * b35 + b15 * b34) / s0) +
         b34 * (-(b12 * b35 - b13 * b25 + b15 * b23) / s0) +
         b35 * ((b12 * b34 - b13 * b24 + b14 * b23) / s0)
        = (-b13 * (b23 * b45 - b24 * b35 + b25 * b34) -
           b23 * (-(b13 * b45 - b14 * b35 + b15 * b34)) +
           b34 * (-(b12 * b35 - b13 * b25 + b15 * b23)) +
           b35 * (b12 * b34 - b13 * b24 + b14 * b23)) / s0 := by ring
      _ = 0 := by rw [this, zero_div]
  · dsimp only [v1, v2, v3, v5, pf1, pf2, pf3, pf5]
    have : -b14 * (b23 * b45 - b24 * b35 + b25 * b34) -
           b24 * (-(b13 * b45 - b14 * b35 + b15 * b34)) -
           b34 * (b12 * b45 - b14 * b25 + b15 * b24) +
           b45 * (b12 * b34 - b13 * b24 + b14 * b23) = 0 := by ring
    calc -b14 * ((b23 * b45 - b24 * b35 + b25 * b34) / s0) -
         b24 * (-(b13 * b45 - b14 * b35 + b15 * b34) / s0) -
         b34 * ((b12 * b45 - b14 * b25 + b15 * b24) / s0) +
         b45 * ((b12 * b34 - b13 * b24 + b14 * b23) / s0)
        = (-b14 * (b23 * b45 - b24 * b35 + b25 * b34) -
           b24 * (-(b13 * b45 - b14 * b35 + b15 * b34)) -
           b34 * (b12 * b45 - b14 * b25 + b15 * b24) +
           b45 * (b12 * b34 - b13 * b24 + b14 * b23)) / s0 := by ring
      _ = 0 := by rw [this, zero_div]
  · dsimp only [v1, v2, v3, v4, pf1, pf2, pf3, pf4]
    have : -b15 * (b23 * b45 - b24 * b35 + b25 * b34) -
           b25 * (-(b13 * b45 - b14 * b35 + b15 * b34)) -
           b35 * (b12 * b45 - b14 * b25 + b15 * b24) -
           b45 * (-(b12 * b35 - b13 * b25 + b15 * b23)) = 0 := by ring
    calc -b15 * ((b23 * b45 - b24 * b35 + b25 * b34) / s0) -
         b25 * (-(b13 * b45 - b14 * b35 + b15 * b34) / s0) -
         b35 * ((b12 * b45 - b14 * b25 + b15 * b24) / s0) -
         b45 * (-(b12 * b35 - b13 * b25 + b15 * b23) / s0)
        = (-b15 * (b23 * b45 - b24 * b35 + b25 * b34) -
           b25 * (-(b13 * b45 - b14 * b35 + b15 * b34)) -
           b35 * (b12 * b45 - b14 * b25 + b15 * b24) -
           b45 * (-(b12 * b35 - b13 * b25 + b15 * b23))) / s0 := by ring
      _ = 0 := by rw [this, zero_div]

end InfoGeometry.PureMath.Clifford55Split32PureSpinor

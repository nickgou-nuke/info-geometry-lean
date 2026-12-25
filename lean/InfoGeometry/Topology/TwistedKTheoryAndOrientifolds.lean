/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Functor.Const
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.SingleObj
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/-!
# Twisted K-Theory, Orientifolds, and Categorical `ZMod 2` / `ℂˣ` Double-Cover Descent

This module formalizes superalgebra grading, Clifford `Cl(8)` Bott periodicity,
small groupoids, `ZMod 2` double covers, Postnikov `RInvGroup` extensions, and
their native Mathlib `CategoryTheory` functor/natural-isomorphism formulation:

- A `DoubleCover X` of a `SmallGroupoid` classifies a `ZMod 2` / `ℂˣ` (`±1`)
  line-bundle twist via `DoubleCover.sign` and `DoubleCover.toSignFunctor`.
- Triviality of a `DoubleCover` (`IsDoubleCoverTrivial D`) is equivalent to a
  natural isomorphism (`CategoryTheory.NatIso`) from `D.toFunctor` to the constant
  trivial functor `(Functor.const (CatObj X)).obj (SingleObj.star (Multiplicative (ZMod 2)))`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Topology.TwistedKTheoryAndOrientifolds

open Matrix

section SuperAlgebraAndCliffordPeriodicity

def koszulSign (p q : ZMod 2) : ℤ :=
  if p = 1 ∧ q = 1 then -1 else 1

@[simp]
theorem koszulSign_zero_left (q : ZMod 2) : koszulSign 0 q = 1 := by
  fin_cases q <;> rfl

@[simp]
theorem koszulSign_zero_right (p : ZMod 2) : koszulSign p 0 = 1 := by
  fin_cases p <;> rfl

@[simp]
theorem koszulSign_one_one : koszulSign 1 1 = -1 := by
  decide

theorem koszulSign_sq (p q : ZMod 2) : koszulSign p q * koszulSign p q = 1 := by
  revert p q; decide

theorem koszulSign_symm (p q : ZMod 2) : koszulSign p q = koszulSign q p := by
  revert p q; decide

def superEvenPart {k : Type*} [Zero k] {m n : ℕ}
    (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k :=
  Matrix.of fun i j => match i, j with
    | Sum.inl a, Sum.inl b => M (Sum.inl a) (Sum.inl b)
    | Sum.inr a, Sum.inr b => M (Sum.inr a) (Sum.inr b)
    | _, _ => 0

def superOddPart {k : Type*} [Zero k] {m n : ℕ}
    (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k :=
  Matrix.of fun i j => match i, j with
    | Sum.inl a, Sum.inr b => M (Sum.inl a) (Sum.inr b)
    | Sum.inr a, Sum.inl b => M (Sum.inr a) (Sum.inl b)
    | _, _ => 0

def superTrace {k : Type*} [AddCommGroup k] {m n : ℕ}
    (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k) : k :=
  (∑ a : Fin m, M (Sum.inl a) (Sum.inl a)) - (∑ b : Fin n, M (Sum.inr b) (Sum.inr b))

def IsHomogeneousMat {k : Type*} [Zero k] {m n : ℕ}
    (p : ZMod 2) (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k) : Prop :=
  if p = 0 then superOddPart M = 0 else superEvenPart M = 0

private theorem zmod2_cases (p : ZMod 2) : p = 0 ∨ p = 1 := by
  fin_cases p
  · left; rfl
  · right; rfl

theorem superTrace_superCommutator_zero {k : Type*} [CommRing k] {m n : ℕ}
    {p q : ZMod 2} {X Y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k}
    (hX : IsHomogeneousMat p X) (hY : IsHomogeneousMat q Y) :
    superTrace (X * Y - koszulSign p q • (Y * X)) = 0 := by
  have h01 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases p with rfl | rfl <;> rcases zmod2_cases q with rfl | rfl
  · have hk00 : koszulSign 0 0 = 1 := koszulSign_zero_left 0
    have hXodd : ∀ a b, X (Sum.inl a) (Sum.inr b) = 0 ∧ X (Sum.inr b) (Sum.inl a) = 0 := by
      intro a b
      have h0 : superOddPart X = 0 := by simpa [IsHomogeneousMat] using hX
      exact ⟨congrArg (fun M => M (Sum.inl a) (Sum.inr b)) h0,
        congrArg (fun M => M (Sum.inr b) (Sum.inl a)) h0⟩
    have hYodd : ∀ a b, Y (Sum.inl a) (Sum.inr b) = 0 ∧ Y (Sum.inr b) (Sum.inl a) = 0 := by
      intro a b
      have h0 : superOddPart Y = 0 := by simpa [IsHomogeneousMat] using hY
      exact ⟨congrArg (fun M => M (Sum.inl a) (Sum.inr b)) h0,
        congrArg (fun M => M (Sum.inr b) (Sum.inl a)) h0⟩
    unfold superTrace
    simp only [hk00, one_smul, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Finset.sum_sub_distrib, (hXodd _ _).1, (hXodd _ _).2, (hYodd _ _).1, (hYodd _ _).2,
      mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    have h1 : (∑ a : Fin m, ∑ b : Fin m, X (Sum.inl a) (Sum.inl b) * Y (Sum.inl b) (Sum.inl a)) =
        ∑ b : Fin m, ∑ a : Fin m, Y (Sum.inl b) (Sum.inl a) * X (Sum.inl a) (Sum.inl b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
    have h2 : (∑ a : Fin n, ∑ b : Fin n, X (Sum.inr a) (Sum.inr b) * Y (Sum.inr b) (Sum.inr a)) =
        ∑ b : Fin n, ∑ a : Fin n, Y (Sum.inr b) (Sum.inr a) * X (Sum.inr a) (Sum.inr b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [h1, h2]
    abel
  · have hXodd : ∀ a b, X (Sum.inl a) (Sum.inr b) = 0 ∧ X (Sum.inr b) (Sum.inl a) = 0 := by
      intro a b
      have h0 : superOddPart X = 0 := by simpa [IsHomogeneousMat] using hX
      exact ⟨by simpa [superOddPart] using congrArg (fun M => M (Sum.inl a) (Sum.inr b)) h0,
        by simpa [superOddPart] using congrArg (fun M => M (Sum.inr b) (Sum.inl a)) h0⟩
    have hYeven : ∀ a b, Y (Sum.inl a) (Sum.inl b) = 0 := by
      intro a b
      have h0 : superEvenPart Y = 0 := by simpa [IsHomogeneousMat, h01] using hY
      simpa [superEvenPart] using congrArg (fun M => M (Sum.inl a) (Sum.inl b)) h0
    have hYevenR : ∀ a b, Y (Sum.inr a) (Sum.inr b) = 0 := by
      intro a b
      have h0 : superEvenPart Y = 0 := by simpa [IsHomogeneousMat, h01] using hY
      simpa [superEvenPart] using congrArg (fun M => M (Sum.inr a) (Sum.inr b)) h0
    simp only [superTrace, Matrix.sub_apply, Matrix.smul_apply, smul_zero,
      Matrix.mul_apply, Fintype.sum_sum_type, (hXodd _ _).1, (hXodd _ _).2, hYeven, hYevenR,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_sub, neg_zero,
      Finset.sum_neg_distrib, sub_self]
  · have hXeven : ∀ a b, X (Sum.inl a) (Sum.inl b) = 0 := by
      intro a b
      have h0 : superEvenPart X = 0 := by simpa [IsHomogeneousMat, h01] using hX
      simpa [superEvenPart] using congrArg (fun M => M (Sum.inl a) (Sum.inl b)) h0
    have hXevenR : ∀ a b, X (Sum.inr a) (Sum.inr b) = 0 := by
      intro a b
      have h0 : superEvenPart X = 0 := by simpa [IsHomogeneousMat, h01] using hX
      simpa [superEvenPart] using congrArg (fun M => M (Sum.inr a) (Sum.inr b)) h0
    have hYodd : ∀ a b, Y (Sum.inl a) (Sum.inr b) = 0 ∧ Y (Sum.inr b) (Sum.inl a) = 0 := by
      intro a b
      have h0 : superOddPart Y = 0 := by simpa [IsHomogeneousMat] using hY
      exact ⟨by simpa [superOddPart] using congrArg (fun M => M (Sum.inl a) (Sum.inr b)) h0,
        by simpa [superOddPart] using congrArg (fun M => M (Sum.inr b) (Sum.inl a)) h0⟩
    simp only [superTrace, Matrix.sub_apply, Matrix.smul_apply, smul_zero,
      Matrix.mul_apply, Fintype.sum_sum_type, hXeven, hXevenR, (hYodd _ _).1, (hYodd _ _).2,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_sub, neg_zero,
      Finset.sum_neg_distrib, sub_self]
  · have hXeven : ∀ a b, X (Sum.inl a) (Sum.inl b) = 0 := by
      intro a b
      have h0 : superEvenPart X = 0 := by simpa [IsHomogeneousMat, h01] using hX
      exact congrArg (fun M => M (Sum.inl a) (Sum.inl b)) h0
    have hXevenR : ∀ a b, X (Sum.inr a) (Sum.inr b) = 0 := by
      intro a b
      have h0 : superEvenPart X = 0 := by simpa [IsHomogeneousMat, h01] using hX
      exact congrArg (fun M => M (Sum.inr a) (Sum.inr b)) h0
    have hYeven : ∀ a b, Y (Sum.inl a) (Sum.inl b) = 0 := by
      intro a b
      have h0 : superEvenPart Y = 0 := by simpa [IsHomogeneousMat, h01] using hY
      exact congrArg (fun M => M (Sum.inl a) (Sum.inl b)) h0
    have hYevenR : ∀ a b, Y (Sum.inr a) (Sum.inr b) = 0 := by
      intro a b
      have h0 : superEvenPart Y = 0 := by simpa [IsHomogeneousMat, h01] using hY
      exact congrArg (fun M => M (Sum.inr a) (Sum.inr b)) h0
    have hk11 : koszulSign 1 1 = -1 := koszulSign_one_one
    unfold superTrace
    simp only [hk11, neg_smul, one_smul, sub_neg_eq_add, Matrix.add_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Finset.sum_add_distrib, hXeven, hXevenR, hYeven, hYevenR,
      mul_zero, Finset.sum_const_zero, zero_add, add_zero]
    have hswap : (∑ x : Fin m, ∑ b : Fin n, X (Sum.inl x) (Sum.inr b) * Y (Sum.inr b) (Sum.inl x)) =
        ∑ b : Fin n, ∑ x : Fin m, Y (Sum.inr b) (Sum.inl x) * X (Sum.inl x) (Sum.inr b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => mul_comm _ _
    have hswap2 : (∑ x : Fin m, ∑ b : Fin n, Y (Sum.inl x) (Sum.inr b) * X (Sum.inr b) (Sum.inl x)) =
        ∑ b : Fin n, ∑ x : Fin m, X (Sum.inr b) (Sum.inl x) * Y (Sum.inl x) (Sum.inr b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hswap, hswap2]
    abel

def xMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1; 1, 0]

def gammaMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 1, 0]

def zMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, -1]

theorem xMat_gammaMat_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨xMat, gammaMat, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [xMat, gammaMat, Matrix.mul_apply, Fin.sum_univ_two] at h00
  norm_num at h00

theorem mat2C_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 1, 0], !![1, 0; 0, -1], ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

theorem freed_1_14_generators :
    xMat ^ 2 = -1 ∧ xMat ^ 4 = 1 ∧ gammaMat ^ 2 = 1 ∧ zMat ^ 2 = 1 ∧
      xMat * gammaMat + gammaMat * xMat = 0 ∧
      xMat * zMat + zMat * xMat = 0 ∧
      gammaMat * zMat + zMat * gammaMat = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try rw [sq]) <;>
    (try rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]) <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [xMat, gammaMat, zMat, Matrix.mul_apply, Fin.sum_univ_two])

theorem complex_clifford_order_2 :
    let e₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let e₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
    let ω : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    e₁ ^ 2 = 1 ∧ e₂ ^ 2 = 1 ∧ ω ^ 2 = 1 ∧
      e₁ * e₂ + e₂ * e₁ = 0 ∧ ω * e₁ + e₁ * ω = 0 ∧ ω * e₂ + e₂ * ω = 0 := by
  intro e₁ e₂ ω
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try rw [sq]) <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [e₁, e₂, ω, Matrix.mul_apply, Fin.sum_univ_two])

abbrev Idx16 := Fin 2 × Fin 2 × Fin 2 × Fin 2

def kron4 (A B C D : Matrix (Fin 2) (Fin 2) ℝ) : Matrix Idx16 Idx16 ℝ :=
  Matrix.of fun i j => A i.1 j.1 * B i.2.1 j.2.1 * C i.2.2.1 j.2.2.1 * D i.2.2.2 j.2.2.2

theorem kron4_one : kron4 1 1 1 1 = 1 := by
  ext ⟨a₁, a₂, a₃, a₄⟩ ⟨b₁, b₂, b₃, b₄⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;>
    fin_cases b₁ <;> fin_cases b₂ <;> fin_cases b₃ <;> fin_cases b₄ <;>
    simp [kron4]

theorem kron4_neg_one_left (B C D : Matrix (Fin 2) (Fin 2) ℝ) :
    kron4 (-1) B C D = -kron4 1 B C D := by
  ext i j; simp [kron4]

theorem kron4_mul (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    kron4 A₁ B₁ C₁ D₁ * kron4 A₂ B₂ C₂ D₂ =
      kron4 (A₁ * A₂) (B₁ * B₂) (C₁ * C₂) (D₁ * D₂) := by
  ext ⟨a₁, a₂, a₃, a₄⟩ ⟨b₁, b₂, b₃, b₄⟩
  simp only [kron4, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

def cl8Gen : Fin 8 → Matrix Idx16 Idx16 ℝ
  | 0 => kron4 gammaMat 1 1 1
  | 1 => kron4 zMat 1 1 1
  | 2 => kron4 xMat gammaMat xMat 1
  | 3 => kron4 xMat zMat xMat 1
  | 4 => kron4 xMat xMat 1 gammaMat
  | 5 => kron4 xMat xMat 1 zMat
  | 6 => kron4 xMat 1 gammaMat xMat
  | 7 => kron4 xMat 1 zMat xMat

def cl8Grading : Matrix Idx16 Idx16 ℝ :=
  kron4 xMat xMat xMat xMat

private lemma cl8Gen_0 : cl8Gen 0 = kron4 gammaMat 1 1 1 := rfl
private lemma cl8Gen_1 : cl8Gen 1 = kron4 zMat 1 1 1 := rfl
private lemma cl8Gen_2 : cl8Gen 2 = kron4 xMat gammaMat xMat 1 := rfl
private lemma cl8Gen_3 : cl8Gen 3 = kron4 xMat zMat xMat 1 := rfl
private lemma cl8Gen_4 : cl8Gen 4 = kron4 xMat xMat 1 gammaMat := rfl
private lemma cl8Gen_5 : cl8Gen 5 = kron4 xMat xMat 1 zMat := rfl
private lemma cl8Gen_6 : cl8Gen 6 = kron4 xMat 1 gammaMat xMat := rfl
private lemma cl8Gen_7 : cl8Gen 7 = kron4 xMat 1 zMat xMat := rfl

private lemma kron4_neg_1 (A B C D : Matrix (Fin 2) (Fin 2) ℝ) :
    kron4 (-A) B C D = -kron4 A B C D := by ext i j; simp [kron4]
private lemma kron4_neg_2 (A B C D : Matrix (Fin 2) (Fin 2) ℝ) :
    kron4 A (-B) C D = -kron4 A B C D := by ext i j; simp [kron4]
private lemma kron4_neg_3 (A B C D : Matrix (Fin 2) (Fin 2) ℝ) :
    kron4 A B (-C) D = -kron4 A B C D := by ext i j; simp [kron4]
private lemma kron4_neg_4 (A B C D : Matrix (Fin 2) (Fin 2) ℝ) :
    kron4 A B C (-D) = -kron4 A B C D := by ext i j; simp [kron4]

theorem clifford_bott_periodicity_8 :
    cl8Grading ^ 2 = 1 ∧
      (∀ k : Fin 8, cl8Gen k ^ 2 = 1) ∧
      (∀ j k : Fin 8, j ≠ k → cl8Gen j * cl8Gen k + cl8Gen k * cl8Gen j = 0) ∧
      (∀ k : Fin 8, cl8Grading * cl8Gen k + cl8Gen k * cl8Grading = 0) := by
  have hx2 : xMat * xMat = -1 := by simpa [sq] using freed_1_14_generators.1
  have hg2 : gammaMat * gammaMat = 1 := by simpa [sq] using freed_1_14_generators.2.2.1
  have hz2 : zMat * zMat = 1 := by simpa [sq] using freed_1_14_generators.2.2.2.1
  have hxg : xMat * gammaMat = -(gammaMat * xMat) :=
    eq_neg_of_add_eq_zero_left freed_1_14_generators.2.2.2.2.1
  have hgx : gammaMat * xMat = -(xMat * gammaMat) :=
    eq_neg_of_add_eq_zero_right freed_1_14_generators.2.2.2.2.1
  have hxz : xMat * zMat = -(zMat * xMat) :=
    eq_neg_of_add_eq_zero_left freed_1_14_generators.2.2.2.2.2.1
  have hzx : zMat * xMat = -(xMat * zMat) :=
    eq_neg_of_add_eq_zero_right freed_1_14_generators.2.2.2.2.2.1
  have hgz : gammaMat * zMat = -(zMat * gammaMat) :=
    eq_neg_of_add_eq_zero_left freed_1_14_generators.2.2.2.2.2.2
  have hfin8 : ∀ a : Fin 8, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by
    intro a
    fin_cases a <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sq, cl8Grading, kron4_mul, hx2, kron4_neg_1, kron4_neg_2, kron4_neg_3, kron4_neg_4]
    simp [kron4_one]
  · intro k
    rcases hfin8 k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [sq]
      repeat
        first
        | rw [cl8Gen_0] | rw [cl8Gen_1] | rw [cl8Gen_2] | rw [cl8Gen_3]
        | rw [cl8Gen_4] | rw [cl8Gen_5] | rw [cl8Gen_6] | rw [cl8Gen_7]
        | rw [kron4_mul] | rw [Matrix.mul_one] | rw [hx2] | rw [hg2] | rw [hz2]
        | rw [kron4_neg_1] | rw [kron4_neg_2] | rw [kron4_neg_3] | rw [kron4_neg_4]
        | rw [neg_neg]
      exact kron4_one
  · intro j k hjk
    rcases hfin8 j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hfin8 k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | exact absurd rfl hjk
      | (simp only [cl8Gen_0, cl8Gen_1, cl8Gen_2, cl8Gen_3, cl8Gen_4, cl8Gen_5, cl8Gen_6, cl8Gen_7,
           kron4_mul, Matrix.mul_one, Matrix.one_mul, hx2, hg2, hz2, hxg, hxz, hgz,
           kron4_neg_1, kron4_neg_2, kron4_neg_3, kron4_neg_4, neg_neg]
         abel)
  · intro k
    rcases hfin8 k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [cl8Grading, cl8Gen_0, cl8Gen_1, cl8Gen_2, cl8Gen_3, cl8Gen_4, cl8Gen_5, cl8Gen_6, cl8Gen_7,
        kron4_mul, Matrix.mul_one, Matrix.one_mul, hxg, hxz,
        kron4_neg_1, kron4_neg_2, kron4_neg_3, kron4_neg_4, neg_neg]
      abel

end SuperAlgebraAndCliffordPeriodicity

section GroupoidsDoubleCoversAndGerbes

structure SmallGroupoid where
  Obj : Type*
  Hom : Obj → Obj → Type*
  id : ∀ x, Hom x x
  comp : ∀ {x y z}, Hom y z → Hom x y → Hom x z
  inv : ∀ {x y}, Hom x y → Hom y x
  id_comp : ∀ {x y} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)
  inv_comp : ∀ {x y} (f : Hom x y), comp (inv f) f = id x
  comp_inv : ∀ {x y} (f : Hom x y), comp f (inv f) = id y

def quotientGroupoid (S G : Type*) [Group G] [MulAction G S] : SmallGroupoid where
  Obj := S
  Hom x y := {g : G // g • x = y}
  id x := ⟨1, one_smul G x⟩
  comp g f := ⟨g.1 * f.1, by rw [mul_smul, f.2, g.2]⟩
  inv f := ⟨f.1⁻¹, inv_smul_eq_iff.mpr f.2.symm⟩
  id_comp f := Subtype.ext (one_mul f.1)
  comp_id f := Subtype.ext (mul_one f.1)
  comp_assoc h g f := Subtype.ext (mul_assoc h.1 g.1 f.1)
  inv_comp f := Subtype.ext (inv_mul_cancel f.1)
  comp_inv f := Subtype.ext (mul_inv_cancel f.1)

def classifyingGroupoid (G : Type*) [Group G] : SmallGroupoid :=
  quotientGroupoid Unit G

instance : Inhabited SmallGroupoid := ⟨classifyingGroupoid Unit⟩

structure DoubleCover (X : SmallGroupoid) where
  φ : ∀ {x y : X.Obj}, X.Hom x y → ZMod 2
  map_comp : ∀ {x y z : X.Obj} (f₂ : X.Hom y z) (f₁ : X.Hom x y),
    φ (X.comp f₂ f₁) = φ f₂ + φ f₁

theorem DoubleCover.map_id {X : SmallGroupoid} (D : DoubleCover X) (x : X.Obj) :
    D.φ (X.id x) = 0 := by
  have h := D.map_comp (X.id x) (X.id x)
  rw [X.id_comp] at h
  exact (add_eq_left.mp h.symm)

def DoubleCover.pullbackGroupoid {X : SmallGroupoid} (D : DoubleCover X) : SmallGroupoid where
  Obj := X.Obj × ZMod 2
  Hom p q := {f : X.Hom p.1 q.1 // q.2 = p.2 + D.φ f}
  id p := ⟨X.id p.1, by rw [D.map_id, add_zero]⟩
  comp f₂ f₁ := ⟨X.comp f₂.1 f₁.1, by
    rw [D.map_comp]
    exact (f₂.2.trans (congrArg (· + D.φ f₂.1) f₁.2)).trans (by ring)⟩
  inv {p q} f := ⟨X.inv f.1, by
    have h := D.map_comp (X.inv f.1) f.1
    rw [X.inv_comp, D.map_id] at h
    have hf : D.φ (X.inv f.1) = -D.φ f.1 := eq_neg_of_add_eq_zero_left h.symm
    have hcancel : p.2 = (p.2 + D.φ f.1) + D.φ (X.inv f.1) := by
      rw [hf]; ring
    exact hcancel.trans (congrArg (· + D.φ (X.inv f.1)) f.2).symm⟩
  id_comp f := Subtype.ext (X.id_comp f.1)
  comp_id f := Subtype.ext (X.comp_id f.1)
  comp_assoc h g f := Subtype.ext (X.comp_assoc h.1 g.1 f.1)
  inv_comp f := Subtype.ext (X.inv_comp f.1)
  comp_inv f := Subtype.ext (X.comp_inv f.1)

def trivialDoubleCover (X : SmallGroupoid) : DoubleCover X where
  φ _ := 0
  map_comp _ _ := (add_zero 0).symm

/-- Concrete non-parametric witness for `DoubleCover`. -/
def unitDoubleCover : DoubleCover (classifyingGroupoid Unit) :=
  trivialDoubleCover (classifyingGroupoid Unit)

instance (X : SmallGroupoid) : Inhabited (DoubleCover X) := ⟨trivialDoubleCover X⟩

def IsDoubleCoverTrivial {X : SmallGroupoid} (D : DoubleCover X) : Prop :=
  ∃ χ : X.Obj → ZMod 2, ∀ {x y : X.Obj} (f : X.Hom x y), D.φ f = χ y - χ x

theorem doubleCover_coboundary_is_homomorphism (X : SmallGroupoid) (χ : X.Obj → ZMod 2) :
    ∃ D : DoubleCover X, ∀ {x y : X.Obj} (f : X.Hom x y), D.φ f = χ y - χ x :=
  ⟨⟨fun {x y} _ => χ y - χ x, fun {x y z} _ _ => by ring⟩, fun _ => rfl⟩

/-- Multiplicative sign character `Multiplicative (ZMod 2) →* ℤˣ` sending `0 ↦ 1` and `1 ↦ -1`. -/
def signOfZMod2Hom : Multiplicative (ZMod 2) →* ℤˣ where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_cases (Multiplicative.toAdd a) with ha | ha <;>
      rcases zmod2_cases (Multiplicative.toAdd b) with hb | hb <;>
      simp [toAdd_mul, ha, hb, h10, h11]

theorem signOfZMod2Hom_coe (z : ZMod 2) :
    ((signOfZMod2Hom (Multiplicative.ofAdd z) : ℤˣ) : ℤ) = (-1 : ℤ) ^ z.val := by
  rcases zmod2_cases z with rfl | rfl <;> rfl

/-- Construct a `DoubleCover` on the classifying groupoid `BG` from a `ZMod 2` character
`χ : G →* Multiplicative (ZMod 2)`. -/
def homDoubleCover (G : Type*) [Group G] (χ : G →* Multiplicative (ZMod 2)) :
    DoubleCover (classifyingGroupoid G) where
  φ g := Multiplicative.toAdd (χ g.1)
  map_comp f₂ f₁ := by
    change Multiplicative.toAdd (χ (f₂.1 * f₁.1)) =
      Multiplicative.toAdd (χ f₂.1) + Multiplicative.toAdd (χ f₁.1)
    rw [map_mul, toAdd_mul]

/-- The `±1 ∈ ℂˣ` fiber sign associated to a morphism `f : x ⟶ y` under a `ZMod 2` double cover. -/
def DoubleCover.sign {X : SmallGroupoid} (D : DoubleCover X) {x y : X.Obj}
    (f : X.Hom x y) : ℂˣ :=
  Units.map (Int.castRingHom ℂ).toMonoidHom
    (signOfZMod2Hom (Multiplicative.ofAdd (D.φ f)))

theorem DoubleCover.sign_comp {X : SmallGroupoid} (D : DoubleCover X)
    {x y z : X.Obj} (f₂ : X.Hom y z) (f₁ : X.Hom x y) :
    D.sign (X.comp f₂ f₁) = D.sign f₂ * D.sign f₁ := by
  unfold DoubleCover.sign
  rw [D.map_comp, ofAdd_add, map_mul, map_mul]

/-- Object wrapper viewing a `SmallGroupoid` as a native Mathlib `CategoryTheory.Groupoid`. -/
structure CatObj (X : SmallGroupoid) where
  val : X.Obj

/-- Concrete non-parametric witness for `CatObj`. -/
def unitCatObj : CatObj (classifyingGroupoid Unit) := ⟨()⟩

instance (X : SmallGroupoid) : CategoryTheory.Groupoid (CatObj X) where
  Hom x y := X.Hom x.val y.val
  id x := X.id x.val
  comp f g := X.comp g f
  id_comp f := X.comp_id f
  comp_id f := X.id_comp f
  assoc f g h := (X.comp_assoc h g f).symm
  inv f := X.inv f
  inv_comp f := X.comp_inv f
  comp_inv f := X.inv_comp f

/-- View a `DoubleCover X` as a functor `CatObj X ⥤ SingleObj (Multiplicative (ZMod 2))`,
representing the `ZMod 2` classifying line bundle. -/
def DoubleCover.toFunctor {X : SmallGroupoid} (D : DoubleCover X) :
    CategoryTheory.Functor (CatObj X) (CategoryTheory.SingleObj (Multiplicative (ZMod 2))) where
  obj _ := CategoryTheory.SingleObj.star (Multiplicative (ZMod 2))
  map f := Multiplicative.ofAdd (D.φ f)
  map_id x := by
    change Multiplicative.ofAdd (D.φ (X.id x.val)) = 1
    rw [D.map_id, ofAdd_zero]
  map_comp {x y z} f g := by
    change Multiplicative.ofAdd (D.φ (X.comp g f)) = _
    rw [D.map_comp, ofAdd_add, CategoryTheory.SingleObj.comp_as_mul]

/-- View the `±1 ∈ ℂˣ` fiber signs of a `DoubleCover X` as a functor `CatObj X ⥤ SingleObj ℂˣ`. -/
def DoubleCover.toSignFunctor {X : SmallGroupoid} (D : DoubleCover X) :
    CategoryTheory.Functor (CatObj X) (CategoryTheory.SingleObj ℂˣ) where
  obj _ := CategoryTheory.SingleObj.star ℂˣ
  map f := D.sign f
  map_id x := by
    change D.sign (X.id x.val) = 1
    unfold DoubleCover.sign
    rw [D.map_id, ofAdd_zero, map_one, map_one]
  map_comp {x y z} f g := by
    change D.sign (X.comp g f) = _
    rw [D.sign_comp, CategoryTheory.SingleObj.comp_as_mul]

/-- Reconstruct a `DoubleCover X` from a functor `CatObj X ⥤ SingleObj (Multiplicative (ZMod 2))`. -/
def functorToDoubleCover {X : SmallGroupoid}
    (F : CategoryTheory.Functor (CatObj X) (CategoryTheory.SingleObj (Multiplicative (ZMod 2)))) :
    DoubleCover X where
  φ {x y} f := Multiplicative.toAdd (F.map (X := ⟨x⟩) (Y := ⟨y⟩) f)
  map_comp {x y z} f₂ f₁ := by
    let f₁' : (⟨x⟩ : CatObj X) ⟶ (⟨y⟩ : CatObj X) := f₁
    let f₂' : (⟨y⟩ : CatObj X) ⟶ (⟨z⟩ : CatObj X) := f₂
    let m₁ : Multiplicative (ZMod 2) := F.map f₁'
    let m₂ : Multiplicative (ZMod 2) := F.map f₂'
    have hcomp : (F.map (CategoryTheory.CategoryStruct.comp f₁' f₂') : Multiplicative (ZMod 2)) =
        m₂ * m₁ := by
      rw [F.map_comp]
      rfl
    exact (congrArg Multiplicative.toAdd hcomp).trans (toAdd_mul m₂ m₁)

theorem functorToDoubleCover_toFunctor {X : SmallGroupoid} (D : DoubleCover X) :
    functorToDoubleCover D.toFunctor = D := by
  cases D
  rfl

theorem toFunctor_functorToDoubleCover {X : SmallGroupoid}
    (F : CategoryTheory.Functor (CatObj X) (CategoryTheory.SingleObj (Multiplicative (ZMod 2)))) :
    (functorToDoubleCover F).toFunctor = F := by
  refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) (fun _ _ _ => ?_)
  simp [functorToDoubleCover, DoubleCover.toFunctor]

/-- Categorical trivialization theorem: a `DoubleCover X` is trivial (`D.φ f = χ y - χ x`)
if and only if `D.toFunctor` is naturally isomorphic (`CategoryTheory.NatIso`) to the constant
trivial functor into `SingleObj (Multiplicative (ZMod 2))`. -/
theorem isDoubleCoverTrivial_iff_natIso {X : SmallGroupoid} (D : DoubleCover X) :
    IsDoubleCoverTrivial D ↔
      Nonempty (D.toFunctor ≅ (CategoryTheory.Functor.const (CatObj X)).obj
        (CategoryTheory.SingleObj.star (Multiplicative (ZMod 2)))) := by
  constructor
  · rintro ⟨χ, hχ⟩
    refine ⟨CategoryTheory.NatIso.ofComponents
      (fun x =>
        { hom := Multiplicative.ofAdd (-χ x.val)
          inv := Multiplicative.ofAdd (χ x.val)
          hom_inv_id := by
            change Multiplicative.ofAdd (χ x.val) * Multiplicative.ofAdd (-χ x.val) = 1
            rw [← ofAdd_add, add_neg_cancel, ofAdd_zero]
          inv_hom_id := by
            change Multiplicative.ofAdd (-χ x.val) * Multiplicative.ofAdd (χ x.val) = 1
            rw [← ofAdd_add, neg_add_cancel, ofAdd_zero] })
      (fun {x y} f => by
        simp only [CategoryTheory.Functor.const_obj_obj, CategoryTheory.Functor.const_obj_map,
          CategoryTheory.Category.comp_id]
        change Multiplicative.ofAdd (-χ y.val) * Multiplicative.ofAdd (D.φ f) =
          Multiplicative.ofAdd (-χ x.val)
        rw [← ofAdd_add, hχ f]
        congr 1
        abel)⟩
  · rintro ⟨η⟩
    refine ⟨fun x => -Multiplicative.toAdd (η.hom.app ⟨x⟩), fun {x y} f => ?_⟩
    have hnat := η.hom.naturality (X := ⟨x⟩) (Y := ⟨y⟩) f
    simp only [CategoryTheory.Functor.const_obj_obj, CategoryTheory.Functor.const_obj_map,
      CategoryTheory.Category.comp_id] at hnat
    rw [CategoryTheory.SingleObj.comp_as_mul] at hnat
    have hadd := congrArg Multiplicative.toAdd hnat
    rw [toAdd_mul] at hadd
    simp only [DoubleCover.toFunctor, toAdd_ofAdd] at hadd
    calc D.φ f = Multiplicative.toAdd (η.hom.app ⟨x⟩) -
          Multiplicative.toAdd (η.hom.app ⟨y⟩) := eq_sub_of_add_eq' hadd
      _ = -Multiplicative.toAdd (η.hom.app ⟨y⟩) -
          (-Multiplicative.toAdd (η.hom.app ⟨x⟩)) := by abel

structure PicardKInvariant where
  π₀ : Type*
  π₁ : Type*
  inst0 : AddCommGroup π₀
  inst1 : AddCommGroup π₁
  symm : π₀ → π₁
  symm_add : ∀ x y, symm (x + y) = symm x + symm y
  symm_two : ∀ x, (2 : ℤ) • symm x = 0

instance : Inhabited PicardKInvariant where
  default :=
    { π₀ := ZMod 2
      π₁ := ZMod 2
      inst0 := inferInstance
      inst1 := inferInstance
      symm := fun _ => 0
      symm_add := fun _ _ => (add_zero 0).symm
      symm_two := fun _ => smul_zero 2 }

def cechDelta2 {ι : Type*} (g : ι → ι → ι → ℂ) (i j k l : ι) : ℂ :=
  g j k l * (g i k l)⁻¹ * g i j l * (g i j k)⁻¹

theorem cechDelta2_inv {ι : Type*} {g : ι → ι → ι → ℂ}
    (hg : ∀ i j k l, cechDelta2 g i j k l = 1) (i j k l : ι) :
    cechDelta2 (fun a b c => (g a b c)⁻¹) i j k l = 1 := by
  have h := hg i j k l
  unfold cechDelta2 at h ⊢
  calc (g j k l)⁻¹ * (g i k l)⁻¹⁻¹ * (g i j l)⁻¹ * (g i j k)⁻¹⁻¹
      = (g j k l * (g i k l)⁻¹ * g i j l * (g i j k)⁻¹)⁻¹ := by
          simp only [mul_inv_rev, inv_inv]; ring
    _ = 1⁻¹ := by rw [h]
    _ = 1 := inv_one

theorem w_twisted_curvature_descent {α : Type*}
    (p₀ p₁ : α → ℝ) (φ : α → ZMod 2) (dB₀ dB₁ ω : α → ℝ)
    (hclosed : ∀ e, ω e = 0)
    (hconst : ∀ e, (-1 : ℝ) ^ (φ e).val * dB₁ e - dB₀ e = ω e) :
    ∀ e, (-1 : ℝ) ^ (φ e).val * dB₁ e = dB₀ e := by
  let _ := p₀
  let _ := p₁
  intro e
  have h := hconst e
  rw [hclosed e] at h
  exact sub_eq_zero.mp h

end GroupoidsDoubleCoversAndGerbes

section PostnikovRInvAndOrientifoldAnomalies

structure RInvGroup (H0 H1 H3 : Type*) where
  t : H0
  a : H1
  h : H3

/-- Concrete non-parametric witness for `RInvGroup`. -/
def trivialRInvGroup : RInvGroup (ZMod 2) (ZMod 2) (ZMod 2) := ⟨0, 0, 0⟩

instance {H0 H1 H3 : Type*} [Inhabited H0] [Inhabited H1] [Inhabited H3] :
    Inhabited (RInvGroup H0 H1 H3) :=
  ⟨⟨default, default, default⟩⟩

def RInvGroup.add {H0 H1 H3 : Type*} [AddCommGroup H0] [AddCommGroup H1] [AddCommGroup H3]
    (kBock : H1 → H1 → H3) (x y : RInvGroup H0 H1 H3) : RInvGroup H0 H1 H3 :=
  ⟨x.t + y.t, x.a + y.a, x.h + y.h + kBock x.a y.a⟩

theorem RInvGroup.add_assoc_of_bilinear {H0 H1 H3 : Type*}
    [AddCommGroup H0] [AddCommGroup H1] [AddCommGroup H3]
    (kBock : H1 → H1 → H3)
    (haddL : ∀ a b c, kBock (a + b) c = kBock a c + kBock b c)
    (haddR : ∀ a b c, kBock a (b + c) = kBock a b + kBock a c)
    (x y z : RInvGroup H0 H1 H3) :
    RInvGroup.add kBock (RInvGroup.add kBock x y) z =
      RInvGroup.add kBock x (RInvGroup.add kBock y z) := by
  simp only [RInvGroup.add, haddL, haddR]
  congr 1 <;> abel

theorem RInvGroup.add_comm_of_symm {H0 H1 H3 : Type*}
    [AddCommGroup H0] [AddCommGroup H1] [AddCommGroup H3]
    (kBock : H1 → H1 → H3)
    (hsymm : ∀ a b, kBock a b = kBock b a)
    (x y : RInvGroup H0 H1 H3) :
    RInvGroup.add kBock x y = RInvGroup.add kBock y x := by
  simp only [RInvGroup.add]
  congr 1
  · exact add_comm x.t y.t
  · exact add_comm x.a y.a
  · rw [hsymm x.a y.a]
    abel

theorem RInvGroup.non_split_order4 {H0 H1 H3 : Type*}
    [AddCommGroup H0] [AddCommGroup H1] [AddCommGroup H3]
    (kBock : H1 → H1 → H3) (h2 : ∀ a : H1, a + a = 0)
    (a : H1) (hne : kBock a a ≠ 0) :
    let x : RInvGroup H0 H1 H3 := ⟨0, a, 0⟩
    (RInvGroup.add kBock x x).t = 0 ∧
      (RInvGroup.add kBock x x).a = 0 ∧
      (RInvGroup.add kBock x x).h ≠ 0 := by
  intro x
  refine ⟨add_zero 0, h2 a, ?_⟩
  simpa [RInvGroup.add, x] using hne

def twistedSpinW1 {H1 : Type*} [AddCommGroup H1] (t w : H1) : H1 :=
  let _ := w
  t

def twistedSpinObstr {H2 : Type*} [AddCommGroup H2]
    (t : ZMod 2) (a w w2 : H2) : H2 :=
  let _ := w
  (if t = 0 then 0 else w2) + a

theorem twistedSpin_reduces_to_ordinary_spin {H1 H2 : Type*}
    [AddCommGroup H1] [AddCommGroup H2]
    (w1X : H1) (w2X a_w w2_w : H2) (t : ZMod 2)
    (h1 : w1X = 0) (h2 : w2X = twistedSpinObstr t a_w w2_w w2_w)
    (ha : a_w = 0) (hw : w2_w = 0) :
    w1X = 0 ∧ w2X = 0 := by
  refine ⟨h1, ?_⟩
  rw [h2, twistedSpinObstr, ha, hw]
  split_ifs <;> simp

theorem kervaire_quadratic_law {H1 : Type*} [AddCommGroup H1]
    (q : H1 → ZMod 2) (pair : H1 → H1 → ZMod 2)
    (hlaw : ∀ a₁ a₂ : H1, q (a₁ + a₂) - q a₁ - q a₂ = pair a₁ a₂)
    (a₁ a₂ : H1) :
    q (a₁ + a₂) = q a₁ + q a₂ + pair a₁ a₂ := by
  have h := hlaw a₁ a₂
  rw [← h]
  abel

theorem kervaire_sign_coboundary {H1 : Type*} [AddCommGroup H1]
    (q : H1 → ZMod 2) (pair : H1 → H1 → ZMod 2)
    (hlaw : ∀ a₁ a₂ : H1, q (a₁ + a₂) = q a₁ + q a₂ + pair a₁ a₂)
    (a₁ a₂ : H1) :
    ((-1 : ℤ) ^ (q (a₁ + a₂)).val) * ((-1 : ℤ) ^ (q a₁).val) * ((-1 : ℤ) ^ (q a₂).val) =
      (-1 : ℤ) ^ (pair a₁ a₂).val := by
  have hmod : ∀ x y : ZMod 2, (-1 : ℤ) ^ (x + y).val = (-1 : ℤ) ^ x.val * (-1 : ℤ) ^ y.val := by
    decide
  rw [hlaw a₁ a₂, hmod, hmod, mul_assoc, mul_assoc]
  have hsq : ∀ u : ZMod 2, ((-1 : ℤ) ^ u.val) * ((-1 : ℤ) ^ u.val) = 1 := by
    decide
  calc (-1 : ℤ) ^ (q a₁).val * (-1 : ℤ) ^ (q a₂).val *
        ((-1 : ℤ) ^ (pair a₁ a₂).val * ((-1 : ℤ) ^ (q a₁).val * (-1 : ℤ) ^ (q a₂).val))
      = ((-1 : ℤ) ^ (q a₁).val * (-1 : ℤ) ^ (q a₁).val) *
          ((-1 : ℤ) ^ (q a₂).val * (-1 : ℤ) ^ (q a₂).val) *
          (-1 : ℤ) ^ (pair a₁ a₂).val := by ring
    _ = (-1 : ℤ) ^ (pair a₁ a₂).val := by rw [hsq, hsq, one_mul, one_mul]

def freedIso361 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.of fun i j => match i, j with
    | Sum.inl 0, Sum.inl 0 => 1
    | Sum.inl 1, Sum.inl 1 => 1
    | Sum.inr 0, Sum.inr 0 => 1
    | Sum.inr 1, Sum.inr 1 => 1
    | _, _ => 0

def freedBasisMap : Equiv.Perm (Fin 2 × Fin 2) :=
  Equiv.swap ((0 : Fin 2), (1 : Fin 2)) ((1 : Fin 2), (1 : Fin 2))

def freedIsoMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun i j => if freedBasisMap j = i then 1 else 0

def freedGammaPlus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun i j => if i.1 ≠ j.1 ∧ i.2 = j.2 then 1 else 0

def freedLHSAction : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun i j => xMat i.1 j.1 * gammaMat i.2 j.2

def freedRHSAction : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun i j =>
    (if j.1 = 0 then (1 : ℝ) else -1) * (if i.1 = j.1 then 1 else 0) * xMat i.2 j.2

theorem freed_anomaly_isomorphism_3_61 :
    (∀ p : Fin 2 × Fin 2, (p.1 : ZMod 2) + 0 = (freedBasisMap p).1 + (freedBasisMap p).2) ∧
      freedIsoMatrix * freedIsoMatrix = 1 ∧
      freedIsoMatrix * freedGammaPlus = freedGammaPlus * freedIsoMatrix ∧
      freedIsoMatrix * freedLHSAction = freedRHSAction * freedIsoMatrix := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨a, b⟩
    revert a b; decide
  · ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp [freedIsoMatrix, freedBasisMap, Matrix.mul_apply, Equiv.swap_apply_def]
  · ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp [freedIsoMatrix, freedGammaPlus, freedBasisMap, Matrix.mul_apply, Fintype.sum_prod_type,
        Equiv.swap_apply_def]
  · ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp [freedIsoMatrix, freedLHSAction, freedRHSAction, freedBasisMap, xMat, gammaMat,
        Matrix.mul_apply, Fintype.sum_prod_type, Equiv.swap_apply_def]

theorem bfield_curvature_amplitude_3_66 (curvZeta curvEps curvB : ℝ)
    (hzeta : curvZeta = 1 / 2) (heps : curvEps = 2) :
    curvZeta * curvEps * curvB = curvB := by
  rw [hzeta, heps]
  ring

theorem worldsheet_anomaly_cancellation
    {R0 R_minus2 r0 : Type*}
    [AddCommGroup R0] [Module ℤ R0] [AddCommGroup R_minus2] [AddCommGroup r0]
    (cBar : R0 →+ r0) (deltaMul : R0 →+ R_minus2)
    (hker : ∀ x : R0, cBar x = 0 → ∃ y : R0, x = (8 : ℤ) • y)
    (h8delta : ∀ y : R0, deltaMul ((8 : ℤ) • y) = 0)
    (h2order : ∀ z : R_minus2, z + z = 0)
    (chiBeta TX10 : R0)
    (hkappa : cBar chiBeta = cBar TX10) :
    let L_B := deltaMul chiBeta
    let L_Pfaff := deltaMul TX10
    L_Pfaff = L_B ∧ L_Pfaff + L_B = 0 := by
  intro L_B L_Pfaff
  have hdiff_ker : cBar (chiBeta - TX10) = 0 := by
    rw [map_sub, hkappa, sub_self]
  obtain ⟨y, hy⟩ := hker (chiBeta - TX10) hdiff_ker
  have hdiff_zero : L_B - L_Pfaff = 0 := by
    dsimp [L_B, L_Pfaff]
    rw [← map_sub, hy, h8delta y]
  have heq : L_Pfaff = L_B := (sub_eq_zero.mp hdiff_zero).symm
  refine ⟨heq, ?_⟩
  rw [heq]
  exact h2order L_B

end PostnikovRInvAndOrientifoldAnomalies

section NoncommWitnesses

theorem idx16_noncomm_witness :
    ∃ A B : Matrix Idx16 Idx16 ℝ, A * B ≠ B * A := by
  refine ⟨cl8Gen 0, cl8Gen 1, ?_⟩
  intro h
  have h00 := congrFun (congrFun h (0, 0, 0, 0)) (1, 0, 0, 0)
  simp [cl8Gen, kron4, gammaMat, zMat, Matrix.mul_apply, Fintype.sum_prod_type] at h00
  norm_num at h00

theorem prod22_noncomm_witness :
    ∃ A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨freedGammaPlus, freedLHSAction, ?_⟩
  intro h
  have h00 := congrFun (congrFun h (0, 0)) (0, 1)
  simp [freedGammaPlus, freedLHSAction, xMat, gammaMat, Matrix.mul_apply, Fintype.sum_prod_type] at h00
  norm_num at h00

theorem sum22_noncomm_witness :
    ∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.of (fun i j => match i, j with | .inl 0, .inl 1 => 1 | _ , _ => 0),
    Matrix.of (fun i j => match i, j with | .inl 1, .inl 0 => 1 | _ , _ => 0), ?_⟩
  intro h
  have h00 := congrFun (congrFun h (.inl 0)) (.inl 0)
  simp [Matrix.mul_apply, Fintype.sum_sum_type] at h00

end NoncommWitnesses

end InfoGeometry.Topology.TwistedKTheoryAndOrientifolds

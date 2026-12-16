/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite point counting and the determinant of a two-by-two matrix

Finite types up to bijection have additive monoid ℕ under disjoint union.
We complete this monoid and evaluate virtual classes in ℤ. All classes below
are classes of finite sets. No Grothendieck ring of varieties is assumed.

The residual parameter of a kernel vector for the matrix below is a single
scalar annihilated by its determinant. This gives a count over every prime field.
-/

namespace InfoGeometry.Arithmetic.PointCount

open Algebra

noncomputable section

/-- Additive group completion of finite cardinalities. -/
abbrev Virtual := GrothendieckAddGroup ℕ

/-- Class of a finite type under disjoint union. -/
def finiteClass (X : Type*) [Fintype X] : Virtual :=
  GrothendieckAddGroup.of (Fintype.card X)

/-- The additive extension of cardinality. -/
def count : Virtual →+ ℤ :=
  GrothendieckAddGroup.lift (Nat.castRingHom ℤ).toAddMonoidHom

theorem count_finiteClass (X : Type*) [Fintype X] :
    count (finiteClass X) = (Fintype.card X : ℤ) := by
  exact DFunLike.congr_fun
    (GrothendieckAddGroup.lift.symm_apply_apply (Nat.castRingHom ℤ).toAddMonoidHom)
    (Fintype.card X)

theorem finiteClass_congr {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) :
    finiteClass X = finiteClass Y := by
  unfold finiteClass
  rw [Fintype.card_congr e]

theorem finiteClass_sum (X Y : Type*) [Fintype X] [Fintype Y] :
    finiteClass (X ⊕ Y) = finiteClass X + finiteClass Y := by
  unfold finiteClass
  rw [Fintype.card_sum, map_add]

/-- Cutting a finite set along any decidable predicate preserves its class. -/
theorem scissors {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] :
    finiteClass X = finiteClass {x // P x} + finiteClass {x // ¬ P x} :=
  (finiteClass_congr (Equiv.sumCompl P)).symm.trans (finiteClass_sum _ _)

theorem count_prod (X Y : Type*) [Fintype X] [Fintype Y] :
    count (finiteClass (X × Y)) = count (finiteClass X) * count (finiteClass Y) := by
  simp only [count_finiteClass, Fintype.card_prod, Nat.cast_mul]

/-- Bilinear expansion of the product of two differences of finite types. -/
theorem count_virtual_product (X Y Z W : Type*)
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] :
    count (finiteClass ((X × Z) ⊕ (Y × W)) - finiteClass ((X × W) ⊕ (Y × Z))) =
      count (finiteClass X - finiteClass Y) * count (finiteClass Z - finiteClass W) := by
  simp only [finiteClass_sum, map_sub, map_add, count_prod]
  ring

theorem count_binary_words (n : ℕ) :
    count (finiteClass (Fin n → Bool)) = (2 : ℤ) ^ n := by
  simp [count_finiteClass]

section Matrix

variable {R : Type*} [CommRing R]

/-- Subtracting the first row from the second reveals the parameter. -/
def hiddenMatrix (d : R) : Matrix (Fin 2) (Fin 2) R := !![1, 1; 1, 1 + d]

theorem hidden_det (d : R) : (hiddenMatrix d).det = d := by
  simp [hiddenMatrix, Matrix.det_fin_two]

/-- The entry (0,1) witnesses failure of commutation for distinct parameters. -/
theorem hiddenMatrix_noncomm (a b : R) (h : a ≠ b) :
    hiddenMatrix a * hiddenMatrix b ≠ hiddenMatrix b * hiddenMatrix a := by
  intro heq
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) heq
  apply h
  simpa [hiddenMatrix, Matrix.mul_apply, Fin.sum_univ_two] using h01.symm

/-- Uniform witnesses over every nontrivial base, including characteristic two. -/
theorem exists_noncommuting [Nontrivial R] :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, A * B ≠ B * A :=
  ⟨hiddenMatrix 0, hiddenMatrix 1, hiddenMatrix_noncomm _ _ zero_ne_one⟩

/-- The second coordinate determines the first and is killed by the parameter. -/
theorem mem_kernel_iff (d : R) (v : Fin 2 → R) :
    (hiddenMatrix d).mulVec v = 0 ↔ v 0 = -v 1 ∧ d * v 1 = 0 := by
  constructor
  · intro h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    simp [hiddenMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_mul, ← add_assoc]
      at h₀ h₁
    exact ⟨eq_neg_of_add_eq_zero_left h₀, by simpa [h₀] using h₁⟩
  · rintro ⟨h₀, h₁⟩
    funext i
    fin_cases i <;>
      simp [hiddenMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_mul, h₀, h₁]

/-- Kernel as the annihilator of the determinant, valid also over rings with zero divisors. -/
def kernelEquiv (d : R) :
    {v : Fin 2 → R // (hiddenMatrix d).mulVec v = 0} ≃ {t : R // d * t = 0} where
  toFun v := ⟨v.val 1, ((mem_kernel_iff d v.val).mp v.property).2⟩
  invFun t := ⟨![-t.val, t.val], (mem_kernel_iff d _).mpr ⟨rfl, t.property⟩⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    fin_cases i
    · exact ((mem_kernel_iff d v.val).mp v.property).1.symm
    · rfl
  right_inv _ := rfl

end Matrix

/-- The actual set of kernel vectors after reduction modulo p. -/
abbrev Fiber (p D : ℕ) := {v : Fin 2 → ZMod p // (hiddenMatrix (D : ZMod p)).mulVec v = 0}

theorem det_zero_iff (p D : ℕ) :
    (hiddenMatrix (D : ZMod p)).det = 0 ↔ p ∣ D := by
  rw [hidden_det, ZMod.natCast_eq_zero_iff]

theorem kernel_count (p D : ℕ) [Fact (Nat.Prime p)] :
    Fintype.card (Fiber p D) = if p ∣ D then p else 1 := by
  unfold Fiber
  rw [Fintype.card_congr (kernelEquiv (D : ZMod p))]
  by_cases h : p ∣ D
  · rw [ite_eq_left h]
    have hz := (ZMod.natCast_eq_zero_iff D p).mpr h
    exact (Fintype.card_congr
      (Equiv.subtypeUnivEquiv (p := fun t : ZMod p => (D : ZMod p) * t = 0)
        (fun t => by rw [hz, zero_mul]))).trans (ZMod.card p)
  · rw [ite_eq_right h]
    have hn := mt (ZMod.natCast_eq_zero_iff D p).mp h
    refine Fintype.card_eq_one_iff.mpr ⟨⟨0, mul_zero _⟩, ?_⟩
    intro t
    exact Subtype.ext ((mul_eq_zero.mp t.property).resolve_left hn)

/-- The zero vector contributes one point in every fiber. -/
theorem kernel_excess_ne_zero_iff (p D : ℕ) [hp : Fact (Nat.Prime p)] :
    count (finiteClass (Fiber p D) - finiteClass Unit) ≠ 0 ↔ p ∣ D := by
  rw [map_sub, count_finiteClass, count_finiteClass, kernel_count, Fintype.card_unit]
  by_cases h : p ∣ D
  · rw [ite_eq_left h, Nat.cast_one, sub_ne_zero]
    exact iff_of_true (ne_of_gt (Nat.one_lt_cast.mpr hp.out.one_lt)) h
  · simp [h]

/-- Replicating the fiber over each finite binary address multiplies its excess by 2^n. -/
theorem binary_kernel_excess (p D n : ℕ) [Fact (Nat.Prime p)] :
    count (finiteClass ((Fin n → Bool) × Fiber p D) - finiteClass (Fin n → Bool)) =
      (2 : ℤ) ^ n * ((↑(if p ∣ D then p else 1) : ℤ) - 1) := by
  rw [map_sub, count_prod, count_binary_words, count_finiteClass, kernel_count, mul_sub, mul_one]

end

end InfoGeometry.Arithmetic.PointCount

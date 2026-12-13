/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.SkewAdjoint
import InfoGeometry.Clifford.O55SymmetricBlockGrading
import InfoGeometry.Orthogonal.O55D5RootMultigrading
import InfoGeometry.Orthogonal.O55WittRootRepresentation
import InfoGeometry.Orthogonal.O55RealWittForm
import InfoGeometry.Canonical.O55OrthogonalLieCarrier

noncomputable section
set_option autoImplicit false

namespace InfoGeometry.Orthogonal.O55CartanClassification

open scoped Matrix InnerProductSpace
open Matrix
open InfoGeometry.Clifford.O55SymmetricBlockGrading
open InfoGeometry.Orthogonal.O55D5
open InfoGeometry.Orthogonal.O55Witt
open InfoGeometry.Orthogonal.O55Real
open InfoGeometry.Canonical.O55Representation

local instance : LieRing Mat55 := LieRing.ofAssociativeRing
local instance : LieAlgebra ℝ Mat55 := LieAlgebra.ofAssociativeAlgebra
local instance : LieRing RealMat10 := LieRing.ofAssociativeRing
local instance : LieAlgebra ℝ RealMat10 := LieAlgebra.ofAssociativeAlgebra
local instance : LieRing O55Matrix := LieRing.ofAssociativeRing
local instance : LieAlgebra ℝ O55Matrix := LieAlgebra.ofAssociativeAlgebra

/-! ## Native Lie subalgebra `so(5,5)` on `Mat55` and its `ℤ₂` block grading -/

/-- The split orthogonal Lie algebra `so(5,5)` on `Mat55` as Mathlib's skew-adjoint
matrix Lie subalgebra for `splitMetric`. -/
def so55Mat55 : LieSubalgebra ℝ Mat55 :=
  skewAdjointMatricesLieSubalgebra splitMetric

theorem mem_so55Mat55_iff (X : Mat55) : X ∈ so55Mat55 ↔ IsO55Lie X := by
  rw [so55Mat55, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change Xᵀ * splitMetric = splitMetric * (-X) ↔ Xᵀ * splitMetric + splitMetric * X = 0
  constructor
  · intro h
    rw [h, mul_neg, neg_add_cancel]
  · intro h
    simpa [mul_neg] using eq_neg_of_add_eq_zero_left h

theorem mem_so55Mat55_fromBlocks (A B C D : Matrix (Fin 5) (Fin 5) ℝ) :
    Matrix.fromBlocks A B C D ∈ so55Mat55 ↔ Aᵀ + A = 0 ∧ Dᵀ + D = 0 ∧ C = Bᵀ := by
  rw [mem_so55Mat55_iff, IsO55Lie, splitMetric, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨hA, hBC, hCB, hD⟩
    refine ⟨hA, ?_, ?_⟩
    · have hD' := congrArg Neg.neg hD
      simpa [add_comm] using hD'
    · exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hCB)).symm
  · rintro ⟨hA, hD, hC⟩
    subst hC
    refine ⟨hA, ?_, ?_, ?_⟩
    · simp
    · simp
    · calc
        -Dᵀ + -D = -(Dᵀ + D) := by abel
        _ = 0 := by rw [hD, neg_zero]

theorem isO55Even_iff_fromBlocks (A B C D : Matrix (Fin 5) (Fin 5) ℝ) :
    IsO55Even (Matrix.fromBlocks A B C D) ↔
      (Aᵀ + A = 0 ∧ Dᵀ + D = 0 ∧ B = 0 ∧ C = 0) := by
  rw [IsO55Even, ← mem_so55Mat55_iff, mem_so55Mat55_fromBlocks, IsEven, cartanInvolution,
    splitMetric, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, neg_neg, Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨⟨hA, hD, hC⟩, ⟨_, hB, _, _⟩⟩
    have hB0 : B = 0 := by
      ext i j
      have hij := congrFun (congrFun hB i) j
      simp only [Matrix.neg_apply, Matrix.zero_apply] at hij ⊢
      linarith
    have hC0 : C = 0 := by rw [hC, hB0, Matrix.transpose_zero]
    exact ⟨hA, hD, hB0, hC0⟩
  · rintro ⟨hA, hD, hB0, hC0⟩
    subst hB0 hC0
    refine ⟨⟨hA, hD, by simp⟩, by simp⟩

theorem isO55Odd_iff_fromBlocks (A B C D : Matrix (Fin 5) (Fin 5) ℝ) :
    IsO55Odd (Matrix.fromBlocks A B C D) ↔ (A = 0 ∧ D = 0 ∧ C = Bᵀ) := by
  rw [IsO55Odd, ← mem_so55Mat55_iff, mem_so55Mat55_fromBlocks, IsOdd, cartanInvolution,
    splitMetric, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, neg_neg,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨⟨_, _, hC⟩, ⟨hA, _, _, hD⟩⟩
    have hA0 : A = 0 := by
      ext i j
      have hij := congrFun (congrFun hA i) j
      simp only [Matrix.neg_apply, Matrix.zero_apply] at hij ⊢
      linarith
    have hD0 : D = 0 := by
      ext i j
      have hij := congrFun (congrFun hD i) j
      simp only [Matrix.neg_apply, Matrix.zero_apply] at hij ⊢
      linarith
    exact ⟨hA0, hD0, hC⟩
  · rintro ⟨hA0, hD0, hC⟩
    subst hA0 hD0 hC
    refine ⟨⟨by simp, by simp, rfl⟩, by simp⟩

theorem isO55Even_transpose {X : Mat55} (hX : IsO55Even X) : Xᵀ = -X := by
  have h1 : Xᵀ * splitMetric = -(splitMetric * X) :=
    eq_neg_of_add_eq_zero_left hX.1
  have h2 : splitMetric * X * splitMetric = X := hX.2
  calc
    Xᵀ = Xᵀ * (splitMetric * splitMetric) := by rw [splitMetric_sq, mul_one]
    _ = (Xᵀ * splitMetric) * splitMetric := by rw [mul_assoc]
    _ = -(splitMetric * X * splitMetric) := by rw [h1, neg_mul]
    _ = -X := by rw [h2]

theorem isO55Odd_transpose {X : Mat55} (hX : IsO55Odd X) : Xᵀ = X := by
  have h1 : Xᵀ * splitMetric = -(splitMetric * X) :=
    eq_neg_of_add_eq_zero_left hX.1
  have h2 : splitMetric * X * splitMetric = -X := hX.2
  calc
    Xᵀ = Xᵀ * (splitMetric * splitMetric) := by rw [splitMetric_sq, mul_one]
    _ = (Xᵀ * splitMetric) * splitMetric := by rw [mul_assoc]
    _ = -(splitMetric * X * splitMetric) := by rw [h1, neg_mul]
    _ = X := by rw [h2, neg_neg]

/-- The compact subalgebra `so(5) × so(5) ⊂ so(5,5)` as a Mathlib `LieSubalgebra`. -/
def so55EvenSubalgebra : LieSubalgebra ℝ so55Mat55 where
  carrier := {X | IsO55Even X.1}
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · simp [IsO55Lie]
    · simp [IsEven, cartanInvolution]
  add_mem' := by
    intro X Y hX hY
    refine ⟨(so55Mat55.add_mem X.2 Y.2 |> (mem_so55Mat55_iff _).mp), ?_⟩
    change cartanInvolution (X.1 + Y.1) = X.1 + Y.1
    rw [cartanInvolution_add, hX.2, hY.2]
  smul_mem' := by
    intro c X hX
    refine ⟨(so55Mat55.smul_mem c X.2 |> (mem_so55Mat55_iff _).mp), ?_⟩
    change cartanInvolution (c • X.1) = c • X.1
    unfold cartanInvolution
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (c • ·) hX.2
  lie_mem' := by
    intro X Y hX hY
    exact o55_even_even hX hY

/-! ## Split boosts `H10`, compact block rotations `rotPlus`/`rotMinus`, and Cartan family -/

/-- The `10 × 10` split boost Cartan generator along axis `k : Fin 5` in `Mat55`. -/
def H10 (k : Fin 5) : Mat55 :=
  Matrix.fromBlocks 0 (Matrix.single k k (1 : ℝ)) (Matrix.single k k (1 : ℝ)) 0

/-- Linear combination of the five split boost generators. -/
def cartanH (h : Fin 5 → ℝ) : Mat55 :=
  ∑ k : Fin 5, h k • H10 k

/-- Infinitesimal `so(2)` rotation in the positive 5-block `(a, b)`. -/
def rotPlus (a b : Fin 5) : Mat55 :=
  Matrix.fromBlocks (Matrix.single a b (1 : ℝ) - Matrix.single b a (1 : ℝ)) 0 0 0

/-- Infinitesimal `so(2)` rotation in the negative 5-block `(a, b)`. -/
def rotMinus (a b : Fin 5) : Mat55 :=
  Matrix.fromBlocks 0 0 0 (Matrix.single a b (1 : ℝ) - Matrix.single b a (1 : ℝ))

theorem H10_isO55Odd (k : Fin 5) : IsO55Odd (H10 k) := by
  rw [H10, isO55Odd_iff_fromBlocks]
  refine ⟨rfl, rfl, ?_⟩
  simp

theorem H10_mem_so55 (k : Fin 5) : H10 k ∈ so55Mat55 :=
  (mem_so55Mat55_iff _).mpr (H10_isO55Odd k).1

theorem H10_transpose (k : Fin 5) : (H10 k)ᵀ = H10 k :=
  isO55Odd_transpose (H10_isO55Odd k)

theorem cartanH_mem_so55 (h : Fin 5 → ℝ) : cartanH h ∈ so55Mat55 :=
  so55Mat55.sum_mem fun k _ => so55Mat55.smul_mem (h k) (H10_mem_so55 k)

theorem cartanH_isO55Odd (h : Fin 5 → ℝ) : IsO55Odd (cartanH h) := by
  refine ⟨(mem_so55Mat55_iff _).mp (cartanH_mem_so55 h), ?_⟩
  rw [cartanH, IsOdd]
  unfold cartanInvolution
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.mul_smul, Matrix.smul_mul]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : splitMetric * H10 k * splitMetric = -H10 k := (H10_isO55Odd k).2
  rw [hk, smul_neg]

theorem rotPlus_isO55Even (a b : Fin 5) : IsO55Even (rotPlus a b) := by
  rw [rotPlus, isO55Even_iff_fromBlocks]
  refine ⟨?_, by simp, rfl, rfl⟩
  simp [Matrix.transpose_sub, Matrix.transpose_single]

theorem rotPlus_mem_so55 (a b : Fin 5) : rotPlus a b ∈ so55Mat55 :=
  (mem_so55Mat55_iff _).mpr (rotPlus_isO55Even a b).1

theorem rotMinus_isO55Even (a b : Fin 5) : IsO55Even (rotMinus a b) := by
  rw [rotMinus, isO55Even_iff_fromBlocks]
  refine ⟨by simp, ?_, rfl, rfl⟩
  simp [Matrix.transpose_sub, Matrix.transpose_single]

theorem rotMinus_mem_so55 (a b : Fin 5) : rotMinus a b ∈ so55Mat55 :=
  (mem_so55Mat55_iff _).mpr (rotMinus_isO55Even a b).1

theorem H10_mul_of_ne {i j : Fin 5} (hij : i ≠ j) : H10 i * H10 j = 0 := by
  rw [H10, H10, Matrix.fromBlocks_multiply]
  simp [hij]

theorem H10_comm (i j : Fin 5) : ⁅H10 i, H10 j⁆ = 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · change H10 i * H10 j - H10 j * H10 i = 0
    rw [H10_mul_of_ne hij, H10_mul_of_ne (Ne.symm hij), sub_zero]

theorem rotPlus_H10_noncomm :
    let R := rotPlus 0 1
    let H := H10 0
    R * H ≠ H * R := by
  dsimp only
  intro h
  have h1 := congrFun (congrFun h (Sum.inl 1)) (Sum.inr 0)
  simp [rotPlus, H10, Matrix.mul_apply, Matrix.fromBlocks, Matrix.single_apply,
    Fintype.sum_sum_type] at h1

theorem matrix5_noncomm :
    ∃ A B : Matrix (Fin 5) (Fin 5) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 (1 : ℝ), Matrix.single 1 0 (1 : ℝ), ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00

theorem rotPlus_rotMinus_comm (a b c d : Fin 5) : ⁅rotPlus a b, rotMinus c d⁆ = 0 := by
  change rotPlus a b * rotMinus c d - rotMinus c d * rotPlus a b = 0
  rw [rotPlus, rotMinus, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

theorem rotPlus_H10_comm_of_ne {a b k : Fin 5} (ha : k ≠ a) (hb : k ≠ b) :
    ⁅rotPlus a b, H10 k⁆ = 0 := by
  change rotPlus a b * H10 k - H10 k * rotPlus a b = 0
  rw [rotPlus, H10, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [sub_mul, mul_sub, ha, hb, ha.symm, hb.symm]

theorem rotMinus_H10_comm_of_ne {a b k : Fin 5} (ha : k ≠ a) (hb : k ≠ b) :
    ⁅rotMinus a b, H10 k⁆ = 0 := by
  change rotMinus a b * H10 k - H10 k * rotMinus a b = 0
  rw [rotMinus, H10, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [sub_mul, mul_sub, ha, hb, ha.symm, hb.symm]

theorem rotPlus_comm_disjoint {a b c d : Fin 5}
    (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) :
    ⁅rotPlus a b, rotPlus c d⁆ = 0 := by
  change rotPlus a b * rotPlus c d - rotPlus c d * rotPlus a b = 0
  rw [rotPlus, rotPlus, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [sub_mul, mul_sub, h1, h2, h3, h4, h1.symm, h2.symm, h3.symm, h4.symm]

theorem rotMinus_comm_disjoint {a b c d : Fin 5}
    (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) :
    ⁅rotMinus a b, rotMinus c d⁆ = 0 := by
  change rotMinus a b * rotMinus c d - rotMinus c d * rotMinus a b = 0
  rw [rotMinus, rotMinus, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [sub_mul, mul_sub, h1, h2, h3, h4, h1.symm, h2.symm, h3.symm, h4.symm]

theorem loxodromic_pair_comm (a b : Fin 5) :
    ⁅rotPlus a b + rotMinus a b, H10 a + H10 b⁆ = 0 := by
  by_cases hab : a = b
  · subst hab
    simp [rotPlus, rotMinus]
  · change (rotPlus a b + rotMinus a b) * (H10 a + H10 b) -
        (H10 a + H10 b) * (rotPlus a b + rotMinus a b) = 0
    rw [rotPlus, rotMinus, H10, H10, Matrix.fromBlocks_add, Matrix.fromBlocks_add,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [add_mul, mul_add, sub_mul, mul_sub, hab, Ne.symm hab]
    ext p q
    rcases p with p | p <;> rcases q with q | q <;>
      simp [Matrix.fromBlocks, sub_eq_add_neg, add_comm]

/-- Helper to package an element of `so55Mat55` cleanly. -/
private def mkSo55 (X : Mat55) (hX : X ∈ so55Mat55) : so55Mat55 := ⟨X, hX⟩

/-- The `5` generators of the Cartan subalgebra with `c` compact and `5 - c` boost
generators (`c : Fin 5`), using Sugiura's loxodromic `so(2,2)` pairs for `c = 1, 3`. -/
def cartanGen (c : Fin 5) : Fin 5 → so55Mat55 :=
  match c with
  | ⟨0, _⟩ => ![mkSo55 (H10 0) (H10_mem_so55 0), mkSo55 (H10 1) (H10_mem_so55 1),
      mkSo55 (H10 2) (H10_mem_so55 2), mkSo55 (H10 3) (H10_mem_so55 3),
      mkSo55 (H10 4) (H10_mem_so55 4)]
  | ⟨1, _⟩ => ![mkSo55 (rotPlus 0 1 + rotMinus 0 1)
        (so55Mat55.add_mem (rotPlus_mem_so55 0 1) (rotMinus_mem_so55 0 1)),
      mkSo55 (H10 0 + H10 1) (so55Mat55.add_mem (H10_mem_so55 0) (H10_mem_so55 1)),
      mkSo55 (H10 2) (H10_mem_so55 2), mkSo55 (H10 3) (H10_mem_so55 3),
      mkSo55 (H10 4) (H10_mem_so55 4)]
  | ⟨2, _⟩ => ![mkSo55 (rotPlus 0 1) (rotPlus_mem_so55 0 1),
      mkSo55 (rotMinus 0 1) (rotMinus_mem_so55 0 1),
      mkSo55 (H10 2) (H10_mem_so55 2), mkSo55 (H10 3) (H10_mem_so55 3),
      mkSo55 (H10 4) (H10_mem_so55 4)]
  | ⟨3, _⟩ => ![mkSo55 (rotPlus 0 1) (rotPlus_mem_so55 0 1),
      mkSo55 (rotMinus 0 1) (rotMinus_mem_so55 0 1),
      mkSo55 (rotPlus 2 3 + rotMinus 2 3)
        (so55Mat55.add_mem (rotPlus_mem_so55 2 3) (rotMinus_mem_so55 2 3)),
      mkSo55 (H10 2 + H10 3) (so55Mat55.add_mem (H10_mem_so55 2) (H10_mem_so55 3)),
      mkSo55 (H10 4) (H10_mem_so55 4)]
  | ⟨4, _⟩ => ![mkSo55 (rotPlus 0 1) (rotPlus_mem_so55 0 1),
      mkSo55 (rotMinus 0 1) (rotMinus_mem_so55 0 1),
      mkSo55 (rotPlus 2 3) (rotPlus_mem_so55 2 3),
      mkSo55 (rotMinus 2 3) (rotMinus_mem_so55 2 3),
      mkSo55 (H10 4) (H10_mem_so55 4)]

/-- Rank-5 Cartan subalgebra family indexed by `c : Fin 5` compact generators. -/
def cartanFamily (c : Fin 5) : LieSubalgebra ℝ so55Mat55 :=
  LieSubalgebra.lieSpan ℝ so55Mat55 (Set.range (cartanGen c))

/-- The split rank-5 Cartan subalgebra (`0` compact, `5` boosts). -/
def hSplit : LieSubalgebra ℝ so55Mat55 := cartanFamily 0

/-- The maximally compact rank-5 Cartan subalgebra (`4` compact, `1` boost). -/
def hComp : LieSubalgebra ℝ so55Mat55 := cartanFamily 4

private theorem isO55Even_add {X Y : Mat55} (hX : IsO55Even X) (hY : IsO55Even Y) :
    IsO55Even (X + Y) := by
  refine ⟨(mem_so55Mat55_iff _).mp (so55Mat55.add_mem ((mem_so55Mat55_iff _).mpr hX.1)
    ((mem_so55Mat55_iff _).mpr hY.1)), ?_⟩
  rw [IsEven, cartanInvolution_add, hX.2, hY.2]

private theorem isO55Odd_add {X Y : Mat55} (hX : IsO55Odd X) (hY : IsO55Odd Y) :
    IsO55Odd (X + Y) := by
  refine ⟨(mem_so55Mat55_iff _).mp (so55Mat55.add_mem ((mem_so55Mat55_iff _).mpr hX.1)
    ((mem_so55Mat55_iff _).mpr hY.1)), ?_⟩
  rw [IsOdd, cartanInvolution_add, hX.2, hY.2]
  abel

theorem cartanGen_isO55Even_lt (c i : Fin 5) (h : i.val < c.val) :
    IsO55Even (cartanGen c i).1 := by
  fin_cases c <;> fin_cases i <;> simp at h
  · exact isO55Even_add (rotPlus_isO55Even 0 1) (rotMinus_isO55Even 0 1)
  · exact rotPlus_isO55Even 0 1
  · exact rotMinus_isO55Even 0 1
  · exact rotPlus_isO55Even 0 1
  · exact rotMinus_isO55Even 0 1
  · exact isO55Even_add (rotPlus_isO55Even 2 3) (rotMinus_isO55Even 2 3)
  · exact rotPlus_isO55Even 0 1
  · exact rotMinus_isO55Even 0 1
  · exact rotPlus_isO55Even 2 3
  · exact rotMinus_isO55Even 2 3

theorem cartanGen_isO55Odd_ge (c i : Fin 5) (h : c.val ≤ i.val) :
    IsO55Odd (cartanGen c i).1 := by
  fin_cases c <;> fin_cases i <;> simp at h
  · exact H10_isO55Odd 0
  · exact H10_isO55Odd 1
  · exact H10_isO55Odd 2
  · exact H10_isO55Odd 3
  · exact H10_isO55Odd 4
  · exact isO55Odd_add (H10_isO55Odd 0) (H10_isO55Odd 1)
  · exact H10_isO55Odd 2
  · exact H10_isO55Odd 3
  · exact H10_isO55Odd 4
  · exact H10_isO55Odd 2
  · exact H10_isO55Odd 3
  · exact H10_isO55Odd 4
  · exact isO55Odd_add (H10_isO55Odd 2) (H10_isO55Odd 3)
  · exact H10_isO55Odd 4
  · exact H10_isO55Odd 4

private theorem loxo_comm_H10 {a b k : Fin 5} (ha : k ≠ a) (hb : k ≠ b) :
    ⁅rotPlus a b + rotMinus a b, H10 k⁆ = 0 := by
  rw [add_lie, rotPlus_H10_comm_of_ne ha hb, rotMinus_H10_comm_of_ne ha hb, add_zero]

private theorem H10_sum_comm_H10 (a b k : Fin 5) : ⁅H10 a + H10 b, H10 k⁆ = 0 := by
  rw [add_lie, H10_comm, H10_comm, add_zero]

private theorem rotPlus_comm_H10_sum {a b c d : Fin 5}
    (hc1 : c ≠ a) (hc2 : c ≠ b) (hd1 : d ≠ a) (hd2 : d ≠ b) :
    ⁅rotPlus a b, H10 c + H10 d⁆ = 0 := by
  rw [lie_add, rotPlus_H10_comm_of_ne hc1 hc2, rotPlus_H10_comm_of_ne hd1 hd2, add_zero]

private theorem rotMinus_comm_H10_sum {a b c d : Fin 5}
    (hc1 : c ≠ a) (hc2 : c ≠ b) (hd1 : d ≠ a) (hd2 : d ≠ b) :
    ⁅rotMinus a b, H10 c + H10 d⁆ = 0 := by
  rw [lie_add, rotMinus_H10_comm_of_ne hc1 hc2, rotMinus_H10_comm_of_ne hd1 hd2, add_zero]

private theorem rotPlus_comm_loxo {a b c d : Fin 5}
    (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) :
    ⁅rotPlus a b, rotPlus c d + rotMinus c d⁆ = 0 := by
  rw [lie_add, rotPlus_comm_disjoint h1 h2 h3 h4, rotPlus_rotMinus_comm, add_zero]

private theorem rotMinus_comm_loxo {a b c d : Fin 5}
    (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) :
    ⁅rotMinus a b, rotPlus c d + rotMinus c d⁆ = 0 := by
  have hrm : ⁅rotMinus a b, rotPlus c d⁆ = 0 := by
    rw [← lie_skew (rotMinus a b) (rotPlus c d), rotPlus_rotMinus_comm, neg_zero]
  rw [lie_add, hrm, rotMinus_comm_disjoint h1 h2 h3 h4, add_zero]

theorem cartanGen_comm (c i j : Fin 5) : ⁅cartanGen c i, cartanGen c j⁆ = 0 := by
  apply Subtype.ext
  change ⁅(cartanGen c i).1, (cartanGen c j).1⁆ = 0
  fin_cases c <;> fin_cases i <;> fin_cases j <;> dsimp [cartanGen, mkSo55]
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  -- c = 1
  · exact lie_self _
  · exact loxodromic_pair_comm 0 1
  · exact loxo_comm_H10 (by decide) (by decide)
  · exact loxo_comm_H10 (by decide) (by decide)
  · exact loxo_comm_H10 (by decide) (by decide)
  · rw [← lie_skew, loxodromic_pair_comm 0 1, neg_zero]
  · exact lie_self _
  · exact H10_sum_comm_H10 0 1 2
  · exact H10_sum_comm_H10 0 1 3
  · exact H10_sum_comm_H10 0 1 4
  · rw [← lie_skew, loxo_comm_H10 (by decide) (by decide), neg_zero]
  · rw [← lie_skew, H10_sum_comm_H10 0 1 2, neg_zero]
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · rw [← lie_skew, loxo_comm_H10 (by decide) (by decide), neg_zero]
  · rw [← lie_skew, H10_sum_comm_H10 0 1 3, neg_zero]
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · rw [← lie_skew, loxo_comm_H10 (by decide) (by decide), neg_zero]
  · rw [← lie_skew, H10_sum_comm_H10 0 1 4, neg_zero]
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  -- c = 2
  · exact lie_self _
  · exact rotPlus_rotMinus_comm _ _ _ _
  · exact rotPlus_H10_comm_of_ne (by decide) (by decide)
  · exact rotPlus_H10_comm_of_ne (by decide) (by decide)
  · exact rotPlus_H10_comm_of_ne (by decide) (by decide)
  · rw [← lie_skew, rotPlus_rotMinus_comm, neg_zero]
  · exact lie_self _
  · exact rotMinus_H10_comm_of_ne (by decide) (by decide)
  · exact rotMinus_H10_comm_of_ne (by decide) (by decide)
  · exact rotMinus_H10_comm_of_ne (by decide) (by decide)
  · rw [← lie_skew, rotPlus_H10_comm_of_ne (by decide) (by decide), neg_zero]
  · rw [← lie_skew, rotMinus_H10_comm_of_ne (by decide) (by decide), neg_zero]
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · rw [← lie_skew, rotPlus_H10_comm_of_ne (by decide) (by decide), neg_zero]
  · rw [← lie_skew, rotMinus_H10_comm_of_ne (by decide) (by decide), neg_zero]
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  · rw [← lie_skew, rotPlus_H10_comm_of_ne (by decide) (by decide), neg_zero]
  · rw [← lie_skew, rotMinus_H10_comm_of_ne (by decide) (by decide), neg_zero]
  · exact H10_comm _ _
  · exact H10_comm _ _
  · exact H10_comm _ _
  -- c = 3
  · exact lie_self _
  · exact rotPlus_rotMinus_comm _ _ _ _
  · exact rotPlus_comm_loxo (by decide) (by decide) (by decide) (by decide)
  · exact rotPlus_comm_H10_sum (by decide) (by decide) (by decide) (by decide)
  · exact rotPlus_H10_comm_of_ne (by decide) (by decide)
  · rw [← lie_skew, rotPlus_rotMinus_comm, neg_zero]
  · exact lie_self _
  · exact rotMinus_comm_loxo (by decide) (by decide) (by decide) (by decide)
  · exact rotMinus_comm_H10_sum (by decide) (by decide) (by decide) (by decide)
  · exact rotMinus_H10_comm_of_ne (by decide) (by decide)
  · rw [← lie_skew, rotPlus_comm_loxo (by decide) (by decide) (by decide) (by decide), neg_zero]
  · rw [← lie_skew, rotMinus_comm_loxo (by decide) (by decide) (by decide) (by decide), neg_zero]
  · exact lie_self _
  · exact loxodromic_pair_comm 2 3
  · exact loxo_comm_H10 (by decide) (by decide)
  · rw [← lie_skew, rotPlus_comm_H10_sum (by decide) (by decide) (by decide) (by decide), neg_zero]
  · rw [← lie_skew, rotMinus_comm_H10_sum (by decide) (by decide) (by decide) (by decide), neg_zero]
  · rw [← lie_skew, loxodromic_pair_comm 2 3, neg_zero]
  · exact lie_self _
  · exact H10_sum_comm_H10 2 3 4
  · rw [← lie_skew, rotPlus_H10_comm_of_ne (by decide) (by decide), neg_zero]
  · rw [← lie_skew, rotMinus_H10_comm_of_ne (by decide) (by decide), neg_zero]
  · rw [← lie_skew, loxo_comm_H10 (by decide) (by decide), neg_zero]
  · rw [← lie_skew, H10_sum_comm_H10 2 3 4, neg_zero]
  · exact H10_comm _ _
  -- c = 4
  · exact lie_self _
  · exact rotPlus_rotMinus_comm _ _ _ _
  · exact rotPlus_comm_disjoint (by decide) (by decide) (by decide) (by decide)
  · exact rotPlus_rotMinus_comm _ _ _ _
  · exact rotPlus_H10_comm_of_ne (by decide) (by decide)
  · rw [← lie_skew, rotPlus_rotMinus_comm, neg_zero]
  · exact lie_self _
  · rw [← lie_skew, rotPlus_rotMinus_comm, neg_zero]
  · exact rotMinus_comm_disjoint (by decide) (by decide) (by decide) (by decide)
  · exact rotMinus_H10_comm_of_ne (by decide) (by decide)
  · rw [← lie_skew, rotPlus_comm_disjoint (by decide) (by decide) (by decide) (by decide), neg_zero]
  · exact rotPlus_rotMinus_comm _ _ _ _
  · exact lie_self _
  · exact rotPlus_rotMinus_comm _ _ _ _
  · exact rotPlus_H10_comm_of_ne (by decide) (by decide)
  · rw [← lie_skew, rotPlus_rotMinus_comm, neg_zero]
  · rw [← lie_skew, rotMinus_comm_disjoint (by decide) (by decide) (by decide) (by decide), neg_zero]
  · rw [← lie_skew, rotPlus_rotMinus_comm, neg_zero]
  · exact lie_self _
  · exact rotMinus_H10_comm_of_ne (by decide) (by decide)
  · rw [← lie_skew, rotPlus_H10_comm_of_ne (by decide) (by decide), neg_zero]
  · rw [← lie_skew, rotMinus_H10_comm_of_ne (by decide) (by decide), neg_zero]
  · rw [← lie_skew, rotPlus_H10_comm_of_ne (by decide) (by decide), neg_zero]
  · rw [← lie_skew, rotMinus_H10_comm_of_ne (by decide) (by decide), neg_zero]
  · exact H10_comm _ _

instance cartanFamily_isLieAbelian (c : Fin 5) : IsLieAbelian (cartanFamily c) := by
  rw [cartanFamily, LieSubalgebra.isLieAbelian_lieSpan_iff]
  rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩
  exact cartanGen_comm c i j

theorem cartanFamily_toSubmodule (c : Fin 5) :
    (cartanFamily c).toSubmodule = Submodule.span ℝ (Set.range (cartanGen c)) := by
  let S : LieSubalgebra ℝ so55Mat55 :=
    { Submodule.span ℝ (Set.range (cartanGen c)) with
      lie_mem' := by
        intro x y hx hy
        change x ∈ Submodule.span ℝ (Set.range (cartanGen c)) at hx
        change y ∈ Submodule.span ℝ (Set.range (cartanGen c)) at hy
        rw [Submodule.mem_span_range_iff_exists_fun] at hx hy
        rcases hx with ⟨a, rfl⟩
        rcases hy with ⟨b, rfl⟩
        have hzero : ⁅∑ i : Fin 5, a i • cartanGen c i, ∑ j : Fin 5, b j • cartanGen c j⁆ = 0 := by
          simp only [sum_lie, lie_sum, smul_lie, lie_smul, cartanGen_comm, smul_zero,
            Finset.sum_const_zero]
        rw [hzero]
        exact Submodule.zero_mem (Submodule.span ℝ (Set.range (cartanGen c))) }
  apply le_antisymm
  · change cartanFamily c ≤ S
    rw [cartanFamily, LieSubalgebra.lieSpan_le]
    rintro x ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  · rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact LieSubalgebra.subset_lieSpan ⟨i, rfl⟩

private def cartanWitness (c i : Fin 5) : SplitIndex × SplitIndex :=
  match c, i with
  | ⟨0, _⟩, ⟨0, _⟩ => (Sum.inl 0, Sum.inr 0)
  | ⟨0, _⟩, ⟨1, _⟩ => (Sum.inl 1, Sum.inr 1)
  | ⟨0, _⟩, ⟨2, _⟩ => (Sum.inl 2, Sum.inr 2)
  | ⟨0, _⟩, ⟨3, _⟩ => (Sum.inl 3, Sum.inr 3)
  | ⟨0, _⟩, ⟨4, _⟩ => (Sum.inl 4, Sum.inr 4)
  | ⟨1, _⟩, ⟨0, _⟩ => (Sum.inl 0, Sum.inl 1)
  | ⟨1, _⟩, ⟨1, _⟩ => (Sum.inl 0, Sum.inr 0)
  | ⟨1, _⟩, ⟨2, _⟩ => (Sum.inl 2, Sum.inr 2)
  | ⟨1, _⟩, ⟨3, _⟩ => (Sum.inl 3, Sum.inr 3)
  | ⟨1, _⟩, ⟨4, _⟩ => (Sum.inl 4, Sum.inr 4)
  | ⟨2, _⟩, ⟨0, _⟩ => (Sum.inl 0, Sum.inl 1)
  | ⟨2, _⟩, ⟨1, _⟩ => (Sum.inr 0, Sum.inr 1)
  | ⟨2, _⟩, ⟨2, _⟩ => (Sum.inl 2, Sum.inr 2)
  | ⟨2, _⟩, ⟨3, _⟩ => (Sum.inl 3, Sum.inr 3)
  | ⟨2, _⟩, ⟨4, _⟩ => (Sum.inl 4, Sum.inr 4)
  | ⟨3, _⟩, ⟨0, _⟩ => (Sum.inl 0, Sum.inl 1)
  | ⟨3, _⟩, ⟨1, _⟩ => (Sum.inr 0, Sum.inr 1)
  | ⟨3, _⟩, ⟨2, _⟩ => (Sum.inl 2, Sum.inl 3)
  | ⟨3, _⟩, ⟨3, _⟩ => (Sum.inl 2, Sum.inr 2)
  | ⟨3, _⟩, ⟨4, _⟩ => (Sum.inl 4, Sum.inr 4)
  | ⟨4, _⟩, ⟨0, _⟩ => (Sum.inl 0, Sum.inl 1)
  | ⟨4, _⟩, ⟨1, _⟩ => (Sum.inr 0, Sum.inr 1)
  | ⟨4, _⟩, ⟨2, _⟩ => (Sum.inl 2, Sum.inl 3)
  | ⟨4, _⟩, ⟨3, _⟩ => (Sum.inr 2, Sum.inr 3)
  | ⟨4, _⟩, ⟨4, _⟩ => (Sum.inl 4, Sum.inr 4)

private theorem cartanGen_witness_apply (c i j : Fin 5) :
    (cartanGen c j).1 (cartanWitness c i).1 (cartanWitness c i).2 =
      if j = i then (1 : ℝ) else 0 := by
  fin_cases c <;> fin_cases i <;> fin_cases j <;>
    simp [cartanGen, cartanWitness, mkSo55, H10, rotPlus, rotMinus,
      Matrix.fromBlocks, Matrix.single]

theorem cartanGen_linearIndependent (c : Fin 5) : LinearIndependent ℝ (cartanGen c) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  have hmat := congrArg (fun X : so55Mat55 =>
    X.1 (cartanWitness c i).1 (cartanWitness c i).2) hf
  simp only [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply, SetLike.val_smul,
    Matrix.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Matrix.zero_apply] at hmat
  have hsum : ∑ j : Fin 5, f j * (cartanGen c j).1 (cartanWitness c i).1 (cartanWitness c i).2 =
      f i := by
    refine (Finset.sum_eq_single i ?_ ?_).trans ?_
    · intro j _ hj
      simp [cartanGen_witness_apply, hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp [cartanGen_witness_apply]
  linarith

theorem finrank_cartanFamily (c : Fin 5) : Module.finrank ℝ (cartanFamily c) = 5 := by
  change Module.finrank ℝ (cartanFamily c).toSubmodule = 5
  rw [cartanFamily_toSubmodule, finrank_span_eq_card (cartanGen_linearIndependent c),
    Fintype.card_fin]

theorem finrank_hSplit : Module.finrank ℝ hSplit = 5 :=
  finrank_cartanFamily 0

theorem finrank_hComp : Module.finrank ℝ hComp = 5 :=
  finrank_cartanFamily 4

/-! ## Frobenius trace lemma & self-normalizing proof for `cartanFamily c` -/

private theorem frobenius_self_eq_zero_iff (M : Mat55) :
    (Mᵀ * M).trace = 0 ↔ M = 0 := by
  have htr : (Mᵀ * M).trace = ∑ p : SplitIndex, ∑ q : SplitIndex, (M q p) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [htr, Finset.sum_eq_zero_iff_of_nonneg (fun p _ =>
    Finset.sum_nonneg fun q _ => sq_nonneg (M q p))]
  constructor
  · intro h
    ext q p
    have hp := Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sq_nonneg (M r p)) |>.mp
      (h p (Finset.mem_univ p)) q (Finset.mem_univ q)
    exact sq_eq_zero_iff.mp hp
  · intro h p _
    subst h
    simp

private theorem frobenius_bracket_double_zero {Y X : Mat55} {s : ℝ}
    (hY : Yᵀ = s • Y) (h2 : Y * (Y * X - X * Y) - (Y * X - X * Y) * Y = 0) :
    Y * X - X * Y = 0 := by
  set V : Mat55 := Y * X - X * Y
  have hV_tr : (Vᵀ * V).trace = 0 := by
    have h1 : Vᵀ = s • (Xᵀ * Y - Y * Xᵀ) := by
      dsimp [V]
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hY]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    calc
      (Vᵀ * V).trace = s * ((Xᵀ * Y - Y * Xᵀ) * V).trace := by
        rw [h1, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      _ = s * ((Xᵀ * (Y * V)).trace - (Y * Xᵀ * V).trace) := by
        rw [sub_mul, Matrix.trace_sub, Matrix.mul_assoc]
      _ = s * ((Xᵀ * (Y * V)).trace - (Xᵀ * (V * Y)).trace) := by
        apply congrArg (fun M : ℝ => s * ((Xᵀ * (Y * V)).trace - M))
        rw [Matrix.mul_assoc Y Xᵀ V, Matrix.trace_mul_comm Y (Xᵀ * V), Matrix.mul_assoc Xᵀ V Y]
      _ = s * (Xᵀ * (Y * V - V * Y)).trace := by
        rw [← Matrix.trace_sub, ← Matrix.mul_sub]
      _ = 0 := by
        rw [h2, Matrix.mul_zero, Matrix.trace_zero, mul_zero]
  exact (frobenius_self_eq_zero_iff V).mp hV_tr

@[simp] private theorem fromBlocks_inl_inl (A B C D : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 5) :
    Matrix.fromBlocks A B C D (Sum.inl i) (Sum.inl j) = A i j := rfl

@[simp] private theorem fromBlocks_inl_inr (A B C D : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 5) :
    Matrix.fromBlocks A B C D (Sum.inl i) (Sum.inr j) = B i j := rfl

@[simp] private theorem fromBlocks_inr_inl (A B C D : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 5) :
    Matrix.fromBlocks A B C D (Sum.inr i) (Sum.inl j) = C i j := rfl

@[simp] private theorem fromBlocks_inr_inr (A B C D : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 5) :
    Matrix.fromBlocks A B C D (Sum.inr i) (Sum.inr j) = D i j := rfl

@[simp] private theorem H10_inl_inl (k i j : Fin 5) : H10 k (Sum.inl i) (Sum.inl j) = 0 := rfl

@[simp] private theorem H10_inr_inr (k i j : Fin 5) : H10 k (Sum.inr i) (Sum.inr j) = 0 := rfl

private theorem H10_inl_inr (k i j : Fin 5) :
    H10 k (Sum.inl i) (Sum.inr j) = if k = i ∧ k = j then 1 else 0 := by
  simp [H10, Matrix.single_apply]

private theorem H10_inr_inl (k i j : Fin 5) :
    H10 k (Sum.inr i) (Sum.inl j) = if k = i ∧ k = j then 1 else 0 := by
  simp [H10, Matrix.single_apply]

@[simp] private theorem rotPlus_inl_inr (a b i j : Fin 5) :
    rotPlus a b (Sum.inl i) (Sum.inr j) = 0 := rfl

@[simp] private theorem rotPlus_inr_inl (a b i j : Fin 5) :
    rotPlus a b (Sum.inr i) (Sum.inl j) = 0 := rfl

@[simp] private theorem rotPlus_inr_inr (a b i j : Fin 5) :
    rotPlus a b (Sum.inr i) (Sum.inr j) = 0 := rfl

private theorem rotPlus_inl_inl (a b i j : Fin 5) :
    rotPlus a b (Sum.inl i) (Sum.inl j) =
      (if a = i ∧ b = j then 1 else 0) - (if b = i ∧ a = j then 1 else 0) := by
  simp [rotPlus, Matrix.single_apply]

@[simp] private theorem rotMinus_inl_inl (a b i j : Fin 5) :
    rotMinus a b (Sum.inl i) (Sum.inl j) = 0 := rfl

@[simp] private theorem rotMinus_inl_inr (a b i j : Fin 5) :
    rotMinus a b (Sum.inl i) (Sum.inr j) = 0 := rfl

@[simp] private theorem rotMinus_inr_inl (a b i j : Fin 5) :
    rotMinus a b (Sum.inr i) (Sum.inl j) = 0 := rfl

private theorem rotMinus_inr_inr (a b i j : Fin 5) :
    rotMinus a b (Sum.inr i) (Sum.inr j) =
      (if a = i ∧ b = j then 1 else 0) - (if b = i ∧ a = j then 1 else 0) := by
  simp [rotMinus, Matrix.single_apply]

private theorem comm_H10_entry {X : Mat55} {k : Fin 5} (hcomm : H10 k * X = X * H10 k) :
    ∀ j ≠ k, X (Sum.inl j) (Sum.inr k) = 0 ∧ X (Sum.inl k) (Sum.inr j) = 0 ∧
      X (Sum.inr j) (Sum.inr k) = 0 ∧ X (Sum.inr k) (Sum.inr j) = 0 ∧
      X (Sum.inl j) (Sum.inl k) = 0 ∧ X (Sum.inl k) (Sum.inl j) = 0 ∧
      X (Sum.inr j) (Sum.inl k) = 0 ∧ X (Sum.inr k) (Sum.inl j) = 0 := by
  intro j hjk
  have h1 := congrFun (congrFun hcomm (Sum.inl j)) (Sum.inl k)
  have h2 := congrFun (congrFun hcomm (Sum.inr k)) (Sum.inr j)
  have h3 := congrFun (congrFun hcomm (Sum.inr j)) (Sum.inl k)
  have h4 := congrFun (congrFun hcomm (Sum.inl k)) (Sum.inr j)
  have h5 := congrFun (congrFun hcomm (Sum.inl j)) (Sum.inr k)
  have h6 := congrFun (congrFun hcomm (Sum.inr k)) (Sum.inl j)
  have h7 := congrFun (congrFun hcomm (Sum.inr j)) (Sum.inr k)
  have h8 := congrFun (congrFun hcomm (Sum.inl k)) (Sum.inl j)
  simp [Matrix.mul_apply, H10, Matrix.single_apply, Fintype.sum_sum_type,
    mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul, hjk.symm]
    at h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h1.symm, h2, h3.symm, h4, h5.symm, h6, h7.symm, h8⟩

private theorem comm_rotPlus_entry {X : Mat55} {a b : Fin 5} (hab : a ≠ b)
    (hcomm : rotPlus a b * X = X * rotPlus a b) :
    ∀ q : SplitIndex, q ≠ Sum.inl a → q ≠ Sum.inl b →
      X (Sum.inl a) q = 0 ∧ X (Sum.inl b) q = 0 ∧
        X q (Sum.inl a) = 0 ∧ X q (Sum.inl b) = 0 := by
  intro q hqa hqb
  have h1 := congrFun (congrFun hcomm (Sum.inl a)) q
  have h2 := congrFun (congrFun hcomm (Sum.inl b)) q
  have h3 := congrFun (congrFun hcomm q) (Sum.inl a)
  have h4 := congrFun (congrFun hcomm q) (Sum.inl b)
  have h1' : X (Sum.inl b) q = 0 := by
    rcases q with i | i
    · have ha : i ≠ a := fun h => hqa (congrArg Sum.inl h)
      have hb : i ≠ b := fun h => hqb (congrArg Sum.inl h)
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, rotPlus, Matrix.single_apply,
        mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
        hab, hab.symm, ha, hb, ha.symm, hb.symm, sub_mul, mul_sub] using h1
    · simpa [Matrix.mul_apply, Fintype.sum_sum_type, rotPlus, Matrix.single_apply,
        mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
        hab, hab.symm, sub_mul, mul_sub] using h1
  have h2' : -X (Sum.inl a) q = 0 := by
    rcases q with i | i
    · have ha : i ≠ a := fun h => hqa (congrArg Sum.inl h)
      have hb : i ≠ b := fun h => hqb (congrArg Sum.inl h)
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, rotPlus, Matrix.single_apply,
        mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
        hab, hab.symm, ha, hb, ha.symm, hb.symm, sub_mul, mul_sub] using h2
    · simpa [Matrix.mul_apply, Fintype.sum_sum_type, rotPlus, Matrix.single_apply,
        mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
        hab, hab.symm, sub_mul, mul_sub] using h2
  have h3' : 0 = -X q (Sum.inl b) := by
    rcases q with i | i
    · have ha : i ≠ a := fun h => hqa (congrArg Sum.inl h)
      have hb : i ≠ b := fun h => hqb (congrArg Sum.inl h)
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, rotPlus, Matrix.single_apply,
        mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
        hab, hab.symm, ha, hb, ha.symm, hb.symm, sub_mul, mul_sub] using h3
    · simpa [Matrix.mul_apply, Fintype.sum_sum_type, rotPlus, Matrix.single_apply,
        mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
        hab, hab.symm, sub_mul, mul_sub] using h3
  have h4' : 0 = X q (Sum.inl a) := by
    rcases q with i | i
    · have ha : i ≠ a := fun h => hqa (congrArg Sum.inl h)
      have hb : i ≠ b := fun h => hqb (congrArg Sum.inl h)
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, rotPlus, Matrix.single_apply,
        mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
        hab, hab.symm, ha, hb, ha.symm, hb.symm, sub_mul, mul_sub] using h4
    · simpa [Matrix.mul_apply, Fintype.sum_sum_type, rotPlus, Matrix.single_apply,
        mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
        hab, hab.symm, sub_mul, mul_sub] using h4
  exact ⟨neg_eq_zero.mp h2', h1', h4'.symm, neg_eq_zero.mp h3'.symm⟩

private theorem comm_rotMinus_entry {X : Mat55} {a b : Fin 5} (hab : a ≠ b)
    (hcomm : rotMinus a b * X = X * rotMinus a b) :
    ∀ q : SplitIndex, q ≠ Sum.inr a → q ≠ Sum.inr b →
      X (Sum.inr a) q = 0 ∧ X (Sum.inr b) q = 0 ∧
        X q (Sum.inr a) = 0 ∧ X q (Sum.inr b) = 0 := by
  intro q hqa hqb
  have h1 := congrFun (congrFun hcomm (Sum.inr a)) q
  have h2 := congrFun (congrFun hcomm (Sum.inr b)) q
  have h3 := congrFun (congrFun hcomm q) (Sum.inr a)
  have h4 := congrFun (congrFun hcomm q) (Sum.inr b)
  have h1' : X (Sum.inr b) q = 0 := by
    rcases q with i | i
    · simpa [Matrix.mul_apply, Fintype.sum_sum_type, rotMinus, Matrix.single_apply,
        mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
        hab, hab.symm, sub_mul, mul_sub] using h1
    · have ha : i ≠ a := fun h => hqa (congrArg Sum.inr h)
      have hb : i ≠ b := fun h => hqb (congrArg Sum.inr h)
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, rotMinus, Matrix.single_apply,
        mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
        hab, hab.symm, ha, hb, ha.symm, hb.symm, sub_mul, mul_sub] using h1
  have h2' : -X (Sum.inr a) q = 0 := by
    rcases q with i | i
    · simpa [Matrix.mul_apply, Fintype.sum_sum_type, rotMinus, Matrix.single_apply,
        mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
        hab, hab.symm, sub_mul, mul_sub] using h2
    · have ha : i ≠ a := fun h => hqa (congrArg Sum.inr h)
      have hb : i ≠ b := fun h => hqb (congrArg Sum.inr h)
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, rotMinus, Matrix.single_apply,
        mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
        hab, hab.symm, ha, hb, ha.symm, hb.symm, sub_mul, mul_sub] using h2
  have h3' : 0 = -X q (Sum.inr b) := by
    rcases q with i | i
    · simpa [Matrix.mul_apply, Fintype.sum_sum_type, rotMinus, Matrix.single_apply,
        mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
        hab, hab.symm, sub_mul, mul_sub] using h3
    · have ha : i ≠ a := fun h => hqa (congrArg Sum.inr h)
      have hb : i ≠ b := fun h => hqb (congrArg Sum.inr h)
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, rotMinus, Matrix.single_apply,
        mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
        hab, hab.symm, ha, hb, ha.symm, hb.symm, sub_mul, mul_sub] using h3
  have h4' : 0 = X q (Sum.inr a) := by
    rcases q with i | i
    · simpa [Matrix.mul_apply, Fintype.sum_sum_type, rotMinus, Matrix.single_apply,
        mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
        hab, hab.symm, sub_mul, mul_sub] using h4
    · have ha : i ≠ a := fun h => hqa (congrArg Sum.inr h)
      have hb : i ≠ b := fun h => hqb (congrArg Sum.inr h)
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, rotMinus, Matrix.single_apply,
        mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
        hab, hab.symm, ha, hb, ha.symm, hb.symm, sub_mul, mul_sub] using h4
  exact ⟨neg_eq_zero.mp h2', h1', h4'.symm, neg_eq_zero.mp h3'.symm⟩

private theorem so55Mat55_entries {X : Mat55} (hso : X ∈ so55Mat55) :
    (∀ i j, X (Sum.inl i) (Sum.inl j) = -X (Sum.inl j) (Sum.inl i)) ∧
    (∀ i j, X (Sum.inr i) (Sum.inr j) = -X (Sum.inr j) (Sum.inr i)) ∧
    (∀ i j, X (Sum.inr i) (Sum.inl j) = X (Sum.inl j) (Sum.inr i)) := by
  have hlie : Xᵀ * splitMetric + splitMetric * X = 0 := (mem_so55Mat55_iff X).mp hso
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have h := congrFun (congrFun hlie (Sum.inl j)) (Sum.inl i)
    simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, splitMetric,
      Matrix.one_apply, Matrix.zero_apply,
      mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
      Fintype.sum_sum_type] at h
    linarith
  · intro i j
    have h := congrFun (congrFun hlie (Sum.inr j)) (Sum.inr i)
    simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, splitMetric,
      Matrix.one_apply, Matrix.zero_apply, Matrix.neg_apply,
      mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul, mul_neg, neg_mul,
      Fintype.sum_sum_type] at h
    linarith
  · intro i j
    have h := congrFun (congrFun hlie (Sum.inl j)) (Sum.inr i)
    simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, splitMetric,
      Matrix.one_apply, Matrix.zero_apply, Matrix.neg_apply,
      mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul, mul_neg,
      Fintype.sum_sum_type] at h
    linarith

private theorem comm_loxo_block {X : Mat55} {a b : Fin 5} (hab : a ≠ b)
    (hso : X ∈ so55Mat55)
    (hrot : (rotPlus a b + rotMinus a b) * X = X * (rotPlus a b + rotMinus a b))
    (hboost : (H10 a + H10 b) * X = X * (H10 a + H10 b)) :
    X (Sum.inl a) (Sum.inr b) = 0 ∧ X (Sum.inl b) (Sum.inr a) = 0 ∧
    X (Sum.inl b) (Sum.inr b) = X (Sum.inl a) (Sum.inr a) ∧
    X (Sum.inr a) (Sum.inr b) = X (Sum.inl a) (Sum.inl b) := by
  obtain ⟨_, _, hCB⟩ := so55Mat55_entries hso
  have hb1 := congrFun (congrFun hboost (Sum.inl a)) (Sum.inr b)
  have hb2 := congrFun (congrFun hboost (Sum.inl a)) (Sum.inl b)
  have hr1 := congrFun (congrFun hrot (Sum.inl a)) (Sum.inr a)
  have hr2 := congrFun (congrFun hrot (Sum.inl a)) (Sum.inr b)
  simp [Matrix.mul_apply, Matrix.add_apply, H10, rotPlus, rotMinus, Matrix.single_apply,
    mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul,
    Fintype.sum_sum_type, hab, hab.symm, add_mul, mul_add]
    at hb1 hb2 hr1 hr2
  have h1 : X (Sum.inr a) (Sum.inr b) = X (Sum.inl a) (Sum.inl b) := by linarith
  have h2 : X (Sum.inr a) (Sum.inl b) = X (Sum.inl a) (Sum.inr b) := by linarith
  have h3 : X (Sum.inl b) (Sum.inr a) = X (Sum.inl a) (Sum.inr b) := by
    rw [← hCB a b, h2]
  have h4 : X (Sum.inl b) (Sum.inr a) = -X (Sum.inl a) (Sum.inr b) := by linarith
  have h5 : X (Sum.inl b) (Sum.inr b) = X (Sum.inl a) (Sum.inr a) := by linarith
  have h6 : X (Sum.inl a) (Sum.inr b) = 0 := by linarith
  have h7 : X (Sum.inl b) (Sum.inr a) = 0 := by linarith
  exact ⟨h6, h7, h5, h1⟩

private theorem mem_normalizer_cartanFamily_comm (c : Fin 5) {X : so55Mat55}
    (hX : X ∈ (cartanFamily c).normalizer) (i : Fin 5) :
    (cartanGen c i).1 * X.1 = X.1 * (cartanGen c i).1 := by
  have hi_mem : cartanGen c i ∈ cartanFamily c :=
    LieSubalgebra.subset_lieSpan ⟨i, rfl⟩
  have hcomm_mem : ⁅cartanGen c i, X⁆ ∈ cartanFamily c := by
    rw [LieSubalgebra.mem_normalizer_iff] at hX
    rw [← lie_skew]
    exact (cartanFamily c).neg_mem (hX (cartanGen c i) hi_mem)
  have hdouble : ⁅cartanGen c i, ⁅cartanGen c i, X⁆⁆ = 0 :=
    congrArg Subtype.val
      ((cartanFamily_isLieAbelian c).trivial ⟨cartanGen c i, hi_mem⟩ ⟨⁅cartanGen c i, X⁆, hcomm_mem⟩)
  have hdouble' : (cartanGen c i).1 * ((cartanGen c i).1 * X.1 - X.1 * (cartanGen c i).1) -
      ((cartanGen c i).1 * X.1 - X.1 * (cartanGen c i).1) * (cartanGen c i).1 = 0 :=
    congrArg Subtype.val hdouble
  have hY : ∃ s : ℝ, ((cartanGen c i).1)ᵀ = s • (cartanGen c i).1 := by
    by_cases hlt : i.val < c.val
    · refine ⟨-1, ?_⟩
      rw [neg_one_smul]
      exact isO55Even_transpose (cartanGen_isO55Even_lt c i hlt)
    · refine ⟨1, ?_⟩
      rw [one_smul]
      exact isO55Odd_transpose (cartanGen_isO55Odd_ge c i (Nat.le_of_not_lt hlt))
  rcases hY with ⟨s, hs⟩
  exact sub_eq_zero.mp (frobenius_bracket_double_zero hs hdouble')

private theorem comm_H10_all_blocks {X : Mat55} {k : Fin 5}
    (hk : H10 k * X = X * H10 k) :
    ∀ p q : Fin 5, (p = k ∨ q = k) → p ≠ q →
      X (Sum.inl p) (Sum.inl q) = 0 ∧ X (Sum.inl p) (Sum.inr q) = 0 ∧
      X (Sum.inr p) (Sum.inl q) = 0 ∧ X (Sum.inr p) (Sum.inr q) = 0 := by
  intro p q hpq hne
  rcases hpq with rfl | rfl
  · have h := comm_H10_entry hk q hne.symm
    exact ⟨h.2.2.2.2.2.1, h.2.1, h.2.2.2.2.2.2.2, h.2.2.2.1⟩
  · have h := comm_H10_entry hk p hne
    exact ⟨h.2.2.2.2.1, h.1, h.2.2.2.2.2.2.1, h.2.2.1⟩

private theorem exists_mem_234_of_not_le_one {p q : Fin 5}
    (hboth : ¬(p.val ≤ 1 ∧ q.val ≤ 1)) :
    ∃ k ∈ ({2, 3, 4} : Finset (Fin 5)), p = k ∨ q = k := by
  by_cases hp2 : p = 2
  · exact ⟨2, by decide, Or.inl hp2⟩
  · by_cases hp3 : p = 3
    · exact ⟨3, by decide, Or.inl hp3⟩
    · by_cases hp4 : p = 4
      · exact ⟨4, by decide, Or.inl hp4⟩
      · by_cases hq2 : q = 2
        · exact ⟨2, by decide, Or.inr hq2⟩
        · by_cases hq3 : q = 3
          · exact ⟨3, by decide, Or.inr hq3⟩
          · have hnot : ¬(p.val ≤ 1 ∧ q.val ≤ 1) := hboth
            have hp2' : p.val ≠ 2 := fun h => hp2 (Fin.ext h)
            have hp3' : p.val ≠ 3 := fun h => hp3 (Fin.ext h)
            have hp4' : p.val ≠ 4 := fun h => hp4 (Fin.ext h)
            have hq2' : q.val ≠ 2 := fun h => hq2 (Fin.ext h)
            have hq3' : q.val ≠ 3 := fun h => hq3 (Fin.ext h)
            exact ⟨4, by decide, Or.inr (Fin.ext (by omega))⟩

private theorem fin5_eq_cases (p : Fin 5) :
    p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by
  fin_cases p <;> simp

private theorem fin5_eq_cases_ne4 {p : Fin 5} (hp4 : p ≠ 4) :
    p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by
  rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact absurd rfl hp4

private theorem comm_all_cartanGen_mem (c : Fin 5) {X : so55Mat55}
    (hcomm : ∀ i : Fin 5, (cartanGen c i).1 * X.1 = X.1 * (cartanGen c i).1) :
    X ∈ cartanFamily c := by
  have hEq : X = ∑ i : Fin 5, (X.1 (cartanWitness c i).1 (cartanWitness c i).2) • cartanGen c i := by
    apply Subtype.ext
    obtain ⟨hAA, hDD, hCB⟩ := so55Mat55_entries X.2
    have hdiagA : ∀ p : Fin 5, X.1 (Sum.inl p) (Sum.inl p) = 0 := fun p => by
      have := hAA p p; linarith
    have hdiagD : ∀ p : Fin 5, X.1 (Sum.inr p) (Sum.inr p) = 0 := fun p => by
      have := hDD p p; linarith
    fin_cases c
    · -- c = 0
      have hc0 : ∀ k : Fin 5, H10 k * X.1 = X.1 * H10 k := by
        intro k
        fin_cases k
        · simpa [cartanGen, mkSo55] using hcomm 0
        · simpa [cartanGen, mkSo55] using hcomm 1
        · simpa [cartanGen, mkSo55] using hcomm 2
        · simpa [cartanGen, mkSo55] using hcomm 3
        · simpa [cartanGen, mkSo55] using hcomm 4
      ext p q
      simp [Fin.sum_univ_five, cartanGen, cartanWitness, mkSo55]
      rcases p with p | p <;> rcases q with q | q
      · simp only [H10_inl_inl, mul_zero, add_zero]
        by_cases hpq : p = q
        · subst hpq; exact hdiagA p
        · exact (comm_H10_all_blocks (hc0 p) p q (Or.inl rfl) hpq).1
      · simp only [H10_inl_inr]
        by_cases hpq : p = q
        · subst hpq
          rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;> simp
        · rw [(comm_H10_all_blocks (hc0 p) p q (Or.inl rfl) hpq).2.1]
          rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
            rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl hpq | simp
      · simp only [H10_inr_inl]
        by_cases hpq : p = q
        · subst hpq; rw [hCB p p]
          rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;> simp
        · rw [(comm_H10_all_blocks (hc0 p) p q (Or.inl rfl) hpq).2.2.1]
          rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
            rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl hpq | simp
      · simp only [H10_inr_inr, mul_zero, add_zero]
        by_cases hpq : p = q
        · subst hpq; exact hdiagD p
        · exact (comm_H10_all_blocks (hc0 p) p q (Or.inl rfl) hpq).2.2.2
    · -- c = 1
      have hc0 : (rotPlus 0 1 + rotMinus 0 1) * X.1 = X.1 * (rotPlus 0 1 + rotMinus 0 1) := by
        simpa [cartanGen, mkSo55] using hcomm 0
      have hc1 : (H10 0 + H10 1) * X.1 = X.1 * (H10 0 + H10 1) := by
        simpa [cartanGen, mkSo55] using hcomm 1
      have hc2 : H10 2 * X.1 = X.1 * H10 2 := by simpa [cartanGen, mkSo55] using hcomm 2
      have hc3 : H10 3 * X.1 = X.1 * H10 3 := by simpa [cartanGen, mkSo55] using hcomm 3
      have hc4 : H10 4 * X.1 = X.1 * H10 4 := by simpa [cartanGen, mkSo55] using hcomm 4
      obtain ⟨hl1, hl2, hl3, hl4⟩ := comm_loxo_block (by decide : (0 : Fin 5) ≠ 1) X.2 hc0 hc1
      have hkill : ∀ k ∈ ({2, 3, 4} : Finset (Fin 5)), H10 k * X.1 = X.1 * H10 k := by
        intro k hk
        fin_cases k <;> simp at hk <;> assumption
      ext p q
      simp [Fin.sum_univ_five, cartanGen, cartanWitness, mkSo55]
      rcases p with p | p <;> rcases q with q | q
      · simp only [H10_inl_inl, rotPlus_inl_inl, rotMinus_inl_inl,
          mul_zero, add_zero, zero_add]
        by_cases hpq : p = q
        · subst hpq; rw [hdiagA p]
          rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;> simp
        · by_cases hboth : p.val ≤ 1 ∧ q.val ≤ 1
          · rcases hboth with ⟨hp1, hq1⟩
            have hp01 : p = 0 ∨ p = 1 := by
              rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
                first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hp1 (by decide)
            have hq01 : q = 0 ∨ q = 1 := by
              rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
                first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hq1 (by decide)
            rcases hp01 with rfl | rfl <;> rcases hq01 with rfl | rfl <;>
              first | exact absurd rfl hpq | simp [hAA 1 0]
          · rcases exists_mem_234_of_not_le_one hboth with ⟨k, hk, hmem⟩
            rw [(comm_H10_all_blocks (hkill k hk) p q hmem hpq).1]
            rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
              rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hpq | exact False.elim (hboth ⟨by decide, by decide⟩) | simp
      · simp only [H10_inl_inr, rotPlus_inl_inr, rotMinus_inl_inr,
          mul_zero, add_zero, zero_add]
        by_cases hboth : p.val ≤ 1 ∧ q.val ≤ 1
        · rcases hboth with ⟨hp1, hq1⟩
          have hp01 : p = 0 ∨ p = 1 := by
            rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
              first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hp1 (by decide)
          have hq01 : q = 0 ∨ q = 1 := by
            rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
              first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hq1 (by decide)
          rcases hp01 with rfl | rfl <;> rcases hq01 with rfl | rfl <;> simp [hl1, hl2, hl3]
        · by_cases hpq : p = q
          · subst hpq
            rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
              first | exact False.elim (hboth ⟨by decide, by decide⟩) | simp
          · rcases exists_mem_234_of_not_le_one hboth with ⟨k, hk, hmem⟩
            rw [(comm_H10_all_blocks (hkill k hk) p q hmem hpq).2.1]
            rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
              rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hpq | exact False.elim (hboth ⟨by decide, by decide⟩) | simp
      · rw [hCB p q]
        simp only [H10_inr_inl, rotPlus_inr_inl, rotMinus_inr_inl,
          mul_zero, add_zero, zero_add]
        by_cases hboth : p.val ≤ 1 ∧ q.val ≤ 1
        · rcases hboth with ⟨hp1, hq1⟩
          have hp01 : p = 0 ∨ p = 1 := by
            rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
              first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hp1 (by decide)
          have hq01 : q = 0 ∨ q = 1 := by
            rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
              first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hq1 (by decide)
          rcases hp01 with rfl | rfl <;> rcases hq01 with rfl | rfl <;> simp [hl1, hl2, hl3]
        · by_cases hpq : p = q
          · subst hpq
            rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
              first | exact False.elim (hboth ⟨by decide, by decide⟩) | simp
          · rcases exists_mem_234_of_not_le_one hboth with ⟨k, hk, hmem⟩
            rw [(comm_H10_all_blocks (hkill k hk) q p (by tauto) (Ne.symm hpq)).2.1]
            rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
              rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hpq | exact False.elim (hboth ⟨by decide, by decide⟩) | simp
      · simp only [H10_inr_inr, rotPlus_inr_inr, rotMinus_inr_inr,
          mul_zero, add_zero, zero_add]
        by_cases hpq : p = q
        · subst hpq; rw [hdiagD p]
          rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;> simp
        · by_cases hboth : p.val ≤ 1 ∧ q.val ≤ 1
          · rcases hboth with ⟨hp1, hq1⟩
            have hp01 : p = 0 ∨ p = 1 := by
              rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
                first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hp1 (by decide)
            have hq01 : q = 0 ∨ q = 1 := by
              rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
                first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hq1 (by decide)
            rcases hp01 with rfl | rfl <;> rcases hq01 with rfl | rfl <;>
              first | exact absurd rfl hpq | simp [hl4, hDD 1 0]
          · rcases exists_mem_234_of_not_le_one hboth with ⟨k, hk, hmem⟩
            rw [(comm_H10_all_blocks (hkill k hk) p q hmem hpq).2.2.2]
            rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
              rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hpq | exact False.elim (hboth ⟨by decide, by decide⟩) | simp
    · -- c = 2
      have hc0 : rotPlus 0 1 * X.1 = X.1 * rotPlus 0 1 := by simpa [cartanGen, mkSo55] using hcomm 0
      have hc2 : H10 2 * X.1 = X.1 * H10 2 := by simpa [cartanGen, mkSo55] using hcomm 2
      have hc3 : H10 3 * X.1 = X.1 * H10 3 := by simpa [cartanGen, mkSo55] using hcomm 3
      have hc4 : H10 4 * X.1 = X.1 * H10 4 := by simpa [cartanGen, mkSo55] using hcomm 4
      have hkill : ∀ k ∈ ({2, 3, 4} : Finset (Fin 5)), H10 k * X.1 = X.1 * H10 k := by
        intro k hk; fin_cases k <;> simp at hk <;> assumption
      have hrp0 := comm_rotPlus_entry (by decide : (0 : Fin 5) ≠ 1) hc0
      have hzM0 := hrp0 (Sum.inr 0) (by decide) (by decide)
      have hzM1 := hrp0 (Sum.inr 1) (by decide) (by decide)
      ext p q
      simp [Fin.sum_univ_five, cartanGen, cartanWitness, mkSo55]
      rcases p with p | p <;> rcases q with q | q
      · simp only [H10_inl_inl, rotPlus_inl_inl, rotMinus_inl_inl,
          mul_zero, add_zero, zero_add]
        by_cases hpq : p = q
        · subst hpq; rw [hdiagA p]
          rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;> simp
        · by_cases hboth : p.val ≤ 1 ∧ q.val ≤ 1
          · rcases hboth with ⟨hp1, hq1⟩
            have hp01 : p = 0 ∨ p = 1 := by
              rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
                first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hp1 (by decide)
            have hq01 : q = 0 ∨ q = 1 := by
              rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
                first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hq1 (by decide)
            rcases hp01 with rfl | rfl <;> rcases hq01 with rfl | rfl <;>
              first | exact absurd rfl hpq | simp [hAA 1 0]
          · rcases exists_mem_234_of_not_le_one hboth with ⟨k, hk, hmem⟩
            rw [(comm_H10_all_blocks (hkill k hk) p q hmem hpq).1]
            rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
              rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hpq | exact False.elim (hboth ⟨by decide, by decide⟩) | simp
      · simp only [H10_inl_inr, rotPlus_inl_inr, rotMinus_inl_inr,
          mul_zero, add_zero, zero_add]
        by_cases hboth : p.val ≤ 1 ∧ q.val ≤ 1
        · rcases hboth with ⟨hp1, hq1⟩
          have hp01 : p = 0 ∨ p = 1 := by
            rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
              first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hp1 (by decide)
          have hq01 : q = 0 ∨ q = 1 := by
            rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
              first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hq1 (by decide)
          rcases hp01 with rfl | rfl <;> rcases hq01 with rfl | rfl <;>
            simp [hzM0.1, hzM0.2.1, hzM1.1, hzM1.2.1]
        · by_cases hpq : p = q
          · subst hpq
            rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
              first | exact False.elim (hboth ⟨by decide, by decide⟩) | simp
          · rcases exists_mem_234_of_not_le_one hboth with ⟨k, hk, hmem⟩
            rw [(comm_H10_all_blocks (hkill k hk) p q hmem hpq).2.1]
            rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
              rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hpq | exact False.elim (hboth ⟨by decide, by decide⟩) | simp
      · rw [hCB p q]
        simp only [H10_inr_inl, rotPlus_inr_inl, rotMinus_inr_inl,
          mul_zero, add_zero, zero_add]
        by_cases hboth : p.val ≤ 1 ∧ q.val ≤ 1
        · rcases hboth with ⟨hp1, hq1⟩
          have hp01 : p = 0 ∨ p = 1 := by
            rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
              first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hp1 (by decide)
          have hq01 : q = 0 ∨ q = 1 := by
            rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
              first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hq1 (by decide)
          rcases hp01 with rfl | rfl <;> rcases hq01 with rfl | rfl <;>
            simp [hzM0.1, hzM0.2.1, hzM1.1, hzM1.2.1]
        · by_cases hpq : p = q
          · subst hpq
            rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
              first | exact False.elim (hboth ⟨by decide, by decide⟩) | simp
          · rcases exists_mem_234_of_not_le_one hboth with ⟨k, hk, hmem⟩
            rw [(comm_H10_all_blocks (hkill k hk) q p (by tauto) (Ne.symm hpq)).2.1]
            rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
              rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hpq | exact False.elim (hboth ⟨by decide, by decide⟩) | simp
      · simp only [H10_inr_inr, rotPlus_inr_inr, rotMinus_inr_inr,
          mul_zero, add_zero, zero_add]
        by_cases hpq : p = q
        · subst hpq; rw [hdiagD p]
          rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;> simp
        · by_cases hboth : p.val ≤ 1 ∧ q.val ≤ 1
          · rcases hboth with ⟨hp1, hq1⟩
            have hp01 : p = 0 ∨ p = 1 := by
              rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
                first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hp1 (by decide)
            have hq01 : q = 0 ∨ q = 1 := by
              rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
                first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hq1 (by decide)
            rcases hp01 with rfl | rfl <;> rcases hq01 with rfl | rfl <;>
              first | exact absurd rfl hpq | simp [hDD 1 0]
          · rcases exists_mem_234_of_not_le_one hboth with ⟨k, hk, hmem⟩
            rw [(comm_H10_all_blocks (hkill k hk) p q hmem hpq).2.2.2]
            rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
              rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hpq | exact False.elim (hboth ⟨by decide, by decide⟩) | simp
    · -- c = 3
      have hc0 : rotPlus 0 1 * X.1 = X.1 * rotPlus 0 1 := by simpa [cartanGen, mkSo55] using hcomm 0
      have hc1 : rotMinus 0 1 * X.1 = X.1 * rotMinus 0 1 := by simpa [cartanGen, mkSo55] using hcomm 1
      have hc2 : (rotPlus 2 3 + rotMinus 2 3) * X.1 = X.1 * (rotPlus 2 3 + rotMinus 2 3) := by
        simpa [cartanGen, mkSo55] using hcomm 2
      have hc3 : (H10 2 + H10 3) * X.1 = X.1 * (H10 2 + H10 3) := by
        simpa [cartanGen, mkSo55] using hcomm 3
      have hc4 : H10 4 * X.1 = X.1 * H10 4 := by simpa [cartanGen, mkSo55] using hcomm 4
      obtain ⟨hl1, hl2, hl3, hl4⟩ := comm_loxo_block (by decide : (2 : Fin 5) ≠ 3) X.2 hc2 hc3
      have hrp0 := comm_rotPlus_entry (by decide : (0 : Fin 5) ≠ 1) hc0
      have hrm0 := comm_rotMinus_entry (by decide : (0 : Fin 5) ≠ 1) hc1
      have hzA02 := hrp0 (Sum.inl 2) (by decide) (by decide)
      have hzA03 := hrp0 (Sum.inl 3) (by decide) (by decide)
      have hzM0 := hrp0 (Sum.inr 0) (by decide) (by decide)
      have hzM1 := hrp0 (Sum.inr 1) (by decide) (by decide)
      have hzM2 := hrp0 (Sum.inr 2) (by decide) (by decide)
      have hzM3 := hrp0 (Sum.inr 3) (by decide) (by decide)
      have hzB2 := hrm0 (Sum.inl 2) (by decide) (by decide)
      have hzB3 := hrm0 (Sum.inl 3) (by decide) (by decide)
      have hzD2 := hrm0 (Sum.inr 2) (by decide) (by decide)
      have hzD3 := hrm0 (Sum.inr 3) (by decide) (by decide)
      ext p q
      simp [Fin.sum_univ_five, cartanGen, cartanWitness, mkSo55]
      rcases p with p | p <;> rcases q with q | q
      · simp only [H10_inl_inl, rotPlus_inl_inl, rotMinus_inl_inl,
          mul_zero, add_zero, zero_add]
        by_cases hpq : p = q
        · subst hpq; rw [hdiagA p]
          rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;> simp
        · by_cases hp4 : p = 4 ∨ q = 4
          · rw [(comm_H10_all_blocks hc4 p q hp4 hpq).1]
            rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
              rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hpq | exact absurd hp4 (by decide) | simp
          · have hp4' : p ≠ 4 := fun h => hp4 (Or.inl h)
            have hq4' : q ≠ 4 := fun h => hp4 (Or.inr h)
            rcases fin5_eq_cases_ne4 hp4' with rfl | rfl | rfl | rfl <;>
              rcases fin5_eq_cases_ne4 hq4' with rfl | rfl | rfl | rfl <;>
              first
              | exact absurd rfl hpq
              | simp [hAA 1 0, hAA 3 2,
                  hzA02.1, hzA02.2.1, hzA02.2.2.1, hzA02.2.2.2,
                  hzA03.1, hzA03.2.1, hzA03.2.2.1, hzA03.2.2.2]
      · simp only [H10_inl_inr, rotPlus_inl_inr, rotMinus_inl_inr,
          mul_zero, add_zero, zero_add]
        by_cases h4 : p = 4 ∧ q = 4
        · rcases h4 with ⟨rfl, rfl⟩; simp
        · by_cases hpq4 : (p = 4 ∨ q = 4) ∧ p ≠ q
          · rw [(comm_H10_all_blocks hc4 p q hpq4.1 hpq4.2).2.1]
            rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
              rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hpq4.2 | exact absurd hpq4.1 (by decide) | simp
          · have hp4' : p ≠ 4 := fun hp =>
              if hq : q = 4 then h4 ⟨hp, hq⟩ else hpq4 ⟨Or.inl hp, fun h => hq (h.symm.trans hp)⟩
            have hq4' : q ≠ 4 := fun hq =>
              if hp : p = 4 then h4 ⟨hp, hq⟩ else hpq4 ⟨Or.inr hq, fun h => hp (h.trans hq)⟩
            rcases fin5_eq_cases_ne4 hp4' with rfl | rfl | rfl | rfl <;>
              rcases fin5_eq_cases_ne4 hq4' with rfl | rfl | rfl | rfl <;>
              simp [hl1, hl2, hl3,
                hzM0.1, hzM0.2.1, hzM1.1, hzM1.2.1, hzM2.1, hzM2.2.1, hzM3.1, hzM3.2.1,
                hzB2.2.2.1, hzB2.2.2.2, hzB3.2.2.1, hzB3.2.2.2]
      · rw [hCB p q]
        simp only [H10_inr_inl, rotPlus_inr_inl, rotMinus_inr_inl,
          mul_zero, add_zero, zero_add]
        by_cases h4 : p = 4 ∧ q = 4
        · rcases h4 with ⟨rfl, rfl⟩; simp
        · by_cases hpq4 : (p = 4 ∨ q = 4) ∧ p ≠ q
          · rw [(comm_H10_all_blocks hc4 q p (by tauto) hpq4.2.symm).2.1]
            rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
              rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hpq4.2 | exact absurd hpq4.1 (by decide) | simp
          · have hp4' : p ≠ 4 := fun hp =>
              if hq : q = 4 then h4 ⟨hp, hq⟩ else hpq4 ⟨Or.inl hp, fun h => hq (h.symm.trans hp)⟩
            have hq4' : q ≠ 4 := fun hq =>
              if hp : p = 4 then h4 ⟨hp, hq⟩ else hpq4 ⟨Or.inr hq, fun h => hp (h.trans hq)⟩
            rcases fin5_eq_cases_ne4 hp4' with rfl | rfl | rfl | rfl <;>
              rcases fin5_eq_cases_ne4 hq4' with rfl | rfl | rfl | rfl <;>
              simp [hl1, hl2, hl3,
                hzM0.1, hzM0.2.1, hzM1.1, hzM1.2.1, hzM2.1, hzM2.2.1, hzM3.1, hzM3.2.1,
                hzB2.2.2.1, hzB2.2.2.2, hzB3.2.2.1, hzB3.2.2.2]
      · simp only [H10_inr_inr, rotPlus_inr_inr, rotMinus_inr_inr,
          mul_zero, add_zero, zero_add]
        by_cases hpq : p = q
        · subst hpq; rw [hdiagD p]
          rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;> simp
        · by_cases hp4 : p = 4 ∨ q = 4
          · rw [(comm_H10_all_blocks hc4 p q hp4 hpq).2.2.2]
            rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
              rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hpq | exact absurd hp4 (by decide) | simp
          · have hp4' : p ≠ 4 := fun h => hp4 (Or.inl h)
            have hq4' : q ≠ 4 := fun h => hp4 (Or.inr h)
            rcases fin5_eq_cases_ne4 hp4' with rfl | rfl | rfl | rfl <;>
              rcases fin5_eq_cases_ne4 hq4' with rfl | rfl | rfl | rfl <;>
              first
              | exact absurd rfl hpq
              | simp [hl4, hDD 1 0, hDD 3 2,
                  hzD2.1, hzD2.2.1, hzD2.2.2.1, hzD2.2.2.2,
                  hzD3.1, hzD3.2.1, hzD3.2.2.1, hzD3.2.2.2]
    · -- c = 4
      have hc0 : rotPlus 0 1 * X.1 = X.1 * rotPlus 0 1 := by simpa [cartanGen, mkSo55] using hcomm 0
      have hc1 : rotMinus 0 1 * X.1 = X.1 * rotMinus 0 1 := by simpa [cartanGen, mkSo55] using hcomm 1
      have hc2 : rotPlus 2 3 * X.1 = X.1 * rotPlus 2 3 := by simpa [cartanGen, mkSo55] using hcomm 2
      have hc4 : H10 4 * X.1 = X.1 * H10 4 := by simpa [cartanGen, mkSo55] using hcomm 4
      have hrp0 := comm_rotPlus_entry (by decide : (0 : Fin 5) ≠ 1) hc0
      have hrm0 := comm_rotMinus_entry (by decide : (0 : Fin 5) ≠ 1) hc1
      have hrp2 := comm_rotPlus_entry (by decide : (2 : Fin 5) ≠ 3) hc2
      have hzA02 := hrp0 (Sum.inl 2) (by decide) (by decide)
      have hzA03 := hrp0 (Sum.inl 3) (by decide) (by decide)
      have hzM0 := hrp0 (Sum.inr 0) (by decide) (by decide)
      have hzM1 := hrp0 (Sum.inr 1) (by decide) (by decide)
      have hzM2 := hrp0 (Sum.inr 2) (by decide) (by decide)
      have hzM3 := hrp0 (Sum.inr 3) (by decide) (by decide)
      have hzN0 := hrp2 (Sum.inr 0) (by decide) (by decide)
      have hzN1 := hrp2 (Sum.inr 1) (by decide) (by decide)
      have hzN2 := hrp2 (Sum.inr 2) (by decide) (by decide)
      have hzN3 := hrp2 (Sum.inr 3) (by decide) (by decide)
      have hzD2 := hrm0 (Sum.inr 2) (by decide) (by decide)
      have hzD3 := hrm0 (Sum.inr 3) (by decide) (by decide)
      ext p q
      simp [Fin.sum_univ_five, cartanGen, cartanWitness, mkSo55]
      rcases p with p | p <;> rcases q with q | q
      · simp only [H10_inl_inl, rotPlus_inl_inl, rotMinus_inl_inl,
          mul_zero, add_zero, zero_add]
        by_cases hpq : p = q
        · subst hpq; rw [hdiagA p]
          rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;> simp
        · by_cases hp4 : p = 4 ∨ q = 4
          · rw [(comm_H10_all_blocks hc4 p q hp4 hpq).1]
            rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
              rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hpq | exact absurd hp4 (by decide) | simp
          · have hp4' : p ≠ 4 := fun h => hp4 (Or.inl h)
            have hq4' : q ≠ 4 := fun h => hp4 (Or.inr h)
            rcases fin5_eq_cases_ne4 hp4' with rfl | rfl | rfl | rfl <;>
              rcases fin5_eq_cases_ne4 hq4' with rfl | rfl | rfl | rfl <;>
              first
              | exact absurd rfl hpq
              | simp [hAA 1 0, hAA 3 2,
                  hzA02.1, hzA02.2.1, hzA02.2.2.1, hzA02.2.2.2,
                  hzA03.1, hzA03.2.1, hzA03.2.2.1, hzA03.2.2.2]
      · simp only [H10_inl_inr, rotPlus_inl_inr, rotMinus_inl_inr,
          mul_zero, add_zero, zero_add]
        by_cases h4 : p = 4 ∧ q = 4
        · rcases h4 with ⟨rfl, rfl⟩; simp
        · by_cases hpq4 : (p = 4 ∨ q = 4) ∧ p ≠ q
          · rw [(comm_H10_all_blocks hc4 p q hpq4.1 hpq4.2).2.1]
            rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
              rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hpq4.2 | exact absurd hpq4.1 (by decide) | simp
          · have hp4' : p ≠ 4 := fun hp =>
              if hq : q = 4 then h4 ⟨hp, hq⟩ else hpq4 ⟨Or.inl hp, fun h => hq (h.symm.trans hp)⟩
            have hq4' : q ≠ 4 := fun hq =>
              if hp : p = 4 then h4 ⟨hp, hq⟩ else hpq4 ⟨Or.inr hq, fun h => hp (h.trans hq)⟩
            rcases fin5_eq_cases_ne4 hp4' with rfl | rfl | rfl | rfl <;>
              rcases fin5_eq_cases_ne4 hq4' with rfl | rfl | rfl | rfl <;>
              simp [hzM0.1, hzM0.2.1, hzM1.1, hzM1.2.1, hzM2.1, hzM2.2.1, hzM3.1, hzM3.2.1,
                hzN0.1, hzN0.2.1, hzN1.1, hzN1.2.1, hzN2.1, hzN2.2.1, hzN3.1, hzN3.2.1]
      · rw [hCB p q]
        simp only [H10_inr_inl, rotPlus_inr_inl, rotMinus_inr_inl,
          mul_zero, add_zero, zero_add]
        by_cases h4 : p = 4 ∧ q = 4
        · rcases h4 with ⟨rfl, rfl⟩; simp
        · by_cases hpq4 : (p = 4 ∨ q = 4) ∧ p ≠ q
          · rw [(comm_H10_all_blocks hc4 q p (by tauto) hpq4.2.symm).2.1]
            rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
              rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hpq4.2 | exact absurd hpq4.1 (by decide) | simp
          · have hp4' : p ≠ 4 := fun hp =>
              if hq : q = 4 then h4 ⟨hp, hq⟩ else hpq4 ⟨Or.inl hp, fun h => hq (h.symm.trans hp)⟩
            have hq4' : q ≠ 4 := fun hq =>
              if hp : p = 4 then h4 ⟨hp, hq⟩ else hpq4 ⟨Or.inr hq, fun h => hp (h.trans hq)⟩
            rcases fin5_eq_cases_ne4 hp4' with rfl | rfl | rfl | rfl <;>
              rcases fin5_eq_cases_ne4 hq4' with rfl | rfl | rfl | rfl <;>
              simp [hzM0.1, hzM0.2.1, hzM1.1, hzM1.2.1, hzM2.1, hzM2.2.1, hzM3.1, hzM3.2.1,
                hzN0.1, hzN0.2.1, hzN1.1, hzN1.2.1, hzN2.1, hzN2.2.1, hzN3.1, hzN3.2.1]
      · simp only [H10_inr_inr, rotPlus_inr_inr, rotMinus_inr_inr,
          mul_zero, add_zero, zero_add]
        by_cases hpq : p = q
        · subst hpq; rw [hdiagD p]
          rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;> simp
        · by_cases hp4 : p = 4 ∨ q = 4
          · rw [(comm_H10_all_blocks hc4 p q hp4 hpq).2.2.2]
            rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl <;>
              rcases fin5_eq_cases q with rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hpq | exact absurd hp4 (by decide) | simp
          · have hp4' : p ≠ 4 := fun h => hp4 (Or.inl h)
            have hq4' : q ≠ 4 := fun h => hp4 (Or.inr h)
            rcases fin5_eq_cases_ne4 hp4' with rfl | rfl | rfl | rfl <;>
              rcases fin5_eq_cases_ne4 hq4' with rfl | rfl | rfl | rfl <;>
              first
              | exact absurd rfl hpq
              | simp [hDD 1 0, hDD 3 2,
                  hzD2.1, hzD2.2.1, hzD2.2.2.1, hzD2.2.2.2,
                  hzD3.1, hzD3.2.1, hzD3.2.2.1, hzD3.2.2.2]
  rw [hEq]
  exact (cartanFamily c).sum_mem fun i _ =>
    (cartanFamily c).smul_mem _ (LieSubalgebra.subset_lieSpan ⟨i, rfl⟩)

theorem cartanFamily_normalizer_eq_self (c : Fin 5) :
    (cartanFamily c).normalizer = cartanFamily c := by
  apply le_antisymm
  · intro X hX
    exact comm_all_cartanGen_mem c (mem_normalizer_cartanFamily_comm c hX)
  · exact LieSubalgebra.le_normalizer _

instance cartanFamily_isCartanSubalgebra (c : Fin 5) :
    (cartanFamily c).IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := cartanFamily_normalizer_eq_self c

instance hSplit_isCartanSubalgebra : hSplit.IsCartanSubalgebra :=
  cartanFamily_isCartanSubalgebra 0

instance hComp_isCartanSubalgebra : hComp.IsCartanSubalgebra :=
  cartanFamily_isCartanSubalgebra 4

/-! ## Non-existence of a purely compact Cartan subalgebra in `so(5,5)` -/

private theorem finrank_le_of_invariant_submodule {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Submodule ℝ (Module.End ℝ E))
    (hskew : ∀ A ∈ H, ∀ x y : E, ⟪A x, y⟫_ℝ = -⟪x, A y⟫_ℝ)
    (hcomm : ∀ A ∈ H, ∀ B ∈ H, A * B = B * A)
    (W : Submodule ℝ E)
    (hW_inv : ∀ A ∈ H, ∀ x ∈ W, A x ∈ W)
    (ih1 : ∀ (H1 : Submodule ℝ (Module.End ℝ W)),
      (∀ A ∈ H1, ∀ x y : W, ⟪A x, y⟫_ℝ = -⟪x, A y⟫_ℝ) →
      (∀ A ∈ H1, ∀ B ∈ H1, A * B = B * A) →
      Module.finrank ℝ H1 ≤ Module.finrank ℝ W / 2)
    (ih2 : ∀ (H2 : Submodule ℝ (Module.End ℝ Wᗮ)),
      (∀ A ∈ H2, ∀ x y : Wᗮ, ⟪A x, y⟫_ℝ = -⟪x, A y⟫_ℝ) →
      (∀ A ∈ H2, ∀ B ∈ H2, A * B = B * A) →
      Module.finrank ℝ H2 ≤ Module.finrank ℝ Wᗮ / 2) :
    Module.finrank ℝ H ≤ Module.finrank ℝ E / 2 := by
  have hWp_inv : ∀ A ∈ H, ∀ x ∈ Wᗮ, A x ∈ Wᗮ := by
    intro A hA x hx y hy
    have h1 := hskew A hA y x
    have h2 := hx (A y) (hW_inv A hA y hy)
    linarith
  let resW : H →ₗ[ℝ] Module.End ℝ W :=
    { toFun := fun A => A.1.restrict (fun x hx => hW_inv A.1 A.2 x hx)
      map_add' := by intro A B; ext x; rfl
      map_smul' := by intro r A; ext x; rfl }
  let resWp : H →ₗ[ℝ] Module.End ℝ Wᗮ :=
    { toFun := fun A => A.1.restrict (fun x hx => hWp_inv A.1 A.2 x hx)
      map_add' := by intro A B; ext x; rfl
      map_smul' := by intro r A; ext x; rfl }
  let H1 : Submodule ℝ (Module.End ℝ W) := LinearMap.range resW
  let H2 : Submodule ℝ (Module.End ℝ Wᗮ) := LinearMap.range resWp
  haveI : FiniteDimensional ℝ H1 := inferInstance
  haveI : FiniteDimensional ℝ H2 := inferInstance
  letI : Module.Free ℝ ↥H1 := Module.Free.of_divisionRing ℝ ↥H1
  letI : Module.Free ℝ ↥H2 := Module.Free.of_divisionRing ℝ ↥H2
  let phi : H →ₗ[ℝ] (H1 × H2) :=
    { toFun := fun A => (⟨resW A, LinearMap.mem_range_self resW A⟩,
        ⟨resWp A, LinearMap.mem_range_self resWp A⟩)
      map_add' := by intro A B; ext <;> rfl
      map_smul' := by intro r A; ext <;> rfl }
  have hphi_inj : Function.Injective phi := by
    rw [injective_iff_map_eq_zero]
    intro A hA
    have h1 : resW A = 0 := congrArg (fun p => (p.1 : Module.End ℝ W)) hA
    have h2 : resWp A = 0 := congrArg (fun p => (p.2 : Module.End ℝ Wᗮ)) hA
    apply Subtype.ext
    ext v
    have hv : v ∈ W ⊔ Wᗮ := by
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]
      trivial
    rcases Submodule.mem_sup.mp hv with ⟨w, hw, wp, hwp, rfl⟩
    have hw0 : A.1 w = 0 :=
      congrArg Subtype.val (LinearMap.congr_fun h1 ⟨w, hw⟩)
    have hwp0 : A.1 wp = 0 :=
      congrArg Subtype.val (LinearMap.congr_fun h2 ⟨wp, hwp⟩)
    simp [map_add, hw0, hwp0]
  have hle1 : Module.finrank ℝ H1 ≤ Module.finrank ℝ W / 2 := by
    refine ih1 H1 ?_ ?_
    · rintro _ ⟨A, rfl⟩ x y
      exact hskew A.1 A.2 x.1 y.1
    · rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
      ext x
      exact congrArg (fun T : Module.End ℝ E => T x.1) (hcomm A.1 A.2 B.1 B.2)
  have hle2 : Module.finrank ℝ H2 ≤ Module.finrank ℝ Wᗮ / 2 := by
    refine ih2 H2 ?_ ?_
    · rintro _ ⟨A, rfl⟩ x y
      exact hskew A.1 A.2 x.1 y.1
    · rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
      ext x
      exact congrArg (fun T : Module.End ℝ E => T x.1) (hcomm A.1 A.2 B.1 B.2)
  have hfin_le := LinearMap.finrank_le_finrank_of_injective hphi_inj
  rw [Module.finrank_prod] at hfin_le
  have hsum := W.finrank_add_finrank_orthogonal
  omega

private theorem finrank_commuting_skew_le_half (n : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = n →
      ∀ (H : Submodule ℝ (Module.End ℝ E)),
        (∀ A ∈ H, ∀ x y : E, ⟪A x, y⟫_ℝ = -⟪x, A y⟫_ℝ) →
        (∀ A ∈ H, ∀ B ∈ H, A * B = B * A) →
        Module.finrank ℝ H ≤ n / 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E _ _ _ hn H hskew hcomm
    rcases le_or_gt n 1 with hn1 | hn2
    · -- n = 0 or n = 1
      have hH_bot : H = ⊥ := by
        rw [eq_bot_iff]
        intro A hA
        rw [Submodule.mem_bot]
        ext v
        by_cases hv : v = 0
        · subst hv; simp
        · have hv_span : Submodule.span ℝ {v} = ⊤ := by
            apply Submodule.eq_top_of_finrank_eq
            rw [finrank_span_singleton hv]
            haveI : Nontrivial E := ⟨⟨v, 0, hv⟩⟩
            have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
            omega
          have hAv : A v ∈ Submodule.span ℝ {v} := hv_span ▸ trivial
          rcases Submodule.mem_span_singleton.mp hAv with ⟨c, hc⟩
          have h0 : ⟪A v, v⟫_ℝ = -⟪v, A v⟫_ℝ := hskew A hA v v
          rw [← hc, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at h0
          have hnorm : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
          have hc0 : c = 0 := by nlinarith
          rw [← hc, hc0, zero_smul, LinearMap.zero_apply]
      rw [hH_bot, finrank_bot]
      exact Nat.zero_le _
    · -- n ≥ 2
      by_cases hH : H = ⊥
      · rw [hH, finrank_bot]; exact Nat.zero_le _
      · by_cases hcase : ∃ A ∈ H, ¬ ∃ c : ℝ, A * A = c • (1 : Module.End ℝ E)
        · -- Case 1: some A^2 is not a scalar multiple of 1
          rcases hcase with ⟨A, hA, hnot⟩
          let T : Module.End ℝ E := A * A
          have hT : T.IsSymmetric := by
            intro x y
            simp only [T, Module.End.mul_apply]
            rw [hskew A hA (A x) y, hskew A hA x (A y), neg_neg]
          have hex_eig : ∃ μ : ℝ, Module.End.eigenspace T μ ≠ ⊥ := by
            by_contra hall
            push Not at hall
            have hbot : (⨆ μ : ℝ, Module.End.eigenspace T μ) = ⊥ := by
              simp [hall]
            have htop : (⊥ : Submodule ℝ E)ᗮ = ⊥ := by
              have hbot_orth := hT.orthogonalComplement_iSup_eigenspaces_eq_bot
              rwa [hbot] at hbot_orth
            have hbot_eq_top : (⊥ : Submodule ℝ E) = ⊤ :=
              Submodule.orthogonal_eq_bot_iff.mp (by simpa using htop)
            have h0 : Module.finrank ℝ E = 0 := by
              rw [← finrank_top (R := ℝ) (M := E), ← hbot_eq_top, finrank_bot]
            omega
          obtain ⟨μ, hμ⟩ := hex_eig
          let W := Module.End.eigenspace T μ
          have hW_ne_top : W ≠ ⊤ := by
            intro htop
            apply hnot
            refine ⟨μ, ?_⟩
            ext x
            have hx : x ∈ W := htop ▸ trivial
            exact (Module.End.mem_eigenspace_iff.mp hx)
          have hW_pos : 0 < Module.finrank ℝ W := by
            obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
            haveI : Nontrivial W := ⟨⟨⟨w, hw⟩, 0, Subtype.coe_ne_coe.mp hw0⟩⟩
            exact Module.finrank_pos
          have hWp_ne_bot : Wᗮ ≠ ⊥ := by
            intro hbot
            apply hW_ne_top
            exact Submodule.orthogonal_eq_bot_iff.mp hbot
          have hWp_pos : 0 < Module.finrank ℝ Wᗮ := by
            obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWp_ne_bot
            haveI : Nontrivial Wᗮ := ⟨⟨⟨w, hw⟩, 0, Subtype.coe_ne_coe.mp hw0⟩⟩
            exact Module.finrank_pos
          have hsum := W.finrank_add_finrank_orthogonal
          have hW_lt : Module.finrank ℝ W < n := by omega
          have hWp_lt : Module.finrank ℝ Wᗮ < n := by omega
          rw [← hn]
          refine finrank_le_of_invariant_submodule H hskew hcomm W ?_
            (ih (Module.finrank ℝ W) hW_lt rfl) (ih (Module.finrank ℝ Wᗮ) hWp_lt rfl)
          intro B hB x hx
          rw [Module.End.mem_eigenspace_iff] at hx ⊢
          have hTB : T * B = B * T := by
            calc
              T * B = A * (A * B) := by simp [T, mul_assoc]
              _ = A * (B * A) := by rw [hcomm A hA B hB]
              _ = (A * B) * A := by simp [mul_assoc]
              _ = (B * A) * A := by rw [hcomm A hA B hB]
              _ = B * T := by simp [T, mul_assoc]
          calc
            T (B x) = (T * B) x := rfl
            _ = (B * T) x := by rw [hTB]
            _ = B (T x) := rfl
            _ = B (μ • x) := by rw [hx]
            _ = μ • B x := map_smul B μ x
        · -- Case 2: every A ∈ H has A^2 = c • 1
          push Not at hcase
          have hex : ∃ A₀ ∈ H, A₀ ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot hH
          rcases hex with ⟨A₀, hA₀, hA₀_ne⟩
          rcases hcase A₀ hA₀ with ⟨c₀, hc₀⟩
          have hc₀_neg : c₀ < 0 := by
            have hx0 : ∃ x : E, A₀ x ≠ 0 := by
              by_contra h
              push Not at h
              apply hA₀_ne
              ext x
              exact h x
            rcases hx0 with ⟨x₀, hx₀⟩
            have hpos : 0 < ⟪A₀ x₀, A₀ x₀⟫_ℝ := real_inner_self_pos.mpr hx₀
            have hid : ⟪A₀ x₀, A₀ x₀⟫_ℝ = -c₀ * ⟪x₀, x₀⟫_ℝ := by
              rw [hskew A₀ hA₀ x₀ (A₀ x₀), ← Module.End.mul_apply, hc₀,
                LinearMap.smul_apply, one_apply_eq_self, real_inner_smul_right]
              ring
            have hx0_nonneg : 0 ≤ ⟪x₀, x₀⟫_ℝ := real_inner_self_nonneg
            nlinarith
          let J : Module.End ℝ E := (Real.sqrt (-c₀))⁻¹ • A₀
          have hJ_mem : J ∈ H := H.smul_mem _ hA₀
          have hJ_sq : J * J = -1 := by
            have hpos : 0 < -c₀ := by linarith
            have hc₀_ne : c₀ ≠ 0 := ne_of_lt hc₀_neg
            have hsq : Real.sqrt (-c₀) * Real.sqrt (-c₀) = -c₀ := Real.mul_self_sqrt hpos.le
            have hne : Real.sqrt (-c₀) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
            dsimp [J]
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hc₀, smul_smul]
            have hcoeff : (Real.sqrt (-c₀))⁻¹ * (Real.sqrt (-c₀))⁻¹ * c₀ = -1 := by
              calc
                (Real.sqrt (-c₀))⁻¹ * (Real.sqrt (-c₀))⁻¹ * c₀
                    = c₀ / (Real.sqrt (-c₀) * Real.sqrt (-c₀)) := by ring
                _ = c₀ / (-c₀) := by rw [hsq]
                _ = -1 := by field_simp [hc₀_ne]
            rw [hcoeff, neg_one_smul]
          by_cases hsub : H ≤ Submodule.span ℝ ({J} : Set (Module.End ℝ E))
          · have h1 := Submodule.finrank_mono hsub
            have h2 : Module.finrank ℝ (Submodule.span ℝ ({J} : Set (Module.End ℝ E))) ≤ 1 := by
              by_cases hJ0 : J = 0
              · rw [hJ0, Submodule.span_zero_singleton, finrank_bot]
                exact zero_le_one
              · rw [finrank_span_singleton hJ0]
            omega
          · obtain ⟨B, hB, hB_not⟩ := SetLike.not_le_iff_exists.mp hsub
            have hB_ne : B ≠ 0 := by
              intro h0
              apply hB_not
              rw [h0]
              exact Submodule.zero_mem _
            rcases hcase B hB with ⟨c, hc⟩
            have hc_neg : c < 0 := by
              have hx0 : ∃ x : E, B x ≠ 0 := by
                by_contra h
                push Not at h
                apply hB_ne
                ext x
                exact h x
              rcases hx0 with ⟨x₀, hx₀⟩
              have hpos : 0 < ⟪B x₀, B x₀⟫_ℝ := real_inner_self_pos.mpr hx₀
              have hid : ⟪B x₀, B x₀⟫_ℝ = -c * ⟪x₀, x₀⟫_ℝ := by
                rw [hskew B hB x₀ (B x₀), ← Module.End.mul_apply, hc,
                  LinearMap.smul_apply, one_apply_eq_self, real_inner_smul_right]
                ring
              have hx0_nonneg : 0 ≤ ⟪x₀, x₀⟫_ℝ := real_inner_self_nonneg
              nlinarith
            let K : Module.End ℝ E := (Real.sqrt (-c))⁻¹ • B
            have hK_mem : K ∈ H := H.smul_mem _ hB
            have hK_sq : K * K = -1 := by
              have hpos : 0 < -c := by linarith
              have hc_ne : c ≠ 0 := ne_of_lt hc_neg
              have hsq : Real.sqrt (-c) * Real.sqrt (-c) = -c := Real.mul_self_sqrt hpos.le
              have hne : Real.sqrt (-c) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
              dsimp [K]
              rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hc, smul_smul]
              have hcoeff : (Real.sqrt (-c))⁻¹ * (Real.sqrt (-c))⁻¹ * c = -1 := by
                calc
                  (Real.sqrt (-c))⁻¹ * (Real.sqrt (-c))⁻¹ * c
                      = c / (Real.sqrt (-c) * Real.sqrt (-c)) := by ring
                  _ = c / (-c) := by rw [hsq]
                  _ = -1 := by field_simp [hc_ne]
              rw [hcoeff, neg_one_smul]
            have hK_ne_J : K ≠ J := by
              intro hKJ
              apply hB_not
              have hpos : 0 < -c := by linarith
              have hne : Real.sqrt (-c) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
              have hB_eq : B = Real.sqrt (-c) • J := by
                rw [← hKJ]
                dsimp [K]
                rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
              rw [hB_eq]
              exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton J))
            have hK_ne_negJ : K ≠ -J := by
              intro hKJ
              apply hB_not
              have hpos : 0 < -c := by linarith
              have hne : Real.sqrt (-c) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
              have hB_eq : B = (-Real.sqrt (-c)) • J := by
                calc
                  B = Real.sqrt (-c) • K := by
                    dsimp [K]
                    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
                  _ = Real.sqrt (-c) • (-J) := by rw [hKJ]
                  _ = (-Real.sqrt (-c)) • J := by rw [smul_neg, neg_smul]
              rw [hB_eq]
              exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton J))
            let S : Module.End ℝ E := J * K
            have hS_sq : S * S = 1 := by
              calc
                (J * K) * (J * K) = J * (K * J) * K := by simp [mul_assoc]
                _ = J * (J * K) * K := by rw [hcomm K hK_mem J hJ_mem]
                _ = (J * J) * (K * K) := by simp [mul_assoc]
                _ = (-1) * (-1) := by rw [hJ_sq, hK_sq]
                _ = 1 := by simp
            have hJS : J * S = -K := by
              calc
                J * (J * K) = (J * J) * K := by simp [mul_assoc]
                _ = (-1) * K := by rw [hJ_sq]
                _ = -K := by simp
            have hS_ne_one : S ≠ 1 := by
              intro hS1
              apply hK_ne_negJ
              have h := hJS
              rw [hS1, mul_one] at h
              calc
                K = -(-K) := (neg_neg K).symm
                _ = -J := congrArg Neg.neg h.symm
            have hS_ne_negOne : S ≠ -1 := by
              intro hS1
              apply hK_ne_J
              have h := hJS
              rw [hS1, mul_neg, mul_one] at h
              exact neg_inj.mp h.symm
            let W : Submodule ℝ E := LinearMap.ker (S - 1)
            have hW_ne_bot : W ≠ ⊥ := by
              intro hbot
              apply hS_ne_negOne
              ext v
              have hv_in : (S + 1) v ∈ W := by
                rw [LinearMap.mem_ker]
                have hmul : (S - 1) * (S + 1) = 0 := by
                  calc
                    (S - 1) * (S + 1) = S * S - 1 := by noncomm_ring
                    _ = 0 := by rw [hS_sq, sub_self]
                change ((S - 1) * (S + 1)) v = 0
                rw [hmul, LinearMap.zero_apply]
              rw [hbot, Submodule.mem_bot] at hv_in
              simpa [LinearMap.add_apply, LinearMap.neg_apply, one_apply_eq_self] using
                eq_neg_of_add_eq_zero_left hv_in
            have hW_ne_top : W ≠ ⊤ := by
              intro htop
              apply hS_ne_one
              ext v
              have hv : v ∈ W := htop ▸ trivial
              rw [LinearMap.mem_ker] at hv
              simpa [LinearMap.sub_apply, one_apply_eq_self] using sub_eq_zero.mp hv
            have hW_pos : 0 < Module.finrank ℝ W := by
              obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot
              haveI : Nontrivial W := ⟨⟨⟨w, hw⟩, 0, Subtype.coe_ne_coe.mp hw0⟩⟩
              exact Module.finrank_pos
            have hWp_ne_bot : Wᗮ ≠ ⊥ := by
              intro hbot
              apply hW_ne_top
              exact Submodule.orthogonal_eq_bot_iff.mp hbot
            have hWp_pos : 0 < Module.finrank ℝ Wᗮ := by
              obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWp_ne_bot
              haveI : Nontrivial Wᗮ := ⟨⟨⟨w, hw⟩, 0, Subtype.coe_ne_coe.mp hw0⟩⟩
              exact Module.finrank_pos
            have hsum := W.finrank_add_finrank_orthogonal
            have hW_lt : Module.finrank ℝ W < n := by omega
            have hWp_lt : Module.finrank ℝ Wᗮ < n := by omega
            rw [← hn]
            refine finrank_le_of_invariant_submodule H hskew hcomm W ?_
              (ih (Module.finrank ℝ W) hW_lt rfl) (ih (Module.finrank ℝ Wᗮ) hWp_lt rfl)
            intro M hM x hx
            rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self] at hx ⊢
            have hSM : S * M = M * S := by
              calc
                (J * K) * M = J * (K * M) := by simp [mul_assoc]
                _ = J * (M * K) := by rw [hcomm K hK_mem M hM]
                _ = (J * M) * K := by simp [mul_assoc]
                _ = (M * J) * K := by rw [hcomm J hJ_mem M hM]
                _ = M * (J * K) := by simp [mul_assoc]
            have hSx : S x = x := sub_eq_zero.mp hx
            have hSMx : S (M x) = M x := by
              calc
                S (M x) = (S * M) x := rfl
                _ = (M * S) x := by rw [hSM]
                _ = M (S x) := rfl
                _ = M x := by rw [hSx]
            rw [hSMx, sub_self]

private theorem isLieAbelian_of_compact_nilpotent
    (H : LieSubalgebra ℝ so55Mat55) (hEven : ∀ X ∈ H, IsO55Even X.1)
    [LieRing.IsNilpotent H] : IsLieAbelian H := by
  have htriv : LieModule.IsTrivial ↥H ↥H := by
    rw [LieModule.trivial_iff_lower_central_eq_bot (R := ℝ)]
    obtain ⟨k, hk⟩ := LieModule.IsNilpotent.nilpotent (R := ℝ) (L := H) (M := H)
    have hstep : ∀ m : ℕ, LieModule.lowerCentralSeries ℝ H H (m + 2) = ⊥ →
        LieModule.lowerCentralSeries ℝ H H (m + 1) = ⊥ := by
      intro m hm
      rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.toSubmodule_inj,
        LieSubmodule.lieIdeal_oper_eq_linear_span', LieSubmodule.bot_toSubmodule,
        Submodule.span_eq_bot]
      rintro _ ⟨a, _, b, hb, rfl⟩
      have hmem1 : ⁅a, b⁆ ∈ LieModule.lowerCentralSeries ℝ H H (m + 1) := by
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) hb
      have hmem2 : ⁅a, ⁅a, b⁆⁆ ∈ LieModule.lowerCentralSeries ℝ H H (m + 2) := by
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) hmem1
      rw [hm, LieSubmodule.mem_bot] at hmem2
      have hdouble : a.1.1 * (a.1.1 * b.1.1 - b.1.1 * a.1.1) -
          (a.1.1 * b.1.1 - b.1.1 * a.1.1) * a.1.1 = 0 :=
        congrArg (fun z : H => z.1.1) hmem2
      have haT : a.1.1ᵀ = (-1 : ℝ) • a.1.1 := by
        rw [neg_one_smul]
        exact isO55Even_transpose (hEven a.1 a.2)
      have hzero : a.1.1 * b.1.1 - b.1.1 * a.1.1 = 0 :=
        frobenius_bracket_double_zero haT hdouble
      apply Subtype.ext
      apply Subtype.ext
      exact hzero
    have hdown : ∀ k : ℕ, LieModule.lowerCentralSeries ℝ H H k = ⊥ →
        LieModule.lowerCentralSeries ℝ H H 1 = ⊥ := by
      intro k
      induction k with
      | zero =>
        intro h0
        exact le_bot_iff.mp (h0 ▸ LieModule.antitone_lowerCentralSeries ℝ H H (Nat.zero_le 1))
      | succ k ih =>
        intro hk'
        rcases k with _ | m
        · exact hk'
        · exact ih (hstep m hk')
    exact hdown k hk
  exact htriv

private def plusBlock (X : Mat55) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => X (Sum.inl i) (Sum.inl j)

private def minusBlock (X : Mat55) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => X (Sum.inr i) (Sum.inr j)

private theorem isO55Even_block_decomp {X : Mat55} (hX : IsO55Even X) :
    X = Matrix.fromBlocks (plusBlock X) 0 0 (minusBlock X) ∧
    (plusBlock X)ᵀ + plusBlock X = 0 ∧ (minusBlock X)ᵀ + minusBlock X = 0 := by
  obtain ⟨hAA, hDD, _⟩ := so55Mat55_entries ((mem_so55Mat55_iff X).mpr hX.1)
  have hOff : ∀ i j, X (Sum.inl i) (Sum.inr j) = 0 ∧ X (Sum.inr i) (Sum.inl j) = 0 := by
    have hev : splitMetric * X * splitMetric = X := hX.2
    intro i j
    have h1 := congrFun (congrFun hev (Sum.inl i)) (Sum.inr j)
    have h2 := congrFun (congrFun hev (Sum.inr i)) (Sum.inl j)
    simp [splitMetric, Matrix.mul_apply, Matrix.one_apply, Matrix.zero_apply, Matrix.neg_apply,
      mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul, mul_neg, neg_mul,
      Fintype.sum_sum_type] at h1 h2
    have h1' : X (Sum.inl i) (Sum.inr j) = 0 := by linarith
    have h2' : X (Sum.inr i) (Sum.inl j) = 0 := by linarith
    exact ⟨h1', h2'⟩
  refine ⟨?_, ?_, ?_⟩
  · ext p q
    rcases p with i | i <;> rcases q with j | j
    · rfl
    · exact (hOff i j).1
    · exact (hOff i j).2
    · rfl
  · ext i j
    simp [plusBlock, hAA j i]
  · ext i j
    simp [minusBlock, hDD j i]

private theorem toEuclideanLin_skew_of_transpose_neg {A : Matrix (Fin 5) (Fin 5) ℝ}
    (hA : Aᵀ + A = 0) (x y : EuclideanSpace ℝ (Fin 5)) :
    ⟪Matrix.toEuclideanLin A x, y⟫_ℝ = -⟪x, Matrix.toEuclideanLin A y⟫_ℝ := by
  have hA' : ∀ i j, A j i = -A i j := fun i j => by
    have h := congrFun (congrFun hA j) i
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
    exact eq_neg_of_add_eq_zero_right h
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hA' j i, neg_mul, mul_neg, mul_comm (y.ofLp i), mul_assoc,
    mul_comm (x.ofLp j) (y.ofLp i), ← mul_assoc]

theorem no_purely_compact_abelian_rank5 (H : LieSubalgebra ℝ so55Mat55)
    (hEven : ∀ X ∈ H, IsO55Even X.1) [IsLieAbelian H] :
    Module.finrank ℝ H ≤ 4 := by
  let eE := Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis
  let projP : H →ₗ[ℝ] Module.End ℝ (EuclideanSpace ℝ (Fin 5)) :=
    { toFun := fun X => eE (plusBlock X.1.1)
      map_add' := fun X Y => by rw [← map_add]; rfl
      map_smul' := fun r X => by rw [← map_smul]; rfl }
  let projM : H →ₗ[ℝ] Module.End ℝ (EuclideanSpace ℝ (Fin 5)) :=
    { toFun := fun X => eE (minusBlock X.1.1)
      map_add' := fun X Y => by rw [← map_add]; rfl
      map_smul' := fun r X => by rw [← map_smul]; rfl }
  let H1 : Submodule ℝ (Module.End ℝ (EuclideanSpace ℝ (Fin 5))) := LinearMap.range projP
  let H2 : Submodule ℝ (Module.End ℝ (EuclideanSpace ℝ (Fin 5))) := LinearMap.range projM
  let _ : Module.Free ℝ ↥H1 := Module.Free.of_divisionRing ℝ ↥H1
  let _ : Module.Free ℝ ↥H2 := Module.Free.of_divisionRing ℝ ↥H2
  let phi : H →ₗ[ℝ] (H1 × H2) :=
    { toFun := fun X => (⟨projP X, LinearMap.mem_range_self projP X⟩,
        ⟨projM X, LinearMap.mem_range_self projM X⟩)
      map_add' := fun X Y => by apply Prod.ext <;> exact Subtype.ext (map_add _ X Y)
      map_smul' := fun r X => by
        apply Prod.ext <;> exact Subtype.ext (map_smul _ r X) }
  have hphi_inj : Function.Injective phi := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    have h1 : projP X = 0 := congrArg (fun p : H1 × H2 => p.1.1) hX
    have h2 : projM X = 0 := congrArg (fun p : H1 × H2 => p.2.1) hX
    have hP0 : plusBlock X.1.1 = 0 := eE.injective (by simpa [projP] using h1)
    have hM0 : minusBlock X.1.1 = 0 := eE.injective (by simpa [projM] using h2)
    have hdec := (isO55Even_block_decomp (hEven X.1 X.2)).1
    apply Subtype.ext
    apply Subtype.ext
    rw [hdec, hP0, hM0, Matrix.fromBlocks_zero]
    rfl
  have hcomm_mat : ∀ X Y : H,
      plusBlock X.1.1 * plusBlock Y.1.1 = plusBlock Y.1.1 * plusBlock X.1.1 ∧
      minusBlock X.1.1 * minusBlock Y.1.1 = minusBlock Y.1.1 * minusBlock X.1.1 := by
    intro X Y
    have hXY : ⁅X, Y⁆ = 0 := LieModule.IsTrivial.trivial X Y
    have hXY' : X.1.1 * Y.1.1 = Y.1.1 * X.1.1 :=
      sub_eq_zero.mp (congrArg (fun z : H => z.1.1) hXY)
    obtain ⟨hXd, _, _⟩ := isO55Even_block_decomp (hEven X.1 X.2)
    obtain ⟨hYd, _, _⟩ := isO55Even_block_decomp (hEven Y.1 Y.2)
    have hmul : Matrix.fromBlocks (plusBlock X.1.1 * plusBlock Y.1.1) 0 0
          (minusBlock X.1.1 * minusBlock Y.1.1) =
        Matrix.fromBlocks (plusBlock Y.1.1 * plusBlock X.1.1) 0 0
          (minusBlock Y.1.1 * minusBlock X.1.1) := by
      calc
        Matrix.fromBlocks (plusBlock X.1.1 * plusBlock Y.1.1) 0 0
            (minusBlock X.1.1 * minusBlock Y.1.1)
            = X.1.1 * Y.1.1 := by
                conv_rhs => rw [hXd, hYd]
                rw [Matrix.fromBlocks_multiply]
                simp
        _ = Y.1.1 * X.1.1 := hXY'
        _ = Matrix.fromBlocks (plusBlock Y.1.1 * plusBlock X.1.1) 0 0
            (minusBlock Y.1.1 * minusBlock X.1.1) := by
                conv_lhs => rw [hYd, hXd]
                rw [Matrix.fromBlocks_multiply]
                simp
    have hinj := (Matrix.fromBlocks_inj).mp hmul
    exact ⟨hinj.1, hinj.2.2.2⟩
  have hdimE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 5 := by
    simp
  have hle1 : Module.finrank ℝ H1 ≤ 5 / 2 := by
    refine finrank_commuting_skew_le_half 5 hdimE H1 ?_ ?_
    · rintro _ ⟨X, rfl⟩ x y
      have hskewP := (isO55Even_block_decomp (hEven X.1 X.2)).2.1
      change ⟪Matrix.toEuclideanLin (plusBlock X.1.1) x, y⟫_ℝ =
        -⟪x, Matrix.toEuclideanLin (plusBlock X.1.1) y⟫_ℝ
      exact toEuclideanLin_skew_of_transpose_neg hskewP x y
    · rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩
      dsimp [projP]
      rw [← map_mul, ← map_mul, (hcomm_mat X Y).1]
  have hle2 : Module.finrank ℝ H2 ≤ 5 / 2 := by
    refine finrank_commuting_skew_le_half 5 hdimE H2 ?_ ?_
    · rintro _ ⟨X, rfl⟩ x y
      have hskewM := (isO55Even_block_decomp (hEven X.1 X.2)).2.2
      change ⟪Matrix.toEuclideanLin (minusBlock X.1.1) x, y⟫_ℝ =
        -⟪x, Matrix.toEuclideanLin (minusBlock X.1.1) y⟫_ℝ
      exact toEuclideanLin_skew_of_transpose_neg hskewM x y
    · rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩
      dsimp [projM]
      rw [← map_mul, ← map_mul, (hcomm_mat X Y).2]
  have hfin := LinearMap.finrank_le_finrank_of_injective hphi_inj
  rw [Module.finrank_prod] at hfin
  omega

theorem no_purely_compact_nilpotent_rank5 (H : LieSubalgebra ℝ so55Mat55)
    (hEven : ∀ X ∈ H, IsO55Even X.1) [LieRing.IsNilpotent H] :
    Module.finrank ℝ H ≤ 4 := by
  haveI : IsLieAbelian H := isLieAbelian_of_compact_nilpotent H hEven
  exact no_purely_compact_abelian_rank5 H hEven

theorem no_purely_compact_cartan :
    ¬ ∃ H : LieSubalgebra ℝ so55Mat55,
      (∀ X ∈ H, IsO55Even X.1) ∧ H.IsCartanSubalgebra ∧ Module.finrank ℝ H = 5 := by
  rintro ⟨H, hEven, hCartan, hfin⟩
  haveI := hCartan
  have hle := no_purely_compact_nilpotent_rank5 H hEven
  omega

theorem no_purely_compact_cartan_subalgebra :
    ¬ ∃ H : LieSubalgebra ℝ so55Mat55,
      H ≤ so55EvenSubalgebra ∧ H.IsCartanSubalgebra ∧ Module.finrank ℝ H = 5 := by
  rintro ⟨H, hle, hCartan, hfin⟩
  exact no_purely_compact_cartan ⟨H, fun X hX => hle hX, hCartan, hfin⟩

/-! ## Real `45`-dimensional `D_5` root decomposition & Witt/Carrier bridges -/

def wittToStdMat : Matrix SplitIndex O55Witt.Index ℝ := fun p q =>
  match p with
  | Sum.inl i => if i = q.2 then 1 else 0
  | Sum.inr i => if i = q.2 then (if q.1 = 0 then 1 else -1) else 0

def stdToWittMat : Matrix O55Witt.Index SplitIndex ℝ := fun q p =>
  match p with
  | Sum.inl i => if q.2 = i then (1 / 2 : ℝ) else 0
  | Sum.inr i => if q.2 = i then (if q.1 = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) else 0

theorem stdToWittMat_mul_wittToStdMat : stdToWittMat * wittToStdMat = 1 := by
  ext q₁ q₂
  rcases q₁ with ⟨s1, i1⟩
  rcases q₂ with ⟨s2, i2⟩
  fin_cases s1 <;> fin_cases s2 <;>
    simp [Matrix.mul_apply, stdToWittMat, wittToStdMat, Matrix.one_apply,
      Fintype.sum_sum_type, eq_comm] <;>
    by_cases h : i1 = i2 <;> simp [h] <;> norm_num

theorem wittToStdMat_mul_stdToWittMat : wittToStdMat * stdToWittMat = 1 := by
  ext p₁ p₂
  rcases p₁ with i1 | i1 <;> rcases p₂ with i2 | i2 <;>
    simp [Matrix.mul_apply, stdToWittMat, wittToStdMat, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, eq_comm] <;>
    by_cases h : i1 = i2 <;> simp [h] <;> norm_num

def wittToMat55 (X : RealMat10) : Mat55 :=
  wittToStdMat * X * stdToWittMat

def mat55ToWittReal (A : Mat55) : RealMat10 :=
  stdToWittMat * A * wittToStdMat

@[simp] theorem wittToMat55_mat55ToWittReal (A : Mat55) :
    wittToMat55 (mat55ToWittReal A) = A := by
  calc
    wittToStdMat * (stdToWittMat * A * wittToStdMat) * stdToWittMat
        = (wittToStdMat * stdToWittMat) * A * (wittToStdMat * stdToWittMat) := by
            simp only [Matrix.mul_assoc]
    _ = A := by rw [wittToStdMat_mul_stdToWittMat, Matrix.one_mul, Matrix.mul_one]

@[simp] theorem mat55ToWittReal_wittToMat55 (X : RealMat10) :
    mat55ToWittReal (wittToMat55 X) = X := by
  calc
    stdToWittMat * (wittToStdMat * X * stdToWittMat) * wittToStdMat
        = (stdToWittMat * wittToStdMat) * X * (stdToWittMat * wittToStdMat) := by
            simp only [Matrix.mul_assoc]
    _ = X := by rw [stdToWittMat_mul_wittToStdMat, Matrix.one_mul, Matrix.mul_one]

def wittToMat55AlgEquiv : RealMat10 ≃ₐ[ℝ] Mat55 where
  toFun := wittToMat55
  invFun := mat55ToWittReal
  left_inv := mat55ToWittReal_wittToMat55
  right_inv := wittToMat55_mat55ToWittReal
  map_mul' := fun X Y => by
    dsimp [wittToMat55]
    calc
      wittToStdMat * (X * Y) * stdToWittMat
          = (wittToStdMat * X) * (stdToWittMat * wittToStdMat) * Y * stdToWittMat := by
              rw [stdToWittMat_mul_wittToStdMat, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
      _ = (wittToStdMat * X * stdToWittMat) * (wittToStdMat * Y * stdToWittMat) := by
              simp only [Matrix.mul_assoc]
  map_add' := fun X Y => by
    dsimp [wittToMat55]
    rw [Matrix.mul_add, Matrix.add_mul]
  commutes' := fun r => by
    dsimp [wittToMat55]
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, wittToStdMat_mul_stdToWittMat, Algebra.algebraMap_eq_smul_one]

private def realWittMetricMat : RealMat10 := fun p q =>
  if p = flipIndex q then 1 else 0

private theorem realWittMetricMat_sq : realWittMetricMat * realWittMetricMat = 1 := by
  ext p q
  simp only [Matrix.mul_apply, realWittMetricMat, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp [flipIndex_eq_iff, eq_comm]

private theorem realWittAdjoint_eq_conj (X : RealMat10) :
    realWittAdjoint X = realWittMetricMat * Xᵀ * realWittMetricMat := by
  ext p q
  simp only [realWittAdjoint, Matrix.mul_apply, realWittMetricMat, Matrix.transpose_apply]
  rw [Finset.sum_eq_single (flipIndex q)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (flipIndex p)]
    · simp
    · intro x _ hx
      have hpx : p ≠ flipIndex x := fun h => hx (by rw [h, flipIndex_flipIndex])
      simp [hpx]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem wittToStdMat_transpose_splitMetric_wittToStdMat :
    wittToStdMatᵀ * splitMetric * wittToStdMat = (2 : ℝ) • realWittMetricMat := by
  ext q₁ q₂
  rcases q₁ with ⟨s1, i1⟩
  rcases q₂ with ⟨s2, i2⟩
  fin_cases s1 <;> fin_cases s2 <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, wittToStdMat, splitMetric,
      fromBlocks_inl_inl, fromBlocks_inl_inr, fromBlocks_inr_inl, fromBlocks_inr_inr,
      Matrix.one_apply, Matrix.zero_apply, realWittMetricMat, flipIndex, flipSide,
      Fintype.sum_sum_type, eq_comm] <;>
    by_cases h : i1 = i2 <;> simp [h] <;> norm_num

private theorem splitMetric_mul_wittToStdMat :
    splitMetric * wittToStdMat = (2 : ℝ) • (stdToWittMatᵀ * realWittMetricMat) := by
  calc
    splitMetric * wittToStdMat
        = stdToWittMatᵀ * (wittToStdMatᵀ * splitMetric * wittToStdMat) := by
            have hT : stdToWittMatᵀ * wittToStdMatᵀ = 1 := by
              rw [← Matrix.transpose_mul, wittToStdMat_mul_stdToWittMat, Matrix.transpose_one]
            calc
              splitMetric * wittToStdMat = (1 : Mat55) * (splitMetric * wittToStdMat) := by
                rw [Matrix.one_mul]
              _ = (stdToWittMatᵀ * wittToStdMatᵀ) * (splitMetric * wittToStdMat) := by rw [hT]
              _ = stdToWittMatᵀ * (wittToStdMatᵀ * splitMetric * wittToStdMat) := by
                    simp only [Matrix.mul_assoc]
    _ = stdToWittMatᵀ * ((2 : ℝ) • realWittMetricMat) := by
          rw [wittToStdMat_transpose_splitMetric_wittToStdMat]
    _ = (2 : ℝ) • (stdToWittMatᵀ * realWittMetricMat) := by rw [Matrix.mul_smul]

theorem wittToMat55_mem_so55_iff (X : RealMat10) :
    wittToMat55 X ∈ so55Mat55 ↔ X ∈ realSplitO55Lie := by
  rw [mem_so55Mat55_iff, IsO55Lie]
  set M : Mat55 := (wittToMat55 X)ᵀ * splitMetric + splitMetric * (wittToMat55 X)
  have hM_iff : M = 0 ↔ wittToStdMatᵀ * M * wittToStdMat = 0 := by
    constructor
    · intro h; rw [h, Matrix.mul_zero, Matrix.zero_mul]
    · intro h
      have h' : stdToWittMatᵀ * (wittToStdMatᵀ * M * wittToStdMat) * stdToWittMat = 0 := by
        rw [h, Matrix.mul_zero, Matrix.zero_mul]
      have hL : stdToWittMatᵀ * wittToStdMatᵀ = 1 := by
        rw [← Matrix.transpose_mul, wittToStdMat_mul_stdToWittMat, Matrix.transpose_one]
      calc
        M = 1 * M * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (stdToWittMatᵀ * wittToStdMatᵀ) * M * (wittToStdMat * stdToWittMat) := by
              rw [hL, wittToStdMat_mul_stdToWittMat]
        _ = stdToWittMatᵀ * (wittToStdMatᵀ * M * wittToStdMat) * stdToWittMat := by
              simp only [Matrix.mul_assoc]
        _ = 0 := h'
  have hconj : wittToStdMatᵀ * M * wittToStdMat =
      (2 : ℝ) • (Xᵀ * realWittMetricMat + realWittMetricMat * X) := by
    have hL : wittToStdMatᵀ * stdToWittMatᵀ = 1 := by
      rw [← Matrix.transpose_mul, stdToWittMat_mul_wittToStdMat, Matrix.transpose_one]
    have hT1 : wittToStdMatᵀ * ((wittToMat55 X)ᵀ * splitMetric) * wittToStdMat =
        (2 : ℝ) • (Xᵀ * realWittMetricMat) := by
      dsimp [wittToMat55]
      rw [Matrix.transpose_mul, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc wittToStdMatᵀ stdToWittMatᵀ, hL, Matrix.one_mul,
        ← Matrix.mul_assoc wittToStdMatᵀ splitMetric wittToStdMat,
        wittToStdMat_transpose_splitMetric_wittToStdMat, Matrix.mul_smul]
    have hT2 : wittToStdMatᵀ * (splitMetric * wittToMat55 X) * wittToStdMat =
        (2 : ℝ) • (realWittMetricMat * X) := by
      dsimp [wittToMat55]
      calc
        wittToStdMatᵀ * (splitMetric * (wittToStdMat * X * stdToWittMat)) * wittToStdMat
            = (wittToStdMatᵀ * splitMetric * wittToStdMat) * X *
                (stdToWittMat * wittToStdMat) := by
                  simp only [Matrix.mul_assoc]
        _ = ((2 : ℝ) • realWittMetricMat) * X := by
              rw [wittToStdMat_transpose_splitMetric_wittToStdMat,
                stdToWittMat_mul_wittToStdMat, Matrix.mul_one]
        _ = (2 : ℝ) • (realWittMetricMat * X) := by rw [Matrix.smul_mul]
    calc
      wittToStdMatᵀ * M * wittToStdMat
          = wittToStdMatᵀ * ((wittToMat55 X)ᵀ * splitMetric) * wittToStdMat +
              wittToStdMatᵀ * (splitMetric * wittToMat55 X) * wittToStdMat := by
                simp only [M, Matrix.mul_add, Matrix.add_mul]
      _ = (2 : ℝ) • (Xᵀ * realWittMetricMat + realWittMetricMat * X) := by
            rw [hT1, hT2, smul_add]
  rw [hM_iff, hconj, smul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0)]
  change Xᵀ * realWittMetricMat + realWittMetricMat * X = 0 ↔ realWittAdjoint X = -X
  rw [realWittAdjoint_eq_conj]
  constructor
  · intro h
    have h' : realWittMetricMat * (Xᵀ * realWittMetricMat + realWittMetricMat * X) = 0 := by
      rw [h, Matrix.mul_zero]
    rw [Matrix.mul_add, ← Matrix.mul_assoc realWittMetricMat realWittMetricMat X,
      realWittMetricMat_sq, Matrix.one_mul, ← Matrix.mul_assoc] at h'
    exact eq_neg_of_add_eq_zero_left h'
  · intro h
    have h' : realWittMetricMat * (realWittMetricMat * Xᵀ * realWittMetricMat) =
        realWittMetricMat * (-X) := congrArg (realWittMetricMat * ·) h
    rw [← Matrix.mul_assoc realWittMetricMat, ← Matrix.mul_assoc realWittMetricMat,
      realWittMetricMat_sq, Matrix.one_mul, Matrix.mul_neg] at h'
    exact add_eq_zero_iff_eq_neg.mpr h'

def wittLieToSo55Mat55 : realSplitO55Lie ≃ₗ⁅ℝ⁆ so55Mat55 :=
  LieEquiv.ofSubalgebras realSplitO55Lie so55Mat55 wittToMat55AlgEquiv.toLieEquiv <| by
    ext A
    simp only [LieSubalgebra.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (wittToMat55_mem_so55_iff y).mpr hy
    · intro hA
      refine ⟨wittToMat55AlgEquiv.symm A, ?_, wittToMat55_mat55ToWittReal A⟩
      rw [← wittToMat55_mem_so55_iff]
      simpa [wittToMat55AlgEquiv] using hA

theorem wittToMat55_realCartanMatrix (h : Fin 5 → ℝ) :
    wittToMat55 (realCartanMatrix h) = cartanH h := by
  ext p q
  simp only [wittToMat55, cartanH, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, wittToStdMat, stdToWittMat, realCartanMatrix, realIndexWeight,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  rcases p with i | i <;> rcases q with j | j
  · simp [H10, fromBlocks_inl_inl, Matrix.zero_apply]
  · by_cases hij : i = j
    · subst hij; simp [H10, fromBlocks_inl_inr, Matrix.single_apply]; ring
    · simp [H10, fromBlocks_inl_inr, Matrix.single_apply, hij]
      symm
      exact Finset.sum_eq_zero (fun x _ => by by_cases hx : x = i <;> simp [hx, hij])
  · by_cases hij : i = j
    · subst hij; simp [H10, fromBlocks_inr_inl, Matrix.single_apply]; ring
    · simp [H10, fromBlocks_inr_inl, Matrix.single_apply, hij]
      symm
      exact Finset.sum_eq_zero (fun x _ => by by_cases hx : x = i <;> simp [hx, hij])
  · by_cases hij : i = j
    · subst hij; simp [H10, fromBlocks_inr_inr, Matrix.zero_apply]
    · simp [H10, fromBlocks_inr_inr, Matrix.zero_apply, hij]

/-- The `40` real `D_5` root eigenvectors in `Mat55`. -/
def rootVec10 (r : Root) : Mat55 :=
  wittToMat55 (realRootMatrix r)

theorem rootVec10_mem_so55 (r : Root) : rootVec10 r ∈ so55Mat55 := by
  rw [rootVec10, wittToMat55_mem_so55_iff]
  exact realWittAdjoint_rootMatrix r

theorem cartanH_bracket_rootVec10 (h : Fin 5 → ℝ) (r : Root) :
    ⁅cartanH h, rootVec10 r⁆ = realRootCharacter h r • rootVec10 r := by
  rw [← wittToMat55_realCartanMatrix h, rootVec10]
  change wittToMat55AlgEquiv (realCartanMatrix h) * wittToMat55AlgEquiv (realRootMatrix r) -
      wittToMat55AlgEquiv (realRootMatrix r) * wittToMat55AlgEquiv (realCartanMatrix h) =
    realRootCharacter h r • wittToMat55AlgEquiv (realRootMatrix r)
  rw [← map_mul wittToMat55AlgEquiv, ← map_mul wittToMat55AlgEquiv,
    ← map_sub wittToMat55AlgEquiv, ← map_smul wittToMat55AlgEquiv]
  exact congrArg wittToMat55 (realCartan_commutator_rootMatrix h r)

theorem H10_bracket_rootVec10 (k : Fin 5) (r : Root) :
    ⁅H10 k, rootVec10 r⁆ = (r.multiDegree k : ℝ) • rootVec10 r := by
  have hk : H10 k = cartanH (Pi.single k (1 : ℝ)) := by
    rw [cartanH]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hk_mem
      exact absurd (Finset.mem_univ k) hk_mem
  rw [hk, cartanH_bracket_rootVec10]
  congr 1
  rcases r with ⟨⟨⟨i, j⟩, hij⟩, ls, rs⟩
  have hij_ne : i ≠ j := ne_of_lt hij
  by_cases hki : k = i <;> by_cases hkj : k = j
  · exact absurd (hki.symm.trans hkj) hij_ne
  · subst hki
    cases ls <;> cases rs <;>
      simp [realRootCharacter, Root.multiDegree, Root.i, Root.j, Pi.single_eq_same,
        hij_ne, RootSign.value]
  · subst hkj
    cases ls <;> cases rs <;>
      simp [realRootCharacter, Root.multiDegree, Root.i, Root.j, Pi.single_eq_same,
        hij_ne.symm, RootSign.value]
  · simp [realRootCharacter, Root.multiDegree, Root.i, Root.j,
      Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj, hki, hkj]

def mat55ToWittComplex (X : Mat55) : Mat10 :=
  complexifyMatrix (mat55ToWittReal X)

theorem mat55ToWittComplex_mem_splitO55Lie {X : Mat55} (hX : X ∈ so55Mat55) :
    mat55ToWittComplex X ∈ splitO55Lie := by
  have hreal : mat55ToWittReal X ∈ realSplitO55Lie := by
    rw [← wittToMat55_mem_so55_iff, wittToMat55_mat55ToWittReal]
    exact hX
  change wittAdjoint (complexifyMatrix (mat55ToWittReal X)) =
    -complexifyMatrix (mat55ToWittReal X)
  ext p q
  have h := congrFun (congrFun hreal p) q
  simpa [wittAdjoint, realWittAdjoint, complexifyMatrix] using congrArg (fun r : ℝ => (r : ℂ)) h

theorem mat55ToWittComplex_rootVec10 (r : Root) :
    mat55ToWittComplex (rootVec10 r) = rootMatrix r := by
  rw [mat55ToWittComplex, rootVec10, mat55ToWittReal_wittToMat55, complexify_realRootMatrix]

theorem mat55ToWittComplex_cartanH (h : Fin 5 → ℝ) :
    mat55ToWittComplex (cartanH h) = cartanMatrix (fun i => (h i : ℂ)) := by
  rw [mat55ToWittComplex, ← wittToMat55_realCartanMatrix h, mat55ToWittReal_wittToMat55,
    complexify_realCartanMatrix]

/-! ## `45`-dimensional basis and adjoint direct sum decomposition -/

private def realBasisVec : Fin 5 ⊕ Root → realSplitO55Lie
  | Sum.inl k => ⟨realCartanMatrix (Pi.single k (1 : ℝ)), realWittAdjoint_cartanMatrix _⟩
  | Sum.inr r => realRootElement r

private def realWitness : Fin 5 ⊕ Root → O55Witt.Index × O55Witt.Index
  | Sum.inl k => (plus k, plus k)
  | Sum.inr r =>
    match r.leftSign, r.rightSign with
    | .pos, .pos => (plus r.i, minus r.j)
    | .neg, .neg => (minus r.i, plus r.j)
    | .pos, .neg => (plus r.i, plus r.j)
    | .neg, .pos => (plus r.j, plus r.i)

private theorem realBasisVec_witness (x y : Fin 5 ⊕ Root) :
    (realBasisVec y).1 (realWitness x).1 (realWitness x).2 = if y = x then (1 : ℝ) else 0 := by
  rcases x with k | r <;> rcases y with m | s
  · by_cases hmk : m = k
    · subst hmk
      simp [realBasisVec, realWitness, realCartanMatrix, realIndexWeight, plus]
    · simp [realBasisVec, realWitness, realCartanMatrix, realIndexWeight, plus, hmk]
  · rcases s with ⟨⟨⟨i, j⟩, hij⟩, ls, rs⟩
    have hij_ne : i ≠ j := ne_of_lt hij
    have hnot : ¬(k = i ∧ k = j) := fun ⟨h1, h2⟩ => hij_ne (h1.symm.trans h2)
    have hnot' : ¬(k = j ∧ k = i) := fun ⟨h1, h2⟩ => hnot ⟨h2, h1⟩
    cases ls <;> cases rs <;>
      simp [realBasisVec, realWitness, realRootElement, realRootMatrix, realMatrixUnit,
        plus, minus, Root.i, Root.j, hnot, hnot']
  · rcases r with ⟨⟨⟨i, j⟩, hij⟩, ls, rs⟩
    have hij_ne : i ≠ j := ne_of_lt hij
    cases ls <;> cases rs <;>
      simp [realBasisVec, realWitness, realCartanMatrix,
        plus, minus, Root.i, Root.j, hij_ne, hij_ne.symm]
  · by_cases heq : s = r
    · subst heq
      simp only [↓reduceIte]
      rcases s with ⟨⟨⟨i, j⟩, hij⟩, ls, rs⟩
      have hne : i ≠ j := ne_of_lt hij
      cases ls <;> cases rs <;>
        simp [realBasisVec, realWitness, realRootElement, realRootMatrix, realMatrixUnit,
          plus, minus, Root.i, Root.j, hne, hne.symm]
    · have hne_sum : (Sum.inr s : Fin 5 ⊕ Root) ≠ Sum.inr r := fun h => heq (Sum.inr.inj h)
      simp only [hne_sum, ↓reduceIte]
      rcases r with ⟨⟨⟨i₁, j₁⟩, hij₁⟩, ls₁, rs₁⟩
      rcases s with ⟨⟨⟨i₂, j₂⟩, hij₂⟩, ls₂, rs₂⟩
      have hcross1 : ¬(i₁ = j₂ ∧ j₁ = i₂) := by
        rintro ⟨h1, h2⟩
        have h1' : i₁.val = j₂.val := congrArg Fin.val h1
        have h2' : j₁.val = i₂.val := congrArg Fin.val h2
        have hij₁' : i₁.val < j₁.val := hij₁
        have hij₂' : i₂.val < j₂.val := hij₂
        omega
      have hcross2 : ¬(j₁ = i₂ ∧ i₁ = j₂) := fun ⟨h1, h2⟩ => hcross1 ⟨h2, h1⟩
      cases ls₁ <;> cases rs₁ <;> cases ls₂ <;> cases rs₂ <;>
        simp [realBasisVec, realWitness, realRootElement, realRootMatrix, realMatrixUnit,
          plus, minus, Root.i, Root.j, hcross1, hcross2]
      all_goals
        by_cases hij : i₁ = i₂ ∧ j₁ = j₂
        · exact False.elim (heq (by congr 1; exact Subtype.ext (Prod.ext hij.1.symm hij.2.symm)))
        · first
          | exact fun h1 h2 => hij ⟨h1, h2⟩
          | exact fun h1 h2 => hij ⟨h2, h1⟩
          | exact fun h1 h2 => hij ⟨h1.symm, h2.symm⟩
          | exact fun h1 h2 => hij ⟨h2.symm, h1.symm⟩

private theorem realBasisVec_linearIndependent : LinearIndependent ℝ realBasisVec := by
  rw [Fintype.linearIndependent_iff]
  intro f hf x
  have h := congrArg (fun X : realSplitO55Lie => X.1 (realWitness x).1 (realWitness x).2) hf
  simp only [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply, SetLike.val_smul,
    Matrix.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Matrix.zero_apply] at h
  have hsum : ∑ y : Fin 5 ⊕ Root,
      f y * (realBasisVec y).1 (realWitness x).1 (realWitness x).2 = f x := by
    refine (Finset.sum_eq_single x ?_ ?_).trans ?_
    · intro y _ hy
      simp [realBasisVec_witness, hy]
    · intro hx; exact absurd (Finset.mem_univ x) hx
    · simp [realBasisVec_witness]
  linarith

private theorem realBasisVec_span_top :
    Submodule.span ℝ (Set.range realBasisVec) = ⊤ := by
  rw [eq_top_iff]
  intro X _
  let c : Fin 5 ⊕ Root → ℝ := fun x => X.1 (realWitness x).1 (realWitness x).2
  let D : realSplitO55Lie := X - ∑ x : Fin 5 ⊕ Root, c x • realBasisVec x
  have hDw : ∀ x : Fin 5 ⊕ Root, D.1 (realWitness x).1 (realWitness x).2 = 0 := by
    intro x
    simp only [D, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum,
      SetLike.val_smul, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hsum : ∑ y : Fin 5 ⊕ Root,
        c y * (realBasisVec y).1 (realWitness x).1 (realWitness x).2 = c x := by
      refine (Finset.sum_eq_single x ?_ ?_).trans ?_
      · intro y _ hy
        simp [realBasisVec_witness, hy]
      · intro hx; exact absurd (Finset.mem_univ x) hx
      · simp [realBasisVec_witness]
    rw [hsum]
    exact sub_self _
  have hDskew : ∀ p q : O55Witt.Index, D.1 (flipIndex q) (flipIndex p) = -D.1 p q := by
    intro p q
    exact congrFun (congrFun D.2 p) q
  have hD_pp : ∀ i j : Axis, D.1 (plus i) (plus j) = 0 := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hDw (Sum.inr ⟨⟨(i, j), hij⟩, .pos, .neg⟩)
    · exact hDw (Sum.inl i)
    · exact hDw (Sum.inr ⟨⟨(j, i), hji⟩, .neg, .pos⟩)
  have hD_pm : ∀ i j : Axis, D.1 (plus i) (minus j) = 0 := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hDw (Sum.inr ⟨⟨(i, j), hij⟩, .pos, .pos⟩)
    · have h := hDskew (plus i) (minus i)
      simp only [flip_plus, flip_minus] at h
      linarith
    · have h := hDskew (plus i) (minus j)
      simp only [flip_plus, flip_minus] at h
      have hji' := hDw (Sum.inr ⟨⟨(j, i), hji⟩, .pos, .pos⟩)
      dsimp [realWitness, Root.i, Root.j] at hji'
      linarith
  have hD_mp : ∀ i j : Axis, D.1 (minus i) (plus j) = 0 := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hDw (Sum.inr ⟨⟨(i, j), hij⟩, .neg, .neg⟩)
    · have h := hDskew (minus i) (plus i)
      simp only [flip_plus, flip_minus] at h
      linarith
    · have h := hDskew (minus i) (plus j)
      simp only [flip_plus, flip_minus] at h
      have hji' := hDw (Sum.inr ⟨⟨(j, i), hji⟩, .neg, .neg⟩)
      dsimp [realWitness, Root.i, Root.j] at hji'
      linarith
  have hD_mm : ∀ i j : Axis, D.1 (minus i) (minus j) = 0 := by
    intro i j
    have h := hDskew (minus i) (minus j)
    simp only [flip_minus] at h
    have hij := hD_pp j i
    linarith
  have hD0 : D = 0 := by
    apply Subtype.ext
    ext p q
    rcases p with ⟨sp, i⟩
    rcases q with ⟨sq, j⟩
    fin_cases sp <;> fin_cases sq
    · exact hD_pp i j
    · exact hD_pm i j
    · exact hD_mp i j
    · exact hD_mm i j
  have hXeq : X = ∑ x : Fin 5 ⊕ Root, c x • realBasisVec x :=
    sub_eq_zero.mp hD0
  rw [hXeq]
  exact Submodule.sum_mem _ fun x _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

def so55BasisVec : Fin 5 ⊕ Root → so55Mat55
  | Sum.inl k => ⟨H10 k, H10_mem_so55 k⟩
  | Sum.inr r => ⟨rootVec10 r, rootVec10_mem_so55 r⟩

private theorem so55BasisVec_inl (k : Fin 5) :
    so55BasisVec (Sum.inl k) = cartanGen 0 k := by
  fin_cases k <;> rfl

private theorem so55BasisVec_eq_map (x : Fin 5 ⊕ Root) :
    so55BasisVec x = wittLieToSo55Mat55 (realBasisVec x) := by
  apply Subtype.ext
  rcases x with k | r
  · change H10 k = wittToMat55 (realCartanMatrix (Pi.single k (1 : ℝ)))
    rw [wittToMat55_realCartanMatrix, cartanH]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · rfl

def so55Basis : Module.Basis (Fin 5 ⊕ Root) ℝ so55Mat55 :=
  (Module.Basis.mk realBasisVec_linearIndependent (le_of_eq realBasisVec_span_top.symm)).map
    wittLieToSo55Mat55.toLinearEquiv
    |>.reindex (Equiv.refl _)

theorem so55Basis_apply (x : Fin 5 ⊕ Root) : so55Basis x = so55BasisVec x := by
  rw [so55Basis, Module.Basis.coe_reindex, Equiv.refl_symm, Equiv.coe_refl, Function.comp_id,
    Module.Basis.map_apply, Module.Basis.mk_apply, so55BasisVec_eq_map]
  rfl

theorem finrank_so55Mat55 : Module.finrank ℝ so55Mat55 = 45 := by
  rw [Module.finrank_eq_card_basis so55Basis, Fintype.card_sum, Fintype.card_fin, root_card]

def rootSubspace (r : Root) : Submodule ℝ so55Mat55 :=
  Submodule.span ℝ {⟨rootVec10 r, rootVec10_mem_so55 r⟩}

theorem finrank_rootSubspace (r : Root) : Module.finrank ℝ (rootSubspace r) = 1 := by
  rw [rootSubspace, finrank_span_singleton]
  intro h0
  have hne : realRootElement r ≠ 0 := by
    intro hr
    have h1 := congrArg (fun x : realSplitO55Lie =>
      x.1 (realWitness (Sum.inr r)).1 (realWitness (Sum.inr r)).2) hr
    have hw := realBasisVec_witness (Sum.inr r) (Sum.inr r)
    simp at hw
    dsimp [realBasisVec] at hw
    simp [hw] at h1
  apply hne
  apply wittLieToSo55Mat55.injective
  rw [map_zero]
  exact h0

theorem so55_hSplit_compl_roots :
    IsCompl hSplit.toSubmodule (⨆ r : Root, rootSubspace r) := by
  have h1 : hSplit.toSubmodule =
      Submodule.span ℝ (so55Basis '' Set.range Sum.inl) := by
    rw [hSplit, cartanFamily_toSubmodule]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      rw [so55Basis_apply, so55BasisVec_inl]
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      rw [so55Basis_apply, so55BasisVec_inl]
  have h2 : (⨆ r : Root, rootSubspace r) =
      Submodule.span ℝ (so55Basis '' Set.range Sum.inr) := by
    simp_rw [rootSubspace, ← Submodule.span_iUnion]
    congr 1
    ext x
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_image, Set.mem_range,
      exists_exists_eq_and]
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨r, ?_⟩
      rw [so55Basis_apply]
      rfl
    · rintro ⟨r, rfl⟩
      refine ⟨r, ?_⟩
      rw [so55Basis_apply]
      rfl
  rw [h1, h2]
  have hcompl : IsCompl (Set.range (Sum.inl : Fin 5 → Fin 5 ⊕ Root))
      (Set.range (Sum.inr : Root → Fin 5 ⊕ Root)) := by
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨k, rfl⟩ ⟨r, hr⟩
      exact Sum.inl_ne_inr hr.symm
    · rw [codisjoint_iff]
      ext x
      rcases x with k | r <;> simp
  exact so55Basis.linearIndependent.isCompl_span_image so55Basis.span_eq hcompl

theorem so55_adjoint_directSum :
    DirectSum.IsInternal (fun o : Option Root =>
      match o with
      | none => hSplit.toSubmodule
      | some r => rootSubspace r) := by
  let S : Option Root → Submodule ℝ so55Mat55
    | none => hSplit.toSubmodule
    | some r => rootSubspace r
  have hS_none : S none = Submodule.span ℝ (so55Basis '' {x | ∃ k, x = Sum.inl k}) := by
    change hSplit.toSubmodule = _
    rw [hSplit, cartanFamily_toSubmodule]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨Sum.inl k, ⟨k, rfl⟩, by rw [so55Basis_apply, so55BasisVec_inl]⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, by rw [so55Basis_apply, so55BasisVec_inl]⟩
  have hS_some : ∀ r : Root, S (some r) = Submodule.span ℝ (so55Basis '' {Sum.inr r}) := by
    intro r
    change rootSubspace r = _
    rw [rootSubspace, Set.image_singleton, so55Basis_apply, so55BasisVec]
  have hind : iSupIndep S := by
    rw [iSupIndep_def]
    intro o
    cases o with
    | none =>
      refine so55_hSplit_compl_roots.disjoint.mono_right ?_
      refine iSup₂_le fun o' ho' => ?_
      rcases o' with _ | r
      · exact False.elim (ho' rfl)
      · exact le_iSup rootSubspace r
    | some r =>
      have hdisj_idx : Disjoint ({Sum.inr r} : Set (Fin 5 ⊕ Root)) {x | x ≠ Sum.inr r} := by
        rw [Set.disjoint_left]
        intro x hx hne
        exact hne hx
      refine (so55Basis.linearIndependent.disjoint_span_image hdisj_idx).mono ?_ ?_
      · exact le_of_eq (hS_some r)
      · refine iSup₂_le fun o' ho' => ?_
        rcases o' with _ | r'
        · rw [hS_none]
          exact Submodule.span_mono (Set.image_mono fun _ ⟨k, hk⟩ => hk ▸ Sum.inl_ne_inr)
        · rw [hS_some r']
          have hne : r' ≠ r := fun h => ho' (congrArg some h)
          exact Submodule.span_mono (Set.image_mono (Set.singleton_subset_iff.mpr (by simp [hne])))
  have htop : (⨆ o : Option Root, S o) = ⊤ := by
    rw [iSup_option]
    exact so55_hSplit_compl_roots.sup_eq_top
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop

/-! ## Bridge to `O55Representation.so55LieSubalgebra` (`Fin 10 → ℝ`) -/

private def splitIndexEquivFin10 : SplitIndex ≃ Fin 10 :=
  finSumFinEquiv.trans (finCongr rfl)

private theorem reindex_finSumFinEquiv_splitMetric :
    Matrix.reindexAlgEquiv ℝ ℝ splitIndexEquivFin10 splitMetric = O55Form := by
  ext i j
  simp only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
    splitMetric, O55Form, Matrix.diagonal_apply]
  have hfin : ∀ a : Fin 10,
      (∃ k : Fin 5, splitIndexEquivFin10.symm a = Sum.inl k) ↔ a.val < 5 := by
    intro a
    rw [← splitIndexEquivFin10.apply_symm_apply a]
    rcases splitIndexEquivFin10.symm a with k | k
    · fin_cases k <;> decide
    · fin_cases k <;> decide
  by_cases hij : i = j
  · subst hij
    rcases hs : splitIndexEquivFin10.symm i with k | k
    · have hi : i.val < 5 := (hfin i).mp ⟨k, hs⟩
      simp [hi, hs, fromBlocks_inl_inl]
    · have hi : ¬ i.val < 5 := by
        intro h
        obtain ⟨k', hk'⟩ := (hfin i).mpr h
        rw [hs] at hk'
        exact Sum.inr_ne_inl hk'
      simp [hi, hs, fromBlocks_inr_inr]
  · have hsymm : splitIndexEquivFin10.symm i ≠ splitIndexEquivFin10.symm j :=
      fun h => hij (splitIndexEquivFin10.symm.injective h)
    rcases hs1 : splitIndexEquivFin10.symm i with k1 | k1 <;>
      rcases hs2 : splitIndexEquivFin10.symm j with k2 | k2
    · have hk : k1 ≠ k2 := fun h => hsymm (by rw [hs1, hs2, h])
      simp [hij, hs1, hs2, fromBlocks_inl_inl, hk]
    · simp [hij, hs1, hs2, fromBlocks_inl_inr]
    · simp [hij, hs1, hs2, fromBlocks_inr_inl]
    · have hk : k1 ≠ k2 := fun h => hsymm (by rw [hs1, hs2, h])
      simp [hij, hs1, hs2, fromBlocks_inr_inr, hk]

def so55Mat55ToO55LieEquiv : so55Mat55 ≃ₗ⁅ℝ⁆ so55LieSubalgebra :=
  (skewAdjointMatricesLieSubalgebraEquivTranspose splitMetric
    (Matrix.reindexAlgEquiv ℝ ℝ splitIndexEquivFin10)
    (fun A => by ext i j; rfl)).trans
    (LieEquiv.ofEq _ so55LieSubalgebra (by
      rw [reindex_finSumFinEquiv_splitMetric, so55LieSubalgebra]))

theorem finrank_o55Representation_so55LieSubalgebra :
    Module.finrank ℝ so55LieSubalgebra = 45 := by
  rw [so55Mat55ToO55LieEquiv.symm.toLinearEquiv.finrank_eq, finrank_so55Mat55]

end InfoGeometry.Orthogonal.O55CartanClassification

end noncomputable section

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import InfoGeometry.Algebra.IdempotentCornerCommutant

set_option autoImplicit false

/-!
# Concrete inequivalent matrix corners

This candidate supplies a direct obstruction to ring isomorphism between a
rank-one and a rank-two corner in `M₃(ℝ)`: the first corner is commutative,
while the second contains two explicit noncommuting elements.
-/

namespace InfoGeometry.Experimental.PeirceCornerCounterexamples

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

def rankOneMatrix : Mat3 := !![1, 0, 0; 0, 0, 0; 0, 0, 0]

theorem rankOne : IsIdempotentElem rankOneMatrix := by
  change rankOneMatrix * rankOneMatrix = rankOneMatrix
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rankOneMatrix, Matrix.mul_apply, Fin.sum_univ_three]

def rankTwoMatrix : Mat3 := !![0, 0, 0; 0, 1, 0; 0, 0, 1]

theorem rankTwo : IsIdempotentElem rankTwoMatrix := by
  change rankTwoMatrix * rankTwoMatrix = rankTwoMatrix
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rankTwoMatrix, Matrix.mul_apply, Fin.sum_univ_three]

private theorem rankOne_corner_entry (x : rankOne.Corner) (i j : Fin 3)
    (h : i ≠ 0 ∨ j ≠ 0) : x.val i j = 0 := by
  have hx := (Subsemigroup.mem_corner_iff rankOne).mp x.2
  have hl := congrArg (fun A : Mat3 => A i j) hx.1
  have hr := congrArg (fun A : Mat3 => A i j) hx.2
  fin_cases i <;> fin_cases j
  all_goals norm_num at h
  all_goals simp [rankOneMatrix, Matrix.mul_apply, Fin.sum_univ_three] at hl hr ⊢
  all_goals first | exact hl.symm | exact hr.symm

private theorem rankOne_corner_eq_single (x : rankOne.Corner) :
    x.val = Matrix.single 0 0 (x.val 0 0) := by
  ext i j
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      simp
    · have hzero := rankOne_corner_entry x 0 j (Or.inr hj)
      have hj0 : (0 : Fin 3) ≠ j := Ne.symm hj
      simp [hj0, hzero]
  · have hzero := rankOne_corner_entry x i j (Or.inl hi)
    have hi0 : (0 : Fin 3) ≠ i := Ne.symm hi
    simp [hi0, hzero]

private theorem rankOne_corner_commutative (x y : rankOne.Corner) : x * y = y * x := by
  apply Subtype.ext
  change x.val * y.val = y.val * x.val
  rw [rankOne_corner_eq_single x, rankOne_corner_eq_single y]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.single_apply, mul_comm]

private theorem rankOne_corner_no_zero_divisors (x y : rankOne.Corner)
    (hxy : x * y = 0) : x = 0 ∨ y = 0 := by
  have h00 : x.val 0 0 * y.val 0 0 = 0 := by
    have hxy' : x.val * y.val = 0 := congrArg Subtype.val hxy
    have h := congrArg (fun A : Mat3 => A 0 0) hxy'
    rw [rankOne_corner_eq_single x, rankOne_corner_eq_single y,
      Matrix.mul_apply, Fin.sum_univ_three] at h
    simpa [Matrix.single_apply] using h
  rcases mul_eq_zero.mp h00 with hx | hy
  · left
    apply Subtype.ext
    rw [rankOne_corner_eq_single x]
    ext i j
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j
        change x.val 0 0 = 0
        exact hx
      · have hj0 : (0 : Fin 3) ≠ j := Ne.symm hj
        change (Matrix.single 0 0 (x.val 0 0)) 0 j = (0 : Mat3) 0 j
        simp [hj0]
    · have hi0 : (0 : Fin 3) ≠ i := Ne.symm hi
      change (Matrix.single 0 0 (x.val 0 0)) i j = (0 : Mat3) i j
      simp [hi0]
  · right
    apply Subtype.ext
    rw [rankOne_corner_eq_single y]
    ext i j
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j
        change y.val 0 0 = 0
        exact hy
      · have hj0 : (0 : Fin 3) ≠ j := Ne.symm hj
        change (Matrix.single 0 0 (y.val 0 0)) 0 j = (0 : Mat3) 0 j
        simp [hj0]
    · have hi0 : (0 : Fin 3) ≠ i := Ne.symm hi
      change (Matrix.single 0 0 (y.val 0 0)) i j = (0 : Mat3) i j
      simp [hi0]

def rankTwoE11 : rankTwo.Corner := by
  refine ⟨!![0, 0, 0; 0, 1, 0; 0, 0, 0], ?_⟩
  apply (Subsemigroup.mem_corner_iff rankTwo).2
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [rankTwoMatrix, Matrix.mul_apply, Fin.sum_univ_three]

def rankTwoE12 : rankTwo.Corner := by
  refine ⟨!![0, 0, 0; 0, 0, 1; 0, 0, 0], ?_⟩
  apply (Subsemigroup.mem_corner_iff rankTwo).2
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [rankTwoMatrix, Matrix.mul_apply, Fin.sum_univ_three]

private theorem rankTwo_corner_noncommutative_witness :
    rankTwoE11 * rankTwoE12 ≠ rankTwoE12 * rankTwoE11 := by
  intro h
  have h12 := congrArg (fun A : Mat3 => A 1 2) (congrArg Subtype.val h)
  change (rankTwoE11.val * rankTwoE12.val) 1 2 =
    (rankTwoE12.val * rankTwoE11.val) 1 2 at h12
  norm_num [rankTwoE11, rankTwoE12, Matrix.mul_apply, Fin.sum_univ_three] at h12

def topLeft2Unit (i j : Fin 2) : Mat3 :=
  Matrix.single (Fin.castSucc i) (Fin.castSucc j) (1 : ℝ)

def topLeft2Support : Mat3 := !![1, 0, 0; 0, 1, 0; 0, 0, 0]

def bottomRightProjection : Mat3 := !![0, 0, 0; 0, 0, 0; 0, 0, 1]

private lemma mat3_single_mul_single (i j k l : Fin 3) (a b : ℝ) :
    Matrix.single i j a * Matrix.single k l b =
      if j = k then Matrix.single i l (a * b) else 0 := by
  ext r s
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · by_cases hjk : j = k
    · subst hjk
      simp only [Matrix.single_apply, ↓reduceIte, mul_ite, mul_zero]
      by_cases hi : i = r <;> by_cases hl : l = s <;> simp [hi, hl]
    · simp [Matrix.single_apply, hjk, Ne.symm hjk]
  · intro x _ hx
    simp [Matrix.single_apply, Ne.symm hx]
  · simp

private lemma topLeft2Support_eq_single_add :
    topLeft2Support = Matrix.single 0 0 (1 : ℝ) + Matrix.single 1 1 (1 : ℝ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [topLeft2Support, Matrix.single_apply]

private lemma bottomRightProjection_eq_single :
    bottomRightProjection = Matrix.single 2 2 (1 : ℝ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [bottomRightProjection, Matrix.single_apply]

def topLeft2MatrixUnits :
    InfoGeometry.Algebra.IdempotentCornerCommutant.MatrixUnitCorner.PartialMatrixUnits Mat3 2 :=
  ⟨topLeft2Unit,
    ⟨fun i j k l => by
      dsimp [topLeft2Unit]
      rw [mat3_single_mul_single, one_mul]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : Fin.castSucc j ≠ Fin.castSucc k :=
          fun h => hjk (Fin.castSucc_inj.mp h)
        simp [hjk, hne],
     fun i j => by
      ext a b
      simp [topLeft2Unit, Matrix.star_apply, Matrix.single_apply, and_comm]⟩⟩

def topLeft2AmbientCommutant : Subring Mat3 where
  carrier := {A | ∀ i j : Fin 2,
    A * topLeft2MatrixUnits.e i j = topLeft2MatrixUnits.e i j * A}
  zero_mem' := by intro i j; simp
  one_mem' := by intro i j; simp
  add_mem' {A B} hA hB i j := by
    rw [add_mul, mul_add, hA i j, hB i j]
  neg_mem' {A} hA i j := by rw [neg_mul, mul_neg, hA i j]
  mul_mem' {A B} hA hB i j := by
    calc
      (A * B) * topLeft2MatrixUnits.e i j =
          A * (B * topLeft2MatrixUnits.e i j) := by rw [mul_assoc]
      _ = A * (topLeft2MatrixUnits.e i j * B) := by rw [hB i j]
      _ = (A * topLeft2MatrixUnits.e i j) * B := by rw [mul_assoc]
      _ = (topLeft2MatrixUnits.e i j * A) * B := by rw [hA i j]
      _ = topLeft2MatrixUnits.e i j * (A * B) := by rw [mul_assoc]

def topLeft2SupportInCommutant : topLeft2AmbientCommutant :=
  ⟨topLeft2Support, by
    intro i j
    change topLeft2Support * topLeft2Unit i j = topLeft2Unit i j * topLeft2Support
    rw [topLeft2Support_eq_single_add]
    dsimp [topLeft2Unit]
    rw [add_mul, mul_add, mat3_single_mul_single, mat3_single_mul_single,
      mat3_single_mul_single, mat3_single_mul_single]
    fin_cases i <;> fin_cases j <;> simp⟩

def bottomRightInCommutant : topLeft2AmbientCommutant :=
  ⟨bottomRightProjection, by
    intro i j
    change bottomRightProjection * topLeft2Unit i j = topLeft2Unit i j * bottomRightProjection
    rw [bottomRightProjection_eq_single]
    dsimp [topLeft2Unit]
    rw [mat3_single_mul_single, mat3_single_mul_single]
    have hi : (2 : Fin 3) ≠ Fin.castSucc i := Fin.ne_of_val_ne (by simp; omega)
    have hj : Fin.castSucc j ≠ (2 : Fin 3) := Fin.ne_of_val_ne (by simp; omega)
    simp [hi, hj]⟩

private theorem topLeft2Support_ne_zero : topLeft2SupportInCommutant ≠ 0 := by
  intro h
  have h00 := congrArg (fun A : Mat3 => A 0 0) (congrArg Subtype.val h)
  norm_num [topLeft2SupportInCommutant, topLeft2Support] at h00

private theorem bottomRight_ne_zero : bottomRightInCommutant ≠ 0 := by
  intro h
  have h22 := congrArg (fun A : Mat3 => A 2 2) (congrArg Subtype.val h)
  norm_num [bottomRightInCommutant, bottomRightProjection] at h22

private theorem topLeft2Support_mul_bottomRight :
    topLeft2SupportInCommutant * bottomRightInCommutant = 0 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [topLeft2SupportInCommutant, bottomRightInCommutant,
      topLeft2Support, bottomRightProjection, Matrix.mul_apply,
      Fin.sum_univ_three]

/-- The ambient commutant of the embedded top-left `M₂(ℝ)` matrix units is
not ring-isomorphic to the rank-one corner. The commutant contains two
nonzero elements with zero product; every zero product in the rank-one corner
has a zero factor. -/
theorem ambient_relCommutant_not_ringEquiv_corner :
    ¬ Nonempty (rankOne.Corner ≃+* topLeft2AmbientCommutant) := by
  rintro ⟨f⟩
  have hpre : f.symm topLeft2SupportInCommutant *
      f.symm bottomRightInCommutant = 0 := by
    apply f.injective
    calc
      f (f.symm topLeft2SupportInCommutant * f.symm bottomRightInCommutant) =
          f (f.symm topLeft2SupportInCommutant) *
            f (f.symm bottomRightInCommutant) := map_mul f _ _
      _ = topLeft2SupportInCommutant * bottomRightInCommutant := by
        simp
      _ = f 0 := by rw [topLeft2Support_mul_bottomRight, map_zero]
  rcases rankOne_corner_no_zero_divisors _ _ hpre with hzero | hzero
  · exact topLeft2Support_ne_zero (by
      have := congrArg f hzero
      simpa using this)
  · exact bottomRight_ne_zero (by
      have := congrArg f hzero
      simpa using this)

/-- The two indicated corners are not ring-isomorphic: commutativity is
preserved by a ring equivalence, but the explicit matrix units in the
rank-two corner do not commute. -/
theorem heterogeneous_corners_not_ringEquiv :
    ¬ Nonempty (rankOne.Corner ≃+* rankTwo.Corner) := by
  rintro ⟨f⟩
  have hcomm (x y : rankOne.Corner) : x * y = y * x :=
    rankOne_corner_commutative x y
  have h := congrArg f (hcomm (f.symm rankTwoE11) (f.symm rankTwoE12))
  have h' : rankTwoE11 * rankTwoE12 = rankTwoE12 * rankTwoE11 := by
    simpa using h
  exact rankTwo_corner_noncommutative_witness h'

end InfoGeometry.Experimental.PeirceCornerCounterexamples

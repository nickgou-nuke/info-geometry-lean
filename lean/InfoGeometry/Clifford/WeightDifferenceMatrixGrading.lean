/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Weight-difference grades and their finite-spectrum obstructions

For a diagonal integer-weight operator `H`, the matrix unit `Eᵢⱼ` has adjoint
weight `w i - w j`. This gives an integer root grading on the matrix-unit
basis. The grades need not be one-dimensional and need not occupy every
integer: repeated weights cause collisions, while gaps in the weight set cause
missing degrees. These are concrete limits on treating an integer grading as
a canonical five-grade or as a full copy of `ℤ`.
-/

namespace InfoGeometry.Clifford.WeightDifferenceMatrixGrading

/-- Diagonal operator associated to an integer weight on a finite index set. -/
def weightDiagonal {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (w : ι → ℤ) : Matrix ι ι R := Matrix.diagonal fun i => (w i : R)

/-- The matrix unit from column `j` to row `i`. -/
def matrixUnit {ι R : Type*} [DecidableEq ι] [Ring R] (i j : ι) : Matrix ι ι R :=
  Matrix.single i j (1 : R)

/-- Root degree induced by a diagonal weight. -/
def weightDifference {ι : Type*} (w : ι → ℤ) (i j : ι) : ℤ := w i - w j

/-- Coordinatewise integer weight on a finite basis. This permits independent
diagonal grading operators, indexed by an arbitrary coordinate type `κ`. -/
def multiWeightDiagonal {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (w : ι → κ → ℤ) (a : κ) : Matrix ι ι R :=
  weightDiagonal (R := R) (fun i => w i a)

/-- The joint root weight of the matrix unit `Eᵢⱼ`: the difference of its
endpoint weights in every diagonal coordinate. -/
def multiWeightDifference {ι κ : Type*} (w : ι → κ → ℤ) (i j : ι) : κ → ℤ :=
  fun a => w i a - w j a

/-- Coordinate grading operators commute because all their entries are integer
casts on the diagonal, hence central even when the coefficient ring is
noncommutative. -/
theorem multiWeightDiagonal_commute {ι κ R : Type*} [Fintype ι]
    [DecidableEq ι] [Ring R] (w : ι → κ → ℤ) (a b : κ) :
    multiWeightDiagonal (R := R) w a * multiWeightDiagonal (R := R) w b =
      multiWeightDiagonal (R := R) w b * multiWeightDiagonal (R := R) w a := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [multiWeightDiagonal, weightDiagonal]
    change ((w i a : ℤ) : R) * ((w i b : ℤ) : R) =
      ((w i b : ℤ) : R) * ((w i a : ℤ) : R)
    exact (Int.cast_commute (w i a) ((w i b : ℤ) : R)).eq
  · simp [multiWeightDiagonal, weightDiagonal, hij]

/-- Joint weights add under composition of matrix units. -/
theorem multiWeightDifference_add {ι κ : Type*} (w : ι → κ → ℤ)
    (i j k : ι) :
    multiWeightDifference w i j + multiWeightDifference w j k =
      multiWeightDifference w i k := by
  funext a
  simp [multiWeightDifference]

/-- Each matrix unit is an eigenvector of the adjoint action of the weight
diagonal, with eigenvalue equal to the difference of its endpoint weights. -/
theorem diagonal_commutator_matrixUnit {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Ring R] (w : ι → ℤ) (i j : ι) :
    weightDiagonal (R := R) w * matrixUnit (R := R) i j -
        matrixUnit (R := R) i j * weightDiagonal (R := R) w =
      ((weightDifference w i j : ℤ) : R) • matrixUnit (R := R) i j := by
  have hleft : weightDiagonal (R := R) w * matrixUnit (R := R) i j =
      (w i : R) • matrixUnit (R := R) i j := by
    ext a b
    by_cases hab : a = i ∧ j = b
    · rcases hab with ⟨rfl, rfl⟩
      simp [weightDiagonal, matrixUnit]
    · have hab' : ¬(i = a ∧ j = b) := by simpa [eq_comm] using hab
      simp [weightDiagonal, matrixUnit, hab']
  have hright : matrixUnit (R := R) i j * weightDiagonal (R := R) w =
      (w j : R) • matrixUnit (R := R) i j := by
    ext a b
    by_cases hab : a = i ∧ j = b
    · rcases hab with ⟨rfl, rfl⟩
      simp [weightDiagonal, matrixUnit, Matrix.mul_diagonal]
    · have hab' : ¬(i = a ∧ j = b) := by simpa [eq_comm] using hab
      simp [weightDiagonal, matrixUnit, Matrix.mul_diagonal, hab']
  rw [hleft, hright]
  simp [weightDifference, sub_smul, Int.cast_sub]

/-- Every matrix unit is a simultaneous eigenvector of all the diagonal
coordinate operators, with its joint root weight given by endpoint
differences. The eigenvalues are interpreted in `R`, so characteristic can
identify distinct integer weights. -/
theorem multiWeightDiagonal_commutator_matrixUnit
    {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (w : ι → κ → ℤ) (a : κ) (i j : ι) :
    multiWeightDiagonal (R := R) w a * matrixUnit (R := R) i j -
        matrixUnit (R := R) i j * multiWeightDiagonal (R := R) w a =
      ((multiWeightDifference w i j a : ℤ) : R) • matrixUnit (R := R) i j := by
  simpa [multiWeightDiagonal, multiWeightDifference, weightDifference,
    Int.cast_sub] using
    (diagonal_commutator_matrixUnit (R := R) (fun i => w i a) i j)

/-- If `Eᵢⱼ Eₖₗ` is nonzero, its joint degree is the sum of the two input
degrees. This is the matrix-unit root-space composition rule. -/
theorem multiWeight_product_degree_add {ι κ : Type*}
    (w : ι → κ → ℤ) (i j k l : ι) :
    (j = k → multiWeightDifference w i l =
      multiWeightDifference w i j + multiWeightDifference w k l) := by
  intro hjk
  subst k
  exact (multiWeightDifference_add w i j l).symm

/-- The square of the adjoint action of a diagonal integer-weight matrix acts
 on a matrix unit by the square of its weight difference. The generic statement
uses a commutative coefficient ring; in small characteristic the cast
eigenvalue can vanish. -/
theorem diagonal_double_commutator_matrixUnit {ι R : Type*} [Fintype ι]
    [DecidableEq ι] [CommRing R] (w : ι → ℤ) (i j : ι) :
    let H := weightDiagonal (R := R) w
    let E := matrixUnit (R := R) i j
    H * (H * E - E * H) - (H * E - E * H) * H =
      (((weightDifference w i j) ^ 2 : ℤ) : R) • E := by
  dsimp
  have hcomm := diagonal_commutator_matrixUnit (R := R) w i j
  rw [hcomm, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hcomm]
  rw [smul_smul, ← Int.cast_mul]
  simp only [pow_two]

/-- Composable matrix units add their weight-difference grades. -/
theorem weightDifference_add {ι : Type*} (w : ι → ℤ) (i j k : ι) :
    weightDifference w i j + weightDifference w j k =
      weightDifference w i k := by
  simp [weightDifference]

/-- Matrix-unit multiplication is composable exactly when the middle indices
match; in that case the root grades add. -/
theorem matrixUnit_mul_matrixUnit {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Ring R]
    (i j k l : ι) :
    matrixUnit (R := R) i j * matrixUnit (R := R) k l =
      if j = k then matrixUnit (R := R) i l else (0 : Matrix ι ι R) := by
  by_cases hjk : j = k
  · subst k
    simp [matrixUnit]
  · simp [matrixUnit, hjk]

/-- The matrix-unit commutator is the difference of its two composable root
terms. Each surviving term has the sum of the input joint weights. -/
theorem matrixUnit_commutator_formula {ι R : Type*} [Fintype ι]
    [DecidableEq ι] [Ring R] (i j k l : ι) :
    matrixUnit (R := R) i j * matrixUnit (R := R) k l -
        matrixUnit (R := R) k l * matrixUnit (R := R) i j =
      (if j = k then matrixUnit (R := R) i l else 0) -
        (if l = i then matrixUnit (R := R) k j else 0) := by
  rw [matrixUnit_mul_matrixUnit, matrixUnit_mul_matrixUnit]

/-- Both possible nonzero terms in a matrix-unit commutator have the additive
joint degree. This is the combinatorial root-space grading law, independent of
the coefficient characteristic. -/
theorem matrixUnit_commutator_degree_add {ι κ : Type*}
    (w : ι → κ → ℤ) (i j k l : ι) :
    (j = k → multiWeightDifference w i l =
      multiWeightDifference w i j + multiWeightDifference w k l) ∧
    (l = i → multiWeightDifference w k j =
      multiWeightDifference w i j + multiWeightDifference w k l) := by
  constructor
  · exact multiWeight_product_degree_add w i j k l
  · intro hli
    subst l
    funext a
    simp [multiWeightDifference]

/-- A repeated adjacent weight difference yields distinct matrix units in the
same grade. The grade decomposition therefore need not have rank one. -/
theorem repeated_weight_difference_counterexample :
    weightDifference (fun i : Fin 3 => (i.val : ℤ)) 0 1 =
      weightDifference (fun i : Fin 3 => (i.val : ℤ)) 1 2 ∧
    matrixUnit (R := ℤ) (0 : Fin 3) 1 ≠ matrixUnit 1 2 := by
  constructor
  · norm_num [weightDifference]
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [matrixUnit, Matrix.single_apply] at h01

/-- For weights `0,2`, degree `1` is absent: this diagonal adjoint action is
not a full integer grading despite its integer-valued labels. -/
theorem even_weight_gap_counterexample :
    weightDifference (fun i : Fin 2 => (2 * i.val : ℤ)) 0 1 = -2 ∧
    weightDifference (fun i : Fin 2 => (2 * i.val : ℤ)) 1 0 = 2 ∧
    weightDifference (fun i : Fin 2 => (2 * i.val : ℤ)) 0 0 = 0 ∧
    (∀ i j : Fin 2,
      weightDifference (fun k : Fin 2 => (2 * k.val : ℤ)) i j ≠ 1) := by
  refine ⟨by norm_num [weightDifference], by norm_num [weightDifference],
    by norm_num [weightDifference], ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [weightDifference]

/-- In characteristic two, distinct integer root degrees can induce the same
adjoint eigenvalue: weights `0` and `2` have a nonzero degree-`-2` matrix
unit, but its commutator with the diagonal operator is zero. -/
theorem characteristic_two_grade_collapse :
    weightDifference (fun i : Fin 2 => (2 * i.val : ℤ)) 0 1 = -2 ∧
    (((weightDifference (fun i : Fin 2 => (2 * i.val : ℤ)) 0 1 : ℤ) : ZMod 2) = 0) ∧
    matrixUnit (R := ZMod 2) (0 : Fin 2) 1 ≠ 0 ∧
    weightDiagonal (R := ZMod 2) (fun i : Fin 2 => (2 * i.val : ℤ)) *
        matrixUnit (R := ZMod 2) 0 1 -
      matrixUnit (R := ZMod 2) 0 1 *
        weightDiagonal (R := ZMod 2) (fun i : Fin 2 => (2 * i.val : ℤ)) = 0 := by
  have hdeg : weightDifference (fun i : Fin 2 => (2 * i.val : ℤ)) 0 1 = -2 := by
    norm_num [weightDifference]
  have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  have hcast : ((-2 : ℤ) : ZMod 2) = 0 := by
    change -(2 : ZMod 2) = 0
    rw [htwo]
    simp
  refine ⟨hdeg, ?_, ?_, ?_⟩
  · simpa only [hdeg] using hcast
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [matrixUnit, Matrix.single_apply] at h01
  · rw [diagonal_commutator_matrixUnit]
    change ((-2 : ℤ) : ZMod 2) • _ = 0
    rw [hcast, zero_smul]

/-! ## Support decomposition of the full matrix algebra -/

/-- The submodule of matrices supported on one exact integer-valued joint
weight. This is a combinatorial grade: it is indexed before mapping integer
weights into the coefficient ring, so distinct grades remain independent even
when the coefficient characteristic later identifies their eigenvalues. -/
def jointWeightSpace {ι κ R : Type*} [DecidableEq ι] [Ring R]
    (w : ι → κ → ℤ) (μ : κ → ℤ) : Submodule R (Matrix ι ι R) where
  carrier := {X | ∀ i j, multiWeightDifference w i j ≠ μ → X i j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY i j hweight
    change X i j + Y i j = 0
    rw [hX i j hweight, hY i j hweight]
    simp
  smul_mem' := by
    intro c X hX i j hweight
    change c * X i j = 0
    rw [hX i j hweight]
    simp

/-- The canonical component of a matrix supported at joint weight `μ`. -/
noncomputable def jointWeightComponent {ι κ R : Type*} [DecidableEq ι] [Ring R]
    (w : ι → κ → ℤ) (μ : κ → ℤ) (X : Matrix ι ι R) : Matrix ι ι R := by
  classical
  exact fun i j => if multiWeightDifference w i j = μ then X i j else 0

/-- Every canonical component belongs to its exact support grade. -/
theorem jointWeightComponent_mem {ι κ R : Type*} [DecidableEq ι] [Ring R]
    (w : ι → κ → ℤ) (μ : κ → ℤ) (X : Matrix ι ι R) :
    jointWeightComponent w μ X ∈ jointWeightSpace w μ := by
  classical
  intro i j hweight
  simp [jointWeightComponent, hweight]

/-- A matrix unit belongs to the grade indexed by the difference of its
endpoint weights. -/
theorem matrixUnit_mem_jointWeightSpace {ι κ R : Type*} [DecidableEq ι]
    [Ring R] (w : ι → κ → ℤ) (i j : ι) :
    matrixUnit (R := R) i j ∈ jointWeightSpace w (multiWeightDifference w i j) := by
  intro a b hab
  by_cases ha : a = i <;> by_cases hb : b = j
  · subst a
    subst b
    exact (hab rfl).elim
  · rw [matrixUnit, Matrix.single_apply_of_ne]
    intro h
    exact hb h.2.symm
  · rw [matrixUnit, Matrix.single_apply_of_ne]
    intro h
    exact ha h.1.symm
  · rw [matrixUnit, Matrix.single_apply_of_ne]
    intro h
    exact ha h.1.symm

/-- Over a nontrivial coefficient ring, a matrix unit belongs to exactly the
grade given by its endpoint difference. -/
theorem matrixUnit_mem_jointWeightSpace_iff {ι κ R : Type*} [DecidableEq ι]
    [Ring R] [Nontrivial R] (w : ι → κ → ℤ) (μ : κ → ℤ) (i j : ι) :
    matrixUnit (R := R) i j ∈ jointWeightSpace w μ ↔
      multiWeightDifference w i j = μ := by
  constructor
  · intro h
    by_contra hne
    have hzero := h i j hne
    simp [matrixUnit] at hzero
  · intro h a b hab
    by_cases heq : a = i ∧ b = j
    · rcases heq with ⟨rfl, rfl⟩
      exact (hab h).elim
    · rw [matrixUnit, Matrix.single_apply_of_ne]
      intro h'
      exact heq ⟨h'.1.symm, h'.2.symm⟩

/-- Two matrix units share an exact joint grade precisely when their endpoint
weight differences agree. Repeated roots therefore produce higher-dimensional
grades, rather than a rank-one grading. -/
theorem matrixUnits_share_jointWeight_iff {ι κ R : Type*} [DecidableEq ι]
    [Ring R] [Nontrivial R] (w : ι → κ → ℤ) (i j k l : ι) :
    (∃ μ, matrixUnit (R := R) i j ∈ jointWeightSpace w μ ∧
      matrixUnit (R := R) k l ∈ jointWeightSpace w μ) ↔
      multiWeightDifference w i j = multiWeightDifference w k l := by
  constructor
  · rintro ⟨μ, hi, hj⟩
    rw [matrixUnit_mem_jointWeightSpace_iff] at hi hj
    exact hi.trans hj.symm
  · intro h
    exact ⟨multiWeightDifference w i j,
      matrixUnit_mem_jointWeightSpace w i j,
      (matrixUnit_mem_jointWeightSpace_iff w
        (multiWeightDifference w i j) k l).2 h.symm⟩

end InfoGeometry.Clifford.WeightDifferenceMatrixGrading

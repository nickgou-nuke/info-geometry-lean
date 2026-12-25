/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.OperatorAlgebra.RelativisticPeirceCausalConeKeldysh
import InfoGeometry.Twistor.PenroseIncidence
import InfoGeometry.Geometry.RealMinkowskiCausalOrder
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Future-sheet Weyl normalization for the Pauli model

The parent relativistic Peirce module proves a Weyl split for any nonzero real
scale. This file chooses the positive square-root scale on the future timelike
sheet, so the normalized vector remains future-directed and has unit
Minkowski norm. It also proves the finite-dimensional coordinate equivalence
between positive-semidefinite Hermitian Pauli matrices and the closed future
causal cone, and the corresponding positive-definite/open-cone equivalence.
It does not construct the global homogeneous-space identifications.
-/

namespace InfoGeometry.OperatorAlgebra.RelativisticFutureConeWeyl

noncomputable section

open InfoGeometry.OperatorAlgebra.RelativisticPeirceCausalConeKeldysh
open InfoGeometry.OperatorAlgebra.RecursivePeirceTowerFiveGrading
open scoped ComplexOrder Matrix

/-- Quadratic polynomial chart on an associative real algebra. -/
def quadraticExp2 {A : Type*} [Ring A] [Algebra ℝ A] (X : A) : A :=
  1 + X + (1 / 2 : ℝ) • (X * X)

/-- Algebraic first-order term of the quadratic chart at `X` in direction `V`. -/
def quadraticExp2Linearization {A : Type*} [Ring A] [Algebra ℝ A] (X V : A) : A :=
  V + (1 / 2 : ℝ) • (X * V + V * X)

/-- Exact quadratic remainder identity. It supplies the algebraic linear term and the precise
quadratic remainder without asserting a topological Fréchet-derivative result. -/
theorem quadraticExp2_increment_remainder {A : Type*} [Ring A] [Algebra ℝ A]
    (X V : A) :
    quadraticExp2 (X + V) = quadraticExp2 X + quadraticExp2Linearization X V +
      (1 / 2 : ℝ) • (V * V) := by
  have hprod : (X + V) * (X + V) = X * X + X * V + V * X + V * V := by noncomm_ring
  simp only [quadraticExp2, quadraticExp2Linearization, hprod, smul_add]
  abel

/-- The Peirce `n₊` quadratic exponential has the same exact linear term and remainder. -/
theorem quadExpNPlus_increment_remainder {A : Type*} [Ring A] [Algebra ℝ A]
    (T : ThreePeircePartition A) (X V : A) :
    quadExpNPlus T (X + V) = quadExpNPlus T X +
      (T.nPlus V + (1 / 2 : ℝ) •
        (T.nPlus X * T.nPlus V + T.nPlus V * T.nPlus X)) +
      (1 / 2 : ℝ) • (T.nPlus V * T.nPlus V) := by
  have hplus : T.nPlus (X + V) = T.nPlus X + T.nPlus V := by
    simp only [ThreePeircePartition.nPlus, ThreePeircePartition.gradePos1,
      ThreePeircePartition.gradePos2]
    noncomm_ring
  simpa [quadExpNPlus, quadraticExp2, quadraticExp2Linearization, hplus] using
    (quadraticExp2_increment_remainder (T.nPlus X) (T.nPlus V))

/-- Finite `P₁ A P₂` momentum row in the `(1,4,1)` real matrix model. -/
def relativisticMomentumRow (p : Fin 4 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 1 => p 0
    | 0, 2 => p 1
    | 0, 3 => p 2
    | 0, 4 => p 3
    | _, _ => 0

/-- Finite `P₂ A P₃` position column in the `(1,4,1)` real matrix model. -/
def relativisticPositionColumn (x : Fin 4 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 1, 5 => x 0
    | 2, 5 => x 1
    | 3, 5 => x 2
    | 4, 5 => x 3
    | _, _ => 0

/-- The grade-two central matrix unit in the `(1,4,1)` Peirce model. -/
def relativisticHeisenbergCenter : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 5 then 1 else 0

/-- Coordinate readout of the first projector in the imported `(1,4,1)` Peirce partition. -/
@[simp] theorem peirce141_P₁_apply (i j : Fin 6) :
    peirce141.P₁ i j = if i = 0 ∧ j = 0 then 1 else 0 := rfl

/-- Coordinate readout of the middle projector in the imported `(1,4,1)` Peirce partition. -/
@[simp] theorem peirce141_P₂_apply (i j : Fin 6) :
    peirce141.P₂ i j =
      match i, j with
      | 1, 1 => 1
      | 2, 2 => 1
      | 3, 3 => 1
      | 4, 4 => 1
      | _, _ => 0 := rfl

/-- Coordinate readout of the last projector in the imported `(1,4,1)` Peirce partition. -/
@[simp] theorem peirce141_P₃_apply (i j : Fin 6) :
    peirce141.P₃ i j = if i = 5 ∧ j = 5 then 1 else 0 := rfl

/-- The momentum row is in the repository's grade `−1` corner `P₁ A P₂`. -/
theorem relativisticMomentumRow_gradeNeg1 (p : Fin 4 → ℝ) :
    peirce141.gradeNeg1 (relativisticMomentumRow p) = relativisticMomentumRow p := by
  unfold RecursivePeirceTowerFiveGrading.ThreePeircePartition.gradeNeg1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [relativisticMomentumRow, Matrix.mul_apply, Fin.sum_univ_six]

/-- The position column is in the repository's grade `−1` corner `P₂ A P₃`. -/
theorem relativisticPositionColumn_gradeNeg1 (x : Fin 4 → ℝ) :
    peirce141.gradeNeg1 (relativisticPositionColumn x) =
      relativisticPositionColumn x := by
  unfold RecursivePeirceTowerFiveGrading.ThreePeircePartition.gradeNeg1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [relativisticPositionColumn, Matrix.mul_apply, Fin.sum_univ_six]

/-- The distinguished grade-two center matrix unit belongs to grade `−2` in the
repository's `i − j` grading convention. -/
theorem relativisticHeisenbergCenter_gradeNeg2 :
    peirce141.gradeNeg2 relativisticHeisenbergCenter =
      relativisticHeisenbergCenter := by
  unfold RecursivePeirceTowerFiveGrading.ThreePeircePartition.gradeNeg2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [relativisticHeisenbergCenter, Matrix.mul_apply, Fin.sum_univ_six]

/-- The row-column product is the coordinate pairing times the grade-two center. -/
theorem relativisticMomentum_mul_position (p x : Fin 4 → ℝ) :
    relativisticMomentumRow p * relativisticPositionColumn x =
      dotProduct p x • relativisticHeisenbergCenter := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [relativisticMomentumRow, relativisticPositionColumn,
      relativisticHeisenbergCenter, Matrix.mul_apply, Fin.sum_univ_six,
      dotProduct, Fin.sum_univ_four] <;>
    ring

/-- The reverse Peirce product vanishes by corner orthogonality. -/
theorem relativisticPosition_mul_momentum (p x : Fin 4 → ℝ) :
    relativisticPositionColumn x * relativisticMomentumRow p = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [relativisticMomentumRow, relativisticPositionColumn,
      Matrix.mul_apply, Fin.sum_univ_six]

/-- The pure momentum row is square-zero in this strictly upper-triangular Peirce model. -/
theorem relativisticMomentumRow_sq (p : Fin 4 → ℝ) :
    relativisticMomentumRow p * relativisticMomentumRow p = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [relativisticMomentumRow, Matrix.mul_apply, Fin.sum_univ_six]

/-- The pure position column is square-zero in this strictly upper-triangular Peirce model. -/
theorem relativisticPositionColumn_sq (x : Fin 4 → ℝ) :
    relativisticPositionColumn x * relativisticPositionColumn x = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [relativisticPositionColumn, Matrix.mul_apply, Fin.sum_univ_six]

/-- The grade-two matrix unit annihilates both adjacent grade-minus-one corners on either side,
so it is central in the generated two-step Heisenberg algebra. -/
theorem relativisticHeisenbergCenter_annihilates (p x : Fin 4 → ℝ) :
    relativisticHeisenbergCenter * relativisticMomentumRow p = 0 ∧
    relativisticMomentumRow p * relativisticHeisenbergCenter = 0 ∧
    relativisticHeisenbergCenter * relativisticPositionColumn x = 0 ∧
    relativisticPositionColumn x * relativisticHeisenbergCenter = 0 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [relativisticHeisenbergCenter, relativisticMomentumRow,
        Matrix.mul_apply, Fin.sum_univ_six]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [relativisticHeisenbergCenter, relativisticMomentumRow,
        Matrix.mul_apply, Fin.sum_univ_six]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [relativisticHeisenbergCenter, relativisticPositionColumn,
        Matrix.mul_apply, Fin.sum_univ_six]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [relativisticHeisenbergCenter, relativisticPositionColumn,
        Matrix.mul_apply, Fin.sum_univ_six]

/-- Exact finite Peirce-Heisenberg bracket: `[p, x] = (p · x) E₁₆`.

The central term is the grade-two matrix unit, not the identity operator. -/
theorem relativisticHeisenberg_commutator (p x : Fin 4 → ℝ) :
    relativisticMomentumRow p * relativisticPositionColumn x -
      relativisticPositionColumn x * relativisticMomentumRow p =
        dotProduct p x • relativisticHeisenbergCenter := by
  rw [relativisticMomentum_mul_position, relativisticPosition_mul_momentum]
  simp

/-- A general element of the finite relativistic Heisenberg radical, including its central
coordinate. -/
def relativisticHeisenbergRadical (p x : Fin 4 → ℝ) (t : ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  relativisticMomentumRow p + relativisticPositionColumn x +
    t • relativisticHeisenbergCenter

/-- The square of a Heisenberg radical element is exactly its covector-vector pairing in the
grade-two corner. Here `p` is a covector coordinate row and `x` a vector coordinate column. -/
theorem relativisticHeisenbergRadical_sq (p x : Fin 4 → ℝ) (t : ℝ) :
    relativisticHeisenbergRadical p x t * relativisticHeisenbergRadical p x t =
      dotProduct p x • relativisticHeisenbergCenter := by
  obtain ⟨hCP, hPC, hCX, hXC⟩ := relativisticHeisenbergCenter_annihilates p x
  have hCC : relativisticHeisenbergCenter * relativisticHeisenbergCenter = 0 := by
    calc
      relativisticHeisenbergCenter * relativisticHeisenbergCenter =
          peirce141.gradeNeg2 relativisticHeisenbergCenter *
            peirce141.gradeNeg2 relativisticHeisenbergCenter := by
        rw [relativisticHeisenbergCenter_gradeNeg2]
      _ = 0 := peirce141.gradeNeg2_mul_gradeNeg2 _ _
  simp only [relativisticHeisenbergRadical, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, smul_smul,
    relativisticMomentumRow_sq, relativisticPositionColumn_sq,
    relativisticMomentum_mul_position, relativisticPosition_mul_momentum,
    hCP, hPC, hCX, hXC, hCC]
  simp

/-- The central Peirce unit annihilates the entire Heisenberg radical on the left. -/
theorem relativisticHeisenbergCenter_mul_radical (p x : Fin 4 → ℝ) (t : ℝ) :
    relativisticHeisenbergCenter * relativisticHeisenbergRadical p x t = 0 := by
  obtain ⟨hCP, _, hCX, _⟩ := relativisticHeisenbergCenter_annihilates p x
  have hCC : relativisticHeisenbergCenter * relativisticHeisenbergCenter = 0 := by
    calc
      relativisticHeisenbergCenter * relativisticHeisenbergCenter =
          peirce141.gradeNeg2 relativisticHeisenbergCenter *
            peirce141.gradeNeg2 relativisticHeisenbergCenter := by
        rw [relativisticHeisenbergCenter_gradeNeg2]
      _ = 0 := peirce141.gradeNeg2_mul_gradeNeg2 _ _
  simp [relativisticHeisenbergRadical, mul_add, smul_mul_assoc, hCP, hCX, hCC]

/-- Every element of the finite relativistic Heisenberg radical has cube zero. -/
theorem relativisticHeisenbergRadical_cube (p x : Fin 4 → ℝ) (t : ℝ) :
    relativisticHeisenbergRadical p x t * relativisticHeisenbergRadical p x t *
      relativisticHeisenbergRadical p x t = 0 := by
  rw [relativisticHeisenbergRadical_sq, smul_mul_assoc,
    relativisticHeisenbergCenter_mul_radical]
  simp

/-- Exact quadratic Heisenberg chart: the central coordinate acquires half the covector-vector
pairing. This is a polynomial identity; it does not assert a topological exponential map. -/
theorem relativisticHeisenbergQuadraticChart (p x : Fin 4 → ℝ) (t : ℝ) :
    quadraticExp2 (relativisticHeisenbergRadical p x t) =
      1 + relativisticMomentumRow p + relativisticPositionColumn x +
        (t + (1 / 2 : ℝ) * dotProduct p x) • relativisticHeisenbergCenter := by
  unfold quadraticExp2
  rw [relativisticHeisenbergRadical_sq]
  simp only [smul_smul]
  unfold relativisticHeisenbergRadical
  calc
    1 + (relativisticMomentumRow p + relativisticPositionColumn x +
        t • relativisticHeisenbergCenter) +
        ((1 / 2 : ℝ) * dotProduct p x) • relativisticHeisenbergCenter =
      1 + relativisticMomentumRow p + relativisticPositionColumn x +
        (t • relativisticHeisenbergCenter +
          ((1 / 2 : ℝ) * dotProduct p x) • relativisticHeisenbergCenter) := by
            abel
    _ = 1 + relativisticMomentumRow p + relativisticPositionColumn x +
        (t + (1 / 2 : ℝ) * dotProduct p x) • relativisticHeisenbergCenter := by
          rw [← add_smul]

/-- The concrete momentum-position bracket lands in the grade `−2` corner by the
generic Peirce Lie-bracket theorem. -/
theorem relativisticHeisenberg_commutator_gradeNeg2 (p x : Fin 4 → ℝ) :
    peirce141.gradeNeg2
      (relativisticMomentumRow p * relativisticPositionColumn x -
        relativisticPositionColumn x * relativisticMomentumRow p) =
      relativisticMomentumRow p * relativisticPositionColumn x -
        relativisticPositionColumn x * relativisticMomentumRow p := by
  rw [← relativisticMomentumRow_gradeNeg1, ← relativisticPositionColumn_gradeNeg1]
  exact peirce141.lie_gradeNeg1_in_gradeNeg2
    (relativisticMomentumRow p) (relativisticPositionColumn x)

/-- Basis form of the finite canonical commutator: `[P_μ, X^ν] = δ_μ^ν E₁₆`. -/
theorem relativisticHeisenberg_basis_commutator (μ ν : Fin 4) :
    relativisticMomentumRow (stdBasis4 μ) * relativisticPositionColumn (stdBasis4 ν) -
      relativisticPositionColumn (stdBasis4 ν) * relativisticMomentumRow (stdBasis4 μ) =
        (if μ = ν then (1 : ℝ) else 0) • relativisticHeisenbergCenter := by
  rw [relativisticHeisenberg_commutator]
  fin_cases μ <;> fin_cases ν <;>
    simp [dotProduct, stdBasis4, Fin.sum_univ_four]

/-- The grade-two center matrix unit is distinct from the ambient identity. -/
theorem relativisticHeisenbergCenter_ne_one :
    relativisticHeisenbergCenter ≠ (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 0 0) h
  norm_num [relativisticHeisenbergCenter] at h00

/-- The finite Heisenberg center is not in the `so(2,4)` eta-skew subalgebra.

Thus the canonical Peirce commutator in this file belongs to the full endomorphism algebra's
strictly triangular radical; it must not be identified with the conformal Lie bracket inside
`so(2,4)`, where translations commute and the grade-two corner is absent. -/
theorem relativisticHeisenbergCenter_not_eta_skew :
    ¬ (Matrix.transpose relativisticHeisenbergCenter * eta24 +
      eta24 * relativisticHeisenbergCenter = 0) := by
  intro h
  have h55 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 5 5) h
  norm_num [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    relativisticHeisenbergCenter, eta24, Fin.sum_univ_six] at h55

/-- Coordinate predicate for the closed future causal cone in signature `(1,3)`. -/
def IsFutureCausal (x : Fin 4 → ℝ) : Prop :=
  0 ≤ x 0 ∧ 0 ≤ minkowskiNormSq x

/-- The Pauli-module causal predicate agrees with the repository's existing real Minkowski
future cone on the same coordinate carrier. -/
theorem isFutureCausal_iff_realMinkowskiFutureCausal (x : Fin 4 → ℝ) :
    IsFutureCausal x ↔
      InfoGeometry.Geometry.RealMinkowskiCausalOrder.FutureCausal x := by
  simp [IsFutureCausal,
    InfoGeometry.Geometry.RealMinkowskiCausalOrder.FutureCausal,
    minkowskiNormSq, minkowskiDot,
    InfoGeometry.Canonical.RealPauliPfaffianKernel.intervalSq, pow_two]

/-- Coordinate predicate for the open future timelike cone in signature `(1,3)`. -/
def IsFutureTimelike (x : Fin 4 → ℝ) : Prop :=
  0 < x 0 ∧ 0 < minkowskiNormSq x

/-- Real coordinates recovered from the four entries of a complex Hermitian `2 × 2` matrix. -/
def pauliCoordinates (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℝ :=
  ![((M 0 0).re + (M 1 1).re) / 2,
    (M 0 1).re,
    -(M 0 1).im,
    ((M 0 0).re - (M 1 1).re) / 2]

/-- Every Hermitian `2 × 2` complex matrix has unique real Pauli coordinates. -/
theorem pauliHerm_existsUnique_coordinates (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M.IsHermitian) : ∃! x : Fin 4 → ℝ, pauliHerm x = M := by
  have h00sa : IsSelfAdjoint (M 0 0) := hM.apply 0 0
  have h11sa : IsSelfAdjoint (M 1 1) := hM.apply 1 1
  have h00 : M 0 0 = ((M 0 0).re : ℂ) :=
    (Complex.re_eq_ofReal_of_isSelfAdjoint h00sa).mp rfl
  have h11 : M 1 1 = ((M 1 1).re : ℂ) :=
    (Complex.re_eq_ofReal_of_isSelfAdjoint h11sa).mp rfl
  have h01 : (M 0 1) = ((M 0 1).re : ℂ) + Complex.I * ((M 0 1).im : ℂ) := by
    apply Complex.ext <;> simp
  have h10 : (M 1 0) = ((M 0 1).re : ℂ) - Complex.I * ((M 0 1).im : ℂ) := by
    have hstar : star (M 0 1) =
        ((M 0 1).re : ℂ) - Complex.I * ((M 0 1).im : ℂ) := by
      rw [h01]
      apply Complex.ext <;> simp
    rw [← hM.apply 1 0, hstar]
  have hex : pauliHerm (pauliCoordinates M) = M := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [pauliCoordinates, pauliHerm, Fin.zero_eta, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons]
      rw [h00]
      apply Complex.ext <;> simp <;> ring
    · simp only [pauliCoordinates, pauliHerm, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [h01]
      apply Complex.ext <;> simp
    · simp only [pauliCoordinates, pauliHerm, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [h10]
      apply Complex.ext <;> simp
    · simp only [pauliCoordinates, pauliHerm, Fin.mk_one, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons]
      rw [h11]
      apply Complex.ext <;> simp <;> ring
  refine ⟨pauliCoordinates M, hex, ?_⟩
  intro y hy
  apply funext
  intro μ
  have h₁ := pauliHerm_recover_coord (pauliCoordinates M) μ
  have h₂ := pauliHerm_recover_coord y μ
  rw [hex] at h₁
  rw [hy] at h₂
  have hC : ((y μ : ℝ) : ℂ) = ((pauliCoordinates M μ : ℝ) : ℂ) := h₂.symm.trans h₁
  exact Complex.ofReal_injective hC

/-- A positive-semidefinite Pauli matrix has future-causal coordinates.

This proves the necessary direction of the Pauli-cone identification. The converse is a
separate theorem and is not assumed here. -/
theorem pauliHerm_posSemidef_implies_futureCausal
    (x : Fin 4 → ℝ) (h : (pauliHerm x).PosSemidef) : IsFutureCausal x := by
  have hforms := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2
  have h00 : 0 ≤ (pauliHerm x) 0 0 := by
    have hq := hforms (fun i => if i = 0 then (1 : ℂ) else 0)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hq
  have h11 : 0 ≤ (pauliHerm x) 1 1 := by
    have hq := hforms (fun i => if i = 1 then (1 : ℂ) else 0)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hq
  have h00R : 0 ≤ x 0 + x 3 := by
    have hRe := (Complex.nonneg_iff.mp h00).1
    simpa [pauliHerm] using hRe
  have h11R : 0 ≤ x 0 - x 3 := by
    have hRe := (Complex.nonneg_iff.mp h11).1
    simpa [pauliHerm] using hRe
  have hdet : 0 ≤ (pauliHerm x).det := Matrix.PosSemidef.det_nonneg h
  have hnorm : 0 ≤ minkowskiNormSq x := by
    have hdet' : 0 ≤ (minkowskiNormSq x : ℂ) := by
      simpa [pauliHerm_det] using hdet
    have hRe := (Complex.nonneg_iff.mp hdet').1
    simpa using hRe
  change 0 ≤ x 0 ∧ 0 ≤ minkowskiNormSq x
  constructor
  · linarith
  · exact hnorm

/-- Future-causal coordinates make the Hermitian Pauli matrix positive semidefinite.

The proof uses the real eigenvalues of the Hermitian matrix: their sum is its trace and their
product is its determinant. For two real eigenvalues, nonnegative sum and product force both to
be nonnegative. -/
theorem pauliHerm_futureCausal_implies_posSemidef
    (x : Fin 4 → ℝ) (hx : IsFutureCausal x) : (pauliHerm x).PosSemidef := by
  have hM : (pauliHerm x).IsHermitian := pauliHerm_conjTranspose x
  let lam0 := hM.eigenvalues 0
  let lam1 := hM.eigenvalues 1
  have hsumC : ((2 * x 0 : ℝ) : ℂ) = (lam0 : ℂ) + (lam1 : ℂ) := by
    calc
      ((2 * x 0 : ℝ) : ℂ) = (pauliHerm x).trace := (pauliHerm_trace x).symm
      _ = ∑ i, (hM.eigenvalues i : ℂ) := hM.trace_eq_sum_eigenvalues
      _ = (lam0 : ℂ) + (lam1 : ℂ) := by simp [lam0, lam1, Fin.sum_univ_two]
  have hsum : lam0 + lam1 = 2 * x 0 := by exact_mod_cast hsumC.symm
  have hprodC : ((minkowskiNormSq x : ℝ) : ℂ) = (lam0 : ℂ) * (lam1 : ℂ) := by
    rw [← pauliHerm_det]
    simpa [lam0, lam1, Fin.prod_univ_two] using hM.det_eq_prod_eigenvalues
  have hprod : lam0 * lam1 = minkowskiNormSq x := by exact_mod_cast hprodC.symm
  have hsumNonneg : 0 ≤ lam0 + lam1 := by rw [hsum]; linarith [hx.1]
  have hprodNonneg : 0 ≤ lam0 * lam1 := by rw [hprod]; exact hx.2
  have hlam0 : 0 ≤ lam0 := by
    by_contra hneg
    have hlam0neg : lam0 < 0 := lt_of_not_ge hneg
    have hlam1pos : 0 < lam1 := by linarith
    have hprodNeg : lam0 * lam1 < 0 := mul_neg_of_neg_of_pos hlam0neg hlam1pos
    linarith
  have hlam1 : 0 ≤ lam1 := by
    by_contra hneg
    have hlam1neg : lam1 < 0 := lt_of_not_ge hneg
    have hlam0pos : 0 < lam0 := by linarith
    have hprodNeg : lam0 * lam1 < 0 := by
      rw [mul_comm]
      exact mul_neg_of_neg_of_pos hlam1neg hlam0pos
    linarith
  rw [Matrix.IsHermitian.posSemidef_iff_eigenvalues_nonneg hM]
  intro i
  fin_cases i
  · simpa [lam0] using hlam0
  · simpa [lam1] using hlam1

/-- Exact Pauli identification of the closed Hermitian positive cone with the closed
future causal Lorentz cone in signature `(1,3)`. -/
theorem pauliHerm_posSemidef_iff_futureCausal (x : Fin 4 → ℝ) :
    (pauliHerm x).PosSemidef ↔ IsFutureCausal x :=
  ⟨pauliHerm_posSemidef_implies_futureCausal x,
    pauliHerm_futureCausal_implies_posSemidef x⟩

/-- Positive-semidefinite Pauli matrices characterize the existing repository-level real
Minkowski future cone, not a newly chosen causal predicate. -/
theorem pauliHerm_posSemidef_iff_realMinkowskiFutureCausal (x : Fin 4 → ℝ) :
    (pauliHerm x).PosSemidef ↔
      InfoGeometry.Geometry.RealMinkowskiCausalOrder.FutureCausal x := by
  rw [pauliHerm_posSemidef_iff_futureCausal,
    isFutureCausal_iff_realMinkowskiFutureCausal]

/-- In signature `(1,3)`, a future-causal vector with positive quadratic norm is future timelike. -/
theorem futureCausal_normSq_pos_implies_futureTimelike
    (x : Fin 4 → ℝ) (hx : IsFutureCausal x)
    (hNorm : 0 < minkowskiNormSq x) : IsFutureTimelike x := by
  have hSq : (x 0) ^ 2 = minkowskiNormSq x + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
    dsimp [minkowskiNormSq, minkowskiDot]
    ring
  have hx0ne : x 0 ≠ 0 := by
    intro hzero
    rw [hzero] at hSq
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0ne), hNorm⟩

/-- Exact Pauli identification of positive-definite Hermitian matrices with the open future
timelike cone. -/
theorem pauliHerm_posDef_iff_futureTimelike (x : Fin 4 → ℝ) :
    (pauliHerm x).PosDef ↔ IsFutureTimelike x := by
  constructor
  · intro hM
    have hPSD := hM.posSemidef
    have hFuture := pauliHerm_posSemidef_implies_futureCausal x hPSD
    have hDetNe : (pauliHerm x).det ≠ 0 :=
      (hPSD.posDef_iff_det_ne_zero).mp hM
    have hNormNe : minkowskiNormSq x ≠ 0 := by
      intro hzero
      apply hDetNe
      rw [pauliHerm_det, hzero]
      simp
    have hNormPos : 0 < minkowskiNormSq x := lt_of_le_of_ne hFuture.2 (Ne.symm hNormNe)
    exact futureCausal_normSq_pos_implies_futureTimelike x hFuture hNormPos
  · rintro ⟨hx0, hNorm⟩
    have hFuture : IsFutureCausal x := ⟨le_of_lt hx0, le_of_lt hNorm⟩
    have hPSD := pauliHerm_futureCausal_implies_posSemidef x hFuture
    apply (hPSD.posDef_iff_det_ne_zero).mpr
    rw [pauliHerm_det]
    exact_mod_cast hNorm.ne'

/-- An `SL(2,ℂ)` Hermitian congruence induces a future-causal coordinate vector and preserves
its Minkowski quadratic form. This is the coordinate-level positive-cone consequence of the
existing determinant identity; it does not construct a group equivalence with `SO⁺(1,3)`. -/
theorem sl2c_congruence_futureCausal_coordinates
    (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g.det = 1)
    (x : Fin 4 → ℝ) (hx : IsFutureCausal x) :
    ∃ y : Fin 4 → ℝ,
      pauliHerm y = g * pauliHerm x * gᴴ ∧
      IsFutureCausal y ∧ minkowskiNormSq y = minkowskiNormSq x := by
  have hPSD : (pauliHerm x).PosSemidef :=
    pauliHerm_futureCausal_implies_posSemidef x hx
  have hCongPSD : (g * pauliHerm x * gᴴ).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      hPSD.conjTranspose_mul_mul_same gᴴ
  have hCongHerm : (g * pauliHerm x * gᴴ).IsHermitian := hCongPSD.isHermitian
  obtain ⟨y, hy, _⟩ := pauliHerm_existsUnique_coordinates
    (g * pauliHerm x * gᴴ) hCongHerm
  have hyPSD : (pauliHerm y).PosSemidef := by
    rw [hy]
    exact hCongPSD
  have hyFuture : IsFutureCausal y :=
    pauliHerm_posSemidef_implies_futureCausal y hyPSD
  have hNormC : (minkowskiNormSq y : ℂ) = (minkowskiNormSq x : ℂ) := by
    calc
      (minkowskiNormSq y : ℂ) = (pauliHerm y).det := (pauliHerm_det y).symm
      _ = (g * pauliHerm x * gᴴ).det := congrArg Matrix.det hy
      _ = (pauliHerm x).det := sl2c_preserves_det g hg x
      _ = (minkowskiNormSq x : ℂ) := pauliHerm_det x
  have hNorm : minkowskiNormSq y = minkowskiNormSq x := by
    exact_mod_cast hNormC
  exact ⟨y, hy, hyFuture, hNorm⟩

/-- An `SL(2,ℂ)` congruence also preserves the open future-timelike cone. -/
theorem sl2c_congruence_futureTimelike_coordinates
    (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g.det = 1)
    (x : Fin 4 → ℝ) (hx : IsFutureTimelike x) :
    ∃ y : Fin 4 → ℝ,
      pauliHerm y = g * pauliHerm x * gᴴ ∧
      IsFutureTimelike y ∧ minkowskiNormSq y = minkowskiNormSq x := by
  have hxCausal : IsFutureCausal x := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  obtain ⟨y, hy, hyCausal, hNorm⟩ :=
    sl2c_congruence_futureCausal_coordinates g hg x hxCausal
  have hyNorm : 0 < minkowskiNormSq y := by
    rw [hNorm]
    exact hx.2
  have hyTimelike := futureCausal_normSq_pos_implies_futureTimelike y hyCausal hyNorm
  exact ⟨y, hy, hyTimelike, hNorm⟩

/-- On the future timelike sheet, the positive square-root Weyl scale gives a
future-directed unit timelike vector and factors the Pauli matrix by that scale. -/
theorem pauliHerm_future_unit_velocity_split
    (x : Fin 4 → ℝ) (hx₀ : 0 < x 0)
    (hxNorm : 0 < minkowskiNormSq x) :
    let τ := Real.sqrt (minkowskiNormSq x)
    0 < τ ∧
      minkowskiNormSq (fun i => x i / τ) = 1 ∧
      0 < x 0 / τ ∧
      pauliHerm x = (τ : ℂ) • pauliHerm (fun i => x i / τ) := by
  dsimp only
  let τ : ℝ := Real.sqrt (minkowskiNormSq x)
  have hτpos : 0 < τ := Real.sqrt_pos.2 hxNorm
  have hτne : τ ≠ 0 := ne_of_gt hτpos
  have hτsq : τ ^ 2 = minkowskiNormSq x := by
    dsimp [τ]
    exact Real.sq_sqrt (le_of_lt hxNorm)
  have hsplit := pauliHerm_weyl_split x τ hτne hτsq
  dsimp only at hsplit
  exact ⟨hτpos, hsplit.1, div_pos hx₀ hτpos, hsplit.2⟩

/-! ## Twistor-spinor outer products give future-null Pauli momenta -/

/-- The Hermitian outer product associated with a Penrose two-component spinor.

The dotted factor is the complex conjugate of the same spinor. This reality condition is what
makes the resulting `2 × 2` matrix Hermitian; an arbitrary independent pair of spinors would not
have that property. -/
def twistorSpinorPauliGram
    (ψ : InfoGeometry.Twistor.PenroseIncidence.Spinor2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec ψ (star ψ)

/-- The spinor Gram matrix is positive semidefinite by the matrix outer-product theorem. -/
theorem twistorSpinorPauliGram_posSemidef
    (ψ : InfoGeometry.Twistor.PenroseIncidence.Spinor2) :
    (twistorSpinorPauliGram ψ).PosSemidef := by
  exact Matrix.posSemidef_vecMulVec_self_star ψ

/-- The spinor Gram matrix has zero determinant, so its rank is at most one. -/
theorem twistorSpinorPauliGram_det
    (ψ : InfoGeometry.Twistor.PenroseIncidence.Spinor2) :
    (twistorSpinorPauliGram ψ).det = 0 := by
  rw [Matrix.det_fin_two]
  simp [twistorSpinorPauliGram, Matrix.vecMulVec_apply]
  ring

/-- The associated complex-linear endomorphism has rank at most one. -/
theorem twistorSpinorPauliGram_rank_le_one
    (ψ : InfoGeometry.Twistor.PenroseIncidence.Spinor2) :
    (twistorSpinorPauliGram ψ).toLin'.rank ≤ 1 := by
  exact Matrix.rank_vecMulVec ψ (star ψ)

/-- A nonzero spinor gives rank exactly one in the finite Pauli Gram model.
The zero spinor is excluded because its Gram matrix has rank zero. -/
theorem twistorSpinorPauliGram_rank_eq_one_of_ne_zero
    (ψ : InfoGeometry.Twistor.PenroseIncidence.Spinor2) (hψ : ψ ≠ 0) :
    (twistorSpinorPauliGram ψ).rank = 1 := by
  let M := twistorSpinorPauliGram ψ
  obtain ⟨i, hψi⟩ : ∃ i, ψ i ≠ 0 := by
    by_contra h
    apply hψ
    funext i
    exact not_ne_iff.mp (not_exists.mp h i)
  have hEntry : M i i = ψ i * star (ψ i) := by
    simp [M, twistorSpinorPauliGram, Matrix.vecMulVec_apply]
  have hEntryNe : ψ i * star (ψ i) ≠ 0 :=
    mul_ne_zero hψi (by simpa using hψi)
  have hM : M ≠ 0 := by
    intro hzero
    apply hEntryNe
    calc
      ψ i * star (ψ i) = M i i := hEntry.symm
      _ = 0 := by rw [hzero]; simp
  have hRankLe : M.rank ≤ 1 := Matrix.rank_vecMulVec_le ψ (star ψ)
  have hRankNe : M.rank ≠ 0 := by
    intro hRankZero
    have hSpan : Submodule.span ℂ (Set.range M.col) = ⊥ := by
      apply Submodule.finrank_eq_zero.mp
      rw [← Matrix.rank_eq_finrank_span_cols]
      exact hRankZero
    apply hM
    ext i j
    have hColMem : M.col j ∈ Submodule.span ℂ (Set.range M.col) :=
      Submodule.subset_span (Set.mem_range_self j)
    rw [hSpan] at hColMem
    have hCol : M.col j = 0 := by simpa using hColMem
    simpa using congrFun hCol i
  exact Nat.le_antisymm hRankLe (Nat.pos_of_ne_zero hRankNe)

/-- A Penrose spinor and its conjugate determine a closed-future null Lorentz vector through
the Pauli-coordinate map. The zero spinor gives the zero vector, so nonzero normalization is
intentionally a separate condition. -/
theorem twistorSpinorPauliGram_futureNull
    (ψ : InfoGeometry.Twistor.PenroseIncidence.Spinor2) :
    ∃ x : Fin 4 → ℝ,
      pauliHerm x = twistorSpinorPauliGram ψ ∧
      IsFutureCausal x ∧ minkowskiNormSq x = 0 := by
  let M := twistorSpinorPauliGram ψ
  have hPSD : M.PosSemidef := by
    exact twistorSpinorPauliGram_posSemidef ψ
  have hHerm : M.IsHermitian := hPSD.isHermitian
  obtain ⟨x, hx, _⟩ := pauliHerm_existsUnique_coordinates M hHerm
  have hPauliPSD : (pauliHerm x).PosSemidef := by
    rw [hx]
    exact hPSD
  have hFuture : IsFutureCausal x :=
    (pauliHerm_posSemidef_iff_futureCausal x).mp hPauliPSD
  have hDet : (pauliHerm x).det = 0 := by
    rw [hx]
    exact twistorSpinorPauliGram_det ψ
  have hNormC : (minkowskiNormSq x : ℂ) = 0 := by
    simpa [pauliHerm_det] using hDet
  have hNorm : minkowskiNormSq x = 0 := by
    exact_mod_cast hNormC
  exact ⟨x, hx, hFuture, hNorm⟩

/- Axiom audit for the new corollary. -/
#print axioms pauliHerm_future_unit_velocity_split
#print axioms pauliHerm_existsUnique_coordinates
#print axioms pauliHerm_posSemidef_implies_futureCausal
#print axioms isFutureCausal_iff_realMinkowskiFutureCausal
#print axioms pauliHerm_posSemidef_iff_futureCausal
#print axioms pauliHerm_posSemidef_iff_realMinkowskiFutureCausal
#print axioms futureCausal_normSq_pos_implies_futureTimelike
#print axioms pauliHerm_posDef_iff_futureTimelike
#print axioms sl2c_congruence_futureCausal_coordinates
#print axioms sl2c_congruence_futureTimelike_coordinates
#print axioms quadraticExp2_increment_remainder
#print axioms quadExpNPlus_increment_remainder
#print axioms relativisticMomentum_mul_position
#print axioms relativisticPosition_mul_momentum
#print axioms relativisticHeisenbergCenter_annihilates
#print axioms relativisticMomentumRow_sq
#print axioms relativisticPositionColumn_sq
#print axioms relativisticMomentumRow_gradeNeg1
#print axioms relativisticPositionColumn_gradeNeg1
#print axioms relativisticHeisenbergCenter_gradeNeg2
#print axioms relativisticHeisenberg_commutator
#print axioms relativisticHeisenbergRadical_sq
#print axioms relativisticHeisenbergCenter_mul_radical
#print axioms relativisticHeisenbergRadical_cube
#print axioms relativisticHeisenbergQuadraticChart
#print axioms relativisticHeisenberg_commutator_gradeNeg2
#print axioms relativisticHeisenberg_basis_commutator
#print axioms relativisticHeisenbergCenter_ne_one
#print axioms relativisticHeisenbergCenter_not_eta_skew
#print axioms twistorSpinorPauliGram_posSemidef
#print axioms twistorSpinorPauliGram_det
#print axioms twistorSpinorPauliGram_rank_le_one
#print axioms twistorSpinorPauliGram_rank_eq_one_of_ne_zero
#print axioms twistorSpinorPauliGram_futureNull

end

end InfoGeometry.OperatorAlgebra.RelativisticFutureConeWeyl

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.Cl55FourierGradeReadout
import InfoGeometry.Clifford.Cl55SpinBivectorImage
import InfoGeometry.Physics.FiveGradeRotationPairIntertwiner
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Reindex

set_option autoImplicit false

/-!
# Five-mode CAR matrix currents

This module defines the finite CAR current associated to an arbitrary real
5×5 coefficient matrix and proves its number-grade and generator-action
identities. It includes explicit reducible vector and real quadrupole
five-mode representations of the matrix Lie algebra `so(3)`, both composed
with the CAR current. They are not identified with a physical nuclear
angular-momentum triple, and no integration to a finite Spin action is claimed.
-/

noncomputable section

namespace InfoGeometry.Physics.So3CARRotationIntertwiner

open InfoGeometry.OperatorAlgebra
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Clifford.Cl55SpinBivectorImage

local instance matrixLieRing :
    LieRing (Matrix (Fin 5) (Fin 5) ℝ) := LieRing.ofAssociativeRing
local instance cl55LieRing : LieRing Cl55 := LieRing.ofAssociativeRing
local instance matrixLieAlgebra :
    LieAlgebra ℝ (Matrix (Fin 5) (Fin 5) ℝ) := LieAlgebra.ofAssociativeAlgebra
local instance cl55LieAlgebra : LieAlgebra ℝ Cl55 :=
  LieAlgebra.ofAssociativeAlgebra

private def matrixUnit55E01 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.single 0 1 1

private def matrixUnit55E10 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.single 1 0 1

/-- The two real `5 × 5` matrix units have distinct products; this is a
    concrete noncommutativity witness for the source matrix algebra. -/
theorem matrixUnits55_noncommute :
    matrixUnit55E01 * matrixUnit55E10 ≠ matrixUnit55E10 * matrixUnit55E01 := by
  intro h
  have h00 := congrArg (fun A : Matrix (Fin 5) (Fin 5) ℝ => A 0 0) h
  norm_num [matrixUnit55E01, matrixUnit55E10, Matrix.mul_apply,
    Matrix.single_apply] at h00

private def matrixUnit3E01 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.single 0 1 1

private def matrixUnit3E10 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.single 1 0 1

theorem matrixUnits3_noncommute :
    matrixUnit3E01 * matrixUnit3E10 ≠ matrixUnit3E10 * matrixUnit3E01 := by
  intro h
  have h00 := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 0 0) h
  norm_num [matrixUnit3E01, matrixUnit3E10, Matrix.mul_apply,
    Matrix.single_apply] at h00

/-- The centered CAR current associated to a real 5×5 matrix. -/
def carCurrent55 (M : Fin 5 → Fin 5 → ℝ) : Cl55 :=
  ∑ i : Fin 5, ∑ j : Fin 5, (M i j) • mixedGenerator55 i j

private theorem sum_four_swap {α : Type*} [AddCommMonoid α]
    (f : Fin 5 → Fin 5 → Fin 5 → Fin 5 → α) :
    (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, f i j k l) =
      ∑ k : Fin 5, ∑ l : Fin 5, ∑ i : Fin 5, ∑ j : Fin 5, f i j k l := by
  classical
  calc
    _ = ∑ i : Fin 5, ∑ k : Fin 5, ∑ j : Fin 5, ∑ l : Fin 5, f i j k l := by
      apply Finset.sum_congr rfl
      intro i hi
      simpa using (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun j k => ∑ l : Fin 5, f i j k l))
    _ = ∑ k : Fin 5, ∑ i : Fin 5, ∑ j : Fin 5, ∑ l : Fin 5, f i j k l := by
      simpa using (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun i k => ∑ j : Fin 5, ∑ l : Fin 5, f i j k l))
    _ = ∑ k : Fin 5, ∑ i : Fin 5, ∑ l : Fin 5, ∑ j : Fin 5, f i j k l := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro i hi
      simpa using (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun j l => f i j k l))
    _ = ∑ k : Fin 5, ∑ l : Fin 5, ∑ i : Fin 5, ∑ j : Fin 5, f i j k l := by
      apply Finset.sum_congr rfl
      intro k hk
      simpa using (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun i l => ∑ j : Fin 5, f i j k l))

/-- The current acts on creation modes by the defining matrix action. -/
theorem carCurrent55_commutator_creation
    (M : Fin 5 → Fin 5 → ℝ) (k : Fin 5) :
    carCurrent55 M * creation55 k - creation55 k * carCurrent55 M =
      ∑ i : Fin 5, (M i k) • creation55 i := by
  classical
  unfold carCurrent55
  simp only [Finset.sum_mul, Finset.mul_sum]
  simp_rw [smul_mul_assoc, mul_smul_comm]
  simp_rw [← Finset.sum_sub_distrib, ← smul_sub,
    mixedGenerator55_commutator_creation]
  simp [Finset.sum_ite_eq']

/-- The current acts on annihilation modes by the contragredient matrix action. -/
theorem carCurrent55_commutator_annihilation
    (M : Fin 5 → Fin 5 → ℝ) (k : Fin 5) :
    carCurrent55 M * annihilation55 k - annihilation55 k * carCurrent55 M =
      - ∑ j : Fin 5, (M k j) • annihilation55 j := by
  classical
  unfold carCurrent55
  simp only [Finset.sum_mul, Finset.mul_sum]
  simp_rw [smul_mul_assoc, mul_smul_comm]
  simp_rw [← Finset.sum_sub_distrib, ← smul_sub,
    mixedGenerator55_commutator_annihilation]
  simp [Finset.sum_ite_eq']

/-- The CAR current is real-linear in its matrix coefficient. -/
def carCurrent55_linear :
    Matrix (Fin 5) (Fin 5) ℝ →ₗ[ℝ] Cl55 where
  toFun M := carCurrent55 (fun i j => M i j)
  map_add' M N := by
    change (∑ i : Fin 5, ∑ j : Fin 5,
        (M i j + N i j) • mixedGenerator55 i j) =
      (∑ i : Fin 5, ∑ j : Fin 5, M i j • mixedGenerator55 i j) +
        ∑ i : Fin 5, ∑ j : Fin 5, N i j • mixedGenerator55 i j
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' c M := by
    change (∑ i : Fin 5, ∑ j : Fin 5,
        (c * M i j) • mixedGenerator55 i j) =
      c • ∑ i : Fin 5, ∑ j : Fin 5, M i j • mixedGenerator55 i j
    simp only [mul_smul, Finset.smul_sum]

/-- A matrix unit is sent to its corresponding centered CAR bilinear. -/
theorem carCurrent55_matrixUnit (i j : Fin 5) :
    carCurrent55 (Matrix.single i j (1 : ℝ)) = mixedGenerator55 i j := by
  classical
  unfold carCurrent55
  simp only [Matrix.single_apply]
  calc
    _ = ∑ x : Fin 5, if i = x then mixedGenerator55 x j else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hix : i = x
      · subst x
        simp
      · simp [hix]
    _ = mixedGenerator55 i j := by simp

/-- The skew matrix unit maps to the difference of the corresponding CAR
bilinears, the fixed sign convention for an elementary orbital rotation. -/
theorem carCurrent55_skewMatrixUnit (i j : Fin 5) :
    carCurrent55 (Matrix.single i j (1 : ℝ) - Matrix.single j i 1) =
      mixedGenerator55 i j - mixedGenerator55 j i := by
  change carCurrent55_linear (Matrix.single i j (1 : ℝ) - Matrix.single j i 1) = _
  rw [carCurrent55_linear.map_sub]
  change carCurrent55 (Matrix.single i j (1 : ℝ)) -
    carCurrent55 (Matrix.single j i 1) = _
  rw [carCurrent55_matrixUnit, carCurrent55_matrixUnit]

/-- The matrix current lands in the native spin-bivector Lie subalgebra. -/
theorem carCurrent55_mem_spinBivector55 (M : Matrix (Fin 5) (Fin 5) ℝ) :
    carCurrent55 M ∈ (SpinBivector55 : LieSubalgebra ℝ Cl55) := by
  unfold carCurrent55
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.sum_mem
  intro j hj
  exact (SpinBivector55 : LieSubalgebra ℝ Cl55).smul_mem (M i j)
    (mixedGenerator55_mem_spinBivector55 i j)

theorem carCurrent55_grade_zero (M : Fin 5 → Fin 5 → ℝ) :
    carCurrent55 M ∈ cl55GradeSubmodule 0 := by
  classical
  unfold carCurrent55
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.sum_mem
  intro j hj
  exact grade_smul (M i j) (mixedGenerator55_mem_grade_zero i j)

/-- The Spin(5,5) stabilizer of the five-grade Para-Kähler structure:
elements whose Clifford conjugation preserves every number-grade submodule.
-/
def spinParaKahlerFiveGradeStabilizer : Set Spin55 :=
  {g : Spin55 | ∀ (X : Cl55) (k : ℤ), X ∈ cl55GradeSubmodule k → spinCliffordRingEquiv g X ∈ cl55GradeSubmodule k}

theorem spinParaKahlerFiveGradeStabilizer_preserves_grade
    (g : Spin55) (hg : g ∈ spinParaKahlerFiveGradeStabilizer) (k : ℤ)
    {X : Cl55} (hX : X ∈ cl55GradeSubmodule k) :
    spinCliffordRingEquiv g X ∈ cl55GradeSubmodule k := by
  exact hg X k hX

/-- The common fixed-data Spin stabilizer transports each matrix current within
the fixed number-grade-zero subspace. This is conditional on stabilizer
membership and does not assert that a specified nuclear rotation belongs to it. -/
theorem spinStabilizer_transports_carCurrent55
    (g : Spin55) (hg : g ∈ spinParaKahlerFiveGradeStabilizer)
    (M : Fin 5 → Fin 5 → ℝ) :
    spinCliffordRingEquiv g (carCurrent55 M) ∈ cl55GradeSubmodule 0 := by
  exact spinParaKahlerFiveGradeStabilizer_preserves_grade g hg 0
    (carCurrent55_grade_zero M)

/-- Commutation by an arbitrary real five-mode CAR current preserves every
number-operator grade.  This lifts the elementary-current result to a general
matrix coefficient by finite linearity. -/
theorem carCurrent55_commutator_preserves_grade
    (M : Fin 5 → Fin 5 → ℝ) (k : ℤ) {X : Cl55}
    (hX : X ∈ cl55GradeSubmodule k) :
    carCurrent55 M * X - X * carCurrent55 M ∈ cl55GradeSubmodule k := by
  classical
  unfold carCurrent55
  simp only [Finset.sum_mul, Finset.mul_sum]
  simp_rw [smul_mul_assoc, mul_smul_comm]
  simp_rw [← Finset.sum_sub_distrib, ← smul_sub]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.sum_mem
  intro j hj
  exact (cl55GradeSubmodule k).smul_mem (M i j)
    (mixedGenerator55_commutator_preserves_grade i j k hX)

/-- The CAR current sends the matrix commutator to the operator commutator:
    `[carCurrent55 M, carCurrent55 S] = carCurrent55 (M * S - S * M)`.
    This proves bracket compatibility for the generic five-mode matrix current;
    it does not identify a nuclear `so(3)` representation or bundle a `LieHom`. -/
theorem carCurrent55_lie_hom
    (M S : Matrix (Fin 5) (Fin 5) ℝ) :
    carCurrent55 M * carCurrent55 S - carCurrent55 S * carCurrent55 M
    = carCurrent55 (fun i l =>
        (∑ j : Fin 5, M i j * S j l) - (∑ j : Fin 5, S i j * M j l)) := by
  classical
  unfold carCurrent55
  simp only [Finset.sum_mul, Finset.mul_sum]
  simp_rw [smul_mul_assoc, mul_smul_comm]
  have hfirst :
      (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
        (M k l) • (S i j) • (mixedGenerator55 k l * mixedGenerator55 i j)) =
      ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
        (M i j) • (S k l) • (mixedGenerator55 i j * mixedGenerator55 k l) := by
    calc
      _ = ∑ k : Fin 5, ∑ l : Fin 5, ∑ i : Fin 5, ∑ j : Fin 5,
          (M k l) • (S i j) • (mixedGenerator55 k l * mixedGenerator55 i j) :=
        sum_four_swap _
      _ = _ := by rfl
  have hsecond :
      (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
        (S k l) • (M i j) • (mixedGenerator55 k l * mixedGenerator55 i j)) =
      ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
        (M i j) • (S k l) • (mixedGenerator55 k l * mixedGenerator55 i j) := by
    simp_rw [smul_smul, mul_comm (S _ _) (M _ _)]
  rw [hfirst, hsecond]
  simp_rw [smul_smul, ← Finset.sum_sub_distrib, ← smul_sub,
    mixedGenerator55_commutator_mixedGenerator]
  have hpos :
      (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
        (M i j * S k l) • (if j = k then mixedGenerator55 i l else 0)) =
      ∑ i : Fin 5, ∑ l : Fin 5,
        (∑ j : Fin 5, M i j * S j l) • mixedGenerator55 i l := by
    calc
      _ = ∑ i : Fin 5, ∑ j : Fin 5, ∑ l : Fin 5, ∑ k : Fin 5,
          (M i j * S k l) • (if j = k then mixedGenerator55 i l else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        exact Finset.sum_comm
      _ = ∑ i : Fin 5, ∑ j : Fin 5, ∑ l : Fin 5,
          (M i j * S j l) • mixedGenerator55 i l := by
        simp [Finset.sum_ite_eq]
      _ = ∑ i : Fin 5, ∑ l : Fin 5, ∑ j : Fin 5,
          (M i j * S j l) • mixedGenerator55 i l := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_comm
      _ = _ := by simp [Finset.sum_smul]
  have hneg :
      (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
        (M i j * S k l) • (if i = l then mixedGenerator55 k j else 0)) =
      ∑ k : Fin 5, ∑ j : Fin 5,
        (∑ i : Fin 5, S k i * M i j) • mixedGenerator55 k j := by
    calc
      _ = ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
          (M i j * S k i) • mixedGenerator55 k j := by
        simp [Finset.sum_ite_eq]
      _ = ∑ j : Fin 5, ∑ i : Fin 5, ∑ k : Fin 5,
          (M i j * S k i) • mixedGenerator55 k j := by
        exact Finset.sum_comm
      _ = ∑ j : Fin 5, ∑ k : Fin 5, ∑ i : Fin 5,
          (M i j * S k i) • mixedGenerator55 k j := by
        apply Finset.sum_congr rfl
        intro j hj
        exact Finset.sum_comm
      _ = ∑ k : Fin 5, ∑ j : Fin 5, ∑ i : Fin 5,
          (M i j * S k i) • mixedGenerator55 k j := by
        exact Finset.sum_comm
      _ = _ := by
        simp_rw [mul_comm (M _ _) (S _ _), Finset.sum_smul]
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  rw [hpos, hneg]
  simp_rw [← Finset.sum_sub_distrib, ← sub_smul]
  simp_rw [Finset.sum_sub_distrib]

/-- The five-mode CAR current is a genuine real Lie-algebra homomorphism
    from `gl₅(ℝ)` with its matrix commutator into `Cl55` with its associative
    commutator. Its image lies in `SpinBivector55`. -/
def carCurrent55LieHom : Matrix (Fin 5) (Fin 5) ℝ →ₗ⁅ℝ⁆ Cl55 where
  toLinearMap := carCurrent55_linear
  map_lie' := by
    intro M N
    change carCurrent55 (fun i j => (M * N - N * M) i j) =
      carCurrent55 (fun i j => M i j) *
        carCurrent55 (fun i j => N i j) -
      carCurrent55 (fun i j => N i j) *
        carCurrent55 (fun i j => M i j)
    simpa [Matrix.mul_apply] using
      (carCurrent55_lie_hom (fun i j => M i j) (fun i j => N i j)).symm

/-! ## An explicit `so(3)` action on five modes

The first three modes carry the defining vector representation of `so(3)`;
the last two modes are fixed.  This is a concrete five-mode matrix
representation, not the irreducible spin-2 representation.  Composing it with
the CAR current gives a specific `so(3)` Lie action on the five-mode CAR
algebra.  No physical nuclear identification is asserted, and this is not
identified with the nuclear two-mode `SU(2)` owner.
-/

local notation "ThreePlusTwo" => Fin 3 ⊕ Fin 2
local notation "Modes55" => Matrix (Fin 5) (Fin 5) ℝ
local notation "So3" => LieAlgebra.Orthogonal.so (Fin 3) ℝ

private def blockModeMatrix (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix ThreePlusTwo ThreePlusTwo ℝ :=
  Matrix.fromBlocks A 0 0 0

private def reindexModes : ThreePlusTwo ≃ Fin 5 := finSumFinEquiv

/-- Extend a `3 × 3` matrix by two zero modes and identify the sum carrier
`Fin 3 ⊕ Fin 2` with the native five-mode index. -/
def vectorModeMatrix (A : Matrix (Fin 3) (Fin 3) ℝ) : Modes55 :=
  Matrix.reindexAlgEquiv ℝ ℝ reindexModes (blockModeMatrix A)

theorem blockModeMatrix_add (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    blockModeMatrix (A + B) = blockModeMatrix A + blockModeMatrix B := by
  unfold blockModeMatrix
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.fromBlocks]

theorem blockModeMatrix_smul (r : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    blockModeMatrix (r • A) = r • blockModeMatrix A := by
  unfold blockModeMatrix
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.fromBlocks]

theorem blockModeMatrix_neg (A : Matrix (Fin 3) (Fin 3) ℝ) :
    blockModeMatrix (-A) = -blockModeMatrix A := by
  unfold blockModeMatrix
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.fromBlocks]

theorem blockModeMatrix_sub (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    blockModeMatrix (A - B) = blockModeMatrix A - blockModeMatrix B := by
  rw [sub_eq_add_neg, blockModeMatrix_add, blockModeMatrix_neg]
  simp [sub_eq_add_neg]

theorem blockModeMatrix_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    blockModeMatrix (A * B) = blockModeMatrix A * blockModeMatrix B := by
  unfold blockModeMatrix
  rw [Matrix.fromBlocks_multiply]
  simp

/-- The five-mode block extension is a Lie homomorphism on the defining
`so(3)` matrix subalgebra. -/
def so3VectorModeLieHom : So3 →ₗ⁅ℝ⁆ Modes55 where
  toFun A := vectorModeMatrix A.1
  map_add' A B := by
    change Matrix.reindexAlgEquiv ℝ ℝ reindexModes
        (blockModeMatrix (A.1 + B.1)) = _
    rw [blockModeMatrix_add]
    exact (Matrix.reindexAlgEquiv ℝ ℝ reindexModes).map_add _ _
  map_smul' r A := by
    change Matrix.reindexAlgEquiv ℝ ℝ reindexModes
        (blockModeMatrix (r • A.1)) = _
    rw [blockModeMatrix_smul]
    exact (Matrix.reindexAlgEquiv ℝ ℝ reindexModes).toLinearMap.map_smul r _
  map_lie' := by
    intro A B
    change Matrix.reindexAlgEquiv ℝ ℝ reindexModes
        (blockModeMatrix (A.1 * B.1 - B.1 * A.1)) = _
    rw [blockModeMatrix_sub, map_sub, blockModeMatrix_mul,
      blockModeMatrix_mul, map_mul, map_mul]
    rfl

/-- The concrete defining `so(3)` action on five modes induces a Lie
homomorphism into the native five-mode CAR-Clifford algebra. -/
def so3VectorModeCARRotation : So3 →ₗ⁅ℝ⁆ Cl55 :=
  carCurrent55LieHom.comp so3VectorModeLieHom

/-- Every generator in this concrete `so(3)` current lands in the native
spin-bivector Lie subalgebra. -/
theorem so3VectorModeCARRotation_mem_spinBivector55 (A : So3) :
    so3VectorModeCARRotation A ∈ (SpinBivector55 : LieSubalgebra ℝ Cl55) := by
  change carCurrent55 (vectorModeMatrix A.1) ∈
    (SpinBivector55 : LieSubalgebra ℝ Cl55)
  exact carCurrent55_mem_spinBivector55 (vectorModeMatrix A.1)

/-- The selected `so(3)` representation valued directly in the native
`SpinBivector55` Lie algebra, rather than only in the ambient Clifford ring. -/
def so3VectorModeSpinBivectorLieHom : So3 →ₗ⁅ℝ⁆ SpinBivector55 where
  toFun A := ⟨so3VectorModeCARRotation A,
    so3VectorModeCARRotation_mem_spinBivector55 A⟩
  map_add' A B := by
    apply Subtype.ext
    change so3VectorModeCARRotation (A + B) = _
    exact so3VectorModeCARRotation.map_add A B
  map_smul' r A := by
    apply Subtype.ext
    change so3VectorModeCARRotation (r • A) = _
    exact so3VectorModeCARRotation.map_smul r A
  map_lie' := by
    intro A B
    apply Subtype.ext
    change so3VectorModeCARRotation ⁅A, B⁆ = _
    exact so3VectorModeCARRotation.map_lie A B

/-- The older five-grade owner and the general matrix-current owner use the
same elementary skew-mode generator. -/
theorem orbitalRotation55_eq_carCurrent55 (i j : Fin 5) :
    InfoGeometry.Physics.FiveGradeRotationPairIntertwiner.orbitalRotation55 i j =
      carCurrent55 (Matrix.single i j (1 : ℝ) - Matrix.single j i 1) := by
  change mixedGenerator55 i j - mixedGenerator55 j i = _
  exact (carCurrent55_skewMatrixUnit i j).symm

/-! ## A real quadrupole (spin-two type) representation on five modes

The five basis vectors are the harmonic quadratic forms `xz`, `yz`,
`x²-y²`, `xy`, and `2z²-x²-y²`.  The following matrices give the induced
infinitesimal rotation action.  This is distinct from the reducible vector
representation above and is the concrete five-dimensional CAR input used for
the spin-two bridge.
-/

private def quadrupoleX : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, 1, 0;
    0, 0, -2, 0, -6;
    0, 1 / 2, 0, 0, 0;
    -1, 0, 0, 0, 0;
    0, 1 / 2, 0, 0, 0]

private def quadrupoleY : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, -2, 0, 6;
    0, 0, 0, -1, 0;
    1 / 2, 0, 0, 0, 0;
    0, 1, 0, 0, 0;
    -1 / 2, 0, 0, 0, 0]

private def quadrupoleZ : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, -1, 0, 0, 0;
    1, 0, 0, 0, 0;
    0, 0, 0, -1, 0;
    0, 0, 4, 0, 0;
    0, 0, 0, 0, 0]

private def so3CoordinateX (A : So3) : ℝ := A.1 2 1
private def so3CoordinateY (A : So3) : ℝ := A.1 0 2
private def so3CoordinateZ (A : So3) : ℝ := A.1 1 0

private theorem so3_matrix_coordinates (A : So3) :
    A.1 = !![0, -so3CoordinateZ A, so3CoordinateY A;
             so3CoordinateZ A, 0, -so3CoordinateX A;
             -so3CoordinateY A, so3CoordinateX A, 0] := by
  have hskew := (LieAlgebra.Orthogonal.mem_so (R := ℝ) (n := Fin 3) A.1).mp A.2
  have hentry (i j : Fin 3) : A.1 j i = -A.1 i j := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hskew
    simpa [Matrix.transpose_apply] using h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [so3CoordinateX, so3CoordinateY, so3CoordinateZ,
      Matrix.of_apply] <;>
    linarith [hentry 0 0, hentry 0 1, hentry 0 2,
      hentry 1 0, hentry 1 1, hentry 1 2,
      hentry 2 0, hentry 2 1, hentry 2 2]

private theorem so3_commutator_coordinates (A B : So3) :
    so3CoordinateX ⁅A, B⁆ =
        so3CoordinateY A * so3CoordinateZ B -
          so3CoordinateZ A * so3CoordinateY B ∧
      so3CoordinateY ⁅A, B⁆ =
        so3CoordinateZ A * so3CoordinateX B -
          so3CoordinateX A * so3CoordinateZ B ∧
      so3CoordinateZ ⁅A, B⁆ =
        so3CoordinateX A * so3CoordinateY B -
          so3CoordinateY A * so3CoordinateX B := by
  have hA := so3_matrix_coordinates A
  have hB := so3_matrix_coordinates B
  constructor
  · change (A.1 * B.1 - B.1 * A.1) 2 1 = _
    rw [hA, hB]
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ,
      so3CoordinateX, so3CoordinateY, so3CoordinateZ]; ring
  constructor
  · change (A.1 * B.1 - B.1 * A.1) 0 2 = _
    rw [hA, hB]
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ,
      so3CoordinateX, so3CoordinateY, so3CoordinateZ]; ring
  · change (A.1 * B.1 - B.1 * A.1) 1 0 = _
    rw [hA, hB]
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ,
      so3CoordinateX, so3CoordinateY, so3CoordinateZ]; ring

theorem quadrupoleX_Y_bracket :
    quadrupoleX * quadrupoleY - quadrupoleY * quadrupoleX = quadrupoleZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quadrupoleX, quadrupoleY, quadrupoleZ, Matrix.mul_apply,
      Fin.sum_univ_succ]

theorem quadrupoleY_Z_bracket :
    quadrupoleY * quadrupoleZ - quadrupoleZ * quadrupoleY = quadrupoleX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quadrupoleX, quadrupoleY, quadrupoleZ, Matrix.mul_apply,
      Fin.sum_univ_succ]

theorem quadrupoleZ_X_bracket :
    quadrupoleZ * quadrupoleX - quadrupoleX * quadrupoleZ = quadrupoleY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quadrupoleX, quadrupoleY, quadrupoleZ, Matrix.mul_apply,
      Fin.sum_univ_succ]

theorem quadrupoleX_Y_lie : ⁅quadrupoleX, quadrupoleY⁆ = quadrupoleZ := by
  rw [LieRing.of_associative_ring_bracket]
  exact quadrupoleX_Y_bracket

theorem quadrupoleY_Z_lie : ⁅quadrupoleY, quadrupoleZ⁆ = quadrupoleX := by
  rw [LieRing.of_associative_ring_bracket]
  exact quadrupoleY_Z_bracket

theorem quadrupoleZ_X_lie : ⁅quadrupoleZ, quadrupoleX⁆ = quadrupoleY := by
  rw [LieRing.of_associative_ring_bracket]
  exact quadrupoleZ_X_bracket

theorem quadrupoleY_X_lie : ⁅quadrupoleY, quadrupoleX⁆ = -quadrupoleZ := by
  have h := lie_skew (x := quadrupoleX) (y := quadrupoleY)
  rw [quadrupoleX_Y_lie] at h
  have hh := congrArg Neg.neg h
  simpa using hh

theorem quadrupoleZ_Y_lie : ⁅quadrupoleZ, quadrupoleY⁆ = -quadrupoleX := by
  have h := lie_skew (x := quadrupoleY) (y := quadrupoleZ)
  rw [quadrupoleY_Z_lie] at h
  have hh := congrArg Neg.neg h
  simpa using hh

theorem quadrupoleX_Z_lie : ⁅quadrupoleX, quadrupoleZ⁆ = -quadrupoleY := by
  have h := lie_skew (x := quadrupoleZ) (y := quadrupoleX)
  rw [quadrupoleZ_X_lie] at h
  have hh := congrArg Neg.neg h
  simpa using hh

/-- The quadratic Casimir on these five real modes is the spin-two value
`-2(2+1) = -6`. -/
theorem quadrupole_casimir :
    quadrupoleX * quadrupoleX + quadrupoleY * quadrupoleY +
      quadrupoleZ * quadrupoleZ = (-6 : ℝ) • (1 : Modes55) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quadrupoleX, quadrupoleY, quadrupoleZ, Matrix.mul_apply,
      Fin.sum_univ_succ]

private def quadrupoleModeMatrix (A : So3) : Modes55 :=
  so3CoordinateX A • quadrupoleX + so3CoordinateY A • quadrupoleY +
    so3CoordinateZ A • quadrupoleZ

/-- The quadrupole matrices represent the standard matrix commutator on
`so(3)`; the proof uses the actual skew-matrix coordinates. -/
def so3QuadrupoleModeLieHom : So3 →ₗ⁅ℝ⁆ Modes55 where
  toFun := quadrupoleModeMatrix
  map_add' A B := by
    ext i j
    simp [quadrupoleModeMatrix, so3CoordinateX, so3CoordinateY,
      so3CoordinateZ]
    ring
  map_smul' r A := by
    ext i j
    simp [quadrupoleModeMatrix, so3CoordinateX, so3CoordinateY,
      so3CoordinateZ]
    ring
  map_lie' := by
    intro A B
    have hcoord := so3_commutator_coordinates A B
    dsimp only [quadrupoleModeMatrix]
    rw [hcoord.1, hcoord.2.1, hcoord.2.2]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self,
      quadrupoleX_Y_lie, quadrupoleY_Z_lie, quadrupoleZ_X_lie,
      quadrupoleY_X_lie, quadrupoleZ_Y_lie, quadrupoleX_Z_lie]
    module

/-- The genuine quadrupole current acts on the native five-mode CAR algebra. -/
def so3QuadrupoleCARRotation : So3 →ₗ⁅ℝ⁆ Cl55 :=
  carCurrent55LieHom.comp so3QuadrupoleModeLieHom

/-- The spin-two-type infinitesimal action preserves every number-operator
grade on the native CAR algebra. -/
theorem so3QuadrupoleCARRotation_preserves_grade
    (A : So3) (k : ℤ) {X : Cl55} (hX : X ∈ cl55GradeSubmodule k) :
    so3QuadrupoleCARRotation A * X - X * so3QuadrupoleCARRotation A ∈
      cl55GradeSubmodule k := by
  change carCurrent55 (fun i j => quadrupoleModeMatrix A i j) * X -
      X * carCurrent55 (fun i j => quadrupoleModeMatrix A i j) ∈ _
  exact carCurrent55_commutator_preserves_grade
    (fun i j => quadrupoleModeMatrix A i j) k hX

/-- In particular, the quadrupole current preserves the pair-creation
(two-particle) sector. This is kinematic and makes no dynamical claim. -/
theorem so3QuadrupoleCARRotation_preserves_pairCreation_grade
    (A : So3) (i j : Fin 5) :
    so3QuadrupoleCARRotation A * (creation55 i * creation55 j) -
      (creation55 i * creation55 j) * so3QuadrupoleCARRotation A ∈
        cl55GradeSubmodule 2 := by
  apply so3QuadrupoleCARRotation_preserves_grade A 2
  change HasOperatorGrade numberOperator55 (creation55 i * creation55 j) 2
  exact grade_mul (creation55_mem_grade_one i) (creation55_mem_grade_one j)

/-- The quadrupole current likewise preserves the pair-annihilation sector. -/
theorem so3QuadrupoleCARRotation_preserves_pairAnnihilation_grade
    (A : So3) (i j : Fin 5) :
    so3QuadrupoleCARRotation A * (annihilation55 i * annihilation55 j) -
      (annihilation55 i * annihilation55 j) * so3QuadrupoleCARRotation A ∈
        cl55GradeSubmodule (-2) := by
  apply so3QuadrupoleCARRotation_preserves_grade A (-2)
  change HasOperatorGrade numberOperator55
    (annihilation55 i * annihilation55 j) (-2)
  exact grade_mul (annihilation55_mem_grade_neg_one i)
    (annihilation55_mem_grade_neg_one j)

/-- The quadrupole (spin-two-type) `so(3)` action maps to the native
`SpinBivector55` Lie algebra through the five-mode CAR current. This does not
identify the map with a physical nuclear angular-momentum triple. -/
def so3QuadrupoleSpinBivectorLieHom : So3 →ₗ⁅ℝ⁆ SpinBivector55 where
  toFun A := ⟨so3QuadrupoleCARRotation A, by
    change carCurrent55LieHom (so3QuadrupoleModeLieHom A) ∈ _
    change carCurrent55 (quadrupoleModeMatrix A) ∈
      (SpinBivector55 : LieSubalgebra ℝ Cl55)
    exact carCurrent55_mem_spinBivector55 (quadrupoleModeMatrix A)⟩
  map_add' A B := by
    apply Subtype.ext
    change so3QuadrupoleCARRotation (A + B) = _
    exact so3QuadrupoleCARRotation.map_add A B
  map_smul' r A := by
    apply Subtype.ext
    change so3QuadrupoleCARRotation (r • A) = _
    exact so3QuadrupoleCARRotation.map_smul r A
  map_lie' := by
    intro A B
    apply Subtype.ext
    change so3QuadrupoleCARRotation ⁅A, B⁆ = _
    exact so3QuadrupoleCARRotation.map_lie A B

/-- The CAR commutator acts as a derivation on a product. -/
private theorem carCurrent55_commutator_mul
    (M : Fin 5 → Fin 5 → ℝ) (X Y : Cl55) :
    carCurrent55 M * (X * Y) - (X * Y) * carCurrent55 M =
      (carCurrent55 M * X - X * carCurrent55 M) * Y +
        X * (carCurrent55 M * Y - Y * carCurrent55 M) := by
  noncomm_ring

/-- The generic CAR current acts on pair creation by the induced exterior-square
representation of its five-mode matrix. -/
theorem carCurrent55_commutator_pairCreation
    (M : Fin 5 → Fin 5 → ℝ) (i j : Fin 5) :
    carCurrent55 M * (creation55 i * creation55 j) -
      (creation55 i * creation55 j) * carCurrent55 M =
        (∑ k : Fin 5, (M k i) • creation55 k) * creation55 j +
          creation55 i * (∑ k : Fin 5, (M k j) • creation55 k) := by
  rw [carCurrent55_commutator_mul,
    carCurrent55_commutator_creation, carCurrent55_commutator_creation]

/-- The contragredient CAR current acts on pair annihilation by the induced
exterior-square representation. -/
theorem carCurrent55_commutator_pairAnnihilation
    (M : Fin 5 → Fin 5 → ℝ) (i j : Fin 5) :
    carCurrent55 M * (annihilation55 i * annihilation55 j) -
      (annihilation55 i * annihilation55 j) * carCurrent55 M =
        (-∑ k : Fin 5, (M i k) • annihilation55 k) * annihilation55 j +
          annihilation55 i * (-∑ k : Fin 5, (M j k) • annihilation55 k) := by
  rw [carCurrent55_commutator_mul,
    carCurrent55_commutator_annihilation,
    carCurrent55_commutator_annihilation]

/-- The selected quadrupole current acts on the two-creation sector by the
exterior-square of its actual five-mode matrix representation. -/
theorem so3QuadrupoleCARRotation_pairCreation_action
    (A : So3) (i j : Fin 5) :
    so3QuadrupoleCARRotation A * (creation55 i * creation55 j) -
      (creation55 i * creation55 j) * so3QuadrupoleCARRotation A =
        (∑ k : Fin 5, (quadrupoleModeMatrix A k i) • creation55 k) *
            creation55 j +
          creation55 i *
            (∑ k : Fin 5, (quadrupoleModeMatrix A k j) • creation55 k) := by
  change carCurrent55 (fun k l => quadrupoleModeMatrix A k l) *
      (creation55 i * creation55 j) -
      (creation55 i * creation55 j) *
        carCurrent55 (fun k l => quadrupoleModeMatrix A k l) = _
  exact carCurrent55_commutator_pairCreation
    (fun k l => quadrupoleModeMatrix A k l) i j

/-- The selected quadrupole current acts on pair annihilation by the
contragredient exterior-square representation. -/
theorem so3QuadrupoleCARRotation_pairAnnihilation_action
    (A : So3) (i j : Fin 5) :
    so3QuadrupoleCARRotation A * (annihilation55 i * annihilation55 j) -
      (annihilation55 i * annihilation55 j) * so3QuadrupoleCARRotation A =
        (-∑ k : Fin 5, (quadrupoleModeMatrix A i k) • annihilation55 k) *
            annihilation55 j +
          annihilation55 i *
            (-∑ k : Fin 5, (quadrupoleModeMatrix A j k) • annihilation55 k) := by
  change carCurrent55 (fun k l => quadrupoleModeMatrix A k l) *
      (annihilation55 i * annihilation55 j) -
      (annihilation55 i * annihilation55 j) *
        carCurrent55 (fun k l => quadrupoleModeMatrix A k l) = _
  exact carCurrent55_commutator_pairAnnihilation
    (fun k l => quadrupoleModeMatrix A k l) i j

end InfoGeometry.Physics.So3CARRotationIntertwiner

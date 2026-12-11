/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import InfoGeometry.Canonical.MajoranaUHFJordanWignerInduction
import InfoGeometry.Clifford.Cl11TensorTower
import InfoGeometry.Clifford.JordanWignerCAR
import InfoGeometry.Clifford.Cl11JordanWignerCARBridge

set_option autoImplicit false

open scoped Kronecker

/-!
# Reindexing the ring-generic successor into the `Cl(1,1)` tensor tower

The block owner uses `m ⊕ m`; the maintained tensor tower appends a `Fin 2`
factor, so its carrier is `m × Fin 2`.  This module gives the explicit index
equivalence and proves that the generic embedding and successor operators are
the tower's existing ones after that reindexing.  The left sum branch is sent
to local occupation `1`, preserving the tower's creation/annihilation naming.
-/
namespace InfoGeometry.Canonical.MajoranaUHFJordanWignerTensorTowerBridge

open InfoGeometry.Canonical.MajoranaUHFJordanWignerInduction
open InfoGeometry.Clifford.Cl11TensorTower
open InfoGeometry.Clifford.JordanWignerBridge
open InfoGeometry.Clifford.JordanWignerCAR
open InfoGeometry.Clifford.Cl11JordanWignerCARBridge

/-- Reindex the two block copies as the old tensor index followed by a local
binary occupation.  The reversed branch assignment makes the lower-left block
`newCreate` correspond to the repository's upper-right `a_dagger_base`. -/
def sumToProduct (m : Type*) : (m ⊕ m) ≃ (m × Fin 2) where
  toFun
    | Sum.inl i => (i, 1)
    | Sum.inr i => (i, 0)
  invFun
    | (i, 0) => Sum.inr i
    | (i, 1) => Sum.inl i
  left_inv := by
    intro x
    cases x <;> rfl
  right_inv := by
    rintro ⟨i, b⟩
    fin_cases b <;> rfl

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The diagonal block copy is `A ⊗ₖ 1` after the explicit sum/product
reindexing. -/
theorem oldMode_reindex (A : Matrix m m ℝ) :
    Matrix.reindex (sumToProduct m) (sumToProduct m) (oldMode A) =
      A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext p q
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.reindex, sumToProduct, oldMode]

/-- On the repository's `Cl(1,1)` finite carrier, the generic block copy is
exactly the existing append-identity tower embedding after reindexing. -/
theorem oldMode_reindex_stageEmbedding (n : ℕ) (A : MatStage n) :
    Matrix.reindexRingEquiv ℝ
      (sumToProduct (InfoGeometry.Clifford.TowerMatrix.Idx n)) (oldMode A) =
      stageEmbed n A := by
  change Matrix.reindex (sumToProduct (InfoGeometry.Clifford.TowerMatrix.Idx n))
      (sumToProduct (InfoGeometry.Clifford.TowerMatrix.Idx n)) (oldMode A) =
      A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  exact oldMode_reindex A

/-- Under the same reindexing, the lower-left block is the old parity string
tensored with the maintained local creation atom. -/
theorem newCreate_reindex (n : ℕ) (Γ : MatStage n) :
    Matrix.reindex (sumToProduct (InfoGeometry.Clifford.TowerMatrix.Idx n))
      (sumToProduct (InfoGeometry.Clifford.TowerMatrix.Idx n)) (newCreate Γ) =
      Γ ⊗ₖ a_dagger_base := by
  ext p q
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.reindex, sumToProduct, newCreate, a_dagger_base]

/-- The upper-right block is the old parity string tensored with the maintained
local annihilation atom. -/
theorem newAnnihilate_reindex (n : ℕ) (Γ : MatStage n) :
    Matrix.reindex (sumToProduct (InfoGeometry.Clifford.TowerMatrix.Idx n))
      (sumToProduct (InfoGeometry.Clifford.TowerMatrix.Idx n)) (newAnnihilate Γ) =
      Γ ⊗ₖ a_base := by
  ext p q
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.reindex, sumToProduct, newAnnihilate, a_base]

/-- The block owner's `newCreate` is the established one-step JW creation
operator after reindexing. -/
theorem newCreate_reindex_jw_u_new (n : ℕ) :
    Matrix.reindex (sumToProduct (InfoGeometry.Clifford.TowerMatrix.Idx n))
      (sumToProduct (InfoGeometry.Clifford.TowerMatrix.Idx n))
      (newCreate (globalChirality n)) = jw_u_new n := by
  rw [newCreate_reindex]
  rfl

/-- The block owner's `newAnnihilate` is the established one-step JW
annihilation operator after reindexing. -/
theorem newAnnihilate_reindex_jw_v_new (n : ℕ) :
    Matrix.reindex (sumToProduct (InfoGeometry.Clifford.TowerMatrix.Idx n))
      (sumToProduct (InfoGeometry.Clifford.TowerMatrix.Idx n))
      (newAnnihilate (globalChirality n)) = jw_v_new n := by
  rw [newAnnihilate_reindex]
  rfl

/-- The reindexed block creation operator agrees with the existing last-site
creation string in the finite tensor tower. -/
theorem newCreate_reindex_jwCreation_last (n : ℕ) :
    Matrix.reindex (sumToProduct (InfoGeometry.Clifford.TowerMatrix.Idx n))
      (sumToProduct (InfoGeometry.Clifford.TowerMatrix.Idx n))
      (newCreate (globalChirality n)) =
      jwCreation (n + 1) ⟨n, Nat.lt_succ_self n⟩ := by
  rw [newCreate_reindex_jw_u_new, jwCreation_last_eq_jw_u_new]

/-- The reindexed block annihilation operator agrees with the existing
last-site annihilation string in the finite tensor tower. -/
theorem newAnnihilate_reindex_jwAnnihilation_last (n : ℕ) :
    Matrix.reindex (sumToProduct (InfoGeometry.Clifford.TowerMatrix.Idx n))
      (sumToProduct (InfoGeometry.Clifford.TowerMatrix.Idx n))
      (newAnnihilate (globalChirality n)) =
      jwAnnihilation (n + 1) ⟨n, Nat.lt_succ_self n⟩ := by
  rw [newAnnihilate_reindex_jw_v_new, jwAnnihilation_last_eq_jw_v_new]

/-- The repository's local chiral atom is the diagonal sign required by the
block parity after the occupation-ordered reindexing. -/
theorem gamma_chiral_base_diagonal :
    gamma_chiral_base = !![(-1 : ℝ), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gamma_chiral_base, gamma_0_base, gamma_1_base,
      InfoGeometry.Clifford.Cl11Matrix.J1,
      InfoGeometry.Clifford.Cl11Matrix.Eminus,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- Successor parity becomes tensoring the old parity string with the local
`Cl(1,1)` chiral atom. -/
theorem nextParity_reindex (n : ℕ) (Γ : MatStage n) :
    Matrix.reindex (sumToProduct (InfoGeometry.Clifford.TowerMatrix.Idx n))
      (sumToProduct (InfoGeometry.Clifford.TowerMatrix.Idx n)) (nextParity Γ) =
      Γ ⊗ₖ gamma_chiral_base := by
  rw [gamma_chiral_base_diagonal]
  ext p q
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.reindex, sumToProduct, nextParity]

/-- For the old global chirality string, the reindexed block successor parity
is exactly the maintained chirality at the next tensor stage. -/
theorem nextParity_reindex_globalChirality (n : ℕ) :
    Matrix.reindex (sumToProduct (InfoGeometry.Clifford.TowerMatrix.Idx n))
      (sumToProduct (InfoGeometry.Clifford.TowerMatrix.Idx n))
      (nextParity (globalChirality n)) = globalChirality (n + 1) := by
  rw [nextParity_reindex]
  rfl

/-- The generic block CAR specializes at the maintained parity string by
reusing its native involution theorem. -/
theorem block_successor_car (n : ℕ) :
    oddSuperBracket (newCreate (globalChirality n))
      (newAnnihilate (globalChirality n)) = 1 :=
  newMode_car (globalChirality n) (globalChirality_sq n)

/-- After reindexing, that generic block CAR is precisely the existing
one-step Jordan--Wigner CAR theorem. -/
theorem successor_car_reindexes_to_repo (n : ℕ) :
    Matrix.reindexRingEquiv ℝ
      (sumToProduct (InfoGeometry.Clifford.TowerMatrix.Idx n))
      (oddSuperBracket (newCreate (globalChirality n))
        (newAnnihilate (globalChirality n))) = 1 := by
  simp only [oddSuperBracket, map_add, map_mul,
    Matrix.coe_reindexRingEquiv,
    newCreate_reindex_jw_u_new, newAnnihilate_reindex_jw_v_new]
  exact jw_uv_anticomm_new n

end InfoGeometry.Canonical.MajoranaUHFJordanWignerTensorTowerBridge

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.UHFInductiveColimitBoundary
import InfoGeometry.Clifford.Cl11TensorTowerLimit
import InfoGeometry.Clifford.Cl11SplitTowerMatrixEquiv

set_option autoImplicit false

/-!
# Cantor word cylinders in the real `Cl(1,1)` tensor tower

Finite binary words index the diagonal-cylinder lane.  The real Clifford tower
has recursively indexed matrix stages.  This bridge gives a recursive,
extension-compatible equivalence between their finite index types, reindexes
real matrix stages by that equivalence, and proves that a word-indexed diagonal
matrix unit refines to its two child units under the tower bonding map.  An
infinite boundary prefix selects the corresponding child in the direct limit.

This is an index and finite real-matrix-stage bridge.  It does not map the
complex-valued UHF diagonal algebras to the real Clifford stages, identify their
completions or colimits, or assert an infinite tensor-product completion.
-/

noncomputable section

namespace InfoGeometry.Canonical.CantorWordCliffordTowerBridge

open InfoGeometry.Canonical.UHFInductiveColimitBoundary
open InfoGeometry.Clifford.TowerMatrix
open InfoGeometry.Clifford.Cl11TensorTower
open InfoGeometry.Clifford.Cl11TensorTowerLimit
open InfoGeometry.Clifford.Cl11SplitTowerMatrixEquiv

/-- Split a binary word into its first `n` coordinates and its last bit. -/
def bitWordSuccEquiv (n : ℕ) : BitWord (n + 1) ≃ BitWord n × Bool where
  toFun w := (fun i => w i.castSucc, w (Fin.last n))
  invFun p := fun i => Fin.lastCases p.2 (fun j => p.1 j) i
  left_inv w := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.lastCases_castSucc]
  right_inv p := by
    rcases p with ⟨w, b⟩
    apply Prod.ext
    · funext i
      simp only [Fin.lastCases_castSucc]
    · simp

/-- Identify the binary alphabet with the last tensor factor's two indices. -/
def boolFinTwoEquiv : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp] theorem boolFinTwoEquiv_false : boolFinTwoEquiv false = 0 := rfl

@[simp] theorem boolFinTwoEquiv_true : boolFinTwoEquiv true = 1 := rfl

/--
Recursive index equivalence from length-`n` Cantor words to the `n`-fold
binary tensor index.  Its successor clause sends the last bit to the last
`Fin 2` tensor coordinate.
-/
def bitWordIndexEquiv : (n : ℕ) → BitWord n ≃ InfoGeometry.Clifford.TowerMatrix.Idx n
  | 0 =>
      { toFun := fun _ => default
        invFun := fun _ => default
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _ }
  | n + 1 => (bitWordSuccEquiv n).trans
      ((bitWordIndexEquiv n).prodCongr boolFinTwoEquiv)

@[simp] theorem bitWordIndexEquiv_extendSucc (n : ℕ)
    (w : BitWord n) (b : Bool) :
    bitWordIndexEquiv (n + 1) (extendSucc n w b) =
      (bitWordIndexEquiv n w, boolFinTwoEquiv b) := by
  have hprefix : (fun i : Fin n => extendSucc n w b i.castSucc) = w := by
    funext i
    simp [extendSucc]
  have hlast : extendSucc n w b (Fin.last n) = b := by
    simp [extendSucc]
  change ((bitWordSuccEquiv n).trans
    ((bitWordIndexEquiv n).prodCongr boolFinTwoEquiv)) (extendSucc n w b) = _
  simp [Equiv.trans_apply, bitWordSuccEquiv, hprefix, hlast]

/-- A finite boundary prefix grows by adjoining the next boundary symbol. -/
theorem boundaryPrefix_succ_eq_extendSucc (n : ℕ) (ξ : CantorBoundary) :
    boundaryPrefix (n + 1) ξ =
      extendSucc n (boundaryPrefix n ξ) (ξ n) := by
  funext i
  by_cases hi : i.1 < n
  · simp [boundaryPrefix, extendSucc, hi]
  · have hlast : i.1 = n := by omega
    have hiEq : i = Fin.last n := Fin.ext hlast
    subst i
    simp [boundaryPrefix, extendSucc]

/-- A real finite matrix stage indexed directly by length-`n` binary words. -/
abbrev BitWordMatrixStage (n : ℕ) := Matrix (BitWord n) (BitWord n) ℝ

/-- Reindex the Cantor word matrix stage as the native Clifford tower stage. -/
def wordStageEquiv (n : ℕ) : BitWordMatrixStage n ≃ₐ[ℝ] MatStage n :=
  Matrix.reindexAlgEquiv ℝ ℝ (bitWordIndexEquiv n)

/-- Exact finite-stage algebra equivalence from real matrices indexed by
length-`n` Cantor words to the repository's split Clifford algebra `Cl(n,n)`.
The map composes the word-index equivalence, reindexing of the native tensor
matrix stage to `Fin (2^n)`, and the existing split-Clifford matrix
classification. -/
noncomputable def wordStageCliffordEquiv (n : ℕ) :
    BitWordMatrixStage n ≃ₐ[ℝ] InfoGeometry.CliffordTower.Clsplit n :=
  (wordStageEquiv n).trans
    ((Matrix.reindexAlgEquiv ℝ ℝ (idxEquivFinPowTwo n)).trans
      (splitTowerEquivMatrix n).symm)

@[simp] theorem wordStageEquiv_apply (n : ℕ) (A : BitWordMatrixStage n)
    (u v : BitWord n) :
    wordStageEquiv n A (bitWordIndexEquiv n u) (bitWordIndexEquiv n v) = A u v := by
  simp [wordStageEquiv, Matrix.reindexAlgEquiv, Matrix.reindex_apply]

/-- The matrix unit at a finite Cantor word, viewed in the Clifford stage. -/
def wordCylinderProjection (n : ℕ) (w : BitWord n) : BitWordMatrixStage n :=
  Matrix.single w w (1 : ℝ)

/-- The Clifford-algebra idempotent associated with a finite Cantor cylinder.
It is the image of the word-indexed diagonal matrix unit under the exact
finite-stage algebra equivalence above. -/
noncomputable def wordCylinderCliffordIdempotent (n : ℕ) (w : BitWord n) :
    InfoGeometry.CliffordTower.Clsplit n :=
  wordStageCliffordEquiv n (wordCylinderProjection n w)

/-- Finite Cantor cylinders give genuine idempotents in the corresponding
split Clifford algebra stage. -/
theorem wordCylinderCliffordIdempotent_isIdempotent (n : ℕ) (w : BitWord n) :
    wordCylinderCliffordIdempotent n w * wordCylinderCliffordIdempotent n w =
      wordCylinderCliffordIdempotent n w := by
  unfold wordCylinderCliffordIdempotent wordStageCliffordEquiv
  rw [← map_mul]
  congr 1
  simp [wordCylinderProjection]

/-- The transported cylinder projection in the real Clifford tensor stage. -/
def towerCylinderProjection (n : ℕ) (w : BitWord n) : MatStage n :=
  Matrix.single (bitWordIndexEquiv n w) (bitWordIndexEquiv n w) (1 : ℝ)

/-- Complex-valued diagonal readout of a real binary-word matrix stage.
This is the coefficient map needed to compare the real Clifford stage with
the complex-valued finite-cylinder functions in `UHFInductiveColimitBoundary`.
It reads only the diagonal; no completion or C*-algebra structure is asserted. -/
def wordDiagonalReadout (n : ℕ) (A : BitWordMatrixStage n) : DiagAlg n :=
  fun u => (A u u : ℂ)

/-- The diagonal readout of a word-indexed projection is the indicator of its
finite prefix. -/
theorem wordCylinderProjection_diagonalReadout (n : ℕ) (w : BitWord n) :
    wordDiagonalReadout n (wordCylinderProjection n w) =
      fun u => if u = w then 1 else 0 := by
  funext u
  by_cases huw : u = w
  · simp [wordDiagonalReadout, wordCylinderProjection, huw]
  · have hwu : w ≠ u := fun h => huw h.symm
    simp [wordDiagonalReadout, wordCylinderProjection, huw, hwu]

/-- At every infinite binary boundary, the complex UHF cylinder indicator is
the complexified diagonal readout of the corresponding real matrix
projection.  Combined with `wordStageEquiv_cylinderProjection`, this gives an
explicit finite-stage bridge from the native real Clifford tower to the
complex-valued Cantor cylinder lane. -/
theorem wordCylinderProjection_readout_eq_cylinder (n : ℕ) (w : BitWord n) :
    (fun ξ : CantorBoundary =>
      wordDiagonalReadout n (wordCylinderProjection n w) (boundaryPrefix n ξ)) =
        cylinder n (fun u => if u = w then 1 else 0) := by
  funext ξ
  by_cases hξ : boundaryPrefix n ξ = w
  · simp [cylinder, wordDiagonalReadout, wordCylinderProjection, hξ]
  · have hξ' : w ≠ boundaryPrefix n ξ := fun h => hξ h.symm
    simp [cylinder, wordDiagonalReadout, wordCylinderProjection, hξ, hξ']

@[simp] theorem wordStageEquiv_cylinderProjection (n : ℕ) (w : BitWord n) :
    wordStageEquiv n (wordCylinderProjection n w) = towerCylinderProjection n w := by
  ext i j
  have hwi (i : InfoGeometry.Clifford.TowerMatrix.Idx n) :
      w = (bitWordIndexEquiv n).symm i ↔ bitWordIndexEquiv n w = i := by
    constructor
    · intro h
      simpa using congrArg (bitWordIndexEquiv n) h
    · intro h
      apply (bitWordIndexEquiv n).injective
      simpa using h
  simp [wordStageEquiv, wordCylinderProjection, towerCylinderProjection,
    Matrix.reindexAlgEquiv, Matrix.reindex_apply, Matrix.single, hwi]

/--
The Clifford tower bonding map refines a binary cylinder into the two child
cylinders.  This is the actual compatibility law between the Cantor prefix
tree and the tensor-stage geometry.
-/
theorem stageEmbed_wordCylinderProjection (n : ℕ) (w : BitWord n) :
    stageEmbed n (towerCylinderProjection n w) =
      towerCylinderProjection (n + 1) (extendSucc n w false) +
      towerCylinderProjection (n + 1) (extendSucc n w true) := by
  change stageEmbed n (Matrix.single (bitWordIndexEquiv n w)
    (bitWordIndexEquiv n w) (1 : ℝ)) = _
  rw [stageEmbed_matrixUnit]
  change Matrix.single (bitWordIndexEquiv n w, (0 : Fin 2))
      (bitWordIndexEquiv n w, (0 : Fin 2)) (1 : ℝ) +
    Matrix.single (bitWordIndexEquiv n w, (1 : Fin 2))
      (bitWordIndexEquiv n w, (1 : Fin 2)) (1 : ℝ) =
    Matrix.single (bitWordIndexEquiv (n + 1) (extendSucc n w false))
      (bitWordIndexEquiv (n + 1) (extendSucc n w false)) (1 : ℝ) +
    Matrix.single (bitWordIndexEquiv (n + 1) (extendSucc n w true))
      (bitWordIndexEquiv (n + 1) (extendSucc n w true)) (1 : ℝ)
  rw [bitWordIndexEquiv_extendSucc, bitWordIndexEquiv_extendSucc]
  rfl

/--
In the native direct limit, every finite Cantor cylinder equals the sum of its
two children.  This is the finite-word refinement law transported all the way
to the existing Clifford tower colimit.
-/
theorem colimit_wordCylinderProjection_refinement (n : ℕ) (w : BitWord n) :
    ofStage n (towerCylinderProjection n w) =
      ofStage (n + 1) (towerCylinderProjection (n + 1) (extendSucc n w false)) +
      ofStage (n + 1) (towerCylinderProjection (n + 1) (extendSucc n w true)) := by
  rw [← ofStage_apply_bond n (towerCylinderProjection n w)]
  rw [stageEmbed_wordCylinderProjection]
  exact ofStage_add (n + 1)
    (towerCylinderProjection (n + 1) (extendSucc n w false))
    (towerCylinderProjection (n + 1) (extendSucc n w true))

/--
Along an infinite Cantor boundary, the next finite cylinder is the child
selected by its next symbol; the sibling cylinder completes the exact
two-child refinement in the Clifford colimit.
-/
theorem colimit_boundaryCylinder_refinement (n : ℕ) (ξ : CantorBoundary) :
    ofStage n (towerCylinderProjection n (boundaryPrefix n ξ)) =
      ofStage (n + 1) (towerCylinderProjection (n + 1) (boundaryPrefix (n + 1) ξ)) +
      ofStage (n + 1)
        (towerCylinderProjection (n + 1)
          (extendSucc n (boundaryPrefix n ξ) (!ξ n))) := by
  have h := colimit_wordCylinderProjection_refinement n (boundaryPrefix n ξ)
  cases hbit : ξ n <;>
    simpa [boundaryPrefix_succ_eq_extendSucc, hbit, add_comm] using h

end InfoGeometry.Canonical.CantorWordCliffordTowerBridge

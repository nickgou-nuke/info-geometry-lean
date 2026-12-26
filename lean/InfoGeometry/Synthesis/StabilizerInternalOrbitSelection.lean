/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.Clifford55Split32PureSpinor
import InfoGeometry.PureMath.Clifford55Clifford64BitwordAnomaly
import InfoGeometry.Clifford.Pin55KleinGlideExplicit
import InfoGeometry.Physics.ColorIsospinCharge
import InfoGeometry.Physics.QCDColorCARAnyonBridge
import InfoGeometry.Canonical.QutritGellMannCasimir
import InfoGeometry.Physics.Cl55WignerSU4Embedding
import InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras
import InfoGeometry.PureMath.SplitG22WignerLittleGroups
import InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes

/-!
# Internal Stabilizer `H_int = S(U(3)_c × U(2)_L)` and Split-`G₂` Norm Orbits

Composes the repository's verified `Cl(5,5)`, `SU(3)_c`, `S(U(3) × U(2))`, Furey/CAR charge,
and split-octonion `g_{2(2)}` modules without duplication:

1. **Common `32D` Complex Spinor Carrier `M32C` & Embeddings**:
   Constructs `M32C := Matrix Idx32 Idx32 ℂ` with explicit algebra embeddings from
   `Clifford55Split32PureSpinor.M32Q`, `Pin55KleinGlideExplicit.M32Z`, and `Cl55WittCAR.MatStage 5`
   (via `idx5EquivProd32`), identifying the five-mode Witt CAR generators, occupation projectors,
   chiral involution, and Klein-bottle glide reflection on one shared carrier.
2. **Witt-Split Stabilizer Conservation (`W = W_c ⊕ W_w`)**:
   Defines the quadratic CAR spinor lift `spinorLift : Matrix (Fin 5) (Fin 5) ℂ →ₗ⁅ℂ⁆ M32C`,
   restricts to `O55WittLeviAndCompactSubalgebras.su3_su2_u1_in_su5Hom`, and proves that every
   generator of `su(3)_c ⊕ su(2)_L ⊕ u(1)_Y` commutes with `N_c = n₀ + n₁ + n₂`, `N_w = n₃ + n₄`,
   all six sector projectors (`sector00..sector22`), `pPlus`, and `hyperOp`.
3. **`16_+` Charge & Casimir Selection**:
   Proves that on `im(pPlus)` (dimension `16`), `H_int` selects `Y ∈ {0, -2/3, 1/6, 1, -1/2, 1/3}`,
   electric charges `Q_em = T_3 + Y` matching `ColorIsospinCharge` / `furey_charge_packet`, color
   Casimir `C_2(su(3)_c) ∈ {0, 4/3}`, and exact 5-anomaly cancellation.
4. **Split `Der(O') = g_{2(2)}` Norm Orbits `N(x) ∈ {+1, -1, 0}`**:
   Proves the orbit stabilizer selection trichotomy (`su(2,1)` dim 8, `sl(3,ℝ)` dim 8 para-Kähler
   stabilizer, and 9D parabolic ray stabilizer `p_1` of codimension 5).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Synthesis.StabilizerInternalOrbitSelection

open scoped Matrix BigOperators
open Matrix

/-! ## 1. Common `32D` Complex Spinor Carrier `M32C` and Algebra Embeddings -/

/-- Canonical 5-qubit spinor index matching `Clifford55Split32PureSpinor.M32Q`. -/
abbrev Idx32 : Type := Fin 2 × (Fin 2 × (Fin 2 × (Fin 2 × Fin 2)))

/-- Common `32 × 32` complex spinor operator carrier. -/
abbrev M32C : Type := Matrix Idx32 Idx32 ℂ

/-- Complex `2 × 2` matrix carrier. -/
abbrev M2C : Type := Matrix (Fin 2) (Fin 2) ℂ

/-- Real `32 × 32` matrix carrier on `Idx32`. -/
abbrev M32R : Type := Matrix Idx32 Idx32 ℝ

/-- `ℚ`-algebra embedding of `Clifford55Split32PureSpinor.M32Q` into `M32C`. -/
def m32QToM32C :
    InfoGeometry.PureMath.Clifford55Split32PureSpinor.M32Q →ₐ[ℚ] M32C where
  toFun A := A.map (Rat.cast : ℚ → ℂ)
  map_one' := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  map_mul' A B := by
    ext i j
    simp [Matrix.mul_apply]
  map_zero' := by
    ext i j
    simp
  map_add' A B := by
    ext i j
    simp
  commutes' q := by
    ext i j
    by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij]

private lemma m32QToM32C_smul (q : ℚ)
    (A : InfoGeometry.PureMath.Clifford55Split32PureSpinor.M32Q) :
    m32QToM32C (q • A) = (q : ℂ) • m32QToM32C A := by
  ext i j
  simp [m32QToM32C, Rat.smul_def]

/-- Ring embedding of `Pin55KleinGlideExplicit.M32Z` into `M32C`. -/
def m32ZToM32C :
    InfoGeometry.Clifford.Pin55KleinGlideExplicit.M32Z →+* M32C :=
  (Int.castRingHom ℂ).mapMatrix

/-- Bit-flip involution `0 ↔ 1` on `Fin 2` aligning `wittCreationBase` with `e21`. -/
def flipFin2 : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

@[simp]
lemma flipFin2_zero : flipFin2 0 = 1 := rfl

@[simp]
lemma flipFin2_one : flipFin2 1 = 0 := rfl

@[simp]
lemma flipFin2_symm : flipFin2.symm = flipFin2 := rfl

private lemma flipFin2_involutive (b : Fin 2) : flipFin2 (flipFin2 b) = b := by
  fin_cases b <;> rfl

/-- Canonical index equivalence `Cl55WittCAR.Idx 5 ≃ Idx32` with site-wise bit flip so that
    `Cl55WittCAR.creation` / `annihilation` / `globalChirality` embed identically onto
    `Clifford55Split32PureSpinor`'s `aDag` / `aAnn` / `gammaVol`. -/
def idx5EquivProd32 : InfoGeometry.Clifford.TowerMatrix.Idx 5 ≃ Idx32 where
  toFun idx :=
    (flipFin2 idx.1.1.1.1.2,
      (flipFin2 idx.1.1.1.2,
        (flipFin2 idx.1.1.2,
          (flipFin2 idx.1.2, flipFin2 idx.2))))
  invFun p :=
    (((((default, flipFin2 p.1), flipFin2 p.2.1), flipFin2 p.2.2.1),
      flipFin2 p.2.2.2.1), flipFin2 p.2.2.2.2)
  left_inv idx := by
    rcases idx with ⟨⟨⟨⟨⟨u, b0⟩, b1⟩, b2⟩, b3⟩, b4⟩
    have hu : u = default := Subsingleton.elim u default
    dsimp only
    rw [hu]
    simp [flipFin2_involutive]
    exact congrArg (fun x => (((((x, b0), b1), b2), b3), b4)) (Subsingleton.elim _ _)
  right_inv p := by
    rcases p with ⟨b0, ⟨b1, ⟨b2, ⟨b3, b4⟩⟩⟩⟩
    simp [flipFin2_involutive]

/-- `ℝ`-algebra embedding of `M32R` into `M32C` via `Complex.ofReal`. -/
def m32RToM32C : M32R →ₐ[ℝ] M32C where
  toFun A := A.map Complex.ofReal
  map_one' := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  map_mul' A B := by
    ext i j
    simp [Matrix.mul_apply]
  map_zero' := by
    ext i j
    simp
  map_add' A B := by
    ext i j
    simp
  commutes' r := by
    ext i j
    by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij]

/-- Canonical `ℝ`-algebra embedding of `Cl55WittCAR.MatStage 5` into `M32C` via
    `idx5EquivProd32` and `.map Complex.ofReal`. -/
def matStage5ToM32C : InfoGeometry.Clifford.Cl11TensorTower.MatStage 5 →ₐ[ℝ] M32C :=
  m32RToM32C.comp (Matrix.reindexAlgEquiv ℝ ℝ idx5EquivProd32).toAlgHom

lemma matStage5ToM32C_injective : Function.Injective matStage5ToM32C := by
  intro A B h
  have h1 : (Matrix.reindexAlgEquiv ℝ ℝ idx5EquivProd32 A).map Complex.ofReal =
      (Matrix.reindexAlgEquiv ℝ ℝ idx5EquivProd32 B).map Complex.ofReal := h
  have h2 : Matrix.reindexAlgEquiv ℝ ℝ idx5EquivProd32 A =
      Matrix.reindexAlgEquiv ℝ ℝ idx5EquivProd32 B := by
    ext i j
    exact Complex.ofReal_injective (congrFun (congrFun h1 i) j)
  exact (Matrix.reindexAlgEquiv ℝ ℝ idx5EquivProd32).injective h2

lemma m32QToM32C_injective : Function.Injective m32QToM32C := by
  intro A B h
  ext i j
  exact Rat.cast_injective (congrFun (congrFun h i) j)

/-! ### Explicit Kronecker Alignment Between `MatStage 5`, `M32Q`, and `M32Z` -/

private def kron2C {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun (i, k) (j, l) => A i j * B k l

private def kron5C (A B C D E : M2C) : M32C :=
  kron2C A (kron2C B (kron2C C (kron2C D E)))

private lemma kron5C_apply (A0 A1 A2 A3 A4 : M2C)
    (i0 i1 i2 i3 i4 j0 j1 j2 j3 j4 : Fin 2) :
    kron5C A0 A1 A2 A3 A4 (i0, (i1, (i2, (i3, i4)))) (j0, (j1, (j2, (j3, j4)))) =
      A0 i0 j0 * A1 i1 j1 * A2 i2 j2 * A3 i3 j3 * A4 i4 j4 := by
  simp only [kron5C, kron2C, Matrix.of_apply, mul_assoc]

private def mat2QToC (A : InfoGeometry.PureMath.Clifford55Split32PureSpinor.M2Q) : M2C :=
  A.map (Rat.cast : ℚ → ℂ)

private def mat2ZToC (A : InfoGeometry.Clifford.Pin55KleinGlideExplicit.M2Z) : M2C :=
  A.map (Int.cast : ℤ → ℂ)

private def mat2RFlipToC (A : Matrix (Fin 2) (Fin 2) ℝ) : M2C :=
  (A.reindex flipFin2 flipFin2).map Complex.ofReal

private lemma m32QToM32C_kron5
    (A B C D E : InfoGeometry.PureMath.Clifford55Split32PureSpinor.M2Q) :
    m32QToM32C (InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5 A B C D E) =
      kron5C (mat2QToC A) (mat2QToC B) (mat2QToC C) (mat2QToC D) (mat2QToC E) := by
  ext ⟨i0, ⟨i1, ⟨i2, ⟨i3, i4⟩⟩⟩⟩ ⟨j0, ⟨j1, ⟨j2, ⟨j3, j4⟩⟩⟩⟩
  simp [m32QToM32C, InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5,
    InfoGeometry.PureMath.Clifford55Split32PureSpinor.kronProd, kron5C, kron2C, mat2QToC]

private lemma m32ZToM32C_kron5
    (A B C D E : InfoGeometry.Clifford.Pin55KleinGlideExplicit.M2Z) :
    m32ZToM32C (InfoGeometry.Clifford.Pin55KleinGlideExplicit.kron5 A B C D E) =
      kron5C (mat2ZToC A) (mat2ZToC B) (mat2ZToC C) (mat2ZToC D) (mat2ZToC E) := by
  ext ⟨i0, ⟨i1, ⟨i2, ⟨i3, i4⟩⟩⟩⟩ ⟨j0, ⟨j1, ⟨j2, ⟨j3, j4⟩⟩⟩⟩
  simp [m32ZToM32C, InfoGeometry.Clifford.Pin55KleinGlideExplicit.kron5,
    InfoGeometry.Clifford.Pin55KleinGlideExplicit.kronProd, kron5C, kron2C, mat2ZToC]

private lemma matStage5ToM32C_tower
    (A0 A1 A2 A3 A4 : Matrix (Fin 2) (Fin 2) ℝ) :
    matStage5ToM32C
      (Matrix.kroneckerMap (· * ·)
        (Matrix.kroneckerMap (· * ·)
          (Matrix.kroneckerMap (· * ·)
            (Matrix.kroneckerMap (· * ·)
              (Matrix.kroneckerMap (· * ·)
                (1 : InfoGeometry.Clifford.Cl11TensorTower.MatStage 0) A0)
              A1) A2) A3) A4) =
      kron5C (mat2RFlipToC A0) (mat2RFlipToC A1) (mat2RFlipToC A2)
        (mat2RFlipToC A3) (mat2RFlipToC A4) := by
  ext ⟨i0, ⟨i1, ⟨i2, ⟨i3, i4⟩⟩⟩⟩ ⟨j0, ⟨j1, ⟨j2, ⟨j3, j4⟩⟩⟩⟩
  have h00 : (1 : InfoGeometry.Clifford.Cl11TensorTower.MatStage 0) default default = 1 := rfl
  have hsymm : ∀ p : Idx32,
      idx5EquivProd32.symm p =
      (((((default, flipFin2 p.1), flipFin2 p.2.1), flipFin2 p.2.2.1),
        flipFin2 p.2.2.2.1), flipFin2 p.2.2.2.2) := fun _ => rfl
  change Complex.ofReal
    ((((((1 : InfoGeometry.Clifford.Cl11TensorTower.MatStage 0).kroneckerMap (· * ·) A0).kroneckerMap
      (· * ·) A1).kroneckerMap (· * ·) A2).kroneckerMap (· * ·) A3).kroneckerMap (· * ·) A4
      (idx5EquivProd32.symm (i0, i1, i2, i3, i4))
      (idx5EquivProd32.symm (j0, j1, j2, j3, j4))) =
    kron5C (mat2RFlipToC A0) (mat2RFlipToC A1) (mat2RFlipToC A2)
      (mat2RFlipToC A3) (mat2RFlipToC A4) (i0, i1, i2, i3, i4) (j0, j1, j2, j3, j4)
  rw [hsymm, hsymm]
  simp only [Matrix.kroneckerMap_apply, h00, one_mul, Complex.ofReal_mul, kron5C_apply,
    mat2RFlipToC, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    flipFin2_symm, mul_assoc]

private lemma flip_one_eq :
    mat2RFlipToC (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      mat2QToC InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat2RFlipToC, mat2QToC,
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2]

private lemma flip_chiral_eq :
    mat2RFlipToC InfoGeometry.Clifford.Cl11TensorTower.gamma_chiral_base =
      mat2QToC InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mat2RFlipToC, mat2QToC,
      InfoGeometry.Clifford.Cl11TensorTower.gamma_chiral_base,
      InfoGeometry.Clifford.Cl11TensorTower.gamma_0_base,
      InfoGeometry.Clifford.Cl11TensorTower.gamma_1_base,
      InfoGeometry.Clifford.Cl11Matrix.J1,
      InfoGeometry.Clifford.Cl11Matrix.Eminus,
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2,
      Matrix.mul_apply, Fin.sum_univ_two]

private lemma flip_creation_eq :
    mat2RFlipToC InfoGeometry.Clifford.Cl11TensorTower.wittCreationBase =
      mat2QToC InfoGeometry.PureMath.Clifford55Split32PureSpinor.e21 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mat2RFlipToC, mat2QToC,
      InfoGeometry.Clifford.Cl11TensorTower.wittCreationBase,
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.e21]

private lemma flip_annihilation_eq :
    mat2RFlipToC InfoGeometry.Clifford.Cl11TensorTower.wittAnnihilationBase =
      mat2QToC InfoGeometry.PureMath.Clifford55Split32PureSpinor.e12 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mat2RFlipToC, mat2QToC,
      InfoGeometry.Clifford.Cl11TensorTower.wittAnnihilationBase,
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.e12]

/-! ### Lifted Operators in `M32C` -/

/-- Complexified Witt creation operator `a_i^\dagger` on `M32C`. -/
def aDagC (i : Fin 5) : M32C :=
  matStage5ToM32C (InfoGeometry.Canonical.Cl55WittCAR.creation i)

/-- Complexified Witt annihilation operator `a_i` on `M32C`. -/
def aAnnC (i : Fin 5) : M32C :=
  matStage5ToM32C (InfoGeometry.Canonical.Cl55WittCAR.annihilation i)

/-- Complexified number operator `n_i = a_i^\dagger a_i` on `M32C`. -/
def numC (i : Fin 5) : M32C := aDagC i * aAnnC i

/-- Lifted positive-chirality projector `pPlus` on `M32C`. -/
def pPlusC : M32C :=
  m32QToM32C InfoGeometry.PureMath.Clifford55Split32PureSpinor.pPlus

/-- Lifted negative-chirality projector `pMinus` on `M32C`. -/
def pMinusC : M32C :=
  m32QToM32C InfoGeometry.PureMath.Clifford55Split32PureSpinor.pMinus

/-- Lifted chirality involution `gammaVol` on `M32C`. -/
def gammaVolC : M32C :=
  m32QToM32C InfoGeometry.PureMath.Clifford55Split32PureSpinor.gammaVol

/-- Lifted six even-chirality sector projectors on `M32C`. -/
def sector00C : M32C :=
  m32QToM32C InfoGeometry.PureMath.Clifford55Split32PureSpinor.sector00
def sector20C : M32C :=
  m32QToM32C InfoGeometry.PureMath.Clifford55Split32PureSpinor.sector20
def sector11C : M32C :=
  m32QToM32C InfoGeometry.PureMath.Clifford55Split32PureSpinor.sector11
def sector02C : M32C :=
  m32QToM32C InfoGeometry.PureMath.Clifford55Split32PureSpinor.sector02
def sector31C : M32C :=
  m32QToM32C InfoGeometry.PureMath.Clifford55Split32PureSpinor.sector31
def sector22C : M32C :=
  m32QToM32C InfoGeometry.PureMath.Clifford55Split32PureSpinor.sector22

/-- Lifted weak hypercharge operator `Y` on `M32C`. -/
def hyperOpC : M32C :=
  m32QToM32C InfoGeometry.PureMath.Clifford55Split32PureSpinor.hyperOp

/-- Lifted Klein-bottle glide reflection `glide5` from `Pin55KleinGlideExplicit`. -/
def glide5C : M32C :=
  m32ZToM32C InfoGeometry.Clifford.Pin55KleinGlideExplicit.glide5

/-- Lifted inverse Klein-bottle glide reflection `glide5Inv`. -/
def glide5InvC : M32C :=
  m32ZToM32C InfoGeometry.Clifford.Pin55KleinGlideExplicit.glide5Inv

/-- Exact five-mode CAR relations for `(aDagC, aAnnC)` on `M32C`. -/
theorem aDagC_aAnnC_car (i j : Fin 5) :
    aDagC i * aDagC j + aDagC j * aDagC i = 0 ∧
    aAnnC i * aAnnC j + aAnnC j * aAnnC i = 0 ∧
    aDagC i * aAnnC j + aAnnC j * aDagC i = if i = j then (1 : M32C) else 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := InfoGeometry.Canonical.Cl55WittLieRouting.creation_anticomm i j
    have hm := congrArg matStage5ToM32C h
    simpa [aDagC, map_add, map_mul, map_zero] using hm
  · have h := InfoGeometry.Canonical.Cl55WittLieRouting.annihilation_anticomm i j
    have hm := congrArg matStage5ToM32C h
    simpa [aAnnC, map_add, map_mul, map_zero] using hm
  · have h := InfoGeometry.Physics.Cl55SpinorCartanFock.ef_car i j
    have hm := congrArg matStage5ToM32C h
    by_cases hij : i = j
    · subst hij
      simpa [aDagC, aAnnC, InfoGeometry.Physics.Cl55SpinorCartanFock.e,
        InfoGeometry.Physics.Cl55SpinorCartanFock.f, map_add, map_mul, map_one] using hm
    · simpa [aDagC, aAnnC, InfoGeometry.Physics.Cl55SpinorCartanFock.e,
        InfoGeometry.Physics.Cl55SpinorCartanFock.f, hij, map_add, map_mul, map_zero] using hm

private lemma aDagC_eq_kron5 (k : Fin 5) :
    aDagC k = match k with
      | 0 => m32QToM32C InfoGeometry.PureMath.Clifford55Split32PureSpinor.aDag0
      | 1 => m32QToM32C InfoGeometry.PureMath.Clifford55Split32PureSpinor.aDag1
      | 2 => m32QToM32C (InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.e21
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2)
      | 3 => m32QToM32C (InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.e21
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2)
      | 4 => m32QToM32C (InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.e21) := by
  fin_cases k <;>
    dsimp [aDagC, InfoGeometry.Canonical.Cl55WittCAR.creation,
      InfoGeometry.Clifford.Cl11TensorTower.jwCreation,
      InfoGeometry.Clifford.Cl11TensorTower.jwStringWithBase,
      InfoGeometry.Clifford.Cl11TensorTower.globalChirality,
      InfoGeometry.Clifford.TowerMatrix.kronPow] <;>
    rw [matStage5ToM32C_tower] <;>
    (try rw [flip_chiral_eq]) <;>
    rw [flip_creation_eq] <;>
    (try rw [flip_one_eq]) <;>
    rw [← m32QToM32C_kron5] <;>
    rfl

private lemma aAnnC_eq_kron5 (k : Fin 5) :
    aAnnC k = match k with
      | 0 => m32QToM32C InfoGeometry.PureMath.Clifford55Split32PureSpinor.aAnn0
      | 1 => m32QToM32C InfoGeometry.PureMath.Clifford55Split32PureSpinor.aAnn1
      | 2 => m32QToM32C (InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.e12
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2)
      | 3 => m32QToM32C (InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.e12
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2)
      | 4 => m32QToM32C (InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.e12) := by
  fin_cases k <;>
    dsimp [aAnnC, InfoGeometry.Canonical.Cl55WittCAR.annihilation,
      InfoGeometry.Clifford.Cl11TensorTower.jwAnnihilation,
      InfoGeometry.Clifford.Cl11TensorTower.jwStringWithBase,
      InfoGeometry.Clifford.Cl11TensorTower.globalChirality,
      InfoGeometry.Clifford.TowerMatrix.kronPow] <;>
    rw [matStage5ToM32C_tower] <;>
    (try rw [flip_chiral_eq]) <;>
    rw [flip_annihilation_eq] <;>
    (try rw [flip_one_eq]) <;>
    rw [← m32QToM32C_kron5] <;>
    rfl

/-- Every `aDagC` and `aAnnC` for active modes `(0, 1)` matches `Clifford55Split32PureSpinor`,
    every `numC k` matches `num0..num4`, and `gammaChiral` / `PPlus` match `gammaVol` / `pPlus`. -/
theorem matStage5_matches_split32_on_M32C :
    aDagC 0 = m32QToM32C InfoGeometry.PureMath.Clifford55Split32PureSpinor.aDag0 ∧
    aAnnC 0 = m32QToM32C InfoGeometry.PureMath.Clifford55Split32PureSpinor.aAnn0 ∧
    aDagC 1 = m32QToM32C InfoGeometry.PureMath.Clifford55Split32PureSpinor.aDag1 ∧
    aAnnC 1 = m32QToM32C InfoGeometry.PureMath.Clifford55Split32PureSpinor.aAnn1 ∧
    numC 0 = m32QToM32C InfoGeometry.PureMath.Clifford55Split32PureSpinor.num0 ∧
    numC 1 = m32QToM32C InfoGeometry.PureMath.Clifford55Split32PureSpinor.num1 ∧
    numC 2 = m32QToM32C InfoGeometry.PureMath.Clifford55Split32PureSpinor.num2 ∧
    numC 3 = m32QToM32C InfoGeometry.PureMath.Clifford55Split32PureSpinor.num3 ∧
    numC 4 = m32QToM32C InfoGeometry.PureMath.Clifford55Split32PureSpinor.num4 ∧
    matStage5ToM32C InfoGeometry.Physics.Cl55SpinorCartanFock.gammaChiral = gammaVolC ∧
    matStage5ToM32C InfoGeometry.Physics.Cl55SpinorCartanFock.PPlus = pPlusC := by
  have hmul :
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.e21 *
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.e12 =
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.e22 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [InfoGeometry.PureMath.Clifford55Split32PureSpinor.e21,
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.e12,
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.e22,
        Matrix.mul_apply, Fin.sum_univ_two]
  have hI :
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2 *
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2 =
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2,
        Matrix.mul_apply, Fin.sum_univ_two]
  have hZ :
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2 *
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2 =
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2,
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2,
        Matrix.mul_apply, Fin.sum_univ_two]
  have hGamma :
      matStage5ToM32C InfoGeometry.Physics.Cl55SpinorCartanFock.gammaChiral = gammaVolC := by
    dsimp [InfoGeometry.Physics.Cl55SpinorCartanFock.gammaChiral,
      InfoGeometry.Clifford.Cl11TensorTower.globalChirality,
      InfoGeometry.Clifford.TowerMatrix.kronPow, gammaVolC]
    rw [matStage5ToM32C_tower, flip_chiral_eq, ← m32QToM32C_kron5]
    rfl
  have hPPlus :
      matStage5ToM32C InfoGeometry.Physics.Cl55SpinorCartanFock.PPlus = pPlusC := by
    dsimp [InfoGeometry.Physics.Cl55SpinorCartanFock.PPlus, pPlusC,
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.pPlus]
    rw [map_smul, map_add, map_one, hGamma]
    have hq :
        m32QToM32C
          ((1 / 2 : ℚ) • ((1 : InfoGeometry.PureMath.Clifford55Split32PureSpinor.M32Q) +
            InfoGeometry.PureMath.Clifford55Split32PureSpinor.gammaVol)) =
        (1 / 2 : ℝ) • ((1 : M32C) + gammaVolC) := by
      rw [m32QToM32C_smul, map_add, map_one]
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      rfl
    exact hq.symm
  refine ⟨aDagC_eq_kron5 0, aAnnC_eq_kron5 0, aDagC_eq_kron5 1, aAnnC_eq_kron5 1,
    ?_, ?_, ?_, ?_, ?_, hGamma, hPPlus⟩
  · rw [numC, aDagC_eq_kron5 0, aAnnC_eq_kron5 0, ← map_mul]
    congr 1
    dsimp [InfoGeometry.PureMath.Clifford55Split32PureSpinor.aDag0,
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.aAnn0]
    rw [InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5_mul, hmul, hI]; rfl
  · rw [numC, aDagC_eq_kron5 1, aAnnC_eq_kron5 1, ← map_mul]
    congr 1
    dsimp [InfoGeometry.PureMath.Clifford55Split32PureSpinor.aDag1,
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.aAnn1]
    rw [InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5_mul, hZ, hmul, hI]; rfl
  · rw [numC, aDagC_eq_kron5 2, aAnnC_eq_kron5 2, ← map_mul]
    congr 1
    rw [InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5_mul, hZ, hmul, hI]; rfl
  · rw [numC, aDagC_eq_kron5 3, aAnnC_eq_kron5 3, ← map_mul]
    congr 1
    rw [InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5_mul, hZ, hmul, hI]; rfl
  · rw [numC, aDagC_eq_kron5 4, aAnnC_eq_kron5 4, ← map_mul]
    congr 1
    rw [InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5_mul, hZ, hmul]; rfl

/-- `Pin55KleinGlideExplicit.Γ11` and `glide5` embed onto `gammaVolC` and swap `pPlusC ↔ pMinusC`. -/
theorem pin55_glide_swaps_chirality_in_M32C :
    m32ZToM32C InfoGeometry.Clifford.Pin55KleinGlideExplicit.Γ11 = gammaVolC ∧
    gammaVolC * glide5C = -(glide5C * gammaVolC) ∧
    glide5C * glide5InvC = (25 : ℂ) • (1 : M32C) ∧
    glide5C * pPlusC * glide5InvC = (25 : ℂ) • pMinusC := by
  have hG11 :
      m32ZToM32C InfoGeometry.Clifford.Pin55KleinGlideExplicit.Γ11 = gammaVolC := by
    dsimp [InfoGeometry.Clifford.Pin55KleinGlideExplicit.Γ11,
      InfoGeometry.Clifford.Pin55KleinGlideExplicit.γ0,
      InfoGeometry.Clifford.Pin55KleinGlideExplicit.γ1,
      InfoGeometry.Clifford.Pin55KleinGlideExplicit.γ2,
      InfoGeometry.Clifford.Pin55KleinGlideExplicit.γ3,
      InfoGeometry.Clifford.Pin55KleinGlideExplicit.γ4,
      InfoGeometry.Clifford.Pin55KleinGlideExplicit.γ5,
      InfoGeometry.Clifford.Pin55KleinGlideExplicit.γ6,
      InfoGeometry.Clifford.Pin55KleinGlideExplicit.γ7,
      InfoGeometry.Clifford.Pin55KleinGlideExplicit.γ8,
      InfoGeometry.Clifford.Pin55KleinGlideExplicit.γ9]
    simp only [InfoGeometry.Clifford.Pin55KleinGlideExplicit.kron5_mul]
    have hprod :
        m32ZToM32C (InfoGeometry.Clifford.Pin55KleinGlideExplicit.kron5
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2
          (-InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2)
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2
          (-InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2)
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2) = gammaVolC := by
      rw [InfoGeometry.Clifford.Pin55KleinGlideExplicit.kron5_neg_second,
        InfoGeometry.Clifford.Pin55KleinGlideExplicit.kron5_neg_fourth, neg_neg,
        m32ZToM32C_kron5]
      have hz : mat2ZToC InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 =
          mat2QToC InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [mat2ZToC, mat2QToC,
            InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2,
            InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2]
      rw [hz, ← m32QToM32C_kron5]
      rfl
    have hI : InfoGeometry.Clifford.Pin55KleinGlideExplicit.matI2 = 1 := by decide
    have hZZ : InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 *
        InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 = 1 := by decide
    have hXJ : InfoGeometry.Clifford.Pin55KleinGlideExplicit.matX2 *
        InfoGeometry.Clifford.Pin55KleinGlideExplicit.matJ2 =
        InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 := by decide
    have hXZJZ : InfoGeometry.Clifford.Pin55KleinGlideExplicit.matX2 *
        (InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 *
          (InfoGeometry.Clifford.Pin55KleinGlideExplicit.matJ2 *
            InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2)) =
        -InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 := by decide
    have h_eq :
        InfoGeometry.Clifford.Pin55KleinGlideExplicit.matX2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matJ2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 =
        InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 ∧
        InfoGeometry.Clifford.Pin55KleinGlideExplicit.matI2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matX2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matI2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matJ2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 =
        -InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 ∧
        InfoGeometry.Clifford.Pin55KleinGlideExplicit.matI2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matI2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matX2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matI2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matI2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matJ2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 =
        InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 ∧
        InfoGeometry.Clifford.Pin55KleinGlideExplicit.matI2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matI2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matI2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matX2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matI2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matI2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matI2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matJ2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 =
        -InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 ∧
        InfoGeometry.Clifford.Pin55KleinGlideExplicit.matI2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matI2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matI2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matI2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matX2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matI2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matI2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matI2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matI2 *
          InfoGeometry.Clifford.Pin55KleinGlideExplicit.matJ2 =
        InfoGeometry.Clifford.Pin55KleinGlideExplicit.matZ2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [hI, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, hZZ, hXJ, hXZJZ]
    rw [h_eq.1, h_eq.2.1, h_eq.2.2.1, h_eq.2.2.2.1, h_eq.2.2.2.2]
    exact hprod
  have hpin := InfoGeometry.Clifford.Pin55KleinGlideExplicit.pin55_klein_glide_reflection_explicit
  have hGgl : gammaVolC * glide5C = -(glide5C * gammaVolC) := by
    have hm := congrArg m32ZToM32C hpin.2.2.2.1
    rw [map_mul, map_neg, map_mul, hG11] at hm
    exact hm
  have hgl25 : glide5C * glide5InvC = (25 : ℂ) • (1 : M32C) := by
    have hm := congrArg m32ZToM32C hpin.2.2.2.2.2.1
    rw [map_mul, map_nsmul, map_one, ← Nat.cast_smul_eq_nsmul ℂ 25] at hm
    simpa [glide5C, glide5InvC] using hm
  have hswap : glide5C * pPlusC * glide5InvC = (25 : ℂ) • pMinusC := by
    have hhalf : ((1 / 2 : ℚ) : ℂ) = (1 / 2 : ℂ) := by norm_num
    have hp_eq : pPlusC = (1 / 2 : ℂ) • ((1 : M32C) + gammaVolC) := by
      dsimp [pPlusC, InfoGeometry.PureMath.Clifford55Split32PureSpinor.pPlus]
      rw [m32QToM32C_smul, hhalf, map_add, map_one]
      rfl
    have hm_eq : pMinusC = (1 / 2 : ℂ) • ((1 : M32C) - gammaVolC) := by
      dsimp [pMinusC, InfoGeometry.PureMath.Clifford55Split32PureSpinor.pMinus]
      rw [m32QToM32C_smul, hhalf, map_sub, map_one]
      rfl
    rw [hp_eq, hm_eq]
    have hGgl' : glide5C * gammaVolC = -(gammaVolC * glide5C) := by
      rw [hGgl, neg_neg]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hGgl', Matrix.neg_mul, Matrix.mul_assoc, hgl25]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.mul_smul, Matrix.mul_one, smul_eq_mul]
    ring
  exact ⟨hG11, hGgl, hgl25, hswap⟩

/-! ## 2. Quadratic CAR Spinor Lift & Witt-Split Stabilizer Conservation (`W = W_c ⊕ W_w`) -/

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private def carUnitC (i j : Fin 5) : M32C := aDagC i * aAnnC j

/-- Quadratic CAR spinor lift `ρ(X) = ∑ i j, X i j • (aDagC i * aAnnC j)` from `gl(5, ℂ)`
    into `M32C`. -/
def spinorLift (X : Matrix (Fin 5) (Fin 5) ℂ) : M32C :=
  ∑ i : Fin 5, ∑ j : Fin 5, X i j • carUnitC i j

private lemma comm_sub_central {R : Type*} [Ring R] (a b c d : R)
    (hc : ∀ x, c * x = x * c) (hd : ∀ x, d * x = x * d) :
    (a - c) * (b - d) - (b - d) * (a - c) = a * b - b * a := by
  have h1 : (a - c) * (b - d) = a * b - a * d - c * b + c * d := by noncomm_ring
  have h2 : (b - d) * (a - c) = b * a - b * c - d * a + d * c := by noncomm_ring
  rw [h1, h2, hc b, hd a, hc d]
  abel

private lemma sub_cancel_right_ring {R : Type*} [Ring R] (a b c : R) :
    (a - c) - (b - c) = a - b := by
  abel

private lemma car_bilin_lhs_aux (u v : M32C) (p q : Prop) [Decidable p] [Decidable q] :
    (u - (if p then (1 / 2 : ℂ) • (1 : M32C) else 0)) *
      (v - (if q then (1 / 2 : ℂ) • (1 : M32C) else 0)) -
    (v - (if q then (1 / 2 : ℂ) • (1 : M32C) else 0)) *
      (u - (if p then (1 / 2 : ℂ) • (1 : M32C) else 0)) =
    u * v - v * u := by
  have hc : ∀ (r : Prop) [Decidable r] (x : M32C),
      (if r then (1 / 2 : ℂ) • (1 : M32C) else 0) * x =
      x * (if r then (1 / 2 : ℂ) • (1 : M32C) else 0) := by
    intro r _ x
    by_cases hr : r
    · simp only [hr, ↓reduceIte, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    · simp only [hr, ↓reduceIte, zero_mul, mul_zero]
  exact comm_sub_central u v _ _ (hc p) (hc q)

private lemma car_bilin_bracket (i j k l : Fin 5) :
    carUnitC i j * carUnitC k l - carUnitC k l * carUnitC i j =
    (if j = k then carUnitC i l else 0) - (if l = i then carUnitC k j else 0) := by
  have h1 := InfoGeometry.Canonical.Cl55WittLieRouting.E_bracket i j k l
  have h1' := congrArg matStage5ToM32C h1
  dsimp [InfoGeometry.Canonical.Cl55WittLieRouting.bracket,
    InfoGeometry.Canonical.Cl55WittLieRouting.E] at h1'
  simp only [map_sub, map_mul] at h1'
  have h_e : ∀ a b : Fin 5,
      matStage5ToM32C (InfoGeometry.Canonical.Cl55WittCAR.creation a) *
          matStage5ToM32C (InfoGeometry.Canonical.Cl55WittCAR.annihilation b) -
        matStage5ToM32C
          (if a = b then (1 / 2 : ℝ) • (1 : InfoGeometry.Clifford.Cl11TensorTower.MatStage 5)
            else 0) =
      carUnitC a b - (if a = b then (1 / 2 : ℂ) • (1 : M32C) else 0) := by
    intro a b
    have h2 :
        matStage5ToM32C
            (if a = b then (1 / 2 : ℝ) • (1 : InfoGeometry.Clifford.Cl11TensorTower.MatStage 5)
              else 0) =
        if a = b then (1 / 2 : ℂ) • (1 : M32C) else 0 := by
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte, map_smul, map_one]
        ext u v
        simp [Complex.real_smul]
      · simp only [hab, ↓reduceIte, map_zero]
    rw [h2]
    rfl
  have h_if1 :
      matStage5ToM32C
          (if j = k then
            InfoGeometry.Canonical.Cl55WittCAR.creation i *
              InfoGeometry.Canonical.Cl55WittCAR.annihilation l -
              (if i = l then (1 / 2 : ℝ) • (1 : InfoGeometry.Clifford.Cl11TensorTower.MatStage 5)
                else 0)
          else 0) =
      if j = k then carUnitC i l - (if i = l then (1 / 2 : ℂ) • (1 : M32C) else 0) else 0 := by
    by_cases hjk : j = k
    · simp only [hjk, ↓reduceIte, map_sub, map_mul]
      exact h_e i l
    · simp only [hjk, ↓reduceIte, map_zero]
  have h_if2 :
      matStage5ToM32C
          (if i = l then
            InfoGeometry.Canonical.Cl55WittCAR.creation k *
              InfoGeometry.Canonical.Cl55WittCAR.annihilation j -
              (if k = j then (1 / 2 : ℝ) • (1 : InfoGeometry.Clifford.Cl11TensorTower.MatStage 5)
                else 0)
          else 0) =
      if l = i then carUnitC k j - (if k = j then (1 / 2 : ℂ) • (1 : M32C) else 0) else 0 := by
    by_cases hli : l = i
    · subst hli
      simp only [↓reduceIte, map_sub, map_mul]
      exact h_e k j
    · have hil : i ≠ l := Ne.symm hli
      simp only [hli, hil, ↓reduceIte, map_zero]
  rw [h_e i j, h_e k l, h_if1, h_if2] at h1'
  have h_lhs :
      (carUnitC i j - (if i = j then (1 / 2 : ℂ) • (1 : M32C) else 0)) *
        (carUnitC k l - (if k = l then (1 / 2 : ℂ) • (1 : M32C) else 0)) -
      (carUnitC k l - (if k = l then (1 / 2 : ℂ) • (1 : M32C) else 0)) *
        (carUnitC i j - (if i = j then (1 / 2 : ℂ) • (1 : M32C) else 0)) =
      carUnitC i j * carUnitC k l - carUnitC k l * carUnitC i j :=
    car_bilin_lhs_aux (carUnitC i j) (carUnitC k l) (i = j) (k = l)
  have h_rhs :
      (if j = k then carUnitC i l - (if i = l then (1 / 2 : ℂ) • (1 : M32C) else 0) else 0) -
        (if l = i then carUnitC k j - (if k = j then (1 / 2 : ℂ) • (1 : M32C) else 0) else 0) =
      (if j = k then carUnitC i l else 0) - (if l = i then carUnitC k j else 0) := by
    by_cases hjk : j = k <;> by_cases hli : l = i
    · subst hjk hli
      simp only [↓reduceIte]
      exact sub_cancel_right_ring (carUnitC l l) (carUnitC j j) _
    · have hil : i ≠ l := Ne.symm hli
      simp only [hjk, hli, hil, ↓reduceIte, sub_zero]
    · have hkj : k ≠ j := Ne.symm hjk
      simp only [hjk, hli, hkj, ↓reduceIte, sub_zero]
    · simp only [hjk, hli, ↓reduceIte]
  rw [h_lhs, h_rhs] at h1'
  exact h1'

/-- Lie algebra homomorphism `gl(5, ℂ) →ₗ⁅ℂ⁆ M32C` given by `spinorLift`. -/
def spinorLiftLieHom : Matrix (Fin 5) (Fin 5) ℂ →ₗ⁅ℂ⁆ M32C where
  toFun := spinorLift
  map_add' X Y := by
    simp only [spinorLift, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [spinorLift, Matrix.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum,
      RingHom.id_apply]
  map_lie' {X Y} := by
    change spinorLift (X * Y - Y * X) = spinorLift X * spinorLift Y - spinorLift Y * spinorLift X
    dsimp [spinorLift]
    rw [Finset.sum_mul, Finset.sum_mul]
    have hprod1 :
        (∑ i : Fin 5, (∑ j : Fin 5, X i j • carUnitC i j) *
            ∑ k : Fin 5, ∑ l : Fin 5, Y k l • carUnitC k l) =
        ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
          (X i j * Y k l) • (carUnitC i j * carUnitC k l) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hprod2 :
        (∑ k : Fin 5, (∑ l : Fin 5, Y k l • carUnitC k l) *
            ∑ i : Fin 5, ∑ j : Fin 5, X i j • carUnitC i j) =
        ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
          (X i j * Y k l) • (carUnitC k l * carUnitC i j) := by
      have h0 :
          (∑ k : Fin 5, (∑ l : Fin 5, Y k l • carUnitC k l) *
              ∑ i : Fin 5, ∑ j : Fin 5, X i j • carUnitC i j) =
          ∑ k : Fin 5, ∑ l : Fin 5, ∑ i : Fin 5, ∑ j : Fin 5,
            (X i j * Y k l) • (carUnitC k l * carUnitC i j) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (Y k l) (X i j)]
      rw [h0]
      calc (∑ k : Fin 5, ∑ l : Fin 5, ∑ i : Fin 5, ∑ j : Fin 5,
              (X i j * Y k l) • (carUnitC k l * carUnitC i j))
          = ∑ k : Fin 5, ∑ i : Fin 5, ∑ l : Fin 5, ∑ j : Fin 5,
              (X i j * Y k l) • (carUnitC k l * carUnitC i j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, ∑ j : Fin 5,
              (X i j * Y k l) • (carUnitC k l * carUnitC i j) := Finset.sum_comm
        _ = ∑ i : Fin 5, ∑ k : Fin 5, ∑ j : Fin 5, ∑ l : Fin 5,
              (X i j * Y k l) • (carUnitC k l * carUnitC i j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
              (X i j * Y k l) • (carUnitC k l * carUnitC i j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hprod1, hprod2]
    have hdiff :
        (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
          (X i j * Y k l) • (carUnitC i j * carUnitC k l)) -
        (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
          (X i j * Y k l) • (carUnitC k l * carUnitC i j)) =
        ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
          (X i j * Y k l) • (carUnitC i j * carUnitC k l - carUnitC k l * carUnitC i j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← smul_sub]
    rw [hdiff]
    simp_rw [car_bilin_bracket, smul_sub, Finset.sum_sub_distrib]
    have hT1 :
        (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
          (X i j * Y k l) • (if j = k then carUnitC i l else 0)) =
        ∑ i : Fin 5, ∑ l : Fin 5, ((X * Y) i l) • carUnitC i l := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc (∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
              (X i j * Y k l) • (if j = k then carUnitC i l else 0))
          = ∑ j : Fin 5, ∑ l : Fin 5, ∑ k : Fin 5,
              (X i j * Y k l) • (if j = k then carUnitC i l else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ l : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
              (X i j * Y k l) • (if j = k then carUnitC i l else 0) := Finset.sum_comm
        _ = ∑ l : Fin 5, ((X * Y) i l) • carUnitC i l := by
            refine Finset.sum_congr rfl fun l _ => ?_
            simp only [Matrix.mul_apply, Finset.sum_smul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [Ne.symm hkj]
            · intro hj; exact absurd (Finset.mem_univ j) hj
    have hT2 :
        (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
          (X i j * Y k l) • (if l = i then carUnitC k j else 0)) =
        ∑ k : Fin 5, ∑ j : Fin 5, ((Y * X) k j) • carUnitC k j := by
      calc (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
              (X i j * Y k l) • (if l = i then carUnitC k j else 0))
          = ∑ i : Fin 5, ∑ k : Fin 5, ∑ j : Fin 5, ∑ l : Fin 5,
              (X i j * Y k l) • (if l = i then carUnitC k j else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : Fin 5, ∑ i : Fin 5, ∑ j : Fin 5, ∑ l : Fin 5,
              (X i j * Y k l) • (if l = i then carUnitC k j else 0) := Finset.sum_comm
        _ = ∑ k : Fin 5, ∑ j : Fin 5, ∑ i : Fin 5, ∑ l : Fin 5,
              (X i j * Y k l) • (if l = i then carUnitC k j else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : Fin 5, ∑ j : Fin 5, ((Y * X) k j) • carUnitC k j := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [Matrix.mul_apply, Finset.sum_smul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · simp [mul_comm]
            · intro l _ hli; simp [hli]
            · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hT1, hT2]
    simp only [sub_smul, Finset.sum_sub_distrib]

private def zeroIdx32 : Idx32 := (0, (0, (0, (0, 0))))

private def singleHotIdx32 : Fin 5 → Idx32
  | 0 => (1, (0, (0, (0, 0))))
  | 1 => (0, (1, (0, (0, 0))))
  | 2 => (0, (0, (1, (0, 0))))
  | 3 => (0, (0, (0, (1, 0))))
  | 4 => (0, (0, (0, (0, 1))))

private lemma m2_entries_col0 :
    (∀ r : Fin 2, mat2QToC InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2 r 0 =
      if r = 0 then 1 else 0) ∧
    (∀ r : Fin 2, mat2QToC InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2 r 0 =
      if r = 0 then 1 else 0) ∧
    (∀ r : Fin 2, mat2QToC InfoGeometry.PureMath.Clifford55Split32PureSpinor.e21 r 0 =
      if r = 1 then 1 else 0) ∧
    (∀ r : Fin 2, mat2QToC InfoGeometry.PureMath.Clifford55Split32PureSpinor.e12 r 0 = 0) ∧
    (∀ r : Fin 2, mat2QToC InfoGeometry.PureMath.Clifford55Split32PureSpinor.e12 r 1 =
      if r = 0 then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro r <;> fin_cases r <;>
    norm_num [mat2QToC,
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2,
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2,
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.e21,
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.e12]

private lemma mul5_ite_zero (r0 r1 r2 r3 r4 : Fin 2) :
    (if r0 = 0 then (1 : ℂ) else 0) * (if r1 = 0 then 1 else 0) *
      (if r2 = 0 then 1 else 0) * (if r3 = 0 then 1 else 0) * (if r4 = 0 then 1 else 0) =
    if (r0, (r1, (r2, (r3, r4)))) = zeroIdx32 then 1 else 0 := by
  dsimp [zeroIdx32]
  by_cases h0 : r0 = 0 <;> by_cases h1 : r1 = 0 <;> by_cases h2 : r2 = 0 <;>
    by_cases h3 : r3 = 0 <;> by_cases h4 : r4 = 0 <;>
    simp [h0, h1, h2, h3, h4]

private lemma aDagC_col_zeroIdx32 (a i : Fin 5) :
    aDagC a (singleHotIdx32 i) zeroIdx32 = if a = i then 1 else 0 := by
  rw [aDagC_eq_kron5 a]
  fin_cases a <;> fin_cases i <;>
    simp only [singleHotIdx32, zeroIdx32,
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.aDag0,
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.aDag1,
      m32QToM32C_kron5, kron5C_apply] <;>
    norm_num [mat2QToC,
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2,
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.matZ2,
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.e21]

private lemma aAnnC_col_singleHotIdx32 (b j : Fin 5) (r : Idx32) :
    aAnnC b r (singleHotIdx32 j) =
      if b = j ∧ r = zeroIdx32 then 1 else 0 := by
  rcases m2_entries_col0 with ⟨hI0, hZ0, _, hE0, hE1⟩
  rcases r with ⟨r0, ⟨r1, ⟨r2, ⟨r3, r4⟩⟩⟩⟩
  rw [aAnnC_eq_kron5 b]
  fin_cases b <;> fin_cases j <;>
    simp only [singleHotIdx32,
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.aAnn0,
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.aAnn1,
      m32QToM32C_kron5, kron5C_apply, hI0, hZ0, hE0, hE1, zero_mul, mul_zero] <;>
    (try rfl) <;>
    (rw [mul5_ite_zero]; simp [zeroIdx32])

private lemma spinorLift_entry_singleHot (X : Matrix (Fin 5) (Fin 5) ℂ) (i j : Fin 5) :
    spinorLift X (singleHotIdx32 i) (singleHotIdx32 j) = X i j := by
  dsimp [spinorLift, carUnitC]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  have hterm : ∀ a b : Fin 5,
      (∑ r : Idx32, aDagC a (singleHotIdx32 i) r * aAnnC b r (singleHotIdx32 j)) =
      if a = i ∧ b = j then 1 else 0 := fun a b => by
    have hr : ∀ r : Idx32,
        aDagC a (singleHotIdx32 i) r * aAnnC b r (singleHotIdx32 j) =
        if r = zeroIdx32 then (if b = j then aDagC a (singleHotIdx32 i) zeroIdx32 else 0)
        else 0 := fun r => by
      rw [aAnnC_col_singleHotIdx32]
      by_cases hbj : b = j <;> by_cases hr0 : r = zeroIdx32 <;> simp [hbj, hr0]
    simp_rw [hr, Finset.sum_ite_eq', Finset.mem_univ, ite_true, aDagC_col_zeroIdx32]
    by_cases hai : a = i <;> by_cases hbj : b = j <;> simp [hai, hbj]
  simp_rw [hterm]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ hai; simp [hai]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `spinorLift` is injective on `Matrix (Fin 5) (Fin 5) ℂ`. -/
theorem spinorLift_injective : Function.Injective spinorLift := by
  intro X Y hXY
  ext i j
  have h := congrFun (congrFun hXY (singleHotIdx32 i)) (singleHotIdx32 j)
  simpa [spinorLift_entry_singleHot] using h

private def spinorLiftRealLieHom : Matrix (Fin 5) (Fin 5) ℂ →ₗ⁅ℝ⁆ M32C where
  toFun := spinorLift
  map_add' := spinorLiftLieHom.map_add'
  map_smul' r X := spinorLiftLieHom.map_smul' (r : ℂ) X
  map_lie' := spinorLiftLieHom.map_lie'

/-- Standard Model internal symmetry algebra `su(3)_c × su(2)_L × u(1)_Y` acting faithfully
    on the `32D` spinor algebra `M32C` via `O55WittLeviAndCompactSubalgebras.su3_su2_u1_in_su5Hom`. -/
def smInternalSpinorRep :
    (InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.suLieSubalgebra 3 ×
      InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.suLieSubalgebra 2 × ℝ) →ₗ⁅ℝ⁆
    M32C :=
  spinorLiftRealLieHom.comp
    ((InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.suLieSubalgebra 5).incl.comp
      InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.su3_su2_u1_in_su5Hom)

theorem smInternalSpinorRep_injective : Function.Injective smInternalSpinorRep := by
  intro p q hpq
  apply InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.su3_su2_u1_in_su5Hom_injective
  apply Subtype.ext
  exact spinorLift_injective hpq

/-- Color-sector number operator `N_c = n₀ + n₁ + n₂` on `M32C`. -/
def wittColorNumberC : M32C := numC 0 + numC 1 + numC 2

/-- Weak-sector number operator `N_w = n₃ + n₄` on `M32C`. -/
def wittWeakNumberC : M32C := numC 3 + numC 4

/-- The `u(1)_Y` generator `(0, 0, 1)` of `su(3) × su(2) × u(1)` acts as `(-6i) • hyperOpC`. -/
theorem sm_hypercharge_spinor_lift_eq :
    smInternalSpinorRep (0, 0, 1) = (-(6 : ℂ) * Complex.I) • hyperOpC := by
  change spinorLift
      (InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.su3_su2_u1_in_su5Hom
        (0, 0, 1)).1 =
    (-(6 : ℂ) * Complex.I) • hyperOpC
  have hmat :
      (InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.su3_su2_u1_in_su5Hom
        (0, 0, 1)).1 =
      InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.smHyperchargeMat5C := by
    ext i j
    simp [InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.su3_su2_u1_in_su5Hom]
  rw [hmat]
  dsimp [spinorLift,
    InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.smHyperchargeMat5C]
  have hdiag : ∀ i : Fin 5,
      (∑ j : Fin 5,
        (Matrix.diagonal (fun k : Fin 5 =>
          if k.1 < 3 then (2 : ℂ) * Complex.I else (-3 : ℂ) * Complex.I)) i j •
          carUnitC i j) =
      (if i.1 < 3 then (2 : ℂ) * Complex.I else (-3 : ℂ) * Complex.I) • numC i := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [carUnitC, numC]
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [hdiag, Fin.sum_univ_five]
  have hm := matStage5_matches_split32_on_M32C
  have hn0 := hm.2.2.2.2.1
  have hn1 := hm.2.2.2.2.2.1
  have hn2 := hm.2.2.2.2.2.2.1
  have hn3 := hm.2.2.2.2.2.2.2.1
  have hn4 := hm.2.2.2.2.2.2.2.2.1
  have hhy :
      hyperOpC = (-(1 / 3 : ℂ)) • (numC 0 + numC 1 + numC 2) +
        (1 / 2 : ℂ) • (numC 3 + numC 4) := by
    dsimp [hyperOpC, InfoGeometry.PureMath.Clifford55Split32PureSpinor.hyperOp]
    rw [map_add, m32QToM32C_smul, m32QToM32C_smul, map_add, map_add, map_add,
      ← hn0, ← hn1, ← hn2, ← hn3, ← hn4]
    norm_num
  rw [hhy, smul_add, smul_smul, smul_smul]
  have hc1 : (-(6 : ℂ) * Complex.I) * -(1 / 3 : ℂ) = 2 * Complex.I := by ring
  have hc2 : (-(6 : ℂ) * Complex.I) * (1 / 2 : ℂ) = -3 * Complex.I := by ring
  rw [hc1, hc2]
  simp only [Fin.isValue, show (0 : Fin 5).1 < 3 by decide, show (1 : Fin 5).1 < 3 by decide,
    show (2 : Fin 5).1 < 3 by decide, show ¬(3 : Fin 5).1 < 3 by decide,
    show ¬(4 : Fin 5).1 < 3 by decide, ite_true, ite_false]
  rw [smul_add, smul_add, smul_add]
  abel

private lemma comm_of_sub_eq_zero {A B : M32C} (h : A * B - B * A = 0) : A * B = B * A :=
  sub_eq_zero.mp h

private lemma aDag_aAnn_comm_number_block (i j : Fin 5)
    (hblock : (i.1 < 3 ∧ j.1 < 3) ∨ (3 ≤ i.1 ∧ 3 ≤ j.1)) :
    carUnitC i j * wittColorNumberC = wittColorNumberC * carUnitC i j ∧
    carUnitC i j * wittWeakNumberC = wittWeakNumberC * carUnitC i j := by
  have hk : ∀ k : Fin 5,
      carUnitC i j * numC k - numC k * carUnitC i j =
      (if j = k then carUnitC i k else 0) - (if k = i then carUnitC k j else 0) :=
    fun k => car_bilin_bracket i j k k
  refine ⟨comm_of_sub_eq_zero ?_, comm_of_sub_eq_zero ?_⟩
  · dsimp [wittColorNumberC]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    have h012 :
        (carUnitC i j * numC 0 - numC 0 * carUnitC i j) +
        (carUnitC i j * numC 1 - numC 1 * carUnitC i j) +
        (carUnitC i j * numC 2 - numC 2 * carUnitC i j) =
        (carUnitC i j * numC 0 + carUnitC i j * numC 1 + carUnitC i j * numC 2) -
        (numC 0 * carUnitC i j + numC 1 * carUnitC i j + numC 2 * carUnitC i j) := by
      noncomm_ring
    rw [← h012, hk 0, hk 1, hk 2]
    rcases hblock with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hi (by dsimp at hi; omega)
        | exact absurd hj (by dsimp at hj; omega)
        | simp
    · have hi0 : (0 : Fin 5) ≠ i := by intro h; subst h; omega
      have hi1 : (1 : Fin 5) ≠ i := by intro h; subst h; omega
      have hi2 : (2 : Fin 5) ≠ i := by intro h; subst h; omega
      have hj0 : j ≠ 0 := by intro h; subst h; omega
      have hj1 : j ≠ 1 := by intro h; subst h; omega
      have hj2 : j ≠ 2 := by intro h; subst h; omega
      simp [hi0, hi1, hi2, hj0, hj1, hj2]
  · dsimp [wittWeakNumberC]
    rw [Matrix.mul_add, Matrix.add_mul]
    have h34 :
        (carUnitC i j * numC 3 - numC 3 * carUnitC i j) +
        (carUnitC i j * numC 4 - numC 4 * carUnitC i j) =
        (carUnitC i j * numC 3 + carUnitC i j * numC 4) -
        (numC 3 * carUnitC i j + numC 4 * carUnitC i j) := by noncomm_ring
    rw [← h34, hk 3, hk 4]
    rcases hblock with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hi3 : (3 : Fin 5) ≠ i := by intro h; subst h; omega
      have hi4 : (4 : Fin 5) ≠ i := by intro h; subst h; omega
      have hj3 : j ≠ 3 := by intro h; subst h; omega
      have hj4 : j ≠ 4 := by intro h; subst h; omega
      simp [hi3, hi4, hj3, hj4]
    · fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hi (by dsimp at hi; omega)
        | exact absurd hj (by dsimp at hj; omega)
        | simp

private lemma numC_idemp_and_comm (a b : Fin 5) :
    numC a * numC a = numC a ∧ numC a * numC b = numC b * numC a := by
  have hid : ∀ k : Fin 5, numC k * numC k = numC k := by
    intro k
    have hc := (aDagC_aAnnC_car k k).1
    have hc' : aDagC k * aDagC k = 0 := by
      have h2 : (2 : ℂ) • (aDagC k * aDagC k) = 0 := by
        calc (2 : ℂ) • (aDagC k * aDagC k)
            = aDagC k * aDagC k + aDagC k * aDagC k := two_smul ℂ _
          _ = 0 := hc
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hcar : aAnnC k * aDagC k = 1 - aDagC k * aAnnC k :=
      eq_sub_of_add_eq' (by simpa using (aDagC_aAnnC_car k k).2.2)
    calc (aDagC k * aAnnC k) * (aDagC k * aAnnC k)
        = aDagC k * (aAnnC k * aDagC k) * aAnnC k := by noncomm_ring
      _ = aDagC k * (1 - aDagC k * aAnnC k) * aAnnC k := by rw [hcar]
      _ = aDagC k * aAnnC k - (aDagC k * aDagC k) * (aAnnC k * aAnnC k) := by noncomm_ring
      _ = aDagC k * aAnnC k := by rw [hc', zero_mul, sub_zero]
  refine ⟨hid a, ?_⟩
  have ha := InfoGeometry.Physics.Cl55SpinorCartanFock.modeOccupied_comm a b
  have hm' := congrArg matStage5ToM32C ha
  simpa [numC, aDagC, aAnnC, InfoGeometry.Physics.Cl55SpinorCartanFock.modeOccupied,
    InfoGeometry.Physics.Cl55SpinorCartanFock.e,
    InfoGeometry.Physics.Cl55SpinorCartanFock.f] using hm'

private lemma color_weak_projectors_as_number_polynomials_aux
    {R : Type*} [Ring R] [Algebra ℂ R]
    (n0 n1 n2 n3 n4 : R)
    (h00 : n0 * n0 = n0) (h11 : n1 * n1 = n1) (h22 : n2 * n2 = n2)
    (h33 : n3 * n3 = n3) (h44 : n4 * n4 = n4)
    (h01 : n0 * n1 = n1 * n0) (h02 : n0 * n2 = n2 * n0) (h12 : n1 * n2 = n2 * n1)
    (h34 : n3 * n4 = n4 * n3) :
    let nc := n0 + n1 + n2
    let nw := n3 + n4
    let c0 := (1 - n0) * (1 - n1) * (1 - n2)
    let c1 := n0 * (1 - n1) * (1 - n2) + (1 - n0) * n1 * (1 - n2) +
      (1 - n0) * (1 - n1) * n2
    let c2 := (1 - n0) * n1 * n2 + n0 * (1 - n1) * n2 + n0 * n1 * (1 - n2)
    let c3 := n0 * n1 * n2
    let w0 := (1 - n3) * (1 - n4)
    let w1 := n3 * (1 - n4) + (1 - n3) * n4
    let w2 := n3 * n4
    (c0 = 1 - nc + (1 / 2 : ℂ) • (nc * nc - nc) -
        (1 / 6 : ℂ) • (nc * nc * nc - (3 : ℂ) • (nc * nc) + (2 : ℂ) • nc)) ∧
    (c1 = nc - (nc * nc - nc) +
        (1 / 2 : ℂ) • (nc * nc * nc - (3 : ℂ) • (nc * nc) + (2 : ℂ) • nc)) ∧
    (c2 = (1 / 2 : ℂ) • (nc * nc - nc) -
        (1 / 2 : ℂ) • (nc * nc * nc - (3 : ℂ) • (nc * nc) + (2 : ℂ) • nc)) ∧
    (c3 = (1 / 6 : ℂ) • (nc * nc * nc - (3 : ℂ) • (nc * nc) + (2 : ℂ) • nc)) ∧
    (w0 = 1 - nw + (1 / 2 : ℂ) • (nw * nw - nw)) ∧
    (w1 = nw - (nw * nw - nw)) ∧
    (w2 = (1 / 2 : ℂ) • (nw * nw - nw)) := by
  intro nc nw c0 c1 c2 c3 w0 w1 w2
  have hthree : ∀ x : R, (3 : ℂ) • x = x + x + x := fun x => by
    rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  have hnc2 : nc * nc - nc = (2 : ℂ) • (n0 * n1 + n0 * n2 + n1 * n2) := by
    dsimp [nc]
    calc (n0 + n1 + n2) * (n0 + n1 + n2) - (n0 + n1 + n2)
        = (n0 * n0 + n1 * n1 + n2 * n2) +
            (n0 * n1 + n1 * n0) + (n0 * n2 + n2 * n0) + (n1 * n2 + n2 * n1) -
            (n0 + n1 + n2) := by noncomm_ring
      _ = (n0 + n1 + n2) +
            ((n0 * n1 + n0 * n1) + (n0 * n2 + n0 * n2) + (n1 * n2 + n1 * n2)) -
            (n0 + n1 + n2) := by rw [h00, h11, h22, ← h01, ← h02, ← h12]; abel
      _ = (2 : ℂ) • (n0 * n1 + n0 * n2 + n1 * n2) := by
          rw [two_smul ℂ]; abel
  have hnc3 : nc * nc * nc - (3 : ℂ) • (nc * nc) + (2 : ℂ) • nc = (6 : ℂ) • (n0 * n1 * n2) := by
    have hnc_sq : nc * nc = nc + (2 : ℂ) • (n0 * n1 + n0 * n2 + n1 * n2) := by
      calc nc * nc = nc + (nc * nc - nc) := by noncomm_ring
        _ = nc + (2 : ℂ) • (n0 * n1 + n0 * n2 + n1 * n2) := by rw [hnc2]
    have ha1 : n1 * (n0 * n2) = n0 * n1 * n2 := by rw [← mul_assoc, ← h01, mul_assoc]
    have ha2 : n2 * (n0 * n1) = n0 * n1 * n2 := by
      rw [← mul_assoc, ← h02, mul_assoc, ← h12, ← mul_assoc]
    have hprod : nc * (n0 * n1 + n0 * n2 + n1 * n2) =
        (2 : ℂ) • (n0 * n1 + n0 * n2 + n1 * n2) + (3 : ℂ) • (n0 * n1 * n2) := by
      dsimp [nc]
      have hn0s : n0 * (n0 * n1 + n0 * n2 + n1 * n2) =
          n0 * n1 + n0 * n2 + n0 * n1 * n2 := by
        rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, h00]
      have hn1s : n1 * (n0 * n1 + n0 * n2 + n1 * n2) =
          n1 * n0 + n0 * n1 * n2 + n1 * n2 := by
        calc n1 * (n0 * n1 + n0 * n2 + n1 * n2)
            = n1 * (n0 * n1) + n1 * (n0 * n2) + n1 * (n1 * n2) := by rw [mul_add, mul_add]
          _ = n1 * (n0 * n1) + n0 * n1 * n2 + (n1 * n1) * n2 := by
              rw [ha1, ← mul_assoc n1 n1 n2]
          _ = n1 * (n1 * n0) + n0 * n1 * n2 + n1 * n2 := by
              rw [h11]
              exact congrArg (fun x => n1 * x + n0 * n1 * n2 + n1 * n2) h01
          _ = n1 * n0 + n0 * n1 * n2 + n1 * n2 := by rw [← mul_assoc n1 n1 n0, h11]
      have hn2s : n2 * (n0 * n1 + n0 * n2 + n1 * n2) =
          n0 * n1 * n2 + n2 * n0 + n2 * n1 := by
        calc n2 * (n0 * n1 + n0 * n2 + n1 * n2)
            = n2 * (n0 * n1) + n2 * (n0 * n2) + n2 * (n1 * n2) := by rw [mul_add, mul_add]
          _ = n0 * n1 * n2 + n2 * (n2 * n0) + n2 * (n2 * n1) := by rw [ha2, h02, h12]
          _ = n0 * n1 * n2 + n2 * n0 + n2 * n1 := by
              rw [← mul_assoc n2 n2 n0, ← mul_assoc n2 n2 n1, h22]
      rw [add_mul, add_mul, hn0s, hn1s, hn2s, ← h01, ← h02, ← h12,
        two_smul ℂ, hthree (n0 * n1 * n2)]
      abel
    have hlin :
        nc * (nc + (2 : ℂ) • (n0 * n1 + n0 * n2 + n1 * n2)) -
          (3 : ℂ) • (nc + (2 : ℂ) • (n0 * n1 + n0 * n2 + n1 * n2)) + (2 : ℂ) • nc =
        (nc * nc - nc) + (2 : ℂ) • (nc * (n0 * n1 + n0 * n2 + n1 * n2)) -
          (6 : ℂ) • (n0 * n1 + n0 * n2 + n1 * n2) := by
      rw [mul_add, mul_smul_comm, smul_add, smul_smul,
        show (3 : ℂ) * 2 = 6 by norm_num, hthree nc, two_smul ℂ nc]
      abel
    calc nc * nc * nc - (3 : ℂ) • (nc * nc) + (2 : ℂ) • nc
        = nc * (nc * nc) - (3 : ℂ) • (nc * nc) + (2 : ℂ) • nc := by noncomm_ring
      _ = nc * (nc + (2 : ℂ) • (n0 * n1 + n0 * n2 + n1 * n2)) -
            (3 : ℂ) • (nc + (2 : ℂ) • (n0 * n1 + n0 * n2 + n1 * n2)) + (2 : ℂ) • nc := by
          rw [hnc_sq]
      _ = (nc * nc - nc) + (2 : ℂ) • (nc * (n0 * n1 + n0 * n2 + n1 * n2)) -
            (6 : ℂ) • (n0 * n1 + n0 * n2 + n1 * n2) := hlin
      _ = (2 : ℂ) • (n0 * n1 + n0 * n2 + n1 * n2) +
            (2 : ℂ) • ((2 : ℂ) • (n0 * n1 + n0 * n2 + n1 * n2) + (3 : ℂ) • (n0 * n1 * n2)) -
            (6 : ℂ) • (n0 * n1 + n0 * n2 + n1 * n2) := by
          rw [hnc2, hprod]
      _ = (6 : ℂ) • (n0 * n1 * n2) := by
          let s := n0 * n1 + n0 * n2 + n1 * n2
          let t := n0 * n1 * n2
          change (2 : ℂ) • s + (2 : ℂ) • ((2 : ℂ) • s + (3 : ℂ) • t) - (6 : ℂ) • s = (6 : ℂ) • t
          rw [smul_add (2 : ℂ) ((2 : ℂ) • s) ((3 : ℂ) • t), smul_smul, smul_smul,
            show (2 : ℂ) * 2 = 4 by norm_num,
            show (2 : ℂ) * 3 = 6 by norm_num,
            show (6 : ℂ) • s = (2 : ℂ) • s + (4 : ℂ) • s by rw [← add_smul]; norm_num]
          abel
  have hnw2 : nw * nw - nw = (2 : ℂ) • (n3 * n4) := by
    dsimp [nw]
    calc (n3 + n4) * (n3 + n4) - (n3 + n4)
        = (n3 * n3 + n4 * n4) + (n3 * n4 + n4 * n3) - (n3 + n4) := by noncomm_ring
      _ = (n3 + n4) + (n3 * n4 + n3 * n4) - (n3 + n4) := by rw [h33, h44, ← h34]
      _ = (2 : ℂ) • (n3 * n4) := by rw [two_smul ℂ]; abel
  have he2c : (1 / 2 : ℂ) • (nc * nc - nc) = n0 * n1 + n0 * n2 + n1 * n2 := by
    rw [hnc2, smul_smul]; norm_num
  have he3c : (1 / 6 : ℂ) • (nc * nc * nc - (3 : ℂ) • (nc * nc) + (2 : ℂ) • nc) =
      n0 * n1 * n2 := by
    rw [hnc3, smul_smul]; norm_num
  have he3c_half : (1 / 2 : ℂ) • (nc * nc * nc - (3 : ℂ) • (nc * nc) + (2 : ℂ) • nc) =
      (3 : ℂ) • (n0 * n1 * n2) := by
    rw [hnc3, smul_smul]; norm_num
  have he2w : (1 / 2 : ℂ) • (nw * nw - nw) = n3 * n4 := by
    rw [hnw2, smul_smul]; norm_num
  refine ⟨?_, ?_, ?_, he3c.symm, ?_, ?_, he2w.symm⟩
  · rw [he2c, he3c]
    dsimp [c0, nc]
    noncomm_ring
  · rw [hnc2, he3c_half]
    dsimp [c1, nc]
    rw [two_smul ℂ, hthree (n0 * n1 * n2)]
    noncomm_ring
  · rw [he2c, he3c_half]
    dsimp [c2]
    rw [hthree (n0 * n1 * n2)]
    noncomm_ring
  · rw [he2w]
    dsimp [w0, nw]
    noncomm_ring
  · rw [hnw2]
    dsimp [w1, nw]
    rw [two_smul ℂ]
    noncomm_ring

private lemma color_weak_projectors_as_number_polynomials :
    let n0 := numC 0
    let n1 := numC 1
    let n2 := numC 2
    let n3 := numC 3
    let n4 := numC 4
    let nc := wittColorNumberC
    let nw := wittWeakNumberC
    let c0 := (1 - n0) * (1 - n1) * (1 - n2)
    let c1 := n0 * (1 - n1) * (1 - n2) + (1 - n0) * n1 * (1 - n2) +
      (1 - n0) * (1 - n1) * n2
    let c2 := (1 - n0) * n1 * n2 + n0 * (1 - n1) * n2 + n0 * n1 * (1 - n2)
    let c3 := n0 * n1 * n2
    let w0 := (1 - n3) * (1 - n4)
    let w1 := n3 * (1 - n4) + (1 - n3) * n4
    let w2 := n3 * n4
    (c0 = 1 - nc + (1 / 2 : ℂ) • (nc * nc - nc) -
        (1 / 6 : ℂ) • (nc * nc * nc - (3 : ℂ) • (nc * nc) + (2 : ℂ) • nc)) ∧
    (c1 = nc - (nc * nc - nc) +
        (1 / 2 : ℂ) • (nc * nc * nc - (3 : ℂ) • (nc * nc) + (2 : ℂ) • nc)) ∧
    (c2 = (1 / 2 : ℂ) • (nc * nc - nc) -
        (1 / 2 : ℂ) • (nc * nc * nc - (3 : ℂ) • (nc * nc) + (2 : ℂ) • nc)) ∧
    (c3 = (1 / 6 : ℂ) • (nc * nc * nc - (3 : ℂ) • (nc * nc) + (2 : ℂ) • nc)) ∧
    (w0 = 1 - nw + (1 / 2 : ℂ) • (nw * nw - nw)) ∧
    (w1 = nw - (nw * nw - nw)) ∧
    (w2 = (1 / 2 : ℂ) • (nw * nw - nw)) :=
  color_weak_projectors_as_number_polynomials_aux (numC 0) (numC 1) (numC 2) (numC 3) (numC 4)
    (numC_idemp_and_comm 0 0).1 (numC_idemp_and_comm 1 1).1 (numC_idemp_and_comm 2 2).1
    (numC_idemp_and_comm 3 3).1 (numC_idemp_and_comm 4 4).1
    (numC_idemp_and_comm 0 1).2 (numC_idemp_and_comm 0 2).2 (numC_idemp_and_comm 1 2).2
    (numC_idemp_and_comm 3 4).2

private lemma sectors_in_terms_of_color_weak :
    let n0 := numC 0
    let n1 := numC 1
    let n2 := numC 2
    let n3 := numC 3
    let n4 := numC 4
    let c0 := (1 - n0) * (1 - n1) * (1 - n2)
    let c1 := n0 * (1 - n1) * (1 - n2) + (1 - n0) * n1 * (1 - n2) +
      (1 - n0) * (1 - n1) * n2
    let c2 := (1 - n0) * n1 * n2 + n0 * (1 - n1) * n2 + n0 * n1 * (1 - n2)
    let c3 := n0 * n1 * n2
    let w0 := (1 - n3) * (1 - n4)
    let w1 := n3 * (1 - n4) + (1 - n3) * n4
    let w2 := n3 * n4
    sector00C = c0 * w0 ∧
    sector20C = c2 * w0 ∧
    sector11C = c1 * w1 ∧
    sector02C = c0 * w2 ∧
    sector31C = c3 * w1 ∧
    sector22C = c2 * w2 := by
  intro n0 n1 n2 n3 n4 c0 c1 c2 c3 w0 w1 w2
  have hm := matStage5_matches_split32_on_M32C
  have hn0 := hm.2.2.2.2.1
  have hn1 := hm.2.2.2.2.2.1
  have hn2 := hm.2.2.2.2.2.2.1
  have hn3 := hm.2.2.2.2.2.2.2.1
  have hn4 := hm.2.2.2.2.2.2.2.2.1
  have hImE :
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2 -
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.e22 =
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.e11 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2,
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.e22,
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.e11]
  have hI_l : ∀ M : InfoGeometry.PureMath.Clifford55Split32PureSpinor.M2Q,
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2 * M = M := by
    intro M; ext i j; fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2,
        Matrix.mul_apply, Fin.sum_univ_two]
  have hI_r : ∀ M : InfoGeometry.PureMath.Clifford55Split32PureSpinor.M2Q,
      M * InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2 = M := by
    intro M; ext i j; fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2,
        Matrix.mul_apply, Fin.sum_univ_two]
  have hbp0 : ∀ b0 : Bool,
      (if b0 then InfoGeometry.PureMath.Clifford55Split32PureSpinor.num0
        else 1 - InfoGeometry.PureMath.Clifford55Split32PureSpinor.num0) =
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5
        (InfoGeometry.PureMath.Clifford55Split32PureSpinor.bp b0)
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2 := by
    intro b0; cases b0
    · rw [← InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5_one]
      dsimp [InfoGeometry.PureMath.Clifford55Split32PureSpinor.num0,
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5,
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.bp]
      rw [← InfoGeometry.PureMath.Clifford55Split32PureSpinor.sub_kronProd, hImE]
    · rfl
  have hbp1 : ∀ b1 : Bool,
      (if b1 then InfoGeometry.PureMath.Clifford55Split32PureSpinor.num1
        else 1 - InfoGeometry.PureMath.Clifford55Split32PureSpinor.num1) =
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2
        (InfoGeometry.PureMath.Clifford55Split32PureSpinor.bp b1)
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2 := by
    intro b1; cases b1
    · rw [← InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5_one]
      dsimp [InfoGeometry.PureMath.Clifford55Split32PureSpinor.num1,
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5,
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.bp]
      rw [← InfoGeometry.PureMath.Clifford55Split32PureSpinor.kronProd_sub,
        ← InfoGeometry.PureMath.Clifford55Split32PureSpinor.sub_kronProd, hImE]
    · rfl
  have hbp2 : ∀ b2 : Bool,
      (if b2 then InfoGeometry.PureMath.Clifford55Split32PureSpinor.num2
        else 1 - InfoGeometry.PureMath.Clifford55Split32PureSpinor.num2) =
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2
        (InfoGeometry.PureMath.Clifford55Split32PureSpinor.bp b2)
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2 := by
    intro b2; cases b2
    · rw [← InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5_one]
      dsimp [InfoGeometry.PureMath.Clifford55Split32PureSpinor.num2,
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5,
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.bp]
      rw [← InfoGeometry.PureMath.Clifford55Split32PureSpinor.kronProd_sub,
        ← InfoGeometry.PureMath.Clifford55Split32PureSpinor.kronProd_sub,
        ← InfoGeometry.PureMath.Clifford55Split32PureSpinor.sub_kronProd, hImE]
    · rfl
  have hbp3 : ∀ b3 : Bool,
      (if b3 then InfoGeometry.PureMath.Clifford55Split32PureSpinor.num3
        else 1 - InfoGeometry.PureMath.Clifford55Split32PureSpinor.num3) =
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2
        (InfoGeometry.PureMath.Clifford55Split32PureSpinor.bp b3)
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2 := by
    intro b3; cases b3
    · rw [← InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5_one]
      dsimp [InfoGeometry.PureMath.Clifford55Split32PureSpinor.num3,
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5,
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.bp]
      rw [← InfoGeometry.PureMath.Clifford55Split32PureSpinor.kronProd_sub,
        ← InfoGeometry.PureMath.Clifford55Split32PureSpinor.kronProd_sub,
        ← InfoGeometry.PureMath.Clifford55Split32PureSpinor.kronProd_sub,
        ← InfoGeometry.PureMath.Clifford55Split32PureSpinor.sub_kronProd, hImE]
    · rfl
  have hbp4 : ∀ b4 : Bool,
      (if b4 then InfoGeometry.PureMath.Clifford55Split32PureSpinor.num4
        else 1 - InfoGeometry.PureMath.Clifford55Split32PureSpinor.num4) =
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.matI2
        (InfoGeometry.PureMath.Clifford55Split32PureSpinor.bp b4) := by
    intro b4; cases b4
    · rw [← InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5_one]
      dsimp [InfoGeometry.PureMath.Clifford55Split32PureSpinor.num4,
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5,
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.bp]
      rw [← InfoGeometry.PureMath.Clifford55Split32PureSpinor.kronProd_sub,
        ← InfoGeometry.PureMath.Clifford55Split32PureSpinor.kronProd_sub,
        ← InfoGeometry.PureMath.Clifford55Split32PureSpinor.kronProd_sub,
        ← InfoGeometry.PureMath.Clifford55Split32PureSpinor.kronProd_sub, hImE]
    · rfl
  have hocc : ∀ b0 b1 b2 b3 b4 : Bool,
      m32QToM32C (InfoGeometry.PureMath.Clifford55Split32PureSpinor.occProj b0 b1 b2 b3 b4) =
      (if b0 then n0 else 1 - n0) * (if b1 then n1 else 1 - n1) *
        (if b2 then n2 else 1 - n2) * (if b3 then n3 else 1 - n3) *
        (if b4 then n4 else 1 - n4) := by
    intro b0 b1 b2 b3 b4
    have hq :
        (if b0 then InfoGeometry.PureMath.Clifford55Split32PureSpinor.num0
          else 1 - InfoGeometry.PureMath.Clifford55Split32PureSpinor.num0) *
        (if b1 then InfoGeometry.PureMath.Clifford55Split32PureSpinor.num1
          else 1 - InfoGeometry.PureMath.Clifford55Split32PureSpinor.num1) *
        (if b2 then InfoGeometry.PureMath.Clifford55Split32PureSpinor.num2
          else 1 - InfoGeometry.PureMath.Clifford55Split32PureSpinor.num2) *
        (if b3 then InfoGeometry.PureMath.Clifford55Split32PureSpinor.num3
          else 1 - InfoGeometry.PureMath.Clifford55Split32PureSpinor.num3) *
        (if b4 then InfoGeometry.PureMath.Clifford55Split32PureSpinor.num4
          else 1 - InfoGeometry.PureMath.Clifford55Split32PureSpinor.num4) =
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.occProj b0 b1 b2 b3 b4 := by
      rw [hbp0 b0, hbp1 b1, hbp2 b2, hbp3 b3, hbp4 b4]
      simp only [InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5_mul, hI_l, hI_r]
      rfl
    rw [← hq]
    simp only [map_mul]
    have hm0 : m32QToM32C
        (if b0 then InfoGeometry.PureMath.Clifford55Split32PureSpinor.num0
          else 1 - InfoGeometry.PureMath.Clifford55Split32PureSpinor.num0) =
        if b0 then n0 else 1 - n0 := by
      cases b0
      · simp only [Bool.false_eq_true, ↓reduceIte, map_sub, map_one, ← hn0]; rfl
      · exact hn0.symm
    have hm1 : m32QToM32C
        (if b1 then InfoGeometry.PureMath.Clifford55Split32PureSpinor.num1
          else 1 - InfoGeometry.PureMath.Clifford55Split32PureSpinor.num1) =
        if b1 then n1 else 1 - n1 := by
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte, map_sub, map_one, ← hn1]; rfl
      · exact hn1.symm
    have hm2 : m32QToM32C
        (if b2 then InfoGeometry.PureMath.Clifford55Split32PureSpinor.num2
          else 1 - InfoGeometry.PureMath.Clifford55Split32PureSpinor.num2) =
        if b2 then n2 else 1 - n2 := by
      cases b2
      · simp only [Bool.false_eq_true, ↓reduceIte, map_sub, map_one, ← hn2]; rfl
      · exact hn2.symm
    have hm3 : m32QToM32C
        (if b3 then InfoGeometry.PureMath.Clifford55Split32PureSpinor.num3
          else 1 - InfoGeometry.PureMath.Clifford55Split32PureSpinor.num3) =
        if b3 then n3 else 1 - n3 := by
      cases b3
      · simp only [Bool.false_eq_true, ↓reduceIte, map_sub, map_one, ← hn3]; rfl
      · exact hn3.symm
    have hm4 : m32QToM32C
        (if b4 then InfoGeometry.PureMath.Clifford55Split32PureSpinor.num4
          else 1 - InfoGeometry.PureMath.Clifford55Split32PureSpinor.num4) =
        if b4 then n4 else 1 - n4 := by
      cases b4
      · simp only [Bool.false_eq_true, ↓reduceIte, map_sub, map_one, ← hn4]; rfl
      · exact hn4.symm
    rw [hm0, hm1, hm2, hm3, hm4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [sector00C, InfoGeometry.PureMath.Clifford55Split32PureSpinor.sector00]
    rw [hocc]; dsimp [c0, w0]; noncomm_ring
  · dsimp [sector20C, InfoGeometry.PureMath.Clifford55Split32PureSpinor.sector20]
    simp only [map_add, hocc]
    dsimp [c2, w0]; noncomm_ring
  · dsimp [sector11C, InfoGeometry.PureMath.Clifford55Split32PureSpinor.sector11]
    simp only [map_add, hocc]
    dsimp [c1, w1]; noncomm_ring
  · dsimp [sector02C, InfoGeometry.PureMath.Clifford55Split32PureSpinor.sector02]
    rw [hocc]; dsimp [c0, w2]; noncomm_ring
  · dsimp [sector31C, InfoGeometry.PureMath.Clifford55Split32PureSpinor.sector31]
    simp only [map_add, hocc]
    dsimp [c3, w1]; noncomm_ring
  · dsimp [sector22C, InfoGeometry.PureMath.Clifford55Split32PureSpinor.sector22]
    simp only [map_add, hocc]
    dsimp [c2, w2]; noncomm_ring

private lemma comm_pow_of_comm {M N : M32C} (h : M * N = N * M) :
    M * (N * N) = (N * N) * M ∧ M * (N * N * N) = (N * N * N) * M := by
  have h2 : M * (N * N) = (N * N) * M := by
    calc M * (N * N) = (M * N) * N := by rw [Matrix.mul_assoc]
      _ = (N * M) * N := by rw [h]
      _ = N * (M * N) := by rw [Matrix.mul_assoc]
      _ = N * (N * M) := by rw [h]
      _ = (N * N) * M := by rw [← Matrix.mul_assoc]
  refine ⟨h2, ?_⟩
  rw [← Matrix.mul_assoc M (N * N) N, h2, Matrix.mul_assoc, h, ← Matrix.mul_assoc]

/-- **Witt-Split Stabilizer Conservation Theorem (`W = W_c ⊕ W_w`)**:
    Every generator `ρ(X) = smInternalSpinorRep p` in `su(3)_c ⊕ su(2)_L ⊕ u(1)_Y`:
    1. Commutes with `N_c = n₀ + n₁ + n₂` and `N_w = n₃ + n₄`;
    2. Commutes with all six even-chirality sector projectors (`sector00C..sector22C`);
    3. Commutes with `pPlusC`, `pMinusC`, `gammaVolC`, and `hyperOpC` (preserving `im(pPlusC)`). -/
theorem witt_split_stabilizer_conservation
    (p : InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.suLieSubalgebra 3 ×
      InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.suLieSubalgebra 2 × ℝ) :
    let ρX := smInternalSpinorRep p
    ρX * wittColorNumberC = wittColorNumberC * ρX ∧
    ρX * wittWeakNumberC = wittWeakNumberC * ρX ∧
    ρX * sector00C = sector00C * ρX ∧
    ρX * sector20C = sector20C * ρX ∧
    ρX * sector11C = sector11C * ρX ∧
    ρX * sector02C = sector02C * ρX ∧
    ρX * sector31C = sector31C * ρX ∧
    ρX * sector22C = sector22C * ρX ∧
    ρX * pPlusC = pPlusC * ρX ∧
    ρX * pMinusC = pMinusC * ρX ∧
    ρX * gammaVolC = gammaVolC * ρX ∧
    ρX * hyperOpC = hyperOpC * ρX := by
  intro ρX
  let X := (InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.su3_su2_u1_in_su5Hom p).1
  have hX_block : ∀ i j : Fin 5,
      ((i.1 < 3 ∧ 3 ≤ j.1) ∨ (3 ≤ i.1 ∧ j.1 < 3)) → X i j = 0 := by
    intro i j hij
    rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hne : i ≠ j := fun h => by subst h; omega
      have hnj : ¬j.1 < 3 := by omega
      simp [X, InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.su3_su2_u1_in_su5Hom,
        InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.smHyperchargeMat5C,
        hi, hnj, hne]
    · have hne : i ≠ j := fun h => by subst h; omega
      have hni : ¬i.1 < 3 := by omega
      simp [X, InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.su3_su2_u1_in_su5Hom,
        InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.smHyperchargeMat5C,
        hni, hj, hne]
  have h_num : ρX * wittColorNumberC = wittColorNumberC * ρX ∧
      ρX * wittWeakNumberC = wittWeakNumberC * ρX := by
    have hterm : ∀ i j : Fin 5,
        (X i j • carUnitC i j) * wittColorNumberC =
          wittColorNumberC * (X i j • carUnitC i j) ∧
        (X i j • carUnitC i j) * wittWeakNumberC =
          wittWeakNumberC * (X i j • carUnitC i j) := by
      intro i j
      by_cases h1 : i.1 < 3 ∧ j.1 < 3
      · have hcomm := aDag_aAnn_comm_number_block i j (Or.inl h1)
        refine ⟨?_, ?_⟩
        · rw [Matrix.smul_mul, Matrix.mul_smul, hcomm.1]
        · rw [Matrix.smul_mul, Matrix.mul_smul, hcomm.2]
      · by_cases h2 : 3 ≤ i.1 ∧ 3 ≤ j.1
        · have hcomm := aDag_aAnn_comm_number_block i j (Or.inr h2)
          refine ⟨?_, ?_⟩
          · rw [Matrix.smul_mul, Matrix.mul_smul, hcomm.1]
          · rw [Matrix.smul_mul, Matrix.mul_smul, hcomm.2]
        · have hzero : X i j = 0 := by
            apply hX_block i j
            omega
          simp [hzero]
    refine ⟨?_, ?_⟩
    · change (∑ i : Fin 5, ∑ j : Fin 5, X i j • carUnitC i j) * wittColorNumberC =
        wittColorNumberC * (∑ i : Fin 5, ∑ j : Fin 5, X i j • carUnitC i j)
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => (hterm i j).1
    · change (∑ i : Fin 5, ∑ j : Fin 5, X i j • carUnitC i j) * wittWeakNumberC =
        wittWeakNumberC * (∑ i : Fin 5, ∑ j : Fin 5, X i j • carUnitC i j)
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => (hterm i j).2
  have hnc_pows := comm_pow_of_comm h_num.1
  have hnw_pows := comm_pow_of_comm h_num.2
  rcases color_weak_projectors_as_number_polynomials with ⟨hc0, hc1, hc2, hc3, hw0, hw1, hw2⟩
  rcases sectors_in_terms_of_color_weak with ⟨hs00, hs20, hs11, hs02, hs31, hs22⟩
  have hcomm_c0 : ρX * ((1 - numC 0) * (1 - numC 1) * (1 - numC 2)) =
      ((1 - numC 0) * (1 - numC 1) * (1 - numC 2)) * ρX := by
    rw [hc0]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      h_num.1, hnc_pows.1, hnc_pows.2]
  have hcomm_c1 : ρX * (numC 0 * (1 - numC 1) * (1 - numC 2) +
        (1 - numC 0) * numC 1 * (1 - numC 2) + (1 - numC 0) * (1 - numC 1) * numC 2) =
      (numC 0 * (1 - numC 1) * (1 - numC 2) +
        (1 - numC 0) * numC 1 * (1 - numC 2) + (1 - numC 0) * (1 - numC 1) * numC 2) * ρX := by
    rw [hc1]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, h_num.1, hnc_pows.1, hnc_pows.2]
  have hcomm_c2 : ρX * ((1 - numC 0) * numC 1 * numC 2 +
        numC 0 * (1 - numC 1) * numC 2 + numC 0 * numC 1 * (1 - numC 2)) =
      ((1 - numC 0) * numC 1 * numC 2 +
        numC 0 * (1 - numC 1) * numC 2 + numC 0 * numC 1 * (1 - numC 2)) * ρX := by
    rw [hc2]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, h_num.1, hnc_pows.1, hnc_pows.2]
  have hcomm_c3 : ρX * (numC 0 * numC 1 * numC 2) = (numC 0 * numC 1 * numC 2) * ρX := by
    rw [hc3]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, h_num.1, hnc_pows.1, hnc_pows.2]
  have hcomm_w0 : ρX * ((1 - numC 3) * (1 - numC 4)) =
      ((1 - numC 3) * (1 - numC 4)) * ρX := by
    rw [hw0]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, h_num.2, hnw_pows.1]
  have hcomm_w1 : ρX * (numC 3 * (1 - numC 4) + (1 - numC 3) * numC 4) =
      (numC 3 * (1 - numC 4) + (1 - numC 3) * numC 4) * ρX := by
    rw [hw1]; simp only [Matrix.mul_sub, Matrix.sub_mul, h_num.2, hnw_pows.1]
  have hcomm_w2 : ρX * (numC 3 * numC 4) = (numC 3 * numC 4) * ρX := by
    rw [hw2]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      h_num.2, hnw_pows.1]
  have hs00_c : ρX * sector00C = sector00C * ρX := by
    rw [hs00, ← Matrix.mul_assoc, hcomm_c0, Matrix.mul_assoc, hcomm_w0, ← Matrix.mul_assoc]
  have hs20_c : ρX * sector20C = sector20C * ρX := by
    rw [hs20, ← Matrix.mul_assoc, hcomm_c2, Matrix.mul_assoc, hcomm_w0, ← Matrix.mul_assoc]
  have hs11_c : ρX * sector11C = sector11C * ρX := by
    rw [hs11, ← Matrix.mul_assoc, hcomm_c1, Matrix.mul_assoc, hcomm_w1, ← Matrix.mul_assoc]
  have hs02_c : ρX * sector02C = sector02C * ρX := by
    rw [hs02, ← Matrix.mul_assoc, hcomm_c0, Matrix.mul_assoc, hcomm_w2, ← Matrix.mul_assoc]
  have hs31_c : ρX * sector31C = sector31C * ρX := by
    rw [hs31, ← Matrix.mul_assoc, hcomm_c3, Matrix.mul_assoc, hcomm_w1, ← Matrix.mul_assoc]
  have hs22_c : ρX * sector22C = sector22C * ρX := by
    rw [hs22, ← Matrix.mul_assoc, hcomm_c2, Matrix.mul_assoc, hcomm_w2, ← Matrix.mul_assoc]
  have hp_sum : sector00C + sector20C + sector11C + sector02C + sector31C + sector22C = pPlusC := by
    have hs := InfoGeometry.PureMath.Clifford55Split32PureSpinor.six_sectors_sum_eq_p_plus
    have hm := congrArg m32QToM32C hs
    simpa [sector00C, sector20C, sector11C, sector02C, sector31C, sector22C, pPlusC, map_add] using hm
  have hp_c : ρX * pPlusC = pPlusC * ρX := by
    rw [← hp_sum]
    simp only [Matrix.mul_add, Matrix.add_mul, hs00_c, hs20_c, hs11_c, hs02_c, hs31_c, hs22_c]
  have hpm_sum : pPlusC + pMinusC = 1 := by
    dsimp [pPlusC, pMinusC, InfoGeometry.PureMath.Clifford55Split32PureSpinor.pPlus,
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.pMinus]
    rw [← map_add]
    have hq :
        (1 / 2 : ℚ) • ((1 : InfoGeometry.PureMath.Clifford55Split32PureSpinor.M32Q) +
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.gammaVol) +
        (1 / 2 : ℚ) • ((1 : InfoGeometry.PureMath.Clifford55Split32PureSpinor.M32Q) -
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.gammaVol) = 1 := by
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℚ, smul_smul]; norm_num
    rw [hq, map_one]
  have hpm_eq : pMinusC = 1 - pPlusC := eq_sub_of_add_eq' hpm_sum
  have hpm_c : ρX * pMinusC = pMinusC * ρX := by
    rw [hpm_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hp_c]
  have hgv_eq : gammaVolC = pPlusC - pMinusC := by
    dsimp [pPlusC, pMinusC, InfoGeometry.PureMath.Clifford55Split32PureSpinor.pPlus,
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.pMinus]
    rw [← map_sub]
    have hq :
        (1 / 2 : ℚ) • ((1 : InfoGeometry.PureMath.Clifford55Split32PureSpinor.M32Q) +
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.gammaVol) -
        (1 / 2 : ℚ) • ((1 : InfoGeometry.PureMath.Clifford55Split32PureSpinor.M32Q) -
          InfoGeometry.PureMath.Clifford55Split32PureSpinor.gammaVol) =
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.gammaVol := by
      rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℚ, smul_smul]; norm_num
    rw [hq]; rfl
  have hgv_c : ρX * gammaVolC = gammaVolC * ρX := by
    rw [hgv_eq, Matrix.mul_sub, Matrix.sub_mul, hp_c, hpm_c]
  have hhy_eq : hyperOpC = (-(1 / 3 : ℂ)) • wittColorNumberC + (1 / 2 : ℂ) • wittWeakNumberC := by
    have hm := matStage5_matches_split32_on_M32C
    have hn0 := hm.2.2.2.2.1
    have hn1 := hm.2.2.2.2.2.1
    have hn2 := hm.2.2.2.2.2.2.1
    have hn3 := hm.2.2.2.2.2.2.2.1
    have hn4 := hm.2.2.2.2.2.2.2.2.1
    dsimp [hyperOpC, InfoGeometry.PureMath.Clifford55Split32PureSpinor.hyperOp,
      wittColorNumberC, wittWeakNumberC]
    rw [map_add, m32QToM32C_smul, m32QToM32C_smul, map_add, map_add, map_add,
      ← hn0, ← hn1, ← hn2, ← hn3, ← hn4]
    norm_num
  have hhy_c : ρX * hyperOpC = hyperOpC * ρX := by
    rw [hhy_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, h_num.1, h_num.2]
  exact ⟨h_num.1, h_num.2, hs00_c, hs20_c, hs11_c, hs02_c, hs31_c, hs22_c,
    hp_c, hpm_c, hgv_c, hhy_c⟩

/-! ## 3. `16_+` Charge & Color Casimir Selection Theorem -/

/-- Embedded `SU(3)_c` quadratic Casimir `colorSU3Casimir` on `M32C`. -/
def colorSU3CasimirC : M32C :=
  matStage5ToM32C InfoGeometry.Physics.Cl55WignerSU4Embedding.colorSU3Casimir

/-- Weak-isospin projectors `isoPlus`, `isoMinus`, `isoPair` on `W_w = {3, 4}` in `M32C`. -/
def isoPlusC : M32C := InfoGeometry.Physics.ColorIsospinCharge.isoPlus (numC 3) (numC 4)
def isoMinusC : M32C := InfoGeometry.Physics.ColorIsospinCharge.isoMinus (numC 3) (numC 4)
def isoPairC : M32C := InfoGeometry.Physics.ColorIsospinCharge.isoPair (numC 3) (numC 4)

/-- Weak isospin `T_3 = (1/2) (n_3 - n_4) = (1/2) (isoPlus - isoMinus)` on `M32C`. -/
def weakT3OpC : M32C := (1 / 2 : ℂ) • (isoPlusC - isoMinusC)

/-- Electric charge operator `Q_em = T_3 + Y` on `M32C`. -/
def emChargeOpC : M32C := weakT3OpC + hyperOpC

/-- Scaled `ColorIsospinCharge.charge6` operator on `M32C`. -/
def charge6OpC : M32C :=
  InfoGeometry.Physics.ColorIsospinCharge.charge6 (numC 0) (numC 1) (numC 2) (numC 3) (numC 4)

private lemma matStage5_modeOccupied (k : Fin 5) :
    matStage5ToM32C (InfoGeometry.Physics.Cl55SpinorCartanFock.modeOccupied k) = numC k := by
  dsimp [InfoGeometry.Physics.Cl55SpinorCartanFock.modeOccupied,
    InfoGeometry.Physics.Cl55SpinorCartanFock.e,
    InfoGeometry.Physics.Cl55SpinorCartanFock.f, numC, aDagC, aAnnC]
  exact map_mul _ _ _

private lemma matStage5_modeVacant (k : Fin 5) :
    matStage5ToM32C (InfoGeometry.Physics.Cl55SpinorCartanFock.modeVacant k) = 1 - numC k := by
  rw [InfoGeometry.Physics.Cl55SpinorCartanFock.modeVacant_eq_one_sub_modeOccupied,
    map_sub, map_one, matStage5_modeOccupied]

private lemma color_su3_casimir_c_eq :
    let c1 := numC 0 * (1 - numC 1) * (1 - numC 2) +
      (1 - numC 0) * numC 1 * (1 - numC 2) + (1 - numC 0) * (1 - numC 1) * numC 2
    let c2 := (1 - numC 0) * numC 1 * numC 2 +
      numC 0 * (1 - numC 1) * numC 2 + numC 0 * numC 1 * (1 - numC 2)
    colorSU3CasimirC = (4 / 3 : ℂ) • (c1 + c2) := by
  have hcas :=
    (InfoGeometry.Physics.Cl55WignerSU4Embedding.cl55_full_su3_gluon_neutrality_and_casimir
      0 1 0 1 (by decide)).2.2.2.1
  have hm := congrArg matStage5ToM32C hcas
  have hq :
      matStage5ToM32C
        InfoGeometry.Physics.Cl55SpinorCartanFock.colorQuarkTripletProj =
      numC 0 * (1 - numC 1) * (1 - numC 2) +
        (1 - numC 0) * numC 1 * (1 - numC 2) + (1 - numC 0) * (1 - numC 1) * numC 2 := by
    simp only [InfoGeometry.Physics.Cl55SpinorCartanFock.colorQuarkTripletProj,
      map_add, map_mul, matStage5_modeOccupied, matStage5_modeVacant]
  have hd :
      matStage5ToM32C
        InfoGeometry.Physics.Cl55SpinorCartanFock.colorDiquarkAntitripletProj =
      (1 - numC 0) * numC 1 * numC 2 +
        numC 0 * (1 - numC 1) * numC 2 + numC 0 * numC 1 * (1 - numC 2) := by
    simp only [InfoGeometry.Physics.Cl55SpinorCartanFock.colorDiquarkAntitripletProj,
      map_add, map_mul, matStage5_modeOccupied, matStage5_modeVacant]
  dsimp [colorSU3CasimirC]
  rw [hm, map_smul, map_add, hq, hd]
  ext i j
  simp [Complex.real_smul]
  ring

/-- **Color Casimir & Gell-Mann Selection Theorem**:
    On `M32C`, `C_2(su(3)_c)` vanishes identically on all color singlets (`sector00`, `sector02`,
    `sector31`) and takes eigenvalue `4/3` on all color triplets and antitriplets (`sector20`,
    `sector11`, `sector22`), matching the standard `3 × 3` Gell-Mann normalization `(1/4)(16/3) = 4/3`
    from `QutritGellMannCasimir.standard_gellMann_quadratic_casimir`. -/
theorem color_casimir_and_gellmann_selection :
    (colorSU3CasimirC * sector00C = 0 ∧
     colorSU3CasimirC * sector02C = 0 ∧
     colorSU3CasimirC * sector31C = 0) ∧
    (colorSU3CasimirC * sector20C = (4 / 3 : ℂ) • sector20C ∧
     colorSU3CasimirC * sector11C = (4 / 3 : ℂ) • sector11C ∧
     colorSU3CasimirC * sector22C = (4 / 3 : ℂ) • sector22C) ∧
    (∑ r : Fin 8,
        ((1 / 2 : ℂ) • InfoGeometry.Canonical.QutritGellMannCasimir.standardGellMannTracelessFamily r) *
        ((1 / 2 : ℂ) • InfoGeometry.Canonical.QutritGellMannCasimir.standardGellMannTracelessFamily r) =
      (4 / 3 : ℂ) • (1 : InfoGeometry.Canonical.QutritGellMannCasimir.QutritMatrix)) := by
  have hc := color_su3_casimir_c_eq
  rcases sectors_in_terms_of_color_weak with ⟨hs00, hs20, hs11, hs02, hs31, hs22⟩
  have hpart := InfoGeometry.Physics.ColorIsospinCharge.color_orthogonal_idempotent_partition
    (numC_idemp_and_comm 0 0).1 (numC_idemp_and_comm 1 1).1 (numC_idemp_and_comm 2 2).1
    (numC_idemp_and_comm 0 1).2 (numC_idemp_and_comm 0 2).2 (numC_idemp_and_comm 1 2).2
  rcases hpart with ⟨⟨_, hc11, hc22, _⟩, ⟨_, _, _, hc10, hc12, hc13, hc20, hc21, hc23, _, _, _⟩, _⟩
  dsimp only [InfoGeometry.Physics.ColorOccupationPolynomials.vacuum,
    InfoGeometry.Physics.ColorOccupationPolynomials.quark,
    InfoGeometry.Physics.ColorOccupationPolynomials.diquark,
    InfoGeometry.Physics.ColorOccupationPolynomials.baryon] at hc11 hc22 hc10 hc12 hc13 hc20 hc21 hc23
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hc, hs00, Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.add_mul, hc10, hc20,
      add_zero, zero_mul, smul_zero]
  · rw [hc, hs02, Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.add_mul, hc10, hc20,
      add_zero, zero_mul, smul_zero]
  · rw [hc, hs31, Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.add_mul, hc13, hc23,
      add_zero, zero_mul, smul_zero]
  · rw [hc, hs20, Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.add_mul, hc12, hc22, zero_add]
  · rw [hc, hs11, Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.add_mul, hc11, hc21, add_zero]
  · rw [hc, hs22, Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.add_mul, hc12, hc22, zero_add]
  · have hgm := InfoGeometry.Canonical.QutritGellMannCasimir.standard_gellMann_quadratic_casimir
    have hsum :
        (∑ r : Fin 8,
          ((1 / 2 : ℂ) • InfoGeometry.Canonical.QutritGellMannCasimir.standardGellMannTracelessFamily r) *
          ((1 / 2 : ℂ) • InfoGeometry.Canonical.QutritGellMannCasimir.standardGellMannTracelessFamily r)) =
        (1 / 4 : ℂ) • ∑ r : Fin 8,
          InfoGeometry.Canonical.QutritGellMannCasimir.standardGellMannTracelessFamily r *
          InfoGeometry.Canonical.QutritGellMannCasimir.standardGellMannTracelessFamily r := by
      simp_rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Finset.smul_sum]
      norm_num
    rw [hsum, hgm, smul_smul]
    norm_num

private lemma comm_iso_op_aux (a b c : M32C)
    (hac : a * c = c * a) (hbc : b * c = c * b) :
    (a * (1 - b) - (1 - a) * b) * c = c * (a * (1 - b) - (1 - a) * b) := by
  calc (a * (1 - b) - (1 - a) * b) * c
      = (a * c - b * c) + ((a * b) * c - (a * b) * c) := by noncomm_ring
    _ = a * c - b * c := by abel
    _ = c * a - c * b := by rw [hac, hbc]
    _ = (c * a - c * b) + (c * (a * b) - c * (a * b)) := by abel
    _ = c * (a * (1 - b) - (1 - a) * b) := by noncomm_ring

private lemma weakT3_comm_numC_color (k : Fin 5) :
    weakT3OpC * numC k = numC k * weakT3OpC := by
  dsimp [weakT3OpC, isoPlusC, isoMinusC,
    InfoGeometry.Physics.ColorIsospinCharge.isoPlus,
    InfoGeometry.Physics.ColorIsospinCharge.isoMinus]
  rw [Matrix.smul_mul, Matrix.mul_smul]
  exact congrArg ((1 / 2 : ℂ) • ·)
    (comm_iso_op_aux (numC 3) (numC 4) (numC k)
      (numC_idemp_and_comm 3 k).2 (numC_idemp_and_comm 4 k).2)

private lemma weakT3_comm_prod3 {A B C : M32C}
    (hA : weakT3OpC * A = A * weakT3OpC)
    (hB : weakT3OpC * B = B * weakT3OpC)
    (hC : weakT3OpC * C = C * weakT3OpC) :
    weakT3OpC * (A * B * C) = (A * B * C) * weakT3OpC := by
  calc weakT3OpC * (A * B * C)
      = ((weakT3OpC * A) * B) * C := by noncomm_ring
    _ = ((A * weakT3OpC) * B) * C := by rw [hA]
    _ = (A * (weakT3OpC * B)) * C := by noncomm_ring
    _ = (A * (B * weakT3OpC)) * C := by rw [hB]
    _ = (A * B) * (weakT3OpC * C) := by noncomm_ring
    _ = (A * B) * (C * weakT3OpC) := by rw [hC]
    _ = (A * B * C) * weakT3OpC := by noncomm_ring

private lemma weakT3_comm_one_sub {A : M32C} (hA : weakT3OpC * A = A * weakT3OpC) :
    weakT3OpC * (1 - A) = (1 - A) * weakT3OpC := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hA]

/-- **16_+ Charge, Casimir, and 5-Anomaly Selection Theorem**:
    On `im(pPlusC)` (dimension `16 = 1 + 3 + 6 + 1 + 2 + 3`):
    1. Six orthogonal sectors sum to `pPlusC` with exact dimensions `1, 3, 6, 1, 2, 3`;
    2. Hypercharge eigenvalues are `Y ∈ {0, -2/3, 1/6, 1, -1/2, 1/3}`;
    3. Weak-isospin resolved electric charges `Q_em = T_3 + Y` evaluate to
       `0` (`sector00`), `-2/3` (`sector20`), `+2/3` (`sector11 · isoPlus`),
       `-1/3` (`sector11 · isoMinus`), `+1` (`sector02`), `0` (`sector31 · isoPlus`),
       `-1` (`sector31 · isoMinus`), `+1/3` (`sector22`), matching `charge6OpC / 6` on the
       quark doublet (`+2/3, -1/3`) and `QCDColorCARAnyonBridge.furey_charge_packet` (`{0, 1/3, 2/3, 1}`);
    4. Color Casimir `C_2(su(3)_c) ∈ {0, 4/3}` (0 on singlets, `4/3` on triplets/antitriplets);
    5. Exact 5-anomaly cancellation (`pPlus` linear/cubic/mixed + `BitwordAnomaly` 5 identities). -/
theorem sixteen_plus_charge_and_casimir_selection :
    (sector00C + sector20C + sector11C + sector02C + sector31C + sector22C = pPlusC) ∧
    (sector00C.trace = 1 ∧ sector20C.trace = 3 ∧ sector11C.trace = 6 ∧
     sector02C.trace = 1 ∧ sector31C.trace = 2 ∧ sector22C.trace = 3 ∧ pPlusC.trace = 16) ∧
    (hyperOpC * sector00C = (0 : ℂ) • sector00C ∧
     hyperOpC * sector20C = (-(2 / 3 : ℂ)) • sector20C ∧
     hyperOpC * sector11C = (1 / 6 : ℂ) • sector11C ∧
     hyperOpC * sector02C = (1 : ℂ) • sector02C ∧
     hyperOpC * sector31C = (-(1 / 2 : ℂ)) • sector31C ∧
     hyperOpC * sector22C = (1 / 3 : ℂ) • sector22C) ∧
    (emChargeOpC * sector00C = 0 ∧
     emChargeOpC * sector20C = (-(2 / 3 : ℂ)) • sector20C ∧
     emChargeOpC * (sector11C * isoPlusC) = (2 / 3 : ℂ) • (sector11C * isoPlusC) ∧
     emChargeOpC * (sector11C * isoMinusC) = (-(1 / 3 : ℂ)) • (sector11C * isoMinusC) ∧
     emChargeOpC * sector02C = (1 : ℂ) • sector02C ∧
     emChargeOpC * (sector31C * isoPlusC) = 0 ∧
     emChargeOpC * (sector31C * isoMinusC) = (-(1 : ℂ)) • (sector31C * isoMinusC) ∧
     emChargeOpC * sector22C = (1 / 3 : ℂ) • sector22C) ∧
    (charge6OpC * (InfoGeometry.Physics.ColorOccupationPolynomials.quark
        (numC 0) (numC 1) (numC 2) * isoPlusC) =
        (4 : ℕ) • (InfoGeometry.Physics.ColorOccupationPolynomials.quark
          (numC 0) (numC 1) (numC 2) * isoPlusC) ∧
     charge6OpC * (InfoGeometry.Physics.ColorOccupationPolynomials.quark
        (numC 0) (numC 1) (numC 2) * isoMinusC) +
        (2 : ℕ) • (InfoGeometry.Physics.ColorOccupationPolynomials.quark
          (numC 0) (numC 1) (numC 2) * isoMinusC) = 0 ∧
     ∀ w : InfoGeometry.Physics.FureyCharges.Occupation3,
       InfoGeometry.Physics.FureyCharges.fureyOccupationCharge w = 0 ∨
       InfoGeometry.Physics.FureyCharges.fureyOccupationCharge w = (1 / 3 : ℚ) ∨
       InfoGeometry.Physics.FureyCharges.fureyOccupationCharge w = (2 / 3 : ℚ) ∨
       InfoGeometry.Physics.FureyCharges.fureyOccupationCharge w = 1) ∧
    (colorSU3CasimirC * sector00C = 0 ∧ colorSU3CasimirC * sector02C = 0 ∧
     colorSU3CasimirC * sector31C = 0 ∧
     colorSU3CasimirC * sector20C = (4 / 3 : ℂ) • sector20C ∧
     colorSU3CasimirC * sector11C = (4 / 3 : ℂ) • sector11C ∧
     colorSU3CasimirC * sector22C = (4 / 3 : ℂ) • sector22C) ∧
    ((pPlusC * hyperOpC).trace = 0 ∧
     (pPlusC * (hyperOpC * hyperOpC * hyperOpC)).trace = 0 ∧
     ((sector20C + sector11C + sector22C) * hyperOpC).trace = 0 ∧
     ((sector11C + sector31C) * hyperOpC).trace = 0 ∧
     ∑ s ∈ InfoGeometry.PureMath.Clifford55Clifford64BitwordAnomaly.evenBitwords,
       InfoGeometry.PureMath.Clifford55Clifford64BitwordAnomaly.block3Cubic s = 0) := by
  have hsum_q := InfoGeometry.PureMath.Clifford55Split32PureSpinor.six_sectors_sum_eq_p_plus
  have hsum_c : sector00C + sector20C + sector11C + sector02C + sector31C + sector22C = pPlusC := by
    have hm := congrArg m32QToM32C hsum_q
    simpa [sector00C, sector20C, sector11C, sector02C, sector31C, sector22C, pPlusC, map_add] using hm
  have htr_map : ∀ A : InfoGeometry.PureMath.Clifford55Split32PureSpinor.M32Q,
      (m32QToM32C A).trace = (A.trace : ℂ) := by
    intro A
    simp [Matrix.trace, Matrix.diag, m32QToM32C]
  have htr_q := InfoGeometry.PureMath.Clifford55Split32PureSpinor.six_sectors_traces
  have htr_p : pPlusC.trace = 16 := by
    rw [← hsum_c, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_add]
    dsimp only [sector00C, sector20C, sector11C, sector02C, sector31C, sector22C]
    rw [htr_map, htr_map, htr_map, htr_map, htr_map, htr_map,
      htr_q.1, htr_q.2.1, htr_q.2.2.1, htr_q.2.2.2.1, htr_q.2.2.2.2.1, htr_q.2.2.2.2.2]
    norm_num
  have hhy_q := InfoGeometry.PureMath.Clifford55Split32PureSpinor.six_sectors_hyper_eigenvalues
  have hhy_map : ∀ {S : InfoGeometry.PureMath.Clifford55Split32PureSpinor.M32Q} {y : ℚ},
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.hyperOp * S = y • S →
      hyperOpC * m32QToM32C S = (y : ℂ) • m32QToM32C S := by
    intro S y hS
    have hm := congrArg m32QToM32C hS
    rw [map_mul, m32QToM32C_smul] at hm
    exact hm
  have hhy00 := hhy_map hhy_q.1
  have hhy20 := hhy_map hhy_q.2.1
  have hhy11 := hhy_map hhy_q.2.2.1
  have hhy02 := hhy_map hhy_q.2.2.2.1
  have hhy31 := hhy_map hhy_q.2.2.2.2.1
  have hhy22 := hhy_map hhy_q.2.2.2.2.2
  simp only [Rat.cast_zero, Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
    at hhy00 hhy20 hhy11 hhy02 hhy31 hhy22
  change hyperOpC * sector00C = (0 : ℂ) • sector00C at hhy00
  change hyperOpC * sector20C = (-(2 / 3 : ℂ)) • sector20C at hhy20
  change hyperOpC * sector11C = (1 / 6 : ℂ) • sector11C at hhy11
  change hyperOpC * sector02C = (1 : ℂ) • sector02C at hhy02
  change hyperOpC * sector31C = (-(1 / 2 : ℂ)) • sector31C at hhy31
  change hyperOpC * sector22C = (1 / 3 : ℂ) • sector22C at hhy22
  have h33 := (numC_idemp_and_comm 3 3).1
  have h44 := (numC_idemp_and_comm 4 4).1
  have h34 := (numC_idemp_and_comm 3 4).2
  have hiso := InfoGeometry.Physics.ColorIsospinCharge.iso_orthogonal_idempotent_partition
    h33 h44 h34
  rcases hiso with ⟨⟨hQp, hQm, _⟩, ⟨hpm, _, hmp, _, _, _⟩, _⟩
  change isoPlusC * isoPlusC = isoPlusC at hQp
  change isoMinusC * isoMinusC = isoMinusC at hQm
  change isoPlusC * isoMinusC = 0 at hpm
  change isoMinusC * isoPlusC = 0 at hmp
  have ht3_w0 : weakT3OpC * ((1 - numC 3) * (1 - numC 4)) = 0 := by
    dsimp [weakT3OpC, isoPlusC, isoMinusC,
      InfoGeometry.Physics.ColorIsospinCharge.isoPlus,
      InfoGeometry.Physics.ColorIsospinCharge.isoMinus]
    rw [Matrix.smul_mul]
    have h14_13 : (1 - numC 4) * (1 - numC 3) = (1 - numC 3) * (1 - numC 4) := by
      calc (1 - numC 4) * (1 - numC 3)
          = 1 - numC 3 - numC 4 + numC 4 * numC 3 := by noncomm_ring
        _ = 1 - numC 3 - numC 4 + numC 3 * numC 4 := by rw [h34]
        _ = (1 - numC 3) * (1 - numC 4) := by noncomm_ring
    have h4_13 : numC 4 * (1 - numC 3) = (1 - numC 3) * numC 4 := by
      calc numC 4 * (1 - numC 3) = numC 4 - numC 4 * numC 3 := by noncomm_ring
        _ = numC 4 - numC 3 * numC 4 := by rw [h34]
        _ = (1 - numC 3) * numC 4 := by noncomm_ring
    have hA : numC 3 * (1 - numC 4) * ((1 - numC 3) * (1 - numC 4)) = 0 := by
      calc numC 3 * (1 - numC 4) * ((1 - numC 3) * (1 - numC 4))
          = (numC 3 * (1 - numC 3)) * ((1 - numC 4) * (1 - numC 4)) := by
            rw [mul_assoc, ← mul_assoc (1 - numC 4), h14_13]; noncomm_ring
        _ = (numC 3 - numC 3 * numC 3) * ((1 - numC 4) * (1 - numC 4)) := by noncomm_ring
        _ = 0 := by rw [h33, sub_self, zero_mul]
    have hB : (1 - numC 3) * numC 4 * ((1 - numC 3) * (1 - numC 4)) = 0 := by
      calc (1 - numC 3) * numC 4 * ((1 - numC 3) * (1 - numC 4))
          = ((1 - numC 3) * (1 - numC 3)) * (numC 4 * (1 - numC 4)) := by
            rw [mul_assoc, ← mul_assoc (numC 4), h4_13]; noncomm_ring
        _ = ((1 - numC 3) * (1 - numC 3)) * (numC 4 - numC 4 * numC 4) := by noncomm_ring
        _ = 0 := by rw [h44, sub_self, mul_zero]
    rw [sub_mul, hA, hB, sub_self, smul_zero]
  have ht3_w2 : weakT3OpC * (numC 3 * numC 4) = 0 := by
    dsimp [weakT3OpC, isoPlusC, isoMinusC,
      InfoGeometry.Physics.ColorIsospinCharge.isoPlus,
      InfoGeometry.Physics.ColorIsospinCharge.isoMinus]
    rw [Matrix.smul_mul]
    have h14_3 : (1 - numC 4) * numC 3 = numC 3 * (1 - numC 4) := by
      calc (1 - numC 4) * numC 3 = numC 3 - numC 4 * numC 3 := by noncomm_ring
        _ = numC 3 - numC 3 * numC 4 := by rw [h34]
        _ = numC 3 * (1 - numC 4) := by noncomm_ring
    have hA : numC 3 * (1 - numC 4) * (numC 3 * numC 4) = 0 := by
      calc numC 3 * (1 - numC 4) * (numC 3 * numC 4)
          = (numC 3 * numC 3) * ((1 - numC 4) * numC 4) := by
            rw [mul_assoc, ← mul_assoc (1 - numC 4), h14_3]; noncomm_ring
        _ = (numC 3 * numC 3) * (numC 4 - numC 4 * numC 4) := by noncomm_ring
        _ = 0 := by rw [h44, sub_self, mul_zero]
    have hB : (1 - numC 3) * numC 4 * (numC 3 * numC 4) = 0 := by
      calc (1 - numC 3) * numC 4 * (numC 3 * numC 4)
          = ((1 - numC 3) * numC 3) * (numC 4 * numC 4) := by
            rw [mul_assoc, ← mul_assoc (numC 4), ← h34]; noncomm_ring
        _ = (numC 3 - numC 3 * numC 3) * (numC 4 * numC 4) := by noncomm_ring
        _ = 0 := by rw [h33, sub_self, zero_mul]
    rw [sub_mul, hA, hB, sub_self, smul_zero]
  have ht3_qp : weakT3OpC * isoPlusC = (1 / 2 : ℂ) • isoPlusC := by
    dsimp only [weakT3OpC]
    rw [Matrix.smul_mul, Matrix.sub_mul, hQp, hmp, sub_zero]
  have ht3_qm : weakT3OpC * isoMinusC = (-(1 / 2 : ℂ)) • isoMinusC := by
    dsimp only [weakT3OpC]
    rw [Matrix.smul_mul, Matrix.sub_mul, hpm, hQm, zero_sub, smul_neg, neg_smul]
  have hw1_qp : (numC 3 * (1 - numC 4) + (1 - numC 3) * numC 4) * isoPlusC = isoPlusC := by
    change (isoPlusC + isoMinusC) * isoPlusC = isoPlusC
    rw [Matrix.add_mul, hQp, hmp, add_zero]
  have hw1_qm : (numC 3 * (1 - numC 4) + (1 - numC 3) * numC 4) * isoMinusC = isoMinusC := by
    change (isoPlusC + isoMinusC) * isoMinusC = isoMinusC
    rw [Matrix.add_mul, hpm, hQm, zero_add]
  have hc0_t3 := weakT3_comm_prod3
    (weakT3_comm_one_sub (weakT3_comm_numC_color 0))
    (weakT3_comm_one_sub (weakT3_comm_numC_color 1))
    (weakT3_comm_one_sub (weakT3_comm_numC_color 2))
  have hc1_t3 :
      weakT3OpC * (numC 0 * (1 - numC 1) * (1 - numC 2) +
        (1 - numC 0) * numC 1 * (1 - numC 2) + (1 - numC 0) * (1 - numC 1) * numC 2) =
      (numC 0 * (1 - numC 1) * (1 - numC 2) +
        (1 - numC 0) * numC 1 * (1 - numC 2) + (1 - numC 0) * (1 - numC 1) * numC 2) *
        weakT3OpC := by
    have ha := weakT3_comm_prod3
      (weakT3_comm_numC_color 0)
      (weakT3_comm_one_sub (weakT3_comm_numC_color 1))
      (weakT3_comm_one_sub (weakT3_comm_numC_color 2))
    have hb := weakT3_comm_prod3
      (weakT3_comm_one_sub (weakT3_comm_numC_color 0))
      (weakT3_comm_numC_color 1)
      (weakT3_comm_one_sub (weakT3_comm_numC_color 2))
    have hc := weakT3_comm_prod3
      (weakT3_comm_one_sub (weakT3_comm_numC_color 0))
      (weakT3_comm_one_sub (weakT3_comm_numC_color 1))
      (weakT3_comm_numC_color 2)
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, ha, hb, hc]
  have hc2_t3 :
      weakT3OpC * ((1 - numC 0) * numC 1 * numC 2 +
        numC 0 * (1 - numC 1) * numC 2 + numC 0 * numC 1 * (1 - numC 2)) =
      ((1 - numC 0) * numC 1 * numC 2 +
        numC 0 * (1 - numC 1) * numC 2 + numC 0 * numC 1 * (1 - numC 2)) * weakT3OpC := by
    have ha := weakT3_comm_prod3
      (weakT3_comm_one_sub (weakT3_comm_numC_color 0))
      (weakT3_comm_numC_color 1)
      (weakT3_comm_numC_color 2)
    have hb := weakT3_comm_prod3
      (weakT3_comm_numC_color 0)
      (weakT3_comm_one_sub (weakT3_comm_numC_color 1))
      (weakT3_comm_numC_color 2)
    have hc := weakT3_comm_prod3
      (weakT3_comm_numC_color 0)
      (weakT3_comm_numC_color 1)
      (weakT3_comm_one_sub (weakT3_comm_numC_color 2))
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, ha, hb, hc]
  have hc3_t3 := weakT3_comm_prod3
    (weakT3_comm_numC_color 0)
    (weakT3_comm_numC_color 1)
    (weakT3_comm_numC_color 2)
  rcases sectors_in_terms_of_color_weak with ⟨hs00, hs20, hs11, hs02, hs31, hs22⟩
  have hspec := InfoGeometry.Physics.ColorIsospinCharge.charge6_spectral_projector_decomposition
    (numC_idemp_and_comm 0 0).1 (numC_idemp_and_comm 1 1).1 (numC_idemp_and_comm 2 2).1
    h33 h44
    (numC_idemp_and_comm 0 1).2 (numC_idemp_and_comm 0 2).2 (numC_idemp_and_comm 1 2).2
    h34
    (numC_idemp_and_comm 0 3).2 (numC_idemp_and_comm 0 4).2
    (numC_idemp_and_comm 1 3).2 (numC_idemp_and_comm 1 4).2
    (numC_idemp_and_comm 2 3).2 (numC_idemp_and_comm 2 4).2
  have hcas := color_casimir_and_gellmann_selection
  have hanom_q := InfoGeometry.PureMath.Clifford55Split32PureSpinor.six_sectors_anomaly_sums_zero
  have htr_anom :
      (pPlusC * hyperOpC).trace = 0 ∧
      (pPlusC * (hyperOpC * hyperOpC * hyperOpC)).trace = 0 ∧
      ((sector20C + sector11C + sector22C) * hyperOpC).trace = 0 ∧
      ((sector11C + sector31C) * hyperOpC).trace = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [pPlusC, hyperOpC]
      rw [← map_mul m32QToM32C, htr_map, hanom_q.1]; norm_num
    · dsimp only [pPlusC, hyperOpC]
      rw [← map_mul m32QToM32C, ← map_mul m32QToM32C, ← map_mul m32QToM32C, htr_map,
        hanom_q.2.1]; norm_num
    · dsimp only [sector20C, sector11C, sector22C, hyperOpC]
      rw [← map_add m32QToM32C, ← map_add m32QToM32C, ← map_mul m32QToM32C, htr_map,
        hanom_q.2.2.1]; norm_num
    · dsimp only [sector11C, sector31C, hyperOpC]
      rw [← map_add m32QToM32C, ← map_mul m32QToM32C, htr_map, hanom_q.2.2.2]; norm_num
  refine ⟨hsum_c,
    ⟨by dsimp only [sector00C]; rw [htr_map, htr_q.1]; norm_num,
     by dsimp only [sector20C]; rw [htr_map, htr_q.2.1]; norm_num,
     by dsimp only [sector11C]; rw [htr_map, htr_q.2.2.1]; norm_num,
     by dsimp only [sector02C]; rw [htr_map, htr_q.2.2.2.1]; norm_num,
     by dsimp only [sector31C]; rw [htr_map, htr_q.2.2.2.2.1]; norm_num,
     by dsimp only [sector22C]; rw [htr_map, htr_q.2.2.2.2.2]; norm_num,
     htr_p⟩,
    ⟨hhy00, hhy20, hhy11, hhy02, hhy31, hhy22⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨hspec.2.2.1, hspec.2.2.2.1,
      InfoGeometry.Physics.QCDColorCARAnyonBridge.furey_charge_packet.2⟩,
    ⟨hcas.1.1, hcas.1.2.1, hcas.1.2.2, hcas.2.1.1, hcas.2.1.2.1, hcas.2.1.2.2⟩,
    ⟨htr_anom.1, htr_anom.2.1, htr_anom.2.2.1, htr_anom.2.2.2,
      InfoGeometry.PureMath.Clifford55Clifford64BitwordAnomaly.even_bitwords_block3_cubic_balance⟩⟩
  · dsimp [emChargeOpC]
    rw [Matrix.add_mul, hhy00, zero_smul, add_zero, hs00, ← Matrix.mul_assoc, hc0_t3,
      Matrix.mul_assoc, ht3_w0, mul_zero]
  · dsimp [emChargeOpC]
    rw [Matrix.add_mul, hhy20, hs20, ← Matrix.mul_assoc, hc2_t3, Matrix.mul_assoc,
      ht3_w0, mul_zero, zero_add]
  · dsimp [emChargeOpC]
    rw [Matrix.add_mul]
    have h11p_hy : hyperOpC * (sector11C * isoPlusC) = (1 / 6 : ℂ) • (sector11C * isoPlusC) := by
      rw [← Matrix.mul_assoc, hhy11, Matrix.smul_mul]
    have h11p_t3 : weakT3OpC * (sector11C * isoPlusC) = (1 / 2 : ℂ) • (sector11C * isoPlusC) := by
      rw [hs11, Matrix.mul_assoc _ _ isoPlusC, hw1_qp, ← Matrix.mul_assoc, hc1_t3,
        Matrix.mul_assoc, ht3_qp, Matrix.mul_smul]
    rw [h11p_t3, h11p_hy, ← add_smul]
    norm_num
  · dsimp [emChargeOpC]
    rw [Matrix.add_mul]
    have h11m_hy : hyperOpC * (sector11C * isoMinusC) = (1 / 6 : ℂ) • (sector11C * isoMinusC) := by
      rw [← Matrix.mul_assoc, hhy11, Matrix.smul_mul]
    have h11m_t3 : weakT3OpC * (sector11C * isoMinusC) =
        (-(1 / 2 : ℂ)) • (sector11C * isoMinusC) := by
      rw [hs11, Matrix.mul_assoc _ _ isoMinusC, hw1_qm, ← Matrix.mul_assoc, hc1_t3,
        Matrix.mul_assoc, ht3_qm, Matrix.mul_smul]
    rw [h11m_t3, h11m_hy, ← add_smul]
    norm_num
  · dsimp [emChargeOpC]
    rw [Matrix.add_mul, hhy02, hs02, ← Matrix.mul_assoc, hc0_t3, Matrix.mul_assoc,
      ht3_w2, mul_zero, zero_add]
  · dsimp [emChargeOpC]
    rw [Matrix.add_mul]
    have h31p_hy : hyperOpC * (sector31C * isoPlusC) =
        (-(1 / 2 : ℂ)) • (sector31C * isoPlusC) := by
      rw [← Matrix.mul_assoc, hhy31, Matrix.smul_mul]
    have h31p_t3 : weakT3OpC * (sector31C * isoPlusC) = (1 / 2 : ℂ) • (sector31C * isoPlusC) := by
      rw [hs31, Matrix.mul_assoc _ _ isoPlusC, hw1_qp, ← Matrix.mul_assoc, hc3_t3,
        Matrix.mul_assoc, ht3_qp, Matrix.mul_smul]
    rw [h31p_t3, h31p_hy, ← add_smul]
    norm_num
  · dsimp [emChargeOpC]
    rw [Matrix.add_mul]
    have h31m_hy : hyperOpC * (sector31C * isoMinusC) =
        (-(1 / 2 : ℂ)) • (sector31C * isoMinusC) := by
      rw [← Matrix.mul_assoc, hhy31, Matrix.smul_mul]
    have h31m_t3 : weakT3OpC * (sector31C * isoMinusC) =
        (-(1 / 2 : ℂ)) • (sector31C * isoMinusC) := by
      rw [hs31, Matrix.mul_assoc _ _ isoMinusC, hw1_qm, ← Matrix.mul_assoc, hc3_t3,
        Matrix.mul_assoc, ht3_qm, Matrix.mul_smul]
    rw [h31m_t3, h31m_hy, ← add_smul]
    norm_num
  · dsimp [emChargeOpC]
    rw [Matrix.add_mul, hhy22, hs22, ← Matrix.mul_assoc, hc2_t3, Matrix.mul_assoc,
      ht3_w2, mul_zero, zero_add]

/-! ## 4. Real Split `Der(O') = g_{2(2)}` Norm Orbits `N(x) ∈ {+1, -1, 0}` -/

/-- The three non-zero norm regimes on `Im(O')` under `Der(O') = g_{2(2)}`. -/
inductive SplitG2OrbitKind
  | posNorm
  | negNorm
  | nullRay
  deriving DecidableEq, Repr

/-- Canonical representative in `Im(O')` for each split-`G₂` norm orbit. -/
def splitG2OrbitRepresentative :
    SplitG2OrbitKind →
      InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imZornSubmodule
  | .posNorm => InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imE1
  | .negNorm => InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imE4
  | .nullRay => InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imNull0

/-- Stabilizer Lie-algebra dimension in `Der(O') = g_{2(2)}` (point stabilizer for `N ≠ 0`,
    ray stabilizer `p_1` for `N = 0, x ≠ 0`). -/
def splitG2StabilizerDim : SplitG2OrbitKind → ℕ
  | .posNorm => 8
  | .negNorm => 8
  | .nullRay => 9

/-- Orbit codimension inside `Im(O')` (orbit dimension in `Im(O')` is `6` for `N = ±1` and `5`
    for the projectivized null cone). -/
def splitG2OrbitCodim : SplitG2OrbitKind → ℕ
  | .posNorm => 6
  | .negNorm => 6
  | .nullRay => 5

/-- **`g_{2(2)}` Orbit Stabilizer Selection Theorem**:
    1. Split-octonion norm composition `N(x·y) = N(x)N(y)` (`split_oct_norm_mul`);
    2. `N(x) = +1` (`imE1`) selects `su(2,1)` (`dim = 8`, codim `6`);
    3. `N(x) = -1` (`imE4`) selects `sl(3,ℝ)` (`dim = 8`, codim `6`, para-Kähler stabilizer);
    4. `N(x) = 0, x ≠ 0` (`imNull0`) selects the 9D parabolic ray stabilizer `p_1` (`dim = 9`,
       codim `5`), strictly larger than the 8D point stabilizer via `nullScalingDer`. -/
theorem g22_orbit_stabilizer_selection :
    (∀ x y : Fin 8 → ℤ,
      InfoGeometry.PureMath.SplitG22WignerLittleGroups.splitOctNorm
        (InfoGeometry.PureMath.SplitG22WignerLittleGroups.splitOctMul x y) =
      InfoGeometry.PureMath.SplitG22WignerLittleGroups.splitOctNorm x *
        InfoGeometry.PureMath.SplitG22WignerLittleGroups.splitOctNorm y) ∧
    (InfoGeometry.PureMath.SplitOctonionZornCore.zornBilin44
        InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imE1.1
        InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imE1.1 = 1 ∧
     Nonempty (InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.stabDer
        InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imE1.1 ≃ₗ⁅ℝ⁆
        InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.su21Subalgebra) ∧
     Module.finrank ℝ (InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.stabDer
        InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imE1.1) =
        splitG2StabilizerDim .posNorm ∧
     Module.finrank ℝ (LinearMap.range
        (InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.evProjMap
          InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imE1)) =
        splitG2OrbitCodim .posNorm) ∧
    (InfoGeometry.PureMath.SplitOctonionZornCore.zornBilin44
        InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imE4.1
        InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imE4.1 = -1 ∧
     Nonempty (InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.stabDer
        InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imE4.1 ≃ₗ⁅ℝ⁆
        InfoGeometry.PureMath.G22CartanAndFiveGrading.Sl3) ∧
     Module.finrank ℝ (InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.stabDer
        InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imE4.1) =
        splitG2StabilizerDim .negNorm ∧
     Module.finrank ℝ (LinearMap.range
        (InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.evProjMap
          InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imE4)) =
        splitG2OrbitCodim .negNorm ∧
     (∀ D : InfoGeometry.PureMath.G22CartanAndFiveGrading.Der,
        D ∈ InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.stabDer
          InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imE4.1 →
        ∀ x : InfoGeometry.Algebra.ZornVectorMatrix ℝ,
          InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.zornDerEval D
            (InfoGeometry.Algebra.ZornVectorMatrix.mul
              InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imE4.1 x) =
          InfoGeometry.Algebra.ZornVectorMatrix.mul
            InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imE4.1
            (InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.zornDerEval D x))) ∧
    (InfoGeometry.PureMath.SplitOctonionZornCore.zornBilin44
        InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imNull0.1
        InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imNull0.1 = 0 ∧
     InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imNull0 ≠ 0 ∧
     Module.finrank ℝ (LinearMap.ker
        (InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.evProjMap
          InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imNull0)) =
        splitG2StabilizerDim .nullRay ∧
     Module.finrank ℝ (LinearMap.range
        (InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.evProjMap
          InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imNull0)) =
        splitG2OrbitCodim .nullRay ∧
     LinearMap.ker (InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.evMap
        InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imNull0.1) <
      LinearMap.ker (InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.evProjMap
        InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imNull0) ∧
     InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.nullScalingDer ∈
      LinearMap.ker (InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.evProjMap
        InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imNull0) ∧
     InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.nullScalingDer ∉
      LinearMap.ker (InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.evMap
        InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imNull0.1)) ∧
    (∀ k : SplitG2OrbitKind, splitG2StabilizerDim k + splitG2OrbitCodim k = 14) := by
  have hnorm := InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.im_norm_regimes
  have hdim := InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.finrank_stab_e1_and_e4
  have hrk := InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.ev_rank_nullity_all_regimes
  have hnull := InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.ev_proj_null_rank_nullity
  have hsc := InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.null_scaling_der_witness
  refine ⟨InfoGeometry.PureMath.SplitG22WignerLittleGroups.split_oct_norm_mul,
    ⟨hnorm.1,
     ⟨InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.stabE1EquivSu21⟩,
     hdim.1, hrk.1.2.2.2⟩,
    ⟨hnorm.2.2.1,
     ⟨InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.stabE4EquivSl3⟩,
     hdim.2, hrk.2.1.2.2.2,
     fun D hD x =>
      InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.stab_e4_stabilizes_parakahler_sheets
        D hD x⟩,
    ⟨hnorm.2.2.2.2.1, hnorm.2.2.2.2.2, hnull.1, hnull.2.1, hnull.2.2, hsc.2.1, hsc.2.2⟩,
    fun k => by cases k <;> rfl⟩

/-! ## 5. T16 Non-Commutativity Witnesses Across All Matrix Carriers -/

/-- Explicit non-commutativity witnesses on `M32C`, `Matrix (Fin 5) (Fin 5) ℂ`,
    `Matrix (Fin 3) (Fin 3) ℂ`, `Matrix (Fin 2) (Fin 2) ℂ`, `M32R`, and `M32Q`. -/
theorem internal_orbit_matrix_noncomm_witnesses :
    (∃ A B : M32C, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 5) (Fin 5) ℂ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A) ∧
    (∃ A B : M32R, A * B ≠ B * A) ∧
    (∃ A B : InfoGeometry.PureMath.Clifford55Split32PureSpinor.M32Q, A * B ≠ B * A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨aDagC 0, aAnnC 0, ?_⟩
    intro h
    have hcar := (aDagC_aAnnC_car 0 0).2.2
    simp only [ite_true] at hcar
    have h2 : (2 : ℂ) • (aDagC 0 * aAnnC 0) = (1 : M32C) := by
      calc (2 : ℂ) • (aDagC 0 * aAnnC 0)
          = aDagC 0 * aAnnC 0 + aDagC 0 * aAnnC 0 := two_smul ℂ _
        _ = aDagC 0 * aAnnC 0 + aAnnC 0 * aDagC 0 := by nth_rw 2 [h]
        _ = (1 : M32C) := hcar
    have h00 := congrArg (fun M : M32C => M zeroIdx32 zeroIdx32) h2
    have hda : (aDagC 0 * aAnnC 0) zeroIdx32 zeroIdx32 = 0 := by
      have h0 := matStage5_matches_split32_on_M32C.2.2.2.2.1
      rw [show aDagC 0 * aAnnC 0 = numC 0 from rfl, h0]
      simp [m32QToM32C, InfoGeometry.PureMath.Clifford55Split32PureSpinor.num0,
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.kron5,
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.kronProd,
        InfoGeometry.PureMath.Clifford55Split32PureSpinor.e22, zeroIdx32]
    change 2 * (aDagC 0 * aAnnC 0) zeroIdx32 zeroIdx32 = (1 : M32C) zeroIdx32 zeroIdx32 at h00
    rw [hda, Matrix.one_apply_eq] at h00
    norm_num at h00
  · refine ⟨Matrix.single 0 1 (1 : ℂ), Matrix.single 1 0 (1 : ℂ), ?_⟩
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℂ => M 0 0) h
    norm_num [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_five] at h00
  · refine ⟨Matrix.single 0 1 (1 : ℂ), Matrix.single 1 0 (1 : ℂ), ?_⟩
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 0) h
    norm_num [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_three] at h00
  · refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00
  · let toR (M : InfoGeometry.PureMath.Clifford55Split32PureSpinor.M32Q) : M32R :=
      M.map (Rat.cast : ℚ → ℝ)
    have htoR_mul : ∀ A B : InfoGeometry.PureMath.Clifford55Split32PureSpinor.M32Q,
        toR (A * B) = toR A * toR B := fun A B => by
      ext i j
      simp [toR, Matrix.mul_apply]
    refine ⟨toR InfoGeometry.PureMath.Clifford55Split32PureSpinor.γ0,
        toR InfoGeometry.PureMath.Clifford55Split32PureSpinor.γ1, ?_⟩
    intro h
    apply InfoGeometry.PureMath.Clifford55Split32PureSpinor.m32_q_noncomm
    rw [← htoR_mul, ← htoR_mul] at h
    ext i j
    exact Rat.cast_injective (congrFun (congrFun h i) j)
  · exact ⟨InfoGeometry.PureMath.Clifford55Split32PureSpinor.γ0,
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.γ1,
      InfoGeometry.PureMath.Clifford55Split32PureSpinor.m32_q_noncomm⟩

end InfoGeometry.Synthesis.StabilizerInternalOrbitSelection

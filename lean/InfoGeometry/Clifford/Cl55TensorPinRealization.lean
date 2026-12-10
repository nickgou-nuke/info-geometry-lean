/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.Cl55WittCalibratedRepresentation
import InfoGeometry.Clifford.Pin55OrthogonalCover
import InfoGeometry.Topology.Pin55TopologicalGroups
import InfoGeometry.Canonical.Pin55NativeCover
import InfoGeometry.Clifford.Cl55RealSplitPinVectorReflection
import InfoGeometry.Physics.Cl55SpinorCartanFock

set_option autoImplicit false

/-!
# Explicit `32 × 32` Tensor-Product Clifford Generators and `Pin^±(5, 5)` Realizations

This module provides:
1. The explicit `32 × 32` tensor-product generators `E_gen (k : Fin 5)` (`E_k² = 1`) and
   `F_gen (k : Fin 5)` (`F_k² = -1`) inside `MatStage 5`, their Jordan–Wigner Kronecker
   descriptions, anticommutation relations, and `wittGamma_eq_sum_E_F`.
2. The algebra equivalences `spinorMatrixToMatStage : SpinorMatrix 5 ≃ₐ[ℝ] MatStage 5`,
   `cl55PlusToMat32 : Cl55 ≃ₐ[ℝ] MatStage 5`, and
   `cl55MinusToMat32 : Cl55Opposite ≃ₐ[ℝ] MatStage 5`, establishing the exact generator swap
   `E_gen k ↔ F_gen k` under `cl55MinusToMat32`.
3. Unified `PinPlus55 := realSplitPin55` and `PinMinus55 := Pin55TopologicalGroups.PinMinus55`,
   the coordinate-swap isomorphism `pinMinusEquivPlus : PinMinus55 ≃* PinPlus55`,
   explicit caveats separating them from Mathlib's half-Pin `Cl55PinPlusMinusNative`,
   surjective 2-to-1 double covers onto `Clifford55.orthogonalGroup55`, twisted-adjoint
   reflection theorems, and faithful `32 × 32` matrix representations `pinPlus55MatRep` and
   `pinMinus55MatRep` inside `(MatStage 5)ˣ`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Clifford.Cl55TensorPinRealization

open scoped BigOperators Matrix Kronecker
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Clifford.Cl11TensorTower
open InfoGeometry.Clifford.TowerMatrix
open InfoGeometry.Clifford.Cl55WittCalibratedGamma
open InfoGeometry.Clifford.Cl55WittCalibratedRepresentation
open InfoGeometry.Canonical.Cl55WittCAR

/-! ## 1. `32 × 32` Tensor-Product Clifford Generators `E_gen` and `F_gen` -/

/-- Positive signature `32 × 32` Clifford generator `E_k = wittGamma (e_pos k)`. -/
def E_gen (k : Fin 5) : MatStage 5 := wittGamma (e_pos k)

/-- Negative signature `32 × 32` Clifford generator `F_k = wittGamma (f_neg k)`. -/
def F_gen (k : Fin 5) : MatStage 5 := wittGamma (f_neg k)

theorem E_gen_eq_creation_add_annihilation (k : Fin 5) :
    E_gen k = creation k + annihilation k :=
  wittGamma_e_pos k

theorem F_gen_eq_neg_creation_add_annihilation (k : Fin 5) :
    F_gen k = -creation k + annihilation k :=
  wittGamma_f_neg k

theorem E_gen_eq_gammaPlus (k : Fin 5) :
    E_gen k = InfoGeometry.Physics.Cl55SpinorCartanFock.gammaPlus k := by
  rw [E_gen_eq_creation_add_annihilation]
  rfl

theorem F_gen_eq_neg_gammaMinus (k : Fin 5) :
    F_gen k = -InfoGeometry.Physics.Cl55SpinorCartanFock.gammaMinus k := by
  rw [F_gen_eq_neg_creation_add_annihilation]
  change -creation k + annihilation k = -(creation k - annihilation k)
  abel

private lemma kronecker_neg_left {m n p q : Type*} (A : Matrix m n ℝ) (B : Matrix p q ℝ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  change (-A) i1 j1 * B i2 j2 = -(A i1 j1 * B i2 j2)
  simp

private lemma kronecker_neg_right {m n p q : Type*} (A : Matrix m n ℝ) (B : Matrix p q ℝ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  change A i1 j1 * (-B) i2 j2 = -(A i1 j1 * B i2 j2)
  simp

theorem jwStringWithBase_add (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    ∀ (n : ℕ) (k : Fin n),
      jwStringWithBase (A + B) n k = jwStringWithBase A n k + jwStringWithBase B n k
  | 0, k => Fin.elim0 k
  | n + 1, k => by
    by_cases h : (k : ℕ) < n
    · have hAB : jwStringWithBase (A + B) (n + 1) k =
          jwStringWithBase (A + B) n ⟨k, h⟩ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        dsimp [jwStringWithBase]; simp [h]; rfl
      have hA : jwStringWithBase A (n + 1) k =
          jwStringWithBase A n ⟨k, h⟩ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        dsimp [jwStringWithBase]; simp [h]; rfl
      have hB : jwStringWithBase B (n + 1) k =
          jwStringWithBase B n ⟨k, h⟩ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        dsimp [jwStringWithBase]; simp [h]; rfl
      rw [hAB, hA, hB, jwStringWithBase_add A B n ⟨k, h⟩]
      exact Matrix.add_kronecker _ _ _
    · have hAB : jwStringWithBase (A + B) (n + 1) k = globalChirality n ⊗ₖ (A + B) := by
        dsimp [jwStringWithBase]; simp [h]; rfl
      have hA : jwStringWithBase A (n + 1) k = globalChirality n ⊗ₖ A := by
        dsimp [jwStringWithBase]; simp [h]; rfl
      have hB : jwStringWithBase B (n + 1) k = globalChirality n ⊗ₖ B := by
        dsimp [jwStringWithBase]; simp [h]; rfl
      rw [hAB, hA, hB]
      exact Matrix.kronecker_add (globalChirality n) A B

theorem jwStringWithBase_neg (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ∀ (n : ℕ) (k : Fin n),
      jwStringWithBase (-A) n k = -jwStringWithBase A n k
  | 0, k => Fin.elim0 k
  | n + 1, k => by
    by_cases h : (k : ℕ) < n
    · have hneg : jwStringWithBase (-A) (n + 1) k =
          jwStringWithBase (-A) n ⟨k, h⟩ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        dsimp [jwStringWithBase]; simp [h]; rfl
      have hpos : jwStringWithBase A (n + 1) k =
          jwStringWithBase A n ⟨k, h⟩ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        dsimp [jwStringWithBase]; simp [h]; rfl
      rw [hneg, hpos, jwStringWithBase_neg A n ⟨k, h⟩]
      exact kronecker_neg_left _ _
    · have hneg : jwStringWithBase (-A) (n + 1) k = globalChirality n ⊗ₖ (-A) := by
        dsimp [jwStringWithBase]; simp [h]; rfl
      have hpos : jwStringWithBase A (n + 1) k = globalChirality n ⊗ₖ A := by
        dsimp [jwStringWithBase]; simp [h]; rfl
      rw [hneg, hpos]
      exact kronecker_neg_right _ _

theorem wittCreationBase_add_wittAnnihilationBase :
    wittCreationBase + wittAnnihilationBase = gamma_0_base := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [wittCreationBase, wittAnnihilationBase, gamma_0_base,
      InfoGeometry.Clifford.Cl11Matrix.J1]

theorem neg_wittCreationBase_add_wittAnnihilationBase :
    -wittCreationBase + wittAnnihilationBase = hestenesPhaseBase := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [wittCreationBase, wittAnnihilationBase, hestenesPhaseBase]

theorem E_gen_eq_jwString (k : Fin 5) :
    E_gen k = jwStringWithBase gamma_0_base 5 k := by
  rw [E_gen_eq_creation_add_annihilation]
  change jwStringWithBase wittCreationBase 5 k + jwStringWithBase wittAnnihilationBase 5 k = _
  rw [← jwStringWithBase_add, wittCreationBase_add_wittAnnihilationBase]

theorem F_gen_eq_jwString (k : Fin 5) :
    F_gen k = jwStringWithBase hestenesPhaseBase 5 k := by
  rw [F_gen_eq_neg_creation_add_annihilation]
  change -jwStringWithBase wittCreationBase 5 k + jwStringWithBase wittAnnihilationBase 5 k = _
  rw [← jwStringWithBase_neg, ← jwStringWithBase_add,
    neg_wittCreationBase_add_wittAnnihilationBase]

theorem jwStringWithBase_tensor_explicit (B : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 5) :
    jwStringWithBase B 5 k =
      match k with
      | 0 => (((((1 : MatStage 0) ⊗ₖ B) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₖ 1) ⊗ₖ 1) ⊗ₖ 1
      | 1 => (((((1 : MatStage 0) ⊗ₖ gamma_chiral_base) ⊗ₖ B) ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₖ 1) ⊗ₖ 1
      | 2 => (((((1 : MatStage 0) ⊗ₖ gamma_chiral_base) ⊗ₖ gamma_chiral_base) ⊗ₖ B) ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₖ 1
      | 3 => ((((1 : MatStage 0) ⊗ₖ gamma_chiral_base) ⊗ₖ gamma_chiral_base) ⊗ₖ
          gamma_chiral_base) ⊗ₖ B ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)
      | 4 => ((((1 : MatStage 0) ⊗ₖ gamma_chiral_base) ⊗ₖ gamma_chiral_base) ⊗ₖ
          gamma_chiral_base) ⊗ₖ gamma_chiral_base ⊗ₖ B := by
  fin_cases k <;>
    simp [jwStringWithBase, globalChirality, kronPow] <;>
    rfl

theorem E_gen_tensor_explicit (k : Fin 5) :
    E_gen k =
      match k with
      | 0 => (((((1 : MatStage 0) ⊗ₖ gamma_0_base) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₖ 1) ⊗ₖ 1) ⊗ₖ 1
      | 1 => (((((1 : MatStage 0) ⊗ₖ gamma_chiral_base) ⊗ₖ gamma_0_base) ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₖ 1) ⊗ₖ 1
      | 2 => (((((1 : MatStage 0) ⊗ₖ gamma_chiral_base) ⊗ₖ gamma_chiral_base) ⊗ₖ gamma_0_base) ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₖ 1
      | 3 => ((((1 : MatStage 0) ⊗ₖ gamma_chiral_base) ⊗ₖ gamma_chiral_base) ⊗ₖ
          gamma_chiral_base) ⊗ₖ gamma_0_base ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)
      | 4 => ((((1 : MatStage 0) ⊗ₖ gamma_chiral_base) ⊗ₖ gamma_chiral_base) ⊗ₖ
          gamma_chiral_base) ⊗ₖ gamma_chiral_base ⊗ₖ gamma_0_base := by
  rw [E_gen_eq_jwString, jwStringWithBase_tensor_explicit]

theorem F_gen_tensor_explicit (k : Fin 5) :
    F_gen k =
      match k with
      | 0 => (((((1 : MatStage 0) ⊗ₖ hestenesPhaseBase) ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₖ 1) ⊗ₖ 1) ⊗ₖ 1
      | 1 => (((((1 : MatStage 0) ⊗ₖ gamma_chiral_base) ⊗ₖ hestenesPhaseBase) ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₖ 1) ⊗ₖ 1
      | 2 => (((((1 : MatStage 0) ⊗ₖ gamma_chiral_base) ⊗ₖ gamma_chiral_base) ⊗ₖ
          hestenesPhaseBase) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₖ 1
      | 3 => ((((1 : MatStage 0) ⊗ₖ gamma_chiral_base) ⊗ₖ gamma_chiral_base) ⊗ₖ
          gamma_chiral_base) ⊗ₖ hestenesPhaseBase ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)
      | 4 => ((((1 : MatStage 0) ⊗ₖ gamma_chiral_base) ⊗ₖ gamma_chiral_base) ⊗ₖ
          gamma_chiral_base) ⊗ₖ gamma_chiral_base ⊗ₖ hestenesPhaseBase := by
  rw [F_gen_eq_jwString, jwStringWithBase_tensor_explicit]

theorem wittGamma_eq_sum_E_F (v : V55) :
    wittGamma v = ∑ k : Fin 5, (v.1 k • E_gen k + v.2 k • F_gen k) := by
  change (∑ k : Fin 5, gammaSite v k) = _
  apply Finset.sum_congr rfl
  intro k _
  rw [gammaSite, E_gen_eq_creation_add_annihilation, F_gen_eq_neg_creation_add_annihilation]
  module

@[simp] theorem E_gen_sq (k : Fin 5) : E_gen k * E_gen k = 1 := by
  rw [E_gen, wittGamma_square, Q55_e_pos]
  simp

@[simp] theorem F_gen_sq (k : Fin 5) : F_gen k * F_gen k = -1 := by
  rw [F_gen, wittGamma_square, Q55_f_neg]
  simp

theorem wittGamma_anticomm {u v : V55} (h : QuadraticMap.polar (⇑Q55) u v = 0) :
    wittGamma u * wittGamma v + wittGamma v * wittGamma u = 0 := by
  have h1 : wittGamma (u + v) * wittGamma (u + v) =
      wittGamma u * wittGamma u + (wittGamma u * wittGamma v + wittGamma v * wittGamma u) +
        wittGamma v * wittGamma v := by
    rw [map_add]
    noncomm_ring
  rw [wittGamma_square, wittGamma_square, wittGamma_square] at h1
  have hq : Q55 (u + v) = Q55 u + Q55 v := by
    have hp : QuadraticMap.polar (⇑Q55) u v = Q55 (u + v) - Q55 u - Q55 v := rfl
    rw [h] at hp
    linarith [hp]
  rw [hq, map_add] at h1
  have h2 : (algebraMap ℝ (MatStage 5) (Q55 u) + (wittGamma u * wittGamma v + wittGamma v * wittGamma u) +
      algebraMap ℝ (MatStage 5) (Q55 v)) -
      (algebraMap ℝ (MatStage 5) (Q55 u) + algebraMap ℝ (MatStage 5) (Q55 v)) = 0 :=
    sub_eq_zero.mpr h1.symm
  abel_nf at h2
  exact h2

theorem E_gen_anticomm {i j : Fin 5} (hij : i ≠ j) :
    E_gen i * E_gen j + E_gen j * E_gen i = 0 := by
  apply wittGamma_anticomm
  have h0 : ∀ k : Fin 5, ((if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0)) ^ 2 =
      (if k = i then 1 else 0) ^ 2 + (if k = j then 1 else 0) ^ 2 := by
    intro k
    by_cases hki : k = i <;> by_cases hkj : k = j
    · exact absurd (hki.symm.trans hkj) hij
    · simp [hki, hij]
    · simp [hkj, hij.symm]
    · simp [hki, hkj]
  simp only [QuadraticMap.polar, Q55_apply, Pi.add_apply, Prod.fst_add, Prod.snd_add, e_pos]
  simp [h0, Finset.sum_add_distrib]

theorem F_gen_anticomm {i j : Fin 5} (hij : i ≠ j) :
    F_gen i * F_gen j + F_gen j * F_gen i = 0 := by
  apply wittGamma_anticomm
  have h0 : ∀ k : Fin 5, ((if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0)) ^ 2 =
      (if k = i then 1 else 0) ^ 2 + (if k = j then 1 else 0) ^ 2 := by
    intro k
    by_cases hki : k = i <;> by_cases hkj : k = j
    · exact absurd (hki.symm.trans hkj) hij
    · simp [hki, hij]
    · simp [hkj, hij.symm]
    · simp [hki, hkj]
  simp only [QuadraticMap.polar, Q55_apply, Pi.add_apply, Prod.fst_add, Prod.snd_add, f_neg]
  simp [h0, Finset.sum_add_distrib]

theorem E_gen_F_gen_anticomm (i j : Fin 5) :
    E_gen i * F_gen j + F_gen j * E_gen i = 0 := by
  apply wittGamma_anticomm
  simp [QuadraticMap.polar, Q55_apply, e_pos, f_neg]

/-! ## 2. `SpinorMatrix 5 ↔ MatStage 5` and `Cl^±(5, 5) ≃ₐ[ℝ] MatStage 5` -/

/-- Algebra equivalence between `SpinorRep.SpinorMatrix 5` and `MatStage 5`. -/
def spinorMatrixToMatStage : InfoGeometry.Clifford.SpinorRep.SpinorMatrix 5 ≃ₐ[ℝ] MatStage 5 :=
  cl55SpinorAlgEquiv.symm.trans cl55WittAlgEquiv

theorem spinorMatrixToMatStage_apply_spinorRep (x : Cl55) :
    spinorMatrixToMatStage (cl55SpinorRepresentation x) = cl55WittRepresentation x := by
  change cl55WittAlgEquiv (cl55SpinorAlgEquiv.symm (cl55SpinorRepresentation x)) =
    cl55WittRepresentation x
  rw [← cl55SpinorAlgEquiv_toAlgHom_eq_representation]
  simp

/-- Real Clifford algebra equivalence `Cl^+(5, 5) := Cl55 ≃ₐ[ℝ] MatStage 5`. -/
def cl55PlusToMat32 : Cl55 ≃ₐ[ℝ] MatStage 5 := cl55WittAlgEquiv

@[simp] theorem cl55PlusToMat32_ι (v : V55) :
    cl55PlusToMat32 (ι55 v) = wittGamma v :=
  cl55WittRepresentation_ι v

@[simp] theorem cl55PlusToMat32_e_pos (k : Fin 5) :
    cl55PlusToMat32 (ι55 (e_pos k)) = E_gen k := by
  simp [E_gen]

@[simp] theorem cl55PlusToMat32_f_neg (k : Fin 5) :
    cl55PlusToMat32 (ι55 (f_neg k)) = F_gen k := by
  simp [F_gen]

theorem oppositeToPlus_eq_cl55OppositeToQ55 :
    InfoGeometry.Topology.Pin55TopologicalGroups.oppositeToPlus =
      InfoGeometry.Clifford.Clifford55PinPlusMinusNative.cl55OppositeToQ55 := by
  apply AlgEquiv.ext
  intro x
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι v =>
    change InfoGeometry.Topology.Pin55TopologicalGroups.oppositeToPlus
        (CliffordAlgebra.ι InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite v) =
      InfoGeometry.Clifford.Clifford55PinPlusMinusNative.cl55OppositeToQ55
        (CliffordAlgebra.ι InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite v)
    rw [InfoGeometry.Clifford.Clifford55PinPlusMinusNative.cl55OppositeToQ55_ι]
    change CliffordAlgebra.map
        InfoGeometry.Topology.Pin55TopologicalGroups.oppositeToPlusIsometry.toIsometry
        (CliffordAlgebra.ι InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite v) = _
    rw [CliffordAlgebra.map_apply_ι]
    rfl
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- Opposite-signature Clifford algebra equivalence `Cl^-(5, 5) ≃ₐ[ℝ] MatStage 5`,
realizing the exact generator swap `E_gen k ↔ F_gen k`. -/
def cl55MinusToMat32 :
    InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Cl55Opposite ≃ₐ[ℝ] MatStage 5 :=
  InfoGeometry.Topology.Pin55TopologicalGroups.oppositeToPlus.trans cl55PlusToMat32

@[simp] theorem cl55MinusToMat32_ι (v : V55) :
    cl55MinusToMat32
        (CliffordAlgebra.ι InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite v) =
      wittGamma (InfoGeometry.Clifford.Clifford55PinPlusMinusNative.swap55 v) := by
  change cl55PlusToMat32
      (InfoGeometry.Topology.Pin55TopologicalGroups.oppositeToPlus
        (CliffordAlgebra.ι InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite v)) = _
  rw [oppositeToPlus_eq_cl55OppositeToQ55,
    InfoGeometry.Clifford.Clifford55PinPlusMinusNative.cl55OppositeToQ55_ι,
    cl55PlusToMat32_ι]

theorem swap55_e_pos (k : Fin 5) :
    InfoGeometry.Clifford.Clifford55PinPlusMinusNative.swap55 (e_pos k) = f_neg k := by
  ext i <;> rfl

theorem swap55_f_neg (k : Fin 5) :
    InfoGeometry.Clifford.Clifford55PinPlusMinusNative.swap55 (f_neg k) = e_pos k := by
  ext i <;> rfl

@[simp] theorem cl55MinusToMat32_e_pos (k : Fin 5) :
    cl55MinusToMat32
        (CliffordAlgebra.ι InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite
          (e_pos k)) = F_gen k := by
  rw [cl55MinusToMat32_ι, swap55_e_pos]
  rfl

@[simp] theorem cl55MinusToMat32_f_neg (k : Fin 5) :
    cl55MinusToMat32
        (CliffordAlgebra.ι InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite
          (f_neg k)) = E_gen k := by
  rw [cl55MinusToMat32_ι, swap55_f_neg]
  rfl

/-! ## 3. Unified `Pin^±(5, 5)` Double Covers, Native Half-Pin Caveats, and `32 × 32` Reps -/

/-- Canonical full real split `Pin^+(5, 5)` subgroup inside `Cl55ˣ`. -/
@[reducible] def PinPlus55 : Subgroup Cl55ˣ := realSplitPin55

/-- Canonical full real split `Pin^-(5, 5)` subgroup inside `Cl55Oppositeˣ`. -/
@[reducible] def PinMinus55 :
    Subgroup InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Cl55Oppositeˣ :=
  InfoGeometry.Topology.Pin55TopologicalGroups.PinMinus55

/-- Coordinate-swap group isomorphism `Pin^-(5, 5) ≃* Pin^+(5, 5)`. -/
def pinMinusEquivPlus : PinMinus55 ≃* PinPlus55 :=
  InfoGeometry.Topology.Pin55TopologicalGroups.pinMinus55EquivPlus

theorem nativePinPlus55_excludes_e_pos (i : Fin 5) :
    (∃ g : PinPlus55, ((g : Cl55ˣ) : Cl55) = ι55 (e_pos i)) ∧
      ι55 (e_pos i) ∉ InfoGeometry.Clifford.Clifford55PinPlusMinusNative.PinPlus55 := by
  refine ⟨⟨⟨normalizedVectorUnit (e_pos i) (by rw [Q55_e_pos]; exact isUnit_one),
      normalizedVectorUnit_mem_realSplitPin (e_pos i) (Or.inl (Q55_e_pos i))
        (by rw [Q55_e_pos]; exact isUnit_one)⟩,
      normalizedVectorUnit_coe (e_pos i) (by rw [Q55_e_pos]; exact isUnit_one)⟩, ?_⟩
  exact e_pos_not_mem_pin55 i

theorem nativePinMinus55_excludes_f_neg (i : Fin 5) :
    (∃ g : PinMinus55,
        ((g : InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Cl55Oppositeˣ) :
          InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Cl55Opposite) =
          CliffordAlgebra.ι InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite
            (f_neg i)) ∧
      CliffordAlgebra.ι InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite (f_neg i) ∉
        InfoGeometry.Clifford.Clifford55PinPlusMinusNative.PinMinus55 := by
  have hQopp : InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite (f_neg i) = 1 := by
    rw [InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite_apply, Q55_f_neg]
    ring
  have hsq :
      CliffordAlgebra.ι InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite (f_neg i) *
        CliffordAlgebra.ι InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite
          (f_neg i) = 1 := by
    rw [CliffordAlgebra.ι_sq_scalar, hQopp, map_one]
  let u : InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Cl55Oppositeˣ :=
    ⟨CliffordAlgebra.ι InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite (f_neg i),
      CliffordAlgebra.ι InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite (f_neg i),
      hsq, hsq⟩
  have hu_mem : u ∈ PinMinus55 := by
    change InfoGeometry.Topology.Pin55TopologicalGroups.oppositeUnitsToPlus u ∈ realSplitPin55
    have heq :
        InfoGeometry.Topology.Pin55TopologicalGroups.oppositeUnitsToPlus u =
          normalizedVectorUnit (e_pos i) (by rw [Q55_e_pos]; exact isUnit_one) := by
      apply Units.ext
      simp only [InfoGeometry.Topology.Pin55TopologicalGroups.oppositeUnitsToPlus,
        Units.coe_map, u]
      change InfoGeometry.Topology.Pin55TopologicalGroups.oppositeToPlus
          (CliffordAlgebra.ι InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite
            (f_neg i)) = ι55 (e_pos i)
      rw [oppositeToPlus_eq_cl55OppositeToQ55,
        InfoGeometry.Clifford.Clifford55PinPlusMinusNative.cl55OppositeToQ55_ι, swap55_f_neg]
    rw [heq]
    exact normalizedVectorUnit_mem_realSplitPin (e_pos i) (Or.inl (Q55_e_pos i))
      (by rw [Q55_e_pos]; exact isUnit_one)
  refine ⟨⟨⟨u, hu_mem⟩, rfl⟩, ?_⟩
  intro hmem
  have hunit :
      star (CliffordAlgebra.ι InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite
          (f_neg i)) *
        CliffordAlgebra.ι InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite
          (f_neg i) = 1 :=
    pinGroup.star_mul_self_of_mem hmem
  rw [CliffordAlgebra.star_ι, neg_mul, CliffordAlgebra.ι_sq_scalar, hQopp, map_one] at hunit
  have hcontra : (-1 : ℝ) = 1 := by
    apply (algebraMap ℝ InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Cl55Opposite).injective
    simpa only [map_neg, map_one] using hunit
  norm_num at hcontra

/-- Double cover `Pin^+(5, 5) →* Clifford55.orthogonalGroup55`. -/
def pinPlus55Cover : PinPlus55 →* orthogonalGroup55 :=
  realSplitPinOrthogonalCover

theorem pinPlus55Cover_surjective : Function.Surjective pinPlus55Cover :=
  realSplitPinOrthogonalCover_surjective

theorem pinPlus55Cover_ker : pinPlus55Cover.ker = realSplitPinSignSubgroup :=
  realSplitPinOrthogonalCover_kernel_eq_signSubgroup

/-- Double cover `Pin^-(5, 5) →* Clifford55.orthogonalGroup55` via `pinMinusEquivPlus`. -/
def pinMinus55Cover : PinMinus55 →* orthogonalGroup55 :=
  pinPlus55Cover.comp pinMinusEquivPlus.toMonoidHom

theorem pinMinus55Cover_surjective : Function.Surjective pinMinus55Cover :=
  pinPlus55Cover_surjective.comp pinMinusEquivPlus.surjective

theorem pinMinus55Cover_ker_iff (g : PinMinus55) :
    g ∈ pinMinus55Cover.ker ↔
      (g : InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Cl55Oppositeˣ) = 1 ∨
      (g : InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Cl55Oppositeˣ) = -1 := by
  rw [pinMinus55Cover, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← MonoidHom.mem_ker, pinPlus55Cover_ker]
  change (((pinMinusEquivPlus g : PinPlus55) : Cl55ˣ) = 1 ∨
      ((pinMinusEquivPlus g : PinPlus55) : Cl55ˣ) = -1) ↔ _
  have hcoe : ((pinMinusEquivPlus g : PinPlus55) : Cl55ˣ) =
      InfoGeometry.Topology.Pin55TopologicalGroups.oppositeUnitsToPlus
        (g : InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Cl55Oppositeˣ) :=
    InfoGeometry.Topology.Pin55TopologicalGroups.pinMinus55ToPlus_coe g
  rw [hcoe]
  have hinj : Function.Injective
      InfoGeometry.Topology.Pin55TopologicalGroups.oppositeUnitsToPlus := by
    intro x y hxy
    apply Units.ext
    apply InfoGeometry.Topology.Pin55TopologicalGroups.oppositeToPlus.injective
    simpa [InfoGeometry.Topology.Pin55TopologicalGroups.oppositeUnitsToPlus] using
      congrArg (fun u : Cl55ˣ => (u : Cl55)) hxy
  constructor
  · rintro (h | h)
    · left
      apply hinj
      simpa using h
    · right
      apply hinj
      simpa [InfoGeometry.Topology.Pin55TopologicalGroups.oppositeUnitsToPlus] using h
  · rintro (h | h)
    · left; rw [h, map_one]
    · right; rw [h]; apply Units.ext; simp [InfoGeometry.Topology.Pin55TopologicalGroups.oppositeUnitsToPlus]

theorem realSplitPin_twistedAdj_reflection_unit (n v : V55)
    (hn : Q55 n = 1 ∨ Q55 n = -1) (g : PinPlus55) (hg : ((g : Cl55ˣ) : Cl55) = ι55 n) :
    realSplitPinTwistedAdj g v =
      ι55 (v - (QuadraticMap.polar (⇑Q55) v n / Q55 n) • n) := by
  have hunit : IsUnit (Q55 n) := by
    rcases hn with h | h <;> rw [h]
    · exact isUnit_one
    · exact isUnit_one.neg
  have hne : Q55 n ≠ 0 := hunit.ne_zero
  have hg_eq : g = ⟨normalizedVectorUnit n hunit,
      normalizedVectorUnit_mem_realSplitPin n hn hunit⟩ := by
    apply Subtype.ext
    apply Units.ext
    rw [hg, normalizedVectorUnit_coe]
  rw [hg_eq, ← realSplitPinTwistedAction_apply_ι,
    normalizedVector_action_apply_ι n v hn hunit,
    normalizedVectorReflection_eq_quadraticReflection n hn hunit]
  simp only [LinearEquiv.coe_coe, quadraticReflection_apply]

theorem realSplitPin_twistedAdj_reflection_anisotropic (n v : V55) (hn : Q55 n ≠ 0) :
    ∃ g : PinPlus55,
      realSplitPinTwistedAdj g v =
        ι55 (v - (QuadraticMap.polar (⇑Q55) v n / Q55 n) • n) ∧
      pinPlus55Cover g = orthogonalGroup55FromIsometry (quadraticReflectionIsometry n hn) := by
  obtain ⟨c, hc, hnorm⟩ := exists_normalized_scalar n hn
  have hunit : IsUnit (Q55 (c • n)) := by
    rcases hnorm with h | h <;> rw [h]
    · exact isUnit_one
    · exact isUnit_one.neg
  have hcn_ne : Q55 (c • n) ≠ 0 := hunit.ne_zero
  let g : PinPlus55 :=
    ⟨normalizedVectorUnit (c • n) hunit,
      normalizedVectorUnit_mem_realSplitPin (c • n) hnorm hunit⟩
  refine ⟨g, ?_, ?_⟩
  · have h1 := realSplitPin_twistedAdj_reflection_unit (c • n) v hnorm g
      (normalizedVectorUnit_coe (c • n) hunit)
    have hscale := congrArg (fun φ : V55 ≃ₗ[ℝ] V55 => ι55 (φ v))
      (quadraticReflection_smul c hc n hn)
    simp only [quadraticReflection_apply] at hscale
    rw [h1, hscale]
  · change realSplitPinOrthogonalAction g =
      orthogonalGroup55FromIsometry (quadraticReflectionIsometry n hn)
    rw [normalizedVector_orthogonalAction_eq_quadraticReflection (c • n) hnorm hunit]
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact congrArg (fun φ : V55 ≃ₗ[ℝ] V55 => φ x) (quadraticReflection_smul c hc n hn)

/-- Faithful `32 × 32` matrix representation of `Pin^+(5, 5)` inside `(MatStage 5)ˣ`. -/
def pinPlus55MatRep : PinPlus55 →* (MatStage 5)ˣ :=
  (Units.map cl55PlusToMat32.toRingEquiv.toMonoidHom).comp PinPlus55.subtype

theorem pinPlus55MatRep_injective : Function.Injective pinPlus55MatRep := by
  intro g₁ g₂ h
  apply Subtype.ext
  apply Units.ext
  apply cl55PlusToMat32.injective
  have hc := congrArg (fun u : (MatStage 5)ˣ => (u : MatStage 5)) h
  simpa [pinPlus55MatRep] using hc

theorem pinPlus55MatRep_eq_spinor (g : PinPlus55) :
    pinPlus55MatRep g =
      Units.map spinorMatrixToMatStage.toRingEquiv.toMonoidHom
        (realSplitPinSpinorUnitRepresentation g) := by
  apply Units.ext
  change cl55PlusToMat32 ((g : Cl55ˣ) : Cl55) =
    spinorMatrixToMatStage ((realSplitPinSpinorUnitRepresentation g : (InfoGeometry.Clifford.SpinorRep.SpinorMatrix 5)ˣ) :
      InfoGeometry.Clifford.SpinorRep.SpinorMatrix 5)
  rw [realSplitPinSpinorUnitRepresentation_coe]
  exact (spinorMatrixToMatStage_apply_spinorRep ((g : Cl55ˣ) : Cl55)).symm

theorem pinPlus55MatRep_twistedAdj_ι (g : PinPlus55) (v : V55) :
    cl55PlusToMat32 (CliffordAlgebra.involute ((g : Cl55ˣ) : Cl55)) *
        cl55PlusToMat32 (ι55 v) * ((pinPlus55MatRep g)⁻¹ : (MatStage 5)ˣ) =
      cl55PlusToMat32 (ι55 ((pinPlus55Cover g).1 v)) := by
  have hinv : (((pinPlus55MatRep g)⁻¹ : (MatStage 5)ˣ) : MatStage 5) =
      cl55PlusToMat32 (↑((g : Cl55ˣ)⁻¹) : Cl55) := by
    have hmap : (pinPlus55MatRep g)⁻¹ =
        Units.map cl55PlusToMat32.toRingEquiv.toMonoidHom ((g : Cl55ˣ)⁻¹) := by
      rw [← map_inv]
      rfl
    rw [hmap]
    rfl
  rw [hinv, ← map_mul, ← map_mul]
  change cl55PlusToMat32 (realSplitPinTwistedAdj g v) =
    cl55PlusToMat32 (ι55 ((pinPlus55Cover g).1 v))
  congr 1
  exact (realSplitPinTwistedAction_apply_ι g v).symm

/-- Faithful `32 × 32` matrix representation of `Pin^-(5, 5)` inside `(MatStage 5)ˣ`,
sending `ι_opp (e_pos k) ↦ F_gen k` and `ι_opp (f_neg k) ↦ E_gen k`. -/
def pinMinus55MatRep : PinMinus55 →* (MatStage 5)ˣ :=
  (Units.map cl55MinusToMat32.toRingEquiv.toMonoidHom).comp PinMinus55.subtype

theorem pinMinus55MatRep_eq_pinPlus55MatRep (g : PinMinus55) :
    pinMinus55MatRep g = pinPlus55MatRep (pinMinusEquivPlus g) := by
  apply Units.ext
  rfl

theorem pinMinus55MatRep_injective : Function.Injective pinMinus55MatRep := by
  intro g₁ g₂ h
  rw [pinMinus55MatRep_eq_pinPlus55MatRep, pinMinus55MatRep_eq_pinPlus55MatRep] at h
  exact pinMinusEquivPlus.injective (pinPlus55MatRep_injective h)

theorem pinMinus55MatRep_e_pos (k : Fin 5) :
    ∃ g : PinMinus55, ((pinMinus55MatRep g : (MatStage 5)ˣ) : MatStage 5) = F_gen k := by
  let gPlus : PinPlus55 :=
    ⟨normalizedVectorUnit (f_neg k) (by rw [Q55_f_neg]; exact isUnit_one.neg),
      normalizedVectorUnit_mem_realSplitPin (f_neg k) (Or.inr (Q55_f_neg k))
        (by rw [Q55_f_neg]; exact isUnit_one.neg)⟩
  refine ⟨pinMinusEquivPlus.symm gPlus, ?_⟩
  rw [pinMinus55MatRep_eq_pinPlus55MatRep, pinMinusEquivPlus.apply_symm_apply]
  change cl55PlusToMat32 ((gPlus : Cl55ˣ) : Cl55) = F_gen k
  have hcoe : ((gPlus : Cl55ˣ) : Cl55) = ι55 (f_neg k) :=
    normalizedVectorUnit_coe (f_neg k) (by rw [Q55_f_neg]; exact isUnit_one.neg)
  rw [hcoe, cl55PlusToMat32_f_neg]

theorem pinMinus55MatRep_f_neg (k : Fin 5) :
    ∃ g : PinMinus55, ((pinMinus55MatRep g : (MatStage 5)ˣ) : MatStage 5) = E_gen k := by
  let gPlus : PinPlus55 :=
    ⟨normalizedVectorUnit (e_pos k) (by rw [Q55_e_pos]; exact isUnit_one),
      normalizedVectorUnit_mem_realSplitPin (e_pos k) (Or.inl (Q55_e_pos k))
        (by rw [Q55_e_pos]; exact isUnit_one)⟩
  refine ⟨pinMinusEquivPlus.symm gPlus, ?_⟩
  rw [pinMinus55MatRep_eq_pinPlus55MatRep, pinMinusEquivPlus.apply_symm_apply]
  change cl55PlusToMat32 ((gPlus : Cl55ˣ) : Cl55) = E_gen k
  have hcoe : ((gPlus : Cl55ˣ) : Cl55) = ι55 (e_pos k) :=
    normalizedVectorUnit_coe (e_pos k) (by rw [Q55_e_pos]; exact isUnit_one)
  rw [hcoe, cl55PlusToMat32_e_pos]

private lemma oppositeToPlus_involute (x : InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Cl55Opposite) :
    InfoGeometry.Topology.Pin55TopologicalGroups.oppositeToPlus
        (CliffordAlgebra.involute (Q := InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite) x) =
      CliffordAlgebra.involute (InfoGeometry.Topology.Pin55TopologicalGroups.oppositeToPlus x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι v =>
    have hι : InfoGeometry.Topology.Pin55TopologicalGroups.oppositeToPlus
        (CliffordAlgebra.ι InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite v) =
        ι55 (InfoGeometry.Clifford.Clifford55PinPlusMinusNative.swap55 v) := by
      rw [oppositeToPlus_eq_cl55OppositeToQ55,
        InfoGeometry.Clifford.Clifford55PinPlusMinusNative.cl55OppositeToQ55_ι]
    rw [CliffordAlgebra.involute_ι, map_neg, hι, CliffordAlgebra.involute_ι]
  | mul a b ha hb => simp [map_mul, ha, hb]
  | add a b ha hb => simp [map_add, ha, hb]

theorem pinMinus55MatRep_twistedAdj_ι (g : PinMinus55) (v : V55) :
    cl55MinusToMat32
        (CliffordAlgebra.involute (Q := InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite)
          ((g : InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Cl55Oppositeˣ) :
            InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Cl55Opposite)) *
      cl55MinusToMat32
        (CliffordAlgebra.ι InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite v) *
      ((pinMinus55MatRep g)⁻¹ : (MatStage 5)ˣ) =
    cl55MinusToMat32
      (CliffordAlgebra.ι InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite
        (InfoGeometry.Clifford.Clifford55PinPlusMinusNative.swap55
          ((pinMinus55Cover g).1
            (InfoGeometry.Clifford.Clifford55PinPlusMinusNative.swap55 v)))) := by
  let w := InfoGeometry.Clifford.Clifford55PinPlusMinusNative.swap55 v
  have h1 :
      cl55MinusToMat32
          (CliffordAlgebra.involute
            (Q := InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite)
            ((g : InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Cl55Oppositeˣ) :
              InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Cl55Opposite)) =
        cl55PlusToMat32 (CliffordAlgebra.involute ((pinMinusEquivPlus g : Cl55ˣ) : Cl55)) := by
    change cl55PlusToMat32 (InfoGeometry.Topology.Pin55TopologicalGroups.oppositeToPlus _) = _
    congr 1
    rw [oppositeToPlus_involute]
    rfl
  rw [h1, cl55MinusToMat32_ι, pinMinus55MatRep_eq_pinPlus55MatRep, cl55MinusToMat32_ι]
  have hswap : InfoGeometry.Clifford.Clifford55PinPlusMinusNative.swap55
      (InfoGeometry.Clifford.Clifford55PinPlusMinusNative.swap55
        ((pinMinus55Cover g).1 w)) = (pinMinus55Cover g).1 w := by
    ext i <;> rfl
  rw [hswap]
  simpa [w, cl55PlusToMat32_ι, pinMinus55Cover] using
    pinPlus55MatRep_twistedAdj_ι (pinMinusEquivPlus g) w

end InfoGeometry.Clifford.Cl55TensorPinRealization
end noncomputable section

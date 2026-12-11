/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.Z2GradedKoszulTensor
import InfoGeometry.Algebra.FiniteSuperTensorKoszul
import InfoGeometry.Algebra.SupergradedBracket
import InfoGeometry.Clifford.Cl55TensorPinRealization
import InfoGeometry.Clifford.Cl55FockSupergradedRepresentation
import InfoGeometry.Clifford.Cl55SpinBivectorLieBridge
import InfoGeometry.Clifford.ConformalLieAlgebra55
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# `ℤ₂`-Graded Koszul Superalgebra vs Even Bosonic `ℤ`-Gradings on `Cl(5, 5)`

This module implements the Milestone M5 bridge (`lean/InfoGeometry/Clifford/Cl55KoszulSuperalgebraBridge.lean`)
unifying all `(5, 5)` carriers (`Cl55`, `(Cl11KoszulTower 5).Carrier`, `Clsplit 5`,
`SpinorMatrix 5`, `MatStage 5`, and `Module.End ℝ SCoord`) and separating the `ZMod 2`
Koszul superalgebra structure from purely even bosonic `ℤ`-gradings on `so(5, 5) ≤ Cl^0(5, 5)`.

## Main Contents
1. **Calibrated `Cl55 ≃ₐ[ℝ] (Cl11KoszulTower 5).Carrier` & Carrier Equivalences**:
   Direct construction of `cl55ToKoszulTower` from `towerSiteEmbed 5`, `CliffordAlgebra.lift Q55`,
   `IsSimpleRing Cl55`, and `finrank = 1024`, exposing `@[simp]` generator maps, two-way
   `ZMod 2`-grading preservation (`evenOdd Q55 i ↔ (Cl11KoszulTower 5).grading i`), and
   composite `AlgEquiv`s across all six `(5, 5)` carriers.
2. **Named Generators & Exact `ZMod 2` Koszul Superbracket Table**:
   `E55`, `F55`, `H55 := (1 / 2 : ℝ) • (F55 k * E55 k)`, `EKoszul`, `FKoszul`, `HKoszul`,
   `H32_op := (1 / 2 : ℝ) • (F_gen k * E_gen k)`, and Fock counterparts, with explicit sign
   identities (`H55 k = -mixedGenerator55 k k`, `cl55PlusToMat32 (H55 k) = H32_op k = -H k`),
   the full `SupergradedBracket.superBracket` table transported across all carriers,
   `superBracket_jacobi`, and a bridge to `FiniteSuperTensorKoszul.oddOddKoszulTensorMatrix`.
3. **`so(5, 5) ≤ Cl^0(5, 5)` & Separation from Even Bosonic `ℤ`-Gradings**:
   Proof of `soLieAlgebra_le_even`, reduction of `superBracket` on `so(5, 5)` to the ordinary
   Lie commutator (`soLieAlgebra_superBracket_eq_commutator`), trace obstruction to anticommutator
   closure, `gradeSpaceEven_val_mem_even` with explicit `±1`-graded witnesses `u5 * w3`, `v5 * w3`
   in `soNN 5 ≤ even (Qsplit 5)`, containment `soLieAlgebra Q55 ≤ cl55GradeSubmodule (-2) ⊔ 0 ⊔ 2`,
   and the exact identification `cl55ToSplitCl55 (H55 0 + H55 1) = ConformalLieAlgebra55.D`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Clifford.Cl55KoszulSuperalgebraBridge

open scoped BigOperators DirectSum Matrix Kronecker TensorProduct
open InfoGeometry.Algebra.SupergradedBracket
open InfoGeometry.Algebra.SupermatrixKoszul
open InfoGeometry.Algebra.Z2GradedKoszulTensor
open InfoGeometry.Algebra.FiniteSuperTensorKoszul
open InfoGeometry.Clifford.Cl11Matrix
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Clifford.Cl11TensorTower
open InfoGeometry.Clifford.Cl55WittCalibratedGamma
open InfoGeometry.Clifford.Cl55WittCalibratedRepresentation
open InfoGeometry.Clifford.Cl55TensorPinRealization
open InfoGeometry.Clifford.Cl55FockMatrixIntertwiner
open InfoGeometry.Clifford.Cl55FockSupergradedRepresentation
open InfoGeometry.Clifford.Cl55SpinBivectorImage
open InfoGeometry.Clifford.Cl55SpinBivectorLieBridge
open InfoGeometry.CliffordTower
open InfoGeometry.Clifford.ClNN
open InfoGeometry.Clifford.ConformalLieAlgebra55
open InfoGeometry.Canonical.ConformalFiveGradeInversion
open InfoGeometry.Canonical.Cl55WittCAR
open InfoGeometry.Canonical.SplitCliffordTensorBridge
open InfoGeometry.OperatorAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem zmod2_eq_zero_or_one (i : ZMod 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem algEquiv_map_superBracket {A B : Type} [Ring A] [Ring B]
    [Algebra ℝ A] [Algebra ℝ B] (e : A ≃ₐ[ℝ] B) (px py : Bool) (x y : A) :
    superBracket px py (e x) (e y) = e (superBracket px py x y) :=
  (map_superBracket e.toRingHom px py x y).symm

/-! ## Section 1: Calibrated `Cl55 ≃ₐ[ℝ] (Cl11KoszulTower 5).Carrier` & Carrier Equivalences -/

/-- Site-`k` positive orthonormal `Cl(1, 1)` generator in `(Cl11KoszulTower 5).Carrier`. -/
def EKoszul (k : Fin 5) : (Cl11KoszulTower 5).Carrier :=
  towerSiteEmbed 5 k (CliffordAlgebra.ι q11 (1, 0))

/-- Site-`k` negative orthonormal `Cl(1, 1)` generator in `(Cl11KoszulTower 5).Carrier`. -/
def FKoszul (k : Fin 5) : (Cl11KoszulTower 5).Carrier :=
  towerSiteEmbed 5 k (CliffordAlgebra.ι q11 (0, 1))

/-- Site-`k` Cartan generator `(1 / 2) • (F_k * E_k)` in `(Cl11KoszulTower 5).Carrier`. -/
def HKoszul (k : Fin 5) : (Cl11KoszulTower 5).Carrier :=
  (1 / 2 : ℝ) • (FKoszul k * EKoszul k)

theorem EKoszul_mem_odd (k : Fin 5) :
    EKoszul k ∈ (Cl11KoszulTower 5).grading 1 :=
  towerSiteEmbed_mem_grade 5 k 1 (CliffordAlgebra.ι_mem_evenOdd_one q11 (1, 0))

theorem FKoszul_mem_odd (k : Fin 5) :
    FKoszul k ∈ (Cl11KoszulTower 5).grading 1 :=
  towerSiteEmbed_mem_grade 5 k 1 (CliffordAlgebra.ι_mem_evenOdd_one q11 (0, 1))

theorem HKoszul_mem_even (k : Fin 5) :
    HKoszul k ∈ (Cl11KoszulTower 5).grading 0 := by
  dsimp [HKoszul]
  refine Submodule.smul_mem _ _ ?_
  have hmul : FKoszul k * EKoszul k ∈ (Cl11KoszulTower 5).grading ((1 : ZMod 2) + 1) :=
    SetLike.GradedMul.mul_mem (FKoszul_mem_odd k) (EKoszul_mem_odd k)
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rwa [h11] at hmul

@[simp] theorem EKoszul_sq (k : Fin 5) :
    EKoszul k * EKoszul k = 1 := by
  dsimp [EKoszul]
  rw [← map_mul, CliffordAlgebra.ι_sq_scalar]
  have hq : q11 (1, 0) = 1 := by simp
  rw [hq, map_one, map_one]

@[simp] theorem FKoszul_sq (k : Fin 5) :
    FKoszul k * FKoszul k = -1 := by
  dsimp [FKoszul]
  rw [← map_mul, CliffordAlgebra.ι_sq_scalar]
  have hq : q11 (0, 1) = -1 := by simp
  rw [hq, map_neg, map_one, map_neg, map_one]

theorem EKoszul_anticomm {i j : Fin 5} (hij : i ≠ j) :
    EKoszul i * EKoszul j + EKoszul j * EKoszul i = 0 :=
  towerSiteEmbed_distinct_anticomm 5 hij
    (CliffordAlgebra.ι_mem_evenOdd_one q11 (1, 0))
    (CliffordAlgebra.ι_mem_evenOdd_one q11 (1, 0))

theorem FKoszul_anticomm {i j : Fin 5} (hij : i ≠ j) :
    FKoszul i * FKoszul j + FKoszul j * FKoszul i = 0 :=
  towerSiteEmbed_distinct_anticomm 5 hij
    (CliffordAlgebra.ι_mem_evenOdd_one q11 (0, 1))
    (CliffordAlgebra.ι_mem_evenOdd_one q11 (0, 1))

theorem EKoszul_FKoszul_anticomm (i j : Fin 5) :
    EKoszul i * FKoszul j + FKoszul j * EKoszul i = 0 := by
  by_cases hij : i = j
  · subst j
    dsimp [EKoszul, FKoszul]
    rw [← map_mul (towerSiteEmbed 5 i), ← map_mul (towerSiteEmbed 5 i),
      ← map_add (towerSiteEmbed 5 i), CliffordAlgebra.ι_mul_ι_add_swap]
    have hpol : QuadraticMap.polar q11 (1, 0) (0, 1) = 0 := by
      simp [QuadraticMap.polar, q11_apply]
    rw [hpol, map_zero, map_zero]
  · exact towerSiteEmbed_distinct_anticomm 5 hij
      (CliffordAlgebra.ι_mem_evenOdd_one q11 (1, 0))
      (CliffordAlgebra.ι_mem_evenOdd_one q11 (0, 1))

theorem EKoszul_add_FKoszul_eq_two_smul_towerFermionB (k : Fin 5) :
    EKoszul k + FKoszul k = (2 : ℝ) • towerFermionB 5 k := by
  dsimp [EKoszul, FKoszul, towerFermionB, cl11B]
  rw [map_smul, map_add, smul_smul]
  norm_num

theorem EKoszul_sub_FKoszul_eq_two_smul_towerFermionBDag (k : Fin 5) :
    EKoszul k - FKoszul k = (2 : ℝ) • towerFermionBDag 5 k := by
  dsimp [EKoszul, FKoszul, towerFermionBDag, cl11BDag]
  rw [map_smul, map_sub, smul_smul]
  norm_num

private def koszulSiteTerm (v : V55) (k : Fin 5) : (Cl11KoszulTower 5).Carrier :=
  v.1 k • EKoszul k + v.2 k • FKoszul k

private theorem koszulSiteTerm_add (v w : V55) (k : Fin 5) :
    koszulSiteTerm (v + w) k = koszulSiteTerm v k + koszulSiteTerm w k := by
  dsimp [koszulSiteTerm]
  simp only [add_smul]
  abel

private theorem koszulSiteTerm_smul (r : ℝ) (v : V55) (k : Fin 5) :
    koszulSiteTerm (r • v) k = r • koszulSiteTerm v k := by
  dsimp [koszulSiteTerm]
  simp only [smul_add, smul_smul]

private theorem koszulSiteTerm_sq (v : V55) (k : Fin 5) :
    koszulSiteTerm v k * koszulSiteTerm v k =
      (v.1 k ^ 2 - v.2 k ^ 2) • (1 : (Cl11KoszulTower 5).Carrier) := by
  dsimp [koszulSiteTerm]
  have hanti : EKoszul k * FKoszul k + FKoszul k * EKoszul k = 0 :=
    EKoszul_FKoszul_anticomm k k
  calc
    (v.1 k • EKoszul k + v.2 k • FKoszul k) * (v.1 k • EKoszul k + v.2 k • FKoszul k) =
        (v.1 k * v.1 k) • (EKoszul k * EKoszul k) +
          (v.1 k * v.2 k) • (EKoszul k * FKoszul k + FKoszul k * EKoszul k) +
          (v.2 k * v.2 k) • (FKoszul k * FKoszul k) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
      rw [mul_comm (v.2 k) (v.1 k)]
      abel
    _ = (v.1 k ^ 2 - v.2 k ^ 2) • (1 : (Cl11KoszulTower 5).Carrier) := by
      rw [EKoszul_sq, FKoszul_sq, hanti, smul_zero, add_zero, smul_neg, ← sub_eq_add_neg,
        sub_smul, pow_two, pow_two]

private theorem koszulSiteTerm_anticomm (v : V55) {i j : Fin 5} (hij : i ≠ j) :
    koszulSiteTerm v i * koszulSiteTerm v j + koszulSiteTerm v j * koszulSiteTerm v i = 0 := by
  dsimp [koszulSiteTerm]
  have hee := EKoszul_anticomm hij
  have hff := FKoszul_anticomm hij
  have hef := EKoszul_FKoszul_anticomm i j
  have hfe := EKoszul_FKoszul_anticomm j i
  calc
    (v.1 i • EKoszul i + v.2 i • FKoszul i) * (v.1 j • EKoszul j + v.2 j • FKoszul j) +
        (v.1 j • EKoszul j + v.2 j • FKoszul j) * (v.1 i • EKoszul i + v.2 i • FKoszul i) =
        (v.1 i * v.1 j) • (EKoszul i * EKoszul j + EKoszul j * EKoszul i) +
          (v.1 i * v.2 j) • (EKoszul i * FKoszul j + FKoszul j * EKoszul i) +
          (v.2 i * v.1 j) • (FKoszul i * EKoszul j + EKoszul j * FKoszul i) +
          (v.2 i * v.2 j) • (FKoszul i * FKoszul j + FKoszul j * FKoszul i) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
      rw [mul_comm (v.1 j) (v.1 i), mul_comm (v.2 j) (v.1 i),
        mul_comm (v.1 j) (v.2 i), mul_comm (v.2 j) (v.2 i)]
      abel
    _ = 0 := by
      rw [add_comm (FKoszul i * EKoszul j) (EKoszul j * FKoszul i)]
      rw [hee, hef, hfe, hff]
      simp

/-- Calibrated linear Clifford map from native `V55` into `(Cl11KoszulTower 5).Carrier`. -/
def koszulSiteVec : V55 →ₗ[ℝ] (Cl11KoszulTower 5).Carrier where
  toFun v := ∑ k : Fin 5, koszulSiteTerm v k
  map_add' v w := by
    simp only [koszulSiteTerm_add, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [koszulSiteTerm_smul, Finset.smul_sum, RingHom.id_apply]

theorem koszulSiteVec_mem_odd (v : V55) :
    koszulSiteVec v ∈ (Cl11KoszulTower 5).grading 1 := by
  dsimp [koszulSiteVec]
  refine Submodule.sum_mem _ fun k _ => ?_
  dsimp [koszulSiteTerm]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (EKoszul_mem_odd k))
    (Submodule.smul_mem _ _ (FKoszul_mem_odd k))

private theorem koszul_sum_sq (v : V55) (s : Finset (Fin 5)) :
    (∑ i ∈ s, koszulSiteTerm v i) * (∑ i ∈ s, koszulSiteTerm v i) =
      (∑ i ∈ s, (v.1 i ^ 2 - v.2 i ^ 2)) • (1 : (Cl11KoszulTower 5).Carrier) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hcross : koszulSiteTerm v i * (∑ j ∈ s, koszulSiteTerm v j) +
        (∑ j ∈ s, koszulSiteTerm v j) * koszulSiteTerm v i = 0 := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro j hj
      apply koszulSiteTerm_anticomm
      intro hij
      exact hi (hij.symm ▸ hj)
    simp only [Finset.sum_insert hi]
    calc
      (koszulSiteTerm v i + ∑ j ∈ s, koszulSiteTerm v j) *
          (koszulSiteTerm v i + ∑ j ∈ s, koszulSiteTerm v j) =
        koszulSiteTerm v i * koszulSiteTerm v i +
          (∑ j ∈ s, koszulSiteTerm v j) * (∑ j ∈ s, koszulSiteTerm v j) +
          (koszulSiteTerm v i * (∑ j ∈ s, koszulSiteTerm v j) +
            (∑ j ∈ s, koszulSiteTerm v j) * koszulSiteTerm v i) := by noncomm_ring
      _ = ((v.1 i ^ 2 - v.2 i ^ 2) +
          ∑ j ∈ s, (v.1 j ^ 2 - v.2 j ^ 2)) • (1 : (Cl11KoszulTower 5).Carrier) := by
        rw [koszulSiteTerm_sq, ih, hcross, add_zero, add_smul]

theorem koszulSiteVec_sq (v : V55) :
    koszulSiteVec v * koszulSiteVec v =
      algebraMap ℝ (Cl11KoszulTower 5).Carrier (Q55 v) := by
  dsimp [koszulSiteVec]
  rw [koszul_sum_sq, Algebra.algebraMap_eq_smul_one, Q55_apply,
    Finset.sum_sub_distrib]

/-- Calibrated algebra homomorphism from `Cl55` to `(Cl11KoszulTower 5).Carrier`. -/
def cl55ToKoszulTowerHom : Cl55 →ₐ[ℝ] (Cl11KoszulTower 5).Carrier :=
  CliffordAlgebra.lift Q55 ⟨koszulSiteVec, koszulSiteVec_sq⟩

@[simp] theorem cl55ToKoszulTowerHom_ι (v : V55) :
    cl55ToKoszulTowerHom (ι55 v) = koszulSiteVec v := by
  simp [cl55ToKoszulTowerHom]

theorem cl55ToKoszulTowerHom_injective :
    Function.Injective cl55ToKoszulTowerHom := by
  have hsimple : IsSimpleRing Cl55 :=
    IsSimpleRing.of_ringEquiv cl55SpinorAlgEquiv.toRingEquiv.symm inferInstance
  have : Nontrivial Cl55 := cl55SpinorAlgEquiv.toEquiv.nontrivial
  have : Nontrivial (Cl11KoszulTower 5).Carrier :=
    Function.Injective.nontrivial (cl55ToSplitCl55.trans (towerEquivClsplit 5)).injective
  exact cl55ToKoszulTowerHom.toRingHom.injective

theorem koszulTower5_finrank :
    Module.finrank ℝ (Cl11KoszulTower 5).Carrier = 1024 :=
  (towerEquivClsplit 5).toLinearEquiv.finrank_eq.symm.trans splitClNNAlg_finrank_five

theorem cl55ToKoszulTowerHom_surjective :
    Function.Surjective cl55ToKoszulTowerHom := by
  have : FiniteDimensional ℝ Cl55 := cl55_finiteDimensional
  have : FiniteDimensional ℝ (Cl11KoszulTower 5).Carrier :=
    LinearEquiv.finiteDimensional
      (cl55ToSplitCl55.trans (towerEquivClsplit 5)).toLinearEquiv
  have hdim : Module.finrank ℝ Cl55 = Module.finrank ℝ (Cl11KoszulTower 5).Carrier := by
    rw [cl55_finrank, koszulTower5_finrank]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
    (show Function.Injective cl55ToKoszulTowerHom.toLinearMap from
      cl55ToKoszulTowerHom_injective)

/-- Calibrated `ℝ`-algebra equivalence `Cl55 ≃ₐ[ℝ] (Cl11KoszulTower 5).Carrier`,
preserving mode index `k : Fin 5` and `ZMod 2`-grading. -/
def cl55ToKoszulTower : Cl55 ≃ₐ[ℝ] (Cl11KoszulTower 5).Carrier :=
  AlgEquiv.ofBijective cl55ToKoszulTowerHom
    ⟨cl55ToKoszulTowerHom_injective, cl55ToKoszulTowerHom_surjective⟩

@[simp] theorem cl55ToKoszulTower_ι (v : V55) :
    cl55ToKoszulTower (ι55 v) = koszulSiteVec v :=
  cl55ToKoszulTowerHom_ι v

@[simp] theorem cl55ToKoszulTower_e_pos (k : Fin 5) :
    cl55ToKoszulTower (ι55 (e_pos k)) = EKoszul k := by
  rw [cl55ToKoszulTower_ι]
  change (∑ j : Fin 5, koszulSiteTerm (e_pos k) j) = EKoszul k
  rw [Finset.sum_eq_single k]
  · simp [koszulSiteTerm, e_pos]
  · intro j _ hj
    simp [koszulSiteTerm, e_pos, hj]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

@[simp] theorem cl55ToKoszulTower_f_neg (k : Fin 5) :
    cl55ToKoszulTower (ι55 (f_neg k)) = FKoszul k := by
  rw [cl55ToKoszulTower_ι]
  change (∑ j : Fin 5, koszulSiteTerm (f_neg k) j) = FKoszul k
  rw [Finset.sum_eq_single k]
  · simp [koszulSiteTerm, f_neg]
  · intro j _ hj
    simp [koszulSiteTerm, f_neg, hj]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

@[simp] theorem cl55ToKoszulTower_annihilation55 (k : Fin 5) :
    cl55ToKoszulTower (annihilation55 k) = towerFermionB 5 k := by
  rw [annihilation55, map_smul, n_pair, LinearMap.map_add, map_add,
    cl55ToKoszulTower_e_pos, cl55ToKoszulTower_f_neg,
    EKoszul_add_FKoszul_eq_two_smul_towerFermionB, smul_smul]
  norm_num

@[simp] theorem cl55ToKoszulTower_creation55 (k : Fin 5) :
    cl55ToKoszulTower (creation55 k) = towerFermionBDag 5 k := by
  rw [creation55, map_smul, nbar_pair, LinearMap.map_sub, map_sub,
    cl55ToKoszulTower_e_pos, cl55ToKoszulTower_f_neg,
    EKoszul_sub_FKoszul_eq_two_smul_towerFermionBDag, smul_smul]
  norm_num

private theorem koszul_grading_disjoint {i j : ZMod 2} (hij : i ≠ j)
    {y : (Cl11KoszulTower 5).Carrier}
    (hi : y ∈ (Cl11KoszulTower 5).grading i)
    (hj : y ∈ (Cl11KoszulTower 5).grading j) :
    y = 0 := by
  have hdec : DirectSum.of (fun k => (Cl11KoszulTower 5).grading k) i ⟨y, hi⟩ =
      DirectSum.of (fun k => (Cl11KoszulTower 5).grading k) j ⟨y, hj⟩ := by
    rw [← DirectSum.decompose_of_mem (Cl11KoszulTower 5).grading hi,
      ← DirectSum.decompose_of_mem (Cl11KoszulTower 5).grading hj]
  have hval := congrArg (fun d : ⨁ k, (Cl11KoszulTower 5).grading k =>
    (d i : (Cl11KoszulTower 5).Carrier)) hdec
  simpa [DirectSum.of_apply, hij.symm] using hval

private theorem zmod2_split_evenOdd (x : Cl55) :
    ∃ x₀ x₁ : Cl55,
      x₀ ∈ CliffordAlgebra.evenOdd Q55 0 ∧
      x₁ ∈ CliffordAlgebra.evenOdd Q55 1 ∧
      x = x₀ + x₁ := by
  have htop : x ∈ (⊤ : Submodule ℝ Cl55) := trivial
  rw [← (CliffordAlgebra.evenOdd_isCompl Q55).sup_eq_top, Submodule.mem_sup] at htop
  rcases htop with ⟨x₀, hx₀, x₁, hx₁, hsum⟩
  exact ⟨x₀, x₁, hx₀, hx₁, hsum.symm⟩

theorem cl55ToKoszulTower_mem_grade (i : ZMod 2) {x : Cl55}
    (hx : x ∈ CliffordAlgebra.evenOdd Q55 i) :
    cl55ToKoszulTower x ∈ (Cl11KoszulTower 5).grading i := by
  refine CliffordAlgebra.evenOdd_induction Q55 i (fun v hv => ?_)
    (fun _ _ _ _ ih₁ ih₂ => by rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂)
    (fun m₁ m₂ _ _ ih => ?_) x hx
  · rcases zmod2_eq_zero_or_one i with rfl | rfl
    · obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hv
      rw [AlgEquiv.commutes]
      exact SetLike.algebraMap_mem_graded ((Cl11KoszulTower 5).grading) r
    · rw [ZMod.val_one, pow_one] at hv
      obtain ⟨v, rfl⟩ := hv
      rw [cl55ToKoszulTower_ι]
      exact koszulSiteVec_mem_odd v
  · rw [map_mul, map_mul, cl55ToKoszulTower_ι, cl55ToKoszulTower_ι]
    have h0 : koszulSiteVec m₁ * koszulSiteVec m₂ ∈ (Cl11KoszulTower 5).grading 0 := by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [← h11]
      exact SetLike.GradedMul.mul_mem (koszulSiteVec_mem_odd m₁) (koszulSiteVec_mem_odd m₂)
    simpa using SetLike.GradedMul.mul_mem h0 ih

theorem cl55ToKoszulTower_mem_grade_iff (i : ZMod 2) (x : Cl55) :
    x ∈ CliffordAlgebra.evenOdd Q55 i ↔
      cl55ToKoszulTower x ∈ (Cl11KoszulTower 5).grading i := by
  constructor
  · exact cl55ToKoszulTower_mem_grade i
  · intro hx
    obtain ⟨x₀, x₁, hx₀, hx₁, rfl⟩ := zmod2_split_evenOdd x
    have hy₀ : cl55ToKoszulTower x₀ ∈ (Cl11KoszulTower 5).grading 0 :=
      cl55ToKoszulTower_mem_grade 0 hx₀
    have hy₁ : cl55ToKoszulTower x₁ ∈ (Cl11KoszulTower 5).grading 1 :=
      cl55ToKoszulTower_mem_grade 1 hx₁
    rw [map_add] at hx
    rcases zmod2_eq_zero_or_one i with rfl | rfl
    · have hy₁_0 : cl55ToKoszulTower x₁ ∈ (Cl11KoszulTower 5).grading 0 := by
        have hsub := Submodule.sub_mem ((Cl11KoszulTower 5).grading 0) hx hy₀
        simpa using hsub
      have hy₁_zero : cl55ToKoszulTower x₁ = 0 :=
        koszul_grading_disjoint (by decide : (0 : ZMod 2) ≠ 1) hy₁_0 hy₁
      have hx₁_zero : x₁ = 0 := cl55ToKoszulTower.injective (by simpa using hy₁_zero)
      rw [hx₁_zero, add_zero]
      exact hx₀
    · have hy₀_1 : cl55ToKoszulTower x₀ ∈ (Cl11KoszulTower 5).grading 1 := by
        have hsub := Submodule.sub_mem ((Cl11KoszulTower 5).grading 1) hx hy₁
        simpa using hsub
      have hy₀_zero : cl55ToKoszulTower x₀ = 0 :=
        koszul_grading_disjoint (by decide : (0 : ZMod 2) ≠ 1) hy₀ hy₀_1
      have hx₀_zero : x₀ = 0 := cl55ToKoszulTower.injective (by simpa using hy₀_zero)
      rw [hx₀_zero, zero_add]
      exact hx₁

/-- Composite equivalence `(Cl11KoszulTower 5).Carrier ≃ₐ[ℝ] Clsplit 5` via calibrated `Cl55`. -/
def koszulTowerToSplitCl55 : (Cl11KoszulTower 5).Carrier ≃ₐ[ℝ] Clsplit 5 :=
  cl55ToKoszulTower.symm.trans cl55ToSplitCl55

/-- Composite equivalence `(Cl11KoszulTower 5).Carrier ≃ₐ[ℝ] SpinorRep.SpinorMatrix 5`. -/
def koszulTowerToSpinorMatrix :
    (Cl11KoszulTower 5).Carrier ≃ₐ[ℝ] SpinorRep.SpinorMatrix 5 :=
  cl55ToKoszulTower.symm.trans cl55SpinorAlgEquiv

/-- Composite equivalence `(Cl11KoszulTower 5).Carrier ≃ₐ[ℝ] MatStage 5`. -/
def koszulTowerToMat32 : (Cl11KoszulTower 5).Carrier ≃ₐ[ℝ] MatStage 5 :=
  cl55ToKoszulTower.symm.trans cl55PlusToMat32

/-- Composite equivalence `(Cl11KoszulTower 5).Carrier ≃ₐ[ℝ] Module.End ℝ SCoord`. -/
def koszulTowerToFockEnd : (Cl11KoszulTower 5).Carrier ≃ₐ[ℝ] Module.End ℝ SCoord :=
  cl55ToKoszulTower.symm.trans cl55FockAlgEquiv

/-- Composite equivalence `MatStage 5 ≃ₐ[ℝ] Module.End ℝ SCoord`. -/
def mat32ToFockEnd : MatStage 5 ≃ₐ[ℝ] Module.End ℝ SCoord :=
  cl55PlusToMat32.symm.trans cl55FockAlgEquiv

/-- Composite equivalence `Clsplit 5 ≃ₐ[ℝ] MatStage 5`. -/
def splitCl55ToMat32 : Clsplit 5 ≃ₐ[ℝ] MatStage 5 :=
  cl55ToSplitCl55.symm.trans cl55PlusToMat32

/-- Re-exported index-reversing equivalence `Clsplit 5 ≃ₐ[ℝ] (Cl11KoszulTower 5).Carrier` from
`Z2GradedKoszulTensor`. -/
def clsplitToKoszulTowerUnaligned : Clsplit 5 ≃ₐ[ℝ] (Cl11KoszulTower 5).Carrier :=
  towerEquivClsplit 5

@[simp] theorem koszulTowerToMat32_EKoszul (k : Fin 5) :
    koszulTowerToMat32 (EKoszul k) = E_gen k := by
  dsimp [koszulTowerToMat32]
  rw [← cl55ToKoszulTower_e_pos k, AlgEquiv.symm_apply_apply, cl55PlusToMat32_e_pos]

@[simp] theorem koszulTowerToMat32_FKoszul (k : Fin 5) :
    koszulTowerToMat32 (FKoszul k) = F_gen k := by
  dsimp [koszulTowerToMat32]
  rw [← cl55ToKoszulTower_f_neg k, AlgEquiv.symm_apply_apply, cl55PlusToMat32_f_neg]

@[simp] theorem koszulTowerToMat32_towerFermionB (k : Fin 5) :
    koszulTowerToMat32 (towerFermionB 5 k) = annihilation k := by
  dsimp [koszulTowerToMat32, cl55PlusToMat32]
  rw [← cl55ToKoszulTower_annihilation55 k, AlgEquiv.symm_apply_apply]
  exact cl55WittRepresentation_annihilation55 k

@[simp] theorem koszulTowerToMat32_towerFermionBDag (k : Fin 5) :
    koszulTowerToMat32 (towerFermionBDag 5 k) = creation k := by
  dsimp [koszulTowerToMat32, cl55PlusToMat32]
  rw [← cl55ToKoszulTower_creation55 k, AlgEquiv.symm_apply_apply]
  exact cl55WittRepresentation_creation55 k

/-! ## Section 2: Named Generators & Exact `ZMod 2` Koszul Superbracket Table -/

/-- Native `Cl55` positive orthonormal Clifford generator `E_k = ι55 (e_pos k)`. -/
def E55 (k : Fin 5) : Cl55 := ι55 (e_pos k)

/-- Native `Cl55` negative orthonormal Clifford generator `F_k = ι55 (f_neg k)`. -/
def F55 (k : Fin 5) : Cl55 := ι55 (f_neg k)

/-- Native `Cl55` Cartan generator `H_k = (1 / 2) • (F_k * E_k)` intertwining `H10 k`. -/
def H55 (k : Fin 5) : Cl55 := (1 / 2 : ℝ) • (F55 k * E55 k)

/-- `32 × 32` spinor Cartan generator `H_k^{(32)} = (1 / 2) • (F_gen k * E_gen k)`. -/
def H32_op (k : Fin 5) : MatStage 5 := (1 / 2 : ℝ) • (F_gen k * E_gen k)

/-- Fock positive orthonormal generator in `Module.End ℝ SCoord`. -/
def EFock (k : Fin 5) : Module.End ℝ SCoord := cl55FockAlgEquiv (E55 k)

/-- Fock negative orthonormal generator in `Module.End ℝ SCoord`. -/
def FFock (k : Fin 5) : Module.End ℝ SCoord := cl55FockAlgEquiv (F55 k)

/-- Fock Cartan generator in `Module.End ℝ SCoord`. -/
def HFock (k : Fin 5) : Module.End ℝ SCoord := cl55FockAlgEquiv (H55 k)

/-- Fock Witt annihilation generator in `Module.End ℝ SCoord`. -/
def bFock (k : Fin 5) : Module.End ℝ SCoord := cl55FockAlgEquiv (annihilation55 k)

/-- Fock Witt creation generator in `Module.End ℝ SCoord`. -/
def bDagFock (k : Fin 5) : Module.End ℝ SCoord := cl55FockAlgEquiv (creation55 k)

@[simp] theorem E55_sq (k : Fin 5) : E55 k * E55 k = 1 :=
  e_pos_mul_self k

@[simp] theorem F55_sq (k : Fin 5) : F55 k * F55 k = -1 :=
  f_neg_mul_self k

theorem E55_anticomm {i j : Fin 5} (hij : i ≠ j) :
    E55 i * E55 j + E55 j * E55 i = 0 := by
  dsimp [E55]
  rw [CliffordAlgebra.ι_mul_ι_add_swap]
  have hpol : QuadraticMap.polar Q55 (e_pos i) (e_pos j) = 0 := by
    have h0 : ∀ k : Fin 5,
        ((if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0)) ^ 2 =
          (if k = i then 1 else 0) ^ 2 + (if k = j then 1 else 0) ^ 2 := by
      intro k
      by_cases hki : k = i <;> by_cases hkj : k = j
      · exact absurd (hki.symm.trans hkj) hij
      · simp [hki, hij]
      · simp [hkj, hij.symm]
      · simp [hki, hkj]
    simp only [QuadraticMap.polar, Q55_apply, Pi.add_apply, Prod.fst_add, Prod.snd_add, e_pos]
    simp [h0, Finset.sum_add_distrib]
  rw [hpol, map_zero]

theorem F55_anticomm {i j : Fin 5} (hij : i ≠ j) :
    F55 i * F55 j + F55 j * F55 i = 0 := by
  dsimp [F55]
  rw [CliffordAlgebra.ι_mul_ι_add_swap]
  have hpol : QuadraticMap.polar Q55 (f_neg i) (f_neg j) = 0 := by
    have h0 : ∀ k : Fin 5,
        ((if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0)) ^ 2 =
          (if k = i then 1 else 0) ^ 2 + (if k = j then 1 else 0) ^ 2 := by
      intro k
      by_cases hki : k = i <;> by_cases hkj : k = j
      · exact absurd (hki.symm.trans hkj) hij
      · simp [hki, hij]
      · simp [hkj, hij.symm]
      · simp [hki, hkj]
    simp only [QuadraticMap.polar, Q55_apply, Pi.add_apply, Prod.fst_add, Prod.snd_add, f_neg]
    simp [h0, Finset.sum_add_distrib]
  rw [hpol, map_zero]

theorem E55_F55_anticomm (i j : Fin 5) :
    E55 i * F55 j + F55 j * E55 i = 0 :=
  orthogonal_anticomm i j

theorem H55_eq_neg_half_EF (k : Fin 5) :
    H55 k = -(1 / 2 : ℝ) • (E55 k * F55 k) := by
  dsimp [H55]
  have hfe : F55 k * E55 k = -(E55 k * F55 k) :=
    eq_neg_of_add_eq_zero_right (E55_F55_anticomm k k)
  rw [hfe, smul_neg, neg_smul]

theorem H55_eq_quarter_commutator (k : Fin 5) :
    H55 k = (1 / 4 : ℝ) • (F55 k * E55 k - E55 k * F55 k) := by
  have hef : E55 k * F55 k = -(F55 k * E55 k) :=
    eq_neg_of_add_eq_zero_left (E55_F55_anticomm k k)
  dsimp [H55]
  rw [hef, sub_neg_eq_add, ← two_smul ℝ (F55 k * E55 k), smul_smul]
  norm_num

theorem H55_eq_neg_mixedGenerator55 (k : Fin 5) :
    H55 k = -mixedGenerator55 k k := by
  have hcr : creation55 k = (1 / 2 : ℝ) • (E55 k - F55 k) := by
    simp [creation55, nbar_pair, E55, F55]
  have han : annihilation55 k = (1 / 2 : ℝ) • (E55 k + F55 k) := by
    simp [annihilation55, n_pair, E55, F55]
  have hef : E55 k * F55 k = -(F55 k * E55 k) :=
    eq_neg_of_add_eq_zero_left (E55_F55_anticomm k k)
  have hprod : creation55 k * annihilation55 k =
      (1 / 2 : ℝ) • (1 : Cl55) + (1 / 2 : ℝ) • (E55 k * F55 k) := by
    rw [hcr, han, smul_mul_smul]
    have hinner : (E55 k - F55 k) * (E55 k + F55 k) =
        (2 : ℝ) • (1 : Cl55) + (2 : ℝ) • (E55 k * F55 k) := by
      calc
        (E55 k - F55 k) * (E55 k + F55 k) =
            E55 k * E55 k + E55 k * F55 k - F55 k * E55 k - F55 k * F55 k := by
          noncomm_ring
        _ = 1 + E55 k * F55 k - (-(E55 k * F55 k)) - (-1) := by
          rw [E55_sq, F55_sq, ← eq_neg_of_add_eq_zero_right (E55_F55_anticomm k k)]
        _ = (1 + 1) + (E55 k * F55 k + E55 k * F55 k) := by abel
        _ = (2 : ℝ) • (1 : Cl55) + (2 : ℝ) • (E55 k * F55 k) := by
          rw [two_smul, two_smul]
    rw [hinner, smul_add, smul_smul, smul_smul]
    norm_num
  rw [mixedGenerator55, ite_eq_left rfl, hprod, H55_eq_neg_half_EF]
  simp only [add_sub_cancel_left, neg_smul]

@[simp] theorem cl55PlusToMat32_H55 (k : Fin 5) :
    cl55PlusToMat32 (H55 k) = H32_op k := by
  dsimp [H55, H32_op, E55, F55]
  rw [map_smul, map_mul, cl55PlusToMat32_f_neg, cl55PlusToMat32_e_pos]

theorem H32_op_eq_neg_Fock_H (k : Fin 5) :
    H32_op k = -InfoGeometry.Physics.Cl55SpinorCartanFock.H k := by
  have h1 := congrArg cl55PlusToMat32 (H55_eq_neg_mixedGenerator55 k)
  rw [cl55PlusToMat32_H55, map_neg] at h1
  have h2 : cl55PlusToMat32 (mixedGenerator55 k k) =
      InfoGeometry.Physics.Cl55SpinorCartanFock.H k := by
    change cl55WittAlgEquiv (mixedGenerator55 k k) =
      InfoGeometry.Canonical.Cl55WittLieRouting.E k k
    exact cl55WittRepresentation_mixedGenerator55 k k
  rwa [h2] at h1

@[simp] theorem cl55ToKoszulTower_H55 (k : Fin 5) :
    cl55ToKoszulTower (H55 k) = HKoszul k := by
  dsimp [H55, HKoszul, E55, F55]
  rw [map_smul, map_mul, cl55ToKoszulTower_f_neg, cl55ToKoszulTower_e_pos]

theorem E55_mem_odd (k : Fin 5) : E55 k ∈ CliffordAlgebra.evenOdd Q55 1 :=
  CliffordAlgebra.ι_mem_evenOdd_one Q55 (e_pos k)

theorem F55_mem_odd (k : Fin 5) : F55 k ∈ CliffordAlgebra.evenOdd Q55 1 :=
  CliffordAlgebra.ι_mem_evenOdd_one Q55 (f_neg k)

theorem annihilation55_mem_odd (k : Fin 5) :
    annihilation55 k ∈ CliffordAlgebra.evenOdd Q55 1 :=
  Submodule.smul_mem _ _ (CliffordAlgebra.ι_mem_evenOdd_one Q55 (n_pair k))

theorem creation55_mem_odd (k : Fin 5) :
    creation55 k ∈ CliffordAlgebra.evenOdd Q55 1 :=
  Submodule.smul_mem _ _ (CliffordAlgebra.ι_mem_evenOdd_one Q55 (nbar_pair k))

theorem H55_mem_even (k : Fin 5) : H55 k ∈ CliffordAlgebra.evenOdd Q55 0 := by
  dsimp [H55, E55, F55]
  exact Submodule.smul_mem _ _ (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q55 _ _)

/-! ### Exact `ZMod 2` Koszul Superbracket Table on `Cl55` -/

theorem superBracket_E55_E55 (i j : Fin 5) :
    superBracket true true (E55 i) (E55 j) =
      if i = j then (2 : ℝ) • (1 : Cl55) else 0 := by
  rw [superBracket_odd_odd, InfoGeometry.Algebra.SupergradedBracket.anticommutator]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, E55_sq, two_smul]
  · simp only [hij, ite_false]
    exact E55_anticomm hij

theorem superBracket_F55_F55 (i j : Fin 5) :
    superBracket true true (F55 i) (F55 j) =
      if i = j then (-2 : ℝ) • (1 : Cl55) else 0 := by
  rw [superBracket_odd_odd, InfoGeometry.Algebra.SupergradedBracket.anticommutator]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, F55_sq, neg_smul, two_smul]
    abel
  · simp only [hij, ite_false]
    exact F55_anticomm hij

theorem superBracket_E55_F55 (i j : Fin 5) :
    superBracket true true (E55 i) (F55 j) = 0 := by
  rw [superBracket_odd_odd, InfoGeometry.Algebra.SupergradedBracket.anticommutator]
  exact E55_F55_anticomm i j

theorem superBracket_annihilation55_annihilation55 (i j : Fin 5) :
    superBracket true true (annihilation55 i) (annihilation55 j) = 0 := by
  rw [superBracket_odd_odd, InfoGeometry.Algebra.SupergradedBracket.anticommutator]
  exact annihilation55_anticommutator i j

theorem superBracket_creation55_creation55 (i j : Fin 5) :
    superBracket true true (creation55 i) (creation55 j) = 0 := by
  rw [superBracket_odd_odd, InfoGeometry.Algebra.SupergradedBracket.anticommutator]
  exact creation55_anticommutator i j

theorem superBracket_annihilation55_creation55 (i j : Fin 5) :
    superBracket true true (annihilation55 i) (creation55 j) =
      if i = j then 1 else 0 := by
  rw [superBracket_odd_odd, InfoGeometry.Algebra.SupergradedBracket.anticommutator]
  exact annihilation55_creation55_anticommutator_eq i j

theorem superBracket_H55_E55 (i j : Fin 5) :
    superBracket false true (H55 i) (E55 j) =
      if i = j then F55 j else 0 := by
  rw [superBracket_even_left, InfoGeometry.Algebra.SupergradedBracket.commutator]
  dsimp [H55]
  rw [smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    have hef : E55 i * F55 i = -(F55 i * E55 i) :=
      eq_neg_of_add_eq_zero_left (E55_F55_anticomm i i)
    have hcalc : (F55 i * E55 i) * E55 i - E55 i * (F55 i * E55 i) = (2 : ℝ) • F55 i := by
      calc
        (F55 i * E55 i) * E55 i - E55 i * (F55 i * E55 i) =
            F55 i * (E55 i * E55 i) - (E55 i * F55 i) * E55 i := by noncomm_ring
        _ = F55 i * 1 - (-(F55 i * E55 i)) * E55 i := by rw [E55_sq, hef]
        _ = F55 i + F55 i * (E55 i * E55 i) := by noncomm_ring
        _ = F55 i + F55 i := by rw [E55_sq, mul_one]
        _ = (2 : ℝ) • F55 i := by rw [two_smul]
    rw [hcalc, smul_smul]
    norm_num
  · simp only [hij, ite_false]
    have hfe : E55 j * F55 i = -(F55 i * E55 j) :=
      eq_neg_of_add_eq_zero_left (E55_F55_anticomm j i)
    have hee : E55 j * E55 i = -(E55 i * E55 j) :=
      eq_neg_of_add_eq_zero_left (E55_anticomm (Ne.symm hij))
    have hcalc : (F55 i * E55 i) * E55 j - E55 j * (F55 i * E55 i) = 0 := by
      calc
        (F55 i * E55 i) * E55 j - E55 j * (F55 i * E55 i) =
            (F55 i * E55 i) * E55 j - (E55 j * F55 i) * E55 i := by noncomm_ring
        _ = (F55 i * E55 i) * E55 j - (-(F55 i * E55 j)) * E55 i := by rw [hfe]
        _ = (F55 i * E55 i) * E55 j + F55 i * (E55 j * E55 i) := by noncomm_ring
        _ = (F55 i * E55 i) * E55 j + F55 i * (-(E55 i * E55 j)) := by rw [hee]
        _ = 0 := by noncomm_ring
    rw [hcalc, smul_zero]

theorem superBracket_H55_F55 (i j : Fin 5) :
    superBracket false true (H55 i) (F55 j) =
      if i = j then E55 j else 0 := by
  rw [superBracket_even_left, InfoGeometry.Algebra.SupergradedBracket.commutator]
  dsimp [H55]
  rw [smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    have hef : E55 i * F55 i = -(F55 i * E55 i) :=
      eq_neg_of_add_eq_zero_left (E55_F55_anticomm i i)
    have hcalc : (F55 i * E55 i) * F55 i - F55 i * (F55 i * E55 i) = (2 : ℝ) • E55 i := by
      calc
        (F55 i * E55 i) * F55 i - F55 i * (F55 i * E55 i) =
            F55 i * (E55 i * F55 i) - (F55 i * F55 i) * E55 i := by noncomm_ring
        _ = F55 i * (-(F55 i * E55 i)) - (-1) * E55 i := by rw [hef, F55_sq]
        _ = -((F55 i * F55 i) * E55 i) + E55 i := by noncomm_ring
        _ = -((-1) * E55 i) + E55 i := by rw [F55_sq]
        _ = E55 i + E55 i := by noncomm_ring
        _ = (2 : ℝ) • E55 i := by rw [two_smul]
    rw [hcalc, smul_smul]
    norm_num
  · simp only [hij, ite_false]
    have hff : F55 j * F55 i = -(F55 i * F55 j) :=
      eq_neg_of_add_eq_zero_left (F55_anticomm (Ne.symm hij))
    have hef : E55 i * F55 j = -(F55 j * E55 i) :=
      eq_neg_of_add_eq_zero_left (E55_F55_anticomm i j)
    have hcalc : (F55 i * E55 i) * F55 j - F55 j * (F55 i * E55 i) = 0 := by
      calc
        (F55 i * E55 i) * F55 j - F55 j * (F55 i * E55 i) =
            F55 i * (E55 i * F55 j) - (F55 j * F55 i) * E55 i := by noncomm_ring
        _ = F55 i * (-(F55 j * E55 i)) - (-(F55 i * F55 j)) * E55 i := by rw [hef, hff]
        _ = 0 := by noncomm_ring
    rw [hcalc, smul_zero]

theorem superBracket_H55_annihilation55 (i j : Fin 5) :
    superBracket false true (H55 i) (annihilation55 j) =
      if i = j then annihilation55 j else 0 := by
  rw [superBracket_even_left, InfoGeometry.Algebra.SupergradedBracket.commutator,
    H55_eq_neg_mixedGenerator55]
  have hm := mixedGenerator55_commutator_annihilation i i j
  rw [neg_mul, mul_neg, sub_neg_eq_add]
  have hneg : -(mixedGenerator55 i i * annihilation55 j) + annihilation55 j * mixedGenerator55 i i =
      -(mixedGenerator55 i i * annihilation55 j - annihilation55 j * mixedGenerator55 i i) := by
    abel
  rw [hneg, hm]
  by_cases hij : i = j <;> simp [hij]

theorem superBracket_H55_creation55 (i j : Fin 5) :
    superBracket false true (H55 i) (creation55 j) =
      if i = j then -creation55 j else 0 := by
  rw [superBracket_even_left, InfoGeometry.Algebra.SupergradedBracket.commutator,
    H55_eq_neg_mixedGenerator55]
  have hm := mixedGenerator55_commutator_creation i i j
  rw [neg_mul, mul_neg, sub_neg_eq_add]
  have hneg : -(mixedGenerator55 i i * creation55 j) + creation55 j * mixedGenerator55 i i =
      -(mixedGenerator55 i i * creation55 j - creation55 j * mixedGenerator55 i i) := by
    abel
  rw [hneg, hm]
  by_cases hij : i = j <;> simp [hij]

theorem superBracket_H55_H55 (i j : Fin 5) :
    superBracket false false (H55 i) (H55 j) = 0 := by
  rw [superBracket_even_left, InfoGeometry.Algebra.SupergradedBracket.commutator,
    H55_eq_neg_mixedGenerator55, H55_eq_neg_mixedGenerator55]
  have hm := mixedGenerator55_commutator_mixedGenerator i i j j
  have hcalc : (-mixedGenerator55 i i) * (-mixedGenerator55 j j) -
      (-mixedGenerator55 j j) * (-mixedGenerator55 i i) =
      mixedGenerator55 i i * mixedGenerator55 j j -
        mixedGenerator55 j j * mixedGenerator55 i i := by
    noncomm_ring
  rw [hcalc, hm]
  by_cases hij : i = j <;> simp [hij]

/-! ### Transported Koszul Superbracket Tables on `Cl11KoszulTower 5`, `MatStage 5`, and `SCoord` -/

theorem superBracket_EKoszul_EKoszul (i j : Fin 5) :
    superBracket true true (EKoszul i) (EKoszul j) =
      if i = j then (2 : ℝ) • (1 : (Cl11KoszulTower 5).Carrier) else 0 := by
  rw [← cl55ToKoszulTower_e_pos i, ← cl55ToKoszulTower_e_pos j,
    algEquiv_map_superBracket cl55ToKoszulTower]
  rw [show ι55 (e_pos i) = E55 i from rfl, show ι55 (e_pos j) = E55 j from rfl,
    superBracket_E55_E55]
  by_cases hij : i = j <;> simp [hij]

theorem superBracket_FKoszul_FKoszul (i j : Fin 5) :
    superBracket true true (FKoszul i) (FKoszul j) =
      if i = j then (-2 : ℝ) • (1 : (Cl11KoszulTower 5).Carrier) else 0 := by
  rw [← cl55ToKoszulTower_f_neg i, ← cl55ToKoszulTower_f_neg j,
    algEquiv_map_superBracket cl55ToKoszulTower]
  rw [show ι55 (f_neg i) = F55 i from rfl, show ι55 (f_neg j) = F55 j from rfl,
    superBracket_F55_F55]
  by_cases hij : i = j <;> simp [hij]

theorem superBracket_EKoszul_FKoszul (i j : Fin 5) :
    superBracket true true (EKoszul i) (FKoszul j) = 0 := by
  rw [← cl55ToKoszulTower_e_pos i, ← cl55ToKoszulTower_f_neg j,
    algEquiv_map_superBracket cl55ToKoszulTower]
  rw [show ι55 (e_pos i) = E55 i from rfl, show ι55 (f_neg j) = F55 j from rfl,
    superBracket_E55_F55, map_zero]

theorem superBracket_towerFermionB_towerFermionB (i j : Fin 5) :
    superBracket true true (towerFermionB 5 i) (towerFermionB 5 j) = 0 := by
  rw [← cl55ToKoszulTower_annihilation55 i, ← cl55ToKoszulTower_annihilation55 j,
    algEquiv_map_superBracket cl55ToKoszulTower,
    superBracket_annihilation55_annihilation55, map_zero]

theorem superBracket_towerFermionBDag_towerFermionBDag (i j : Fin 5) :
    superBracket true true (towerFermionBDag 5 i) (towerFermionBDag 5 j) = 0 := by
  rw [← cl55ToKoszulTower_creation55 i, ← cl55ToKoszulTower_creation55 j,
    algEquiv_map_superBracket cl55ToKoszulTower,
    superBracket_creation55_creation55, map_zero]

theorem superBracket_towerFermionB_towerFermionBDag (i j : Fin 5) :
    superBracket true true (towerFermionB 5 i) (towerFermionBDag 5 j) =
      if i = j then 1 else 0 := by
  rw [← cl55ToKoszulTower_annihilation55 i, ← cl55ToKoszulTower_creation55 j,
    algEquiv_map_superBracket cl55ToKoszulTower,
    superBracket_annihilation55_creation55]
  by_cases hij : i = j <;> simp [hij]

theorem superBracket_HKoszul_EKoszul (i j : Fin 5) :
    superBracket false true (HKoszul i) (EKoszul j) =
      if i = j then FKoszul j else 0 := by
  rw [← cl55ToKoszulTower_H55 i, ← cl55ToKoszulTower_e_pos j,
    algEquiv_map_superBracket cl55ToKoszulTower]
  rw [show ι55 (e_pos j) = E55 j from rfl, superBracket_H55_E55]
  by_cases hij : i = j
  · simp only [hij, ite_true]
    exact cl55ToKoszulTower_f_neg j
  · simp [hij]

theorem superBracket_HKoszul_FKoszul (i j : Fin 5) :
    superBracket false true (HKoszul i) (FKoszul j) =
      if i = j then EKoszul j else 0 := by
  rw [← cl55ToKoszulTower_H55 i, ← cl55ToKoszulTower_f_neg j,
    algEquiv_map_superBracket cl55ToKoszulTower]
  rw [show ι55 (f_neg j) = F55 j from rfl, superBracket_H55_F55]
  by_cases hij : i = j
  · simp only [hij, ite_true]
    exact cl55ToKoszulTower_e_pos j
  · simp [hij]

theorem superBracket_HKoszul_towerFermionB (i j : Fin 5) :
    superBracket false true (HKoszul i) (towerFermionB 5 j) =
      if i = j then towerFermionB 5 j else 0 := by
  rw [← cl55ToKoszulTower_H55 i, ← cl55ToKoszulTower_annihilation55 j,
    algEquiv_map_superBracket cl55ToKoszulTower,
    superBracket_H55_annihilation55]
  by_cases hij : i = j <;> simp [hij]

theorem superBracket_HKoszul_towerFermionBDag (i j : Fin 5) :
    superBracket false true (HKoszul i) (towerFermionBDag 5 j) =
      if i = j then -towerFermionBDag 5 j else 0 := by
  rw [← cl55ToKoszulTower_H55 i, ← cl55ToKoszulTower_creation55 j,
    algEquiv_map_superBracket cl55ToKoszulTower,
    superBracket_H55_creation55]
  by_cases hij : i = j <;> simp [hij]

theorem superBracket_HKoszul_HKoszul (i j : Fin 5) :
    superBracket false false (HKoszul i) (HKoszul j) = 0 := by
  rw [← cl55ToKoszulTower_H55 i, ← cl55ToKoszulTower_H55 j,
    algEquiv_map_superBracket cl55ToKoszulTower,
    superBracket_H55_H55, map_zero]

theorem superBracket_E_gen_E_gen (i j : Fin 5) :
    superBracket true true (E_gen i) (E_gen j) =
      if i = j then (2 : ℝ) • (1 : MatStage 5) else 0 := by
  rw [← cl55PlusToMat32_e_pos i, ← cl55PlusToMat32_e_pos j,
    algEquiv_map_superBracket cl55PlusToMat32]
  rw [show ι55 (e_pos i) = E55 i from rfl, show ι55 (e_pos j) = E55 j from rfl,
    superBracket_E55_E55]
  by_cases hij : i = j <;> simp [hij]

theorem superBracket_F_gen_F_gen (i j : Fin 5) :
    superBracket true true (F_gen i) (F_gen j) =
      if i = j then (-2 : ℝ) • (1 : MatStage 5) else 0 := by
  rw [← cl55PlusToMat32_f_neg i, ← cl55PlusToMat32_f_neg j,
    algEquiv_map_superBracket cl55PlusToMat32]
  rw [show ι55 (f_neg i) = F55 i from rfl, show ι55 (f_neg j) = F55 j from rfl,
    superBracket_F55_F55]
  by_cases hij : i = j <;> simp [hij]

theorem superBracket_E_gen_F_gen (i j : Fin 5) :
    superBracket true true (E_gen i) (F_gen j) = 0 := by
  rw [← cl55PlusToMat32_e_pos i, ← cl55PlusToMat32_f_neg j,
    algEquiv_map_superBracket cl55PlusToMat32]
  rw [show ι55 (e_pos i) = E55 i from rfl, show ι55 (f_neg j) = F55 j from rfl,
    superBracket_E55_F55, map_zero]

theorem superBracket_annihilation_annihilation (i j : Fin 5) :
    superBracket true true (annihilation i) (annihilation j) = 0 := by
  have hi : cl55PlusToMat32 (annihilation55 i) = annihilation i :=
    cl55WittRepresentation_annihilation55 i
  have hj : cl55PlusToMat32 (annihilation55 j) = annihilation j :=
    cl55WittRepresentation_annihilation55 j
  rw [← hi, ← hj, algEquiv_map_superBracket cl55PlusToMat32,
    superBracket_annihilation55_annihilation55, map_zero]

theorem superBracket_creation_creation (i j : Fin 5) :
    superBracket true true (creation i) (creation j) = 0 := by
  have hi : cl55PlusToMat32 (creation55 i) = creation i :=
    cl55WittRepresentation_creation55 i
  have hj : cl55PlusToMat32 (creation55 j) = creation j :=
    cl55WittRepresentation_creation55 j
  rw [← hi, ← hj, algEquiv_map_superBracket cl55PlusToMat32,
    superBracket_creation55_creation55, map_zero]

theorem superBracket_annihilation_creation (i j : Fin 5) :
    superBracket true true (annihilation i) (creation j) =
      if i = j then 1 else 0 := by
  have hi : cl55PlusToMat32 (annihilation55 i) = annihilation i :=
    cl55WittRepresentation_annihilation55 i
  have hj : cl55PlusToMat32 (creation55 j) = creation j :=
    cl55WittRepresentation_creation55 j
  rw [← hi, ← hj, algEquiv_map_superBracket cl55PlusToMat32,
    superBracket_annihilation55_creation55]
  by_cases hij : i = j <;> simp [hij]

theorem superBracket_H32_op_E_gen (i j : Fin 5) :
    superBracket false true (H32_op i) (E_gen j) =
      if i = j then F_gen j else 0 := by
  rw [← cl55PlusToMat32_H55 i, ← cl55PlusToMat32_e_pos j,
    algEquiv_map_superBracket cl55PlusToMat32]
  rw [show ι55 (e_pos j) = E55 j from rfl, superBracket_H55_E55]
  by_cases hij : i = j
  · simp only [hij, ite_true]
    exact cl55PlusToMat32_f_neg j
  · simp [hij]

theorem superBracket_H32_op_F_gen (i j : Fin 5) :
    superBracket false true (H32_op i) (F_gen j) =
      if i = j then E_gen j else 0 := by
  rw [← cl55PlusToMat32_H55 i, ← cl55PlusToMat32_f_neg j,
    algEquiv_map_superBracket cl55PlusToMat32]
  rw [show ι55 (f_neg j) = F55 j from rfl, superBracket_H55_F55]
  by_cases hij : i = j
  · simp only [hij, ite_true]
    exact cl55PlusToMat32_e_pos j
  · simp [hij]

theorem superBracket_H32_op_annihilation (i j : Fin 5) :
    superBracket false true (H32_op i) (annihilation j) =
      if i = j then annihilation j else 0 := by
  have hj : cl55PlusToMat32 (annihilation55 j) = annihilation j :=
    cl55WittRepresentation_annihilation55 j
  rw [← cl55PlusToMat32_H55 i, ← hj,
    algEquiv_map_superBracket cl55PlusToMat32, superBracket_H55_annihilation55]
  by_cases hij : i = j <;> simp [hij, hj]

theorem superBracket_H32_op_creation (i j : Fin 5) :
    superBracket false true (H32_op i) (creation j) =
      if i = j then -creation j else 0 := by
  have hj : cl55PlusToMat32 (creation55 j) = creation j :=
    cl55WittRepresentation_creation55 j
  rw [← cl55PlusToMat32_H55 i, ← hj,
    algEquiv_map_superBracket cl55PlusToMat32, superBracket_H55_creation55]
  by_cases hij : i = j <;> simp [hij, hj]

theorem superBracket_H32_op_H32_op (i j : Fin 5) :
    superBracket false false (H32_op i) (H32_op j) = 0 := by
  rw [← cl55PlusToMat32_H55 i, ← cl55PlusToMat32_H55 j,
    algEquiv_map_superBracket cl55PlusToMat32, superBracket_H55_H55, map_zero]

theorem superBracket_EFock_EFock (i j : Fin 5) :
    superBracket true true (EFock i) (EFock j) =
      if i = j then (2 : ℝ) • (1 : Module.End ℝ SCoord) else 0 := by
  dsimp [EFock]
  rw [algEquiv_map_superBracket cl55FockAlgEquiv, superBracket_E55_E55]
  by_cases hij : i = j <;> simp [hij]

theorem superBracket_FFock_FFock (i j : Fin 5) :
    superBracket true true (FFock i) (FFock j) =
      if i = j then (-2 : ℝ) • (1 : Module.End ℝ SCoord) else 0 := by
  dsimp [FFock]
  rw [algEquiv_map_superBracket cl55FockAlgEquiv, superBracket_F55_F55]
  by_cases hij : i = j
  · simp only [hij, ite_true, map_smul, map_one]
  · simp [hij]

theorem superBracket_EFock_FFock (i j : Fin 5) :
    superBracket true true (EFock i) (FFock j) = 0 := by
  dsimp [EFock, FFock]
  rw [algEquiv_map_superBracket cl55FockAlgEquiv, superBracket_E55_F55, map_zero]

theorem superBracket_bFock_bFock (i j : Fin 5) :
    superBracket true true (bFock i) (bFock j) = 0 := by
  dsimp [bFock]
  rw [algEquiv_map_superBracket cl55FockAlgEquiv,
    superBracket_annihilation55_annihilation55, map_zero]

theorem superBracket_bDagFock_bDagFock (i j : Fin 5) :
    superBracket true true (bDagFock i) (bDagFock j) = 0 := by
  dsimp [bDagFock]
  rw [algEquiv_map_superBracket cl55FockAlgEquiv,
    superBracket_creation55_creation55, map_zero]

theorem superBracket_bFock_bDagFock (i j : Fin 5) :
    superBracket true true (bFock i) (bDagFock j) =
      if i = j then 1 else 0 := by
  dsimp [bFock, bDagFock]
  rw [algEquiv_map_superBracket cl55FockAlgEquiv,
    superBracket_annihilation55_creation55]
  by_cases hij : i = j <;> simp [hij]

theorem superBracket_HFock_EFock (i j : Fin 5) :
    superBracket false true (HFock i) (EFock j) =
      if i = j then FFock j else 0 := by
  dsimp [HFock, EFock, FFock]
  rw [algEquiv_map_superBracket cl55FockAlgEquiv, superBracket_H55_E55]
  by_cases hij : i = j <;> simp [hij]

theorem superBracket_HFock_FFock (i j : Fin 5) :
    superBracket false true (HFock i) (FFock j) =
      if i = j then EFock j else 0 := by
  dsimp [HFock, FFock, EFock]
  rw [algEquiv_map_superBracket cl55FockAlgEquiv, superBracket_H55_F55]
  by_cases hij : i = j <;> simp [hij]

theorem superBracket_HFock_bFock (i j : Fin 5) :
    superBracket false true (HFock i) (bFock j) =
      if i = j then bFock j else 0 := by
  dsimp [HFock, bFock]
  rw [algEquiv_map_superBracket cl55FockAlgEquiv, superBracket_H55_annihilation55]
  by_cases hij : i = j <;> simp [hij]

theorem superBracket_HFock_bDagFock (i j : Fin 5) :
    superBracket false true (HFock i) (bDagFock j) =
      if i = j then -bDagFock j else 0 := by
  dsimp [HFock, bDagFock]
  rw [algEquiv_map_superBracket cl55FockAlgEquiv, superBracket_H55_creation55]
  by_cases hij : i = j <;> simp [hij]

theorem superBracket_HFock_HFock (i j : Fin 5) :
    superBracket false false (HFock i) (HFock j) = 0 := by
  dsimp [HFock]
  rw [algEquiv_map_superBracket cl55FockAlgEquiv, superBracket_H55_H55, map_zero]

/-! ### Super-Jacobi Identity and `4 × 4` Koszul Matrix Bridge -/

/-- General `ZMod 2` graded Jacobi identity for `SupergradedBracket.superBracket`
in any associative ring `[Ring A]`. -/
theorem superBracket_jacobi {A : Type*} [Ring A] (px py pz : Bool) (x y z : A) :
    superBracket px (xor py pz) x (superBracket py pz y z) =
      superBracket (xor px py) pz (superBracket px py x y) z +
        (if px && py then (-1 : ℤ) else (1 : ℤ)) •
          superBracket py (xor px pz) y (superBracket px pz x z) := by
  cases px <;> cases py <;> cases pz <;>
    simp [superBracket, InfoGeometry.Algebra.SupergradedBracket.commutator,
      InfoGeometry.Algebra.SupergradedBracket.anticommutator] <;> noncomm_ring

/-- Bridge to `FiniteSuperTensorKoszul.oddOddKoszulTensorMatrix`: the `4 × 4` Koszul
super-representation of two odd `1|1` blocks equals `oddOddKoszulTensorMatrix`, and their
odd–odd Koszul superbracket vanishes whereas the individual product carries the Koszul signs. -/
theorem oddOddKoszulTensorMatrix_koszul_bridge (a b c d : ℝ) :
    matrixKoszul4x4Rep ℝ
        ((oddBlock a b ᵍ⊗ₜ[ℝ] (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) ᵍ⊗ₜ[ℝ] oddBlock c d)) =
      oddOddKoszulTensorMatrix a b c d ∧
    superBracket true true
        (matrixKoszul4x4Rep ℝ (oddBlock a b ᵍ⊗ₜ[ℝ] (1 : Matrix (Fin 2) (Fin 2) ℝ)))
        (matrixKoszul4x4Rep ℝ ((1 : Matrix (Fin 2) (Fin 2) ℝ) ᵍ⊗ₜ[ℝ] oddBlock c d)) = 0 := by
  refine ⟨oddOddKoszulTensorMatrix_eq_graded_block_action ℝ a b c d, ?_⟩
  rw [superBracket_odd_odd, InfoGeometry.Algebra.SupergradedBracket.anticommutator,
    ← map_mul (matrixKoszul4x4Rep ℝ), ← map_mul (matrixKoszul4x4Rep ℝ),
    ← map_add (matrixKoszul4x4Rep ℝ)]
  have hanti :
      ((oddBlock a b ᵍ⊗ₜ[ℝ] (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) ᵍ⊗ₜ[ℝ] oddBlock c d) +
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ᵍ⊗ₜ[ℝ] oddBlock c d) *
          (oddBlock a b ᵍ⊗ₜ[ℝ] (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
          matrixSuperGrading ℝ ᵍ⊗[ℝ] matrixSuperGrading ℝ) = 0 := by
    change GradedTensorProduct.includeLeft (matrixSuperGrading ℝ) (matrixSuperGrading ℝ)
          (oddBlock a b) *
        GradedTensorProduct.includeRight (matrixSuperGrading ℝ) (matrixSuperGrading ℝ)
          (oddBlock c d) +
      GradedTensorProduct.includeRight (matrixSuperGrading ℝ) (matrixSuperGrading ℝ)
          (oddBlock c d) *
        GradedTensorProduct.includeLeft (matrixSuperGrading ℝ) (matrixSuperGrading ℝ)
          (oddBlock a b) = 0
    exact includeLeft_mul_includeRight_anticommute
      (oddBlock_mem_matrixSuperGrading_odd a b)
      (oddBlock_mem_matrixSuperGrading_odd c d)
  rw [hanti, map_zero]

/-! ## Section 3: `so(5, 5) ≤ Cl^0(5, 5)` & Separation from Purely Even Bosonic `ℤ`-Gradings -/

/-- For any quadratic form `Q`, the Clifford bivector Lie algebra `soLieAlgebra Q` lies
inside the even subalgebra `(CliffordAlgebra.even Q).toSubmodule`. -/
theorem soLieAlgebra_le_even {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) :
    (InfoGeometry.Clifford.soLieAlgebra Q).toSubmodule ≤
      (CliffordAlgebra.even Q).toSubmodule := by
  intro x hx
  change x ∈ InfoGeometry.Clifford.soLieAlgebra Q at hx
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem y hy =>
    rcases hy with ⟨⟨u, v⟩, rfl⟩
    change CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v -
        CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q u ∈
      (CliffordAlgebra.even Q).toSubmodule
    rw [CliffordAlgebra.even_toSubmodule]
    exact Submodule.sub_mem _
      (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q u v)
      (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q v u)
  | zero => exact (CliffordAlgebra.even Q).zero_mem
  | add _ _ _ _ ih1 ih2 => exact (CliffordAlgebra.even Q).add_mem ih1 ih2
  | smul r _ _ ih => exact (CliffordAlgebra.even Q).smul_mem ih r
  | lie _ _ _ _ ih1 ih2 =>
    change _ * _ - _ * _ ∈ (CliffordAlgebra.even Q).toSubmodule
    exact (CliffordAlgebra.even Q).sub_mem
      ((CliffordAlgebra.even Q).mul_mem ih1 ih2)
      ((CliffordAlgebra.even Q).mul_mem ih2 ih1)

theorem mem_even_of_mem_soLieAlgebra {x : Cl55}
    (hx : x ∈ InfoGeometry.Clifford.soLieAlgebra Q55) :
    x ∈ CliffordAlgebra.even Q55 :=
  soLieAlgebra_le_even Q55 hx

theorem soLieAlgebra_le_evenOdd_zero :
    (InfoGeometry.Clifford.soLieAlgebra Q55).toSubmodule ≤
      CliffordAlgebra.evenOdd Q55 0 := by
  rw [← CliffordAlgebra.even_toSubmodule]
  exact soLieAlgebra_le_even Q55

theorem soNN_le_even :
    (InfoGeometry.Clifford.soNN 5).toSubmodule ≤
      (CliffordAlgebra.even (Qsplit 5)).toSubmodule :=
  soLieAlgebra_le_even (Qsplit 5)

theorem mem_even_of_mem_soNN {x : Clsplit 5}
    (hx : x ∈ InfoGeometry.Clifford.soNN 5) :
    x ∈ CliffordAlgebra.even (Qsplit 5) :=
  soNN_le_even hx

theorem cl55ToKoszulTower_mem_even_of_mem_soLieAlgebra {x : Cl55}
    (hx : x ∈ InfoGeometry.Clifford.soLieAlgebra Q55) :
    cl55ToKoszulTower x ∈ (Cl11KoszulTower 5).grading 0 :=
  cl55ToKoszulTower_mem_grade 0 (soLieAlgebra_le_evenOdd_zero hx)

theorem H55_mem_soLieAlgebra (k : Fin 5) :
    H55 k ∈ InfoGeometry.Clifford.soLieAlgebra Q55 := by
  rw [H55_eq_quarter_commutator]
  exact (InfoGeometry.Clifford.soLieAlgebra Q55).smul_mem _
    (LieSubalgebra.subset_lieSpan (Set.mem_range_self (f_neg k, e_pos k)))

/-- Every element of `soLieAlgebra Q55` has zero trace in the `32 × 32` spinor realization
`MatStage 5`. -/
theorem trace_cl55PlusToMat32_eq_zero_of_mem_soLieAlgebra {X : Cl55}
    (hX : X ∈ InfoGeometry.Clifford.soLieAlgebra Q55) :
    Matrix.trace (cl55PlusToMat32 X) = 0 := by
  induction hX using LieSubalgebra.lieSpan_induction with
  | mem y hy =>
    rcases hy with ⟨⟨u, v⟩, rfl⟩
    change Matrix.trace (cl55PlusToMat32 (ι55 u * ι55 v - ι55 v * ι55 u)) = 0
    rw [map_sub, map_mul, map_mul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [map_add, Matrix.trace_add, ih1, ih2, add_zero]
  | smul r _ _ ih => rw [map_smul, Matrix.trace_smul, ih, smul_zero]
  | lie _ _ _ _ ih1 ih2 =>
    change Matrix.trace (cl55PlusToMat32 (_ * _ - _ * _)) = 0
    rw [map_sub, map_mul, map_mul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

theorem one_not_mem_soLieAlgebra :
    (1 : Cl55) ∉ InfoGeometry.Clifford.soLieAlgebra Q55 := by
  intro h1
  have htr := trace_cl55PlusToMat32_eq_zero_of_mem_soLieAlgebra h1
  rw [map_one, Matrix.trace_one, Fintype.card_eq_nat_card] at htr
  have hpos : (0 : ℝ) < (Nat.card (InfoGeometry.Clifford.TowerMatrix.Idx 5) : ℝ) := by
    exact Nat.cast_pos.mpr Nat.card_pos
  linarith

theorem smul_one_not_mem_soLieAlgebra {c : ℝ} (hc : c ≠ 0) :
    c • (1 : Cl55) ∉ InfoGeometry.Clifford.soLieAlgebra Q55 := by
  intro hc1
  apply one_not_mem_soLieAlgebra
  have h := (InfoGeometry.Clifford.soLieAlgebra Q55).smul_mem c⁻¹ hc1
  simpa [smul_smul, inv_mul_cancel₀ hc] using h

/-- On `soLieAlgebra Q55 ⊂ Cl^0(5, 5)`, every element has `ZMod 2` parity `0` (`false`), so
the Koszul superbracket is strictly the ordinary Lie commutator and stays inside `soLieAlgebra Q55`;
by contrast, `soLieAlgebra Q55` is NOT closed under the anticommutator (`H55 0` witnesses this). -/
theorem soLieAlgebra_superBracket_eq_commutator {X Y : Cl55}
    (hX : X ∈ InfoGeometry.Clifford.soLieAlgebra Q55)
    (hY : Y ∈ InfoGeometry.Clifford.soLieAlgebra Q55) :
    X ∈ CliffordAlgebra.evenOdd Q55 0 ∧
    Y ∈ CliffordAlgebra.evenOdd Q55 0 ∧
    superBracket false false X Y = ⁅X, Y⁆ ∧
    superBracket false false X Y ∈ InfoGeometry.Clifford.soLieAlgebra Q55 :=
  ⟨soLieAlgebra_le_evenOdd_zero hX,
   soLieAlgebra_le_evenOdd_zero hY,
   rfl,
   (InfoGeometry.Clifford.soLieAlgebra Q55).lie_mem hX hY⟩

theorem soLieAlgebra_not_closed_under_anticommutator :
    H55 0 ∈ InfoGeometry.Clifford.soLieAlgebra Q55 ∧
    superBracket true true (H55 0) (H55 0) = (1 / 2 : ℝ) • (1 : Cl55) ∧
    superBracket true true (H55 0) (H55 0) ∉ InfoGeometry.Clifford.soLieAlgebra Q55 := by
  have hsq : H55 0 * H55 0 = (1 / 4 : ℝ) • (1 : Cl55) := by
    dsimp [H55]
    rw [smul_mul_smul]
    have hef : E55 0 * F55 0 = -(F55 0 * E55 0) :=
      eq_neg_of_add_eq_zero_left (E55_F55_anticomm 0 0)
    have hfe2 : (F55 0 * E55 0) * (F55 0 * E55 0) = 1 := by
      calc
        (F55 0 * E55 0) * (F55 0 * E55 0) = F55 0 * (E55 0 * F55 0) * E55 0 := by noncomm_ring
        _ = F55 0 * (-(F55 0 * E55 0)) * E55 0 := by rw [hef]
        _ = -((F55 0 * F55 0) * (E55 0 * E55 0)) := by noncomm_ring
        _ = -((-1) * 1) := by rw [F55_sq, E55_sq]
        _ = 1 := by noncomm_ring
    rw [hfe2]
    norm_num
  have hanti : superBracket true true (H55 0) (H55 0) = (1 / 2 : ℝ) • (1 : Cl55) := by
    rw [superBracket_odd_odd, InfoGeometry.Algebra.SupergradedBracket.anticommutator,
      hsq, ← two_smul ℝ, smul_smul]
    norm_num
  refine ⟨H55_mem_soLieAlgebra 0, hanti, ?_⟩
  rw [hanti]
  exact smul_one_not_mem_soLieAlgebra (by norm_num)

/-! ### Separation from the Bosonic 5-Grading `ConformalLieAlgebra55.gradeSpaceEven` -/

/-- Every element of `ConformalLieAlgebra55.gradeSpaceEven g` (including odd integer grades
`g = .posOne, .negOne`) lies in the `ZMod 2`-even subalgebra `CliffordAlgebra.even (Qsplit 5)`. -/
theorem gradeSpaceEven_le_even (g : ConformalGrade) :
    (ConformalLieAlgebra55.gradeSpaceEven g).map
        (Subalgebra.toSubmodule (CliffordAlgebra.even (Qsplit 5))).subtype ≤
      (CliffordAlgebra.even (Qsplit 5)).toSubmodule := by
  rintro x ⟨y, _, rfl⟩
  exact y.2

theorem gradeSpaceEven_val_mem_even (g : ConformalGrade)
    (x : ConformalLieAlgebra55.gradeSpaceEven g) :
    (x.1 : Clsplit 5) ∈ CliffordAlgebra.even (Qsplit 5) :=
  x.1.2

theorem gradeSpaceEven_val_mem_evenOdd_zero (g : ConformalGrade)
    (x : ConformalLieAlgebra55.gradeSpaceEven g) :
    (x.1 : Clsplit 5) ∈ CliffordAlgebra.evenOdd (Qsplit 5) 0 := by
  rw [← CliffordAlgebra.even_toSubmodule]
  exact x.1.2

private theorem adD_v5_eq_neg_v5 : adD v5 = -v5 := by
  have h1 := theta_adD u5
  change thetaOp (D * u5 - u5 * D) = -adD (thetaOp u5) at h1
  rw [adD_u5, theta_u5] at h1
  exact neg_eq_iff_eq_neg.mp h1.symm

private def w3_vec : SplitSpace 5 :=
  tailLift 4 (tailLift 3 (headPair 2 (1, 0)))

private def w3_cl : Clsplit 5 :=
  CliffordAlgebra.ι (Qsplit 5) w3_vec

private theorem w3_sq : w3_cl * w3_cl = 1 := by
  dsimp [w3_cl, w3_vec]
  rw [CliffordAlgebra.ι_sq_scalar, quad_tailLift, quad_tailLift, quad_headPair,
    InfoGeometry.CliffordTower.Q11_apply]
  norm_num

private theorem u5_w3_anti : u5 * w3_cl = -(w3_cl * u5) := by
  dsimp [u5, w3_cl, w3_vec]
  exact eq_neg_of_add_eq_zero_left
    (gammaHeadNullMinus_mul_gammaTail_add_swap 4 (tailLift 3 (headPair 2 (1, 0))))

private theorem v5_w3_anti : v5 * w3_cl = -(w3_cl * v5) := by
  dsimp [v5, w3_cl, w3_vec]
  exact eq_neg_of_add_eq_zero_left
    (gammaHeadNullPlus_mul_gammaTail_add_swap 4 (tailLift 3 (headPair 2 (1, 0))))

private theorem w3_u4_anti : u4 * w3_cl = -(w3_cl * u4) := by
  dsimp [u4, w3_cl, w3_vec]
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := Qsplit 5)
    (tailLift 4 (headNullMinus 3)) (tailLift 4 (tailLift 3 (headPair 2 (1, 0))))
  have hpol : QuadraticMap.polar (Qsplit 5)
      (tailLift 4 (headNullMinus 3))
      (tailLift 4 (tailLift 3 (headPair 2 (1, 0)))) = 0 := by
    have hsum :
        tailLift 4 (headNullMinus 3) + tailLift 4 (tailLift 3 (headPair 2 (1, 0))) =
          tailLift 4 (headNullMinus 3 + tailLift 3 (headPair 2 (1, 0))) := by
      simp [tailLift]
    rw [QuadraticMap.polar, hsum, quad_tailLift, quad_tailLift, quad_tailLift]
    simp [headNullMinus, headPair, tailLift, Qsplit]
  rw [hpol, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem w3_v4_anti : v4 * w3_cl = -(w3_cl * v4) := by
  dsimp [v4, w3_cl, w3_vec]
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := Qsplit 5)
    (tailLift 4 (headNullPlus 3)) (tailLift 4 (tailLift 3 (headPair 2 (1, 0))))
  have hpol : QuadraticMap.polar (Qsplit 5)
      (tailLift 4 (headNullPlus 3))
      (tailLift 4 (tailLift 3 (headPair 2 (1, 0)))) = 0 := by
    have hsum :
        tailLift 4 (headNullPlus 3) + tailLift 4 (tailLift 3 (headPair 2 (1, 0))) =
          tailLift 4 (headNullPlus 3 + tailLift 3 (headPair 2 (1, 0))) := by
      simp [tailLift]
    rw [QuadraticMap.polar, hsum, quad_tailLift, quad_tailLift, quad_tailLift]
    simp [headNullPlus, headPair, tailLift, Qsplit]
  rw [hpol, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem adD_w3_eq_zero : adD w3_cl = 0 := by
  change D * w3_cl - w3_cl * D = 0
  dsimp [D, D5, D4]
  have hD5 : (u5 * v5 - v5 * u5) * w3_cl - w3_cl * (u5 * v5 - v5 * u5) = 0 := by
    have h1 : (u5 * v5) * w3_cl = w3_cl * (u5 * v5) := by
      calc (u5 * v5) * w3_cl = u5 * (v5 * w3_cl) := mul_assoc _ _ _
        _ = u5 * (-(w3_cl * v5)) := by rw [v5_w3_anti]
        _ = -((u5 * w3_cl) * v5) := by noncomm_ring
        _ = -((-(w3_cl * u5)) * v5) := by rw [u5_w3_anti]
        _ = w3_cl * (u5 * v5) := by noncomm_ring
    have h2 : (v5 * u5) * w3_cl = w3_cl * (v5 * u5) := by
      calc (v5 * u5) * w3_cl = v5 * (u5 * w3_cl) := mul_assoc _ _ _
        _ = v5 * (-(w3_cl * u5)) := by rw [u5_w3_anti]
        _ = -((v5 * w3_cl) * u5) := by noncomm_ring
        _ = -((-(w3_cl * v5)) * u5) := by rw [v5_w3_anti]
        _ = w3_cl * (v5 * u5) := by noncomm_ring
    rw [sub_mul, mul_sub, h1, h2, sub_self]
  have hD4 : (u4 * v4 - v4 * u4) * w3_cl - w3_cl * (u4 * v4 - v4 * u4) = 0 := by
    have h1 : (u4 * v4) * w3_cl = w3_cl * (u4 * v4) := by
      calc (u4 * v4) * w3_cl = u4 * (v4 * w3_cl) := mul_assoc _ _ _
        _ = u4 * (-(w3_cl * v4)) := by rw [w3_v4_anti]
        _ = -((u4 * w3_cl) * v4) := by noncomm_ring
        _ = -((-(w3_cl * u4)) * v4) := by rw [w3_u4_anti]
        _ = w3_cl * (u4 * v4) := by noncomm_ring
    have h2 : (v4 * u4) * w3_cl = w3_cl * (v4 * u4) := by
      calc (v4 * u4) * w3_cl = v4 * (u4 * w3_cl) := mul_assoc _ _ _
        _ = v4 * (-(w3_cl * u4)) := by rw [w3_u4_anti]
        _ = -((v4 * w3_cl) * u4) := by noncomm_ring
        _ = -((-(w3_cl * v4)) * u4) := by rw [w3_v4_anti]
        _ = w3_cl * (v4 * u4) := by noncomm_ring
    rw [sub_mul, mul_sub, h1, h2, sub_self]
  rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc,
    Algebra.mul_smul_comm, Algebra.mul_smul_comm]
  calc
    (1 / 2 : ℝ) • ((u5 * v5 - v5 * u5) * w3_cl) + (1 / 2 : ℝ) • ((u4 * v4 - v4 * u4) * w3_cl) -
        ((1 / 2 : ℝ) • (w3_cl * (u5 * v5 - v5 * u5)) +
          (1 / 2 : ℝ) • (w3_cl * (u4 * v4 - v4 * u4))) =
      (1 / 2 : ℝ) • ((u5 * v5 - v5 * u5) * w3_cl - w3_cl * (u5 * v5 - v5 * u5)) +
      (1 / 2 : ℝ) • ((u4 * v4 - v4 * u4) * w3_cl - w3_cl * (u4 * v4 - v4 * u4)) := by
        simp only [smul_sub]; abel
    _ = 0 := by rw [hD5, hD4, smul_zero, add_zero]

/-- Explicit `ZMod 2`-even (`0`) witness in `soNN 5` having odd bosonic `ℤ`-grade `+1`. -/
def conformalPosOneWitness : CliffordAlgebra.even (Qsplit 5) :=
  ⟨u5 * w3_cl, by
    have hmem : u5 * w3_cl ∈ (CliffordAlgebra.even (Qsplit 5)).toSubmodule := by
      rw [CliffordAlgebra.even_toSubmodule]
      exact CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero (Qsplit 5) _ _
    exact hmem⟩

/-- Explicit `ZMod 2`-even (`0`) witness in `soNN 5` having odd bosonic `ℤ`-grade `-1`. -/
def conformalNegOneWitness : CliffordAlgebra.even (Qsplit 5) :=
  ⟨v5 * w3_cl, by
    have hmem : v5 * w3_cl ∈ (CliffordAlgebra.even (Qsplit 5)).toSubmodule := by
      rw [CliffordAlgebra.even_toSubmodule]
      exact CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero (Qsplit 5) _ _
    exact hmem⟩

theorem conformalPosOneWitness_mem_soNN :
    conformalPosOneWitness.1 ∈ InfoGeometry.Clifford.soNN 5 := by
  have heq : conformalPosOneWitness.1 =
      (1 / 2 : ℝ) • ⁅CliffordAlgebra.ι (Qsplit 5) (headNullMinus 4),
        CliffordAlgebra.ι (Qsplit 5) w3_vec⁆ := by
    change u5 * w3_cl = (1 / 2 : ℝ) • (u5 * w3_cl - w3_cl * u5)
    have hwu : w3_cl * u5 = -(u5 * w3_cl) :=
      eq_neg_of_add_eq_zero_right (by rw [u5_w3_anti, neg_add_cancel])
    rw [hwu, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  rw [heq]
  exact (InfoGeometry.Clifford.soNN 5).smul_mem _
    (LieSubalgebra.subset_lieSpan (Set.mem_range_self (headNullMinus 4, w3_vec)))

theorem conformalNegOneWitness_mem_soNN :
    conformalNegOneWitness.1 ∈ InfoGeometry.Clifford.soNN 5 := by
  have heq : conformalNegOneWitness.1 =
      (1 / 2 : ℝ) • ⁅CliffordAlgebra.ι (Qsplit 5) (headNullPlus 4),
        CliffordAlgebra.ι (Qsplit 5) w3_vec⁆ := by
    change v5 * w3_cl = (1 / 2 : ℝ) • (v5 * w3_cl - w3_cl * v5)
    have hwv : w3_cl * v5 = -(v5 * w3_cl) :=
      eq_neg_of_add_eq_zero_right (by rw [v5_w3_anti, neg_add_cancel])
    rw [hwv, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  rw [heq]
  exact (InfoGeometry.Clifford.soNN 5).smul_mem _
    (LieSubalgebra.subset_lieSpan (Set.mem_range_self (headNullPlus 4, w3_vec)))

theorem conformalPosOneWitness_mem_gradeSpaceEven :
    conformalPosOneWitness ∈ ConformalLieAlgebra55.gradeSpaceEven .posOne := by
  change adD (u5 * w3_cl) - (toInt ConformalGrade.posOne : ℝ) • (u5 * w3_cl) = 0
  rw [adD_mul]
  change (D * u5 - u5 * D) * w3_cl + u5 * adD w3_cl -
    (toInt ConformalGrade.posOne : ℝ) • (u5 * w3_cl) = 0
  rw [adD_u5, adD_w3_eq_zero, mul_zero, add_zero]
  simp [toInt]

theorem conformalNegOneWitness_mem_gradeSpaceEven :
    conformalNegOneWitness ∈ ConformalLieAlgebra55.gradeSpaceEven .negOne := by
  change adD (v5 * w3_cl) - (toInt ConformalGrade.negOne : ℝ) • (v5 * w3_cl) = 0
  rw [adD_mul, adD_v5_eq_neg_v5, adD_w3_eq_zero, mul_zero, add_zero]
  simp [toInt, neg_mul]

/-- Formal separation theorem on `ConformalLieAlgebra55`:
`X = u5 * w3_cl` and `Y = v5 * w3_cl` are nonzero `soNN 5` elements in `gradeSpaceEven .posOne`
and `gradeSpaceEven .negOne` (odd integers `±1`), yet both lie in `CliffordAlgebra.even (Qsplit 5)`
(`ZMod 2` parity `0`), so their true superbracket `superBracket false false X Y = -2 • D5` stays in
`soNN 5`, whereas the naive integer-parity anticommutator `superBracket true true X Y = -1` leaves
`soNN 5`. -/
theorem conformalGrade_even_vs_koszul_superbracket_separation :
    conformalPosOneWitness.1 ≠ 0 ∧
    conformalNegOneWitness.1 ≠ 0 ∧
    conformalPosOneWitness.1 ∈ CliffordAlgebra.evenOdd (Qsplit 5) 0 ∧
    conformalNegOneWitness.1 ∈ CliffordAlgebra.evenOdd (Qsplit 5) 0 ∧
    superBracket false false conformalPosOneWitness.1 conformalNegOneWitness.1 =
      -(2 : ℝ) • D5 ∧
    superBracket false false conformalPosOneWitness.1 conformalNegOneWitness.1 ∈
      InfoGeometry.Clifford.soNN 5 ∧
    superBracket true true conformalPosOneWitness.1 conformalNegOneWitness.1 = -1 ∧
    superBracket true true conformalPosOneWitness.1 conformalNegOneWitness.1 ∉
      InfoGeometry.Clifford.soNN 5 ∧
    superBracket false false conformalPosOneWitness.1 conformalNegOneWitness.1 ≠
      superBracket true true conformalPosOneWitness.1 conformalNegOneWitness.1 := by
  have hwu : w3_cl * u5 = -(u5 * w3_cl) :=
    eq_neg_of_add_eq_zero_right (by rw [u5_w3_anti, neg_add_cancel])
  have hwv : w3_cl * v5 = -(v5 * w3_cl) :=
    eq_neg_of_add_eq_zero_right (by rw [v5_w3_anti, neg_add_cancel])
  have hXY : conformalPosOneWitness.1 * conformalNegOneWitness.1 = -(u5 * v5) := by
    change (u5 * w3_cl) * (v5 * w3_cl) = -(u5 * v5)
    calc
      (u5 * w3_cl) * (v5 * w3_cl) = u5 * (w3_cl * v5) * w3_cl := by noncomm_ring
      _ = u5 * (-(v5 * w3_cl)) * w3_cl := by rw [hwv]
      _ = -(u5 * v5) * (w3_cl * w3_cl) := by noncomm_ring
      _ = -(u5 * v5) := by rw [w3_sq, mul_one]
  have hYX : conformalNegOneWitness.1 * conformalPosOneWitness.1 = -(v5 * u5) := by
    change (v5 * w3_cl) * (u5 * w3_cl) = -(v5 * u5)
    calc
      (v5 * w3_cl) * (u5 * w3_cl) = v5 * (w3_cl * u5) * w3_cl := by noncomm_ring
      _ = v5 * (-(u5 * w3_cl)) * w3_cl := by rw [hwu]
      _ = -(v5 * u5) * (w3_cl * w3_cl) := by noncomm_ring
      _ = -(v5 * u5) := by rw [w3_sq, mul_one]
  have hcomm : superBracket false false conformalPosOneWitness.1 conformalNegOneWitness.1 =
      -(2 : ℝ) • D5 := by
    rw [superBracket_even_left, InfoGeometry.Algebra.SupergradedBracket.commutator, hXY, hYX]
    dsimp [D5]
    rw [neg_smul, smul_smul]
    norm_num
    noncomm_ring
  have hanti : superBracket true true conformalPosOneWitness.1 conformalNegOneWitness.1 = -1 := by
    rw [superBracket_odd_odd, InfoGeometry.Algebra.SupergradedBracket.anticommutator, hXY, hYX]
    have hsum : -(u5 * v5) + -(v5 * u5) = -(u5 * v5 + v5 * u5) := by abel
    rw [hsum, u5_v5_add_v5_u5]
  have hneg1_ne_zero : (-1 : Clsplit 5) ≠ 0 := by
    intro h0
    have h0' := congrArg cl55ToSplitCl55.symm h0
    rw [map_neg, map_one, map_zero] at h0'
    have htr := congrArg (fun z => Matrix.trace (cl55PlusToMat32 z)) h0'
    rw [map_neg, map_one, map_zero, Matrix.trace_neg, Matrix.trace_one, Matrix.trace_zero,
      Fintype.card_eq_nat_card] at htr
    have hpos : (0 : ℝ) < (Nat.card (InfoGeometry.Clifford.TowerMatrix.Idx 5) : ℝ) :=
      Nat.cast_pos.mpr Nat.card_pos
    linarith
  have hX_ne : conformalPosOneWitness.1 ≠ 0 := by
    intro hX0
    apply hneg1_ne_zero
    rw [← hanti, superBracket_odd_odd, InfoGeometry.Algebra.SupergradedBracket.anticommutator,
      hX0, zero_mul, mul_zero, add_zero]
  have hY_ne : conformalNegOneWitness.1 ≠ 0 := by
    intro hY0
    apply hneg1_ne_zero
    rw [← hanti, superBracket_odd_odd, InfoGeometry.Algebra.SupergradedBracket.anticommutator,
      hY0, zero_mul, mul_zero, add_zero]
  have hcomm_mem :
      superBracket false false conformalPosOneWitness.1 conformalNegOneWitness.1 ∈
        InfoGeometry.Clifford.soNN 5 := by
    change conformalPosOneWitness.1 * conformalNegOneWitness.1 -
        conformalNegOneWitness.1 * conformalPosOneWitness.1 ∈ InfoGeometry.Clifford.soNN 5
    exact (InfoGeometry.Clifford.soNN 5).lie_mem
      conformalPosOneWitness_mem_soNN conformalNegOneWitness_mem_soNN
  have hanti_not_mem :
      superBracket true true conformalPosOneWitness.1 conformalNegOneWitness.1 ∉
        InfoGeometry.Clifford.soNN 5 := by
    rw [hanti]
    intro hmem
    have hpre : (-1 : Cl55) ∈ InfoGeometry.Clifford.soLieAlgebra Q55 := by
      have h1 : cl55ToSplitCl55.symm (-1 : Clsplit 5) = (-1 : Cl55) := by simp
      rw [← h1]
      have hback : ∀ {z : Clsplit 5}, z ∈ InfoGeometry.Clifford.soNN 5 →
          cl55ToSplitCl55.symm z ∈ InfoGeometry.Clifford.soLieAlgebra Q55 := by
        intro z hz
        induction hz using LieSubalgebra.lieSpan_induction with
        | mem y hy =>
          rcases hy with ⟨⟨a, b⟩, rfl⟩
          have ha : a = q55ToSplit5 (q55ToSplit5.symm a) := (q55ToSplit5.apply_symm_apply a).symm
          have hb : b = q55ToSplit5 (q55ToSplit5.symm b) := (q55ToSplit5.apply_symm_apply b).symm
          change cl55ToSplitCl55.symm
              (CliffordAlgebra.ι (Qsplit 5) a * CliffordAlgebra.ι (Qsplit 5) b -
               CliffordAlgebra.ι (Qsplit 5) b * CliffordAlgebra.ι (Qsplit 5) a) ∈
            InfoGeometry.Clifford.soLieAlgebra Q55
          rw [ha, hb, ← cl55ToSplitCl55_map_ι, ← cl55ToSplitCl55_map_ι,
            ← map_mul cl55ToSplitCl55, ← map_mul cl55ToSplitCl55,
            ← map_sub cl55ToSplitCl55, AlgEquiv.symm_apply_apply]
          exact LieSubalgebra.subset_lieSpan
            (Set.mem_range_self (q55ToSplit5.symm a, q55ToSplit5.symm b))
        | zero => simp
        | add _ _ _ _ ih1 ih2 =>
          rw [map_add]; exact (InfoGeometry.Clifford.soLieAlgebra Q55).add_mem ih1 ih2
        | smul r _ _ ih =>
          rw [map_smul]; exact (InfoGeometry.Clifford.soLieAlgebra Q55).smul_mem r ih
        | lie _ _ _ _ ih1 ih2 =>
          change cl55ToSplitCl55.symm (_ * _ - _ * _) ∈ InfoGeometry.Clifford.soLieAlgebra Q55
          rw [map_sub, map_mul, map_mul]
          exact (InfoGeometry.Clifford.soLieAlgebra Q55).lie_mem ih1 ih2
      exact hback hmem
    apply smul_one_not_mem_soLieAlgebra (c := -1) (by norm_num)
    simpa using hpre
  refine ⟨hX_ne, hY_ne,
    gradeSpaceEven_val_mem_evenOdd_zero .posOne
      ⟨conformalPosOneWitness, conformalPosOneWitness_mem_gradeSpaceEven⟩,
    gradeSpaceEven_val_mem_evenOdd_zero .negOne
      ⟨conformalNegOneWitness, conformalNegOneWitness_mem_gradeSpaceEven⟩,
    hcomm, hcomm_mem, hanti, hanti_not_mem, ?_⟩
  intro heq
  rw [heq] at hcomm_mem
  exact hanti_not_mem hcomm_mem

/-! ### Bridge to `Cl55FockSupergradedRepresentation` and `ConformalGeneratorLemmas55.D` -/

private def bivectorWittSubmodule : Submodule ℝ Cl55 :=
  Submodule.span ℝ
    (Set.range (fun p : Fin 5 × Fin 5 => creation55 p.1 * creation55 p.2) ∪
     Set.range (fun p : Fin 5 × Fin 5 => annihilation55 p.1 * annihilation55 p.2) ∪
     Set.range (fun p : Fin 5 × Fin 5 => mixedGenerator55 p.1 p.2))

private theorem bivectorWittSubmodule_le_even_grades :
    bivectorWittSubmodule ≤
      cl55GradeSubmodule (-2) ⊔ cl55GradeSubmodule 0 ⊔ cl55GradeSubmodule 2 := by
  refine Submodule.span_le.mpr ?_
  rintro x ((⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩)
  · exact Submodule.mem_sup_right (creation55_mul_creation55_mem_grade_two i j)
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left
      (annihilation55_mul_annihilation55_mem_grade_neg_two i j))
  · refine Submodule.mem_sup_left (Submodule.mem_sup_right ?_)
    by_cases hij : i = j
    · subst j
      change HasOperatorGrade numberOperator55 (mixedGenerator55 i i) 0
      unfold HasOperatorGrade mixedGenerator55
      simp only [ite_true, Int.cast_zero, zero_smul]
      have h0 := creation55_mul_annihilation55_mem_grade_zero i i
      change numberOperator55 * (creation55 i * annihilation55 i) -
          (creation55 i * annihilation55 i) * numberOperator55 =
        ((0 : ℤ) : ℝ) • (creation55 i * annihilation55 i) at h0
      rw [Int.cast_zero, zero_smul] at h0
      have hcomm : numberOperator55 * ((1 / 2 : ℝ) • (1 : Cl55)) -
          ((1 / 2 : ℝ) • (1 : Cl55)) * numberOperator55 = 0 := by
        simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      rw [mul_sub, sub_mul]
      calc
        numberOperator55 * (creation55 i * annihilation55 i) -
            numberOperator55 * ((1 / 2 : ℝ) • (1 : Cl55)) -
          ((creation55 i * annihilation55 i) * numberOperator55 -
            ((1 / 2 : ℝ) • (1 : Cl55)) * numberOperator55) =
          (numberOperator55 * (creation55 i * annihilation55 i) -
            (creation55 i * annihilation55 i) * numberOperator55) -
          (numberOperator55 * ((1 / 2 : ℝ) • (1 : Cl55)) -
            ((1 / 2 : ℝ) • (1 : Cl55)) * numberOperator55) := by abel
        _ = 0 := by rw [h0, hcomm, sub_zero]
    · change HasOperatorGrade numberOperator55 (mixedGenerator55 i j) 0
      unfold mixedGenerator55
      simp only [hij, ite_false, sub_zero]
      exact creation55_mul_annihilation55_mem_grade_zero i j

private theorem ι55_mem_span_witt (v : V55) :
    ι55 v ∈ Submodule.span ℝ (Set.range creation55 ∪ Set.range annihilation55) := by
  have hv : v = ∑ k : Fin 5, (v.1 k • e_pos k + v.2 k • f_neg k) := by
    ext i <;> simp [e_pos, f_neg, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
  rw [hv, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [map_add, map_smul, map_smul]
  have he : ι55 (e_pos k) = annihilation55 k + creation55 k := by
    dsimp [annihilation55, creation55, n_pair, nbar_pair]
    rw [map_add, map_sub, ← smul_add]
    have hsum : (ι55 (e_pos k) + ι55 (f_neg k)) + (ι55 (e_pos k) - ι55 (f_neg k)) =
        (2 : ℝ) • ι55 (e_pos k) := by
      rw [two_smul]; abel
    rw [hsum, smul_smul]
    norm_num
  have hf : ι55 (f_neg k) = annihilation55 k - creation55 k := by
    dsimp [annihilation55, creation55, n_pair, nbar_pair]
    rw [map_add, map_sub, ← smul_sub]
    have hdiff : (ι55 (e_pos k) + ι55 (f_neg k)) - (ι55 (e_pos k) - ι55 (f_neg k)) =
        (2 : ℝ) • ι55 (f_neg k) := by
      rw [two_smul]; abel
    rw [hdiff, smul_smul]
    norm_num
  have hcr : creation55 k ∈ Submodule.span ℝ (Set.range creation55 ∪ Set.range annihilation55) :=
    Submodule.subset_span (Or.inl (Set.mem_range_self k))
  have han : annihilation55 k ∈ Submodule.span ℝ (Set.range creation55 ∪ Set.range annihilation55) :=
    Submodule.subset_span (Or.inr (Set.mem_range_self k))
  rw [he, hf]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.add_mem _ han hcr))
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ han hcr))

private theorem witt_commutator_mem_bivectorWittSubmodule {a b : Cl55}
    (ha : a ∈ Submodule.span ℝ (Set.range creation55 ∪ Set.range annihilation55))
    (hb : b ∈ Submodule.span ℝ (Set.range creation55 ∪ Set.range annihilation55)) :
    a * b - b * a ∈ bivectorWittSubmodule := by
  induction ha using Submodule.span_induction generalizing b with
  | mem x hx =>
    induction hb using Submodule.span_induction with
    | mem y hy =>
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hcc : creation55 j * creation55 i = -(creation55 i * creation55 j) :=
          eq_neg_of_add_eq_zero_right (creation55_anticommutator i j)
        rw [hcc, sub_neg_eq_add, ← two_smul ℝ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inl ⟨(i, j), rfl⟩)))
      · have hcar : annihilation55 j * creation55 i =
            (if i = j then 1 else 0) - creation55 i * annihilation55 j := by
          have h := annihilation55_creation55_anticommutator_eq j i
          by_cases hij : i = j
          · subst j; simpa using eq_sub_of_add_eq h
          · simpa [hij, Ne.symm hij] using eq_sub_of_add_eq h
        have hcalc : creation55 i * annihilation55 j - annihilation55 j * creation55 i =
            (2 : ℝ) • mixedGenerator55 i j := by
          rw [hcar]
          dsimp [mixedGenerator55]
          by_cases hij : i = j
          · subst j
            simp only [ite_true, smul_sub, smul_smul]
            norm_num
            rw [two_smul ℝ]
            abel
          · simp only [hij, ite_false, zero_sub, sub_neg_eq_add, sub_zero, two_smul]
        rw [hcalc]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨(i, j), rfl⟩))
      · have hcar : annihilation55 i * creation55 j =
            (if j = i then 1 else 0) - creation55 j * annihilation55 i := by
          have h := annihilation55_creation55_anticommutator_eq i j
          by_cases hij : j = i
          · subst i; simpa using eq_sub_of_add_eq h
          · simpa [hij, Ne.symm hij] using eq_sub_of_add_eq h
        have hcalc : annihilation55 i * creation55 j - creation55 j * annihilation55 i =
            (-2 : ℝ) • mixedGenerator55 j i := by
          rw [hcar]
          dsimp [mixedGenerator55]
          by_cases hij : j = i
          · subst i
            simp only [ite_true, neg_smul, smul_sub, smul_smul]
            norm_num
            rw [two_smul ℝ]
            abel
          · simp only [hij, ite_false, zero_sub, sub_zero, neg_smul, two_smul]
            abel
        rw [hcalc]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨(j, i), rfl⟩))
      · have haa : annihilation55 j * annihilation55 i = -(annihilation55 i * annihilation55 j) :=
          eq_neg_of_add_eq_zero_right (annihilation55_anticommutator i j)
        rw [haa, sub_neg_eq_add, ← two_smul ℝ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inr ⟨(i, j), rfl⟩)))
    | zero => simp
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      have h : x * (y₁ + y₂) - (y₁ + y₂) * x = (x * y₁ - y₁ * x) + (x * y₂ - y₂ * x) := by
        noncomm_ring
      rw [h]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul r y _ ih =>
      have h : x * (r • y) - (r • y) * x = r • (x * y - y * x) := by
        simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
      rw [h]
      exact Submodule.smul_mem _ _ ih
  | zero => simp
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    have h : (x₁ + x₂) * b - b * (x₁ + x₂) = (x₁ * b - b * x₁) + (x₂ * b - b * x₂) := by
      noncomm_ring
    rw [h]
    exact Submodule.add_mem _ (ih₁ hb) (ih₂ hb)
  | smul r x _ ih =>
    have h : (r • x) * b - b * (r • x) = r • (x * b - b * x) := by
      simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
    rw [h]
    exact Submodule.smul_mem _ _ (ih hb)

private theorem creation_pair_comm_creation_pair (i j k l : Fin 5) :
    (creation55 i * creation55 j) * (creation55 k * creation55 l) -
      (creation55 k * creation55 l) * (creation55 i * creation55 j) = 0 := by
  have hik : creation55 i * creation55 k = -(creation55 k * creation55 i) :=
    eq_neg_of_add_eq_zero_left (creation55_anticommutator i k)
  have hil : creation55 i * creation55 l = -(creation55 l * creation55 i) :=
    eq_neg_of_add_eq_zero_left (creation55_anticommutator i l)
  have hjk : creation55 j * creation55 k = -(creation55 k * creation55 j) :=
    eq_neg_of_add_eq_zero_left (creation55_anticommutator j k)
  have hjl : creation55 j * creation55 l = -(creation55 l * creation55 j) :=
    eq_neg_of_add_eq_zero_left (creation55_anticommutator j l)
  have hswap : (creation55 i * creation55 j) * (creation55 k * creation55 l) =
      (creation55 k * creation55 l) * (creation55 i * creation55 j) := by
    calc
      (creation55 i * creation55 j) * (creation55 k * creation55 l) =
          creation55 i * (creation55 j * creation55 k) * creation55 l := by noncomm_ring
      _ = -(creation55 i * creation55 k) * (creation55 j * creation55 l) := by
        rw [hjk]; noncomm_ring
      _ = -(-(creation55 k * creation55 i)) * (-(creation55 l * creation55 j)) := by
        rw [hik, hjl]
      _ = -(creation55 k * (creation55 i * creation55 l) * creation55 j) := by noncomm_ring
      _ = -(creation55 k * (-(creation55 l * creation55 i)) * creation55 j) := by rw [hil]
      _ = (creation55 k * creation55 l) * (creation55 i * creation55 j) := by noncomm_ring
  rw [hswap, sub_self]

private theorem annihilation_pair_comm_annihilation_pair (i j k l : Fin 5) :
    (annihilation55 i * annihilation55 j) * (annihilation55 k * annihilation55 l) -
      (annihilation55 k * annihilation55 l) * (annihilation55 i * annihilation55 j) = 0 := by
  have hik : annihilation55 i * annihilation55 k = -(annihilation55 k * annihilation55 i) :=
    eq_neg_of_add_eq_zero_left (annihilation55_anticommutator i k)
  have hil : annihilation55 i * annihilation55 l = -(annihilation55 l * annihilation55 i) :=
    eq_neg_of_add_eq_zero_left (annihilation55_anticommutator i l)
  have hjk : annihilation55 j * annihilation55 k = -(annihilation55 k * annihilation55 j) :=
    eq_neg_of_add_eq_zero_left (annihilation55_anticommutator j k)
  have hjl : annihilation55 j * annihilation55 l = -(annihilation55 l * annihilation55 j) :=
    eq_neg_of_add_eq_zero_left (annihilation55_anticommutator j l)
  have hswap : (annihilation55 i * annihilation55 j) * (annihilation55 k * annihilation55 l) =
      (annihilation55 k * annihilation55 l) * (annihilation55 i * annihilation55 j) := by
    calc
      (annihilation55 i * annihilation55 j) * (annihilation55 k * annihilation55 l) =
          annihilation55 i * (annihilation55 j * annihilation55 k) * annihilation55 l := by
        noncomm_ring
      _ = -(annihilation55 i * annihilation55 k) * (annihilation55 j * annihilation55 l) := by
        rw [hjk]; noncomm_ring
      _ = -(-(annihilation55 k * annihilation55 i)) * (-(annihilation55 l * annihilation55 j)) := by
        rw [hik, hjl]
      _ = -(annihilation55 k * (annihilation55 i * annihilation55 l) * annihilation55 j) := by
        noncomm_ring
      _ = -(annihilation55 k * (-(annihilation55 l * annihilation55 i)) * annihilation55 j) := by
        rw [hil]
      _ = (annihilation55 k * annihilation55 l) * (annihilation55 i * annihilation55 j) := by
        noncomm_ring
  rw [hswap, sub_self]

private theorem mixedGenerator_comm_creation_pair (i j k l : Fin 5) :
    mixedGenerator55 i j * (creation55 k * creation55 l) -
      (creation55 k * creation55 l) * mixedGenerator55 i j =
    (if j = k then creation55 i * creation55 l else 0) +
      (if j = l then creation55 k * creation55 i else 0) := by
  have h1 := mixedGenerator55_commutator_creation i j k
  have h2 := mixedGenerator55_commutator_creation i j l
  calc
    mixedGenerator55 i j * (creation55 k * creation55 l) -
        (creation55 k * creation55 l) * mixedGenerator55 i j =
      (mixedGenerator55 i j * creation55 k - creation55 k * mixedGenerator55 i j) *
          creation55 l +
        creation55 k *
          (mixedGenerator55 i j * creation55 l - creation55 l * mixedGenerator55 i j) := by
      noncomm_ring
    _ = (if j = k then creation55 i else 0) * creation55 l +
        creation55 k * (if j = l then creation55 i else 0) := by rw [h1, h2]
    _ = (if j = k then creation55 i * creation55 l else 0) +
        (if j = l then creation55 k * creation55 i else 0) := by
      by_cases hjk : j = k <;> by_cases hjl : j = l <;> simp [hjk, hjl]

private theorem mixedGenerator_comm_annihilation_pair (i j k l : Fin 5) :
    mixedGenerator55 i j * (annihilation55 k * annihilation55 l) -
      (annihilation55 k * annihilation55 l) * mixedGenerator55 i j =
    (if i = k then -(annihilation55 j * annihilation55 l) else 0) +
      (if i = l then -(annihilation55 k * annihilation55 j) else 0) := by
  have h1 := mixedGenerator55_commutator_annihilation i j k
  have h2 := mixedGenerator55_commutator_annihilation i j l
  calc
    mixedGenerator55 i j * (annihilation55 k * annihilation55 l) -
        (annihilation55 k * annihilation55 l) * mixedGenerator55 i j =
      (mixedGenerator55 i j * annihilation55 k - annihilation55 k * mixedGenerator55 i j) *
          annihilation55 l +
        annihilation55 k *
          (mixedGenerator55 i j * annihilation55 l - annihilation55 l * mixedGenerator55 i j) := by
      noncomm_ring
    _ = (if i = k then -(annihilation55 j) else 0) * annihilation55 l +
        annihilation55 k * (if i = l then -(annihilation55 j) else 0) := by rw [h1, h2]
    _ = (if i = k then -(annihilation55 j * annihilation55 l) else 0) +
        (if i = l then -(annihilation55 k * annihilation55 j) else 0) := by
      by_cases hik : i = k <;> by_cases hil : i = l <;> simp [hik, hil]

private theorem creation_pair_comm_annihilation_pair (i j k l : Fin 5) :
    (creation55 i * creation55 j) * (annihilation55 k * annihilation55 l) -
      (annihilation55 k * annihilation55 l) * (creation55 i * creation55 j) =
    (if j = k then mixedGenerator55 i l else 0) -
      (if i = k then mixedGenerator55 j l else 0) -
      (if j = l then mixedGenerator55 i k else 0) +
      (if i = l then mixedGenerator55 j k else 0) := by
  have hca (p q : Fin 5) :
      creation55 p * annihilation55 q =
        (if p = q then 1 else 0) - annihilation55 q * creation55 p := by
    have h := annihilation55_creation55_anticommutator_eq q p
    by_cases hpq : p = q
    · subst q; simpa using eq_sub_of_add_eq' h
    · simpa [hpq, Ne.symm hpq] using eq_sub_of_add_eq' h
  have hac (p q : Fin 5) :
      annihilation55 q * creation55 p =
        (if p = q then 1 else 0) - creation55 p * annihilation55 q := by
    have h := annihilation55_creation55_anticommutator_eq q p
    by_cases hpq : p = q
    · subst q; simpa using eq_sub_of_add_eq h
    · simpa [hpq, Ne.symm hpq] using eq_sub_of_add_eq h
  have hstep1 : (creation55 i * creation55 j) * annihilation55 k =
      (if j = k then creation55 i else 0) -
        (if i = k then creation55 j else 0) +
        annihilation55 k * (creation55 i * creation55 j) := by
    rw [mul_assoc, hca j k, mul_sub, ← mul_assoc (creation55 i) (annihilation55 k),
      hca i k, sub_mul]
    by_cases hjk : j = k <;> by_cases hik : i = k <;> simp [hjk, hik, mul_assoc]
    abel
  have hstep2 : (creation55 i * creation55 j) * annihilation55 l =
      (if j = l then creation55 i else 0) -
        (if i = l then creation55 j else 0) +
        annihilation55 l * (creation55 i * creation55 j) := by
    rw [mul_assoc, hca j l, mul_sub, ← mul_assoc (creation55 i) (annihilation55 l),
      hca i l, sub_mul]
    by_cases hjl : j = l <;> by_cases hil : i = l <;> simp [hjl, hil, mul_assoc]
    abel
  calc
    (creation55 i * creation55 j) * (annihilation55 k * annihilation55 l) -
        (annihilation55 k * annihilation55 l) * (creation55 i * creation55 j) =
      ((creation55 i * creation55 j) * annihilation55 k) * annihilation55 l -
        (annihilation55 k * annihilation55 l) * (creation55 i * creation55 j) := by
      noncomm_ring
    _ = ((if j = k then creation55 i else 0) - (if i = k then creation55 j else 0) +
          annihilation55 k * (creation55 i * creation55 j)) * annihilation55 l -
        (annihilation55 k * annihilation55 l) * (creation55 i * creation55 j) := by
      rw [hstep1]
    _ = (if j = k then creation55 i else 0) * annihilation55 l -
          (if i = k then creation55 j else 0) * annihilation55 l +
          annihilation55 k * ((creation55 i * creation55 j) * annihilation55 l -
            annihilation55 l * (creation55 i * creation55 j)) := by
      noncomm_ring
    _ = (if j = k then creation55 i else 0) * annihilation55 l -
          (if i = k then creation55 j else 0) * annihilation55 l +
          annihilation55 k * ((if j = l then creation55 i else 0) -
            (if i = l then creation55 j else 0)) := by
      rw [hstep2]
      noncomm_ring
    _ = (if j = k then mixedGenerator55 i l else 0) -
          (if i = k then mixedGenerator55 j l else 0) -
          (if j = l then mixedGenerator55 i k else 0) +
          (if i = l then mixedGenerator55 j k else 0) := by
      dsimp [mixedGenerator55]
      by_cases hjk : j = k <;> by_cases hik : i = k <;>
        by_cases hjl : j = l <;> by_cases hil : i = l <;>
        simp [hjk, hik, hjl, hil, hac] <;>
        (try simp_all [eq_comm]) <;>
        (try noncomm_ring)
      all_goals
        (have h_ic : annihilation55 k * creation55 i =
            (if i = k then 1 else 0) - creation55 i * annihilation55 k := hac i k;
         have h_jc : annihilation55 k * creation55 j =
            (if j = k then 1 else 0) - creation55 j * annihilation55 k := hac j k;
         simp_all [eq_comm]
         have ht : (2 : Cl55) = (2 : ℝ) • (1 : Cl55) := by
           rw [← one_add_one_eq_two, ← two_smul ℝ (1 : Cl55)]
         rw [ht]
         simp only [smul_smul]
         norm_num <;> abel)

private theorem bivectorWittSubmodule_comm_closed {a b : Cl55}
    (ha : a ∈ bivectorWittSubmodule) (hb : b ∈ bivectorWittSubmodule) :
    a * b - b * a ∈ bivectorWittSubmodule := by
  have mem_cc : ∀ i j, creation55 i * creation55 j ∈ bivectorWittSubmodule := fun i j =>
    Submodule.subset_span (Or.inl (Or.inl ⟨(i, j), rfl⟩))
  have mem_aa : ∀ i j, annihilation55 i * annihilation55 j ∈ bivectorWittSubmodule := fun i j =>
    Submodule.subset_span (Or.inl (Or.inr ⟨(i, j), rfl⟩))
  have mem_m : ∀ i j, mixedGenerator55 i j ∈ bivectorWittSubmodule := fun i j =>
    Submodule.subset_span (Or.inr ⟨(i, j), rfl⟩)
  induction ha using Submodule.span_induction generalizing b with
  | mem x hx =>
    induction hb using Submodule.span_induction with
    | mem y hy =>
      rcases hx with (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩ <;>
        rcases hy with (⟨⟨k, l⟩, rfl⟩ | ⟨⟨k, l⟩, rfl⟩) | ⟨⟨k, l⟩, rfl⟩
      · rw [creation_pair_comm_creation_pair]; exact bivectorWittSubmodule.zero_mem
      · rw [creation_pair_comm_annihilation_pair]
        refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_) ?_ <;>
          split_ifs <;> first | exact mem_m _ _ | exact bivectorWittSubmodule.zero_mem
      · have hswap : (creation55 i * creation55 j) * mixedGenerator55 k l -
            mixedGenerator55 k l * (creation55 i * creation55 j) =
            -(mixedGenerator55 k l * (creation55 i * creation55 j) -
              (creation55 i * creation55 j) * mixedGenerator55 k l) := by noncomm_ring
        rw [hswap, mixedGenerator_comm_creation_pair]
        refine Submodule.neg_mem _ (Submodule.add_mem _ ?_ ?_) <;>
          split_ifs <;> first | exact mem_cc _ _ | exact bivectorWittSubmodule.zero_mem
      · have hswap : (annihilation55 i * annihilation55 j) * (creation55 k * creation55 l) -
            (creation55 k * creation55 l) * (annihilation55 i * annihilation55 j) =
            -((creation55 k * creation55 l) * (annihilation55 i * annihilation55 j) -
              (annihilation55 i * annihilation55 j) * (creation55 k * creation55 l)) := by
          noncomm_ring
        rw [hswap, creation_pair_comm_annihilation_pair]
        refine Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
          ?_ ?_) ?_) ?_) <;>
          split_ifs <;> first | exact mem_m _ _ | exact bivectorWittSubmodule.zero_mem
      · rw [annihilation_pair_comm_annihilation_pair]; exact bivectorWittSubmodule.zero_mem
      · have hswap : (annihilation55 i * annihilation55 j) * mixedGenerator55 k l -
            mixedGenerator55 k l * (annihilation55 i * annihilation55 j) =
            -(mixedGenerator55 k l * (annihilation55 i * annihilation55 j) -
              (annihilation55 i * annihilation55 j) * mixedGenerator55 k l) := by noncomm_ring
        rw [hswap, mixedGenerator_comm_annihilation_pair]
        refine Submodule.neg_mem _ (Submodule.add_mem _ ?_ ?_) <;>
          (split_ifs <;> first | exact Submodule.neg_mem _ (mem_aa _ _) | exact bivectorWittSubmodule.zero_mem)
      · rw [mixedGenerator_comm_creation_pair]
        refine Submodule.add_mem _ ?_ ?_ <;>
          split_ifs <;> first | exact mem_cc _ _ | exact bivectorWittSubmodule.zero_mem
      · rw [mixedGenerator_comm_annihilation_pair]
        refine Submodule.add_mem _ ?_ ?_ <;>
          (split_ifs <;> first | exact Submodule.neg_mem _ (mem_aa _ _) | exact bivectorWittSubmodule.zero_mem)
      · rw [mixedGenerator55_commutator_mixedGenerator]
        refine Submodule.sub_mem _ ?_ ?_ <;>
          split_ifs <;> first | exact mem_m _ _ | exact bivectorWittSubmodule.zero_mem
    | zero => simp
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      have h : x * (y₁ + y₂) - (y₁ + y₂) * x = (x * y₁ - y₁ * x) + (x * y₂ - y₂ * x) := by
        noncomm_ring
      rw [h]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul r y _ ih =>
      have h : x * (r • y) - (r • y) * x = r • (x * y - y * x) := by
        simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
      rw [h]
      exact Submodule.smul_mem _ _ ih
  | zero => simp
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    have h : (x₁ + x₂) * b - b * (x₁ + x₂) = (x₁ * b - b * x₁) + (x₂ * b - b * x₂) := by
      noncomm_ring
    rw [h]
    exact Submodule.add_mem _ (ih₁ hb) (ih₂ hb)
  | smul r x _ ih =>
    have h : (r • x) * b - b * (r • x) = r • (x * b - b * x) := by
      simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
    rw [h]
    exact Submodule.smul_mem _ _ (ih hb)

/-- The Lie algebra `soLieAlgebra Q55` lies strictly inside the even-integer Fock grades
`{-2, 0, +2}`, where `cl55GradeParity k = false`. -/
theorem soLieAlgebra_le_fock_even_grades :
    (InfoGeometry.Clifford.soLieAlgebra Q55).toSubmodule ≤
      cl55GradeSubmodule (-2) ⊔ cl55GradeSubmodule 0 ⊔ cl55GradeSubmodule 2 := by
  have hsub : (InfoGeometry.Clifford.soLieAlgebra Q55).toSubmodule ≤ bivectorWittSubmodule := by
    intro x hx
    change x ∈ InfoGeometry.Clifford.soLieAlgebra Q55 at hx
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem y hy =>
      rcases hy with ⟨⟨u, v⟩, rfl⟩
      exact witt_commutator_mem_bivectorWittSubmodule (ι55_mem_span_witt u) (ι55_mem_span_witt v)
    | zero => exact bivectorWittSubmodule.zero_mem
    | add _ _ _ _ ih1 ih2 => exact bivectorWittSubmodule.add_mem ih1 ih2
    | smul r _ _ ih => exact bivectorWittSubmodule.smul_mem r ih
    | lie _ _ _ _ ih1 ih2 => exact bivectorWittSubmodule_comm_closed ih1 ih2
  exact hsub.trans bivectorWittSubmodule_le_even_grades

theorem fock_soLieAlgebra_le_even_grades {X : Cl55}
    (hX : X ∈ InfoGeometry.Clifford.soLieAlgebra Q55) :
    cl55FockAlgEquiv X ∈
      fockGradeSubmodule (-2) ⊔ fockGradeSubmodule 0 ⊔ fockGradeSubmodule 2 := by
  have h := soLieAlgebra_le_fock_even_grades hX
  rcases Submodule.mem_sup.mp h with ⟨x20, hx20, x2, hx2, rfl⟩
  rcases Submodule.mem_sup.mp hx20 with ⟨xm2, hxm2, x0, hx0, rfl⟩
  rw [map_add, map_add]
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_map_of_mem hxm2)))
      (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_map_of_mem hx0))))
    (Submodule.mem_sup_right (Submodule.mem_map_of_mem hx2))

/-- Contrast between the `ZMod 2` Koszul parity `cl55GradeParity` on the bosonic `so(5, 5)`
even-integer grades `{-2, 0, +2}` (all `false`, commutator) and the fermionic Witt modes
`creation55 i` (`+1`), `annihilation55 i` (`-1`) (both `true`, anticommutator, and outside
`CliffordAlgebra.even Q55`). -/
theorem cl55GradeParity_bosonic_vs_fermionic (i : Fin 5) :
    cl55GradeParity (-2) = false ∧
    cl55GradeParity 0 = false ∧
    cl55GradeParity 2 = false ∧
    cl55GradeParity (-1) = true ∧
    cl55GradeParity 1 = true ∧
    creation55 i ∈ cl55GradeSubmodule 1 ∧
    annihilation55 i ∈ cl55GradeSubmodule (-1) ∧
    creation55 i ∉ CliffordAlgebra.even Q55 ∧
    annihilation55 i ∉ CliffordAlgebra.even Q55 := by
  have hdisj : ∀ {x : Cl55}, x ∈ CliffordAlgebra.even Q55 →
      x ∈ CliffordAlgebra.evenOdd Q55 1 → x = 0 := by
    intro x h0 h1
    change x ∈ (CliffordAlgebra.even Q55).toSubmodule at h0
    rw [CliffordAlgebra.even_toSubmodule] at h0
    exact (CliffordAlgebra.evenOdd_isCompl Q55).disjoint.le_bot ⟨h0, h1⟩
  have hcr_ne : creation55 i ≠ 0 := by
    intro h0
    have hcar := annihilation55_creation55_anticommutator i
    rw [h0, mul_zero, zero_mul, add_zero] at hcar
    have hne : (0 : Cl55) ≠ 1 := zero_ne_one
    exact hne hcar
  have han_ne : annihilation55 i ≠ 0 := by
    intro h0
    have hcar := annihilation55_creation55_anticommutator i
    rw [h0, zero_mul, mul_zero, add_zero] at hcar
    have hne : (0 : Cl55) ≠ 1 := zero_ne_one
    exact hne hcar
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    creation55_mem_grade_one i, annihilation55_mem_grade_neg_one i, ?_, ?_⟩
  · intro hmem
    exact hcr_ne (hdisj hmem (creation55_mem_odd i))
  · intro hmem
    exact han_ne (hdisj hmem (annihilation55_mem_odd i))

private theorem cl55ToSplitCl55_annihilation_zero :
    cl55ToSplitCl55 (annihilation55 0) = u5 := by
  rw [annihilation55, map_smul, cl55ToSplitCl55_map_ι]
  change (1 / 2 : ℝ) • CliffordAlgebra.ι (Qsplit 5) (q55ToSplit5 (e_pos 0 + f_neg 0)) =
    CliffordAlgebra.ι (Qsplit 5) (headNullMinus 4)
  rw [← map_smul]
  congr 1
  rw [show e_pos 0 = cl55WittBasisFin 0 from rfl, show f_neg 0 = cl55WittBasisFin 5 from rfl,
    map_add, q55ToSplit5_wittBasis 0, q55ToSplit5_wittBasis 5]
  simp [Cl55SpinorChirality.vec55SplitEquiv, Cl55SpinorChirality.vec55Basis,
    headNullMinus, headPair]

private theorem cl55ToSplitCl55_creation_zero :
    cl55ToSplitCl55 (creation55 0) = v5 := by
  rw [creation55, map_smul, cl55ToSplitCl55_map_ι]
  change (1 / 2 : ℝ) • CliffordAlgebra.ι (Qsplit 5) (q55ToSplit5 (e_pos 0 - f_neg 0)) =
    CliffordAlgebra.ι (Qsplit 5) (headNullPlus 4)
  rw [← map_smul]
  congr 1
  rw [show e_pos 0 = cl55WittBasisFin 0 from rfl, show f_neg 0 = cl55WittBasisFin 5 from rfl,
    map_sub, q55ToSplit5_wittBasis 0, q55ToSplit5_wittBasis 5]
  simp [Cl55SpinorChirality.vec55SplitEquiv, Cl55SpinorChirality.vec55Basis,
    headNullPlus, headPair]

private theorem cl55ToSplitCl55_annihilation_one :
    cl55ToSplitCl55 (annihilation55 1) = u4 := by
  rw [annihilation55, map_smul, cl55ToSplitCl55_map_ι]
  change (1 / 2 : ℝ) • CliffordAlgebra.ι (Qsplit 5) (q55ToSplit5 (e_pos 1 + f_neg 1)) =
    CliffordAlgebra.ι (Qsplit 5) (tailLift 4 (headNullMinus 3))
  rw [← map_smul]
  congr 1
  rw [show e_pos 1 = cl55WittBasisFin 1 from rfl, show f_neg 1 = cl55WittBasisFin 6 from rfl,
    map_add, q55ToSplit5_wittBasis 1, q55ToSplit5_wittBasis 6]
  simp [Cl55SpinorChirality.vec55SplitEquiv, Cl55SpinorChirality.vec55Basis,
    tailLift, headNullMinus, headPair]

private theorem cl55ToSplitCl55_creation_one :
    cl55ToSplitCl55 (creation55 1) = v4 := by
  rw [creation55, map_smul, cl55ToSplitCl55_map_ι]
  change (1 / 2 : ℝ) • CliffordAlgebra.ι (Qsplit 5) (q55ToSplit5 (e_pos 1 - f_neg 1)) =
    CliffordAlgebra.ι (Qsplit 5) (tailLift 4 (headNullPlus 3))
  rw [← map_smul]
  congr 1
  rw [show e_pos 1 = cl55WittBasisFin 1 from rfl, show f_neg 1 = cl55WittBasisFin 6 from rfl,
    map_sub, q55ToSplit5_wittBasis 1, q55ToSplit5_wittBasis 6]
  simp [Cl55SpinorChirality.vec55SplitEquiv, Cl55SpinorChirality.vec55Basis,
    tailLift, headNullPlus, headPair, Prod.ext_iff]

theorem H55_eq_half_annihilation_creation_commutator (k : Fin 5) :
    H55 k = (1 / 2 : ℝ) • (annihilation55 k * creation55 k - creation55 k * annihilation55 k) := by
  have han : annihilation55 k = (1 / 2 : ℝ) • (E55 k + F55 k) := by
    simp [annihilation55, n_pair, E55, F55]
  have hcr : creation55 k = (1 / 2 : ℝ) • (E55 k - F55 k) := by
    simp [creation55, nbar_pair, E55, F55]
  have hef : E55 k * F55 k = -(F55 k * E55 k) :=
    eq_neg_of_add_eq_zero_left (E55_F55_anticomm k k)
  rw [han, hcr, smul_mul_smul, smul_mul_smul, ← smul_sub]
  have hcalc : (E55 k + F55 k) * (E55 k - F55 k) - (E55 k - F55 k) * (E55 k + F55 k) =
      (4 : ℝ) • (F55 k * E55 k) := by
    calc
      (E55 k + F55 k) * (E55 k - F55 k) - (E55 k - F55 k) * (E55 k + F55 k) =
          (2 : ℝ) • (F55 k * E55 k - E55 k * F55 k) := by
        rw [two_smul ℝ]; noncomm_ring
      _ = (2 : ℝ) • ((2 : ℝ) • (F55 k * E55 k)) := by
        rw [hef, sub_neg_eq_add, ← two_smul ℝ]
      _ = (4 : ℝ) • (F55 k * E55 k) := by rw [smul_smul]; norm_num
  rw [hcalc, smul_smul, smul_smul]
  dsimp [H55]
  congr 1
  norm_num

theorem cl55ToSplitCl55_H55_zero_eq_D5 :
    cl55ToSplitCl55 (H55 0) = D5 := by
  rw [H55_eq_half_annihilation_creation_commutator 0, map_smul, map_sub, map_mul, map_mul,
    cl55ToSplitCl55_annihilation_zero, cl55ToSplitCl55_creation_zero]
  rfl

theorem cl55ToSplitCl55_H55_one_eq_D4 :
    cl55ToSplitCl55 (H55 1) = D4 := by
  rw [H55_eq_half_annihilation_creation_commutator 1, map_smul, map_sub, map_mul, map_mul,
    cl55ToSplitCl55_annihilation_one, cl55ToSplitCl55_creation_one]
  rfl

/-- `ConformalLieAlgebra55.D = D5 + D4` corresponds under `cl55ToSplitCl55.symm` directly to
`H55 0 + H55 1 ∈ soLieAlgebra Q55 ⊓ cl55GradeSubmodule 0`, confirming that the 5-grading
operator `adD` lives in `so(5, 5) ≤ Cl^0(5, 5)` and induces an independent bosonic `ℤ`-grading
compatible with `numberOperator55`. -/
theorem cl55ToSplitCl55_symm_D_eq_H55_add :
    cl55ToSplitCl55.symm D = H55 0 + H55 1 ∧
    (H55 0 + H55 1) ∈ InfoGeometry.Clifford.soLieAlgebra Q55 ∧
    (H55 0 + H55 1) ∈ cl55GradeSubmodule 0 ∧
    D ∈ InfoGeometry.Clifford.soNN 5 ∧
    D ∈ CliffordAlgebra.even (Qsplit 5) := by
  have hD : cl55ToSplitCl55 (H55 0 + H55 1) = D := by
    rw [map_add, cl55ToSplitCl55_H55_zero_eq_D5, cl55ToSplitCl55_H55_one_eq_D4]
    rfl
  have hsymm : cl55ToSplitCl55.symm D = H55 0 + H55 1 :=
    (AlgEquiv.symm_apply_eq _).mpr hD.symm
  have hmem_so : H55 0 + H55 1 ∈ InfoGeometry.Clifford.soLieAlgebra Q55 :=
    (InfoGeometry.Clifford.soLieAlgebra Q55).add_mem
      (H55_mem_soLieAlgebra 0) (H55_mem_soLieAlgebra 1)
  have hmem_grade0 : H55 0 + H55 1 ∈ cl55GradeSubmodule 0 := by
    rw [H55_eq_neg_mixedGenerator55 0, H55_eq_neg_mixedGenerator55 1]
    refine Submodule.add_mem _ (Submodule.neg_mem _ ?_) (Submodule.neg_mem _ ?_)
    · exact bivectorWittSubmodule_le_even_grades_grade0 0
    · exact bivectorWittSubmodule_le_even_grades_grade0 1
  have hD_so : D ∈ InfoGeometry.Clifford.soNN 5 := by
    have hD5 : D5 ∈ InfoGeometry.Clifford.soNN 5 :=
      (InfoGeometry.Clifford.soNN 5).smul_mem _
        (LieSubalgebra.subset_lieSpan (Set.mem_range_self (headNullMinus 4, headNullPlus 4)))
    have hD4 : D4 ∈ InfoGeometry.Clifford.soNN 5 :=
      (InfoGeometry.Clifford.soNN 5).smul_mem _
        (LieSubalgebra.subset_lieSpan
          (Set.mem_range_self (tailLift 4 (headNullMinus 3), tailLift 4 (headNullPlus 3))))
    exact (InfoGeometry.Clifford.soNN 5).add_mem hD5 hD4
  exact ⟨hsymm, hmem_so, hmem_grade0, hD_so, mem_even_of_mem_soNN hD_so⟩
where
  bivectorWittSubmodule_le_even_grades_grade0 (k : Fin 5) :
      mixedGenerator55 k k ∈ cl55GradeSubmodule 0 := by
    change HasOperatorGrade numberOperator55 (mixedGenerator55 k k) 0
    unfold HasOperatorGrade mixedGenerator55
    simp only [ite_true, Int.cast_zero, zero_smul]
    have h0 := creation55_mul_annihilation55_mem_grade_zero k k
    change numberOperator55 * (creation55 k * annihilation55 k) -
        (creation55 k * annihilation55 k) * numberOperator55 =
      ((0 : ℤ) : ℝ) • (creation55 k * annihilation55 k) at h0
    rw [Int.cast_zero, zero_smul] at h0
    have hcomm : numberOperator55 * ((1 / 2 : ℝ) • (1 : Cl55)) -
        ((1 / 2 : ℝ) • (1 : Cl55)) * numberOperator55 = 0 := by
      simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [mul_sub, sub_mul]
    calc
      numberOperator55 * (creation55 k * annihilation55 k) -
          numberOperator55 * ((1 / 2 : ℝ) • (1 : Cl55)) -
        ((creation55 k * annihilation55 k) * numberOperator55 -
          ((1 / 2 : ℝ) • (1 : Cl55)) * numberOperator55) =
        (numberOperator55 * (creation55 k * annihilation55 k) -
          (creation55 k * annihilation55 k) * numberOperator55) -
        (numberOperator55 * ((1 / 2 : ℝ) • (1 : Cl55)) -
          ((1 / 2 : ℝ) • (1 : Cl55)) * numberOperator55) := by abel
      _ = 0 := by rw [h0, hcomm, sub_zero]

end InfoGeometry.Clifford.Cl55KoszulSuperalgebraBridge
end noncomputable section

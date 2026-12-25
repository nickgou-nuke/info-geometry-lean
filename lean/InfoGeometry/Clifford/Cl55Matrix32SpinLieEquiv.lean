/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.Clifford55
import InfoGeometry.Clifford.Cl55TensorPinRealization
import InfoGeometry.Clifford.Cl11SplitTowerMatrixEquiv
import InfoGeometry.Algebra.BrauerWallPeriodicity
import InfoGeometry.Orthogonal.O55CartanClassification
import InfoGeometry.Canonical.SouriauLipschitzKosmannBKM
import InfoGeometry.Orthogonal.O55RelativisticSubalgebras
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# $\mathrm{Cl}(5,5) \cong M_{32}(\mathbb{R})$ and $\mathfrak{spin}(5,5) \cong \mathfrak{so}(5,5)$

This module establishes:
1. The explicit real algebra isomorphisms `cl55EquivMat32 : Cl55 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ`
   and `clPQ55EquivMat32 : ClPQ 5 5 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ`, bridged to
   `Cl55TensorPinRealization.cl55PlusToMat32`, `Cl11SplitTowerMatrixEquiv.splitTowerEquivMatrix 5`,
   and `BrauerWallPeriodicity` (`5 - 5 ≡ 0 (mod 8)`).
2. The native Clifford grade-2 bivector Lie subalgebra `spinLieSubalgebra : LieSubalgebra ℝ Cl55`
   and its isomorphism `bivectorLieEquivSpinSubalgebra : BivectorLie Q55 ≃ₗ⁅ℝ⁆ spinLieSubalgebra`,
   together with its commutator action on `ι55 '' V55` and even-subalgebra containment.
3. The explicit Lie algebra isomorphism `spinLieEquivSo : BivectorLie Q55 ≃ₗ⁅ℝ⁆ so55Mat55`
   (and bridges `spinLieEquivSplit`, `spinLieEquivKrein`), proving `Module.finrank ℝ = 45`
   and providing T16 non-commutativity witnesses in `BivectorLie Q55`, `spinLieSubalgebra`, and
   `Matrix (Fin 32) (Fin 32) ℝ`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Clifford.Cl55Matrix32SpinLieEquiv

open scoped BigOperators Matrix
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Clifford.Cl55TensorPinRealization
open InfoGeometry.Clifford.Cl11TensorTower
open InfoGeometry.Clifford.TowerMatrix
open InfoGeometry.Clifford.Cl11SplitTowerMatrixEquiv
open InfoGeometry.Algebra.BrauerWallPeriodicity
open InfoGeometry.Orthogonal.O55CartanClassification
open InfoGeometry.Clifford.O55SymmetricBlockGrading
open InfoGeometry.Canonical.SouriauLipschitzKosmannBKM
open InfoGeometry.Canonical.SouriauKosmannLipschitzBridge
open InfoGeometry.Orthogonal.O55RelativisticSubalgebras
open InfoGeometry.Lie.Pin55NondegenerateKreinBridge

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ## Section 1: `Cl(5,5) ≃ₐ[ℝ] M₃₂(ℝ)` and Bott Periodicity Bridges -/

private lemma two_pow_five_eq_32 : (2 ^ 5 : ℕ) = 32 := by norm_num

/-- Algebra equivalence `Cl55 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ` built from
`Cl55TensorPinRealization.cl55PlusToMat32`. -/
def cl55EquivMat32 : Cl55 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ :=
  cl55PlusToMat32.trans
    ((matEquivFinPowTwo 5).trans (Matrix.reindexAlgEquiv ℝ ℝ (finCongr two_pow_five_eq_32)))

/-- Isometry equivalence between `Clifford55.Q55` and `BrauerWallPeriodicity.realQuad 5 5`. -/
def q55IsoRealQuad55 : Q55.IsometryEquiv (realQuad 5 5) where
  toLinearEquiv := LinearEquiv.refl ℝ V55
  map_app' v := by
    simp [Q55_apply, realQuad, posQuad, QuadraticMap.sq_apply, pow_two, sub_eq_add_neg]

/-- Algebra equivalence `Cl55 ≃ₐ[ℝ] ClPQ 5 5`. -/
def cl55EquivClPQ55 : Cl55 ≃ₐ[ℝ] ClPQ 5 5 :=
  CliffordAlgebra.equivOfIsometry q55IsoRealQuad55

/-- Algebra equivalence `ClPQ 5 5 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ`. -/
def clPQ55EquivMat32 : ClPQ 5 5 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ :=
  cl55EquivClPQ55.symm.trans cl55EquivMat32

/-- Bott periodicity `5 - 5 ≡ 0 (mod 8)` inside `CliffordBWReal ≃+ ZMod 8`. -/
theorem bott_periodicity_55_zero :
    cliffordBWEquivZMod8 (⟦(5, 5)⟧ : CliffordBWReal) = 0 := by
  change ((5 : ZMod 8) - (5 : ZMod 8)) = 0
  simp

private def v55ToSplitSpace5Fun (v : V55) : InfoGeometry.CliffordTower.SplitSpace 5 :=
  ((v.1 0, v.2 0),
    ((v.1 1, v.2 1),
      ((v.1 2, v.2 2),
        ((v.1 3, v.2 3),
          ((v.1 4, v.2 4), Fin.elim0)))))

private def splitSpace5ToV55Fun (w : InfoGeometry.CliffordTower.SplitSpace 5) : V55 :=
  ( ![w.1.1, w.2.1.1, w.2.2.1.1, w.2.2.2.1.1, w.2.2.2.2.1.1],
    ![w.1.2, w.2.1.2, w.2.2.1.2, w.2.2.2.1.2, w.2.2.2.2.1.2] )

/-- Linear isometry equivalence from `(V55, Q55)` to the 5-stage split tower `(SplitSpace 5, Qsplit 5)`. -/
def q55IsoQsplit5 : Q55.IsometryEquiv (InfoGeometry.CliffordTower.Qsplit 5) where
  toFun := v55ToSplitSpace5Fun
  invFun := splitSpace5ToV55Fun
  left_inv v := by
    ext i <;> fin_cases i <;> rfl
  right_inv w := by
    rcases w with ⟨a0, ⟨a1, ⟨a2, ⟨a3, ⟨a4, z⟩⟩⟩⟩⟩
    have hz : z = Fin.elim0 := Subsingleton.elim _ _
    subst hz
    rfl
  map_add' x y := by
    simp only [v55ToSplitSpace5Fun]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))))
    exact Subsingleton.elim _ _
  map_smul' r x := by
    simp only [v55ToSplitSpace5Fun]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))))
    exact Subsingleton.elim _ _
  map_app' v := by
    simp only [Q55_apply, Fin.sum_univ_five, v55ToSplitSpace5Fun,
      InfoGeometry.CliffordTower.Qsplit, QuadraticMap.prod_apply,
      InfoGeometry.CliffordTower.Q11_apply, zero_apply]
    ring

/-- Algebra equivalence `Cl55 ≃ₐ[ℝ] Clsplit 5`. -/
def cl55EquivClsplit5 : Cl55 ≃ₐ[ℝ] InfoGeometry.CliffordTower.Clsplit 5 :=
  CliffordAlgebra.equivOfIsometry q55IsoQsplit5

/-- Algebra equivalence `Clsplit 5 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ` from `splitTowerEquivMatrix 5`. -/
def clsplit5EquivMat32 : InfoGeometry.CliffordTower.Clsplit 5 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ :=
  (splitTowerEquivMatrix 5).trans (Matrix.reindexAlgEquiv ℝ ℝ (finCongr two_pow_five_eq_32))

/-- Bott-step matrix realization `ClPQ 5 5 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ` obtained directly
by iterating `BrauerWallPeriodicity.clPQ_succ_succ_equiv_mat2` five times. -/
def clPQ55EquivMat32Bott : ClPQ 5 5 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ :=
  let s1 := clPQ_succ_succ_equiv_mat2 4 4
  let s2 := (clPQ_succ_succ_equiv_mat2 3 3).mapMatrix
  let s3 := (clPQ_succ_succ_equiv_mat2 2 2).mapMatrix.mapMatrix
  let s4 := (clPQ_succ_succ_equiv_mat2 1 1).mapMatrix.mapMatrix.mapMatrix
  let s5 := (clPQ_succ_succ_equiv_mat2 0 0).mapMatrix.mapMatrix.mapMatrix.mapMatrix
  let q00 : ClPQ 0 0 ≃ₐ[ℝ] ℝ :=
    (CliffordAlgebra.equivOfIsometry
      { toLinearEquiv := LinearEquiv.ofSubsingleton _ Unit
        map_app' := fun v => by simp [realQuad, posQuad] }).trans CliffordAlgebraRing.equiv
  let m0 := q00.mapMatrix.mapMatrix.mapMatrix.mapMatrix.mapMatrix
  let e4 : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ) ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
    (Matrix.compAlgEquiv (Fin 2) (Fin 2) ℝ ℝ).trans (Matrix.reindexAlgEquiv ℝ ℝ finProdFinEquiv)
  let e8 : Matrix (Fin 2) (Fin 2) (Matrix (Fin 4) (Fin 4) ℝ) ≃ₐ[ℝ] Matrix (Fin 8) (Fin 8) ℝ :=
    (Matrix.compAlgEquiv (Fin 2) (Fin 4) ℝ ℝ).trans (Matrix.reindexAlgEquiv ℝ ℝ finProdFinEquiv)
  let e16 : Matrix (Fin 2) (Fin 2) (Matrix (Fin 8) (Fin 8) ℝ) ≃ₐ[ℝ] Matrix (Fin 16) (Fin 16) ℝ :=
    (Matrix.compAlgEquiv (Fin 2) (Fin 8) ℝ ℝ).trans (Matrix.reindexAlgEquiv ℝ ℝ finProdFinEquiv)
  let e32 : Matrix (Fin 2) (Fin 2) (Matrix (Fin 16) (Fin 16) ℝ) ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ :=
    (Matrix.compAlgEquiv (Fin 2) (Fin 16) ℝ ℝ).trans (Matrix.reindexAlgEquiv ℝ ℝ finProdFinEquiv)
  let step : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2)
      (Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ)))) ≃ₐ[ℝ]
      Matrix (Fin 32) (Fin 32) ℝ :=
    e4.mapMatrix.mapMatrix.mapMatrix.trans
      (e8.mapMatrix.mapMatrix.trans (e16.mapMatrix.trans e32))
  s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (m0.trans step)))))

/-! ## Section 2: Native `spinLieSubalgebra` in `Cl55` and `BivectorLie Q55` -/

lemma bivectorSubmodule_le_even :
    BivectorSubmodule Q55 ≤ CliffordAlgebra.evenOdd Q55 0 := by
  rw [BivectorSubmodule, Submodule.span_le]
  rintro x ⟨a, b, rfl⟩
  rw [bivectorBasisElem]
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
  · have h1 := CliffordAlgebra.ι_mem_evenOdd_one Q55 a
    have h2 := CliffordAlgebra.ι_mem_evenOdd_one Q55 b
    have h0 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [← h0]
    exact SetLike.GradedMul.mul_mem h1 h2
  · have h1 := CliffordAlgebra.ι_mem_evenOdd_one Q55 b
    have h2 := CliffordAlgebra.ι_mem_evenOdd_one Q55 a
    have h0 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [← h0]
    exact SetLike.GradedMul.mul_mem h1 h2

/-- The grade-2 bivector Lie subalgebra `spinLieSubalgebra` inside `Cl55` under the
standard associative commutator `⁅x, y⁆ = x * y - y * x`. -/
def spinLieSubalgebra : LieSubalgebra ℝ Cl55 :=
  { BivectorSubmodule Q55 with
    lie_mem' := fun {x y} hx hy => by
      have hhalf : (1 / 2 : ℝ) • (x * y - y * x) ∈ BivectorSubmodule Q55 :=
        bivector_halfCommutator_mem Q55 hx hy
      have h2 := Submodule.smul_mem (BivectorSubmodule Q55) (2 : ℝ) hhalf
      rw [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] at h2
      exact h2 }

/-- Lie algebra homomorphism `BivectorLie Q55 →ₗ⁅ℝ⁆ Cl55` given by `B ↦ (1 / 2) • B.1`. -/
def bivectorToCl55LieHom : BivectorLie Q55 →ₗ⁅ℝ⁆ Cl55 where
  toFun B := (1 / 2 : ℝ) • B.1
  map_add' B₁ B₂ := by
    change (1 / 2 : ℝ) • (B₁.1 + B₂.1) = (1 / 2 : ℝ) • B₁.1 + (1 / 2 : ℝ) • B₂.1
    rw [smul_add]
  map_smul' r B := by
    change (1 / 2 : ℝ) • (r • B.1) = r • ((1 / 2 : ℝ) • B.1)
    rw [smul_comm]
  map_lie' {B₁ B₂} := by
    change (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (B₁.1 * B₂.1 - B₂.1 * B₁.1)) =
      ((1 / 2 : ℝ) • B₁.1) * ((1 / 2 : ℝ) • B₂.1) -
        ((1 / 2 : ℝ) • B₂.1) * ((1 / 2 : ℝ) • B₁.1)
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, smul_smul]

/-- Explicit Lie algebra isomorphism `BivectorLie Q55 ≃ₗ⁅ℝ⁆ spinLieSubalgebra`. -/
def bivectorLieEquivSpinSubalgebra : BivectorLie Q55 ≃ₗ⁅ℝ⁆ spinLieSubalgebra where
  toFun B := ⟨(1 / 2 : ℝ) • B.1, Submodule.smul_mem _ _ B.2⟩
  invFun S := ⟨(2 : ℝ) • S.1, Submodule.smul_mem _ _ S.2⟩
  left_inv B := by
    apply Subtype.ext
    change (2 : ℝ) • ((1 / 2 : ℝ) • B.1) = B.1
    rw [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul]
  right_inv S := by
    apply Subtype.ext
    change (1 / 2 : ℝ) • ((2 : ℝ) • S.1) = S.1
    rw [smul_smul, show (1 / 2 : ℝ) * (2 : ℝ) = 1 by norm_num, one_smul]
  map_add' B₁ B₂ := by
    apply Subtype.ext
    change (1 / 2 : ℝ) • (B₁.1 + B₂.1) = (1 / 2 : ℝ) • B₁.1 + (1 / 2 : ℝ) • B₂.1
    rw [smul_add]
  map_smul' r B := by
    apply Subtype.ext
    change (1 / 2 : ℝ) • (r • B.1) = r • ((1 / 2 : ℝ) • B.1)
    rw [smul_comm]
  map_lie' {B₁ B₂} := by
    apply Subtype.ext
    change (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (B₁.1 * B₂.1 - B₂.1 * B₁.1)) =
      ((1 / 2 : ℝ) • B₁.1) * ((1 / 2 : ℝ) • B₂.1) -
        ((1 / 2 : ℝ) • B₂.1) * ((1 / 2 : ℝ) • B₁.1)
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, smul_smul]

/-- Commutator action of `spinLieSubalgebra` on `ι55 v` matches `bivectorLieVectorAction Q55`
and preserves `ι55 '' Set.univ`. -/
theorem spinLie_bracket_ι_eq (S : spinLieSubalgebra) (v : V55) :
    ⁅(S : Cl55), ι55 v⁆ =
      ι55 (bivectorLieVectorAction Q55 (bivectorLieEquivSpinSubalgebra.symm S) v) := by
  have hact :
      (bivectorLieActionLane Q55).operatorAction
          (bivectorLieEquivSpinSubalgebra.symm S) (ι55 v) =
        ι55 (bivectorLieVectorAction Q55 (bivectorLieEquivSpinSubalgebra.symm S) v) := by
    exact (ι_ofInjective_symm Q55 _ (bivectorLie_act_ι_mem_range Q55 _ v)).symm
  rw [← hact]
  change (S : Cl55) * ι55 v - ι55 v * (S : Cl55) =
    (1 / 2 : ℝ) • (((2 : ℝ) • (S : Cl55)) * ι55 v - ι55 v * ((2 : ℝ) • (S : Cl55)))
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul,
    show (1 / 2 : ℝ) * (2 : ℝ) = 1 by norm_num, one_smul]

theorem spinLie_bracket_ι_mem_image (S : spinLieSubalgebra) (v : V55) :
    ⁅(S : Cl55), ι55 v⁆ ∈ ι55 '' Set.univ :=
  ⟨bivectorLieVectorAction Q55 (bivectorLieEquivSpinSubalgebra.symm S) v, Set.mem_univ _,
    (spinLie_bracket_ι_eq S v).symm⟩

/-! ## Section 3: Explicit Lie Isomorphism `BivectorLie Q55 ≃ₗ⁅ℝ⁆ so55Mat55` (`dim = 45`) -/

/-- Canonical coordinate equivalence `V55 ≃ₗ[ℝ] (SplitIndex → ℝ)`. -/
def v55EquivSplitFun : V55 ≃ₗ[ℝ] (SplitIndex → ℝ) where
  toFun v := Sum.elim v.1 v.2
  invFun f := (fun i => f (Sum.inl i), fun i => f (Sum.inr i))
  left_inv v := by ext i <;> rfl
  right_inv f := by ext x; rcases x with i | i <;> rfl
  map_add' x y := by ext a; rcases a with i | i <;> rfl
  map_smul' r x := by ext a; rcases a with i | i <;> rfl

/-- Standard orthonormal basis of `V55` indexed by `SplitIndex := Fin 5 ⊕ Fin 5`. -/
def basisVec55 : SplitIndex → V55
  | Sum.inl i => e_pos i
  | Sum.inr i => f_neg i

/-- Signature signs `+1` on `Sum.inl` and `-1` on `Sum.inr`. -/
def signSplit : SplitIndex → ℝ
  | Sum.inl _ => 1
  | Sum.inr _ => -1

@[simp] lemma signSplit_sq (a : SplitIndex) : signSplit a * signSplit a = 1 := by
  rcases a with i | i <;> norm_num [signSplit]

lemma v55EquivSplitFun_basisVec55 (a b : SplitIndex) :
    v55EquivSplitFun (basisVec55 a) b = if a = b then 1 else 0 := by
  rcases a with i | i <;> rcases b with j | j <;>
    simp [v55EquivSplitFun, basisVec55, e_pos, f_neg, eq_comm]

lemma v55_eq_sum_basisVec55 (v : V55) :
    v = ∑ a : SplitIndex, v55EquivSplitFun v a • basisVec55 a := by
  apply v55EquivSplitFun.injective
  ext b
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    v55EquivSplitFun_basisVec55, mul_ite, mul_zero]
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ hab; simp [hab]
  · intro hb; exact False.elim (hb (Finset.mem_univ b))

lemma Q55_basisVec55 (a : SplitIndex) : Q55 (basisVec55 a) = signSplit a := by
  rcases a with i | i
  · exact Q55_e_pos i
  · exact Q55_f_neg i

lemma polar_Q55_basisVec55 (a b : SplitIndex) :
    QuadraticMap.polar (⇑Q55) (basisVec55 a) (basisVec55 b) =
      if a = b then 2 * signSplit a else 0 := by
  rcases a with i | i <;> rcases b with j | j
  · by_cases hij : i = j
    · subst hij
      simp [QuadraticMap.polar, basisVec55, signSplit, Q55_apply, e_pos]
      rw [Finset.sum_eq_single i]
      · norm_num
      · intro k _ hki; simp [hki]
      · intro hk; exact False.elim (hk (Finset.mem_univ i))
    · simp only [Sum.inl.injEq, hij, ↓reduceIte]
      have h0 : ∀ k : Fin 5, ((if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0)) ^ 2 =
          (if k = i then 1 else 0) ^ 2 + (if k = j then 1 else 0) ^ 2 := by
        intro k
        by_cases hki : k = i <;> by_cases hkj : k = j
        · exact absurd (hki.symm.trans hkj) hij
        · simp [hki, hij]
        · simp [hkj, Ne.symm hij]
        · simp [hki, hkj]
      simp [QuadraticMap.polar, basisVec55, Q55_apply, e_pos, h0, Finset.sum_add_distrib]
  · simp [QuadraticMap.polar, basisVec55, Q55_apply, e_pos, f_neg]
  · simp [QuadraticMap.polar, basisVec55, Q55_apply, e_pos, f_neg]
  · by_cases hij : i = j
    · subst hij
      simp [QuadraticMap.polar, basisVec55, signSplit, Q55_apply, f_neg]
      rw [Finset.sum_eq_single i]
      · norm_num
      · intro k _ hki; simp [hki]
      · intro hk; exact False.elim (hk (Finset.mem_univ i))
    · simp only [Sum.inr.injEq, hij, ↓reduceIte]
      have h0 : ∀ k : Fin 5, ((if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0)) ^ 2 =
          (if k = i then 1 else 0) ^ 2 + (if k = j then 1 else 0) ^ 2 := by
        intro k
        by_cases hki : k = i <;> by_cases hkj : k = j
        · exact absurd (hki.symm.trans hkj) hij
        · simp [hki, hij]
        · simp [hkj, Ne.symm hij]
        · simp [hki, hkj]
      simp [QuadraticMap.polar, basisVec55, Q55_apply, f_neg, h0, Finset.sum_add_distrib]

private lemma polar_sum_left_aux (s : Finset SplitIndex) (f : SplitIndex → V55) (w : V55) :
    QuadraticMap.polar (⇑Q55) (∑ a ∈ s, f a) w =
      ∑ a ∈ s, QuadraticMap.polar (⇑Q55) (f a) w := by
  classical
  induction s using Finset.induction with
  | empty => simp [QuadraticMap.polar_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, QuadraticMap.polar_add_left, ih]

private lemma polar_sum_right_aux (u : V55) (s : Finset SplitIndex) (g : SplitIndex → V55) :
    QuadraticMap.polar (⇑Q55) u (∑ b ∈ s, g b) =
      ∑ b ∈ s, QuadraticMap.polar (⇑Q55) u (g b) := by
  classical
  induction s using Finset.induction with
  | empty => simp [QuadraticMap.polar_zero_right]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, QuadraticMap.polar_add_right, ih]

lemma polar_Q55_eq_splitMetric (u w : V55) :
    QuadraticMap.polar (⇑Q55) u w =
      2 * ∑ a : SplitIndex, signSplit a * v55EquivSplitFun u a * v55EquivSplitFun w a := by
  have h1 : u = ∑ a : SplitIndex, v55EquivSplitFun u a • basisVec55 a := v55_eq_sum_basisVec55 u
  have h2 : w = ∑ b : SplitIndex, v55EquivSplitFun w b • basisVec55 b := v55_eq_sum_basisVec55 w
  conv_lhs => rw [h1, h2]
  rw [polar_sum_left_aux]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [polar_sum_right_aux]
  simp only [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
    smul_eq_mul, polar_Q55_basisVec55]
  rw [Finset.sum_eq_single a]
  · simp; ring
  · intro b _ hba; simp [hba.symm]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

/-- Matrix representation of `bivectorLieVectorAction Q55 B` in the basis `basisVec55`. -/
def bivectorToMat55 (B : BivectorLie Q55) : Mat55 :=
  fun a b => v55EquivSplitFun (bivectorLieVectorAction Q55 B (basisVec55 b)) a

lemma bivectorToMat55_mulVec (B : BivectorLie Q55) (v : V55) :
    bivectorToMat55 B *ᵥ v55EquivSplitFun v =
      v55EquivSplitFun (bivectorLieVectorAction Q55 B v) := by
  ext a
  conv_rhs => rw [v55_eq_sum_basisVec55 v, map_sum, map_sum]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [bivectorToMat55, mul_comm]

lemma bivectorToMat55_mem_so55 (B : BivectorLie Q55) :
    bivectorToMat55 B ∈ so55Mat55 := by
  rw [mem_so55Mat55_iff, IsO55Lie]
  ext i j
  have hkill := (bivectorLieActionLane_isLeibniz_and_killing Q55 B (basisVec55 i) (basisVec55 j)).2.2
  rw [polar_Q55_eq_splitMetric, polar_Q55_eq_splitMetric] at hkill
  have hs1 : ∑ a : SplitIndex, signSplit a *
      v55EquivSplitFun (bivectorLieVectorAction Q55 B (basisVec55 i)) a *
      v55EquivSplitFun (basisVec55 j) a =
      signSplit j * bivectorToMat55 B j i := by
    rw [Finset.sum_eq_single j]
    · simp [v55EquivSplitFun_basisVec55, bivectorToMat55]
    · intro a _ haj; simp [v55EquivSplitFun_basisVec55, haj.symm]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hs2 : ∑ a : SplitIndex, signSplit a *
      v55EquivSplitFun (basisVec55 i) a *
      v55EquivSplitFun (bivectorLieVectorAction Q55 B (basisVec55 j)) a =
      signSplit i * bivectorToMat55 B i j := by
    rw [Finset.sum_eq_single i]
    · simp [v55EquivSplitFun_basisVec55, bivectorToMat55]
    · intro a _ hai; simp [v55EquivSplitFun_basisVec55, hai.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hs1, hs2, ← mul_add] at hkill
  have hsum0 : signSplit j * bivectorToMat55 B j i + signSplit i * bivectorToMat55 B i j = 0 :=
    (mul_eq_zero.mp hkill).resolve_left two_ne_zero
  change ((bivectorToMat55 B)ᵀ * splitMetric + splitMetric * bivectorToMat55 B) i j = 0
  have hsm : ∀ a b : SplitIndex, splitMetric a b = if a = b then signSplit a else 0 := by
    intro a b
    rcases a with a | a <;> rcases b with b | b
    · simp [splitMetric, signSplit, Matrix.fromBlocks, Matrix.one_apply]
    · simp [splitMetric]
    · simp [splitMetric]
    · by_cases hab : a = b <;> simp [splitMetric, signSplit, Matrix.fromBlocks, hab]
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  have hL : (∑ x : SplitIndex, (bivectorToMat55 B)ᵀ i x * splitMetric x j) =
      bivectorToMat55 B j i * signSplit j := by
    rw [Finset.sum_eq_single j]
    · simp [hsm, Matrix.transpose_apply]
    · intro x _ hxj; simp [hsm, hxj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hR : (∑ x : SplitIndex, splitMetric i x * bivectorToMat55 B x j) =
      signSplit i * bivectorToMat55 B i j := by
    rw [Finset.sum_eq_single i]
    · simp [hsm]
    · intro x _ hxi; simp [hsm, hxi.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hL, hR]
  linarith

lemma bivectorLieVectorAction_lie (B₁ B₂ : BivectorLie Q55) (v : V55) :
    bivectorLieVectorAction Q55 ⁅B₁, B₂⁆ v =
      bivectorLieVectorAction Q55 B₁ (bivectorLieVectorAction Q55 B₂ v) -
      bivectorLieVectorAction Q55 B₂ (bivectorLieVectorAction Q55 B₁ v) := by
  apply ι55_injective
  have hι : ∀ B : BivectorLie Q55, ∀ u : V55,
      ι55 (bivectorLieVectorAction Q55 B u) =
        (bivectorLieActionLane Q55).act B (ι55 u) := fun B u =>
    ι_ofInjective_symm Q55 _ (bivectorLie_act_ι_mem_range Q55 B u)
  rw [map_sub, hι, hι, hι, hι, hι]
  have hlie := LieHom.map_lie (bivectorLieActionLane Q55).act B₁ B₂
  exact LinearMap.congr_fun hlie (ι55 v)

lemma bivectorToMat55_basis (a b : SplitIndex) :
    bivectorToMat55 ⟨bivectorBasisElem Q55 (basisVec55 a) (basisVec55 b),
      Submodule.subset_span ⟨basisVec55 a, basisVec55 b, rfl⟩⟩ =
      signSplit b • Matrix.single a b (1 : ℝ) - signSplit a • Matrix.single b a (1 : ℝ) := by
  ext i j
  rw [bivectorToMat55, bivectorLieVectorAction_basis]
  dsimp [bivectorAction]
  rw [map_smul, map_sub, map_smul, map_smul, Pi.smul_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    polar_Q55_basisVec55, polar_Q55_basisVec55,
    v55EquivSplitFun_basisVec55, v55EquivSplitFun_basisVec55]
  simp only [Matrix.single_apply]
  have hL : (1 / 2 : ℝ) * ((if b = j then 2 * signSplit b else 0) * (if a = i then 1 else 0)) =
      signSplit b * (if a = i ∧ b = j then 1 else 0) := by
    by_cases hai : a = i <;> by_cases hbj : b = j
    · simp only [hai, hbj, ↓reduceIte, _root_.mul_one, and_self]
      ring
    · simp [hai, hbj]
    · simp [hai, hbj]
    · simp [hai, hbj]
  have hR : (1 / 2 : ℝ) * ((if a = j then 2 * signSplit a else 0) * (if b = i then 1 else 0)) =
      signSplit a * (if b = i ∧ a = j then 1 else 0) := by
    by_cases hbi : b = i <;> by_cases haj : a = j
    · simp only [hbi, haj, ↓reduceIte, _root_.mul_one, and_self]
      ring
    · simp [hbi, haj]
    · simp [hbi, haj]
    · simp [hbi, haj]
  rw [mul_sub, hL, hR]

lemma bivectorBasisElem_swap (u v : V55) :
    bivectorBasisElem Q55 u v = -bivectorBasisElem Q55 v u := by
  simp only [bivectorBasisElem, ← smul_neg, neg_sub]

lemma bivectorBasisElem_add_left (u₁ u₂ v : V55) :
    bivectorBasisElem Q55 (u₁ + u₂) v = bivectorBasisElem Q55 u₁ v + bivectorBasisElem Q55 u₂ v := by
  simp only [bivectorBasisElem, map_add, add_mul, mul_add, ← smul_add]
  congr 1; noncomm_ring

lemma bivectorBasisElem_add_right (u v₁ v₂ : V55) :
    bivectorBasisElem Q55 u (v₁ + v₂) = bivectorBasisElem Q55 u v₁ + bivectorBasisElem Q55 u v₂ := by
  simp only [bivectorBasisElem, map_add, add_mul, mul_add, ← smul_add]
  congr 1; noncomm_ring

lemma bivectorBasisElem_smul_left (r : ℝ) (u v : V55) :
    bivectorBasisElem Q55 (r • u) v = r • bivectorBasisElem Q55 u v := by
  rw [bivectorBasisElem, map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_comm,
    ← bivectorBasisElem]

lemma bivectorBasisElem_smul_right (r : ℝ) (u v : V55) :
    bivectorBasisElem Q55 u (r • v) = r • bivectorBasisElem Q55 u v := by
  rw [bivectorBasisElem, map_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm,
    ← bivectorBasisElem]

private lemma so55Mat55_entry_skew {X : Mat55} (hX : X ∈ so55Mat55) (a b : SplitIndex) :
    X b a * signSplit b + signSplit a * X a b = 0 := by
  rw [mem_so55Mat55_iff, IsO55Lie] at hX
  have h := congrFun (congrFun hX a) b
  have hsm : ∀ p q : SplitIndex, splitMetric p q = if p = q then signSplit p else 0 := by
    intro p q
    rcases p with p | p <;> rcases q with q | q
    · simp [splitMetric, signSplit, Matrix.fromBlocks, Matrix.one_apply]
    · simp [splitMetric]
    · simp [splitMetric]
    · by_cases hpq : p = q <;> simp [splitMetric, signSplit, Matrix.fromBlocks, hpq]
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply] at h
  have hL : (∑ x : SplitIndex, Xᵀ a x * splitMetric x b) = X b a * signSplit b := by
    rw [Finset.sum_eq_single b]
    · simp [hsm, Matrix.transpose_apply]
    · intro x _ hxb; simp [hsm, hxb]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  have hR : (∑ x : SplitIndex, splitMetric a x * X x b) = signSplit a * X a b := by
    rw [Finset.sum_eq_single a]
    · simp [hsm]
    · intro x _ hxa; simp [hsm, hxa.symm]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  rwa [hL, hR] at h

/-- Inverse map `so55Mat55 →ₗ[ℝ] BivectorLie Q55`. -/
def so55ToBivector : so55Mat55 →ₗ[ℝ] BivectorLie Q55 where
  toFun X :=
    ⟨(1 / 2 : ℝ) • ∑ a : SplitIndex, ∑ b : SplitIndex,
        (X.1 a b * signSplit b) • bivectorBasisElem Q55 (basisVec55 a) (basisVec55 b),
      Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ =>
        Submodule.sum_mem _ fun b _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨basisVec55 a, basisVec55 b, rfl⟩))⟩
  map_add' X Y := by
    apply Subtype.ext
    change (1 / 2 : ℝ) • ∑ a : SplitIndex, ∑ b : SplitIndex,
        ((X.1 a b + Y.1 a b) * signSplit b) • bivectorBasisElem Q55 (basisVec55 a) (basisVec55 b) =
      (1 / 2 : ℝ) • ∑ a : SplitIndex, ∑ b : SplitIndex,
        (X.1 a b * signSplit b) • bivectorBasisElem Q55 (basisVec55 a) (basisVec55 b) +
      (1 / 2 : ℝ) • ∑ a : SplitIndex, ∑ b : SplitIndex,
        (Y.1 a b * signSplit b) • bivectorBasisElem Q55 (basisVec55 a) (basisVec55 b)
    simp_rw [add_mul, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' r X := by
    apply Subtype.ext
    change (1 / 2 : ℝ) • ∑ a : SplitIndex, ∑ b : SplitIndex,
        ((r * X.1 a b) * signSplit b) • bivectorBasisElem Q55 (basisVec55 a) (basisVec55 b) =
      r • ((1 / 2 : ℝ) • ∑ a : SplitIndex, ∑ b : SplitIndex,
        (X.1 a b * signSplit b) • bivectorBasisElem Q55 (basisVec55 a) (basisVec55 b))
    rw [smul_comm r (1 / 2 : ℝ)]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_smul]
    congr 1
    ring

private lemma so55ToBivector_bivectorToMat55_basis (p q : SplitIndex) :
    so55ToBivector
        ⟨bivectorToMat55 ⟨bivectorBasisElem Q55 (basisVec55 p) (basisVec55 q),
          Submodule.subset_span ⟨basisVec55 p, basisVec55 q, rfl⟩⟩,
          bivectorToMat55_mem_so55 _⟩ =
      ⟨bivectorBasisElem Q55 (basisVec55 p) (basisVec55 q),
        Submodule.subset_span ⟨basisVec55 p, basisVec55 q, rfl⟩⟩ := by
  apply Subtype.ext
  change (1 / 2 : ℝ) • ∑ a : SplitIndex, ∑ b : SplitIndex,
      ((bivectorToMat55 ⟨bivectorBasisElem Q55 (basisVec55 p) (basisVec55 q), _⟩ a b) *
        signSplit b) • bivectorBasisElem Q55 (basisVec55 a) (basisVec55 b) =
    bivectorBasisElem Q55 (basisVec55 p) (basisVec55 q)
  rw [bivectorToMat55_basis]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  have hterm : ∀ a b : SplitIndex,
      ((signSplit q * (if p = a ∧ q = b then (1 : ℝ) else 0) -
        signSplit p * (if q = a ∧ p = b then (1 : ℝ) else 0)) * signSplit b) •
          bivectorBasisElem Q55 (basisVec55 a) (basisVec55 b) =
      (if p = a ∧ q = b then (signSplit q * signSplit q) •
          bivectorBasisElem Q55 (basisVec55 p) (basisVec55 q) else 0) -
      (if q = a ∧ p = b then (signSplit p * signSplit p) •
          bivectorBasisElem Q55 (basisVec55 q) (basisVec55 p) else 0) := by
    intro a b
    by_cases h1 : p = a ∧ q = b <;> by_cases h2 : q = a ∧ p = b
    · rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨hpq, _⟩
      subst hpq
      simp [sub_self]
    · rcases h1 with ⟨rfl, rfl⟩
      simp [h2]
    · rcases h2 with ⟨rfl, rfl⟩
      simp [h1]
    · simp [h1, h2]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hs1 : (∑ a : SplitIndex, ∑ b : SplitIndex,
      if p = a ∧ q = b then (signSplit q * signSplit q) •
        bivectorBasisElem Q55 (basisVec55 p) (basisVec55 q) else 0) =
      bivectorBasisElem Q55 (basisVec55 p) (basisVec55 q) := by
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro b _ hbq; simp [hbq.symm]
      · intro hq; exact False.elim (hq (Finset.mem_univ q))
    · intro a _ hap
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [hap.symm]
    · intro hp; exact False.elim (hp (Finset.mem_univ p))
  have hs2 : (∑ a : SplitIndex, ∑ b : SplitIndex,
      if q = a ∧ p = b then (signSplit p * signSplit p) •
        bivectorBasisElem Q55 (basisVec55 q) (basisVec55 p) else 0) =
      bivectorBasisElem Q55 (basisVec55 q) (basisVec55 p) := by
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single p]
      · simp
      · intro b _ hbp; simp [hbp.symm]
      · intro hp; exact False.elim (hp (Finset.mem_univ p))
    · intro a _ haq
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [haq.symm]
    · intro hq; exact False.elim (hq (Finset.mem_univ q))
  rw [hs1, hs2, bivectorBasisElem_swap (basisVec55 q) (basisVec55 p), sub_neg_eq_add,
    ← two_smul ℝ, smul_smul]
  norm_num

private lemma bivectorBasisElem_sum_left (s : Finset SplitIndex) (f : SplitIndex → V55) (v : V55) :
    bivectorBasisElem Q55 (∑ p ∈ s, f p) v = ∑ p ∈ s, bivectorBasisElem Q55 (f p) v := by
  classical
  induction s using Finset.induction with
  | empty => simp [bivectorBasisElem]
  | insert p s hp ih =>
    rw [Finset.sum_insert hp, Finset.sum_insert hp, bivectorBasisElem_add_left, ih]

private lemma bivectorBasisElem_sum_right (u : V55) (s : Finset SplitIndex) (g : SplitIndex → V55) :
    bivectorBasisElem Q55 u (∑ q ∈ s, g q) = ∑ q ∈ s, bivectorBasisElem Q55 u (g q) := by
  classical
  induction s using Finset.induction with
  | empty => simp [bivectorBasisElem]
  | insert q s hq ih =>
    rw [Finset.sum_insert hq, Finset.sum_insert hq, bivectorBasisElem_add_right, ih]

private lemma bivectorLie_coe_sum {ι : Type*} (s : Finset ι) (f : ι → BivectorLie Q55) :
    ((∑ i ∈ s, f i : BivectorLie Q55) : Cl55) = ∑ i ∈ s, (f i : Cl55) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    change ((f i + ∑ j ∈ s, f j : BivectorLie Q55) : Cl55) = _
    rw [Submodule.coe_add, ih]

/-- Explicit Lie algebra isomorphism `BivectorLie Q55 ≃ₗ⁅ℝ⁆ so55Mat55`. -/
def spinLieEquivSo : BivectorLie Q55 ≃ₗ⁅ℝ⁆ so55Mat55 where
  toFun B := ⟨bivectorToMat55 B, bivectorToMat55_mem_so55 B⟩
  invFun X := so55ToBivector X
  left_inv B := by
    rcases B with ⟨Bval, hB⟩
    induction hB using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨u, v, rfl⟩
      have hu := v55_eq_sum_basisVec55 u
      have hv := v55_eq_sum_basisVec55 v
      have hdecomp : (⟨bivectorBasisElem Q55 u v,
          Submodule.subset_span ⟨u, v, rfl⟩⟩ : BivectorLie Q55) =
          ∑ p : SplitIndex, ∑ q : SplitIndex,
            (v55EquivSplitFun u p * v55EquivSplitFun v q) •
              ⟨bivectorBasisElem Q55 (basisVec55 p) (basisVec55 q),
                Submodule.subset_span ⟨basisVec55 p, basisVec55 q, rfl⟩⟩ := by
        apply Subtype.ext
        rw [bivectorLie_coe_sum]
        simp_rw [bivectorLie_coe_sum]
        change bivectorBasisElem Q55 u v =
          ∑ p : SplitIndex, ∑ q : SplitIndex,
            (v55EquivSplitFun u p * v55EquivSplitFun v q) •
              bivectorBasisElem Q55 (basisVec55 p) (basisVec55 q)
        conv_lhs => rw [hu, hv]
        rw [bivectorBasisElem_sum_left]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [bivectorBasisElem_sum_right]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [bivectorBasisElem_smul_left, bivectorBasisElem_smul_right, smul_smul]
      rw [hdecomp]
      set f : BivectorLie Q55 →ₗ[ℝ] so55Mat55 :=
        { toFun := fun L => ⟨bivectorToMat55 L, bivectorToMat55_mem_so55 L⟩
          map_add' := fun L₁ L₂ => by apply Subtype.ext; ext a b; simp [bivectorToMat55]
          map_smul' := fun r L => by apply Subtype.ext; ext a b; simp [bivectorToMat55] }
      change so55ToBivector (f _) = _
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, map_smul]
      congr 1
      exact so55ToBivector_bivectorToMat55_basis p q
    | zero =>
      change so55ToBivector ⟨bivectorToMat55 0, bivectorToMat55_mem_so55 0⟩ = 0
      have hz : bivectorToMat55 (0 : BivectorLie Q55) = 0 := by
        ext a b; simp [bivectorToMat55]
      apply Subtype.ext
      simp [so55ToBivector, hz]
    | add x y hx hy ihx ihy =>
      have hadd : (⟨x + y, Submodule.add_mem _ hx hy⟩ : BivectorLie Q55) =
          ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [hadd]
      have hmat : bivectorToMat55 (⟨x, hx⟩ + ⟨y, hy⟩) =
          bivectorToMat55 ⟨x, hx⟩ + bivectorToMat55 ⟨y, hy⟩ := by
        ext a b; simp [bivectorToMat55]
      have hsub : (⟨bivectorToMat55 (⟨x, hx⟩ + ⟨y, hy⟩), bivectorToMat55_mem_so55 _⟩ : so55Mat55) =
          ⟨bivectorToMat55 ⟨x, hx⟩, bivectorToMat55_mem_so55 _⟩ +
          ⟨bivectorToMat55 ⟨y, hy⟩, bivectorToMat55_mem_so55 _⟩ := by
        apply Subtype.ext; exact hmat
      dsimp only at ihx ihy ⊢
      rw [hsub, map_add, ihx, ihy]
    | smul r x hx ih =>
      have hsm : (⟨r • x, Submodule.smul_mem _ r hx⟩ : BivectorLie Q55) =
          r • ⟨x, hx⟩ := rfl
      rw [hsm]
      have hmat : bivectorToMat55 (r • ⟨x, hx⟩) = r • bivectorToMat55 ⟨x, hx⟩ := by
        ext a b; simp [bivectorToMat55]
      have hsub : (⟨bivectorToMat55 (r • ⟨x, hx⟩), bivectorToMat55_mem_so55 _⟩ : so55Mat55) =
          r • ⟨bivectorToMat55 ⟨x, hx⟩, bivectorToMat55_mem_so55 _⟩ := by
        apply Subtype.ext; exact hmat
      dsimp only at ih ⊢
      rw [hsub, map_smul, ih]
  right_inv X := by
    apply Subtype.ext
    ext i j
    change v55EquivSplitFun (bivectorLieVectorAction Q55 (so55ToBivector X) (basisVec55 j)) i =
      X.1 i j
    have hact : bivectorLieVectorAction Q55 (so55ToBivector X) =
        (1 / 2 : ℝ) • ∑ a : SplitIndex, ∑ b : SplitIndex,
          (X.1 a b * signSplit b) • bivectorAction Q55 (basisVec55 a) (basisVec55 b) := by
      have hcoe : so55ToBivector X = (1 / 2 : ℝ) • ∑ a : SplitIndex, ∑ b : SplitIndex,
          (X.1 a b * signSplit b) •
            (⟨bivectorBasisElem Q55 (basisVec55 a) (basisVec55 b),
              Submodule.subset_span ⟨basisVec55 a, basisVec55 b, rfl⟩⟩ : BivectorLie Q55) := by
        apply Subtype.ext
        dsimp only [so55ToBivector, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Submodule.coe_smul_of_tower, bivectorLie_coe_sum]
        congr 1
      rw [hcoe]
      simp only [map_smul, map_sum, bivectorLieVectorAction_basis]
    rw [hact]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
      Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, bivectorAction,
      LinearMap.coe_mk, AddHom.coe_mk, map_sub, polar_Q55_basisVec55,
      v55EquivSplitFun_basisVec55]
    have hterm : ∀ (x : ℝ) (a b : SplitIndex),
        (x * signSplit b) * ((1 / 2 : ℝ) *
          ((if b = j then 2 * signSplit b else 0) * (if a = i then 1 else 0) -
           (if a = j then 2 * signSplit a else 0) * (if b = i then 1 else 0))) =
        (if a = i ∧ b = j then x else 0) -
        (if a = j ∧ b = i then x * signSplit i * signSplit j else 0) := by
      intro x a b
      have h1 : (x * signSplit b) * ((1 / 2 : ℝ) *
          ((if b = j then 2 * signSplit b else 0) * (if a = i then 1 else 0))) =
          if a = i ∧ b = j then x else 0 := by
        by_cases hai : a = i <;> by_cases hbj : b = j
        · subst hai; subst hbj
          simp only [↓reduceIte, _root_.mul_one, and_self]
          calc
            x * signSplit b * ((1 / 2 : ℝ) * (2 * signSplit b))
                = x * (signSplit b * signSplit b) := by ring
            _ = x := by rw [signSplit_sq, _root_.mul_one]
        · simp [hai, hbj]
        · simp [hai, hbj]
        · simp [hai, hbj]
      have h2 : (x * signSplit b) * ((1 / 2 : ℝ) *
          ((if a = j then 2 * signSplit a else 0) * (if b = i then 1 else 0))) =
          if a = j ∧ b = i then x * signSplit i * signSplit j else 0 := by
        by_cases haj : a = j <;> by_cases hbi : b = i
        · subst haj; subst hbi
          simp only [↓reduceIte, _root_.mul_one, and_self]
          ring
        · simp [haj, hbi]
        · simp [haj, hbi]
        · simp [haj, hbi]
      rw [mul_sub, mul_sub, h1, h2]
    have hsum_eq : (∑ a : SplitIndex, ∑ b : SplitIndex,
        (X.1 a b * signSplit b) * ((1 / 2 : ℝ) *
          ((if b = j then 2 * signSplit b else 0) * (if a = i then 1 else 0) -
           (if a = j then 2 * signSplit a else 0) * (if b = i then 1 else 0)))) =
        (∑ a : SplitIndex, ∑ b : SplitIndex, if a = i ∧ b = j then X.1 i j else 0) -
        (∑ a : SplitIndex, ∑ b : SplitIndex,
          if a = j ∧ b = i then X.1 j i * signSplit i * signSplit j else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hterm (X.1 a b) a b]
      have hite1 : (if a = i ∧ b = j then X.1 a b else 0) =
          if a = i ∧ b = j then X.1 i j else 0 := by
        by_cases h : a = i ∧ b = j
        · rcases h with ⟨rfl, rfl⟩; rfl
        · simp [h]
      have hite2 : (if a = j ∧ b = i then X.1 a b * signSplit i * signSplit j else 0) =
          if a = j ∧ b = i then X.1 j i * signSplit i * signSplit j else 0 := by
        by_cases h : a = j ∧ b = i
        · rcases h with ⟨rfl, rfl⟩; rfl
        · simp [h]
      rw [hite1, hite2]
    have hhalf : (1 / 2 : ℝ) * (∑ a : SplitIndex, ∑ b : SplitIndex,
        (X.1 a b * signSplit b) * ((1 / 2 : ℝ) *
          ((if b = j then 2 * signSplit b else 0) * (if a = i then 1 else 0) -
           (if a = j then 2 * signSplit a else 0) * (if b = i then 1 else 0)))) =
        (1 / 2 : ℝ) * ((∑ a : SplitIndex, ∑ b : SplitIndex, if a = i ∧ b = j then X.1 i j else 0) -
        (∑ a : SplitIndex, ∑ b : SplitIndex,
          if a = j ∧ b = i then X.1 j i * signSplit i * signSplit j else 0)) :=
      congrArg ((1 / 2 : ℝ) * ·) hsum_eq
    rw [hhalf]
    have hs1 : (∑ a : SplitIndex, ∑ b : SplitIndex,
        if a = i ∧ b = j then X.1 i j else 0) = X.1 i j := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; simp [hbj]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      · intro a _ hai
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [hai]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hs2 : (∑ a : SplitIndex, ∑ b : SplitIndex,
        if a = j ∧ b = i then X.1 j i * signSplit i * signSplit j else 0) =
        X.1 j i * signSplit i * signSplit j := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hbi; simp [hbi]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      · intro a _ haj
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [haj]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    rw [hs1, hs2]
    have hskew := so55Mat55_entry_skew X.2 i j
    have hswap : X.1 j i * signSplit i * signSplit j = -X.1 i j := by
      have hmul : (X.1 j i * signSplit j + signSplit i * X.1 i j) * signSplit i = 0 := by
        rw [hskew, zero_mul]
      calc
        X.1 j i * signSplit i * signSplit j
            = (X.1 j i * signSplit j + signSplit i * X.1 i j) * signSplit i -
                (signSplit i * signSplit i) * X.1 i j := by ring
        _ = 0 - 1 * X.1 i j := by rw [hmul, signSplit_sq]
        _ = -X.1 i j := by ring
    rw [hswap]
    ring
  map_add' B₁ B₂ := by
    apply Subtype.ext
    ext a b
    simp [bivectorToMat55]
  map_smul' r B := by
    apply Subtype.ext
    ext a b
    simp [bivectorToMat55]
  map_lie' {B₁ B₂} := by
    apply Subtype.ext
    ext i j
    change bivectorToMat55 ⁅B₁, B₂⁆ i j =
      (bivectorToMat55 B₁ * bivectorToMat55 B₂ - bivectorToMat55 B₂ * bivectorToMat55 B₁) i j
    have h1 := congrFun (congrArg (fun v => v55EquivSplitFun v)
      (bivectorLieVectorAction_lie B₁ B₂ (basisVec55 j))) i
    rw [← bivectorToMat55_mulVec] at h1
    simp only [map_sub, Pi.sub_apply, ← bivectorToMat55_mulVec] at h1
    have hbasis : v55EquivSplitFun (basisVec55 j) = Pi.single j 1 := by
      ext k
      rw [v55EquivSplitFun_basisVec55]
      simp [Pi.single_apply, eq_comm]
    rw [hbasis] at h1
    rw [Matrix.mulVec_single, Matrix.mulVec_single] at h1
    simp only [MulOpposite.op_one, one_smul, Matrix.col_apply, Matrix.mulVec, dotProduct,
      Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, _root_.mul_one] at h1
    rw [h1]
    simp only [Matrix.sub_apply, Matrix.mul_apply, bivectorToMat55]

/-- Lie algebra isomorphism `spinLieSubalgebra ≃ₗ⁅ℝ⁆ so55Mat55`. -/
def spinSubalgebraEquivSo55 : spinLieSubalgebra ≃ₗ⁅ℝ⁆ so55Mat55 :=
  bivectorLieEquivSpinSubalgebra.symm.trans spinLieEquivSo

/-- Lie algebra isomorphism `so55Mat55 ≃ₗ⁅ℝ⁆ so55SplitLie`. -/
def so55Mat55EquivSplit : so55Mat55 ≃ₗ⁅ℝ⁆ so55SplitLie :=
  LieEquiv.ofEq so55Mat55 so55SplitLie (by
    ext X
    exact mem_so55Mat55_iff X)

/-- Lie algebra isomorphism `BivectorLie Q55 ≃ₗ⁅ℝ⁆ so55SplitLie`. -/
def spinLieEquivSplit : BivectorLie Q55 ≃ₗ⁅ℝ⁆ so55SplitLie :=
  spinLieEquivSo.trans so55Mat55EquivSplit

/-- Lie algebra isomorphism `BivectorLie Q55 ≃ₗ⁅ℝ⁆ so55KreinLieSubalgebra`. -/
def spinLieEquivKrein : BivectorLie Q55 ≃ₗ⁅ℝ⁆ so55KreinLieSubalgebra :=
  spinLieEquivSplit.trans kreinToSplitLieEquiv.symm

theorem bivectorLie_finrank : Module.finrank ℝ (BivectorLie Q55) = 45 := by
  rw [spinLieEquivSo.toLinearEquiv.finrank_eq, finrank_so55Mat55]

theorem spinLieSubalgebra_finrank : Module.finrank ℝ spinLieSubalgebra = 45 := by
  rw [← bivectorLieEquivSpinSubalgebra.toLinearEquiv.finrank_eq, bivectorLie_finrank]

/-- Injective Lie algebra embedding of `BivectorLie Q55` into `Matrix (Fin 32) (Fin 32) ℝ`. -/
def spinLieToMat32 : BivectorLie Q55 →ₗ⁅ℝ⁆ Matrix (Fin 32) (Fin 32) ℝ :=
  cl55EquivMat32.toAlgHom.toLieHom.comp bivectorToCl55LieHom

theorem spinLieToMat32_injective : Function.Injective spinLieToMat32 := by
  intro B₁ B₂ h
  have hcl : bivectorToCl55LieHom B₁ = bivectorToCl55LieHom B₂ := cl55EquivMat32.injective h
  have h2 := congrArg ((2 : ℝ) • ·) hcl
  apply Subtype.ext
  simpa [bivectorToCl55LieHom, smul_smul] using h2

/-! ## Section 4: T16 Non-Commutativity Witnesses -/

/-- Explicit T16 non-commutativity witness in `BivectorLie Q55`. -/
theorem bivectorLie_noncomm_witness :
    let B₁ : BivectorLie Q55 :=
      ⟨bivectorBasisElem Q55 (e_pos 0) (e_pos 1),
        Submodule.subset_span ⟨e_pos 0, e_pos 1, rfl⟩⟩
    let B₂ : BivectorLie Q55 :=
      ⟨bivectorBasisElem Q55 (e_pos 1) (e_pos 2),
        Submodule.subset_span ⟨e_pos 1, e_pos 2, rfl⟩⟩
    ⁅B₁, B₂⁆ ≠ 0 := by
  intro B₁ B₂ h
  have hm := congrArg (fun B : BivectorLie Q55 => (spinLieEquivSo B).1 (Sum.inl 0) (Sum.inl 2)) h
  have hb : (spinLieEquivSo ⁅B₁, B₂⁆).1 =
      (spinLieEquivSo B₁).1 * (spinLieEquivSo B₂).1 -
        (spinLieEquivSo B₂).1 * (spinLieEquivSo B₁).1 := by
    rw [LieEquiv.map_lie]
    rfl
  rw [hb, map_zero] at hm
  have hB1 : (spinLieEquivSo B₁).1 = rotPlus 0 1 := by
    change bivectorToMat55 B₁ = rotPlus 0 1
    dsimp [B₁]
    rw [show e_pos 0 = basisVec55 (Sum.inl 0) from rfl,
      show e_pos 1 = basisVec55 (Sum.inl 1) from rfl,
      bivectorToMat55_basis, signSplit, signSplit, one_smul, rotPlus]
    ext a b
    rcases a with a | a <;> rcases b with b | b <;>
      simp [Matrix.fromBlocks, Matrix.single_apply, eq_comm]
  have hB2 : (spinLieEquivSo B₂).1 = rotPlus 1 2 := by
    change bivectorToMat55 B₂ = rotPlus 1 2
    dsimp [B₂]
    rw [show e_pos 1 = basisVec55 (Sum.inl 1) from rfl,
      show e_pos 2 = basisVec55 (Sum.inl 2) from rfl,
      bivectorToMat55_basis, signSplit, signSplit, one_smul, rotPlus]
    ext a b
    rcases a with a | a <;> rcases b with b | b <;>
      simp [Matrix.fromBlocks, Matrix.single_apply, eq_comm]
  rw [hB1, hB2] at hm
  have hval : (rotPlus 0 1 * rotPlus 1 2 - rotPlus 1 2 * rotPlus 0 1) (Sum.inl 0) (Sum.inl 2) = 1 := by
    simp [rotPlus, Matrix.fromBlocks_multiply, Matrix.mul_apply, Matrix.single_apply]
  rw [hval] at hm
  norm_num at hm

/-- Explicit T16 non-commutativity witness in `spinLieSubalgebra` and `Cl55`. -/
theorem spinLieSubalgebra_noncomm_witness :
    ∃ S₁ S₂ : spinLieSubalgebra, (S₁ : Cl55) * (S₂ : Cl55) ≠ (S₂ : Cl55) * (S₁ : Cl55) := by
  let B₁ : BivectorLie Q55 :=
    ⟨bivectorBasisElem Q55 (e_pos 0) (e_pos 1), Submodule.subset_span ⟨e_pos 0, e_pos 1, rfl⟩⟩
  let B₂ : BivectorLie Q55 :=
    ⟨bivectorBasisElem Q55 (e_pos 1) (e_pos 2), Submodule.subset_span ⟨e_pos 1, e_pos 2, rfl⟩⟩
  refine ⟨bivectorLieEquivSpinSubalgebra B₁, bivectorLieEquivSpinSubalgebra B₂, ?_⟩
  intro h
  have hsub : (bivectorLieEquivSpinSubalgebra B₁ : Cl55) * (bivectorLieEquivSpinSubalgebra B₂ : Cl55) -
      (bivectorLieEquivSpinSubalgebra B₂ : Cl55) * (bivectorLieEquivSpinSubalgebra B₁ : Cl55) = 0 :=
    sub_eq_zero.mpr h
  have hlie : ⁅bivectorLieEquivSpinSubalgebra B₁, bivectorLieEquivSpinSubalgebra B₂⁆ = 0 := by
    apply Subtype.ext; exact hsub
  rw [← LieEquiv.map_lie, ← map_zero bivectorLieEquivSpinSubalgebra] at hlie
  exact bivectorLie_noncomm_witness (bivectorLieEquivSpinSubalgebra.injective hlie)

/-- Explicit T16 non-commutativity witness in `Matrix (Fin 32) (Fin 32) ℝ`. -/
theorem mat32_noncomm_witness :
    cl55EquivMat32 (ι55 (e_pos 0)) * cl55EquivMat32 (ι55 (e_pos 1)) ≠
      cl55EquivMat32 (ι55 (e_pos 1)) * cl55EquivMat32 (ι55 (e_pos 0)) := by
  intro h
  have hcl : ι55 (e_pos 0) * ι55 (e_pos 1) = ι55 (e_pos 1) * ι55 (e_pos 0) :=
    cl55EquivMat32.injective (by simpa only [map_mul] using h)
  have hortho : Q55.IsOrtho (e_pos 0) (e_pos 1) := by
    have h0 : ∀ k : Fin 5, ((if k = 0 then (1 : ℝ) else 0) + (if k = 1 then 1 else 0)) ^ 2 =
        (if k = 0 then 1 else 0) ^ 2 + (if k = 1 then 1 else 0) ^ 2 := by
      intro k
      fin_cases k <;> norm_num
    simp [QuadraticMap.isOrtho_def, Q55_apply, e_pos, h0, Finset.sum_add_distrib]
  have hanti : ι55 (e_pos 0) * ι55 (e_pos 1) = -(ι55 (e_pos 1) * ι55 (e_pos 0)) :=
    CliffordAlgebra.ι_mul_ι_comm_of_isOrtho hortho
  rw [hcl] at hanti
  have hzero : (2 : ℝ) • (ι55 (e_pos 1) * ι55 (e_pos 0)) = 0 := by
    rw [two_smul]
    calc
      ι55 (e_pos 1) * ι55 (e_pos 0) + ι55 (e_pos 1) * ι55 (e_pos 0)
          = ι55 (e_pos 1) * ι55 (e_pos 0) + -(ι55 (e_pos 1) * ι55 (e_pos 0)) := by
            conv_rhs => rhs; rw [← hanti]
      _ = 0 := add_neg_cancel _
  have hprod0 : ι55 (e_pos 1) * ι55 (e_pos 0) = 0 := by
    have := congrArg ((1 / 2 : ℝ) • ·) hzero
    rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, smul_zero] at this
    exact this
  have hone : (1 : Cl55) = 0 := by
    calc
      (1 : Cl55) = (1 : Cl55) * (1 : Cl55) := (_root_.mul_one (1 : Cl55)).symm
      _ = (ι55 (e_pos 1) * ι55 (e_pos 1)) * (ι55 (e_pos 0) * ι55 (e_pos 0)) := by
        rw [e_pos_mul_self 1, e_pos_mul_self 0]
      _ = ι55 (e_pos 1) * (ι55 (e_pos 1) * ι55 (e_pos 0)) * ι55 (e_pos 0) := by noncomm_ring
      _ = 0 := by rw [hprod0, mul_zero, zero_mul]
  exact one_ne_zero hone

end InfoGeometry.Clifford.Cl55Matrix32SpinLieEquiv

end noncomputable section

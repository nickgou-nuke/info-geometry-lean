/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.Clifford55
import InfoGeometry.Clifford.O55SymmetricBlockGrading
import InfoGeometry.Clifford.Cl55Matrix32SpinLieEquiv
import InfoGeometry.Orthogonal.O55CartanClassification
import InfoGeometry.Orthogonal.O55RelativisticSubalgebras
import InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras
import InfoGeometry.Canonical.Orthogonal55FourComponents
import InfoGeometry.Lie.Pin55NondegenerateKreinBridge
import InfoGeometry.Canonical.SouriauLipschitzKosmannBKM
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The orthogonal-basis soldering of `so(5,5)` and `Cl(5,5)`

This file sets up the common real vector carrier for the split-metric matrix
Lie algebra and the Clifford bivector action.  The matrix indices use the
orthogonal basis `(e₀,…,e₄,f₀,…,f₄)`, not the hyperbolic Witt basis.  The
construction is deliberately expressed through this basis equivalence so
that later matrix-to-bivector maps preserve the quadratic form and its signs.
-/

noncomputable section

namespace InfoGeometry.Orthogonal.O55CliffordBivectorMatrixSoldering

open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Clifford.O55SymmetricBlockGrading
open InfoGeometry.Clifford.Cl55Matrix32SpinLieEquiv
open InfoGeometry.Orthogonal.O55CartanClassification
open InfoGeometry.Orthogonal.O55RelativisticSubalgebras
open InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras
open InfoGeometry.Canonical.Orthogonal55FourComponents
open InfoGeometry.Lie.Pin55NondegenerateKreinBridge
open InfoGeometry.Canonical.SouriauKosmannLipschitzBridge
open InfoGeometry.Canonical.SouriauLipschitzKosmannBKM
open scoped Matrix

abbrev SplitCarrier := InfoGeometry.Clifford.O55SymmetricBlockGrading.SplitIndex
abbrev SplitMatrix := InfoGeometry.Clifford.O55SymmetricBlockGrading.Mat55
abbrev Bivector55 := InfoGeometry.Canonical.SouriauLipschitzKosmannBKM.BivectorLie Q55

/-- Coordinates of the orthogonal `(5,5)` vector carrier in the matrix index order. -/
def splitCoordinates (v : V55) : SplitCarrier → ℝ := Sum.elim v.1 v.2

/-- The inverse coordinate map from the orthogonal `Fin 5 ⊕ Fin 5` carrier. -/
def splitCoordinatesEquiv : V55 ≃ₗ[ℝ] (SplitCarrier → ℝ) where
  toFun := splitCoordinates
  invFun x := (fun i => x (Sum.inl i), fun i => x (Sum.inr i))
  left_inv v := by
    rcases v with ⟨vp, vm⟩
    rfl
  right_inv x := by
    funext i
    cases i <;> rfl
  map_add' v w := by
    funext i
    cases i <;> rfl
  map_smul' c v := by
    funext i
    cases i <;> rfl

/-- This coordinate convention agrees with the one used by the canonical
Clifford-to-`so(5,5)` Lie isomorphism. -/
theorem splitCoordinatesEquiv_eq_canonical :
    splitCoordinatesEquiv = v55EquivSplitFun := by
  ext v i
  rfl

/-- Orthogonal basis vectors indexed in exactly the same order as `splitMetric`. -/
def splitBasisVector : SplitCarrier → V55
  | Sum.inl i => e_pos i
  | Sum.inr i => f_neg i

@[simp] theorem splitBasisVector_eq_canonical (i : SplitCarrier) :
    splitBasisVector i = basisVec55 i := by
  cases i <;> rfl

/-- The split-signature of a vector-basis index. -/
def splitSign : SplitCarrier → ℝ
  | Sum.inl _ => 1
  | Sum.inr _ => -1

@[simp] theorem splitSign_eq_canonical (i : SplitCarrier) :
    splitSign i = signSplit i := by
  cases i <;> rfl

@[simp] theorem splitCoordinates_inl (v : V55) (i : Fin 5) :
    splitCoordinates v (Sum.inl i) = v.1 i := rfl

@[simp] theorem splitCoordinates_inr (v : V55) (i : Fin 5) :
    splitCoordinates v (Sum.inr i) = v.2 i := rfl

@[simp] theorem splitSign_sq (i : SplitCarrier) : splitSign i ^ 2 = 1 := by
  cases i <;> simp [splitSign]

@[simp] theorem splitSign_mul_self (i : SplitCarrier) :
    splitSign i * splitSign i = 1 := by
  cases i <;> simp [splitSign]

@[simp] theorem splitCoordinates_basis (i : SplitCarrier) :
    splitCoordinatesEquiv (splitBasisVector i) = Pi.single i 1 := by
  funext j
  cases i <;> cases j <;>
    simp [splitCoordinatesEquiv, splitCoordinates, splitBasisVector, e_pos, f_neg,
      Pi.single_apply]

@[simp] theorem splitCoordinates_basis_apply (i j : SplitCarrier) :
    splitCoordinates (splitBasisVector i) j =
      (Pi.single i (1 : ℝ) : SplitCarrier → ℝ) j := by
  simpa [splitCoordinatesEquiv] using congrFun (splitCoordinates_basis i) j

@[simp] theorem splitBasisVector_coordinates (v : V55) :
    splitCoordinatesEquiv.symm (splitCoordinatesEquiv v) = v :=
  splitCoordinatesEquiv.symm_apply_apply v

/-- The matrix action on `V55`, transported through the orthogonal coordinate equivalence. -/
def splitMatrixAction (X : SplitMatrix) : V55 →ₗ[ℝ] V55 :=
  splitCoordinatesEquiv.symm.toLinearMap.comp
    (X.mulVecLin.comp splitCoordinatesEquiv.toLinearMap)

@[simp] theorem splitCoordinates_splitMatrixAction (X : SplitMatrix) (v : V55) :
    splitCoordinatesEquiv (splitMatrixAction X v) = Matrix.mulVec X (splitCoordinatesEquiv v) := by
  simp [splitMatrixAction]

@[simp] theorem splitMatrixAction_basis (X : SplitMatrix) (j : SplitCarrier) :
    splitMatrixAction X (splitBasisVector j) =
      ∑ i : SplitCarrier, X i j • splitBasisVector i := by
  apply splitCoordinatesEquiv.injective
  rw [splitCoordinates_splitMatrixAction, splitCoordinates_basis, map_sum]
  simp_rw [map_smul, splitCoordinates_basis]
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply, eq_comm]

/-! A coordinate identity used to calibrate the polarization of `Q55`. -/
private theorem sumSquares_polar (x y : Fin 5 → ℝ) :
    (∑ i : Fin 5, (x i + y i) ^ 2) - (∑ i, (x i) ^ 2) -
        (∑ i, (y i) ^ 2) = 2 * ∑ i, x i * y i := by
  calc
    _ = ∑ i : Fin 5, ((x i + y i) ^ 2 - (x i) ^ 2 - (y i) ^ 2) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    _ = ∑ i : Fin 5, 2 * (x i * y i) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = 2 * ∑ i : Fin 5, x i * y i := by rw [← Finset.mul_sum]

/-- The Clifford polarization on `V55` is twice the diagonal form represented
by the orthogonal split metric. -/
theorem q55_polar_splitCoordinates (v w : V55) :
    QuadraticMap.polar Q55 v w =
      2 * ∑ i : SplitCarrier,
        splitSign i * splitCoordinates v i * splitCoordinates w i := by
  rcases v with ⟨x, y⟩
  rcases w with ⟨x', y'⟩
  simp only [QuadraticMap.polar, Q55_apply, Prod.fst_add, Prod.snd_add,
    Pi.add_apply, splitCoordinates, splitSign]
  calc
    _ = ((∑ i : Fin 5, (x i + x' i) ^ 2) - (∑ i, (x i) ^ 2) -
          (∑ i, (x' i) ^ 2)) -
        ((∑ i : Fin 5, (y i + y' i) ^ 2) - (∑ i, (y i) ^ 2) -
          (∑ i, (y' i) ^ 2)) := by ring
    _ = 2 * (∑ i : Fin 5, x i * x' i) - 2 * (∑ i : Fin 5, y i * y' i) := by
      rw [sumSquares_polar, sumSquares_polar]
    _ = 2 * ∑ i : SplitCarrier,
          splitSign i * splitCoordinates (x, y) i * splitCoordinates (x', y') i := by
      have hsum :
          (∑ i : SplitCarrier,
              splitSign i * splitCoordinates (x, y) i * splitCoordinates (x', y') i) =
            (∑ i : Fin 5, x i * x' i) - (∑ i : Fin 5, y i * y' i) := by
        rw [Fintype.sum_sum_type]
        simp [splitCoordinates, splitSign]
        <;> ring
      calc
        2 * (∑ i : Fin 5, x i * x' i) - 2 * (∑ i : Fin 5, y i * y' i) =
            2 * ((∑ i : Fin 5, x i * x' i) - (∑ i : Fin 5, y i * y' i)) := by ring
        _ = 2 * ∑ i : SplitCarrier,
              splitSign i * splitCoordinates (x, y) i * splitCoordinates (x', y') i := by
          rw [← hsum]

/-- The Clifford polarization on the orthogonal split basis is twice the
diagonal form represented by `splitMetric`. -/
theorem q55_polar_splitBasis (i j : SplitCarrier) :
    QuadraticMap.polar Q55 (splitBasisVector i) (splitBasisVector j) =
      if i = j then 2 * splitSign i else 0 := by
  rw [q55_polar_splitCoordinates]
  simp_rw [splitCoordinates_basis_apply]
  cases i <;> cases j <;>
    simp [splitSign, Pi.single_apply, Fintype.sum_sum_type, eq_comm]

/-- A normalized Clifford bivector for each ordered pair in the orthogonal
`(5,5)` basis. -/
def splitBivectorBasis (i j : SplitCarrier) : Bivector55 :=
  ⟨bivectorBasisElem Q55 (splitBasisVector i) (splitBasisVector j),
    Submodule.subset_span ⟨splitBasisVector i, splitBasisVector j, rfl⟩⟩

/-- The induced bivector vector action on an orthogonal basis vector. -/
theorem splitBivectorBasis_action (i j k : SplitCarrier) :
    bivectorLieVectorAction Q55 (splitBivectorBasis i j) (splitBasisVector k) =
      (if j = k then splitSign j • splitBasisVector i else 0) -
        (if i = k then splitSign i • splitBasisVector j else 0) := by
  change bivectorLieVectorAction Q55
    ⟨bivectorBasisElem Q55 (splitBasisVector i) (splitBasisVector j),
      Submodule.subset_span ⟨splitBasisVector i, splitBasisVector j, rfl⟩⟩
    (splitBasisVector k) = _
  rw [bivectorLieVectorAction_basis]
  dsimp only [bivectorAction, LinearMap.coe_mk, AddHom.coe_mk]
  rw [q55_polar_splitBasis, q55_polar_splitBasis]
  by_cases hj : j = k <;> by_cases hi : i = k <;> simp [hj, hi] <;> module

/-- Matrix-to-bivector lift on the orthogonal split carrier.  The coefficient
`(1/2) εⱼ Xᵢⱼ` is fixed by the Clifford normalization
`polar(eᵢ,eⱼ) = 2 εᵢ δᵢⱼ`. -/
def splitMatrixToBivector (X : SplitMatrix) : Bivector55 :=
  ∑ i : SplitCarrier, ∑ j : SplitCarrier,
    ((1 / 2 : ℝ) * splitSign j * X i j) • splitBivectorBasis i j

/-- The orthogonal-basis coefficient formula agrees exactly with the inverse
of the repository's canonical Lie equivalence
`spinLieEquivSo : BivectorLie Q55 ≃ₗ⁅ℝ⁆ so55Mat55`.  This is the soldering
identity: the new coordinate convention is identified with the existing
Clifford-to-orthogonal representation, rather than defining another
isomorphism. -/
theorem splitMatrixToBivector_eq_canonical_inverse
    {X : SplitMatrix} (hX : X ∈ so55Mat55) :
    splitMatrixToBivector X = spinLieEquivSo.symm ⟨X, hX⟩ := by
  apply Subtype.ext
  change (∑ i : SplitCarrier, ∑ j : SplitCarrier,
      ((1 / 2 : ℝ) * splitSign j * X i j) •
        bivectorBasisElem Q55 (splitBasisVector i) (splitBasisVector j)) =
    (1 / 2 : ℝ) • ∑ i : SplitCarrier, ∑ j : SplitCarrier,
      (X i j * signSplit j) •
        bivectorBasisElem Q55 (basisVec55 i) (basisVec55 j)
  simp_rw [splitSign_eq_canonical, splitBasisVector_eq_canonical]
  simp_rw [Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

/-- The soldered matrix-to-bivector equivalence is the inverse of the
canonical `spinLieEquivSo`; no second Lie-algebra isomorphism is introduced. -/
def splitMatrixToBivectorEquiv : so55Mat55 ≃ₗ⁅ℝ⁆ Bivector55 :=
  spinLieEquivSo.symm

theorem splitMatrixToBivector_eq_equiv (X : so55Mat55) :
    splitMatrixToBivector X.1 = splitMatrixToBivectorEquiv X :=
  splitMatrixToBivector_eq_canonical_inverse X.2

private theorem finite_sum_swap {α β M : Type*} [Fintype α] [Fintype β]
    [AddCommMonoid M] (f : α → β → M) :
    (∑ a : α, ∑ b : β, f a b) = ∑ b : β, ∑ a : α, f a b := by
  calc
    (∑ a : α, ∑ b : β, f a b) =
        ∑ p : α × β, f p.1 p.2 :=
      (Fintype.sum_prod_type (fun p : α × β => f p.1 p.2)).symm
    _ = ∑ p : β × α, f p.2 p.1 := by
      exact Fintype.sum_equiv (Equiv.prodComm α β)
        (fun p : α × β => f p.1 p.2) (fun p : β × α => f p.2 p.1)
        (by intro p; rfl)
    _ = ∑ b : β, ∑ a : α, f a b :=
      Fintype.sum_prod_type (fun p : β × α => f p.2 p.1)

private theorem splitMatrixToBivector_action_basis_formula
    (X : SplitMatrix) (k : SplitCarrier) :
    bivectorLieVectorAction Q55 (splitMatrixToBivector X) (splitBasisVector k) =
      (∑ i : SplitCarrier, ((1 / 2 : ℝ) * X i k) • splitBasisVector i) -
        (∑ j : SplitCarrier,
          ((1 / 2 : ℝ) * splitSign j * X k j * splitSign k) • splitBasisVector j) := by
  classical
  have hfirst (i : SplitCarrier) :
      (∑ j : SplitCarrier,
        ((1 / 2 : ℝ) * splitSign j * X i j) •
          (if j = k then splitSign j • splitBasisVector i else 0)) =
        ((1 / 2 : ℝ) * X i k) • splitBasisVector i := by
    simp [Finset.sum_ite_eq', splitSign_mul_self, smul_smul,
      mul_assoc, mul_comm, mul_left_comm]
  have hsecond (j : SplitCarrier) :
      (∑ i : SplitCarrier,
        ((1 / 2 : ℝ) * splitSign j * X i j) •
          (if i = k then splitSign i • splitBasisVector j else 0)) =
        ((1 / 2 : ℝ) * splitSign j * X k j * splitSign k) • splitBasisVector j := by
    simp_rw [smul_ite, smul_zero]
    simp [Finset.sum_ite_eq', smul_smul, mul_assoc, mul_comm, mul_left_comm]
  have hfirstDouble :
      (∑ i : SplitCarrier, ∑ j : SplitCarrier,
        ((1 / 2 : ℝ) * splitSign j * X i j) •
          (if j = k then splitSign j • splitBasisVector i else 0)) =
        ∑ i : SplitCarrier, ((1 / 2 : ℝ) * X i k) • splitBasisVector i := by
    simp_rw [hfirst]
  have hsecondDouble :
      (∑ i : SplitCarrier, ∑ j : SplitCarrier,
        ((1 / 2 : ℝ) * splitSign j * X i j) •
          (if i = k then splitSign i • splitBasisVector j else 0)) =
        ∑ j : SplitCarrier,
          ((1 / 2 : ℝ) * splitSign j * X k j * splitSign k) • splitBasisVector j := by
    rw [finite_sum_swap]
    simp_rw [hsecond]
  calc
    bivectorLieVectorAction Q55 (splitMatrixToBivector X) (splitBasisVector k) =
        (∑ i : SplitCarrier, ∑ j : SplitCarrier,
          ((1 / 2 : ℝ) * splitSign j * X i j) •
            (if j = k then splitSign j • splitBasisVector i else 0)) -
        (∑ i : SplitCarrier, ∑ j : SplitCarrier,
          ((1 / 2 : ℝ) * splitSign j * X i j) •
            (if i = k then splitSign i • splitBasisVector j else 0)) := by
      simp only [splitMatrixToBivector, map_sum, map_smul,
        LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
        splitBivectorBasis_action, smul_sub, smul_zero]
      simp only [Finset.sum_sub_distrib]
    _ = (∑ i : SplitCarrier, ((1 / 2 : ℝ) * X i k) • splitBasisVector i) -
        (∑ j : SplitCarrier,
          ((1 / 2 : ℝ) * splitSign j * X k j * splitSign k) • splitBasisVector j) := by
      rw [hfirstDouble, hsecondDouble]

private theorem splitMatrix_skew_entry {X : SplitMatrix} (hX : X ∈ so55Mat55)
    (i j : SplitCarrier) :
    splitSign i * X i j + splitSign j * X j i = 0 := by
  have hlie : X.transpose * splitMetric + splitMetric * X = 0 :=
    (mem_so55Mat55_iff X).mp hX
  rcases i with i | i <;> rcases j with j | j
  · have h := congrFun (congrFun hlie (Sum.inl j)) (Sum.inl i)
    simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, splitMetric,
      Matrix.one_apply, Matrix.zero_apply, mul_ite, ite_mul, mul_one, mul_zero,
      one_mul, zero_mul, Fintype.sum_sum_type] at h
    simpa [splitSign] using h
  · have h := congrFun (congrFun hlie (Sum.inr j)) (Sum.inl i)
    simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, splitMetric,
      Matrix.one_apply, Matrix.zero_apply, Matrix.neg_apply, mul_ite, ite_mul,
      mul_one, mul_zero, one_mul, zero_mul, Fintype.sum_sum_type] at h
    simpa [splitSign] using h
  · have h := congrFun (congrFun hlie (Sum.inl j)) (Sum.inr i)
    simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, splitMetric,
      Matrix.one_apply, Matrix.zero_apply, Matrix.neg_apply, mul_ite, ite_mul,
      mul_one, mul_zero, one_mul, zero_mul, Fintype.sum_sum_type] at h
    simpa [splitSign] using h
  · have h := congrFun (congrFun hlie (Sum.inr j)) (Sum.inr i)
    simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, splitMetric,
      Matrix.one_apply, Matrix.zero_apply, Matrix.neg_apply, mul_ite, ite_mul,
      mul_one, mul_zero, one_mul, zero_mul, Fintype.sum_sum_type] at h
    simpa [splitSign] using h

private theorem splitMatrix_diag_zero {X : SplitMatrix} (hX : X ∈ so55Mat55)
    (i : SplitCarrier) : X i i = 0 := by
  rcases i with i | i
  · have h := splitMatrix_skew_entry hX (Sum.inl i) (Sum.inl i)
    simp [splitSign] at h
    linarith
  · have h := splitMatrix_skew_entry hX (Sum.inr i) (Sum.inr i)
    simp [splitSign] at h
    linarith

private theorem bivectorBasisElem_split_eq_mul_of_ne (i j : SplitCarrier)
    (hij : i ≠ j) :
    bivectorBasisElem Q55 (splitBasisVector i) (splitBasisVector j) =
      ι55 (splitBasisVector i) * ι55 (splitBasisVector j) := by
  have hpolar : QuadraticMap.polar Q55 (splitBasisVector i) (splitBasisVector j) = 0 := by
    rw [q55_polar_splitBasis]
    simp [hij]
  have h := bivectorBasisElem_add_polar Q55 (splitBasisVector i) (splitBasisVector j)
  rw [hpolar, map_zero, smul_zero, add_zero] at h
  exact h

private theorem splitBivectorBasis_sum_eq_product_sum {X : SplitMatrix}
    (hX : X ∈ so55Mat55) :
    (∑ i : SplitCarrier, ∑ j : SplitCarrier,
      (X i j * splitSign j) •
        bivectorBasisElem Q55 (splitBasisVector i) (splitBasisVector j)) =
    ∑ i : SplitCarrier, ∑ j : SplitCarrier,
      (X i j * splitSign j) •
        (ι55 (splitBasisVector i) * ι55 (splitBasisVector j)) := by
  classical
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j
    have hdiag := splitMatrix_diag_zero hX i
    simp [hdiag, bivectorBasisElem]
  · rw [bivectorBasisElem_split_eq_mul_of_ne i j hij]

private theorem splitSign_fin10Equiv (i : SplitCarrier) :
    sign55 (fin10Equiv i) = splitSign i := by
  rcases i with i | i
  · simp [sign55, splitSign, fin10Equiv_inl_val]
  · simp [sign55, splitSign, fin10Equiv_inr_val]

private theorem splitBasisVector_fin10Equiv (i : SplitCarrier) :
    kreinVec55 (fin10Equiv i) = splitBasisVector i := by
  rcases i with i | i
  · exact kreinVec55_inl i
  · exact kreinVec55_inr i

private theorem mat10ToMat55LieEquiv_entry (X : Matrix (Fin 10) (Fin 10) ℝ)
    (i j : SplitCarrier) :
    (mat10ToMat55LieEquiv X) i j = X (fin10Equiv i) (fin10Equiv j) := by
  simp [mat10ToMat55LieEquiv_apply, Matrix.reindex_apply]

private theorem oldBivector55_eq_reindexed_product_sum
    (X : Matrix (Fin 10) (Fin 10) ℝ) :
    InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.bivector55 X =
      (1 / 4 : ℝ) • ∑ i : SplitCarrier, ∑ j : SplitCarrier,
        ((mat10ToMat55LieEquiv X) i j * splitSign j) •
          (ι55 (splitBasisVector i) * ι55 (splitBasisVector j)) := by
  classical
  unfold InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.bivector55
  congr 1

private theorem splitMatrixToBivector_coe_formula (X : SplitMatrix) :
    (splitMatrixToBivector X : Cl55) =
      (1 / 2 : ℝ) • ∑ i : SplitCarrier, ∑ j : SplitCarrier,
        (X i j * splitSign j) •
          bivectorBasisElem Q55 (splitBasisVector i) (splitBasisVector j) := by
  classical
  simp only [splitMatrixToBivector, Submodule.coe_sum,
    Submodule.coe_smul_of_tower, splitBivectorBasis, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1; ring

/- The orthogonal split-coordinate bivector is twice the older spin-action
lift: the former uses the half-commutator bracket, while the latter uses the
raw Clifford commutator.  This factor makes their action conventions agree. -/
theorem splitMatrixToBivector_eq_two_smul_oldSpinLift
    {X : Matrix (Fin 10) (Fin 10) ℝ} (hX : X ∈ so55KreinLieSubalgebra) :
    (splitMatrixToBivector (mat10ToMat55LieEquiv X) : Cl55) =
      (2 : ℝ) •
        InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.bivector55 X := by
  let M := mat10ToMat55LieEquiv X
  have hMsplit : M ∈ so55SplitLie := mem_so55SplitLie_of_mem_krein hX
  have hM : M ∈ so55Mat55 := (mem_so55Mat55_iff M).2 hMsplit
  rw [splitMatrixToBivector_coe_formula, splitBivectorBasis_sum_eq_product_sum hM,
    oldBivector55_eq_reindexed_product_sum]
  change (1 / 2 : ℝ) •
      (∑ i : SplitCarrier, ∑ j : SplitCarrier,
        (M i j * splitSign j) •
          (ι55 (splitBasisVector i) * ι55 (splitBasisVector j))) =
    (2 : ℝ) • ((1 / 4 : ℝ) • ∑ i : SplitCarrier, ∑ j : SplitCarrier,
      (M i j * splitSign j) •
        (ι55 (splitBasisVector i) * ι55 (splitBasisVector j)))
  rw [smul_smul]
  congr 1
  norm_num

/-- On every orthogonal basis vector, the matrix-to-bivector lift induces the
same infinitesimal action as the original split-orthogonal matrix. -/
theorem splitMatrixToBivector_action_basis {X : SplitMatrix} (hX : X ∈ so55Mat55)
    (k : SplitCarrier) :
    bivectorLieVectorAction Q55 (splitMatrixToBivector X) (splitBasisVector k) =
      splitMatrixAction X (splitBasisVector k) := by
  have hcoeff (j : SplitCarrier) :
      ((1 / 2 : ℝ) * splitSign j * X k j * splitSign k) =
        -((1 / 2 : ℝ) * X j k) := by
    have h := splitMatrix_skew_entry hX j k
    have hmul : X j k + splitSign j * splitSign k * X k j = 0 := by
      calc X j k + splitSign j * splitSign k * X k j =
          splitSign j * (splitSign j * X j k + splitSign k * X k j) := by
            rw [mul_add, ← mul_assoc, splitSign_mul_self]
            ring
        _ = 0 := by rw [h]; simp
    have hsk : splitSign j * splitSign k * X k j = -X j k := by linarith
    calc
      (1 / 2 : ℝ) * splitSign j * X k j * splitSign k =
          (1 / 2 : ℝ) * (splitSign j * splitSign k * X k j) := by ring
      _ = (1 / 2 : ℝ) * (-X j k) := by rw [hsk]
      _ = -((1 / 2 : ℝ) * X j k) := by ring
  have hsum :
      (∑ j : SplitCarrier,
        ((1 / 2 : ℝ) * splitSign j * X k j * splitSign k) • splitBasisVector j) =
        -(∑ i : SplitCarrier, ((1 / 2 : ℝ) * X i k) • splitBasisVector i) := by
    simp_rw [hcoeff, neg_smul]
    rw [← Finset.sum_neg_distrib]
  rw [splitMatrixToBivector_action_basis_formula, splitMatrixAction_basis, hsum]
  simp only [sub_neg_eq_add]
  calc
    (∑ i : SplitCarrier, ((1 / 2 : ℝ) * X i k) • splitBasisVector i) +
        ∑ i : SplitCarrier, ((1 / 2 : ℝ) * X i k) • splitBasisVector i =
      ∑ i : SplitCarrier,
        (((1 / 2 : ℝ) * X i k) + ((1 / 2 : ℝ) * X i k)) • splitBasisVector i := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          rw [← add_smul]
    _ = ∑ i : SplitCarrier, X i k • splitBasisVector i := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      ring

/-- Every vector is reconstructed from the orthogonal split basis using the
coordinates used by the matrix carrier. -/
theorem splitBasisVector_decomposition (v : V55) :
    v = ∑ i : SplitCarrier, splitCoordinatesEquiv v i • splitBasisVector i := by
  apply splitCoordinatesEquiv.injective
  simp only [map_sum, map_smul, splitCoordinates_basis]
  ext i
  cases i with
  | inl i =>
      simp [splitCoordinatesEquiv, splitCoordinates, Fintype.sum_sum_type,
        Pi.single_apply]
  | inr i =>
      simp [splitCoordinatesEquiv, splitCoordinates, Fintype.sum_sum_type,
        Pi.single_apply]

/-- The matrix-to-bivector lift intertwines the infinitesimal actions on the
whole ten-dimensional vector carrier, for every matrix in `so(5,5)`. -/
theorem splitMatrixToBivector_action {X : SplitMatrix} (hX : X ∈ so55Mat55)
    (v : V55) :
    bivectorLieVectorAction Q55 (splitMatrixToBivector X) v = splitMatrixAction X v := by
  rw [splitBasisVector_decomposition v]
  simp only [map_sum, map_smul, splitMatrixToBivector_action_basis hX]

/-- Matrix entries of the transported action are recovered by applying it to a
single orthogonal basis vector and reading the corresponding coordinate. -/
@[simp] theorem splitMatrixAction_basis_coordinate (X : SplitMatrix)
    (i j : SplitCarrier) :
    splitCoordinatesEquiv (splitMatrixAction X (splitBasisVector j)) i = X i j := by
  rw [splitCoordinates_splitMatrixAction, splitCoordinates_basis]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm]

/-! The matrix-index equivalence used by the orthogonal Lie owner is the
standard sum-index equivalence used by the vector carrier. -/
private theorem fin10Equiv_eq_finSumFinEquiv (i : SplitCarrier) :
    fin10Equiv i = (@finSumFinEquiv 5 5) i := by
  cases i with
  | inl i => apply Fin.ext; simp [fin10Equiv]
  | inr i => apply Fin.ext; simp [fin10Equiv]

/-- The split-coordinate map and the repository's canonical ten-coordinate
map describe the same vector. -/
theorem splitCoordinatesEquiv_eq_v55EquivSplitVec :
    splitCoordinatesEquiv = v55EquivSplitVec := by
  ext v i
  cases i <;> rfl

@[simp] theorem splitCoordinatesEquiv_apply_fin10 (v : V55) (i : SplitCarrier) :
    splitCoordinatesEquiv v i = v55EquivFin10 v (fin10Equiv i) := by
  rw [fin10Equiv_eq_finSumFinEquiv, splitCoordinatesEquiv_eq_v55EquivSplitVec]
  exact (v55EquivFin10_apply v i).symm

/-- Reindexing a matrix and vector together transports their matrix-vector
product without changing the represented linear operator. -/
private theorem mat10ToMat55_mulVec (X : Matrix (Fin 10) (Fin 10) ℝ)
    (v : Fin 10 → ℝ) :
    (mat10ToMat55LieEquiv X) *ᵥ (fun i : SplitCarrier => v (fin10Equiv i)) =
      fun i : SplitCarrier => (X *ᵥ v) (fin10Equiv i) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, mat10ToMat55LieEquiv_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  exact fin10Equiv.sum_comp
    (fun j : Fin 10 => X (fin10Equiv i) j * v j)

/-- The orthogonal split-matrix action is exactly the canonical action on the
`Fin 10` carrier after applying `v55EquivFin10`. This is the action-level
soldering used by the Cayley--Hestenes owner. -/
theorem splitMatrixAction_eq_fin10 (X : Matrix (Fin 10) (Fin 10) ℝ) (v : V55) :
    v55EquivFin10 (splitMatrixAction (mat10ToMat55LieEquiv X) v) =
      X *ᵥ v55EquivFin10 v := by
  ext k
  let i : SplitCarrier := fin10Equiv.symm k
  have hi : fin10Equiv i = k := fin10Equiv.apply_symm_apply k
  rw [← hi, ← splitCoordinatesEquiv_apply_fin10, splitCoordinates_splitMatrixAction]
  have hv : splitCoordinatesEquiv v = fun j : SplitCarrier =>
      v55EquivFin10 v (fin10Equiv j) := by
    funext j
    exact splitCoordinatesEquiv_apply_fin10 v j
  rw [hv]
  exact congrFun (mat10ToMat55_mulVec X (v55EquivFin10 v)) i

/-! The map is defined on all matrices; the metric-skew hypothesis enters only
when we identify it with the canonical inverse and obtain bracket preservation. -/

/-- On the orthogonal Lie algebra, the coefficient map preserves brackets.  The
proof factors through the repository's established Lie equivalence, so this is
a convention comparison rather than a second construction of `spin(5,5) ≃
so(5,5)`. -/
theorem splitMatrixToBivector_preserves_lie (X Y : so55Mat55) :
    splitMatrixToBivector ((⁅X, Y⁆ : so55Mat55).1) =
      ⁅splitMatrixToBivector X.1, splitMatrixToBivector Y.1⁆ := by
  calc
    splitMatrixToBivector ((⁅X, Y⁆ : so55Mat55).1) =
        splitMatrixToBivectorEquiv ⁅X, Y⁆ :=
      splitMatrixToBivector_eq_equiv ⁅X, Y⁆
    _ = ⁅splitMatrixToBivectorEquiv X, splitMatrixToBivectorEquiv Y⁆ :=
      splitMatrixToBivectorEquiv.map_lie X Y
    _ = ⁅splitMatrixToBivector X.1, splitMatrixToBivector Y.1⁆ := by
      rw [← splitMatrixToBivector_eq_equiv X,
        ← splitMatrixToBivector_eq_equiv Y]

/-- Every Clifford bivector in the ten-dimensional `Q55` carrier is the image
of a unique split-orthogonal matrix. -/
theorem splitMatrixToBivector_surjective (B : Bivector55) :
    ∃ X : SplitMatrix, ∃ hX : X ∈ so55Mat55, splitMatrixToBivector X = B := by
  let X : so55Mat55 := spinLieEquivSo B
  refine ⟨X.1, X.2, ?_⟩
  rw [splitMatrixToBivector_eq_canonical_inverse (X := X.1) X.2]
  exact spinLieEquivSo.symm_apply_apply B

/-- The coefficient map is injective on `so(5,5)`, by the already-proved
injectivity of the inverse canonical Lie equivalence. -/
theorem splitMatrixToBivector_injective_on_so55
    {X Y : SplitMatrix} (hX : X ∈ so55Mat55) (hY : Y ∈ so55Mat55)
    (h : splitMatrixToBivector X = splitMatrixToBivector Y) : X = Y := by
  have hcanonical : splitMatrixToBivectorEquiv ⟨X, hX⟩ =
      splitMatrixToBivectorEquiv ⟨Y, hY⟩ := by
    rw [← splitMatrixToBivector_eq_equiv ⟨X, hX⟩,
      ← splitMatrixToBivector_eq_equiv ⟨Y, hY⟩]
    exact h
  have hsubtype : (⟨X, hX⟩ : so55Mat55) = ⟨Y, hY⟩ :=
    splitMatrixToBivectorEquiv.injective hcanonical
  exact congrArg Subtype.val hsubtype

end InfoGeometry.Orthogonal.O55CliffordBivectorMatrixSoldering

end noncomputable section

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.OpCDCayleyDicksonCocycle
import InfoGeometry.OperatorAlgebra.SL2CTwinWeylZornAction
import InfoGeometry.Clifford.SplitAtomDoubling.Basic
import InfoGeometry.Algebra.Z2GradedKoszulTensor
import InfoGeometry.Clifford.Cl11GradedTensorUntwist
import InfoGeometry.Clifford.Cl11GradedAdjoint
import InfoGeometry.Canonical.SplitCayleyDicksonEquiv
import Mathlib.LinearAlgebra.Matrix.Adjugate

set_option autoImplicit false

/-!
# Chiral Krein-Cayley-Dickson Bridge, `SL(2,ℂ)_L × SL(2,ℂ)_R`, and Koszul Obstruction

This module formalizes Nodes 0, 1, 3a, 3b, 3c, and F4 of the chiral Krein–Cayley–Dickson
bridge:
1. **Nodes 0 & 1 (`Block2` Peirce Anatomy & `ZornBlock` Bridge)**:
   - Orthogonal Peirce projections `projPlus`, `projMinus`, and `sheetSwap` on
     `SplitAtomDoubling.Block2 A`, with completeness `proj_complete` and
     `peirce_fourfold_decomp`.
   - Exact ring-equivalence bridge to `ZornBlock A` via
     `OperatorZornMatrix.ringEquivMatrix` (`ePlus`, `eMinus`, `grading`, `sheetExchange`,
     `four_corner_decomposition`).
2. **Node 3a (Krein Metric & Koszul-Star Equivalence at `Ω = -1`)**:
   - `kreinMetric`, `kreinMetricInv`, and `kreinAdj` on `Block2 A`.
   - Explicit formula `kreinAdj_neg_one` matching `Z2GradedKoszulTensor.matrixSuperGrading`
     (`+star` on `evenBlock`, `-star` on `oddBlock`) and `Cl11GradedTensorUntwist.gradedInsert`
     / `Cl11GradedAdjoint.tensorAdjoint`.
3. **Node 3b (Chiral Block Action, Sharp `U(A) × U(A, Ω)`, & `SL2CTwinWeylZornAction`)**:
   - `chiralDiag`, `chiralBlockAct`, `IsUnitaryUnit`, `IsKreinUnit`,
     `chiralDiag_isKreinIsometry_iff`, `chiralBlockAct_kreinAdj`, `sheetSwap_chiralBlockAct`.
   - Exact bridge from `SL2CTwinWeylZornAction.act` via `sl2cToUnit : SL2C →* Mat2Cˣ`,
     showing agreement with `chiralBlockAct` on `SU(2)_L × SU(2)_R`, sheet-exchange duality,
     and explicit multiplicativity failure `sl2c_boost_not_multiplicative` for non-unitary
     Lorentz boosts.
4. **Node 3c (Chiral Action on `OpCD A Ω`, Sharp Boundaries, & `AlbertStep` Bridge)**:
   - `rawChiralCD`, sharp unitarity/Krein criteria `rawChiralCD_ell_sq_iff_unitary` and
     `rawChiralCD_ell_sq_iff_krein`, `chiralCDAct : OpCD A Ω ≃⋆+* OpCD A Ω`,
     `leftCol_chiralBlockAct`, and bridges to `AlbertStep.mul` / `AlbertStep.mulKrein`.
5. **F4 (Associator Obstruction & Koszul-vs-Cayley–Dickson Phase Transition)**:
   - `psiOmega`, defect formula `psiOmega_mul_defect`, `OpCD.aporiaAssoc_comm`,
     `OpCD.no_associative_embedding_of_noncomm`, commutative collapse
     `cdToBlockRingHom` with `Matrix.adjugate` / `SplitCayleyDicksonEquiv` bridge,
     and associative noncommutative contrast `KoszulDouble A θ Ω` instantiating
     `Cl11GradedTensorUntwist.gradedInsert`.
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.ChiralKreinCayleyDicksonBridge

open scoped Matrix
open InfoGeometry.Clifford.SplitAtomDoubling
open InfoGeometry.OperatorAlgebra.AssociativeOperatorZornCartanPeirce
open InfoGeometry.Physics.OperatorZornMatrix
open InfoGeometry.Canonical.OpCDCayleyDicksonCocycle
open InfoGeometry.Algebra.SupermatrixKoszul
open InfoGeometry.Algebra.Z2GradedKoszulTensor
open InfoGeometry.Clifford.Cl11GradedTensorUntwist
open InfoGeometry.Canonical.SplitCayleyDicksonEquiv

/-! ## T16 Non-Commutativity Witnesses (`Mat2C` & `Mat2R`) -/

/-- Closed T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ` (`Mat2C`). -/
theorem mat2C_noncomm_witness :
    (InfoGeometry.Algebra.FiniteSpin.J_plus : SL2CTwinWeylZornAction.Mat2C) *
        InfoGeometry.Algebra.FiniteSpin.J_minus ≠
      InfoGeometry.Algebra.FiniteSpin.J_minus *
        InfoGeometry.Algebra.FiniteSpin.J_plus :=
  InfoGeometry.Canonical.OpCDCayleyDicksonCocycle.mat2C_noncomm_witness

theorem mat2C_noncomm_exists :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  ⟨InfoGeometry.Algebra.FiniteSpin.J_plus, InfoGeometry.Algebra.FiniteSpin.J_minus,
    mat2C_noncomm_witness⟩

/-- Closed T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2R_noncomm_witness :
    sympJ * basisJMat ≠ basisJMat * sympJ :=
  splitQuaternionToMatrix_noncomm

theorem mat2R_noncomm_exists :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨sympJ, basisJMat, mat2R_noncomm_witness⟩

/-! ## Nodes 0 & 1: `Block2` Peirce Anatomy & `ZornBlock` Bridge -/

section PeirceAndZornBridge

variable {A : Type*}

/-- Positive Peirce projection `diag(1, 0)` on `Block2 A`. -/
def projPlus [Zero A] [One A] : Block2 A := !![1, 0; 0, 0]

/-- Negative Peirce projection `diag(0, 1)` on `Block2 A`. -/
def projMinus [Zero A] [One A] : Block2 A := !![0, 0; 0, 1]

/-- Sheet-exchange involution `!![0, 1; 1, 0]` on `Block2 A`. -/
def sheetSwap [Zero A] [One A] : Block2 A := !![0, 1; 1, 0]

@[simp] theorem sheetSwap_eq_positive [Ring A] :
    (sheetSwap : Block2 A) = positive := rfl

@[simp] theorem proj_complete [Ring A] : (projPlus : Block2 A) + projMinus = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projPlus, projMinus]

@[simp] theorem projPlus_sq [Ring A] : (projPlus : Block2 A) * projPlus = projPlus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projPlus, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem projMinus_sq [Ring A] : (projMinus : Block2 A) * projMinus = projMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projMinus, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem projPlus_mul_projMinus [Ring A] :
    (projPlus : Block2 A) * projMinus = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projPlus, projMinus, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem projMinus_mul_projPlus [Ring A] :
    (projMinus : Block2 A) * projPlus = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projPlus, projMinus, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem sheetSwap_sq [Ring A] : (sheetSwap : Block2 A) * sheetSwap = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sheetSwap, Matrix.mul_apply, Fin.sum_univ_two]

/-- Fourfold Peirce corner decomposition on `Block2 A`. -/
theorem peirce_fourfold_decomp [Ring A] (M : Block2 A) :
    M = projPlus * M * projPlus + projPlus * M * projMinus +
        projMinus * M * projPlus + projMinus * M * projMinus := by
  calc
    M = 1 * M * 1 := by simp
    _ = (projPlus + projMinus) * M * (projPlus + projMinus) := by
      rw [← proj_complete]
    _ = projPlus * M * projPlus + projPlus * M * projMinus +
        projMinus * M * projPlus + projMinus * M * projMinus := by noncomm_ring

variable [Ring A] [StarRing A]

@[simp] theorem ringEquivMatrix_ePlus :
    ringEquivMatrix (ePlus : ZornBlock A) = projPlus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ePlus, toMatrix, projPlus]

@[simp] theorem ringEquivMatrix_eMinus :
    ringEquivMatrix (eMinus : ZornBlock A) = projMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eMinus, toMatrix, projMinus]

@[simp] theorem ringEquivMatrix_grading :
    ringEquivMatrix (AssociativeOperatorZornCartanPeirce.grading : ZornBlock A) =
      !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [AssociativeOperatorZornCartanPeirce.grading, toMatrix]

theorem ringEquivMatrix_grading_eq_twisted :
    ringEquivMatrix (AssociativeOperatorZornCartanPeirce.grading : ZornBlock A) =
      twisted (1 : A) := by
  rw [ringEquivMatrix_grading]
  rfl

@[simp] theorem ringEquivMatrix_sheetExchange :
    ringEquivMatrix (sheetExchange : ZornBlock A) = sheetSwap := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sheetExchange, toMatrix, sheetSwap]

theorem ringEquivMatrix_sheetExchange_eq_positive :
    ringEquivMatrix (sheetExchange : ZornBlock A) = positive := by
  rw [ringEquivMatrix_sheetExchange, sheetSwap_eq_positive]

theorem ringEquivMatrix_four_corner (X : ZornBlock A) :
    ringEquivMatrix (cornerPP X) = projPlus * toMatrix X * projPlus ∧
    ringEquivMatrix (cornerPM X) = projPlus * toMatrix X * projMinus ∧
    ringEquivMatrix (cornerMP X) = projMinus * toMatrix X * projPlus ∧
    ringEquivMatrix (cornerMM X) = projMinus * toMatrix X * projMinus := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      ringEquivMatrix (cornerPP X) = ringEquivMatrix (ePlus * X * ePlus) := rfl
      _ = ringEquivMatrix ePlus * ringEquivMatrix X * ringEquivMatrix ePlus := by rw [map_mul, map_mul]
      _ = projPlus * toMatrix X * projPlus := by rw [ringEquivMatrix_ePlus, ringEquivMatrix_apply]
  · calc
      ringEquivMatrix (cornerPM X) = ringEquivMatrix (ePlus * X * eMinus) := rfl
      _ = ringEquivMatrix ePlus * ringEquivMatrix X * ringEquivMatrix eMinus := by rw [map_mul, map_mul]
      _ = projPlus * toMatrix X * projMinus := by rw [ringEquivMatrix_ePlus, ringEquivMatrix_eMinus,
        ringEquivMatrix_apply]
  · calc
      ringEquivMatrix (cornerMP X) = ringEquivMatrix (eMinus * X * ePlus) := rfl
      _ = ringEquivMatrix eMinus * ringEquivMatrix X * ringEquivMatrix ePlus := by rw [map_mul, map_mul]
      _ = projMinus * toMatrix X * projPlus := by rw [ringEquivMatrix_eMinus, ringEquivMatrix_ePlus,
        ringEquivMatrix_apply]
  · calc
      ringEquivMatrix (cornerMM X) = ringEquivMatrix (eMinus * X * eMinus) := rfl
      _ = ringEquivMatrix eMinus * ringEquivMatrix X * ringEquivMatrix eMinus := by rw [map_mul, map_mul]
      _ = projMinus * toMatrix X * projMinus := by rw [ringEquivMatrix_eMinus, ringEquivMatrix_apply]

end PeirceAndZornBridge

/-! ## Node 3a: Krein Metric & Koszul-Star Equivalence at `Ω = -1` -/

section KreinMetricAndKoszulStar

/-- Krein fundamental symmetry matrix `diag(1, Ω)` on `Block2 A`. -/
def kreinMetric {A : Type*} [Zero A] [One A] (Ω : A) : Block2 A := !![1, 0; 0, Ω]

/-- Inverse Krein metric `diag(1, Ω⁻¹)` for a unit `Ω : Aˣ`. -/
def kreinMetricInv {A : Type*} [Monoid A] [Zero A] (Ω : Aˣ) : Block2 A :=
  !![1, 0; 0, (↑Ω⁻¹ : A)]

/-- Krein adjoint `M ↦ K_Ω⁻¹ * Mᴴ * K_Ω` on `Block2 A`. -/
def kreinAdj {A : Type*} [Ring A] [StarRing A] (Ω : Aˣ) (M : Block2 A) : Block2 A :=
  kreinMetricInv Ω * Mᴴ * kreinMetric (Ω : A)

@[simp] theorem kreinMetric_mul_kreinMetricInv {A : Type*} [Ring A] (Ω : Aˣ) :
    kreinMetric (Ω : A) * kreinMetricInv Ω = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kreinMetric, kreinMetricInv, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem kreinMetricInv_mul_kreinMetric {A : Type*} [Ring A] (Ω : Aˣ) :
    kreinMetricInv Ω * kreinMetric (Ω : A) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kreinMetric, kreinMetricInv, Matrix.mul_apply, Fin.sum_univ_two]

theorem kreinMetric_neg_one_eq_twisted {A : Type*} [Ring A] :
    kreinMetric (-1 : A) = twisted (1 : A) := rfl

theorem kreinMetric_neg_one_eq_ringEquivMatrix_grading {A : Type*} [Ring A] [StarRing A] :
    kreinMetric (-1 : A) =
      ringEquivMatrix (AssociativeOperatorZornCartanPeirce.grading : ZornBlock A) :=
  ringEquivMatrix_grading.symm

theorem kreinMetric_neg_one_eq_parityBlock {R : Type*} [Ring R] :
    kreinMetric (-1 : R) = parityBlock := rfl

/-- Explicit entrywise formula for `kreinAdj (-1 : Aˣ) M`:
diagonal entries receive `+star`, off-diagonal entries receive `-star`. -/
theorem kreinAdj_neg_one {A : Type*} [Ring A] [StarRing A] (M : Block2 A) :
    kreinAdj (-1 : Aˣ) M =
      !![star (M 0 0), -star (M 1 0); -star (M 0 1), star (M 1 1)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kreinAdj, kreinMetric, kreinMetricInv, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.vecMul_apply_eq_sum]

theorem kreinAdj_one {A : Type*} [Ring A] [StarRing A] (Ω : Aˣ) :
    kreinAdj Ω (1 : Block2 A) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kreinAdj, kreinMetric, kreinMetricInv, Matrix.mul_apply, Fin.sum_univ_two]

theorem kreinAdj_add {A : Type*} [Ring A] [StarRing A] (Ω : Aˣ) (M N : Block2 A) :
    kreinAdj Ω (M + N) = kreinAdj Ω M + kreinAdj Ω N := by
  simp [kreinAdj, Matrix.conjTranspose_add, mul_add, add_mul]

theorem kreinAdj_mul {A : Type*} [Ring A] [StarRing A] (Ω : Aˣ) (M N : Block2 A) :
    kreinAdj Ω (M * N) = kreinAdj Ω N * kreinAdj Ω M := by
  dsimp [kreinAdj]
  rw [Matrix.conjTranspose_mul]
  calc
    kreinMetricInv Ω * (Nᴴ * Mᴴ) * kreinMetric (Ω : A)
      = kreinMetricInv Ω * Nᴴ * 1 * Mᴴ * kreinMetric (Ω : A) := by noncomm_ring
    _ = kreinMetricInv Ω * Nᴴ * (kreinMetric (Ω : A) * kreinMetricInv Ω) * Mᴴ *
        kreinMetric (Ω : A) := by
        rw [kreinMetric_mul_kreinMetricInv]
    _ = (kreinMetricInv Ω * Nᴴ * kreinMetric (Ω : A)) *
          (kreinMetricInv Ω * Mᴴ * kreinMetric (Ω : A)) := by noncomm_ring

theorem kreinAdj_involutive {A : Type*} [Ring A] [StarRing A] {Ω : Aˣ}
    (hΩ : IsSelfAdjoint (Ω : A)) (M : Block2 A) :
    kreinAdj Ω (kreinAdj Ω M) = M := by
  have hΩ_star : star (Ω : A) = (Ω : A) := hΩ
  have hΩinv_star : star (↑Ω⁻¹ : A) = (↑Ω⁻¹ : A) := by
    calc
      star (↑Ω⁻¹ : A)
        = star (↑Ω⁻¹ : A) * ((Ω : A) * (↑Ω⁻¹ : A)) := by simp
      _ = (star (↑Ω⁻¹ : A) * star (Ω : A)) * (↑Ω⁻¹ : A) := by
          rw [hΩ_star, mul_assoc]
      _ = star ((Ω : A) * (↑Ω⁻¹ : A)) * (↑Ω⁻¹ : A) := by rw [← star_mul]
      _ = (↑Ω⁻¹ : A) := by simp
  have hK : (kreinMetric (Ω : A))ᴴ = kreinMetric (Ω : A) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kreinMetric, Matrix.conjTranspose_apply, hΩ_star]
  have hKinv : (kreinMetricInv Ω)ᴴ = kreinMetricInv Ω := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [kreinMetricInv, Matrix.conjTranspose_apply, hΩinv_star]
  dsimp [kreinAdj]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hK, hKinv]
  calc
    kreinMetricInv Ω * (kreinMetric (Ω : A) * (M * kreinMetricInv Ω)) * kreinMetric (Ω : A)
      = (kreinMetricInv Ω * kreinMetric (Ω : A)) * M *
          (kreinMetricInv Ω * kreinMetric (Ω : A)) := by noncomm_ring
    _ = M := by rw [kreinMetricInv_mul_kreinMetric, one_mul, mul_one]

/-- Under `Z2GradedKoszulTensor.matrixSuperGrading`, `kreinAdj (-1)` acts as `+Mᴴ`
on the even diagonal block and `-Mᴴ` on the odd off-diagonal block, matching the
Koszul-signed star sign `(-1)^(|a||b|)`. -/
theorem kreinAdj_neg_one_evenBlock {R : Type*} [CommRing R] [StarRing R] (a d : R) :
    evenBlock a d ∈ matrixSuperGrading R 0 ∧
      kreinAdj (-1 : Rˣ) (evenBlock a d) = evenBlock (star a) (star d) ∧
      kreinAdj (-1 : Rˣ) (evenBlock a d) = (evenBlock a d)ᴴ := by
  refine ⟨evenBlock_mem_matrixSuperGrading_even a d, ?_, ?_⟩
  · rw [kreinAdj_neg_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [evenBlock]
  · rw [kreinAdj_neg_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [evenBlock, Matrix.conjTranspose_apply]

theorem kreinAdj_neg_one_oddBlock {R : Type*} [CommRing R] [StarRing R] (b c : R) :
    oddBlock b c ∈ matrixSuperGrading R 1 ∧
      kreinAdj (-1 : Rˣ) (oddBlock b c) = -oddBlock (star c) (star b) ∧
      kreinAdj (-1 : Rˣ) (oddBlock b c) = -(oddBlock b c)ᴴ := by
  refine ⟨oddBlock_mem_matrixSuperGrading_odd b c, ?_, ?_⟩
  · rw [kreinAdj_neg_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [oddBlock]
  · rw [kreinAdj_neg_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [oddBlock, Matrix.conjTranspose_apply]

theorem kreinAdj_neg_one_of_mem_even {R : Type*} [CommRing R] [StarRing R]
    {M : Block2 R} (hM : M ∈ matrixSuperGrading R 0) :
    kreinAdj (-1 : Rˣ) M = Mᴴ := by
  have hp : parityBlock * M * parityBlock = M := hM
  have hparH : (parityBlock : Block2 R)ᴴ = parityBlock := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [parityBlock, Matrix.conjTranspose_apply]
  have h1 : parityBlock * Mᴴ * parityBlock = Mᴴ := by
    have h := congrArg Matrix.conjTranspose hp
    simpa [Matrix.conjTranspose_mul, hparH, mul_assoc] using h
  have hKinv : kreinMetricInv (-1 : Rˣ) = parityBlock := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kreinMetricInv, parityBlock]
  change kreinMetricInv (-1 : Rˣ) * Mᴴ * kreinMetric (-1 : R) = Mᴴ
  rw [hKinv, kreinMetric_neg_one_eq_parityBlock]
  exact h1

theorem kreinAdj_neg_one_of_mem_odd {R : Type*} [CommRing R] [StarRing R]
    {M : Block2 R} (hM : M ∈ matrixSuperGrading R 1) :
    kreinAdj (-1 : Rˣ) M = -Mᴴ := by
  have hp : parityBlock * M * parityBlock = -M := hM
  have hparH : (parityBlock : Block2 R)ᴴ = parityBlock := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [parityBlock, Matrix.conjTranspose_apply]
  have h1 : parityBlock * Mᴴ * parityBlock = -Mᴴ := by
    have h := congrArg Matrix.conjTranspose hp
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, hparH, mul_assoc] using h
  have hKinv : kreinMetricInv (-1 : Rˣ) = parityBlock := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kreinMetricInv, parityBlock]
  change kreinMetricInv (-1 : Rˣ) * Mᴴ * kreinMetric (-1 : R) = -Mᴴ
  rw [hKinv, kreinMetric_neg_one_eq_parityBlock]
  exact h1

/-- Bridge to `Cl11GradedTensorUntwist.gradedInsert`: the diagonal embedding
`a ↦ !![a, 0; 0, involute a]` lies strictly in the even Peirce subspace and
intertwines Clifford conjugation `star` with `kreinAdj (-1)`. -/
theorem gradedInsert_mem_even_peirce {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) (a : CliffordAlgebra Q) :
    projPlus * gradedInsert Q a * projPlus + projMinus * gradedInsert Q a * projMinus =
      gradedInsert Q a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gradedInsert, projPlus, projMinus]

theorem kreinAdj_neg_one_gradedInsert {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) (a : CliffordAlgebra Q) :
    kreinAdj (-1 : (CliffordAlgebra Q)ˣ) (gradedInsert Q a) =
      gradedInsert Q (star a) := by
  have hcomm : CliffordAlgebra.involute (star a) = star (CliffordAlgebra.involute a) := by
    induction a using CliffordAlgebra.induction with
    | algebraMap r => simp
    | ι v => simp
    | mul x y hx hy => simp [map_mul, star_mul, hx, hy]
    | add x y hx hy => simp [map_add, star_add, hx, hy]
  rw [kreinAdj_neg_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gradedInsert, hcomm]

/-- Compatibility with `Z2GradedKoszulTensor.koszulStar_tmul_homogeneous` and
`Cl11GradedAdjoint.cl11_tensorAdjoint_eq_koszulStar` on `Cl11TransposeStar.grading ᵍ⊗[ℝ] 𝒜`:
fixing the odd Clifford sector `i = 1`, the Koszul sign `(-1)^(1 * j)` is `+1` on
even coefficients (`j = 0`) and `-1` on odd coefficients (`j = 1`), matching `kreinAdj (-1)`
on `evenBlock` and `oddBlock`. -/
theorem kreinAdj_neg_one_matches_koszul_sign {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A]
    [StarModule ℝ A] (𝒜 : ZMod 2 → Submodule ℝ A) [GradedAlgebra 𝒜]
    (θ : A ≃ₐ[ℝ] A) (hEven : ∀ {a : A}, a ∈ 𝒜 0 → θ a = a)
    (hOdd : ∀ {a : A}, a ∈ 𝒜 1 → θ a = -a) (hStar : ∀ a : A, θ (star a) = star (θ a))
    (x : Cl11TransposeStar.grading (1 : ZMod 2)) {j : ZMod 2} (a : 𝒜 j) :
    cl11TransposeTensorEquiv 𝒜 (star ((x : Cl11TransposeStar) ᵍ⊗ₜ[ℝ] (a : A))) =
      InfoGeometry.Clifford.Cl11GradedAdjoint.tensorAdjoint 𝒜 θ hEven hOdd
        (cl11TransposeTensorEquiv 𝒜 ((x : Cl11TransposeStar) ᵍ⊗ₜ[ℝ] (a : A))) ∧
      star (show GradedTensorProduct ℝ Cl11TransposeStar.grading 𝒜 from
          (x : Cl11TransposeStar) ᵍ⊗ₜ[ℝ] (a : A)) =
        (-1 : ℤˣ) ^ ((1 : ZMod 2) * j) •
          (star (x : Cl11TransposeStar) ᵍ⊗ₜ[ℝ] star (a : A)) := by
  refine ⟨cl11_tensorAdjoint_eq_koszulStar 𝒜 θ hEven hOdd hStar
      ((x : Cl11TransposeStar) ᵍ⊗ₜ[ℝ] (a : A)),
    koszulStar_coe_tmul_coe (R := ℝ) (A := Cl11TransposeStar) (B := A)
      (𝒜 := Cl11TransposeStar.grading) (ℬ := 𝒜) x a⟩

end KreinMetricAndKoszulStar

/-! ## Node 3b: Chiral Block Action, Sharp `U(A) × U(A, Ω)`, & `SL2CTwinWeylZornAction` Bridge -/

section ChiralBlockActionAndSL2C

/-- Chiral diagonal operator `diag(g, h)` on `Block2 A`. -/
def chiralDiag {A : Type*} [Zero A] (g h : A) : Block2 A := !![g, 0; 0, h]

/-- Chiral block conjugation action `(g, h) · M = diag(g, h) * M * diag(g⁻¹, h⁻¹)`. -/
def chiralBlockAct {A : Type*} [Ring A] (g h : Aˣ) (M : Block2 A) : Block2 A :=
  chiralDiag (g : A) (h : A) * M * chiralDiag (↑g⁻¹ : A) (↑h⁻¹ : A)

/-- Unitary unit condition `g* * g = 1` in a `*`-monoid. -/
def IsUnitaryUnit {A : Type*} [Monoid A] [Star A] (g : Aˣ) : Prop :=
  star (g : A) * (g : A) = 1

/-- Krein-isometry unit condition `h* * Ω * h = Ω`. -/
def IsKreinUnit {A : Type*} [Monoid A] [Star A] (Ω : A) (h : Aˣ) : Prop :=
  star (h : A) * Ω * (h : A) = Ω

theorem IsUnitaryUnit.star_eq_inv {A : Type*} [Monoid A] [Star A] {g : Aˣ}
    (hg : IsUnitaryUnit g) : star (g : A) = (↑g⁻¹ : A) := by
  calc
    star (g : A) = star (g : A) * ((g : A) * (↑g⁻¹ : A)) := by simp
    _ = (star (g : A) * (g : A)) * (↑g⁻¹ : A) := by rw [mul_assoc]
    _ = (↑g⁻¹ : A) := by rw [hg, one_mul]

theorem IsUnitaryUnit.mul_star {A : Type*} [Monoid A] [Star A] {g : Aˣ}
    (hg : IsUnitaryUnit g) : (g : A) * star (g : A) = 1 := by
  rw [hg.star_eq_inv]
  exact g.mul_inv

theorem IsUnitaryUnit.star_inv_eq {A : Type*} [Monoid A] [InvolutiveStar A] {g : Aˣ}
    (hg : IsUnitaryUnit g) : star (↑g⁻¹ : A) = (g : A) := by
  rw [← hg.star_eq_inv, star_star]

theorem IsUnitaryUnit.inv_isUnitaryUnit {A : Type*} [Monoid A] [InvolutiveStar A] {g : Aˣ}
    (hg : IsUnitaryUnit g) : IsUnitaryUnit g⁻¹ := by
  change star (↑g⁻¹ : A) * (↑g⁻¹ : A) = 1
  rw [hg.star_inv_eq]
  exact g.mul_inv

theorem IsUnitaryUnit.mul_isUnitaryUnit {A : Type*} [Monoid A] [StarMul A] {g₁ g₂ : Aˣ}
    (hg₁ : IsUnitaryUnit g₁) (hg₂ : IsUnitaryUnit g₂) : IsUnitaryUnit (g₁ * g₂) := by
  change star ((g₁ : A) * (g₂ : A)) * ((g₁ : A) * (g₂ : A)) = 1
  rw [star_mul]
  calc
    star (g₂ : A) * star (g₁ : A) * ((g₁ : A) * (g₂ : A))
      = star (g₂ : A) * (star (g₁ : A) * (g₁ : A)) * (g₂ : A) := by
          simp only [mul_assoc]
    _ = star (g₂ : A) * (g₂ : A) := by rw [hg₁, mul_one]
    _ = 1 := hg₂

theorem IsKreinUnit.inv_isKreinUnit {A : Type*} [Ring A] [StarRing A] {Ω : A} {h : Aˣ}
    (hh : IsKreinUnit Ω h) : IsKreinUnit Ω h⁻¹ := by
  change star (↑h⁻¹ : A) * Ω * (↑h⁻¹ : A) = Ω
  calc
    star (↑h⁻¹ : A) * Ω * (↑h⁻¹ : A)
      = star (↑h⁻¹ : A) * (star (h : A) * Ω * (h : A)) * (↑h⁻¹ : A) := by rw [hh]
    _ = (star (↑h⁻¹ : A) * star (h : A)) * Ω * ((h : A) * (↑h⁻¹ : A)) := by
          simp only [mul_assoc]
    _ = star ((h : A) * (↑h⁻¹ : A)) * Ω * ((h : A) * (↑h⁻¹ : A)) := by rw [← star_mul]
    _ = Ω := by simp

theorem IsKreinUnit.mul_isKreinUnit {A : Type*} [Ring A] [StarRing A] {Ω : A} {h₁ h₂ : Aˣ}
    (hh₁ : IsKreinUnit Ω h₁) (hh₂ : IsKreinUnit Ω h₂) : IsKreinUnit Ω (h₁ * h₂) := by
  change star ((h₁ : A) * (h₂ : A)) * Ω * ((h₁ : A) * (h₂ : A)) = Ω
  rw [star_mul]
  calc
    star (h₂ : A) * star (h₁ : A) * Ω * ((h₁ : A) * (h₂ : A))
      = star (h₂ : A) * (star (h₁ : A) * Ω * (h₁ : A)) * (h₂ : A) := by
          simp only [mul_assoc]
    _ = star (h₂ : A) * Ω * (h₂ : A) := by rw [hh₁]
    _ = Ω := hh₂

theorem IsUnitaryUnit.isKreinUnit_one {A : Type*} [Ring A] [StarRing A] {h : Aˣ}
    (hh : IsUnitaryUnit h) : IsKreinUnit (1 : A) h := by
  simpa [IsKreinUnit, IsUnitaryUnit] using hh

theorem IsUnitaryUnit.isKreinUnit_neg_one {A : Type*} [Ring A] [StarRing A] {h : Aˣ}
    (hh : IsUnitaryUnit h) : IsKreinUnit (-1 : A) h := by
  change star (h : A) * (-1 : A) * (h : A) = -1
  calc
    star (h : A) * (-1 : A) * (h : A) = -(star (h : A) * (h : A)) := by noncomm_ring
    _ = -1 := by rw [hh]

@[simp] theorem chiralDiag_mul {A : Type*} [Ring A] (g₁ h₁ g₂ h₂ : A) :
    chiralDiag g₁ h₁ * chiralDiag g₂ h₂ = chiralDiag (g₁ * g₂) (h₁ * h₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chiralDiag, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem chiralDiag_one {A : Type*} [Ring A] :
    chiralDiag (1 : A) (1 : A) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chiralDiag]

@[simp] theorem chiralDiag_inv_mul {A : Type*} [Ring A] (g h : Aˣ) :
    chiralDiag (↑g⁻¹ : A) (↑h⁻¹ : A) * chiralDiag (g : A) (h : A) = 1 := by
  rw [chiralDiag_mul]
  simp

@[simp] theorem chiralDiag_mul_inv {A : Type*} [Ring A] (g h : Aˣ) :
    chiralDiag (g : A) (h : A) * chiralDiag (↑g⁻¹ : A) (↑h⁻¹ : A) = 1 := by
  rw [chiralDiag_mul]
  simp

theorem chiralBlockAct_one {A : Type*} [Ring A] (M : Block2 A) :
    chiralBlockAct (1 : Aˣ) (1 : Aˣ) M = M := by
  simp [chiralBlockAct]

theorem chiralBlockAct_mul {A : Type*} [Ring A] (g₁ h₁ g₂ h₂ : Aˣ) (M : Block2 A) :
    chiralBlockAct (g₁ * g₂) (h₁ * h₂) M = chiralBlockAct g₁ h₁ (chiralBlockAct g₂ h₂ M) := by
  simp only [chiralBlockAct, Units.val_mul, mul_inv_rev]
  calc
    chiralDiag ((g₁ : A) * (g₂ : A)) ((h₁ : A) * (h₂ : A)) * M *
        chiralDiag ((↑g₂⁻¹ : A) * (↑g₁⁻¹ : A)) ((↑h₂⁻¹ : A) * (↑h₁⁻¹ : A))
      = (chiralDiag (g₁ : A) (h₁ : A) * chiralDiag (g₂ : A) (h₂ : A)) * M *
          (chiralDiag (↑g₂⁻¹ : A) (↑h₂⁻¹ : A) * chiralDiag (↑g₁⁻¹ : A) (↑h₁⁻¹ : A)) := by
          rw [chiralDiag_mul, chiralDiag_mul]
    _ = chiralDiag (g₁ : A) (h₁ : A) *
          (chiralDiag (g₂ : A) (h₂ : A) * M * chiralDiag (↑g₂⁻¹ : A) (↑h₂⁻¹ : A)) *
          chiralDiag (↑g₁⁻¹ : A) (↑h₁⁻¹ : A) := by
          noncomm_ring

theorem chiralBlockAct_ringMul {A : Type*} [Ring A] (g h : Aˣ) (M N : Block2 A) :
    chiralBlockAct g h (M * N) = chiralBlockAct g h M * chiralBlockAct g h N := by
  dsimp [chiralBlockAct]
  calc
    chiralDiag (g : A) (h : A) * (M * N) * chiralDiag (↑g⁻¹ : A) (↑h⁻¹ : A)
      = chiralDiag (g : A) (h : A) * M * 1 * N * chiralDiag (↑g⁻¹ : A) (↑h⁻¹ : A) := by
          noncomm_ring
    _ = chiralDiag (g : A) (h : A) * M *
          (chiralDiag (↑g⁻¹ : A) (↑h⁻¹ : A) * chiralDiag (g : A) (h : A)) *
          N * chiralDiag (↑g⁻¹ : A) (↑h⁻¹ : A) := by
          rw [chiralDiag_inv_mul]
    _ = (chiralDiag (g : A) (h : A) * M * chiralDiag (↑g⁻¹ : A) (↑h⁻¹ : A)) *
          (chiralDiag (g : A) (h : A) * N * chiralDiag (↑g⁻¹ : A) (↑h⁻¹ : A)) := by
          noncomm_ring

/-- **Sharp Krein Isometry Characterization**:
`diag(g, h)ᴴ * K_Ω * diag(g, h) = K_Ω` if and only if `g ∈ U(A)` and `h ∈ U(A, Ω)`. -/
theorem chiralDiag_isKreinIsometry_iff {A : Type*} [Ring A] [StarRing A]
    (Ω : A) (g h : Aˣ) :
    (chiralDiag (g : A) (h : A))ᴴ * kreinMetric Ω * chiralDiag (g : A) (h : A) =
        kreinMetric Ω ↔
      IsUnitaryUnit g ∧ IsKreinUnit Ω h := by
  constructor
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    have h11 := congrFun (congrFun heq 1) 1
    simp only [chiralDiag, kreinMetric, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply] at h00 h11
    refine ⟨?_, ?_⟩
    · simpa [IsUnitaryUnit] using h00
    · simpa [IsKreinUnit] using h11
  · rintro ⟨hg, hh⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [chiralDiag, kreinMetric, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, show star (g : A) * (g : A) = 1 from hg,
        show star (h : A) * Ω * (h : A) = Ω from hh]

/-- **Sharp Krein Adjoint Equivariance**: for `(g, h) ∈ U(A) × U(A, Ω)`,
`chiralBlockAct g h` commutes with `kreinAdj Ω`. -/
theorem chiralBlockAct_kreinAdj {A : Type*} [Ring A] [StarRing A] {Ω : Aˣ}
    {g h : Aˣ} (hg : IsUnitaryUnit g) (hh : IsKreinUnit (Ω : A) h) (M : Block2 A) :
    chiralBlockAct g h (kreinAdj Ω M) = kreinAdj Ω (chiralBlockAct g h M) := by
  let D : Block2 A := chiralDiag (g : A) (h : A)
  let Dinv : Block2 A := chiralDiag (↑g⁻¹ : A) (↑h⁻¹ : A)
  let K : Block2 A := kreinMetric (Ω : A)
  let Kinv : Block2 A := kreinMetricInv Ω
  have hDDinv : D * Dinv = 1 := chiralDiag_mul_inv g h
  have hDinvD : Dinv * D = 1 := chiralDiag_inv_mul g h
  have hKKinv : K * Kinv = 1 := kreinMetric_mul_kreinMetricInv Ω
  have hKinvK : Kinv * K = 1 := kreinMetricInv_mul_kreinMetric Ω
  have hIso : Dᴴ * K * D = K :=
    (chiralDiag_isKreinIsometry_iff (Ω : A) g h).mpr ⟨hg, hh⟩
  have hDinvH : Dinvᴴ * Dᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hDDinv, Matrix.conjTranspose_one]
  have hLeft : Kinv * Dᴴ * K = Dinv := by
    calc
      Kinv * Dᴴ * K = Kinv * (Dᴴ * K * (D * Dinv)) := by
        rw [hDDinv, mul_one]; noncomm_ring
      _ = Kinv * (Dᴴ * K * D) * Dinv := by noncomm_ring
      _ = (Kinv * K) * Dinv := by rw [hIso]
      _ = Dinv := by rw [hKinvK, one_mul]
  have hRight : Kinv * Dinvᴴ * K = D := by
    have hKeq : Dinvᴴ * K * Dinv = K := by
      calc
        Dinvᴴ * K * Dinv = Dinvᴴ * (Dᴴ * K * D) * Dinv := by rw [hIso]
        _ = (Dinvᴴ * Dᴴ) * K * (D * Dinv) := by noncomm_ring
        _ = K := by rw [hDinvH, hDDinv, one_mul, mul_one]
    calc
      Kinv * Dinvᴴ * K = Kinv * (Dinvᴴ * K * (Dinv * D)) := by
        rw [hDinvD, mul_one]; noncomm_ring
      _ = Kinv * (Dinvᴴ * K * Dinv) * D := by noncomm_ring
      _ = (Kinv * K) * D := by rw [hKeq]
      _ = D := by rw [hKinvK, one_mul]
  change D * (Kinv * Mᴴ * K) * Dinv = Kinv * (D * M * Dinv)ᴴ * K
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc
    D * (Kinv * Mᴴ * K) * Dinv
      = (Kinv * Dinvᴴ * K) * (Kinv * Mᴴ * K) * (Kinv * Dᴴ * K) := by
          rw [hRight, hLeft]
    _ = Kinv * Dinvᴴ * (K * Kinv) * Mᴴ * (K * Kinv) * Dᴴ * K := by
          noncomm_ring
    _ = Kinv * (Dinvᴴ * Mᴴ * Dᴴ) * K := by
          rw [hKKinv]; noncomm_ring
    _ = Kinv * (Dinvᴴ * (Mᴴ * Dᴴ)) * K := by noncomm_ring

/-- Sheet-exchange duality for `chiralBlockAct`: conjugating by `sheetSwap` swaps `(g, h)`. -/
theorem sheetSwap_chiralBlockAct {A : Type*} [Ring A] (g h : Aˣ) (M : Block2 A) :
    sheetSwap * chiralBlockAct g h M * sheetSwap =
      chiralBlockAct h g (sheetSwap * M * sheetSwap) := by
  have hswap : ∀ a b : A,
      (sheetSwap : Block2 A) * chiralDiag a b * sheetSwap = chiralDiag b a := by
    intro a b
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sheetSwap, chiralDiag, Matrix.mul_apply, Fin.sum_univ_two]
  dsimp [chiralBlockAct]
  calc
    sheetSwap * (chiralDiag (g : A) (h : A) * M * chiralDiag (↑g⁻¹ : A) (↑h⁻¹ : A)) * sheetSwap
      = (sheetSwap * chiralDiag (g : A) (h : A) * sheetSwap) *
          (sheetSwap * M * sheetSwap) *
          (sheetSwap * chiralDiag (↑g⁻¹ : A) (↑h⁻¹ : A) * sheetSwap) := by
          calc
            sheetSwap * (chiralDiag (g : A) (h : A) * M * chiralDiag (↑g⁻¹ : A) (↑h⁻¹ : A)) * sheetSwap
              = sheetSwap * chiralDiag (g : A) (h : A) * (1 * M * 1) *
                  chiralDiag (↑g⁻¹ : A) (↑h⁻¹ : A) * sheetSwap := by noncomm_ring
            _ = sheetSwap * chiralDiag (g : A) (h : A) *
                  ((sheetSwap * sheetSwap) * M * (sheetSwap * sheetSwap)) *
                  chiralDiag (↑g⁻¹ : A) (↑h⁻¹ : A) * sheetSwap := by
                  rw [sheetSwap_sq]
            _ = (sheetSwap * chiralDiag (g : A) (h : A) * sheetSwap) *
                  (sheetSwap * M * sheetSwap) *
                  (sheetSwap * chiralDiag (↑g⁻¹ : A) (↑h⁻¹ : A) * sheetSwap) := by
                  noncomm_ring
    _ = chiralDiag (h : A) (g : A) * (sheetSwap * M * sheetSwap) *
          chiralDiag (↑h⁻¹ : A) (↑g⁻¹ : A) := by
          rw [hswap (g : A) (h : A), hswap (↑g⁻¹ : A) (↑h⁻¹ : A)]

/-- Canonical group homomorphism `SL(2, ℂ) →* Mat2Cˣ`. -/
def sl2cToUnit :
    SL2CTwinWeylZornAction.SL2C →* Units SL2CTwinWeylZornAction.Mat2C where
  toFun g :=
    { val := (g : SL2CTwinWeylZornAction.Mat2C)
      inv := ((g⁻¹ : SL2CTwinWeylZornAction.SL2C) : SL2CTwinWeylZornAction.Mat2C)
      val_inv := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one]
      inv_val := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one] }
  map_one' := by
    ext i j
    simp
  map_mul' g₁ g₂ := by
    ext i j
    simp

@[simp] theorem sl2cToUnit_coe (g : SL2CTwinWeylZornAction.SL2C) :
    ((sl2cToUnit g : Units SL2CTwinWeylZornAction.Mat2C) : SL2CTwinWeylZornAction.Mat2C) =
      (g : SL2CTwinWeylZornAction.Mat2C) := rfl

@[simp] theorem sl2cToUnit_inv_coe (g : SL2CTwinWeylZornAction.SL2C) :
    ((↑(sl2cToUnit g)⁻¹ : SL2CTwinWeylZornAction.Mat2C)) =
      ((g⁻¹ : SL2CTwinWeylZornAction.SL2C) : SL2CTwinWeylZornAction.Mat2C) := rfl

/-- Exact matrix expression of `SL2CTwinWeylZornAction.act (g, h) Z` as congruence
`diag(g, h) * toMatrix Z * diag(g, h)ᴴ`. -/
theorem toMatrix_SL2C_act_eq (g h : SL2CTwinWeylZornAction.SL2C)
    (Z : SL2CTwinWeylZornAction.TwinWeylBlock) :
    toMatrix (SL2CTwinWeylZornAction.act (g, h) Z) =
      chiralDiag (g : SL2CTwinWeylZornAction.Mat2C) (h : SL2CTwinWeylZornAction.Mat2C) *
        toMatrix Z *
        (chiralDiag (g : SL2CTwinWeylZornAction.Mat2C) (h : SL2CTwinWeylZornAction.Mat2C))ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SL2CTwinWeylZornAction.act, InfoGeometry.Canonical.HestenesSpinAction.spinAction,
      toMatrix, chiralDiag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

/-- When `(g, h) ∈ SU(2)_L × SU(2)_R ⊆ SL(2,ℂ)_L × SL(2,ℂ)_R`, `SL2CTwinWeylZornAction.act`
equals `chiralBlockAct` on `toMatrix Z`, and therefore preserves `ZornBlock` multiplication
and `kreinAdj`. -/
theorem toMatrix_SL2C_act_eq_chiralBlockAct_of_unitary
    {g h : SL2CTwinWeylZornAction.SL2C}
    (hg : IsUnitaryUnit (sl2cToUnit g)) (hh : IsUnitaryUnit (sl2cToUnit h))
    (Z : SL2CTwinWeylZornAction.TwinWeylBlock) :
    toMatrix (SL2CTwinWeylZornAction.act (g, h) Z) =
      chiralBlockAct (sl2cToUnit g) (sl2cToUnit h) (toMatrix Z) := by
  rw [toMatrix_SL2C_act_eq]
  have hg_star : star (g : SL2CTwinWeylZornAction.Mat2C) =
      (↑(sl2cToUnit g)⁻¹ : SL2CTwinWeylZornAction.Mat2C) := hg.star_eq_inv
  have hh_star : star (h : SL2CTwinWeylZornAction.Mat2C) =
      (↑(sl2cToUnit h)⁻¹ : SL2CTwinWeylZornAction.Mat2C) := hh.star_eq_inv
  have hg_entry (i j : Fin 2) :
      star ((g : SL2CTwinWeylZornAction.Mat2C) j i) =
        (↑(sl2cToUnit g)⁻¹ : SL2CTwinWeylZornAction.Mat2C) i j := by
    simpa only [Matrix.star_apply] using
      congrArg (fun M : SL2CTwinWeylZornAction.Mat2C => M i j) hg_star
  have hh_entry (i j : Fin 2) :
      star ((h : SL2CTwinWeylZornAction.Mat2C) j i) =
        (↑(sl2cToUnit h)⁻¹ : SL2CTwinWeylZornAction.Mat2C) i j := by
    simpa only [Matrix.star_apply] using
      congrArg (fun M : SL2CTwinWeylZornAction.Mat2C => M i j) hh_star
  have hdiag : (chiralDiag (g : SL2CTwinWeylZornAction.Mat2C)
      (h : SL2CTwinWeylZornAction.Mat2C))ᴴ =
      chiralDiag (↑(sl2cToUnit g)⁻¹ : SL2CTwinWeylZornAction.Mat2C)
        (↑(sl2cToUnit h)⁻¹ : SL2CTwinWeylZornAction.Mat2C) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [chiralDiag, Matrix.conjTranspose_apply, hg_entry, hh_entry]
  rw [hdiag]
  rfl

theorem SL2C_act_mul_of_unitary
    {g h : SL2CTwinWeylZornAction.SL2C}
    (hg : IsUnitaryUnit (sl2cToUnit g)) (hh : IsUnitaryUnit (sl2cToUnit h))
    (Z₁ Z₂ : SL2CTwinWeylZornAction.TwinWeylBlock) :
    SL2CTwinWeylZornAction.act (g, h) (Z₁ * Z₂) =
      SL2CTwinWeylZornAction.act (g, h) Z₁ * SL2CTwinWeylZornAction.act (g, h) Z₂ := by
  apply (equivMatrix (A := SL2CTwinWeylZornAction.Mat2C)).injective
  change toMatrix (SL2CTwinWeylZornAction.act (g, h) (Z₁ * Z₂)) =
    toMatrix (SL2CTwinWeylZornAction.act (g, h) Z₁ * SL2CTwinWeylZornAction.act (g, h) Z₂)
  rw [toMatrix_SL2C_act_eq_chiralBlockAct_of_unitary hg hh, toMatrix_mul,
    chiralBlockAct_ringMul, ← toMatrix_SL2C_act_eq_chiralBlockAct_of_unitary hg hh Z₁,
    ← toMatrix_SL2C_act_eq_chiralBlockAct_of_unitary hg hh Z₂, toMatrix_mul]

/-- Sheet-exchange compatibility between `SL2CTwinWeylZornAction.sheetExchange_act`
and `sheetSwap_chiralBlockAct`. -/
theorem SL2C_sheetExchange_compat
    {g h : SL2CTwinWeylZornAction.SL2C}
    (hg : IsUnitaryUnit (sl2cToUnit g)) (hh : IsUnitaryUnit (sl2cToUnit h))
    (Z : SL2CTwinWeylZornAction.TwinWeylBlock) :
    toMatrix (sheetExchange * SL2CTwinWeylZornAction.act (g, h) Z * sheetExchange) =
      chiralBlockAct (sl2cToUnit h) (sl2cToUnit g)
        (sheetSwap * toMatrix Z * sheetSwap) := by
  have hss : toMatrix (sheetExchange : ZornBlock SL2CTwinWeylZornAction.Mat2C) =
      sheetSwap := by
    simpa [ringEquivMatrix_apply] using
      (ringEquivMatrix_sheetExchange :
        ringEquivMatrix (sheetExchange : ZornBlock SL2CTwinWeylZornAction.Mat2C) = sheetSwap)
  rw [toMatrix_mul, toMatrix_mul, hss,
    toMatrix_SL2C_act_eq_chiralBlockAct_of_unitary hg hh, sheetSwap_chiralBlockAct]

/-- Concrete hyperbolic Lorentz boost `diag(2, 1/2) ∈ SL(2, ℂ)`. -/
def sl2cBoost : SL2CTwinWeylZornAction.SL2C :=
  ⟨!![(2 : ℂ), 0; 0, (2⁻¹ : ℂ)], by
    rw [Matrix.det_fin_two]
    norm_num⟩

theorem sl2c_boost_not_unitary : ¬ IsUnitaryUnit (sl2cToUnit sl2cBoost) := by
  intro h
  change star (sl2cToUnit sl2cBoost : SL2CTwinWeylZornAction.Mat2C) *
      (sl2cToUnit sl2cBoost : SL2CTwinWeylZornAction.Mat2C) = 1 at h
  rw [sl2cToUnit_coe] at h
  have h00 := congrFun (congrFun h 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] at h00
  norm_num [sl2cBoost, Complex.conj_ofReal] at h00

/-- **Non-Unitary Boost Multiplicativity Failure**: for `g_boost = diag(2, 1/2) ∈ SL(2, ℂ)`,
`SL2CTwinWeylZornAction.act (g_boost, 1)` fails to preserve multiplication on `TwinWeylBlock`. -/
theorem sl2c_boost_not_multiplicative :
    SL2CTwinWeylZornAction.act (sl2cBoost, 1) (1 * 1) ≠
      SL2CTwinWeylZornAction.act (sl2cBoost, 1) 1 *
        SL2CTwinWeylZornAction.act (sl2cBoost, 1) 1 := by
  intro h
  have hn := congrFun (congrFun
    (congrArg (fun Z : SL2CTwinWeylZornAction.TwinWeylBlock => Z.n_plus_op) h) 0) 0
  have h1n : (1 : SL2CTwinWeylZornAction.TwinWeylBlock).n_plus_op = 1 := by
    simpa [toMatrix] using congrArg (fun M : Block2 SL2CTwinWeylZornAction.Mat2C => M 0 0)
      (toMatrix_one (A := SL2CTwinWeylZornAction.Mat2C))
  have h1s : (1 : SL2CTwinWeylZornAction.TwinWeylBlock).sigma_plus_op = 0 := by
    simpa [toMatrix] using congrArg (fun M : Block2 SL2CTwinWeylZornAction.Mat2C => M 0 1)
      (toMatrix_one (A := SL2CTwinWeylZornAction.Mat2C))
  have h1sm : (1 : SL2CTwinWeylZornAction.TwinWeylBlock).sigma_minus_op = 0 := by
    simpa [toMatrix] using congrArg (fun M : Block2 SL2CTwinWeylZornAction.Mat2C => M 1 0)
      (toMatrix_one (A := SL2CTwinWeylZornAction.Mat2C))
  simp only [AssociativeOperatorZornCartanPeirce.mul_n_plus_op,
    SL2CTwinWeylZornAction.act_n_plus,
    SL2CTwinWeylZornAction.act_sigma_plus, SL2CTwinWeylZornAction.act_sigma_minus,
    InfoGeometry.Canonical.HestenesSpinAction.spinAction, h1n, h1s, h1sm,
    mul_zero, zero_mul, add_zero, mul_one] at hn
  simp only [sl2cBoost, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hn
  norm_num at hn

end ChiralBlockActionAndSL2C

/-! ## Node 3c: Chiral Action on `OpCD A Ω`, Sharp Boundaries, & `AlbertStep` Bridge -/

section ChiralActionOnOpCD

/-- Raw chiral transformation `(p, q) ↦ (g * p * g⁻¹, h * q * g⁻¹)` on `OpCD A Ω`. -/
def rawChiralCD {A : Type*} [Monoid A] (g h : Aˣ) {Ω : A} (x : OpCD A Ω) : OpCD A Ω :=
  ⟨(g : A) * x.p * (↑g⁻¹ : A), (h : A) * x.q * (↑g⁻¹ : A)⟩

@[simp] theorem rawChiralCD_p {A : Type*} [Monoid A] (g h : Aˣ) {Ω : A} (x : OpCD A Ω) :
    (rawChiralCD g h x).p = (g : A) * x.p * (↑g⁻¹ : A) := rfl

@[simp] theorem rawChiralCD_q {A : Type*} [Monoid A] (g h : Aˣ) {Ω : A} (x : OpCD A Ω) :
    (rawChiralCD g h x).q = (h : A) * x.q * (↑g⁻¹ : A) := rfl

/-- **F3 Sharp Unitarity Boundary (`h = 1, Ω = 1`)**:
`rawChiralCD g 1` preserves `ell * ell = 1` if and only if `IsUnitaryUnit g` (`g* * g = 1`). -/
theorem rawChiralCD_ell_sq_iff_unitary {A : Type*} [Ring A] [StarRing A] (g : Aˣ) :
    rawChiralCD g (1 : Aˣ) (OpCD.ell : OpCD A 1) * rawChiralCD g (1 : Aˣ) OpCD.ell =
        rawChiralCD g (1 : Aˣ) (OpCD.ell * OpCD.ell) ↔
      IsUnitaryUnit g := by
  have hp : (rawChiralCD g (1 : Aˣ) (OpCD.ell : OpCD A 1) *
      rawChiralCD g (1 : Aˣ) OpCD.ell).p =
      star (↑g⁻¹ : A) * (↑g⁻¹ : A) := by
    simp [rawChiralCD]
  have hr : (rawChiralCD g (1 : Aˣ) ((OpCD.ell : OpCD A 1) * OpCD.ell)).p = 1 := by
    simp [rawChiralCD]
  constructor
  · intro heq
    have hpeq : star (↑g⁻¹ : A) * (↑g⁻¹ : A) = 1 := by
      simpa [hp, hr] using congrArg OpCD.p heq
    have hsinv : star (↑g⁻¹ : A) = (g : A) := by
      calc
        star (↑g⁻¹ : A) = (star (↑g⁻¹ : A) * (↑g⁻¹ : A)) * (g : A) := by
          simp [mul_assoc]
        _ = (g : A) := by rw [hpeq, one_mul]
    have hinv : (↑g⁻¹ : A) = star (g : A) := by
      simpa using congrArg star hsinv
    change star (g : A) * (g : A) = 1
    rw [← hinv]
    exact g.inv_mul
  · intro hg
    ext
    · rw [hp, hr, hg.star_inv_eq]
      exact g.mul_inv
    · simp [rawChiralCD]

/-- **F3 Sharp Krein-Isometry Boundary (`g = 1`)**:
`rawChiralCD 1 h` preserves `ell * ell = emb Ω` if and only if `IsKreinUnit Ω h` (`h* * Ω * h = Ω`). -/
theorem rawChiralCD_ell_sq_iff_krein {A : Type*} [Ring A] [StarRing A] (Ω : A) (h : Aˣ) :
    rawChiralCD (1 : Aˣ) h (OpCD.ell : OpCD A Ω) * rawChiralCD (1 : Aˣ) h OpCD.ell =
        rawChiralCD (1 : Aˣ) h (OpCD.ell * OpCD.ell) ↔
      IsKreinUnit Ω h := by
  constructor
  · intro heq
    have hpeq := congrArg OpCD.p heq
    simpa [rawChiralCD, IsKreinUnit] using hpeq
  · intro hh
    ext
    · change star (h : A) * Ω * (h : A) = Ω at hh
      simpa [rawChiralCD] using hh
    · simp [rawChiralCD]

private def unitaryConjStarEquiv {A : Type*} [Ring A] [StarRing A]
    (g : Aˣ) (hg : IsUnitaryUnit g) : A ≃⋆+* A where
  toFun a := (g : A) * a * (↑g⁻¹ : A)
  invFun a := (↑g⁻¹ : A) * a * (g : A)
  left_inv a := by
    calc
      (↑g⁻¹ : A) * ((g : A) * a * (↑g⁻¹ : A)) * (g : A)
        = ((↑g⁻¹ : A) * (g : A)) * a * ((↑g⁻¹ : A) * (g : A)) := by noncomm_ring
      _ = a := by simp
  right_inv a := by
    calc
      (g : A) * ((↑g⁻¹ : A) * a * (g : A)) * (↑g⁻¹ : A)
        = ((g : A) * (↑g⁻¹ : A)) * a * ((g : A) * (↑g⁻¹ : A)) := by noncomm_ring
      _ = a := by simp
  map_mul' a b := by
    calc
      (g : A) * (a * b) * (↑g⁻¹ : A)
        = (g : A) * a * 1 * b * (↑g⁻¹ : A) := by noncomm_ring
      _ = (g : A) * a * ((↑g⁻¹ : A) * (g : A)) * b * (↑g⁻¹ : A) := by simp
      _ = ((g : A) * a * (↑g⁻¹ : A)) * ((g : A) * b * (↑g⁻¹ : A)) := by noncomm_ring
  map_add' a b := by noncomm_ring
  map_star' a := by
    simp only [star_mul, hg.star_inv_eq, hg.star_eq_inv, mul_assoc]

private theorem chiral_cocycle_cond {A : Type*} [Ring A] [StarRing A] {Ω : A}
    {g h : Aˣ} (hg : IsUnitaryUnit g) (hh : IsKreinUnit Ω h) :
    star ((h * g⁻¹ : Aˣ) : A) * Ω * ((h * g⁻¹ : Aˣ) : A) =
      unitaryConjStarEquiv g hg Ω := by
  simp only [Units.val_mul, star_mul, hg.star_inv_eq]
  calc
    (g : A) * star (h : A) * Ω * ((h : A) * (↑g⁻¹ : A))
      = (g : A) * (star (h : A) * Ω * (h : A)) * (↑g⁻¹ : A) := by
          simp only [mul_assoc]
    _ = (g : A) * Ω * (↑g⁻¹ : A) := by rw [hh]
    _ = unitaryConjStarEquiv g hg Ω := rfl

/-- Chiral `U(A) × U(A, Ω)` action by `*-automorphisms` on `OpCD A Ω`, built cleanly
via `OpCD.liftEquiv` with inner automorphism `p ↦ g * p * g⁻¹` and cocycle `h * g⁻¹`. -/
def chiralCDAct {A : Type*} [Ring A] [StarRing A] {Ω : A}
    (g h : Aˣ) (hg : IsUnitaryUnit g) (hh : IsKreinUnit Ω h) :
    OpCD A Ω ≃⋆+* OpCD A Ω :=
  OpCD.liftEquiv (unitaryConjStarEquiv g hg) (h * g⁻¹) (chiral_cocycle_cond hg hh)

@[simp] theorem chiralCDAct_apply {A : Type*} [Ring A] [StarRing A] {Ω : A}
    (g h : Aˣ) (hg : IsUnitaryUnit g) (hh : IsKreinUnit Ω h) (x : OpCD A Ω) :
    chiralCDAct g h hg hh x = rawChiralCD g h x := by
  ext
  · rfl
  · change ((h : A) * (↑g⁻¹ : A)) * ((g : A) * x.q * (↑g⁻¹ : A)) =
      (h : A) * x.q * (↑g⁻¹ : A)
    calc
      ((h : A) * (↑g⁻¹ : A)) * ((g : A) * x.q * (↑g⁻¹ : A))
        = (h : A) * ((↑g⁻¹ : A) * (g : A)) * x.q * (↑g⁻¹ : A) := by noncomm_ring
      _ = (h : A) * x.q * (↑g⁻¹ : A) := by simp

theorem chiralCDAct_mul {A : Type*} [Ring A] [StarRing A] {Ω : A}
    {g₁ h₁ g₂ h₂ : Aˣ}
    (hg₁ : IsUnitaryUnit g₁) (hh₁ : IsKreinUnit Ω h₁)
    (hg₂ : IsUnitaryUnit g₂) (hh₂ : IsKreinUnit Ω h₂) (x : OpCD A Ω) :
    chiralCDAct g₁ h₁ hg₁ hh₁ (chiralCDAct g₂ h₂ hg₂ hh₂ x) =
      chiralCDAct (g₁ * g₂) (h₁ * h₂)
        (hg₁.mul_isUnitaryUnit hg₂) (hh₁.mul_isKreinUnit hh₂) x := by
  ext
  · simp [chiralCDAct_apply, rawChiralCD, mul_assoc]
  · simp [chiralCDAct_apply, rawChiralCD, mul_assoc]

/-- Left Peirce column extraction `M ↦ (M 0 0, M 1 0)` mapping `Block2 A` to `OpCD A Ω`. -/
def leftCol {A : Type*} (Ω : A) (M : Block2 A) : OpCD A Ω := ⟨M 0 0, M 1 0⟩

@[simp] theorem leftCol_p {A : Type*} (Ω : A) (M : Block2 A) :
    (leftCol Ω M).p = M 0 0 := rfl

@[simp] theorem leftCol_q {A : Type*} (Ω : A) (M : Block2 A) :
    (leftCol Ω M).q = M 1 0 := rfl

theorem leftCol_chiralBlockAct_raw {A : Type*} [Ring A] (Ω : A) (g h : Aˣ) (M : Block2 A) :
    leftCol Ω (chiralBlockAct g h M) = rawChiralCD g h (leftCol Ω M) := by
  ext
  · simp [leftCol, chiralBlockAct, chiralDiag, rawChiralCD, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.vecMul_apply_eq_sum]
  · simp [leftCol, chiralBlockAct, chiralDiag, rawChiralCD, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.vecMul_apply_eq_sum]

/-- Linear intertwining between `chiralBlockAct` on `Block2 A` and `chiralCDAct` on `OpCD A Ω`
via the left Peirce column `leftCol`. -/
theorem leftCol_chiralBlockAct {A : Type*} [Ring A] [StarRing A] (Ω : A)
    (g h : Aˣ) (hg : IsUnitaryUnit g) (hh : IsKreinUnit Ω h) (M : Block2 A) :
    leftCol Ω (chiralBlockAct g h M) = chiralCDAct g h hg hh (leftCol Ω M) := by
  rw [chiralCDAct_apply, leftCol_chiralBlockAct_raw]

/-- Compatibility of `chiralCDAct` with `AlbertCayleyDickson.AlbertStep.mul` at `Ω = γ • 1`
and `AlbertStep.mulKrein Ω` via `OpCD.equivAlbertStep_mul` / `OpCD.equivAlbertStep_mulKrein`. -/
theorem chiralCDAct_albertStep_mul {F A : Type*} [CommRing F] [Ring A] [Algebra F A] [StarRing A]
    (γ : F) (g h : Aˣ) (hg : IsUnitaryUnit g) (hh : IsKreinUnit (γ • (1 : A)) h)
    (x y : OpCD A (γ • (1 : A))) :
    OpCD.equivAlbertStep_mul γ (chiralCDAct g h hg hh (x * y)) =
      Canonical.AlbertCayleyDickson.AlbertStep.mul
        (OpCD.equivAlbertStep_mul γ (chiralCDAct g h hg hh x))
        (OpCD.equivAlbertStep_mul γ (chiralCDAct g h hg hh y)) := by
  rw [map_mul, OpCD.equivAlbertStep_mul_mul]

theorem chiralCDAct_albertStep_mulKrein {F A : Type*} [CommRing F] [Ring A] [Algebra F A]
    [StarRing A] (γ : F) (Ω : A) (g h : Aˣ) (hg : IsUnitaryUnit g) (hh : IsKreinUnit Ω h)
    (x y : OpCD A Ω) :
    OpCD.equivAlbertStep_mulKrein γ Ω (chiralCDAct g h hg hh (x * y)) =
      Canonical.AlbertCayleyDickson.AlbertStep.mulKrein Ω
        (OpCD.equivAlbertStep_mulKrein γ Ω (chiralCDAct g h hg hh x))
        (OpCD.equivAlbertStep_mulKrein γ Ω (chiralCDAct g h hg hh y)) := by
  rw [map_mul, OpCD.equivAlbertStep_mulKrein_mul]

end ChiralActionOnOpCD

/-! ## F4: Associator Obstruction & Koszul-vs-Cayley–Dickson Phase Transition -/

section AssociatorObstructionAndKoszulContrast

/-- Naive 2×2 matrix representation candidate `Ψ_Ω(p, q) = !![p, q; Ω * q*, p*]` on `OpCD A Ω`. -/
def psiOmega {A : Type*} [Ring A] [StarRing A] (Ω : A) (x : OpCD A Ω) : Block2 A :=
  !![x.p, x.q; Ω * star x.q, star x.p]

/-- **F4 Exact Multiplicativity Defect**: `(Ψ_Ω x * Ψ_Ω y - Ψ_Ω (x * y)) 0 1 = [x.p, y.q]`. -/
theorem psiOmega_mul_defect {A : Type*} [Ring A] [StarRing A] (Ω : A) (x y : OpCD A Ω) :
    (psiOmega Ω x * psiOmega Ω y - psiOmega Ω (x * y)) 0 1 = x.p * y.q - y.q * x.p := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, psiOmega,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, OpCD.mul_q]
  noncomm_ring

/-- **F4 Commutator-to-Associator Obstruction** on `OpCD A Ω`. -/
theorem opCD_aporiaAssoc_comm {A : Type*} [Ring A] [StarRing A] (Ω p r : A) :
    OpCD.aporiaAssoc (⟨p, 0⟩ : OpCD A Ω) ⟨r, 0⟩ OpCD.ell =
      ⟨0, OpCD.aporiaComm p r⟩ :=
  OpCD.aporiaAssoc_emb_emb_ell p r

/-- Bridge to `AlbertStep.bimodule_embed_associator_q`: the base-axis associator defect
`y.q * [s, t*]` matches `opCD_aporiaAssoc_comm` at `y = (0, 1)` and `t = star r`. -/
theorem albertStep_associator_matches_opCD {F A : Type*} [CommRing F] [Ring A]
    [Algebra F A] [StarRing A] (γ : F) (p r : A) :
    (OpCD.equivAlbertStep_mul γ
      (OpCD.aporiaAssoc (⟨p, 0⟩ : OpCD A (γ • (1 : A))) ⟨r, 0⟩ OpCD.ell)).q =
      p * r - r * p := by
  rw [opCD_aporiaAssoc_comm]
  rfl

/-- **F4 Global No-Go Theorem**: if `A` has any noncommuting pair `p * r ≠ r * p`,
then there exists NO injective multiplicative map `OpCD A Ω → S` into ANY associative
`Semigroup S` (in particular into `Block2 A` or `ZornBlock A`). -/
theorem opCD_no_associative_embedding_of_noncomm {A S : Type*} [Ring A] [StarRing A]
    [Semigroup S] (Ω : A) (hnc : ∃ p r : A, p * r ≠ r * p)
    (f : OpCD A Ω → S) (hf_inj : Function.Injective f)
    (hf_mul : ∀ x y : OpCD A Ω, f (x * y) = f x * f y) : False := by
  rcases hnc with ⟨p, r, hpr⟩
  let x : OpCD A Ω := ⟨p, 0⟩
  let y : OpCD A Ω := ⟨r, 0⟩
  let z : OpCD A Ω := OpCD.ell
  have hS : f ((x * y) * z) = f (x * (y * z)) := by
    rw [hf_mul, hf_mul, hf_mul, hf_mul, mul_assoc]
  have hOp : (x * y) * z = x * (y * z) := hf_inj hS
  have hassoc : OpCD.aporiaAssoc x y z = 0 := sub_eq_zero.mpr hOp
  rw [opCD_aporiaAssoc_comm] at hassoc
  have hq : OpCD.aporiaComm p r = 0 := congrArg OpCD.q hassoc
  exact hpr (sub_eq_zero.mp hq)

/-- Concrete `Mat2C` instantiation of the F4 no-go theorem for `Block2 Mat2C` and
`TwinWeylBlock = ZornBlock Mat2C`. -/
theorem opCD_Mat2C_no_associative_embedding (Ω : SL2CTwinWeylZornAction.Mat2C)
    {S : Type*} [Semigroup S] (f : OpCD SL2CTwinWeylZornAction.Mat2C Ω → S)
    (hf_inj : Function.Injective f)
    (hf_mul : ∀ x y, f (x * y) = f x * f y) : False :=
  opCD_no_associative_embedding_of_noncomm Ω
    ⟨InfoGeometry.Algebra.FiniteSpin.J_plus, InfoGeometry.Algebra.FiniteSpin.J_minus,
      mat2C_noncomm_witness⟩
    f hf_inj hf_mul

/-- **F4 Commutative Collapse**: when `A` is commutative and `IsSelfAdjoint Ω`,
`psiOmega Ω` is an injective associative ring homomorphism `OpCD A Ω →+* Block2 A`,
intertwining `star` with `Matrix.adjugate`. -/
def cdToBlockRingHom {A : Type*} [CommRing A] [StarRing A] (Ω : A)
    (hΩ : IsSelfAdjoint Ω) : OpCD A Ω →+* Block2 A where
  toFun := psiOmega Ω
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [psiOmega]
  map_mul' x y := by
    have hΩ' : star Ω = Ω := hΩ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [psiOmega, Matrix.mul_apply, Fin.sum_univ_two, hΩ'] <;> ring
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [psiOmega]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [psiOmega, mul_add]

theorem cdToBlockRingHom_injective {A : Type*} [CommRing A] [StarRing A]
    (Ω : A) (hΩ : IsSelfAdjoint Ω) :
    Function.Injective (cdToBlockRingHom Ω hΩ) := by
  intro x y h
  ext
  · exact congrFun (congrFun h 0) 0
  · exact congrFun (congrFun h 0) 1

theorem psiOmega_star_eq_adjugate {A : Type*} [CommRing A] [StarRing A]
    (Ω : A) (x : OpCD A Ω) :
    Matrix.adjugate (psiOmega Ω x) = psiOmega Ω (star x) := by
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [psiOmega]

/-- Bridge to `SplitCayleyDicksonEquiv`: over `ℝ`, both `cdToBlockRingHom (1 : ℝ)`
(via Hadamard similarity to `SplitQuaternion` subalgebra `span{1, j}`) and
`splitQuaternionToMatrix` realize `star` as `Matrix.adjugate`. -/
theorem opCD_real_split_bridge (x : OpCD ℝ (1 : ℝ)) (q : SplitQuaternion) :
    Matrix.adjugate (cdToBlockRingHom (1 : ℝ) (by norm_num) x) =
      cdToBlockRingHom (1 : ℝ) (by norm_num) (star x) ∧
    Matrix.adjugate (splitQuaternionToMatrix q) = splitQuaternionToMatrix (star q) ∧
    splitQuaternionToMatrix ⟨x.p, 0, x.q, 0⟩ = !![x.p + x.q, 0; 0, x.p - x.q] := by
  refine ⟨psiOmega_star_eq_adjugate (1 : ℝ) x,
    (splitQuaternionToMatrix_star_eq_adjugate q).symm, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [splitQuaternionToMatrix]

/-! ### Noncommutative Koszul Contrast (`KoszulDouble`) -/

/-- Noncommutative Koszul-double carrier over a ring `A`, with automorphism
`θ : A ≃+* A`, twist `Ω : A`, and product
`(p₁, q₁) * (p₂, q₂) = (p₁ * p₂ + q₁ * Ω * θ q₂, p₁ * q₂ + q₁ * θ p₂)`.
It has a `NonAssocRing` structure without extra hypotheses. When `θ` is involutive,
`Ω` is fixed by `θ`, and `Ω` is central, `toBlock_mul` gives a faithful multiplicative
embedding into `Block2 A` and `ringOfInvolutive` supplies an associative `Ring` structure.
Unlike `OpCD A Ω`, its displayed product uses `θ` rather than `star`. -/
def KoszulDouble (A : Type*) [Ring A] (_θ : A ≃+* A) (_Ω : A) : Type _ :=
  PUnit × A × A

namespace KoszulDouble

section Operations

variable {A : Type*} [Ring A] {θ : A ≃+* A} {Ω : A}

def p (x : KoszulDouble A θ Ω) : A := x.2.1
def q (x : KoszulDouble A θ Ω) : A := x.2.2
def mk (p q : A) : KoszulDouble A θ Ω := ((), p, q)

@[ext]
theorem ext {x y : KoszulDouble A θ Ω} (hp : x.p = y.p) (hq : x.q = y.q) : x = y := by
  rcases x with ⟨⟨⟩, xp, xq⟩
  rcases y with ⟨⟨⟩, yp, yq⟩
  cases hp
  cases hq
  rfl

/-- Closed T17 inhabitant witness for `KoszulDouble`. -/
def koszulDoubleInhabitedWitness : KoszulDouble ℤ (RingEquiv.refl ℤ) 1 := mk 0 0

instance [DecidableEq A] : DecidableEq (KoszulDouble A θ Ω) :=
  inferInstanceAs (DecidableEq (PUnit × A × A))

instance : Inhabited (KoszulDouble A θ Ω) := ⟨mk 0 0⟩

instance instZeroKoszulDouble : Zero (KoszulDouble A θ Ω) where
  zero := mk 0 0

instance instOneKoszulDouble : One (KoszulDouble A θ Ω) where
  one := mk 1 0

instance instAddKoszulDouble : Add (KoszulDouble A θ Ω) where
  add x y := mk (x.p + y.p) (x.q + y.q)

instance instNegKoszulDouble : Neg (KoszulDouble A θ Ω) where
  neg x := mk (-x.p) (-x.q)

instance instSubKoszulDouble : Sub (KoszulDouble A θ Ω) where
  sub x y := mk (x.p - y.p) (x.q - y.q)

instance instNatCastKoszulDouble : NatCast (KoszulDouble A θ Ω) where
  natCast n := mk (n : A) 0

instance instIntCastKoszulDouble : IntCast (KoszulDouble A θ Ω) where
  intCast z := mk (z : A) 0

instance instNSmulKoszulDouble : SMul ℕ (KoszulDouble A θ Ω) where
  smul n x := mk (n • x.p) (n • x.q)

instance instZSmulKoszulDouble : SMul ℤ (KoszulDouble A θ Ω) where
  smul z x := mk (z • x.p) (z • x.q)

instance instMulKoszulDouble : Mul (KoszulDouble A θ Ω) where
  mul x y := mk (x.p * y.p + x.q * Ω * θ y.q) (x.p * y.q + x.q * θ y.p)

@[simp] theorem zero_p : (0 : KoszulDouble A θ Ω).p = 0 := rfl
@[simp] theorem zero_q : (0 : KoszulDouble A θ Ω).q = 0 := rfl
@[simp] theorem one_p : (1 : KoszulDouble A θ Ω).p = 1 := rfl
@[simp] theorem one_q : (1 : KoszulDouble A θ Ω).q = 0 := rfl
@[simp] theorem add_p (x y : KoszulDouble A θ Ω) : (x + y).p = x.p + y.p := rfl
@[simp] theorem add_q (x y : KoszulDouble A θ Ω) : (x + y).q = x.q + y.q := rfl
@[simp] theorem neg_p (x : KoszulDouble A θ Ω) : (-x).p = -x.p := rfl
@[simp] theorem neg_q (x : KoszulDouble A θ Ω) : (-x).q = -x.q := rfl
@[simp] theorem sub_p (x y : KoszulDouble A θ Ω) : (x - y).p = x.p - y.p := rfl
@[simp] theorem sub_q (x y : KoszulDouble A θ Ω) : (x - y).q = x.q - y.q := rfl
@[simp] theorem natCast_p (n : ℕ) :
    ((n : KoszulDouble A θ Ω)).p = (n : A) := rfl
@[simp] theorem natCast_q (n : ℕ) :
    ((n : KoszulDouble A θ Ω)).q = 0 := rfl
@[simp] theorem intCast_p (z : ℤ) :
    ((z : KoszulDouble A θ Ω)).p = (z : A) := rfl
@[simp] theorem intCast_q (z : ℤ) :
    ((z : KoszulDouble A θ Ω)).q = 0 := rfl
@[simp] theorem nsmul_p (n : ℕ) (x : KoszulDouble A θ Ω) :
    (n • x).p = n • x.p := rfl
@[simp] theorem nsmul_q (n : ℕ) (x : KoszulDouble A θ Ω) :
    (n • x).q = n • x.q := rfl
@[simp] theorem zsmul_p (z : ℤ) (x : KoszulDouble A θ Ω) :
    (z • x).p = z • x.p := rfl
@[simp] theorem zsmul_q (z : ℤ) (x : KoszulDouble A θ Ω) :
    (z • x).q = z • x.q := rfl
@[simp] theorem mul_p (x y : KoszulDouble A θ Ω) :
    (x * y).p = x.p * y.p + x.q * Ω * θ y.q := rfl
@[simp] theorem mul_q (x y : KoszulDouble A θ Ω) :
    (x * y).q = x.p * y.q + x.q * θ y.p := rfl

instance instAddCommMonoidKoszulDouble :
    AddCommMonoid (KoszulDouble A θ Ω) where
  add_assoc x y z := by ext <;> exact add_assoc _ _ _
  zero_add x := by ext <;> exact zero_add _
  add_zero x := by ext <;> exact add_zero _
  nsmul := (· • ·)
  nsmul_zero x := by ext <;> simp only [nsmul_p, nsmul_q, zero_smul, zero_p, zero_q]
  nsmul_succ n x := by ext <;> simp only [nsmul_p, nsmul_q, succ_nsmul, add_p, add_q]
  add_comm x y := by ext <;> exact add_comm _ _

instance instAddCommGroupKoszulDouble :
    AddCommGroup (KoszulDouble A θ Ω) where
  __ := instAddCommMonoidKoszulDouble
  zsmul := (· • ·)
  neg_add_cancel x := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg x y := by ext <;> exact sub_eq_add_neg _ _
  zsmul_zero' x := by ext <;> simp only [zsmul_p, zsmul_q, zero_smul, zero_p, zero_q]
  zsmul_succ' n x := by
    ext <;> simp only [zsmul_p, zsmul_q]
    · exact SubNegMonoid.zsmul_succ' n x.p
    · exact SubNegMonoid.zsmul_succ' n x.q
  zsmul_neg' n x := by
    ext <;> simp only [zsmul_p, zsmul_q]
    · exact SubNegMonoid.zsmul_neg' n x.p
    · exact SubNegMonoid.zsmul_neg' n x.q

instance instAddCommGroupWithOneKoszulDouble :
    AddCommGroupWithOne (KoszulDouble A θ Ω) where
  __ := instAddCommGroupKoszulDouble
  natCast_zero := by ext <;> simp [natCast_p, natCast_q, zero_p, zero_q]
  natCast_succ n := by ext <;> simp [natCast_p, natCast_q, add_p, add_q]
  intCast_ofNat n := by ext <;> simp [natCast_p, natCast_q, intCast_p, intCast_q]
  intCast_negSucc n := by ext <;> simp [natCast_p, natCast_q, intCast_p, intCast_q]

instance instNonAssocRingKoszulDouble : NonAssocRing (KoszulDouble A θ Ω) where
  __ := instAddCommGroupWithOneKoszulDouble
  left_distrib x y z := by
    ext
    · simp only [mul_p, add_p, add_q, map_add, mul_add]
      abel
    · simp only [mul_q, add_p, add_q, map_add, mul_add]
      abel
  right_distrib x y z := by
    ext
    · simp only [mul_p, add_p, add_q, add_mul]
      abel
    · simp only [mul_q, add_p, add_q, add_mul]
      abel
  zero_mul x := by ext <;> simp [zero_p, zero_q]
  mul_zero x := by ext <;> simp [zero_p, zero_q]
  one_mul x := by ext <;> simp [one_p, one_q]
  mul_one x := by ext <;> simp [one_p, one_q, map_one]

/-- Matrix representation `(p, q) ↦ !![p, q; Ω * θ q, θ p]` of `KoszulDouble A θ Ω`
inside `Block2 A`. -/
def toBlock (x : KoszulDouble A θ Ω) : Block2 A :=
  !![x.p, x.q; Ω * θ x.q, θ x.p]

theorem toBlock_injective :
    Function.Injective (toBlock (A := A) (θ := θ) (Ω := Ω)) := by
  intro x y h
  ext
  · exact congrFun (congrFun h 0) 0
  · exact congrFun (congrFun h 0) 1

theorem toBlock_mul
    (hθ : Function.Involutive θ) (hΩ_fixed : θ Ω = Ω) (hΩ_comm : ∀ a : A, Ω * a = a * Ω)
    (x y : KoszulDouble A θ Ω) :
    toBlock (x * y) = toBlock x * toBlock y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toBlock, mul_p, mul_q, Matrix.mul_apply, Fin.sum_univ_two,
      map_add, map_mul, hΩ_fixed, hΩ_comm, mul_assoc] <;>
    first | noncomm_ring | abel
  all_goals try rw [hθ y.p]
  all_goals try rw [hθ y.q]

/-- Injective associative ring homomorphism `KoszulDouble A θ Ω →+* Block2 A`
when `θ` is involutive and `Ω` is central and `θ`-fixed. -/
def toBlockRingHom
    (hθ : Function.Involutive θ) (hΩ_fixed : θ Ω = Ω) (hΩ_comm : ∀ a : A, Ω * a = a * Ω) :
    KoszulDouble A θ Ω →+* Block2 A where
  toFun := toBlock
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toBlock]
  map_mul' := toBlock_mul hθ hΩ_fixed hΩ_comm
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toBlock]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toBlock, map_add, mul_add]

/-- Associative `Ring` structure on `KoszulDouble A θ Ω` whenever `θ` is involutive
and `Ω` is central and `θ`-fixed. -/
@[instance_reducible]
def ringOfInvolutive
    (hθ : Function.Involutive θ) (hΩ_fixed : θ Ω = Ω) (hΩ_comm : ∀ a : A, Ω * a = a * Ω) :
    Ring (KoszulDouble A θ Ω) where
  __ := instNonAssocRingKoszulDouble
  mul_assoc x y z := by
    apply toBlock_injective (A := A) (θ := θ) (Ω := Ω)
    simp only [toBlock_mul hθ hΩ_fixed hΩ_comm, mul_assoc]

end Operations

end KoszulDouble

/-- Instantiation of `KoszulDouble` at `θ = CliffordAlgebra.involute` on an arbitrary
real Clifford algebra `CliffordAlgebra Q`, bridging directly to `Cl11GradedTensorUntwist.gradedInsert`. -/
def cliffordInvoluteRingEquiv {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V) :
    CliffordAlgebra Q ≃+* CliffordAlgebra Q where
  toFun := CliffordAlgebra.involute
  invFun := CliffordAlgebra.involute
  left_inv := CliffordAlgebra.involute_involutive
  right_inv := CliffordAlgebra.involute_involutive
  map_mul' := map_mul CliffordAlgebra.involute
  map_add' := map_add CliffordAlgebra.involute

theorem koszulDouble_clifford_toBlock_base_eq_gradedInsert {V : Type*} [AddCommGroup V]
    [Module ℝ V] (Q : QuadraticForm ℝ V) (Ω : CliffordAlgebra Q) (a : CliffordAlgebra Q) :
    (KoszulDouble.toBlock (θ := cliffordInvoluteRingEquiv Q) (Ω := Ω) (KoszulDouble.mk a 0)) =
      gradedInsert Q a := by
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · change Ω * (CliffordAlgebra.involute 0) = 0
    simp
  · rfl

theorem koszulDouble_clifford_associative_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) (x y z : KoszulDouble (CliffordAlgebra Q)
      (cliffordInvoluteRingEquiv Q) (1 : CliffordAlgebra Q)) :
    (x * y) * z = x * (y * z) := by
  let _ : Ring (KoszulDouble (CliffordAlgebra Q) (cliffordInvoluteRingEquiv Q) 1) :=
    KoszulDouble.ringOfInvolutive (by
      intro a
      exact CliffordAlgebra.involute_involutive a)
      (by change CliffordAlgebra.involute (1 : CliffordAlgebra Q) = 1; simp)
      (fun a => by simp)
  exact mul_assoc x y z

end AssociatorObstructionAndKoszulContrast

end InfoGeometry.OperatorAlgebra.ChiralKreinCayleyDicksonBridge

end

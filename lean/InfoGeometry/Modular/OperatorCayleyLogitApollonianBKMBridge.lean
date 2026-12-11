/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import InfoGeometry.Modular.SiegelOperatorAutomorphyBridge
import InfoGeometry.PureNonCommutativeOperatorSpine
import InfoGeometry.Algebra.CayleyPeirceKANUnipotentBridge
import InfoGeometry.Experiment.CayleyZornBridge
import InfoGeometry.Canonical.AitchisonRapidityWeylBridge
import InfoGeometry.Coordinate.ApolloniusLogCoordinates
import InfoGeometry.Connection.ApolloniusOperatorConnection
import InfoGeometry.Thermodynamics.SouriauApolloniusEntropyFoliation
import InfoGeometry.Canonical.BipolarLogSL2
import InfoGeometry.Canonical.BipolarTwoSheetOperatorConnectionBridge
import InfoGeometry.Modular.GrandUnifiedModularSynthesis
import InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.CblinfunMatrix
import InfoGeometry.Canonical.SouriauOnsagerBKMBridge
import InfoGeometry.Canonical.SouriauOnsagerBKMPositivity
import InfoGeometry.Optics.FiniteBKMDiracMetricReadout
import InfoGeometry.Thermo.BipolarBKMOperatorConnectionReadout

set_option autoImplicit false

/-!
# Operator Cayley, Logit, Apollonian, Peirce & Finite-Dimensional BKM Bridges

This module connects `InfoGeometry.Modular.SiegelOperatorAutomorphyBridge` (`SiegelUpperHalfSpace`,
`Sp2nR`, `opIm`, `opCayley`, `siegelS`) directly to the repository's existing finite-dimensional
operator, Cayley, logit, Apollonian, and BKM owners:
* `InfoGeometry.PureNonCommutativeOperatorSpine` (`A₂₁`–`A₂₅`) &
  `InfoGeometry.Algebra.CayleyPeirceKAN`
* `InfoGeometry.Experiment.CayleyZornBridge` (`3 × 3` skew-symmetric `vecToSkew` & `SatisfiesCayleyRelation`)
* `InfoGeometry.Canonical.AitchisonRapidityWeylBridge` & `InfoGeometry.Canonical.BipolarLogSL2`
* `InfoGeometry.Coordinate.ApolloniusLogCoordinates`,
  `InfoGeometry.Thermodynamics.SouriauApolloniusEntropyFoliation`,
  `InfoGeometry.Connection.ApolloniusOperatorConnection`, and
  `InfoGeometry.Modular.GrandSynthesis` (`dlogL` / `dlogR`)
* `InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.CblinfunMatrix`,
  `SouriauOnsagerBKM.FaithfulDensityOperator`, `FiniteBKMDiracMetricReadout` (`n = 16`), and
  `BipolarBKMOperatorConnectionReadout`

## Carriers, Dimensions, and Noncommutative Fidelity
* `Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ` for the Peirce idempotent `P_block = fromBlocks 1 0 0 0`.
* `Matrix (Fin 3) (Fin 3) ℝ` for `CayleyZornBridge.SatisfiesCayleyRelation` (unconditional
  invertibility of `1 + S` when `Sᵀ = -S`).
* `Matrix (Fin n) (Fin n) ℂ` for noncommutative real-Cayley logit `P (1 - P)⁻¹ = (1 + X)(1 - X)⁻¹`
  and explicit noncommuting cross-operator quotient separation `P (1 - Q)⁻¹ ≠ (1 - Q)⁻¹ P`.
* `Matrix (Fin 2) (Fin 2) ℂ` / `ℝ` for `AitchisonRapidityWeylBridge`, `BipolarLogSL2`,
  `ApolloniusOperatorConnection`, and left/right `dlogL` vs. `dlogR` separation.
* `FiniteOperatorAlgebra g := FinKetSpace (Fin g) →L[ℂ] FinKetSpace (Fin g)` (and `n = 16` Dirac
  transport `Module.End ℂ DiracSpinor16` in `FiniteBKMDiracMetricReadout`) with unitary
  congruence covariance (zero diagonal/commuting surrogates).

## Proved Scope vs. Separated Infinite-Dimensional Closure Debt
* **Proved (finite-dimensional matrices & `FiniteOperatorAlgebra`, foundational axioms only)**:
  Peirce `invS`, `1 - genV` Siegel-disk defect positivity, `bergmanOp` Bergman sandwich,
  `operatorCrossRatio` order-preserving matrix cross-ratio, and nilpotent Cayley lifts;
  unconditional `CayleyZornBridge` orthogonality and `-opCayley (i S)` bridge; noncommutative
  real-Cayley logit and cross-operator quotient separation; `2 × 2` Aitchison/rapidity/logistic/
  `siegelS` involution bridge; shifted-dipole Apollonian/Souriau potential equivalence;
  noncommutative `dlogL`/`dlogR` separation and `ApolloniusOperatorConnection` pure-gauge bridge;
  `SiegelUpperHalfSpace ↔ FaithfulDensityOperator` via `Matrix.PosDef`, unitary congruence
  covariance of `kuboMoriPairing` and `diracBKMMetricReadout` (`n = 16`), and Cartan vs.
  `(σPlus, σMinus)` BKM curvature probe separation.
* **Open Closure Debt (outside finite-dimensional scope; not claimed here)**:
  Infinite-dimensional `Sp_res(H)` / Fredholm determinants `det(I + L¹)`, Type-III
  Tomita–Takesaki modular theory without finite trace, and analytic modular-form series.
-/

noncomputable section

namespace InfoGeometry.Modular.OperatorCayleyLogitApollonianBKMBridge

open Matrix
open scoped ComplexOrder

open InfoGeometry.GrandUnification
open InfoGeometry.Modular.SiegelOperatorAutomorphyBridge
open InfoGeometry.PureNonCommutativeOperatorSpine
open InfoGeometry.Algebra.CayleyPeirceKAN
open InfoGeometry.Experiment.CayleyZornBridge
open InfoGeometry.Canonical.AitchisonCLRCartanSimplexBridge
open InfoGeometry.Canonical.AitchisonRapidityWeylBridge
open InfoGeometry.Dynamics.HyperbolicComponent
open InfoGeometry.Analysis.BipolarCrossRatioLog
open InfoGeometry.Canonical.BipolarLogSL2
open InfoGeometry.Canonical.BipolarTwoSheetOperatorConnectionBridge
open InfoGeometry.Canonical.BipolarHalfLogLiftAnalyticPureGauge
open InfoGeometry.Connection.ApolloniusOperatorConnection
open InfoGeometry.Thermodynamics.SouriauApolloniusFoliation
open InfoGeometry.Canonical.CayleyCriticalLineCircleBridge
open InfoGeometry.Modular.GrandSynthesis
open InfoGeometry.Canonical.BipolarComplexCartanLine
open InfoGeometry.OperatorAlgebra.ComplexBoundedOperators
open InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.FiniteMatrix (FinKetSpace)
open InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.CblinfunMatrix
open InfoGeometry.OperatorAlgebra.ExteriorAlgebra
open InfoGeometry.Physics.ChiralCausalCone
open InfoGeometry.Thermo.SouriauOnsagerBKMOperatorForms
open InfoGeometry.Thermo.BipolarBKMOperatorConnectionReadout
open InfoGeometry.Optics.FiniteBKMDiracMetricReadout
open SouriauOnsagerBKM
open scoped InnerProductSpace

/-! ## 1. Operator Siegel Disk ↔ `PureNonCommutativeOperatorSpine` (`A₂₁`–`A₂₅`) & Peirce Nilpotents -/

/-- Block Peirce idempotent `P_block = fromBlocks 1 0 0 0` in `Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ`. -/
def P_block (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 1 0 0 0

/-- Upper `(0, 1)` nilpotent Peirce corner embedding `fromBlocks 0 Z 0 0`. -/
def upperCorner {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 0 Z 0 0

/-- Lower `(1, 0)` nilpotent Peirce corner embedding `fromBlocks 0 0 W 0`. -/
def lowerCorner {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 0 0 W 0

def cornerMatA : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  upperCorner (1 : Matrix (Fin 1) (Fin 1) ℂ)

def cornerMatB : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  lowerCorner (1 : Matrix (Fin 1) (Fin 1) ℂ)

/-- Explicit non-commutativity witness on block operator matrices:
`cornerMatA` and `cornerMatB` do not commute. -/
theorem corner_noncomm_witness : cornerMatA * cornerMatB ≠ cornerMatB * cornerMatA := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ =>
    M (Sum.inl 0) (Sum.inl 0)) h
  simp [cornerMatA, cornerMatB, upperCorner, lowerCorner, Matrix.fromBlocks_multiply] at h00

def complexMatA : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def complexMatB : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- Explicit non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem complexMat_noncomm_witness : complexMatA * complexMatB ≠ complexMatB * complexMatA := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp [complexMatA, complexMatB, Matrix.mul_apply, Fin.sum_univ_two] at h00

def mat3CA : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
def mat3CB : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 1, 0, 0; 0, 0, 0]

/-- Explicit non-commutativity witness on `Matrix (Fin 3) (Fin 3) ℂ`. -/
theorem mat3C_noncomm_witness : mat3CA * mat3CB ≠ mat3CB * mat3CA := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 0) h
  simp [mat3CA, mat3CB, Matrix.mul_apply, Fin.sum_univ_three] at h00

def mat3RA : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
def mat3RB : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 1, 0, 0; 0, 0, 0]

/-- Explicit non-commutativity witness on `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem mat3R_noncomm_witness : mat3RA * mat3RB ≠ mat3RB * mat3RA := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
  simp [mat3RA, mat3RB, Matrix.mul_apply, Fin.sum_univ_three] at h00

/-- `P_block n` is an idempotent in both `PureNonCommutativeOperatorSpine` and `CayleyPeirceKAN`. -/
theorem P_block_idempotent (n : ℕ) :
    P_block n * P_block n = P_block n ∧ IsIdempotent (P_block n) := by
  have h : P_block n * P_block n = P_block n := by
    simp [P_block, Matrix.fromBlocks_multiply]
  exact ⟨h, h⟩

/-- The Peirce grading involution `invS (P_block n)` equals `fromBlocks 1 0 0 (-1)`. -/
theorem invS_P_block_eq (n : ℕ) :
    invS (P_block n) = Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 (-1) := by
  rw [invS, P_block]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.fromBlocks, Matrix.one_apply]

/-- `conePlus` and `peirce10` recover `upperCorner Z`, while `coneMinus` and `peirce01`
recover `lowerCorner W`. -/
theorem corner_peirce_identities {n : ℕ} (Z W : Matrix (Fin n) (Fin n) ℂ) :
    conePlus (P_block n) (upperCorner Z) = upperCorner Z ∧
      peirce10 (P_block n) (upperCorner Z) = upperCorner Z ∧
      coneMinus (P_block n) (lowerCorner W) = lowerCorner W ∧
      peirce01 (P_block n) (lowerCorner W) = lowerCorner W := by
  have h1mP : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) - P_block n =
      Matrix.fromBlocks 0 0 0 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [P_block, Matrix.fromBlocks, Matrix.one_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [conePlus, h1mP]
    simp [P_block, upperCorner, Matrix.fromBlocks_multiply]
  · rw [peirce10, h1mP]
    simp [P_block, upperCorner, Matrix.fromBlocks_multiply]
  · rw [coneMinus, h1mP]
    simp [P_block, lowerCorner, Matrix.fromBlocks_multiply]
  · rw [peirce01, h1mP]
    simp [P_block, lowerCorner, Matrix.fromBlocks_multiply]

/-- Nilpotent corner embeddings satisfy `CayleyPeirceKAN` unipotent inverse and Cayley square laws. -/
theorem upperCorner_nilpotent_cayley {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) :
    upperCorner Z * upperCorner Z = 0 ∧
      (1 + upperCorner Z) * (1 - upperCorner Z) = 1 ∧
      (1 - upperCorner Z) * (1 - upperCorner Z) = 1 - 2 * upperCorner Z := by
  have hsq : upperCorner Z * upperCorner Z = 0 := by
    simp [upperCorner, Matrix.fromBlocks_multiply]
  exact ⟨hsq, (unipotent_two_nilpotent_inv (upperCorner Z) hsq).1,
    cayley_nilpotent_eq_one_sub_two_mul (upperCorner Z) hsq⟩

/-- `1 - genV (P_block n) (upperCorner Z) (lowerCorner Zᴴ)` equals the block-diagonal
Siegel-disk positivity defect `fromBlocks (1 - Z * Zᴴ) 0 0 (1 - Zᴴ * Z)`. -/
theorem one_sub_genV_eq_fromBlocks {n : ℕ} (Z W : Matrix (Fin n) (Fin n) ℂ) :
    1 - genV (P_block n) (upperCorner Z) (lowerCorner W) =
      Matrix.fromBlocks (1 - Z * W) 0 0 (1 - W * Z) := by
  have hc := corner_peirce_identities Z W
  rw [genV, anticomm, hc.1, hc.2.2.1]
  have hm1 : upperCorner Z * lowerCorner W = Matrix.fromBlocks (Z * W) 0 0 0 := by
    simp [upperCorner, lowerCorner, Matrix.fromBlocks_multiply]
  have hm2 : lowerCorner W * upperCorner Z = Matrix.fromBlocks 0 0 0 (W * Z) := by
    simp [upperCorner, lowerCorner, Matrix.fromBlocks_multiply]
  rw [hm1, hm2]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.fromBlocks, Matrix.one_apply]

/-- Block-diagonal `fromBlocks A 0 0 D` is `PosDef` whenever `A.PosDef` and `D.PosDef`. -/
theorem fromBlocks_diag_posDef {n : ℕ} {A D : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    rcases i with i | i <;> rcases j with j | j
    · simpa [Matrix.fromBlocks] using hA.isHermitian.apply i j
    · simp [Matrix.fromBlocks]
    · simp [Matrix.fromBlocks]
    · simpa [Matrix.fromBlocks] using hD.isHermitian.apply i j
  · let xL : Fin n → ℂ := fun i => x (Sum.inl i)
    let xR : Fin n → ℂ := fun i => x (Sum.inr i)
    have hxLR : xL ≠ 0 ∨ xR ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      rcases i with i | i
      · exact congrFun h.1 i
      · exact congrFun h.2 i
    have hquad :
        star x ⬝ᵥ (Matrix.fromBlocks A 0 0 D) *ᵥ x =
          star xL ⬝ᵥ A *ᵥ xL + star xR ⬝ᵥ D *ᵥ xR := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, xL, xR, Matrix.fromBlocks]
    rw [hquad]
    have hAS := hA.posSemidef.dotProduct_mulVec_nonneg xR
    have hAL := hA.posSemidef.dotProduct_mulVec_nonneg xL
    have hDR := hD.posSemidef.dotProduct_mulVec_nonneg xR
    rcases hxLR with hL | hR
    · exact add_pos_of_pos_of_nonneg ((Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hL) hDR
    · exact add_pos_of_nonneg_of_pos hAL ((Matrix.posDef_iff_dotProduct_mulVec.mp hD).2 hR)

/-- Operator Siegel disk membership via `PureNonCommutativeOperatorSpine`:
for any `τ : SiegelUpperHalfSpace n` and `W := opCayley τ.val`,
`1 - genV (P_block n) (upperCorner W) (lowerCorner Wᴴ)` is `PosDef`. -/
theorem siegelDisk_peirce_one_sub_genV_posDef {n : ℕ} (τ : SiegelUpperHalfSpace n) :
    let W := opCayley τ.val
    (1 - genV (P_block n) (upperCorner W) (lowerCorner Wᴴ)).PosDef := by
  dsimp only
  rw [one_sub_genV_eq_fromBlocks]
  have hdisk := opCayley_disk_posDef (siegelUpperHalfSpace_opIm_posDef τ)
  exact fromBlocks_diag_posDef hdisk.2 hdisk.1

/-- `PureNonCommutativeOperatorSpine.bergmanOp` (`A₂₃`) realizes the noncommutative Jordan-triple
Bergman operator `(1 - Z * W) * X * (1 - W * Z)` in the `(0, 1)` Peirce corner. -/
theorem bergmanOp_upperCorner_eq {n : ℕ} (Z W X : Matrix (Fin n) (Fin n) ℂ) :
    bergmanOp (P_block n) (upperCorner Z) (lowerCorner W) (upperCorner X) =
      upperCorner ((1 - Z * W) * X * (1 - W * Z)) := by
  have hc := corner_peirce_identities Z W
  rw [bergmanOp, hc.1, hc.2.2.1]
  have hm1 : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) - upperCorner Z * lowerCorner W =
      Matrix.fromBlocks (1 - Z * W) 0 0 1 := by
    simp [upperCorner, lowerCorner, Matrix.fromBlocks_multiply]
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.fromBlocks, Matrix.one_apply]
  have hm2 : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) - lowerCorner W * upperCorner Z =
      Matrix.fromBlocks 1 0 0 (1 - W * Z) := by
    simp [upperCorner, lowerCorner, Matrix.fromBlocks_multiply]
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.fromBlocks, Matrix.one_apply]
  rw [hm1, hm2]
  simp [upperCorner, Matrix.fromBlocks_multiply]

/-- `PureNonCommutativeOperatorSpine.operatorCrossRatio` (`A₂₂`) realizes the noncommutative
matrix cross-ratio blocks `(Z₁ - Z₂)(W₁ - W₂)` and `(W₁ - W₂)(Z₁ - Z₂)` in distinct corners. -/
theorem operatorCrossRatio_block_eq {n : ℕ}
    (Z₁ Z₂ W₁ W₂ : Matrix (Fin n) (Fin n) ℂ) :
    operatorCrossRatio (P_block n) (upperCorner Z₁) (upperCorner Z₂)
        (lowerCorner W₁) (lowerCorner W₂) =
      Matrix.fromBlocks ((Z₁ - Z₂) * (W₁ - W₂)) 0 0 ((W₁ - W₂) * (Z₁ - Z₂)) := by
  have hP : P_block n * P_block n = P_block n := (P_block_idempotent n).1
  rw [archetype_A22_cross_ratio_definition hP]
  have hZ : upperCorner Z₁ - upperCorner Z₂ = upperCorner (Z₁ - Z₂) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [upperCorner]
  have hW : lowerCorner W₁ - lowerCorner W₂ = lowerCorner (W₁ - W₂) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [lowerCorner]
  rw [hZ, hW, genV, anticomm, (corner_peirce_identities (Z₁ - Z₂) (W₁ - W₂)).1,
    (corner_peirce_identities (Z₁ - Z₂) (W₁ - W₂)).2.2.1]
  simp [upperCorner, lowerCorner, Matrix.fromBlocks_multiply]
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.fromBlocks]

/-! ## 2. `CayleyZornBridge`, Noncommutative Real-Cayley Logit, & `AitchisonRapidityWeylBridge` -/

/-- Every real skew-symmetric matrix `S` (`Sᵀ = -S`) has unconditionally invertible `1 + S`. -/
theorem skew_one_add_isUnit {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = -S) :
    IsUnit (1 + S) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ hv
  set v := v₁ - v₂
  have hv0 : (1 + S) *ᵥ v = 0 := by simp [v, mulVec_sub, hv]
  have hquad : v ⬝ᵥ (1 + S) *ᵥ v = 0 := by rw [hv0]; simp
  have hskew : v ⬝ᵥ S *ᵥ v = 0 := by
    have h1 : v ⬝ᵥ S *ᵥ v = (v ᵥ* S) ⬝ᵥ v := Matrix.dotProduct_mulVec v S v
    have h2 : v ᵥ* S = -(S *ᵥ v) := by
      rw [← Matrix.mulVec_transpose, hS, Matrix.neg_mulVec]
    have h3 : v ⬝ᵥ S *ᵥ v = -(v ⬝ᵥ S *ᵥ v) := by
      calc
        v ⬝ᵥ S *ᵥ v = (-(S *ᵥ v)) ⬝ᵥ v := by rw [h1, h2]
        _ = -((S *ᵥ v) ⬝ᵥ v) := _root_.neg_dotProduct _ _
        _ = -(v ⬝ᵥ S *ᵥ v) := by rw [_root_.dotProduct_comm]
    linarith
  have hvv : v ⬝ᵥ v = 0 := by
    have hadd : v ⬝ᵥ (1 + S) *ᵥ v = v ⬝ᵥ v + v ⬝ᵥ S *ᵥ v := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, _root_.dotProduct_add]
    rw [hadd, hskew, add_zero] at hquad
    exact hquad
  have hv_zero : v = 0 := by
    ext i
    have hsq : ∑ j : Fin n, v j * v j = 0 := hvv
    have hi : v i * v i = 0 := by
      have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ v j * v j := fun j _ =>
        mul_self_nonneg (v j)
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsq i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  exact sub_eq_zero.mp hv_zero

/-- Bridge to `CayleyZornBridge` (`Matrix (Fin 3) (Fin 3) ℝ`):
when `Sᵀ = -S` (e.g. `S = vecToSkew w`) and `SatisfiesCayleyRelation U S` (`U * (1 + S) = 1 - S`),
`U` equals `(1 - S) * (1 + S)⁻¹`, `U` is orthogonal (`Uᵀ * U = 1`), and
`opCayley (Complex.I • S.map Complex.ofReal) = -(U.map Complex.ofReal)`. -/
theorem cayleyZorn_matrix_cayley_eq {U S : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : Sᵀ = -S) (hCay : SatisfiesCayleyRelation U S) :
    U = (1 - S) * (1 + S)⁻¹ ∧
      Uᵀ * U = 1 ∧
      opCayley (Complex.I • S.map Complex.ofReal) = -(U.map Complex.ofReal) := by
  have hU1S : IsUnit (1 + S) := skew_one_add_isUnit hS
  have hdet : IsUnit (1 + S).det := (Matrix.isUnit_iff_isUnit_det _).1 hU1S
  have hU_eq : U = (1 - S) * (1 + S)⁻¹ := by
    have hmul : U * (1 + S) * (1 + S)⁻¹ = (1 - S) * (1 + S)⁻¹ := by
      rw [hCay]
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet] using hmul
  have hU_orth : Uᵀ * U = 1 := by
    have hcomm : (1 - S) * (1 + S)⁻¹ = (1 + S)⁻¹ * (1 - S) := by
      have h1 : (1 + S) * (1 - S) = (1 - S) * (1 + S) := by
        simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_mul, Matrix.mul_add,
          Matrix.sub_mul, Matrix.mul_sub]
        abel
      calc
        (1 - S) * (1 + S)⁻¹ = (1 + S)⁻¹ * ((1 + S) * (1 - S)) * (1 + S)⁻¹ := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
        _ = (1 + S)⁻¹ * ((1 - S) * (1 + S)) * (1 + S)⁻¹ := by rw [h1]
        _ = (1 + S)⁻¹ * (1 - S) := by
              simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    have h1mS_t : (1 - S)ᵀ = 1 + S := by
      simp [Matrix.transpose_sub, hS, sub_neg_eq_add]
    have h1pS_t : (1 + S)ᵀ = 1 - S := by
      simp [Matrix.transpose_add, hS, sub_eq_add_neg]
    calc
      Uᵀ * U = ((1 - S) * (1 + S)⁻¹)ᵀ * ((1 + S)⁻¹ * (1 - S)) := by
            rw [hU_eq, ← hcomm]
      _ = ((1 + S)ᵀ⁻¹ * (1 - S)ᵀ) * ((1 + S)⁻¹ * (1 - S)) := by
            rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
      _ = ((1 - S)⁻¹ * (1 + S)) * ((1 + S)⁻¹ * (1 - S)) := by
            rw [h1mS_t, h1pS_t]
      _ = (1 - S)⁻¹ * ((1 + S) * (1 + S)⁻¹) * (1 - S) := by
            simp only [Matrix.mul_assoc]
      _ = (1 - S)⁻¹ * (1 - S) := by
            rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      _ = 1 := by
            have hU1mS : IsUnit (1 - S) := by
              have hSneg : (-S)ᵀ = -(-S) := by simp [hS]
              simpa [sub_eq_add_neg] using skew_one_add_isUnit hSneg
            exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hU1mS)
  have hOp : opCayley (Complex.I • S.map Complex.ofReal) = -(U.map Complex.ofReal) := by
    have hmap_add : ((1 + S).map Complex.ofReal) = 1 + S.map Complex.ofReal := by
      ext i j; by_cases h : i = j <;> simp [h]
    have hmap_sub : ((1 - S).map Complex.ofReal) = 1 - S.map Complex.ofReal := by
      ext i j; by_cases h : i = j <;> simp [h]
    let toComplex : Matrix (Fin 3) (Fin 3) ℝ →* Matrix (Fin 3) (Fin 3) ℂ :=
      { toFun := fun M => M.map Complex.ofReal
        map_one' := by ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
        map_mul' := fun M N => by ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum] }
    have hUc : IsUnit (1 + S.map Complex.ofReal) := by
      rw [← hmap_add]
      exact hU1S.map toComplex
    have hUic : IsUnit (Complex.I • S.map Complex.ofReal + Complex.I • 1) := by
      have hfac : Complex.I • S.map Complex.ofReal + Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
          (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * (1 + S.map Complex.ofReal) := by
        simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
        module
      rw [hfac]
      have hI : IsUnit (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)) :=
        ⟨⟨Complex.I • 1, (-Complex.I) • 1,
            by simp [smul_smul, Complex.I_mul_I], by simp [smul_smul, Complex.I_mul_I]⟩, rfl⟩
      exact hI.mul hUc
    have hUic_det : IsUnit (Complex.I • S.map Complex.ofReal + Complex.I • 1).det :=
      (Matrix.isUnit_iff_isUnit_det _).1 hUic
    have hCayC : (U.map Complex.ofReal) * (1 + S.map Complex.ofReal) = 1 - S.map Complex.ofReal := by
      have hm := congrArg (Matrix.map · Complex.ofReal) hCay
      have hmul : ((U * (1 + S)).map Complex.ofReal) =
          U.map Complex.ofReal * (1 + S).map Complex.ofReal := by
        ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum]
      rw [hmul, hmap_add, hmap_sub] at hm
      exact hm
    have hmul_check :
        opCayley (Complex.I • S.map Complex.ofReal) *
            (Complex.I • S.map Complex.ofReal + Complex.I • 1) =
          (-(U.map Complex.ofReal)) * (Complex.I • S.map Complex.ofReal + Complex.I • 1) := by
      calc
        opCayley (Complex.I • S.map Complex.ofReal) *
              (Complex.I • S.map Complex.ofReal + Complex.I • 1)
            = (Complex.I • S.map Complex.ofReal - Complex.I • 1) *
                ((Complex.I • S.map Complex.ofReal + Complex.I • 1)⁻¹ *
                  (Complex.I • S.map Complex.ofReal + Complex.I • 1)) := by
                    rw [opCayley, Matrix.mul_assoc]
        _ = Complex.I • S.map Complex.ofReal - Complex.I • 1 := by
              rw [Matrix.nonsing_inv_mul _ hUic_det, Matrix.mul_one]
        _ = -(Complex.I • (1 - S.map Complex.ofReal)) := by module
        _ = -(Complex.I • ((U.map Complex.ofReal) * (1 + S.map Complex.ofReal))) := by
              rw [hCayC]
        _ = (-(U.map Complex.ofReal)) * (Complex.I • S.map Complex.ofReal + Complex.I • 1) := by
              simp only [Matrix.neg_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, smul_add]
              module
    exact hUic.mul_right_cancel hmul_check
  exact ⟨hU_eq, hU_orth, hOp⟩

/-- Noncommutative real-Cayley logit identity on `Matrix (Fin n) (Fin n) ℂ`:
setting `X = (2 : ℂ) • P - 1`, whenever `IsUnit (1 - P)`, `1 - X` is a unit and
`P * (1 - P)⁻¹ = (1 + X) * (1 - X)⁻¹` (and `P` commutes with `(1 - P)⁻¹`). -/
theorem realCayley_logit_eq {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hU : IsUnit (1 - P)) :
    let X := (2 : ℂ) • P - 1
    IsUnit (1 - X) ∧
      P * (1 - P)⁻¹ = (1 + X) * (1 - X)⁻¹ ∧
      (1 - P)⁻¹ * P = P * (1 - P)⁻¹ := by
  dsimp only
  set X := (2 : ℂ) • P - 1
  have h1mX : 1 - X = (2 : ℂ) • (1 - P) := by
    dsimp [X]
    module
  have h1pX : 1 + X = (2 : ℂ) • P := by
    dsimp [X]
    module
  have h2 : IsUnit ((2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
    ⟨⟨(2 : ℂ) • 1, (2⁻¹ : ℂ) • 1, by simp [smul_smul], by simp [smul_smul]⟩, rfl⟩
  have hU_X : IsUnit (1 - X) := by
    rw [h1mX, show (2 : ℂ) • (1 - P) = ((2 : ℂ) • 1) * (1 - P) by simp]
    exact h2.mul hU
  have hdetP : IsUnit (1 - P).det := (Matrix.isUnit_iff_isUnit_det _).1 hU
  have hdetX : IsUnit (1 - X).det := (Matrix.isUnit_iff_isUnit_det _).1 hU_X
  have hcomm : (1 - P)⁻¹ * P = P * (1 - P)⁻¹ := by
    have hPcomm : (1 - P) * P = P * (1 - P) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    calc
      (1 - P)⁻¹ * P = (1 - P)⁻¹ * (P * ((1 - P) * (1 - P)⁻¹)) := by
            rw [Matrix.mul_nonsing_inv _ hdetP, Matrix.mul_one]
      _ = ((1 - P)⁻¹ * (P * (1 - P))) * (1 - P)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = ((1 - P)⁻¹ * ((1 - P) * P)) * (1 - P)⁻¹ := by rw [← hPcomm]
      _ = P * (1 - P)⁻¹ := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetP, Matrix.one_mul]
  have hquot : P * (1 - P)⁻¹ = (1 + X) * (1 - X)⁻¹ := by
    have hmul : P * (1 - P)⁻¹ * (1 - X) = ((1 + X) * (1 - X)⁻¹) * (1 - X) := by
      rw [Matrix.mul_assoc (1 + X) (1 - X)⁻¹ (1 - X), Matrix.nonsing_inv_mul _ hdetX, Matrix.mul_one,
        h1mX, h1pX]
      calc
        P * (1 - P)⁻¹ * ((2 : ℂ) • (1 - P))
            = (2 : ℂ) • (P * ((1 - P)⁻¹ * (1 - P))) := by
                simp only [Matrix.mul_smul, Matrix.mul_assoc]
        _ = (2 : ℂ) • P := by rw [Matrix.nonsing_inv_mul _ hdetP, Matrix.mul_one]
    exact hU_X.mul_right_cancel hmul
  exact ⟨hU_X, hquot, hcomm⟩

/-- Concrete `2 × 2` cross-operator witness showing that left and right quotients
`P * (1 - Q)⁻¹` and `(1 - Q)⁻¹ * P` are strictly distinct when `P` and `Q` do not commute. -/
theorem cross_operator_quotient_ne_witness :
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), (1 / 2 : ℂ); 0, (1 / 3 : ℂ)]
    IsUnit (1 - Q) ∧ P * (1 - Q)⁻¹ ≠ (1 - Q)⁻¹ * P := by
  dsimp only
  set P : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  set Q : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), (1 / 2 : ℂ); 0, (1 / 3 : ℂ)]
  have hdet : IsUnit (1 - Q).det := by
    have hd : (1 - Q).det = (1 / 3 : ℂ) := by
      rw [Matrix.det_fin_two]
      simp [Q]
      norm_num
    rw [hd]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hU : IsUnit (1 - Q) := (Matrix.isUnit_iff_isUnit_det _).2 hdet
  refine ⟨hU, ?_⟩
  intro h
  have hcomm : (1 - Q) * P = P * (1 - Q) := by
    calc
      (1 - Q) * P = (1 - Q) * (P * ((1 - Q)⁻¹ * (1 - Q))) := by
            rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
      _ = (1 - Q) * (P * (1 - Q)⁻¹) * (1 - Q) := by simp only [Matrix.mul_assoc]
      _ = (1 - Q) * ((1 - Q)⁻¹ * P) * (1 - Q) := by rw [h]
      _ = ((1 - Q) * (1 - Q)⁻¹) * P * (1 - Q) := by simp only [Matrix.mul_assoc]
      _ = P * (1 - Q) := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hcomm
  simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Diagonal `2 × 2` binary Aitchison probability matrix `diag(probOfRapidity η, 1 - probOfRapidity η)`. -/
def aitchisonProbMatrix (η : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(probOfRapidity η : ℂ), 0; 0, ((1 - probOfRapidity η : ℝ) : ℂ)]

/-- The real-Cayley odds matrix `P * (1 - P)⁻¹` on the `2 × 2` Aitchison slice equals both
`componentAReal (2 * η)` and `BipolarLogSL2.torusLift (probOfRapidity η)`. -/
theorem aitchisonLogitMatrix_eq_componentAReal (η : ℝ) :
    aitchisonProbMatrix η * (1 - aitchisonProbMatrix η)⁻¹ =
      (componentAReal (2 * η)).map Complex.ofReal ∧
      torusLift (probOfRapidity η : ℂ) =
        (componentAReal (2 * η)).map Complex.ofReal := by
  have hratio : probOfRapidity η / (1 - probOfRapidity η) = Real.exp (2 * η) := by
    rw [one_sub_probOfRapidity, probOfRapidity_eq_softmax]
    have hden : Real.exp η + Real.exp (-η) ≠ 0 :=
      ne_of_gt (add_pos (Real.exp_pos η) (Real.exp_pos (-η)))
    rw [div_div_div_cancel_right₀ hden, ← Real.exp_sub]
    congr 1
    ring
  have hinv_ratio : (1 - probOfRapidity η) / probOfRapidity η = Real.exp (-(2 * η)) := by
    rw [one_sub_probOfRapidity, probOfRapidity_eq_softmax]
    have hden : Real.exp η + Real.exp (-η) ≠ 0 :=
      ne_of_gt (add_pos (Real.exp_pos η) (Real.exp_pos (-η)))
    rw [div_div_div_cancel_right₀ hden, ← Real.exp_sub]
    congr 1
    ring
  have hp_mem := probOfRapidity_mem_Ioo η
  have h1mp_ne : (1 - probOfRapidity η : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp_mem.2)
  have hp_ne : probOfRapidity η ≠ 0 := ne_of_gt hp_mem.1
  have h1mpC : ((1 - probOfRapidity η : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1mp_ne
  have hpC : (probOfRapidity η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_ne
  have h1mP_eq : 1 - aitchisonProbMatrix η =
      !![((1 - probOfRapidity η : ℝ) : ℂ), 0; 0, (probOfRapidity η : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [aitchisonProbMatrix]
  have h1mp_sub : (1 - (probOfRapidity η : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact h1mpC
  have h1mP_inv : (1 - aitchisonProbMatrix η)⁻¹ =
      !![((1 - probOfRapidity η : ℝ) : ℂ)⁻¹, 0; 0, (probOfRapidity η : ℂ)⁻¹] := by
    rw [h1mP_eq, Matrix.inv_def, Matrix.det_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two] <;>
      field_simp [h1mp_sub, hpC]
  constructor
  · rw [h1mP_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [-Complex.ofReal_exp, aitchisonProbMatrix, componentAReal, Matrix.mul_apply,
        Fin.sum_univ_two]
    · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, ← div_eq_mul_inv, hratio]
    · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, ← div_eq_mul_inv, hinv_ratio]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [-Complex.ofReal_exp, torusLift, crossRatio01, cayleyToFugacity, componentAReal]
    · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, hratio]
    · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, hinv_ratio]

/-- `BipolarLogSL2.torusLift` and `halfLogLift` on the real logistic slice coincide with
`componentAReal t` and `componentAReal (t / 2)`. -/
theorem torusLift_logistic_eq_ofReal_componentAReal (t : ℝ) :
    torusLift (logistic t : ℂ) = (componentAReal t).map Complex.ofReal ∧
      halfLogLift (logistic t : ℂ) = (componentAReal (t / 2)).map Complex.ofReal := by
  constructor
  · rw [torusLift_logistic]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [componentAReal, Real.exp_neg, Complex.ofReal_exp]
  · rw [halfLogLift_logistic]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [componentAReal, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, neg_div]

/-- Pure-imaginary `SiegelUpperHalfSpace 2` embedding of the Aitchison rapidity boost
`i • componentAReal (2 * η)`. -/
def aitchisonSiegel2 (η : ℝ) : SiegelUpperHalfSpace 2 :=
  ⟨Complex.I • (componentAReal (2 * η)).map Complex.ofReal,
    by
      ext i j; fin_cases i <;> fin_cases j <;> simp [componentAReal],
    by
      have him : (Complex.I • (componentAReal (2 * η)).map Complex.ofReal).map Complex.im =
          componentAReal (2 * η) := by
        ext i j
        simp [Matrix.map_apply, Matrix.smul_apply]
      rw [him, Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [componentAReal], fun v hv => ?_⟩
      have hquad : star v ⬝ᵥ componentAReal (2 * η) *ᵥ v =
          Real.exp (2 * η) * (v 0) ^ 2 + Real.exp (-(2 * η)) * (v 1) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, componentAReal, Fin.sum_univ_two]
        ring
      rw [hquad]
      have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hv
        ext i; fin_cases i <;> simp [h.1, h.2]
      have he1 : 0 < Real.exp (2 * η) := Real.exp_pos _
      have he2 : 0 < Real.exp (-(2 * η)) := Real.exp_pos _
      rcases hv01 with h0 | h1
      · exact add_pos_of_pos_of_nonneg (mul_pos he1 (sq_pos_of_ne_zero h0))
          (mul_nonneg he2.le (sq_nonneg _))
      · exact add_pos_of_nonneg_of_pos (mul_nonneg he1.le (sq_nonneg _))
          (mul_pos he2 (sq_pos_of_ne_zero h1))⟩

/-- Siegel `S`-inversion `siegelS 2` on `aitchisonSiegel2 η` matches rapidity sign flip
`η ↦ -η` (`p ↦ 1 - p` and `torusLift (1 - p)`). -/
theorem siegelS_aitchison_flip (η : ℝ) :
    (siegelS 2 • aitchisonSiegel2 η).val = (aitchisonSiegel2 (-η)).val ∧
      probOfRapidity (-η) = 1 - probOfRapidity η := by
  constructor
  · rw [siegelS_smul_val]
    have hdiag : (aitchisonSiegel2 η).val =
        !![Complex.I * (Real.exp (2 * η) : ℂ), 0; 0, Complex.I * (Real.exp (-(2 * η)) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [aitchisonSiegel2, SiegelUpperHalfSpace.val, componentAReal, Complex.ofReal_exp,
          Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hneg_diag : (aitchisonSiegel2 (-η)).val =
        !![Complex.I * (Real.exp (-(2 * η)) : ℂ), 0; 0, Complex.I * (Real.exp (2 * η) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [aitchisonSiegel2, SiegelUpperHalfSpace.val, componentAReal, Complex.ofReal_exp,
          Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [hdiag, hneg_diag]
    have hdet : (!![Complex.I * (Real.exp (2 * η) : ℂ), 0;
        0, Complex.I * (Real.exp (-(2 * η)) : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ).det = -1 := by
      rw [Matrix.det_fin_two]
      calc
        Complex.I * (Real.exp (2 * η) : ℂ) * (Complex.I * (Real.exp (-(2 * η)) : ℂ)) - 0 * 0
            = (Complex.I * Complex.I) *
                (((Real.exp (2 * η) * Real.exp (-(2 * η)) : ℝ) : ℂ)) := by
              rw [Complex.ofReal_mul]
              ring
        _ = (-1) * 1 := by
              rw [Complex.I_mul_I, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
        _ = -1 := by norm_num
    rw [Matrix.inv_def, hdet]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two]
  · rw [one_sub_probOfRapidity, probOfRapidity_eq_softmax]
    simp [add_comm]

/-! ## 3. Apollonian Cross-Ratio, Shifted Dipole, & Noncommutative `dlogL` / `dlogR` Bridges -/

/-- Shifted dipole equivalence between `MobiusApollonius.mobiusMap` (poles `3/2, -1/2`)
and `cayleyToFugacity` / `Apollonius.crossRatio` (poles `0, 1`). -/
theorem apollonius_shifted_dipole_mobius_eq (w s : ℂ) :
    InfoGeometry.Complex.MobiusApollonius.mobiusMap (3 / 2 - 2 * w) =
        -cayleyToFugacity w ∧
      InfoGeometry.Complex.MobiusApollonius.mobiusMap (s + 1 / 2) =
        (s - 1) / (s + 1) := by
  constructor
  · unfold InfoGeometry.Complex.MobiusApollonius.mobiusMap cayleyToFugacity
    have hnum : (3 / 2 - 2 * w : ℂ) - 3 / 2 = (-2) * w := by ring
    have hden : (3 / 2 - 2 * w : ℂ) + 1 / 2 = 2 * (1 - w) := by ring
    rw [hnum, hden]
    by_cases hw : (1 - w : ℂ) = 0
    · simp [hw]
    · field_simp [hw]
  · unfold InfoGeometry.Complex.MobiusApollonius.mobiusMap
    ring_nf

/-- Under `s = 3/2 - 2 * w`, `SouriauApolloniusFoliation.apolloniusRatio` and
`souriauEntropyPotential` match `Apollonius.crossRatio` and `-Apollonius.eta` identically. -/
theorem souriauEntropyPotential_eq_neg_apollonius_eta (w : Apollonius.PuncturedPlane) :
    apolloniusRatio (3 / 2 - 2 * w.1) = Complex.normSq (Apollonius.crossRatio w) ∧
      souriauEntropyPotential (3 / 2 - 2 * w.1) = -Apollonius.eta w := by
  have h1 : apolloniusRatio (3 / 2 - 2 * w.1) = Complex.normSq (Apollonius.crossRatio w) := by
    rw [apolloniusRatio_eq_normSq_mobiusMap, (apollonius_shifted_dipole_mobius_eq w.1 w.1).1,
      Complex.normSq_neg]
    rfl
  refine ⟨h1, ?_⟩
  rw [souriauEntropyPotential, h1, Apollonius.eta, ← Complex.sq_norm,
    Real.log_pow, Nat.cast_ofNat]
  ring

/-- Promote `BipolarLogSL2.halfLogLift s` to a unit in `(InfoGeometry.Algebra.FiniteSpin.Mat2C)ˣ`
via `halfLogLift_det s = 1`. -/
def halfLogLiftUnits (s : ℂ) : (InfoGeometry.Algebra.FiniteSpin.Mat2C)ˣ :=
  ⟨halfLogLift s, halfLogLiftInv s,
    by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [halfLogLift, halfLogLiftInv, plusWeight, minusWeight, Matrix.mul_apply,
          Fin.sum_univ_two, ← Complex.exp_add, neg_div],
    by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [halfLogLift, halfLogLiftInv, plusWeight, minusWeight, Matrix.mul_apply,
          Fin.sum_univ_two, ← Complex.exp_add, neg_div]⟩

/-- Concrete noncommutative separation of left and right Maurer–Cartan logarithmic derivatives
`GrandSynthesis.dlogL` and `GrandSynthesis.dlogR` on `(InfoGeometry.Algebra.FiniteSpin.Mat2C)ˣ`
for the inner derivation `GrandSynthesis.ad σMinus` and unipotent `u = !![1, 1; 0, 1]`. -/
theorem maurerCartan_dlogL_vs_dlogR_noncomm_witness :
    let u : (InfoGeometry.Algebra.FiniteSpin.Mat2C)ˣ :=
      ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    dlogL (fun x => ad σMinus x) u ≠ dlogR (fun x => ad σMinus x) u := by
  dsimp only
  intro h
  have h01 := congrArg (fun M : InfoGeometry.Algebra.FiniteSpin.Mat2C => M 0 1) h
  simp only [dlogL, dlogR, ad_apply, σMinus, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  norm_num at h01

/-- Bridge between `GrandSynthesis.dlogL`/`dlogR` cocycles on `Mat2Cˣ` and
`ApolloniusOperatorConnection.operatorConnectionAt`:
the analytic differential gives `halfLogLiftInv s * halfLogLiftAnalyticDifferential s v = operatorConnectionAt s v`
lying in `cartanLine`, while general noncommuting sections obey the distinct left/right cocycle laws. -/
theorem apollonius_dlogL_dlogR_cocycle_bridge
    (s : ApolloniusPoint) (v : ℂ)
    (D : InfoGeometry.Algebra.FiniteSpin.Mat2C → InfoGeometry.Algebra.FiniteSpin.Mat2C)
    (hLeibniz : ∀ x y : InfoGeometry.Algebra.FiniteSpin.Mat2C, D (x * y) = D x * y + x * D y)
    (hOne : D 1 = 0) (u₁ u₂ : (InfoGeometry.Algebra.FiniteSpin.Mat2C)ˣ) :
    dlogL D (u₁ * u₂) =
        (↑u₂⁻¹ : InfoGeometry.Algebra.FiniteSpin.Mat2C) * dlogL D u₁ *
          (u₂ : InfoGeometry.Algebra.FiniteSpin.Mat2C) + dlogL D u₂ ∧
      dlogR D (u₁ * u₂) =
        dlogR D u₁ +
          (u₁ : InfoGeometry.Algebra.FiniteSpin.Mat2C) * dlogR D u₂ *
            (↑u₁⁻¹ : InfoGeometry.Algebra.FiniteSpin.Mat2C) ∧
      dlogL D (u₁⁻¹) = -dlogR D u₁ ∧
      (↑(halfLogLiftUnits (s : ℂ))⁻¹ : InfoGeometry.Algebra.FiniteSpin.Mat2C) *
          halfLogLiftAnalyticDifferential (s : ℂ) v =
        operatorConnectionAt s v ∧
      operatorConnectionAt s v ∈ cartanLine := by
  refine ⟨dlogL_mul D hLeibniz u₁ u₂, dlogR_mul D hLeibniz u₁ u₂, dlogL_inv D hLeibniz hOne u₁,
    ?_, operatorConnectionAt_value_mem_cartanLine s v⟩
  exact operatorConnectionAt_eq_local_pureGauge s v

/-! ## 4. Siegel / Cayley / Apollonian ↔ `FaithfulDensityOperator` & `FiniteBKMDiracMetricReadout` -/

private theorem cblinfun_matrixOp_eq_finiteMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    matrixOp M = FiniteMatrix.matrixOp M := by
  apply ContinuousLinearMap.coe_injective
  apply (ketBasis (Fin n)).ext
  intro j
  have hket : ∀ k : Fin n, ketBasis (Fin n) k = FiniteMatrix.ketPi k := fun k => by
    simp [ketBasis, FiniteMatrix.ketPi, EuclideanSpace.basisFun_apply]
  change (matrixOp M) (ketBasis (Fin n) j) = (FiniteMatrix.matrixOp M) (ketBasis (Fin n) j)
  rw [show (matrixOp M) (ketBasis (Fin n) j) = ∑ k, M k j • ketBasis (Fin n) k by
    simp [matrixOp, Matrix.toLin_self]]
  simp_rw [hket]
  ext i
  have hlhs : ((∑ k, M k j • FiniteMatrix.ketPi k : FiniteHilbertSpace n) : Fin n → ℂ) i = M i j := by
    simp [FiniteMatrix.ketPi, Pi.single_apply]
  have hrhs : ((FiniteMatrix.matrixOp M (FiniteMatrix.ketPi j) : FiniteHilbertSpace n) : Fin n → ℂ) i =
      M i j := by
    rw [FiniteMatrix.matrixOp_apply_ket, Matrix.col_apply]
  exact hlhs.trans hrhs.symm

private theorem cblinfun_matrixOp_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (x : FiniteHilbertSpace n) :
    (matrixOp M x).ofLp = M *ᵥ x.ofLp := by
  rw [cblinfun_matrixOp_eq_finiteMatrix, FiniteMatrix.matrixOp_apply]

/-- Any positive-definite complex matrix `M : Matrix (Fin n) (Fin n) ℂ` induces a strictly
positive operator `matrixOp M` in `FiniteOperatorAlgebra n`. -/
theorem isStrictlyPositive_matrixOp_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosDef) :
    IsStrictlyPositive (matrixOp M : FiniteOperatorAlgebra n) := by
  rw [IsStrictlyPositive.iff_of_unital]
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.le_def, sub_zero, ContinuousLinearMap.isPositive_iff']
    have hsa : ContinuousLinearMap.adjoint (matrixOp M) = matrixOp M := by
      apply matrixOfOp_injective
      rw [matrixOfOp_adjoint, matrixOfOp_matrixOp, hM.isHermitian.eq]
    refine ⟨hsa, fun x => ?_⟩
    have hinner : ⟪matrixOp M x, x⟫_ℂ = star x.ofLp ⬝ᵥ M *ᵥ x.ofLp := by
      calc
        ⟪matrixOp M x, x⟫_ℂ
            = ⟪ContinuousLinearMap.adjoint (matrixOp M) x, x⟫_ℂ := by rw [hsa]
        _ = ⟪x, matrixOp M x⟫_ℂ := ContinuousLinearMap.adjoint_inner_left _ _ _
        _ = (matrixOp M x).ofLp ⬝ᵥ star x.ofLp := EuclideanSpace.inner_eq_star_dotProduct _ _
        _ = (M *ᵥ x.ofLp) ⬝ᵥ star x.ofLp := by rw [cblinfun_matrixOp_apply]
        _ = star x.ofLp ⬝ᵥ M *ᵥ x.ofLp := _root_.dotProduct_comm _ _
    rw [hinner]
    exact hM.posSemidef.dotProduct_mulVec_nonneg x.ofLp
  · obtain ⟨u, hu⟩ := hM.isUnit
    refine ⟨⟨matrixOp u.val, matrixOp (u⁻¹).val,
        by
          apply matrixOfOp_injective
          change matrixOfOp ((matrixOp u.val).comp (matrixOp (u⁻¹).val)) =
            matrixOfOp (ContinuousLinearMap.id ℂ (FinKetSpace (Fin n)))
          rw [matrixOfOp_comp, matrixOfOp_matrixOp, matrixOfOp_matrixOp, matrixOfOp_id]
          exact u.mul_inv,
        by
          apply matrixOfOp_injective
          change matrixOfOp ((matrixOp (u⁻¹).val).comp (matrixOp u.val)) =
            matrixOfOp (ContinuousLinearMap.id ℂ (FinKetSpace (Fin n)))
          rw [matrixOfOp_comp, matrixOfOp_matrixOp, matrixOfOp_matrixOp, matrixOfOp_id]
          exact u.inv_mul⟩, ?_⟩
    simpa using congrArg matrixOp hu

/-- Construct a normalized `FaithfulDensityOperator g` directly from `τ : SiegelUpperHalfSpace g`
(`g ≠ 0`) via `(Tr(opIm τ.val).re)⁻¹ • matrixOp (opIm τ.val)`. -/
def siegelDensityOfUpperHalfSpace {g : ℕ} [NeZero g] (τ : SiegelUpperHalfSpace g) :
    FaithfulDensityOperator g :=
  let Y := opIm τ.val
  let hY : Y.PosDef := siegelUpperHalfSpace_opIm_posDef τ
  let trRe : ℝ := Y.trace.re
  have htrPos : 0 < trRe := by
    have htrC : 0 < Y.trace := hY.trace_pos
    exact (RCLike.pos_iff.mp htrC).1
  { rho := (trRe⁻¹ : ℝ) • (matrixOp Y : FiniteOperatorAlgebra g)
    strictlyPositive :=
      IsStrictlyPositive.smul (inv_pos.mpr htrPos) (isStrictlyPositive_matrixOp_of_posDef hY)
    trace_one := by
      unfold finiteOperatorTrace
      rw [matrixOfOp_real_smul, matrixOfOp_matrixOp, Matrix.trace_smul, smul_eq_mul]
      have htr_real : Y.trace = (trRe : ℂ) := by
        have htrC : 0 < Y.trace := hY.trace_pos
        apply Complex.ext
        · rfl
        · exact (RCLike.pos_iff.mp htrC).2
      rw [htr_real]
      norm_cast
      exact inv_mul_cancel₀ htrPos.ne' }

/-- Every `D : FaithfulDensityOperator n` defines a `PosDef` imaginary-part operator
`opIm (Complex.I • matrixOfOp D.rho) = matrixOfOp D.rho` whose `opCayley` lies in the
operator Siegel disk; when `(matrixOfOp D.rho).IsSymm`, `Complex.I • matrixOfOp D.rho`
defines a point of `SiegelUpperHalfSpace n`. -/
theorem faithfulDensity_opIm_and_cayley {n : ℕ} (D : FaithfulDensityOperator n) :
    (matrixOfOp D.rho).PosDef ∧
      opIm (Complex.I • matrixOfOp D.rho) = matrixOfOp D.rho ∧
      (1 - (opCayley (Complex.I • matrixOfOp D.rho))ᴴ *
        opCayley (Complex.I • matrixOfOp D.rho)).PosDef := by
  have hPos : (matrixOfOp D.rho).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    have hHerm : (matrixOfOp D.rho).IsHermitian := by
      change (matrixOfOp D.rho)ᴴ = matrixOfOp D.rho
      rw [← matrixOfOp_adjoint]
      congr 1
      exact D.strictlyPositive.isSelfAdjoint
    refine ⟨hHerm, fun v hv => ?_⟩
    let xv : FinKetSpace (Fin n) := WithLp.toLp 2 v
    have hxv : xv ≠ 0 := by
      intro h
      apply hv
      ext i
      exact congrArg (fun f : FinKetSpace (Fin n) => f.ofLp i) h
    have hinner : ⟪xv, D.rho xv⟫_ℂ = star v ⬝ᵥ (matrixOfOp D.rho) *ᵥ v := by
      have hDop : D.rho = matrixOp (matrixOfOp D.rho) := (matrixOp_matrixOfOp D.rho).symm
      calc
        ⟪xv, D.rho xv⟫_ℂ = (D.rho xv).ofLp ⬝ᵥ star xv.ofLp :=
          EuclideanSpace.inner_eq_star_dotProduct _ _
        _ = (matrixOp (matrixOfOp D.rho) xv).ofLp ⬝ᵥ star v := by rw [← hDop]
        _ = (matrixOfOp D.rho *ᵥ v) ⬝ᵥ star v := by rw [cblinfun_matrixOp_apply]
        _ = star v ⬝ᵥ matrixOfOp D.rho *ᵥ v := _root_.dotProduct_comm _ _
    rw [← hinner]
    have hhalf_sq : D.rpow (1 / 2) * D.rpow (1 / 2) = D.rho := by
      rw [← D.rpow_add]
      norm_num
    have hhalf_sa : ContinuousLinearMap.adjoint (D.rpow (1 / 2)) = D.rpow (1 / 2) :=
      D.star_rpow (1 / 2)
    have hinner_sq : ⟪xv, D.rho xv⟫_ℂ = ⟪D.rpow (1 / 2) xv, D.rpow (1 / 2) xv⟫_ℂ := by
      calc
        ⟪xv, D.rho xv⟫_ℂ = ⟪xv, (D.rpow (1 / 2) * D.rpow (1 / 2)) xv⟫_ℂ := by rw [hhalf_sq]
        _ = ⟪xv, D.rpow (1 / 2) (D.rpow (1 / 2) xv)⟫_ℂ := rfl
        _ = ⟪ContinuousLinearMap.adjoint (D.rpow (1 / 2)) xv, D.rpow (1 / 2) xv⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
        _ = ⟪D.rpow (1 / 2) xv, D.rpow (1 / 2) xv⟫_ℂ := by rw [hhalf_sa]
    have hhalf_ne : D.rpow (1 / 2) xv ≠ 0 := by
      intro hz
      apply hxv
      have hinv : D.rpow (-(1 / 2)) * D.rpow (1 / 2) = 1 := by
        rw [← D.rpow_add]
        norm_num
      calc
        xv = (1 : FiniteOperatorAlgebra n) xv := rfl
        _ = (D.rpow (-(1 / 2)) * D.rpow (1 / 2)) xv := by rw [hinv]
        _ = D.rpow (-(1 / 2)) (D.rpow (1 / 2) xv) := rfl
        _ = D.rpow (-(1 / 2)) 0 := by rw [hz]
        _ = 0 := map_zero _
    have hnorm_pos : (0 : ℝ) < ‖D.rpow (1 / 2) xv‖ := norm_pos_iff.mpr hhalf_ne
    rw [hinner_sq, inner_self_eq_norm_sq_to_K]
    exact pow_pos ((RCLike.ofReal_pos (K := ℂ)).mpr hnorm_pos) 2
  have hIm : opIm (Complex.I • matrixOfOp D.rho) = matrixOfOp D.rho := by
    have hH : (Complex.I • matrixOfOp D.rho)ᴴ = -(Complex.I • matrixOfOp D.rho) := by
      simp [conjTranspose_smul, Complex.conj_I, hPos.isHermitian.eq]
    rw [opIm, hH, sub_neg_eq_add, ← two_smul ℂ, smul_smul, smul_smul]
    have h2i : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
    rw [mul_assoc, inv_mul_cancel₀ h2i, one_smul]
  refine ⟨hPos, hIm, ?_⟩
  have hdisk := opCayley_disk_posDef (Z := Complex.I • matrixOfOp D.rho) (by rw [hIm]; exact hPos)
  exact hdisk.1

/-- Construct a `SiegelUpperHalfSpace n` point `i • matrixOfOp D.rho` from any faithful
density operator `D` whose matrix representation is transpose-symmetric. -/
def pureImaginarySiegel_of_faithfulDensity {n : ℕ} (D : FaithfulDensityOperator n)
    (hSymm : (matrixOfOp D.rho).IsSymm) : SiegelUpperHalfSpace n :=
  siegelUpperHalfSpaceOfOpIm (Complex.I • matrixOfOp D.rho)
    (by simp [Matrix.IsSymm, Matrix.transpose_smul, hSymm.eq])
    (by
      rw [(faithfulDensity_opIm_and_cayley D).2.1]
      exact (faithfulDensity_opIm_and_cayley D).1)

/-- Conjugate a `FaithfulDensityOperator n` by a unitary operator `U : unitary (FiniteOperatorAlgebra n)`. -/
def unitaryConjugateDensity {n : ℕ} (D : FaithfulDensityOperator n)
    (U : unitary (FiniteOperatorAlgebra n)) : FaithfulDensityOperator n where
  rho := U.1 * D.rho * star U.1
  strictlyPositive := by
    have hU : IsUnit U.1 :=
      ⟨⟨U.1, star U.1, Unitary.coe_mul_star_self U, Unitary.coe_star_mul_self U⟩, rfl⟩
    exact hU.isStrictlyPositive_star_right_conjugate_iff.mpr D.strictlyPositive
  trace_one := by
    calc
      finiteOperatorTrace (U.1 * D.rho * star U.1)
          = finiteOperatorTrace (star U.1 * (U.1 * D.rho)) :=
              finiteOperatorTrace_mul_comm (U.1 * D.rho) (star U.1)
      _ = finiteOperatorTrace ((star U.1 * U.1) * D.rho) := by rw [mul_assoc]
      _ = finiteOperatorTrace (1 * D.rho) := by rw [Unitary.coe_star_mul_self]
      _ = 1 := by rw [one_mul]; exact D.trace_one

/-- Unitary congruence covariance of `D.kuboMoriPairing` on the full noncommutative operator algebra. -/
theorem kuboMoriPairing_unitary_congruence {n : ℕ} (D : FaithfulDensityOperator n)
    (U : unitary (FiniteOperatorAlgebra n)) (A B : FiniteOperatorAlgebra n) :
    (unitaryConjugateDensity D U).kuboMoriPairing (U.1 * A * star U.1) (U.1 * B * star U.1) =
      D.kuboMoriPairing A B := by
  let φ := Unitary.conjStarAlgAut ℂ (FiniteOperatorAlgebra n) U
  have hφ_apply : ∀ X : FiniteOperatorAlgebra n, φ X = U.1 * X * star U.1 := fun _ => rfl
  have hrpow : ∀ s : ℝ, (unitaryConjugateDensity D U).rpow s = U.1 * D.rpow s * star U.1 := by
    intro s
    have hnonneg_conj : (0 : FiniteOperatorAlgebra n) ≤ φ.toStarAlgHom D.rho :=
      (unitaryConjugateDensity D U).strictlyPositive.nonneg
    have hzero : (0 : ℝ) ∉ spectrum ℝ D.rho :=
      spectrum.zero_notMem ℝ D.strictlyPositive.isUnit
    have hcont : ContinuousOn (fun x : ℝ => x ^ s) (spectrum ℝ D.rho) :=
      ContinuousOn.rpow_const (f := id) continuousOn_id
        (fun x hx => Or.inl (ne_of_mem_of_not_mem hx hzero))
    have hφ_cont : Continuous (φ.toStarAlgHom :
        FiniteOperatorAlgebra n →⋆ₐ[ℂ] FiniteOperatorAlgebra n) :=
      (continuous_const.mul continuous_id).mul continuous_const
    change CFC.rpow (φ.toStarAlgHom D.rho) s = φ.toStarAlgHom (CFC.rpow D.rho s)
    rw [CFC.rpow_eq_pow, CFC.rpow_eq_pow,
      CFC.rpow_eq_cfc_real hnonneg_conj,
      CFC.rpow_eq_cfc_real D.strictlyPositive.nonneg]
    exact (StarAlgHom.map_cfc (R := ℝ) φ.toStarAlgHom (fun x : ℝ => x ^ s) D.rho
      hcont hφ_cont D.strictlyPositive.isSelfAdjoint
      (unitaryConjugateDensity D U).strictlyPositive.isSelfAdjoint).symm
  have hint : ∀ s : ℝ,
      (unitaryConjugateDensity D U).kuboMoriIntegrand (U.1 * A * star U.1) (U.1 * B * star U.1) s =
        D.kuboMoriIntegrand A B s := by
    intro s
    unfold FaithfulDensityOperator.kuboMoriIntegrand
    rw [hrpow s, hrpow (1 - s)]
    have hstarA : star (U.1 * A * star U.1) = U.1 * star A * star U.1 := by
      simp [StarMul.star_mul, mul_assoc]
    rw [hstarA]
    have hUU : star U.1 * U.1 = 1 := Unitary.coe_star_mul_self U
    have hconj_mul :
        (U.1 * D.rpow s * star U.1) * (U.1 * star A * star U.1) *
            (U.1 * D.rpow (1 - s) * star U.1) * (U.1 * B * star U.1) =
          U.1 * (D.rpow s * star A * D.rpow (1 - s) * B) * star U.1 := by
      calc
        (U.1 * D.rpow s * star U.1) * (U.1 * star A * star U.1) *
              (U.1 * D.rpow (1 - s) * star U.1) * (U.1 * B * star U.1)
            = U.1 * D.rpow s * (star U.1 * U.1) * star A * (star U.1 * U.1) *
                D.rpow (1 - s) * (star U.1 * U.1) * B * star U.1 := by
                  simp only [mul_assoc]
        _ = U.1 * (D.rpow s * star A * D.rpow (1 - s) * B) * star U.1 := by
              rw [hUU]
              simp only [mul_one, mul_assoc]
    rw [hconj_mul]
    calc
      finiteOperatorTrace (U.1 * (D.rpow s * star A * D.rpow (1 - s) * B) * star U.1)
          = finiteOperatorTrace (star U.1 * (U.1 * (D.rpow s * star A * D.rpow (1 - s) * B))) :=
              finiteOperatorTrace_mul_comm _ _
      _ = finiteOperatorTrace ((star U.1 * U.1) * (D.rpow s * star A * D.rpow (1 - s) * B)) := by
              rw [← mul_assoc (star U.1) U.1 _]
      _ = finiteOperatorTrace (D.rpow s * star A * D.rpow (1 - s) * B) := by
              rw [hUU, one_mul]
  unfold FaithfulDensityOperator.kuboMoriPairing
  exact intervalIntegral.integral_congr (fun s _ => hint s)

/-- Unitary congruence covariance of `FiniteBKMDiracMetricReadout.diracBKMMetricReadout` at `n = 16`. -/
theorem diracBKMMetricReadout_unitary_congruence
    (D : FaithfulDensityOperator 16)
    (U : unitary (FiniteOperatorAlgebra 16))
    (A B : FiniteOperatorAlgebra 16)
    (hD : Continuous D.rpow)
    (hUD : Continuous (unitaryConjugateDensity D U).rpow) :
    diracBKMMetricReadout (unitaryConjugateDensity D U) (U.1 * A * star U.1) (U.1 * B * star U.1) =
      diracBKMMetricReadout D A B := by
  rw [← kuboMoriPairing_eq_diracBKMMetricReadout (unitaryConjugateDensity D U)
      (U.1 * A * star U.1) (U.1 * B * star U.1) hUD,
    ← kuboMoriPairing_eq_diracBKMMetricReadout D A B hD]
  exact kuboMoriPairing_unitary_congruence D U A B

/-- Pairing `ApolloniusOperatorConnection` (lifted Cartan connection in `FiniteOperatorAlgebra 2`)
versus noncommuting `(σPlus, σMinus)` connection with `BipolarBKMOperatorConnectionReadout`:
the Cartan connection has vanishing BKM curvature probe, whereas `(σPlus, σMinus)` has strictly
positive BKM curvature probe. -/
theorem apollonius_cartan_vs_noncomm_bkm_readout
    (D : FaithfulDensityOperator 2) (hD : Continuous D.rpow)
    (s : ApolloniusPoint) (u v : ℂ) :
    let K_cartan_u := matrixOp (operatorConnectionAt s u)
    let K_cartan_v := matrixOp (operatorConnectionAt s v)
    bkmProbeReadout D hD (K_cartan_u * K_cartan_v - K_cartan_v * K_cartan_u)
        (wedge (finiteOperatorConnection K_cartan_u K_cartan_v)
          (finiteOperatorConnection K_cartan_u K_cartan_v)) etaTangent thetaTangent = 0 ∧
      0 < bkmProbeReadout D hD
        (matrixOp σPlus * matrixOp σMinus - matrixOp σMinus * matrixOp σPlus)
        (wedge (finiteOperatorConnection (matrixOp σPlus) (matrixOp σMinus))
          (finiteOperatorConnection (matrixOp σPlus) (matrixOp σMinus)))
        etaTangent thetaTangent := by
  dsimp only
  constructor
  · have hcomm : matrixOp (operatorConnectionAt s u) * matrixOp (operatorConnectionAt s v) =
        matrixOp (operatorConnectionAt s v) * matrixOp (operatorConnectionAt s u) := by
      have hm : operatorConnectionAt s u * operatorConnectionAt s v =
          operatorConnectionAt s v * operatorConnectionAt s u := by
        rw [operatorConnectionAt_apply, operatorConnectionAt_apply]
        simp only [smul_mul_assoc, mul_smul_comm]
        rw [smul_comm]
      apply matrixOfOp_injective
      change matrixOfOp ((matrixOp _).comp (matrixOp _)) =
        matrixOfOp ((matrixOp _).comp (matrixOp _))
      rw [matrixOfOp_comp, matrixOfOp_comp, matrixOfOp_matrixOp, matrixOfOp_matrixOp, hm]
    rw [bkm_connection_curvature_coordinate, hcomm, sub_self, map_zero]
  · rw [bkm_connection_curvature_coordinate, D.bkmRealBilinForm_self_pos_iff hD,
      sub_ne_zero]
    intro h
    have hm := congrArg matrixOfOp h
    change matrixOfOp ((matrixOp σPlus).comp (matrixOp σMinus)) =
      matrixOfOp ((matrixOp σMinus).comp (matrixOp σPlus)) at hm
    rw [matrixOfOp_comp, matrixOfOp_comp, matrixOfOp_matrixOp, matrixOfOp_matrixOp] at hm
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hm
    simp [σPlus, σMinus, Matrix.mul_apply, Fin.sum_univ_two] at h00

end InfoGeometry.Modular.OperatorCayleyLogitApollonianBKMBridge

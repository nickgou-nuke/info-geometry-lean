/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras
import InfoGeometry.Orthogonal.O55RelativisticSubalgebras
import InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction
import InfoGeometry.Canonical.KillingKostantPart1CartanSpin
import InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.Lie.G2SO44SO55LieInclusionBridge
import InfoGeometry.Lie.KreinCl44SplitG2DerivationPosetSynthesis
import InfoGeometry.Lie.KreinCl44TrialityBottCayleyClosure
import InfoGeometry.Algebra.H3ZornCubicOperatorGeometry
import InfoGeometry.Algebra.H3ZornReducedStructureLieAlgebra
import InfoGeometry.Canonical.H3ZornPeirce0SO55
import InfoGeometry.Algebra.RubenthalerE6Octonions

/-!
# Full `so(5,5)` Subalgebra Hierarchy, Cartan Spin Coincidences, Split `G₂`, Triality, and `E₆(6)` 3-Grading

This module organizes the complete subalgebra lattice inside `so(5,5)` (`so55KreinLieSubalgebra`)
and its exceptional extension into `e₆(6)` (`h3zornCubicStabilizer`), reusing existing repo owners:

1. **Conformal / Poincaré / Lorentz Chain (`so(1,3) ≤ iso(1,3) ≤ so(4,2) ≤ so(5,5)`):**
   Connects `so13LorentzSubalgebra`, `iso13Subalgebra`, and `so24Subalgebra` (`so42InSo55`) with
   the `sl(2, ℂ) ≃ so(3, 1)` Cartan spin isomorphism.
2. **AdS₅ / 5-Graded Superalgebra Chain (`so(3,2) ≤ so(5,5)`):**
   Constructs `so32InSo55` (`finrank = 10`), proves `sp(4, ℝ) ≃ so(3, 2)`, and bridges to the
   5-graded `4 | 2 | 4` module `so55Submodule` and `FiveGradedSplit55TripotentAndSuperPoincare`.
3. **Additional Subalgebras & All 5 Cartan Low-Rank Spin Coincidences:**
   Constructs `so41InSo55` (`10`), `so33InSo55` (`15`), `sl4Lie_equiv_so33`, and packages all five
   Cartan low-rank spin coincidences (`sl(2,ℝ)≃so(2,1)`, `sl(2,ℂ)≃so(3,1)`, `sp(4,ℝ)≃so(3,2)`,
   `sl(4,ℝ)≃so(3,3)`, `su(2,2)≃so(4,2)`) in `CartanLowRankSpinCoincidences` (with `Inhabited`).
4. **Split `G₂(2) ≤ so(4,3) ≤ so(4,4) ≤ so(5,5)`:**
   Constructs `so43InSo55` (`21`), `so43_le_so44`, and `splitG2InSo43` (`14`) via `g2RhoVec8LieHom`.
5. **Triality `S₃` Action on `so(4,4) ≤ so(5,5)`:**
   Transports `trialitySigma3`, `trialityTau3`, `gamma44CommutantEquivProdMat8`, and
   `RubenthalerE6.TrialityPermutation` onto `so44InSo55`.
6. **`so(5,5) ⊕ ℝ ≤ E₆(6)` 3-Grading (`16 ⊕ 46 ⊕ 16 = 78`):**
   Constructs `so55PlusR_in_E66` and `so55InE66` inside `h3zornCubicStabilizer`, proves the
   peirce-`e₁` 3-grading `16 ⊕ 46 ⊕ 16 = 78`, and acts on `H3ZornPeirce0SO55`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Orthogonal.O55SubalgebraHierarchy

open Matrix
open InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras
open InfoGeometry.Lie.Pin55NondegenerateKreinBridge
open InfoGeometry.Orthogonal.O55RelativisticSubalgebras
open InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction
open InfoGeometry.Canonical.O55Representation
open InfoGeometry.Canonical.KillingKostantCayleySiegelBridge
open InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies
open InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame
open InfoGeometry.Lie.G2SO44SO55LieInclusionBridge
open InfoGeometry.Lie.KreinCl44SplitG2DerivationPosetSynthesis
open InfoGeometry.Lie.KreinCl44TrialityBottCayleyClosure
open InfoGeometry.Algebra
open InfoGeometry.Algebra.H3Zorn
open InfoGeometry.Algebra.SplitAlbertStructureOperators
open InfoGeometry.Canonical.H3ZornBasis
open InfoGeometry.Canonical.H3ZornF4PeirceTrialitySplit
open InfoGeometry.Canonical.H3ZornPeirce0SO55
open InfoGeometry.Algebra.RubenthalerE6

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ## Helper: Signature-aware `soBlockSubalgebra` dimension and `finrank_skewAdjoint_one_n` -/

section Helpers

private theorem finrank_skewAdjoint_one_n (n : ℕ) :
    Module.finrank ℝ (skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin n) (Fin n) ℝ)) =
      Fintype.card (skewUpperPair n) :=
  Module.finrank_eq_card_basis (skewUpperBasis n)

private theorem card_skewUpperPair_6 : Fintype.card (skewUpperPair 6) = 15 := by decide
private theorem card_skewUpperPair_7 : Fintype.card (skewUpperPair 7) = 21 := by decide
private theorem card_skewUpperPair_8 : Fintype.card (skewUpperPair 8) = 28 := by decide

private theorem finrank_eta_skew {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, s i * s i = 1) :
    Module.finrank ℝ (skewAdjointMatricesLieSubalgebra (Matrix.diagonal s)) =
      Fintype.card (skewUpperPair n) := by
  rw [LinearEquiv.finrank_eq (skewDiagonalEquivSkewOne s hs), finrank_skewAdjoint_one_n]

private theorem sl_mem_iff {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    A ∈ LieAlgebra.SpecialLinear.sl (Fin n) R ↔ Matrix.trace A = 0 :=
  Iff.rfl

private theorem matrix_eq_of_mulVec_eq {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    (h : ∀ v : Fin n → ℝ, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  have hv := congrFun (h (Pi.single j (1 : ℝ))) i
  simpa [Matrix.mulVec_single] using hv

private theorem finrank_sl_n_aux (n : ℕ) (hn : 0 < n) :
    Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin n) ℝ) = n * n - 1 := by
  let trMap : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := Matrix.trace_smul }
  have hker : LinearMap.ker trMap = (LieAlgebra.SpecialLinear.sl (Fin n) ℝ).toSubmodule := by
    ext A; simp [trMap, sl_mem_iff]
  have hsurj : LinearMap.range trMap = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    refine ⟨Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ r, ?_⟩
    simp [trMap, Matrix.trace, Matrix.diag, Matrix.single_apply]
  have hnd := LinearMap.finrank_range_add_finrank_ker trMap
  rw [hker, hsurj, finrank_top, Module.finrank_self, Module.finrank_matrix,
    Module.finrank_self, Fintype.card_fin, mul_one] at hnd
  have h1 : Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin n) ℝ).toSubmodule + 1 = n * n := by
    have : 1 ≤ n * n := Nat.mul_pos hn hn
    linarith
  exact Nat.eq_sub_of_add_eq h1

private theorem skew_of_bilin {n : ℕ} (D M : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ u v : Fin n → ℝ,
      dotProduct (M *ᵥ u) (D *ᵥ v) + dotProduct u (D *ᵥ (M *ᵥ v)) = 0) :
    Mᵀ * D + D * M = 0 := by
  ext i j
  have hij := h (Pi.single i 1) (Pi.single j 1)
  have h1 : dotProduct (M *ᵥ Pi.single i 1) (D *ᵥ Pi.single j 1) = (Mᵀ * D) i j := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have h2 : dotProduct (Pi.single i (1 : ℝ)) (D *ᵥ (M *ᵥ Pi.single j 1)) = (D * M) i j := by
    rw [Matrix.mulVec_mulVec]
    simp [dotProduct, Matrix.mulVec, Pi.single_apply, Matrix.mul_apply]
  rw [Matrix.add_apply, ← h1, ← h2]
  exact hij

end Helpers

/-! ## Section 1: Conformal / Poincaré / Lorentz Chain `so(1,3) ≤ iso(1,3) ≤ so(4,2) ≤ so(5,5)` -/

section ConformalChain

/-- Conformal algebra `so(4,2) ≤ so(5,5)` realized by `O55RelativisticSubalgebras.so24Subalgebra`
(`S24 = {0, 1, 5, 7, 8, 9}`, 2 positive + 4 negative directions, `finrank = 15`). -/
abbrev so42InSo55 : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) := so24Subalgebra

theorem so42InSo55_le_so55 : so42InSo55 ≤ so55KreinLieSubalgebra := so24Subalgebra_le_so55

theorem finrank_so42InSo55 : Module.finrank ℝ so42InSo55 = 15 := so24_finrank

theorem iso31_le_so42InSo55 : iso13Subalgebra ≤ so42InSo55 := iso13Subalgebra_le_so24

theorem finrank_iso31 : Module.finrank ℝ iso13Subalgebra = 10 := iso13Subalgebra_finrank

theorem so31_le_iso31 : so13LorentzSubalgebra ≤ iso13Subalgebra := by
  intro X hX
  change X ∈ (so13LorentzSubalgebra : Submodule ℝ (Matrix (Fin 10) (Fin 10) ℝ)) ⊔
    (minkowskiTransSubalgebra : Submodule ℝ (Matrix (Fin 10) (Fin 10) ℝ))
  exact (le_sup_left : (so13LorentzSubalgebra : Submodule ℝ (Matrix (Fin 10) (Fin 10) ℝ)) ≤ _) hX

theorem finrank_so31 : Module.finrank ℝ so13LorentzSubalgebra = 6 := so13LorentzSubalgebra_finrank

/-- Real Lie algebra `sl(2, ℂ)` of traceless `2 × 2` complex matrices. -/
def sl2CLieReal : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {X | Matrix.trace X = 0}
  zero_mem' := Matrix.trace_zero _ _
  add_mem' := fun {X Y} hX hY => by
    change Matrix.trace (X + Y) = 0
    rw [Matrix.trace_add, hX, hY, add_zero]
  smul_mem' := fun c {X} hX => by
    change Matrix.trace (c • X) = 0
    rw [Matrix.trace_smul, hX, smul_zero]
  lie_mem' := fun {X Y} _ _ => by
    change Matrix.trace (X * Y - Y * X) = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- `(1,3)` Lorentz diagonal metric `diag(1, -1, -1, -1)` matching `minkowskiQuadForm`. -/
def sign13 : Fin 4 → ℝ := ![1, -1, -1, -1]
def eta13Mat4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal sign13

/-- Infinitesimal `(1,3)` Lorentz matrix of `X ∈ sl(2, ℂ)`:
`v ↦ hermitianCoords (X * minkowskiHermitian v + minkowskiHermitian v * Xᴴ)`. -/
def sl2cLorentzInfMat (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    hermitianCoords (X * minkowskiHermitian (Pi.single j 1) +
      minkowskiHermitian (Pi.single j 1) * Xᴴ) i

private theorem sl2c_action_hermitian (X : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 4 → ℝ) :
    (X * minkowskiHermitian v + minkowskiHermitian v * Xᴴ).IsHermitian := by
  change (X * minkowskiHermitian v + minkowskiHermitian v * Xᴴ)ᴴ =
    X * minkowskiHermitian v + minkowskiHermitian v * Xᴴ
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, (minkowskiHermitian_isHermitian v).eq, add_comm]

private theorem sl2c_inf_apply_vec (X : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 4 → ℝ) :
    sl2cLorentzInfMat X *ᵥ v =
      hermitianCoords (X * minkowskiHermitian v + minkowskiHermitian v * Xᴴ) := by
  have hv : v = ∑ j : Fin 4, v j • Pi.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  ext i
  simp only [Matrix.mulVec, dotProduct, sl2cLorentzInfMat, Matrix.of_apply]
  have hlin : (∑ j : Fin 4, (hermitianCoords (X * minkowskiHermitian (Pi.single j 1) +
      minkowskiHermitian (Pi.single j 1) * Xᴴ) i) * v j) =
      hermitianCoords (X * minkowskiHermitian (∑ j : Fin 4, v j • Pi.single j 1) +
        minkowskiHermitian (∑ j : Fin 4, v j • Pi.single j 1) * Xᴴ) i := by
    have hmh : minkowskiHermitian (∑ j : Fin 4, v j • Pi.single j 1) =
        ∑ j : Fin 4, (v j : ℂ) • minkowskiHermitian (Pi.single j 1) := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [minkowskiHermitian, Fin.sum_univ_four, Pi.single_apply] <;> ring
    rw [hmh, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
    simp_rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
    fin_cases i <;>
      simp [hermitianCoords, Fin.sum_univ_four] <;> ring
  rw [hlin, ← hv]

private theorem sl2c_action_skew_eta13 {X : Matrix (Fin 2) (Fin 2) ℂ}
    (htr : X.trace = 0) :
    (sl2cLorentzInfMat X)ᵀ * eta13Mat4 + eta13Mat4 * sl2cLorentzInfMat X = 0 := by
  have hx11 : X 1 1 = -(X 0 0) := by
    have h := htr
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at h
    exact eq_neg_of_add_eq_zero_right h
  apply skew_of_bilin
  intro u v
  have hbil : dotProduct (sl2cLorentzInfMat X *ᵥ u) (eta13Mat4 *ᵥ v) + dotProduct u (eta13Mat4 *ᵥ (sl2cLorentzInfMat X *ᵥ v)) = 0 := by
    rw [sl2c_inf_apply_vec, sl2c_inf_apply_vec]
    simp [dotProduct, eta13Mat4, sign13, Matrix.mulVec, Matrix.diagonal_apply, hermitianCoords,
      minkowskiHermitian, Matrix.add_apply, Matrix.mul_apply, Matrix.vecMul,
      Matrix.conjTranspose_apply, Fin.sum_univ_four, Fin.sum_univ_two, hx11,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  exact hbil

private theorem sl2c_inf_lie {X Y : Matrix (Fin 2) (Fin 2) ℂ} :
    sl2cLorentzInfMat (X * Y - Y * X) =
      sl2cLorentzInfMat X * sl2cLorentzInfMat Y - sl2cLorentzInfMat Y * sl2cLorentzInfMat X := by
  apply matrix_eq_of_mulVec_eq
  intro v
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    sl2c_inf_apply_vec, sl2c_inf_apply_vec, sl2c_inf_apply_vec,
    sl2c_inf_apply_vec, sl2c_inf_apply_vec]
  rw [minkowskiHermitian_hermitianCoords (sl2c_action_hermitian Y v),
    minkowskiHermitian_hermitianCoords (sl2c_action_hermitian X v)]
  have hXY : (X * Y - Y * X) * minkowskiHermitian v +
      minkowskiHermitian v * (X * Y - Y * X)ᴴ =
      (X * (Y * minkowskiHermitian v + minkowskiHermitian v * Yᴴ) +
        (Y * minkowskiHermitian v + minkowskiHermitian v * Yᴴ) * Xᴴ) -
      (Y * (X * minkowskiHermitian v + minkowskiHermitian v * Xᴴ) +
        (X * minkowskiHermitian v + minkowskiHermitian v * Xᴴ) * Yᴴ) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    noncomm_ring
  rw [hXY]
  ext i; fin_cases i <;> simp [hermitianCoords] <;> ring

private theorem sl2c_inf_inj {X : Matrix (Fin 2) (Fin 2) ℂ}
    (htr : X.trace = 0) (h0 : sl2cLorentzInfMat X = 0) : X = 0 := by
  have hx11 : X 1 1 = -(X 0 0) := by
    have h := htr; simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at h
    exact eq_neg_of_add_eq_zero_right h
  have hcol (j : Fin 4) (i : Fin 4) : sl2cLorentzInfMat X i j = 0 := by rw [h0]; rfl
  have c30 := hcol 0 3; have c21 := hcol 1 2
  have c01 := hcol 1 0; have c31 := hcol 1 3
  have c02 := hcol 2 0; have c32 := hcol 2 3
  simp only [sl2cLorentzInfMat, Matrix.of_apply, hermitianCoords, minkowskiHermitian,
    Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hx11,
    Complex.star_def, Pi.single_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im] at c30 c21 c01 c31 c02 c32
  norm_num at c30 c21 c01 c31 c02 c32
  have h00_re : (X 0 0).re = 0 := by linarith
  have h00_im : (X 0 0).im = 0 := by linarith
  have h00 : X 0 0 = 0 := Complex.ext h00_re h00_im
  have h01_re : (X 0 1).re = 0 := by linarith
  have h01_im : (X 0 1).im = 0 := by linarith
  have h01 : X 0 1 = 0 := Complex.ext h01_re h01_im
  have h10_re : (X 1 0).re = 0 := by linarith
  have h10_im : (X 1 0).im = 0 := by linarith
  have h10 : X 1 0 = 0 := Complex.ext h10_re h10_im
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, hx11]

private theorem hermitianCoords_add (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    hermitianCoords (A + B) = hermitianCoords A + hermitianCoords B := by
  ext i; fin_cases i <;> simp [hermitianCoords] <;> ring

private theorem hermitianCoords_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    hermitianCoords ((c : ℂ) • A) = c • hermitianCoords A := by
  ext i; fin_cases i <;> simp [hermitianCoords] <;> ring

/-- Lie algebra isomorphism `sl(2, ℂ) ≃ₗ⁅ℝ⁆ so(1,3)` (`eta13Mat4`). -/
def sl2cLie_equiv_so13 :
    sl2CLieReal ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta13Mat4 := by
  let f : sl2CLieReal →ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta13Mat4 :=
    { toFun := fun X => ⟨sl2cLorentzInfMat X.1, (mem_skewAdjoint_iff_add_eq_zero eta13Mat4 _).mpr
        (sl2c_action_skew_eta13 X.2)⟩
      map_add' := fun X Y => by
        apply Subtype.ext
        change sl2cLorentzInfMat (X.1 + Y.1) = sl2cLorentzInfMat X.1 + sl2cLorentzInfMat Y.1
        apply matrix_eq_of_mulVec_eq; intro v
        rw [Matrix.add_mulVec, sl2c_inf_apply_vec, sl2c_inf_apply_vec, sl2c_inf_apply_vec,
          Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
        have hre : (X.1 * minkowskiHermitian v + Y.1 * minkowskiHermitian v) +
            (minkowskiHermitian v * X.1ᴴ + minkowskiHermitian v * Y.1ᴴ) =
            (X.1 * minkowskiHermitian v + minkowskiHermitian v * X.1ᴴ) +
            (Y.1 * minkowskiHermitian v + minkowskiHermitian v * Y.1ᴴ) := by abel
        rw [hre, hermitianCoords_add]
      map_smul' := fun c X => by
        apply Subtype.ext
        change sl2cLorentzInfMat ((c : ℝ) • X.1) = c • sl2cLorentzInfMat X.1
        apply matrix_eq_of_mulVec_eq; intro v
        rw [Matrix.smul_mulVec, sl2c_inf_apply_vec, sl2c_inf_apply_vec]
        have hcs : ((c : ℝ) • X.1)ᴴ = (c : ℂ) • X.1ᴴ := by
          ext a b; simp [Matrix.conjTranspose_apply]
        change hermitianCoords ((c : ℂ) • X.1 * _ + _ * ((c : ℝ) • X.1)ᴴ) = _
        rw [hcs, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hermitianCoords_smul]
      map_lie' := fun {X Y} => by
        apply Subtype.ext
        exact sl2c_inf_lie }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    apply Subtype.ext
    exact sl2c_inf_inj X.2 (congrArg Subtype.val hX)
  have hfin_src : Module.finrank ℝ sl2CLieReal = 6 := by
    -- Basis of sl(2, C) over R: {H, iH, E, iE, F, iF} via Fin 3 -> C
    let e : (Fin 3 → ℂ) ≃ₗ[ℝ] sl2CLieReal :=
      { toFun := fun z => ⟨!![z 0, z 1; z 2, -z 0], by
          change Matrix.trace !![z 0, z 1; z 2, -z 0] = 0
          simp [Matrix.trace, Fin.sum_univ_two]⟩
        invFun := fun X => ![X.1 0 0, X.1 0 1, X.1 1 0]
        left_inv := fun z => by ext k; fin_cases k <;> rfl
        right_inv := fun X => by
          apply Subtype.ext; ext i j
          have htr : X.1.trace = 0 := X.2
          have h11 : X.1 1 1 = -(X.1 0 0) := by
            simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at htr
            exact eq_neg_of_add_eq_zero_right htr
          fin_cases i <;> fin_cases j <;> simp [h11]
        map_add' := fun z w => by
          apply Subtype.ext
          change !![(z + w) 0, (z + w) 1; (z + w) 2, -(z + w) 0] =
            !![z 0, z 1; z 2, -z 0] + !![w 0, w 1; w 2, -w 0]
          ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
        map_smul' := fun c z => by
          apply Subtype.ext
          change !![(c • z) 0, (c • z) 1; (c • z) 2, -(c • z) 0] =
            (c : ℂ) • !![z 0, z 1; z 2, -z 0]
          ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] }
    rw [← LinearEquiv.finrank_eq e, Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
  have hfin_tgt : Module.finrank ℝ (skewAdjointMatricesLieSubalgebra eta13Mat4) = 6 := by
    have hcard : Fintype.card (skewUpperPair 4) = 6 := by decide
    have hs : ∀ i : Fin 4, sign13 i * sign13 i = 1 := fun i => by fin_cases i <;> simp [sign13]
    rw [eta13Mat4, finrank_eta_skew sign13 hs, hcard]
  exact LieEquiv.ofBijective f (LinearEquiv.ofInjectiveOfFinrankEq f.toLinearMap hinj
    (hfin_src.trans hfin_tgt.symm)).bijective

/-- Lie algebra isomorphism `sl(2, ℂ) ≃ₗ⁅ℝ⁆ so(3,1)` (`eta31Mat4`). -/
def sl2cLie_equiv_so31 :
    sl2CLieReal ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta31Mat4 :=
  let perm : skewAdjointMatricesLieSubalgebra eta13Mat4 ≃ₗ⁅ℝ⁆
      skewAdjointMatricesLieSubalgebra eta31Mat4 :=
    let σ := Equiv.swap (0 : Fin 4) 3
    { toFun := fun A => ⟨Matrix.reindex σ σ A.1, by
        rw [mem_skewAdjoint_iff_add_eq_zero]
        have hA := (mem_skewAdjoint_iff_add_eq_zero eta13Mat4 A.1).mp A.2
        have heta : Matrix.reindex σ σ eta13Mat4 = -eta31Mat4 := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.reindex_apply, σ, Equiv.swap_apply_def,
              eta13Mat4, sign13, eta31Mat4, sign31]
        have hcon := congrArg (Matrix.reindexAlgEquiv ℝ ℝ σ) hA
        simp only [map_add, map_mul, map_zero] at hcon
        have hT : Matrix.reindexAlgEquiv ℝ ℝ σ A.1ᵀ = (Matrix.reindex σ σ A.1)ᵀ := by
          ext i j; simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply]
        have hE : Matrix.reindexAlgEquiv ℝ ℝ σ eta13Mat4 = -eta31Mat4 := heta
        rw [hT, hE, Matrix.mul_neg, Matrix.neg_mul, ← neg_add, neg_eq_zero] at hcon
        exact hcon⟩
      invFun := fun B => ⟨Matrix.reindex σ.symm σ.symm B.1, by
        rw [mem_skewAdjoint_iff_add_eq_zero]
        have hB := (mem_skewAdjoint_iff_add_eq_zero eta31Mat4 B.1).mp B.2
        have heta : Matrix.reindex σ.symm σ.symm eta31Mat4 = -eta13Mat4 := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.reindex_apply, σ, Equiv.swap_apply_def,
              eta13Mat4, sign13, eta31Mat4, sign31]
        have hcon := congrArg (Matrix.reindexAlgEquiv ℝ ℝ σ.symm) hB
        simp only [map_add, map_mul, map_zero] at hcon
        have hT : Matrix.reindexAlgEquiv ℝ ℝ σ.symm B.1ᵀ = (Matrix.reindex σ.symm σ.symm B.1)ᵀ := by
          ext i j; simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply]
        have hE : Matrix.reindexAlgEquiv ℝ ℝ σ.symm eta31Mat4 = -eta13Mat4 := heta
        rw [hT, hE, Matrix.mul_neg, Matrix.neg_mul, ← neg_add, neg_eq_zero] at hcon
        exact hcon⟩
      left_inv := fun A => by apply Subtype.ext; ext i j; simp [Matrix.reindex_apply]
      right_inv := fun B => by apply Subtype.ext; ext i j; simp [Matrix.reindex_apply]
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl
      map_lie' := fun {A B} => by
        apply Subtype.ext
        change Matrix.reindexAlgEquiv ℝ ℝ σ (A.1 * B.1 - B.1 * A.1) =
          Matrix.reindexAlgEquiv ℝ ℝ σ A.1 * Matrix.reindexAlgEquiv ℝ ℝ σ B.1 -
          Matrix.reindexAlgEquiv ℝ ℝ σ B.1 * Matrix.reindexAlgEquiv ℝ ℝ σ A.1
        simp [map_sub, map_mul] }
  sl2cLie_equiv_so13.trans perm

end ConformalChain

/-! ## Section 2: `so(3,2) ≤ so(5,5)`, `sp(4, ℝ) ≃ so(3,2)`, and 5-Graded Super-Poincaré Bridge -/

section AdS5AndFiveGradedBridge

/-- Support `S32 = {0, 1, 2, 5, 6}`: 3 positive (`+1`) and 2 negative (`-1`) indices. -/
def S32 : Finset (Fin 10) := {0, 1, 2, 5, 6}

/-- `so(3,2) ≤ so55KreinLieSubalgebra` (`finrank = 10`). -/
def so32InSo55 : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) :=
  soBlockSubalgebra S32

theorem so32InSo55_le_so55 : so32InSo55 ≤ so55KreinLieSubalgebra :=
  soBlockSubalgebra_le_so55 S32

theorem finrank_so32InSo55 : Module.finrank ℝ so32InSo55 = 10 := by
  rw [so32InSo55, soBlockSubalgebra_finrank]
  decide

/-- Real symplectic Lie algebra `sp(4, ℝ)` preserving `sp4Omega`. -/
abbrev sp4LieSubalgebra : LieSubalgebra ℝ (Matrix (Fin 4) (Fin 4) ℝ) :=
  skewAdjointMatricesLieSubalgebra sp4Omega

private theorem sp4Omega_transpose_eq_neg : sp4Omegaᵀ = -sp4Omega := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sp4Omega]

private theorem sp4Omega_sq_eq_neg_one : sp4Omega * sp4Omega = -1 := sp4Omega_sq

theorem finrank_sp4LieSubalgebra : Module.finrank ℝ sp4LieSubalgebra = 10 := by
  -- `X ∈ sp(4, ℝ) ↔ sp4Omega * X` is symmetric! Symmetric 4×4 matrices have dimension 4*5/2 = 10.
  let sym4 := {M : Matrix (Fin 4) (Fin 4) ℝ // Mᵀ = M}
  let sym4Mod : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) :=
    { carrier := {M | Mᵀ = M}
      zero_mem' := Matrix.transpose_zero
      add_mem' := fun {A B} hA hB => by
        change (A + B)ᵀ = A + B
        rw [Matrix.transpose_add, hA, hB]
      smul_mem' := fun c {A} hA => by
        change (c • A)ᵀ = c • A
        rw [Matrix.transpose_smul, hA] }
  let eqSym : sp4LieSubalgebra ≃ₗ[ℝ] sym4Mod :=
    { toFun := fun X => ⟨sp4Omega * X.1, by
        have hX := (mem_skewAdjoint_iff_add_eq_zero sp4Omega X.1).mp X.2
        change (sp4Omega * X.1)ᵀ = sp4Omega * X.1
        rw [Matrix.transpose_mul, sp4Omega_transpose_eq_neg, Matrix.mul_neg]
        exact neg_eq_of_add_eq_zero_right hX⟩
      invFun := fun M => ⟨-(sp4Omega * M.1), by
        rw [mem_skewAdjoint_iff_add_eq_zero]
        have hM : M.1ᵀ = M.1 := M.2
        rw [Matrix.transpose_neg, Matrix.transpose_mul, hM, sp4Omega_transpose_eq_neg,
          Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, neg_neg, Matrix.mul_neg,
          Matrix.mul_assoc, sp4Omega_sq_eq_neg_one, ← Matrix.mul_assoc, sp4Omega_sq_eq_neg_one]
        simp⟩
      left_inv := fun X => by
        apply Subtype.ext
        change -(sp4Omega * (sp4Omega * X.1)) = X.1
        rw [← mul_assoc, sp4Omega_sq_eq_neg_one]
        simp
      right_inv := fun M => by
        apply Subtype.ext
        change sp4Omega * -(sp4Omega * M.1) = M.1
        rw [Matrix.mul_neg, ← mul_assoc, sp4Omega_sq_eq_neg_one]
        simp
      map_add' := fun A B => by apply Subtype.ext; simp [Matrix.mul_add]
      map_smul' := fun c A => by apply Subtype.ext; simp }
  let idxSym := {p : Fin 4 × Fin 4 // p.1 ≤ p.2}
  let genSym (p : idxSym) : sym4Mod :=
    ⟨if p.1.1 = p.1.2 then Matrix.single p.1.1 p.1.2 1
      else Matrix.single p.1.1 p.1.2 1 + Matrix.single p.1.2 p.1.1 1, by
      change (_ : Matrix (Fin 4) (Fin 4) ℝ)ᵀ = _
      split_ifs with h
      · simp [h]
      · simp [add_comm]⟩
  let bSym : Module.Basis idxSym ℝ sym4Mod := Module.Basis.mk (v := genSym) (by
    rw [linearIndependent_iff']
    intro s g hg p hp
    have hij := congrFun (congrFun (congrArg Subtype.val hg) p.1.1) p.1.2
    simp only [ZeroMemClass.coe_zero, Matrix.zero_apply] at hij
    have hsum : (∑ q ∈ s, g q • (genSym q).1) p.1.1 p.1.2 = g p := by
      rw [Matrix.sum_apply, Finset.sum_eq_single p]
      · by_cases h : p.1.1 = p.1.2 <;> simp [genSym, h]
      · intro q _ hqp
        simp only [Matrix.smul_apply, smul_eq_mul, genSym]
        have hne1 : ¬(q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := fun ⟨a, b⟩ => hqp (Subtype.ext (Prod.ext a b))
        have hne2 : ¬(q.1.2 = p.1.1 ∧ q.1.1 = p.1.2) := by
          rintro ⟨a, b⟩
          have hp' := p.2; have hq' := q.2
          have : p.1.1 = p.1.2 := by omega
          exact hne1 ⟨by omega, by omega⟩
        split_ifs <;> simp [hne1, hne2]
      · intro hnp; exact absurd hp hnp
    have hsum' : (∑ q ∈ s, g q • genSym q).1 p.1.1 p.1.2 = g p := by
      have hmap : (∑ q ∈ s, g q • genSym q).1 = ∑ q ∈ s, g q • (genSym q).1 := by
        change sym4Mod.subtype (∑ q ∈ s, g q • genSym q) = _
        rw [map_sum]; rfl
      rw [hmap]
      exact hsum
    exact hsum'.symm.trans hij) (by
    intro M _
    have hM : M.1ᵀ = M.1 := M.2
    have hrepr : M = ∑ p : idxSym, M.1 p.1.1 p.1.2 • genSym p := by
      apply Subtype.ext; ext i j
      have hcoe : (∑ p : idxSym, M.1 p.1.1 p.1.2 • genSym p).1 =
          ∑ p : idxSym, M.1 p.1.1 p.1.2 • (genSym p).1 := by
        simp [SetLike.val_smul]
      rw [hcoe, Matrix.sum_apply]
      rcases le_or_gt i j with hij | hij
      · let p0 : idxSym := ⟨(i, j), hij⟩
        rw [Finset.sum_eq_single p0]
        · by_cases heq : i = j <;> simp [p0, genSym, heq]
        · intro q _ hqp
          simp only [Matrix.smul_apply, smul_eq_mul, genSym]
          have hc1 : ¬(q.1.1 = i ∧ q.1.2 = j) := fun ⟨a, b⟩ => hqp (Subtype.ext (Prod.ext a b))
          have hc2 : ¬(q.1.2 = i ∧ q.1.1 = j) := by
            rintro ⟨a, b⟩; have hq := q.2
            have heq : i = j := by omega
            exact hc1 ⟨by omega, by omega⟩
          split_ifs <;> simp [hc1, hc2]
        · intro h; exact absurd (Finset.mem_univ p0) h
      · let p0 : idxSym := ⟨(j, i), le_of_lt hij⟩
        rw [Finset.sum_eq_single p0]
        · have hne : j ≠ i := ne_of_lt hij
          have hsym := congrFun (congrFun hM i) j
          simp only [Matrix.transpose_apply] at hsym
          simp [p0, genSym, hne, hsym]
        · intro q _ hqp
          simp only [Matrix.smul_apply, smul_eq_mul, genSym]
          have hc1 : ¬(q.1.1 = i ∧ q.1.2 = j) := by
            rintro ⟨a, b⟩; have hq := q.2; omega
          have hc2 : ¬(q.1.2 = i ∧ q.1.1 = j) := fun ⟨a, b⟩ => hqp (Subtype.ext (Prod.ext b a))
          split_ifs <;> simp [hc1, hc2]
        · intro h; exact absurd (Finset.mem_univ p0) h
    rw [hrepr]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))
  rw [LinearEquiv.finrank_eq eqSym, Module.finrank_eq_card_basis bSym]
  decide

/-- Infinitesimal congruence matrix `X ↦ vecOfSp4Skew (X * sp4SkewOfVec v + sp4SkewOfVec v * Xᵀ)`
realizing `sp(4, ℝ) →ₗ⁅ℝ⁆ so(3, 2)`. -/
def sp4ToSo32Mat (X : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    vecOfSp4Skew (X * sp4SkewOfVec (Pi.single j 1) + sp4SkewOfVec (Pi.single j 1) * Xᵀ) i

private theorem sp4_inf_apply_vec (X : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 5 → ℝ) :
    sp4ToSo32Mat X *ᵥ v = vecOfSp4Skew (X * sp4SkewOfVec v + sp4SkewOfVec v * Xᵀ) := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, sp4ToSo32Mat, vecOfSp4Skew, sp4SkewOfVec,
      Matrix.mul_apply, Pi.single_apply, Fin.sum_univ_five, Fin.sum_univ_four] <;> ring

private theorem sp4_inf_skew_eta32 {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hX : X ∈ sp4LieSubalgebra) :
    (sp4ToSo32Mat X)ᵀ * eta32Mat5 + eta32Mat5 * sp4ToSo32Mat X = 0 := by
  have hsp := (mem_skewAdjoint_iff_add_eq_zero sp4Omega X).mp hX
  have h00 := congrFun (congrFun hsp 0) 0; have h01 := congrFun (congrFun hsp 0) 1
  have h02 := congrFun (congrFun hsp 0) 2; have h03 := congrFun (congrFun hsp 0) 3
  have h10 := congrFun (congrFun hsp 1) 0; have h11 := congrFun (congrFun hsp 1) 1
  have h12 := congrFun (congrFun hsp 1) 2; have h13 := congrFun (congrFun hsp 1) 3
  have h20 := congrFun (congrFun hsp 2) 0; have h21 := congrFun (congrFun hsp 2) 1
  have h22 := congrFun (congrFun hsp 2) 2; have h23 := congrFun (congrFun hsp 2) 3
  have h30 := congrFun (congrFun hsp 3) 0; have h31 := congrFun (congrFun hsp 3) 1
  have h32 := congrFun (congrFun hsp 3) 2; have h33 := congrFun (congrFun hsp 3) 3
  simp [sp4Omega, Matrix.add_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four] at h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33
  have hx30 : X 3 0 = X 2 1 := by linarith
  have hx22 : X 2 2 = -X 0 0 := by linarith
  have hx23 : X 2 3 = -X 1 0 := by linarith
  have hx32 : X 3 2 = -X 0 1 := by linarith
  have hx33 : X 3 3 = -X 1 1 := by linarith
  have hx12 : X 1 2 = X 0 3 := by linarith
  apply skew_of_bilin
  intro u v
  have hbil : dotProduct (sp4ToSo32Mat X *ᵥ u) (eta32Mat5 *ᵥ v) + dotProduct u (eta32Mat5 *ᵥ (sp4ToSo32Mat X *ᵥ v)) = 0 := by
    rw [sp4_inf_apply_vec, sp4_inf_apply_vec]
    simp [dotProduct, eta32Mat5, sign32, Matrix.mulVec, Matrix.vecMul, Matrix.diagonal_apply,
      vecOfSp4Skew, sp4SkewOfVec, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_five, Fin.sum_univ_four, hx30, hx22, hx23, hx32, hx33, hx12]
    ring
  exact hbil

private theorem sp4_inf_lie {X Y : Matrix (Fin 4) (Fin 4) ℝ}
    (hX : X ∈ sp4LieSubalgebra) (hY : Y ∈ sp4LieSubalgebra) :
    sp4ToSo32Mat (X * Y - Y * X) =
      sp4ToSo32Mat X * sp4ToSo32Mat Y - sp4ToSo32Mat Y * sp4ToSo32Mat X := by
  have hpres : ∀ Z ∈ sp4LieSubalgebra, ∀ v : Fin 5 → ℝ,
      sp4SkewOfVec (vecOfSp4Skew (Z * sp4SkewOfVec v + sp4SkewOfVec v * Zᵀ)) =
        Z * sp4SkewOfVec v + sp4SkewOfVec v * Zᵀ := by
    intro Z hZ v
    apply sp4SkewOfVec_vecOfSp4Skew
    · rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, sp4SkewOfVec_skew, Matrix.mul_neg, Matrix.neg_mul]
      abel
    · have hsp := (mem_skewAdjoint_iff_add_eq_zero sp4Omega Z).mp hZ
      have hOZ : sp4Omega * Z = -(Zᵀ * sp4Omega) := eq_neg_of_add_eq_zero_right hsp
      have h1 : (sp4Omega * (Z * sp4SkewOfVec v)).trace =
          -(Zᵀ * (sp4Omega * sp4SkewOfVec v)).trace := by
        rw [← Matrix.mul_assoc, hOZ, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
      have h2 : (sp4Omega * (sp4SkewOfVec v * Zᵀ)).trace =
          (Zᵀ * (sp4Omega * sp4SkewOfVec v)).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      rw [Matrix.mul_add, Matrix.trace_add, h1, h2, neg_add_cancel]
  apply matrix_eq_of_mulVec_eq
  intro v
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    sp4_inf_apply_vec, sp4_inf_apply_vec, sp4_inf_apply_vec,
    sp4_inf_apply_vec, sp4_inf_apply_vec, hpres Y hY v, hpres X hX v]
  have hXY : (X * Y - Y * X) * sp4SkewOfVec v + sp4SkewOfVec v * (X * Y - Y * X)ᵀ =
      (X * (Y * sp4SkewOfVec v + sp4SkewOfVec v * Yᵀ) +
        (Y * sp4SkewOfVec v + sp4SkewOfVec v * Yᵀ) * Xᵀ) -
      (Y * (X * sp4SkewOfVec v + sp4SkewOfVec v * Xᵀ) +
        (X * sp4SkewOfVec v + sp4SkewOfVec v * Xᵀ) * Yᵀ) := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]
    noncomm_ring
  rw [hXY]
  ext i; fin_cases i <;> simp [vecOfSp4Skew] <;> ring

private theorem sp4_inf_inj {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hX : X ∈ sp4LieSubalgebra) (h0 : sp4ToSo32Mat X = 0) : X = 0 := by
  have hsp := (mem_skewAdjoint_iff_add_eq_zero sp4Omega X).mp hX
  have h01 := congrFun (congrFun hsp 0) 1; have h02 := congrFun (congrFun hsp 0) 2
  have h03 := congrFun (congrFun hsp 0) 3; have h12 := congrFun (congrFun hsp 1) 2
  have h13 := congrFun (congrFun hsp 1) 3; have h23 := congrFun (congrFun hsp 2) 3
  simp [sp4Omega, Matrix.add_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Matrix.transpose_apply, Fin.sum_univ_four] at h01 h02 h03 h12 h13 h23
  have hx30 : X 3 0 = X 2 1 := by linarith
  have hx22 : X 2 2 = -X 0 0 := by linarith
  have hx23 : X 2 3 = -X 1 0 := by linarith
  have hx32 : X 3 2 = -X 0 1 := by linarith
  have hx33 : X 3 3 = -X 1 1 := by linarith
  have hx12 : X 1 2 = X 0 3 := by linarith
  have hv (v : Fin 5 → ℝ) : X * sp4SkewOfVec v + sp4SkewOfVec v * Xᵀ = 0 := by
    have hv0 : vecOfSp4Skew (X * sp4SkewOfVec v + sp4SkewOfVec v * Xᵀ) = 0 := by
      rw [← sp4_inf_apply_vec, h0, Matrix.zero_mulVec]
    have hskew : (X * sp4SkewOfVec v + sp4SkewOfVec v * Xᵀ)ᵀ =
        -(X * sp4SkewOfVec v + sp4SkewOfVec v * Xᵀ) := by
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, sp4SkewOfVec_skew, Matrix.mul_neg, Matrix.neg_mul]
      abel
    have htr : (sp4Omega * (X * sp4SkewOfVec v + sp4SkewOfVec v * Xᵀ)).trace = 0 := by
      have hOZ : sp4Omega * X = -(Xᵀ * sp4Omega) := eq_neg_of_add_eq_zero_right hsp
      have h1 : (sp4Omega * (X * sp4SkewOfVec v)).trace =
          -(Xᵀ * (sp4Omega * sp4SkewOfVec v)).trace := by
        rw [← Matrix.mul_assoc, hOZ, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
      have h2 : (sp4Omega * (sp4SkewOfVec v * Xᵀ)).trace =
          (Xᵀ * (sp4Omega * sp4SkewOfVec v)).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      rw [Matrix.mul_add, Matrix.trace_add, h1, h2, neg_add_cancel]
    have hzv : sp4SkewOfVec 0 = 0 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [sp4SkewOfVec]
    have := congrArg sp4SkewOfVec hv0
    rwa [sp4SkewOfVec_vecOfSp4Skew hskew htr, hzv] at this
  have e (v : Fin 5 → ℝ) (a b : Fin 4) :
      (X * sp4SkewOfVec v + sp4SkewOfVec v * Xᵀ) a b = 0 := by rw [hv v]; rfl
  have c01 := e (Pi.single 0 1) 0 1
  have c02 := e (Pi.single 0 1) 0 2
  have c03 := e (Pi.single 0 1) 0 3
  have c12 := e (Pi.single 0 1) 1 2
  have c21 := e (Pi.single 0 1) 2 1
  have d02 := e (Pi.single 3 1) 0 2
  have d03 := e (Pi.single 3 1) 0 3
  have d12 := e (Pi.single 3 1) 1 2
  have f03 := e (Pi.single 1 1) 0 3
  have f12 := e (Pi.single 1 1) 1 2
  have g03 := e (Pi.single 2 1) 0 3
  simp [sp4SkewOfVec, Matrix.add_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Matrix.transpose_apply, Fin.sum_univ_four, hx30, hx22, hx23,
    hx32, hx33, hx12] at c01 c02 c03 c12 c21 d02 d03 d12 f03 f12 g03
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

private theorem vecOfSp4Skew_add (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    vecOfSp4Skew (A + B) = vecOfSp4Skew A + vecOfSp4Skew B := by
  ext i; fin_cases i <;> simp [vecOfSp4Skew] <;> ring

private theorem vecOfSp4Skew_smul (c : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    vecOfSp4Skew (c • A) = c • vecOfSp4Skew A := by
  ext i; fin_cases i <;> simp [vecOfSp4Skew] <;> ring

/-- Lie algebra isomorphism `sp(4, ℝ) ≃ₗ⁅ℝ⁆ so(3,2)` (`eta32Mat5`). -/
def sp4Lie_equiv_so32 :
    sp4LieSubalgebra ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta32Mat5 := by
  let f : sp4LieSubalgebra →ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta32Mat5 :=
    { toFun := fun X => ⟨sp4ToSo32Mat X.1, (mem_skewAdjoint_iff_add_eq_zero eta32Mat5 _).mpr
        (sp4_inf_skew_eta32 X.2)⟩
      map_add' := fun X Y => by
        apply Subtype.ext
        change sp4ToSo32Mat (X.1 + Y.1) = sp4ToSo32Mat X.1 + sp4ToSo32Mat Y.1
        apply matrix_eq_of_mulVec_eq; intro v
        rw [Matrix.add_mulVec, sp4_inf_apply_vec, sp4_inf_apply_vec, sp4_inf_apply_vec,
          Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
        have hre : (X.1 * sp4SkewOfVec v + Y.1 * sp4SkewOfVec v) +
            (sp4SkewOfVec v * X.1ᵀ + sp4SkewOfVec v * Y.1ᵀ) =
            (X.1 * sp4SkewOfVec v + sp4SkewOfVec v * X.1ᵀ) +
            (Y.1 * sp4SkewOfVec v + sp4SkewOfVec v * Y.1ᵀ) := by abel
        rw [hre, vecOfSp4Skew_add]
      map_smul' := fun c X => by
        apply Subtype.ext
        change sp4ToSo32Mat (c • X.1) = c • sp4ToSo32Mat X.1
        apply matrix_eq_of_mulVec_eq; intro v
        rw [Matrix.smul_mulVec, sp4_inf_apply_vec, sp4_inf_apply_vec,
          Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, ← smul_add, vecOfSp4Skew_smul]
      map_lie' := fun {X Y} => by
        apply Subtype.ext; exact sp4_inf_lie X.2 Y.2 }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    apply Subtype.ext
    exact sp4_inf_inj X.2 (congrArg Subtype.val hX)
  have hfin_tgt : Module.finrank ℝ (skewAdjointMatricesLieSubalgebra eta32Mat5) = 10 := by
    have hcard : Fintype.card (skewUpperPair 5) = 10 := by decide
    have hs : ∀ i : Fin 5, sign32 i * sign32 i = 1 := fun i => by fin_cases i <;> simp [sign32]
    rw [eta32Mat5, finrank_eta_skew sign32 hs, hcard]
  exact LieEquiv.ofBijective f (LinearEquiv.ofInjectiveOfFinrankEq f.toLinearMap hinj
    (finrank_sp4LieSubalgebra.trans hfin_tgt.symm)).bijective

/-- Bridge linking `so32InSo55` (`finrank = 10`), `FiveGradedSuperalgebraFamilies.so55Submodule`
(`finrank = 45`), and `FiveGradedSplit55TripotentAndSuperPoincare.superPoincareTrans`. -/
theorem so32_five_graded_superPoincare_bridge {A : Type*} [Ring A]
    (F : TripotentFrame A) (half Θ₁ X₁ Θ₂ X₂ : A)
    (h2 : half + half = 1) (h_comm : ∀ Z : A, half * Z = Z * half) :
    Module.finrank ℝ so32InSo55 = 10 ∧
    Module.finrank ℝ so55Submodule = 45 ∧
    (∀ k : Fin 4, so55Q k ∈ so55Submodule ∧ so55Qb k ∈ so55Submodule) ∧
    (∀ k : Fin 6, so55P k ∈ so55Submodule) ∧
    (F.superPoincareTrans half Θ₁ X₁ * F.superPoincareTrans half Θ₂ X₂ =
      F.superPoincareTrans half (Θ₁ + Θ₂)
        (X₁ + X₂ + half * (Θ₁ * F.P0 * Θ₂ - Θ₂ * F.P0 * Θ₁))) := by
  refine ⟨finrank_so32InSo55, finrank_so55, fun k => ⟨so55Q_mem k, so55Qb_mem k⟩,
    so55P_mem, F.superPoincareTrans_mul half Θ₁ X₁ Θ₂ X₂ h2 h_comm⟩

/-- Canonical basis permutation sending Witt `(Fin 5 ⊕ Fin 5)` to `(Fin 4 ⊕ Fin 2 ⊕ Fin 4)`
matching `etaW5` with `FiveGradedSuperalgebraFamilies.G55`. -/
def wittToFiveGradedEquiv : (Fin 5 ⊕ Fin 5) ≃ (Fin 4 ⊕ Fin 2 ⊕ Fin 4) where
  toFun s := match s with
    | Sum.inl i => if hi : i.1 < 4 then Sum.inl ⟨i.1, hi⟩ else Sum.inr (Sum.inl 0)
    | Sum.inr j => if hj : j.1 < 4 then Sum.inr (Sum.inr ⟨j.1, hj⟩) else Sum.inr (Sum.inl 1)
  invFun s := match s with
    | Sum.inl i => Sum.inl ⟨i.1, by omega⟩
    | Sum.inr (Sum.inl k) => if k = 0 then Sum.inl 4 else Sum.inr 4
    | Sum.inr (Sum.inr j) => Sum.inr ⟨j.1, by omega⟩
  left_inv s := by
    rcases s with i | j
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
  right_inv s := by
    rcases s with i | (k | j)
    · fin_cases i <;> rfl
    · fin_cases k <;> rfl
    · fin_cases j <;> rfl

theorem reindex_etaW5_eq_G55 :
    Matrix.reindex wittToFiveGradedEquiv wittToFiveGradedEquiv
      InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 = G55 := by
  ext s t
  rw [Matrix.reindex_apply]
  rcases s with i | (k | i) <;> rcases t with j | (l | j) <;>
    (try fin_cases i) <;> (try fin_cases j) <;> (try fin_cases k) <;> (try fin_cases l) <;>
    simp [wittToFiveGradedEquiv, InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5,
      G55, block3, eta0R, Matrix.fromBlocks, Matrix.one_apply]

private noncomputable def wittFiveGradedAlgEquiv :
    Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ ≃ₐ[ℝ] GLThreeSector 4 2 4 ℝ :=
  Matrix.reindexAlgEquiv ℝ ℝ wittToFiveGradedEquiv

/-- Explicit Lie-preserving isomorphism from `so55KreinLieSubalgebra` onto
`FiveGradedSuperalgebraFamilies.so55Submodule` (`GLThreeSector 4 2 4 ℝ`). -/
def so55KreinToFiveGradedEquiv : so55KreinLieSubalgebra ≃ₗ[ℝ] so55Submodule where
  toFun X :=
    let W := splitToWitt55LieEquiv (kreinToSplitLieEquiv X)
    ⟨wittFiveGradedAlgEquiv W.1, by
      change (wittFiveGradedAlgEquiv W.1)ᵀ * G55 + G55 * wittFiveGradedAlgEquiv W.1 = 0
      have hwt : W.1ᵀ * InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 +
          InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 * W.1 = 0 :=
        (mem_skewAdjoint_iff_add_eq_zero _ _).mp W.2
      have he := congrArg wittFiveGradedAlgEquiv hwt
      simp only [map_add, map_mul, map_zero] at he
      have hT : wittFiveGradedAlgEquiv W.1ᵀ = (wittFiveGradedAlgEquiv W.1)ᵀ := by
        ext a b; simp [wittFiveGradedAlgEquiv, Matrix.reindexAlgEquiv, Matrix.reindex_apply]
      have hG : wittFiveGradedAlgEquiv InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 = G55 :=
        reindex_etaW5_eq_G55
      rw [hT, hG] at he
      exact he⟩
  invFun M :=
    let W : so55Witt55Lie := ⟨wittFiveGradedAlgEquiv.symm M.1,
      (mem_skewAdjoint_iff_add_eq_zero _ _).mpr (by
        have hM : M.1ᵀ * G55 + G55 * M.1 = 0 := M.2
        have he := congrArg wittFiveGradedAlgEquiv.symm hM
        simp only [map_add, map_mul, map_zero] at he
        have hT : wittFiveGradedAlgEquiv.symm M.1ᵀ = (wittFiveGradedAlgEquiv.symm M.1)ᵀ := by
          ext a b; simp [wittFiveGradedAlgEquiv, Matrix.reindexAlgEquiv, Matrix.reindex_apply]
        have hG : wittFiveGradedAlgEquiv.symm G55 =
            InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 := by
          apply wittFiveGradedAlgEquiv.injective
          rw [AlgEquiv.apply_symm_apply]
          symm
          exact (congrFun (Matrix.coe_reindexAlgEquiv ℝ ℝ wittToFiveGradedEquiv) _).trans
            reindex_etaW5_eq_G55
        rw [hT, hG] at he
        exact he)⟩
    kreinToSplitLieEquiv.symm (splitToWitt55LieEquiv.symm W)
  left_inv X := by
    apply kreinToSplitLieEquiv.injective
    change kreinToSplitLieEquiv (kreinToSplitLieEquiv.symm _) = kreinToSplitLieEquiv X
    rw [kreinToSplitLieEquiv.apply_symm_apply]
    apply splitToWitt55LieEquiv.injective
    change splitToWitt55LieEquiv (splitToWitt55LieEquiv.symm _) = _
    rw [splitToWitt55LieEquiv.apply_symm_apply]
    apply Subtype.ext
    exact wittFiveGradedAlgEquiv.symm_apply_apply _
  right_inv M := by
    apply Subtype.ext
    dsimp only
    rw [kreinToSplitLieEquiv.apply_symm_apply, splitToWitt55LieEquiv.apply_symm_apply]
    exact wittFiveGradedAlgEquiv.apply_symm_apply M.1
  map_add' X Y := by
    apply Subtype.ext; dsimp only
    rw [map_add, map_add]
    change wittFiveGradedAlgEquiv
        ((splitToWitt55LieEquiv (kreinToSplitLieEquiv X)).1 +
          (splitToWitt55LieEquiv (kreinToSplitLieEquiv Y)).1) =
      wittFiveGradedAlgEquiv (splitToWitt55LieEquiv (kreinToSplitLieEquiv X)).1 +
        wittFiveGradedAlgEquiv (splitToWitt55LieEquiv (kreinToSplitLieEquiv Y)).1
    rw [map_add]
  map_smul' c X := by
    apply Subtype.ext; dsimp only
    rw [map_smul, map_smul]
    change wittFiveGradedAlgEquiv
        (c • (splitToWitt55LieEquiv (kreinToSplitLieEquiv X)).1) =
      c • wittFiveGradedAlgEquiv (splitToWitt55LieEquiv (kreinToSplitLieEquiv X)).1
    rw [map_smul]

theorem so55KreinToFiveGradedEquiv_lie (X Y : so55KreinLieSubalgebra) :
    (so55KreinToFiveGradedEquiv ⁅X, Y⁆).1 =
      SupergradedBracket.commutator
        (so55KreinToFiveGradedEquiv X).1 (so55KreinToFiveGradedEquiv Y).1 := by
  have hval : ∀ Z : so55KreinLieSubalgebra, (so55KreinToFiveGradedEquiv Z).1 =
      wittFiveGradedAlgEquiv (splitToWitt55LieEquiv (kreinToSplitLieEquiv Z)).1 := fun _ => rfl
  rw [hval, hval, hval, LieEquiv.map_lie, LieEquiv.map_lie]
  change wittFiveGradedAlgEquiv (_ * _ - _ * _) =
    wittFiveGradedAlgEquiv _ * wittFiveGradedAlgEquiv _ -
      wittFiveGradedAlgEquiv _ * wittFiveGradedAlgEquiv _
  rw [map_sub, map_mul, map_mul]

/-- Embedded `so(3,2) ≤ so55KreinLieSubalgebra` inside `FiveGradedSuperalgebraFamilies.so55Submodule`. -/
def so32ToFiveGradedMap : so32InSo55 →ₗ[ℝ] so55Submodule :=
  so55KreinToFiveGradedEquiv.toLinearMap.comp (LieSubalgebra.inclusion so32InSo55_le_so55).toLinearMap

theorem so32ToFiveGradedMap_injective : Function.Injective so32ToFiveGradedMap :=
  so55KreinToFiveGradedEquiv.injective.comp (LieSubalgebra.inclusion_injective so32InSo55_le_so55)

theorem so32ToFiveGradedMap_lie (X Y : so32InSo55) :
    (so32ToFiveGradedMap ⁅X, Y⁆).1 =
      SupergradedBracket.commutator (so32ToFiveGradedMap X).1 (so32ToFiveGradedMap Y).1 := by
  change (so55KreinToFiveGradedEquiv (LieSubalgebra.inclusion so32InSo55_le_so55 ⁅X, Y⁆)).1 = _
  rw [LieHom.map_lie]
  exact so55KreinToFiveGradedEquiv_lie _ _

/-- Explicit `TripotentFrame` on `GLThreeSector 4 2 4 ℝ` grading `so55Submodule` into `{−2, −1, 0, +1, +2}`. -/
def so55FiveGradedTripotentFrame : TripotentFrame (GLThreeSector 4 2 4 ℝ) where
  Pp := (threeSectorFrame 4 2 4 ℝ).Pp
  Pm := (threeSectorFrame 4 2 4 ℝ).Pm
  hpp := (threeSectorFrame 4 2 4 ℝ).hpp
  hmm := (threeSectorFrame 4 2 4 ℝ).hmm
  hpm := (threeSectorFrame 4 2 4 ℝ).hpm
  hmp := (threeSectorFrame 4 2 4 ℝ).hmp

theorem so55_and_so32_five_graded_tripotent_bridge
    (X : so32InSo55) (half Θ₁ X₁ Θ₂ X₂ : GLThreeSector 4 2 4 ℝ)
    (h2 : half + half = 1) (h_comm : ∀ Z : GLThreeSector 4 2 4 ℝ, half * Z = Z * half) :
    (so32ToFiveGradedMap X).1 =
      so55FiveGradedTripotentFrame.gradeP2 (so32ToFiveGradedMap X).1 +
      so55FiveGradedTripotentFrame.gradeP1 (so32ToFiveGradedMap X).1 +
      so55FiveGradedTripotentFrame.grade0 (so32ToFiveGradedMap X).1 +
      so55FiveGradedTripotentFrame.gradeM1 (so32ToFiveGradedMap X).1 +
      so55FiveGradedTripotentFrame.gradeM2 (so32ToFiveGradedMap X).1 ∧
    so55FiveGradedTripotentFrame.gradeP2 (so32ToFiveGradedMap X).1 ∈ so55Submodule ∧
    so55FiveGradedTripotentFrame.gradeP1 (so32ToFiveGradedMap X).1 ∈ so55Submodule ∧
    so55FiveGradedTripotentFrame.grade0 (so32ToFiveGradedMap X).1 ∈ so55Submodule ∧
    (so55FiveGradedTripotentFrame.superPoincareTrans half Θ₁ X₁ *
        so55FiveGradedTripotentFrame.superPoincareTrans half Θ₂ X₂ =
      so55FiveGradedTripotentFrame.superPoincareTrans half (Θ₁ + Θ₂)
        (X₁ + X₂ + half * (Θ₁ * so55FiveGradedTripotentFrame.P0 * Θ₂ -
          Θ₂ * so55FiveGradedTripotentFrame.P0 * Θ₁))) := by
  refine ⟨so55FiveGradedTripotentFrame.five_grade_resolution (so32ToFiveGradedMap X).1, ?_, ?_, ?_,
    so55FiveGradedTripotentFrame.superPoincareTrans_mul half Θ₁ X₁ Θ₂ X₂ h2 h_comm⟩
  · exact so55_gradeP2_mem (so32ToFiveGradedMap X).2
  · exact so55_gradeP1_mem (so32ToFiveGradedMap X).2
  · exact so55_grade0_mem (so32ToFiveGradedMap X).2

end AdS5AndFiveGradedBridge

/-! ## Section 3: `so(4,1)`, `so(3,3)`, `sl(4, ℝ) ≃ so(3,3)`, & All 5 Cartan Spin Coincidences -/

section CartanLowRankSpin

/-- Support `S41 = {0, 1, 2, 3, 5}`: 4 positive (`+1`) and 1 negative (`-1`) indices. -/
def S41 : Finset (Fin 10) := {0, 1, 2, 3, 5}

/-- `so(4,1) ≤ so55KreinLieSubalgebra` (`finrank = 10`). -/
def so41InSo55 : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) :=
  soBlockSubalgebra S41

theorem so41InSo55_le_so55 : so41InSo55 ≤ so55KreinLieSubalgebra :=
  soBlockSubalgebra_le_so55 S41

theorem finrank_so41InSo55 : Module.finrank ℝ so41InSo55 = 10 := by
  rw [so41InSo55, soBlockSubalgebra_finrank]
  decide

/-- Support `S33 = {0, 1, 2, 5, 6, 7}`: 3 positive (`+1`) and 3 negative (`-1`) indices. -/
def S33 : Finset (Fin 10) := {0, 1, 2, 5, 6, 7}

/-- `so(3,3) ≤ so55KreinLieSubalgebra` (`finrank = 15`). -/
def so33InSo55 : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) :=
  soBlockSubalgebra S33

theorem so33InSo55_le_so55 : so33InSo55 ≤ so55KreinLieSubalgebra :=
  soBlockSubalgebra_le_so55 S33

theorem finrank_so33InSo55 : Module.finrank ℝ so33InSo55 = 15 := by
  rw [so33InSo55, soBlockSubalgebra_finrank]
  decide

def sign21 : Fin 3 → ℝ := ![1, 1, -1]
def eta21Mat3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal sign21

def sign33 : Fin 6 → ℝ := ![1, 1, 1, -1, -1, -1]
def eta33Mat6 : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal sign33

def sign42 : Fin 6 → ℝ := ![1, 1, 1, 1, -1, -1]
def eta42Mat6 : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal sign42

/-- Coincidence 1: `sl(2, ℝ) ≃ₗ⁅ℝ⁆ so(2, 1)` (`eta21Mat3`, `finrank = 3`). -/
def sl2ToSo21Mat (X : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => sl2Coords (X * sl2Vec (Pi.single j 1) - sl2Vec (Pi.single j 1) * X) i

private theorem sl2_inf_apply_vec (X : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 3 → ℝ) :
    sl2ToSo21Mat X *ᵥ v = sl2Coords (X * sl2Vec v - sl2Vec v * X) := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, sl2ToSo21Mat, sl2Coords, killingSl2,
      sl2Vec, sl2H, sl2E, sl2K, Matrix.mul_apply, Matrix.trace, Pi.single_apply,
      Fin.sum_univ_three, Fin.sum_univ_two] <;> ring

private theorem sl2_inf_skew_eta21 (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (sl2ToSo21Mat X)ᵀ * eta21Mat3 + eta21Mat3 * sl2ToSo21Mat X = 0 := by
  apply skew_of_bilin
  intro u v
  have hbil : dotProduct (sl2ToSo21Mat X *ᵥ u) (eta21Mat3 *ᵥ v) + dotProduct u (eta21Mat3 *ᵥ (sl2ToSo21Mat X *ᵥ v)) = 0 := by
    rw [sl2_inf_apply_vec, sl2_inf_apply_vec]
    simp [dotProduct, eta21Mat3, sign21, Matrix.mulVec, Matrix.vecMul, Matrix.diagonal_apply,
      sl2Coords, killingSl2, sl2Vec, sl2H, sl2E, sl2K, Matrix.mul_apply, Matrix.trace,
      Fin.sum_univ_three, Fin.sum_univ_two]
    ring
  exact hbil

private theorem sl2Coords_add (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2Coords (A + B) = sl2Coords A + sl2Coords B := by
  ext i; fin_cases i <;> simp [sl2Coords, killingSl2, sl2H, sl2E, sl2K, Matrix.trace] <;> ring

private theorem sl2Coords_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2Coords (c • A) = c • sl2Coords A := by
  ext i; fin_cases i <;> simp [sl2Coords, killingSl2, sl2H, sl2E, sl2K, Matrix.trace] <;> ring

private def sl2ToSo21Hom :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆
      skewAdjointMatricesLieSubalgebra eta21Mat3 where
  toFun X := ⟨sl2ToSo21Mat X.1, (mem_skewAdjoint_iff_add_eq_zero eta21Mat3 _).mpr
    (sl2_inf_skew_eta21 X.1)⟩
  map_add' X Y := by
    apply Subtype.ext
    change sl2ToSo21Mat (X.1 + Y.1) = sl2ToSo21Mat X.1 + sl2ToSo21Mat Y.1
    apply matrix_eq_of_mulVec_eq; intro v
    rw [Matrix.add_mulVec, sl2_inf_apply_vec, sl2_inf_apply_vec, sl2_inf_apply_vec,
      Matrix.add_mul, Matrix.mul_add]
    have hre : (X.1 * sl2Vec v + Y.1 * sl2Vec v) - (sl2Vec v * X.1 + sl2Vec v * Y.1) =
        (X.1 * sl2Vec v - sl2Vec v * X.1) + (Y.1 * sl2Vec v - sl2Vec v * Y.1) := by abel
    rw [hre, sl2Coords_add]
  map_smul' c X := by
    apply Subtype.ext
    change sl2ToSo21Mat (c • X.1) = c • sl2ToSo21Mat X.1
    apply matrix_eq_of_mulVec_eq; intro v
    rw [Matrix.smul_mulVec, sl2_inf_apply_vec, sl2_inf_apply_vec,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, sl2Coords_smul]
  map_lie' {X Y} := by
    apply Subtype.ext
    change sl2ToSo21Mat (X.1 * Y.1 - Y.1 * X.1) =
      sl2ToSo21Mat X.1 * sl2ToSo21Mat Y.1 - sl2ToSo21Mat Y.1 * sl2ToSo21Mat X.1
    apply matrix_eq_of_mulVec_eq; intro v
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      sl2_inf_apply_vec, sl2_inf_apply_vec, sl2_inf_apply_vec,
      sl2_inf_apply_vec, sl2_inf_apply_vec]
    have htr : ∀ Z : Matrix (Fin 2) (Fin 2) ℝ, (Z * sl2Vec v - sl2Vec v * Z).trace = 0 := by
      intro Z; rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    rw [sl2Vec_sl2Coords (htr Y.1), sl2Vec_sl2Coords (htr X.1)]
    have hXY : (X.1 * Y.1 - Y.1 * X.1) * sl2Vec v - sl2Vec v * (X.1 * Y.1 - Y.1 * X.1) =
        (X.1 * (Y.1 * sl2Vec v - sl2Vec v * Y.1) -
          (Y.1 * sl2Vec v - sl2Vec v * Y.1) * X.1) -
        (Y.1 * (X.1 * sl2Vec v - sl2Vec v * X.1) -
          (X.1 * sl2Vec v - sl2Vec v * X.1) * Y.1) := by noncomm_ring
    rw [hXY]
    ext i; fin_cases i <;>
      simp [sl2Coords, killingSl2, sl2H, sl2E, sl2K, Matrix.trace, Fin.sum_univ_two] <;> ring

private theorem sl2ToSo21Hom_injective : Function.Injective sl2ToSo21Hom := by
  rw [injective_iff_map_eq_zero]
  intro X hX
  have h0 : sl2ToSo21Mat X.1 = 0 := congrArg Subtype.val hX
  have htr := (sl_mem_iff X.1).mp X.2
  have h11 : X.1 1 1 = -(X.1 0 0) := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at htr
    exact eq_neg_of_add_eq_zero_right htr
  have hv (v : Fin 3 → ℝ) : X.1 * sl2Vec v - sl2Vec v * X.1 = 0 := by
    have hv0 : sl2Coords (X.1 * sl2Vec v - sl2Vec v * X.1) = 0 := by
      rw [← sl2_inf_apply_vec, h0, Matrix.zero_mulVec]
    have htrv : (X.1 * sl2Vec v - sl2Vec v * X.1).trace = 0 := by
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    have hzv : sl2Vec (0 : Fin 3 → ℝ) = 0 := by
      dsimp [sl2Vec]; simp only [zero_smul, add_zero]
    have := congrArg sl2Vec hv0
    rwa [sl2Vec_sl2Coords htrv, hzv] at this
  have hvH : sl2Vec ![1, 0, 0] = sl2H := by
    dsimp [sl2Vec]; simp only [one_smul, zero_smul, add_zero]
  have hvE : sl2Vec ![0, 1, 0] = sl2E := by
    dsimp [sl2Vec]; simp only [one_smul, zero_smul, zero_add, add_zero]
  have hvK : sl2Vec ![0, 0, 1] = sl2K := by
    dsimp [sl2Vec]; simp only [one_smul, zero_smul, zero_add]
  have c0 := congrFun (congrFun (hv ![1, 0, 0]) 0) 1
  have c1 := congrFun (congrFun (hv ![0, 1, 0]) 0) 1
  have c2 := congrFun (congrFun (hv ![0, 0, 1]) 0) 0
  have c3 := congrFun (congrFun (hv ![0, 0, 1]) 1) 0
  rw [hvH] at c0; rw [hvE] at c1; rw [hvK] at c2 c3
  simp [sl2H, sl2E, sl2K, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two, h11] at c0 c1 c2 c3
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

def sl2Lie_equiv_so21 :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta21Mat3 := by
  have hfin_src : Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) = 3 :=
    finrank_sl_n_aux 2 (by decide)
  have hfin_tgt : Module.finrank ℝ (skewAdjointMatricesLieSubalgebra eta21Mat3) = 3 := by
    have hcard : Fintype.card (skewUpperPair 3) = 3 := by decide
    have hs : ∀ i : Fin 3, sign21 i * sign21 i = 1 := fun i => by fin_cases i <;> simp [sign21]
    rw [eta21Mat3, finrank_eta_skew sign21 hs, hcard]
  exact LieEquiv.ofBijective sl2ToSo21Hom
    (LinearEquiv.ofInjectiveOfFinrankEq sl2ToSo21Hom.toLinearMap sl2ToSo21Hom_injective
      (hfin_src.trans hfin_tgt.symm)).bijective

/-- Rational `Λ²(ℝ⁴)` parameterization matching `so(3,3)` (`Pf = v₀² + v₁² + v₂² - v₃² - v₄² - v₅²`). -/
def sl4SkewOfVec (v : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, v 0 + v 3, -(v 1 + v 4), v 2 + v 5;
     -(v 0 + v 3), 0, v 2 - v 5, v 1 - v 4;
     v 1 + v 4, -(v 2 - v 5), 0, v 0 - v 3;
     -(v 2 + v 5), -(v 1 - v 4), -(v 0 - v 3), 0]

def vecOfSl4Skew (A : Matrix (Fin 4) (Fin 4) ℝ) : Fin 6 → ℝ :=
  ![(A 0 1 + A 2 3) / 2,
    (A 1 3 - A 0 2) / 2,
    (A 0 3 + A 1 2) / 2,
    (A 0 1 - A 2 3) / 2,
    -(A 0 2 + A 1 3) / 2,
    (A 0 3 - A 1 2) / 2]

theorem vecOfSl4Skew_sl4SkewOfVec (v : Fin 6 → ℝ) : vecOfSl4Skew (sl4SkewOfVec v) = v := by
  ext i; fin_cases i <;> simp [vecOfSl4Skew, sl4SkewOfVec] <;> ring

theorem sl4SkewOfVec_vecOfSl4Skew {A : Matrix (Fin 4) (Fin 4) ℝ} (hskew : Aᵀ = -A) :
    sl4SkewOfVec (vecOfSl4Skew A) = A := by
  ext i j
  have hdiag : ∀ k : Fin 4, A k k = 0 := fun k => by
    have h := congrFun (congrFun hskew k) k
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    linarith
  have hsym : ∀ a b : Fin 4, A b a = -A a b := fun a b => by
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hskew a) b
  fin_cases i <;> fin_cases j <;>
    simp [sl4SkewOfVec, vecOfSl4Skew, hdiag, hsym 0 1, hsym 0 2, hsym 0 3,
      hsym 1 2, hsym 1 3, hsym 2 3] <;> ring

/-- Infinitesimal `Λ²(ℝ⁴)` action `X ↦ vecOfSl4Skew (X * sl4SkewOfVec v + sl4SkewOfVec v * Xᵀ)`
realizing `sl(4, ℝ) →ₗ⁅ℝ⁆ so(3, 3)`. -/
def sl4ToSo33Mat (X : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    vecOfSl4Skew (X * sl4SkewOfVec (Pi.single j 1) + sl4SkewOfVec (Pi.single j 1) * Xᵀ) i

private theorem sl4_inf_apply_vec (X : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 6 → ℝ) :
    sl4ToSo33Mat X *ᵥ v = vecOfSl4Skew (X * sl4SkewOfVec v + sl4SkewOfVec v * Xᵀ) := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, sl4ToSo33Mat, vecOfSl4Skew, sl4SkewOfVec,
      Matrix.mul_apply, Pi.single_apply, Fin.sum_univ_six, Fin.sum_univ_four] <;> ring

private theorem sl4_inf_skew_eta33 {X : Matrix (Fin 4) (Fin 4) ℝ}
    (htr : X.trace = 0) :
    (sl4ToSo33Mat X)ᵀ * eta33Mat6 + eta33Mat6 * sl4ToSo33Mat X = 0 := by
  have hx33 : X 3 3 = -(X 0 0 + X 1 1 + X 2 2) := by
    have h := htr
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four] at h
    linarith
  apply skew_of_bilin
  intro u v
  have hbil : dotProduct (sl4ToSo33Mat X *ᵥ u) (eta33Mat6 *ᵥ v) + dotProduct u (eta33Mat6 *ᵥ (sl4ToSo33Mat X *ᵥ v)) = 0 := by
    rw [sl4_inf_apply_vec, sl4_inf_apply_vec]
    simp [dotProduct, eta33Mat6, sign33, Matrix.mulVec, Matrix.vecMul, Matrix.diagonal_apply,
      vecOfSl4Skew, sl4SkewOfVec, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_six, Fin.sum_univ_four, hx33]
    ring
  exact hbil

private theorem sl4_inf_lie (X Y : Matrix (Fin 4) (Fin 4) ℝ) :
    sl4ToSo33Mat (X * Y - Y * X) =
      sl4ToSo33Mat X * sl4ToSo33Mat Y - sl4ToSo33Mat Y * sl4ToSo33Mat X := by
  have hskew : ∀ Z : Matrix (Fin 4) (Fin 4) ℝ, ∀ v : Fin 6 → ℝ,
      sl4SkewOfVec (vecOfSl4Skew (Z * sl4SkewOfVec v + sl4SkewOfVec v * Zᵀ)) =
        Z * sl4SkewOfVec v + sl4SkewOfVec v * Zᵀ := fun Z v => by
    apply sl4SkewOfVec_vecOfSl4Skew
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    have hvs : (sl4SkewOfVec v)ᵀ = -(sl4SkewOfVec v) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sl4SkewOfVec]
    rw [hvs, Matrix.mul_neg, Matrix.neg_mul]
    abel
  apply matrix_eq_of_mulVec_eq
  intro v
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    sl4_inf_apply_vec, sl4_inf_apply_vec, sl4_inf_apply_vec,
    sl4_inf_apply_vec, sl4_inf_apply_vec, hskew Y v, hskew X v]
  have hXY : (X * Y - Y * X) * sl4SkewOfVec v + sl4SkewOfVec v * (X * Y - Y * X)ᵀ =
      (X * (Y * sl4SkewOfVec v + sl4SkewOfVec v * Yᵀ) +
        (Y * sl4SkewOfVec v + sl4SkewOfVec v * Yᵀ) * Xᵀ) -
      (Y * (X * sl4SkewOfVec v + sl4SkewOfVec v * Xᵀ) +
        (X * sl4SkewOfVec v + sl4SkewOfVec v * Xᵀ) * Yᵀ) := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]
    noncomm_ring
  rw [hXY]
  ext i; fin_cases i <;> simp [vecOfSl4Skew] <;> ring

private theorem sl4_inf_inj {X : Matrix (Fin 4) (Fin 4) ℝ}
    (htr : X.trace = 0) (h0 : sl4ToSo33Mat X = 0) : X = 0 := by
  have hx33 : X 3 3 = -(X 0 0 + X 1 1 + X 2 2) := by
    have h := htr; simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four] at h; linarith
  have hv (v : Fin 6 → ℝ) : X * sl4SkewOfVec v + sl4SkewOfVec v * Xᵀ = 0 := by
    have hv0 : vecOfSl4Skew (X * sl4SkewOfVec v + sl4SkewOfVec v * Xᵀ) = 0 := by
      rw [← sl4_inf_apply_vec, h0, Matrix.zero_mulVec]
    have hskew : (X * sl4SkewOfVec v + sl4SkewOfVec v * Xᵀ)ᵀ =
        -(X * sl4SkewOfVec v + sl4SkewOfVec v * Xᵀ) := by
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose]
      have hvs : (sl4SkewOfVec v)ᵀ = -(sl4SkewOfVec v) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [sl4SkewOfVec]
      rw [hvs, Matrix.mul_neg, Matrix.neg_mul]; abel
    have := congrArg sl4SkewOfVec hv0
    rwa [sl4SkewOfVec_vecOfSl4Skew hskew, show sl4SkewOfVec 0 = 0 by
      ext a b; fin_cases a <;> fin_cases b <;> simp [sl4SkewOfVec]] at this
  have hE (a b : Fin 4) (hab : a < b) :
      X * (Matrix.single a b 1 - Matrix.single b a 1) +
        (Matrix.single a b 1 - Matrix.single b a 1) * Xᵀ = 0 := by
    have hcomb (u v : Fin 6 → ℝ) (huv : sl4SkewOfVec u + sl4SkewOfVec v =
        (2 : ℝ) • (Matrix.single a b 1 - Matrix.single b a 1)) :
        X * (Matrix.single a b 1 - Matrix.single b a 1) +
          (Matrix.single a b 1 - Matrix.single b a 1) * Xᵀ = 0 := by
      have hm := congrArg (fun M => X * M + M * Xᵀ) huv
      have hlhs : X * (sl4SkewOfVec u + sl4SkewOfVec v) +
          (sl4SkewOfVec u + sl4SkewOfVec v) * Xᵀ =
          (X * sl4SkewOfVec u + sl4SkewOfVec u * Xᵀ) +
          (X * sl4SkewOfVec v + sl4SkewOfVec v * Xᵀ) := by noncomm_ring
      rw [hv u, hv v, add_zero] at hlhs
      rw [hlhs, Matrix.mul_smul, Matrix.smul_mul, ← smul_add] at hm
      exact (smul_eq_zero.mp hm.symm).resolve_left (by norm_num)
    fin_cases a <;> fin_cases b
    · exact absurd hab (by simp)
    · exact hcomb (Pi.single 0 1) (Pi.single 3 1) (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [sl4SkewOfVec]; norm_num)
    · exact hcomb (-(Pi.single 1 1)) (-(Pi.single 4 1)) (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [sl4SkewOfVec]; norm_num)
    · exact hcomb (Pi.single 2 1) (Pi.single 5 1) (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [sl4SkewOfVec]; norm_num)
    · exact absurd hab (by simp)
    · exact absurd hab (by simp)
    · exact hcomb (Pi.single 2 1) (-(Pi.single 5 1)) (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [sl4SkewOfVec]; norm_num)
    · exact hcomb (Pi.single 1 1) (-(Pi.single 4 1)) (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [sl4SkewOfVec]; norm_num)
    · exact absurd hab (by simp)
    · exact absurd hab (by simp)
    · exact absurd hab (by simp)
    · exact hcomb (Pi.single 0 1) (-(Pi.single 3 1)) (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [sl4SkewOfVec]; norm_num)
    all_goals exact absurd hab (by simp)
  have hdiag01 := congrFun (congrFun (hE 0 1 (by simp)) 0) 1
  have hdiag02 := congrFun (congrFun (hE 0 2 (by simp)) 0) 2
  have hdiag12 := congrFun (congrFun (hE 1 2 (by simp)) 1) 2
  simp [Matrix.mul_apply, Fin.sum_univ_four] at hdiag01 hdiag02 hdiag12
  have h00 : X 0 0 = 0 := by linarith
  have h11 : X 1 1 = 0 := by linarith
  have h22 : X 2 2 = 0 := by linarith
  have e01 := congrFun (congrFun (hE 1 2 (by decide)) 0) 2
  have e02 := congrFun (congrFun (hE 1 2 (by decide)) 0) 1
  have e03 := congrFun (congrFun (hE 1 3 (by decide)) 0) 1
  have e10 := congrFun (congrFun (hE 0 2 (by decide)) 1) 2
  have e12 := congrFun (congrFun (hE 0 2 (by decide)) 1) 0
  have e13 := congrFun (congrFun (hE 0 3 (by decide)) 1) 0
  have e20 := congrFun (congrFun (hE 0 1 (by decide)) 2) 1
  have e21 := congrFun (congrFun (hE 0 1 (by decide)) 2) 0
  have e23 := congrFun (congrFun (hE 0 3 (by decide)) 2) 0
  have e30 := congrFun (congrFun (hE 0 1 (by decide)) 3) 1
  have e31 := congrFun (congrFun (hE 0 1 (by decide)) 3) 0
  have e32 := congrFun (congrFun (hE 0 2 (by decide)) 3) 0
  simp [Matrix.mul_apply, Fin.sum_univ_four] at e01 e02 e03 e10 e12 e13 e20 e21 e23 e30 e31 e32
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h11, h22, hx33] <;> linarith

private theorem vecOfSl4Skew_add (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    vecOfSl4Skew (A + B) = vecOfSl4Skew A + vecOfSl4Skew B := by
  ext i; fin_cases i <;> simp [vecOfSl4Skew] <;> ring

private theorem vecOfSl4Skew_smul (c : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    vecOfSl4Skew (c • A) = c • vecOfSl4Skew A := by
  ext i; fin_cases i <;> simp [vecOfSl4Skew] <;> ring

/-- Coincidence 4: `sl(4, ℝ) ≃ₗ⁅ℝ⁆ so(3, 3)` (`eta33Mat6`, `finrank = 15`). -/
def sl4Lie_equiv_so33 :
    LieAlgebra.SpecialLinear.sl (Fin 4) ℝ ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta33Mat6 := by
  let f : LieAlgebra.SpecialLinear.sl (Fin 4) ℝ →ₗ⁅ℝ⁆
      skewAdjointMatricesLieSubalgebra eta33Mat6 :=
    { toFun := fun X => ⟨sl4ToSo33Mat X.1, (mem_skewAdjoint_iff_add_eq_zero eta33Mat6 _).mpr
        (sl4_inf_skew_eta33 ((sl_mem_iff X.1).mp X.2))⟩
      map_add' := fun X Y => by
        apply Subtype.ext
        change sl4ToSo33Mat (X.1 + Y.1) = sl4ToSo33Mat X.1 + sl4ToSo33Mat Y.1
        apply matrix_eq_of_mulVec_eq; intro v
        rw [Matrix.add_mulVec, sl4_inf_apply_vec, sl4_inf_apply_vec, sl4_inf_apply_vec,
          Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
        have hre : (X.1 * sl4SkewOfVec v + Y.1 * sl4SkewOfVec v) +
            (sl4SkewOfVec v * X.1ᵀ + sl4SkewOfVec v * Y.1ᵀ) =
            (X.1 * sl4SkewOfVec v + sl4SkewOfVec v * X.1ᵀ) +
            (Y.1 * sl4SkewOfVec v + sl4SkewOfVec v * Y.1ᵀ) := by abel
        rw [hre, vecOfSl4Skew_add]
      map_smul' := fun c X => by
        apply Subtype.ext
        change sl4ToSo33Mat (c • X.1) = c • sl4ToSo33Mat X.1
        apply matrix_eq_of_mulVec_eq; intro v
        rw [Matrix.smul_mulVec, sl4_inf_apply_vec, sl4_inf_apply_vec,
          Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, ← smul_add, vecOfSl4Skew_smul]
      map_lie' := fun {X Y} => by
        apply Subtype.ext; exact sl4_inf_lie X.1 Y.1 }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    apply Subtype.ext
    exact sl4_inf_inj ((sl_mem_iff X.1).mp X.2)
      (congrArg Subtype.val hX)
  have hfin_src : Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin 4) ℝ) = 15 :=
    finrank_sl_n_aux 4 (by decide)
  have hfin_tgt : Module.finrank ℝ (skewAdjointMatricesLieSubalgebra eta33Mat6) = 15 := by
    have hs : ∀ i : Fin 6, sign33 i * sign33 i = 1 := fun i => by fin_cases i <;> simp [sign33]
    rw [eta33Mat6, finrank_eta_skew sign33 hs, card_skewUpperPair_6]
  exact LieEquiv.ofBijective f (LinearEquiv.ofInjectiveOfFinrankEq f.toLinearMap hinj
    (hfin_src.trans hfin_tgt.symm)).bijective

/-- Infinitesimal congruence matrix `X ↦ vecOfSu22Skew (X * su22SkewOfVec v + su22SkewOfVec v * Xᵀ)`
realizing `su(2, 2) →ₗ⁅ℝ⁆ so(4, 2)`. -/
def su22ToSo42Mat (X : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    vecOfSu22Skew (X * su22SkewOfVec (Pi.single j 1) + su22SkewOfVec (Pi.single j 1) * Xᵀ) i

private theorem su22_inf_apply_vec (X : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 6 → ℝ) :
    su22ToSo42Mat X *ᵥ v = vecOfSu22Skew (X * su22SkewOfVec v + su22SkewOfVec v * Xᵀ) := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, su22ToSo42Mat, vecOfSu22Skew, su22SkewOfVec,
      Matrix.mul_apply, Matrix.vecMul, Pi.single_apply, Fin.sum_univ_six, Fin.sum_univ_four] <;>
    ring

-- For X ∈ su22LieSubalgebra, Xᴴ * su22Eta + su22Eta * X = 0 and X.trace = 0.
-- Compute directly that su22ToSo42Mat X is eta42-skew, preserves Hodge-reality, and is injective.
private theorem su22_entry_relations {X : Matrix (Fin 4) (Fin 4) ℂ}
    (hX : X ∈ su22LieSubalgebra) :
    (∀ i j : Fin 4, star (X j i) * (if j.1 < 2 then (1 : ℂ) else -1) +
      (if i.1 < 2 then (1 : ℂ) else -1) * X i j = 0) ∧
    (X 0 0 + X 1 1 + X 2 2 + X 3 3 = 0) := by
  refine ⟨fun i j => ?_, ?_⟩
  · have h := congrFun (congrFun hX.1 i) j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, su22Eta,
        InfoGeometry.Algebraic.QLambdaTwistorZornBridge.su22KreinMetric, Fin.sum_univ_four] at h ⊢ <;>
      exact h
  · simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_four] using hX.2

private theorem su22_re_im_rels {X : Matrix (Fin 4) (Fin 4) ℂ}
    (hX : X ∈ su22LieSubalgebra) :
    ((X 0 0).re = 0 ∧ (X 1 1).re = 0 ∧ (X 2 2).re = 0 ∧ (X 3 3).re = 0) ∧
    ((X 1 0).re = -(X 0 1).re ∧ (X 1 0).im = (X 0 1).im) ∧
    ((X 2 0).re = (X 0 2).re ∧ (X 2 0).im = -(X 0 2).im) ∧
    ((X 3 0).re = (X 0 3).re ∧ (X 3 0).im = -(X 0 3).im) ∧
    ((X 2 1).re = (X 1 2).re ∧ (X 2 1).im = -(X 1 2).im) ∧
    ((X 3 1).re = (X 1 3).re ∧ (X 3 1).im = -(X 1 3).im) ∧
    ((X 3 2).re = -(X 2 3).re ∧ (X 3 2).im = (X 2 3).im) ∧
    ((X 0 0).im + (X 1 1).im + (X 2 2).im + (X 3 3).im = 0) := by
  obtain ⟨hH, htr⟩ := su22_entry_relations hX
  have ha00 := hH 0 0; have ha11 := hH 1 1; have ha22 := hH 2 2; have ha33 := hH 3 3
  have ha01 := hH 0 1; have ha02 := hH 0 2; have ha03 := hH 0 3
  have ha12 := hH 1 2; have ha13 := hH 1 3; have ha23 := hH 2 3
  simp at ha00 ha11 ha22 ha33 ha01 ha02 ha03 ha12 ha13 ha23
  have htr_im := congrArg Complex.im htr
  simp only [Complex.add_im, Complex.zero_im] at htr_im
  have h00r : (X 0 0).re = 0 := by
    have hr := congrArg Complex.re ha00; simp at hr; linarith
  have h11r : (X 1 1).re = 0 := by
    have hr := congrArg Complex.re ha11; simp at hr; linarith
  have h22r : (X 2 2).re = 0 := by
    have hr := congrArg Complex.re ha22; simp at hr; linarith
  have h33r : (X 3 3).re = 0 := by
    have hr := congrArg Complex.re ha33; simp at hr; linarith
  have getReIm : ∀ {z w : ℂ}, star z + w = 0 → z.re = -w.re ∧ z.im = w.im := fun h => by
    have hr := congrArg Complex.re h; have hi := congrArg Complex.im h
    simp at hr hi; exact ⟨by linarith, by linarith⟩
  have ha02_re := congrArg Complex.re ha02; have ha02_im := congrArg Complex.im ha02
  have ha03_re := congrArg Complex.re ha03; have ha03_im := congrArg Complex.im ha03
  have ha12_re := congrArg Complex.re ha12; have ha12_im := congrArg Complex.im ha12
  have ha13_re := congrArg Complex.re ha13; have ha13_im := congrArg Complex.im ha13
  have ha23_re := congrArg Complex.re ha23; have ha23_im := congrArg Complex.im ha23
  simp at ha02_re ha02_im ha03_re ha03_im ha12_re ha12_im ha13_re ha13_im ha23_re ha23_im
  exact ⟨⟨h00r, h11r, h22r, h33r⟩,
    getReIm ha01,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, htr_im⟩

private theorem su22_inf_skew_eta42 {X : Matrix (Fin 4) (Fin 4) ℂ}
    (hX : X ∈ su22LieSubalgebra) :
    (su22ToSo42Mat X)ᵀ * eta42Mat6 + eta42Mat6 * su22ToSo42Mat X = 0 := by
  obtain ⟨⟨r00, r11, r22, r33⟩, r10, r20, r30, r21, r31, r32, htr_im⟩ := su22_re_im_rels hX
  have h33_im : (X 3 3).im = -((X 0 0).im + (X 1 1).im + (X 2 2).im) := by linarith
  apply skew_of_bilin
  intro u v
  have hbil : dotProduct (su22ToSo42Mat X *ᵥ u) (eta42Mat6 *ᵥ v) + dotProduct u (eta42Mat6 *ᵥ (su22ToSo42Mat X *ᵥ v)) = 0 := by
    rw [su22_inf_apply_vec, su22_inf_apply_vec]
    simp [dotProduct, eta42Mat6, sign42, Matrix.mulVec, Matrix.vecMul, Matrix.diagonal_apply,
      vecOfSu22Skew, su22SkewOfVec, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_six, Fin.sum_univ_four, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, r00, r11, r22, r33, r21.1, r21.2,
      r31.1, r31.2, r32.1, r32.2, h33_im]
    ring
  exact hbil

private theorem su22Eta_mul_apply (M : Matrix (Fin 4) (Fin 4) ℂ) (a b : Fin 4) :
    (su22Eta * M * su22Eta) a b =
      (if a.1 < 2 then (1 : ℂ) else -1) * M a b * (if b.1 < 2 then (1 : ℂ) else -1) := by
  fin_cases a <;> fin_cases b <;>
    simp [su22Eta, InfoGeometry.Algebraic.QLambdaTwistorZornBridge.su22KreinMetric,
      Matrix.mul_apply, Fin.sum_univ_four]

private theorem su22_inf_preserves_row0 {Z : Matrix (Fin 4) (Fin 4) ℂ}
    (hZ : Z ∈ su22LieSubalgebra) (v : Fin 6 → ℝ) (j : Fin 4) :
    ((Z * su22SkewOfVec v + su22SkewOfVec v * Zᵀ).map star) 0 j =
      (hodgeStar4 (su22Eta * (Z * su22SkewOfVec v + su22SkewOfVec v * Zᵀ) * su22Eta)) 0 j := by
  obtain ⟨⟨r00, r11, r22, r33⟩, r10, r20, r30, r21, r31, r32, htr_im⟩ := su22_re_im_rels hZ
  have h33_im : (Z 3 3).im = -((Z 0 0).im + (Z 1 1).im + (Z 2 2).im) := by linarith
  rw [Matrix.map_apply, hodgeStar4]
  simp only [su22Eta_mul_apply, Matrix.of_apply]
  fin_cases j <;>
    (apply Complex.ext <;>
      simp [su22SkewOfVec, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
        Fin.sum_univ_four, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        r00, r11, r22, r33, r10.1, r10.2, r20.1, r20.2, r30.1, r30.2,
        r21.1, r21.2, r31.1, r31.2, r32.1, r32.2, h33_im] <;> ring)

private theorem su22_inf_preserves_row1 {Z : Matrix (Fin 4) (Fin 4) ℂ}
    (hZ : Z ∈ su22LieSubalgebra) (v : Fin 6 → ℝ) (j : Fin 4) :
    ((Z * su22SkewOfVec v + su22SkewOfVec v * Zᵀ).map star) 1 j =
      (hodgeStar4 (su22Eta * (Z * su22SkewOfVec v + su22SkewOfVec v * Zᵀ) * su22Eta)) 1 j := by
  obtain ⟨⟨r00, r11, r22, r33⟩, r10, r20, r30, r21, r31, r32, htr_im⟩ := su22_re_im_rels hZ
  have h33_im : (Z 3 3).im = -((Z 0 0).im + (Z 1 1).im + (Z 2 2).im) := by linarith
  rw [Matrix.map_apply, hodgeStar4]
  simp only [su22Eta_mul_apply, Matrix.of_apply]
  fin_cases j <;>
    (apply Complex.ext <;>
      simp [su22SkewOfVec, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
        Fin.sum_univ_four, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        r00, r11, r22, r33, r10.1, r10.2, r20.1, r20.2, r30.1, r30.2,
        r21.1, r21.2, r31.1, r31.2, r32.1, r32.2, h33_im] <;> ring)

private theorem su22_inf_preserves_row2 {Z : Matrix (Fin 4) (Fin 4) ℂ}
    (hZ : Z ∈ su22LieSubalgebra) (v : Fin 6 → ℝ) (j : Fin 4) :
    ((Z * su22SkewOfVec v + su22SkewOfVec v * Zᵀ).map star) 2 j =
      (hodgeStar4 (su22Eta * (Z * su22SkewOfVec v + su22SkewOfVec v * Zᵀ) * su22Eta)) 2 j := by
  obtain ⟨⟨r00, r11, r22, r33⟩, r10, r20, r30, r21, r31, r32, htr_im⟩ := su22_re_im_rels hZ
  have h33_im : (Z 3 3).im = -((Z 0 0).im + (Z 1 1).im + (Z 2 2).im) := by linarith
  rw [Matrix.map_apply, hodgeStar4]
  simp only [su22Eta_mul_apply, Matrix.of_apply]
  fin_cases j <;>
    (apply Complex.ext <;>
      simp [su22SkewOfVec, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
        Fin.sum_univ_four, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        r00, r11, r22, r33, r10.1, r10.2, r20.1, r20.2, r30.1, r30.2,
        r21.1, r21.2, r31.1, r31.2, r32.1, r32.2, h33_im] <;> ring)

private theorem su22_inf_preserves_row3 {Z : Matrix (Fin 4) (Fin 4) ℂ}
    (hZ : Z ∈ su22LieSubalgebra) (v : Fin 6 → ℝ) (j : Fin 4) :
    ((Z * su22SkewOfVec v + su22SkewOfVec v * Zᵀ).map star) 3 j =
      (hodgeStar4 (su22Eta * (Z * su22SkewOfVec v + su22SkewOfVec v * Zᵀ) * su22Eta)) 3 j := by
  obtain ⟨⟨r00, r11, r22, r33⟩, r10, r20, r30, r21, r31, r32, htr_im⟩ := su22_re_im_rels hZ
  have h33_im : (Z 3 3).im = -((Z 0 0).im + (Z 1 1).im + (Z 2 2).im) := by linarith
  rw [Matrix.map_apply, hodgeStar4]
  simp only [su22Eta_mul_apply, Matrix.of_apply]
  fin_cases j <;>
    (apply Complex.ext <;>
      simp [su22SkewOfVec, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
        Fin.sum_univ_four, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        r00, r11, r22, r33, r10.1, r10.2, r20.1, r20.2, r30.1, r30.2,
        r21.1, r21.2, r31.1, r31.2, r32.1, r32.2, h33_im] <;> ring)

private theorem su22_inf_preserves {Z : Matrix (Fin 4) (Fin 4) ℂ}
    (hZ : Z ∈ su22LieSubalgebra) (v : Fin 6 → ℝ) :
    su22SkewOfVec (vecOfSu22Skew (Z * su22SkewOfVec v + su22SkewOfVec v * Zᵀ)) =
      Z * su22SkewOfVec v + su22SkewOfVec v * Zᵀ := by
  have hskew : (Z * su22SkewOfVec v + su22SkewOfVec v * Zᵀ)ᵀ =
      -(Z * su22SkewOfVec v + su22SkewOfVec v * Zᵀ) := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, su22SkewOfVec_skew, Matrix.mul_neg, Matrix.neg_mul]
    abel
  apply su22SkewOfVec_vecOfSu22Skew hskew
  ext i j
  fin_cases i
  · exact su22_inf_preserves_row0 hZ v j
  · exact su22_inf_preserves_row1 hZ v j
  · exact su22_inf_preserves_row2 hZ v j
  · exact su22_inf_preserves_row3 hZ v j

private theorem su22_inf_lie {X Y : Matrix (Fin 4) (Fin 4) ℂ}
    (hX : X ∈ su22LieSubalgebra) (hY : Y ∈ su22LieSubalgebra) :
    su22ToSo42Mat (X * Y - Y * X) =
      su22ToSo42Mat X * su22ToSo42Mat Y - su22ToSo42Mat Y * su22ToSo42Mat X := by
  apply matrix_eq_of_mulVec_eq
  intro v
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    su22_inf_apply_vec, su22_inf_apply_vec, su22_inf_apply_vec,
    su22_inf_apply_vec, su22_inf_apply_vec, su22_inf_preserves hY v, su22_inf_preserves hX v]
  have hXY : (X * Y - Y * X) * su22SkewOfVec v + su22SkewOfVec v * (X * Y - Y * X)ᵀ =
      (X * (Y * su22SkewOfVec v + su22SkewOfVec v * Yᵀ) +
        (Y * su22SkewOfVec v + su22SkewOfVec v * Yᵀ) * Xᵀ) -
      (Y * (X * su22SkewOfVec v + su22SkewOfVec v * Xᵀ) +
        (X * su22SkewOfVec v + su22SkewOfVec v * Xᵀ) * Yᵀ) := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]
    noncomm_ring
  rw [hXY]
  ext i; fin_cases i <;> simp [vecOfSu22Skew]

private theorem su22_inf_inj {X : Matrix (Fin 4) (Fin 4) ℂ}
    (hX : X ∈ su22LieSubalgebra) (h0 : su22ToSo42Mat X = 0) : X = 0 := by
  obtain ⟨⟨r00, r11, r22, r33⟩, r10, r20, r30, r21, r31, r32, htr_im⟩ := su22_re_im_rels hX
  have hv (v : Fin 6 → ℝ) : X * su22SkewOfVec v + su22SkewOfVec v * Xᵀ = 0 := by
    have hv0 : vecOfSu22Skew (X * su22SkewOfVec v + su22SkewOfVec v * Xᵀ) = 0 := by
      rw [← su22_inf_apply_vec, h0, Matrix.zero_mulVec]
    have hzv : su22SkewOfVec 0 = 0 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [su22SkewOfVec]
    have := congrArg su22SkewOfVec hv0
    rwa [su22_inf_preserves hX v, hzv] at this
  have e (v : Fin 6 → ℝ) (a b : Fin 4) :
      (X * su22SkewOfVec v + su22SkewOfVec v * Xᵀ) a b = 0 := by rw [hv v]; rfl
  have c4_01 := e (Pi.single 4 1) 0 1
  have c4_02 := e (Pi.single 4 1) 0 2
  have c4_03 := e (Pi.single 4 1) 0 3
  have c5_02 := e (Pi.single 5 1) 0 2
  have c5_03 := e (Pi.single 5 1) 0 3
  have c0_02 := e (Pi.single 0 1) 0 2
  have c0_03 := e (Pi.single 0 1) 0 3
  have c1_03 := e (Pi.single 1 1) 0 3
  have c2_12 := e (Pi.single 2 1) 1 2
  have c4_23 := e (Pi.single 4 1) 2 3
  simp [su22SkewOfVec, Matrix.add_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Matrix.transpose_apply, Fin.sum_univ_four] at c4_01 c4_02 c4_03 c5_02 c5_03 c0_02 c0_03 c1_03 c2_12 c4_23
  have c4_02_re := congrArg Complex.re c4_02; have c4_02_im := congrArg Complex.im c4_02
  have c4_03_re := congrArg Complex.re c4_03; have c4_03_im := congrArg Complex.im c4_03
  have c5_02_re := congrArg Complex.re c5_02; have c5_02_im := congrArg Complex.im c5_02
  have c5_03_re := congrArg Complex.re c5_03; have c5_03_im := congrArg Complex.im c5_03
  have c0_03_re := congrArg Complex.re c0_03; have c0_03_im := congrArg Complex.im c0_03
  have c1_03_re := congrArg Complex.re c1_03; have c1_03_im := congrArg Complex.im c1_03
  have c4_01_im := congrArg Complex.im c4_01
  have c0_02_im := congrArg Complex.im c0_02
  have c2_12_im := congrArg Complex.im c2_12
  have c4_23_im := congrArg Complex.im c4_23
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] at c4_02_re c4_02_im c4_03_re c4_03_im c5_02_re c5_02_im c5_03_re c5_03_im c0_03_re c0_03_im c1_03_re c1_03_im c4_01_im c0_02_im c2_12_im c4_23_im
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;>
    linarith [r00, r11, r22, r33, r10.1, r10.2, r20.1, r20.2, r30.1, r30.2,
      r21.1, r21.2, r31.1, r31.2, r32.1, r32.2, htr_im,
      c4_02_re, c4_02_im, c4_03_re, c4_03_im, c5_02_re, c5_02_im, c5_03_re, c5_03_im,
      c0_03_re, c0_03_im, c1_03_re, c1_03_im, c4_01_im, c0_02_im, c2_12_im, c4_23_im]

private theorem vecOfSu22Skew_add (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    vecOfSu22Skew (A + B) = vecOfSu22Skew A + vecOfSu22Skew B := by
  ext i; fin_cases i <;> simp [vecOfSu22Skew]

private theorem vecOfSu22Skew_smul (c : ℝ) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    vecOfSu22Skew ((c : ℂ) • A) = c • vecOfSu22Skew A := by
  ext i; fin_cases i <;> simp [vecOfSu22Skew]

/-- Real dimension of `su22LieSubalgebra`: `15`. -/
theorem finrank_su22LieSubalgebra : Module.finrank ℝ su22LieSubalgebra = 15 := by
  let eqSu : ((Fin 3 → ℝ) × (skewUpperPair 4 → ℂ)) ≃ₗ[ℝ] su22LieSubalgebra :=
    { toFun := fun p =>
        let d3 : ℝ := p.1 0 + p.1 1 - p.1 2
        let diagIm : Fin 4 → ℝ := ![p.1 0, p.1 1, p.1 2, d3]
        let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j =>
          if hij : i < j then p.2 ⟨(i, j), hij⟩
          else if hji : j < i then -star (p.2 ⟨(j, i), hji⟩)
          else Complex.I * (diagIm i : ℂ)
        ⟨su22Eta * M, by
          have hM : Mᴴ = -M := by
            ext i j; rcases lt_trichotomy i j with hij | rfl | hij
            · simp [M, hij, not_lt_of_gt]
            · simp [M, Complex.conj_I]
            · simp [M, hij, not_lt_of_gt]
          refine ⟨?_, ?_⟩
          · rw [Matrix.conjTranspose_mul, su22Eta_conjTranspose, hM, Matrix.neg_mul,
              Matrix.neg_mul, Matrix.mul_assoc M su22Eta su22Eta,
              ← Matrix.mul_assoc su22Eta su22Eta M, su22Eta_sq, Matrix.mul_one,
              Matrix.one_mul, neg_add_cancel]
          · simp [Matrix.trace, Matrix.diag, su22Eta,
              InfoGeometry.Algebraic.QLambdaTwistorZornBridge.su22KreinMetric,
              M, diagIm, d3, Fin.sum_univ_four]
            ring⟩
      invFun := fun X =>
        let M := su22Eta * X.1
        (fun k => (M k.castSucc k.castSucc).im, fun q => M q.1.1 q.1.2)
      left_inv := fun p => by
        refine Prod.ext (funext fun k => ?_) (funext fun q => ?_)
        · dsimp only
          rw [← Matrix.mul_assoc, su22Eta_sq, Matrix.one_mul]
          fin_cases k <;> simp
        · dsimp only
          rw [← Matrix.mul_assoc, su22Eta_sq, Matrix.one_mul]
          simp only [Matrix.of_apply, q.2, dite_true]
          exact congrArg p.2 (Subtype.ext rfl)
      right_inv := fun X => by
        apply Subtype.ext
        let M := su22Eta * X.1
        have hM : Mᴴ = -M := by
          change (su22Eta * X.1)ᴴ = -(su22Eta * X.1)
          rw [Matrix.conjTranspose_mul, su22Eta_conjTranspose]
          exact eq_neg_of_add_eq_zero_left X.2.1
        have htr : (su22Eta * M).trace = 0 := by
          rw [← Matrix.mul_assoc, su22Eta_sq, Matrix.one_mul]; exact X.2.2
        have hdiag_re : ∀ i : Fin 4, (M i i).re = 0 := fun i => by
          have := congrArg Complex.re (congrFun (congrFun hM i) i)
          simp at this; linarith
        have him3 : (M 3 3).im = (M 0 0).im + (M 1 1).im - (M 2 2).im := by
          have := congrArg Complex.im htr
          simp [Matrix.trace, Matrix.diag, su22Eta,
            InfoGeometry.Algebraic.QLambdaTwistorZornBridge.su22KreinMetric,
            Fin.sum_univ_four] at this
          linarith
        have hMeq : Matrix.of (fun i j : Fin 4 =>
            if hij : i < j then M i j
            else if hji : j < i then -star (M j i)
            else Complex.I * ((![(M (0 : Fin 3).castSucc (0 : Fin 3).castSucc).im,
              (M (1 : Fin 3).castSucc (1 : Fin 3).castSucc).im,
              (M (2 : Fin 3).castSucc (2 : Fin 3).castSucc).im,
              (M (0 : Fin 3).castSucc (0 : Fin 3).castSucc).im +
              (M (1 : Fin 3).castSucc (1 : Fin 3).castSucc).im -
              (M (2 : Fin 3).castSucc (2 : Fin 3).castSucc).im] i : ℝ) : ℂ)) = M := by
          ext i j
          rcases lt_trichotomy i j with hij | rfl | hij
          · simp [hij]
          · fin_cases i <;> apply Complex.ext <;> simp [hdiag_re, him3]
          · have hji := congrFun (congrFun hM j) i
            simp [hij, not_lt_of_gt hij] at hji ⊢
            have hstar := congrArg star hji
            simpa [star_neg, star_star] using hstar.symm
        calc su22Eta * Matrix.of _ = su22Eta * M := congrArg (su22Eta * ·) hMeq
          _ = (su22Eta * su22Eta) * X.1 := (Matrix.mul_assoc _ _ _).symm
          _ = X.1 := by rw [su22Eta_sq, Matrix.one_mul]
      map_add' := fun p q => by
        apply Subtype.ext
        change su22Eta * _ = su22Eta * _ + su22Eta * _
        rw [← Matrix.mul_add]; congr 1
        ext i j; rcases lt_trichotomy i j with hij | rfl | hij
        · simp [hij]; rfl
        · fin_cases i <;> simp [Prod.fst_add, Pi.add_apply] <;> ring
        · simp [hij, not_lt_of_gt hij]
          change -(starRingEnd ℂ (p.2 _ + q.2 _)) = _
          rw [map_add, neg_add]
      map_smul' := fun c p => by
        apply Subtype.ext
        change su22Eta * _ = c • (su22Eta * _)
        rw [← mul_smul_comm]; congr 1
        ext i j; rcases lt_trichotomy i j with hij | rfl | hij
        · simp [hij, Complex.real_smul]; rfl
        · fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, Complex.real_smul] <;> ring
        · simp [hij, not_lt_of_gt hij, Complex.real_smul]
          change starRingEnd ℂ ((c : ℂ) * p.2 _) = _
          rw [map_mul, Complex.conj_ofReal] }
  rw [← LinearEquiv.finrank_eq eqSu, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
  simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard1 : Fintype.card (Fin 3) = 3 := by decide
  have hcard2 : Fintype.card (skewUpperPair 4) = 6 := by decide
  rw [hcard1, hcard2]
  norm_num

/-- Coincidence 5: `su(2, 2) ≃ₗ⁅ℝ⁆ so(4, 2)` (`eta42Mat6`, `finrank = 15`). -/
def su22Lie_equiv_so42 :
    su22LieSubalgebra ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta42Mat6 := by
  let f : su22LieSubalgebra →ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta42Mat6 :=
    { toFun := fun X => ⟨su22ToSo42Mat X.1, (mem_skewAdjoint_iff_add_eq_zero eta42Mat6 _).mpr
        (su22_inf_skew_eta42 X.2)⟩
      map_add' := fun X Y => by
        apply Subtype.ext
        change su22ToSo42Mat (X.1 + Y.1) = su22ToSo42Mat X.1 + su22ToSo42Mat Y.1
        apply matrix_eq_of_mulVec_eq; intro v
        rw [Matrix.add_mulVec, su22_inf_apply_vec, su22_inf_apply_vec, su22_inf_apply_vec,
          Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
        have hre : (X.1 * su22SkewOfVec v + Y.1 * su22SkewOfVec v) +
            (su22SkewOfVec v * X.1ᵀ + su22SkewOfVec v * Y.1ᵀ) =
            (X.1 * su22SkewOfVec v + su22SkewOfVec v * X.1ᵀ) +
            (Y.1 * su22SkewOfVec v + su22SkewOfVec v * Y.1ᵀ) := by abel
        rw [hre, vecOfSu22Skew_add]
      map_smul' := fun c X => by
        apply Subtype.ext
        change su22ToSo42Mat ((c : ℝ) • X.1) = c • su22ToSo42Mat X.1
        apply matrix_eq_of_mulVec_eq; intro v
        rw [Matrix.smul_mulVec, su22_inf_apply_vec, su22_inf_apply_vec]
        have htr : ((c : ℝ) • X.1)ᵀ = (c : ℂ) • X.1ᵀ := by ext a b; simp
        change vecOfSu22Skew ((c : ℂ) • X.1 * _ + _ * ((c : ℝ) • X.1)ᵀ) = _
        rw [htr, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, vecOfSu22Skew_smul]
      map_lie' := fun {X Y} => by apply Subtype.ext; exact su22_inf_lie X.2 Y.2 }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    apply Subtype.ext
    exact su22_inf_inj X.2 (congrArg Subtype.val hX)
  have hfin_tgt : Module.finrank ℝ (skewAdjointMatricesLieSubalgebra eta42Mat6) = 15 := by
    have hs : ∀ i : Fin 6, sign42 i * sign42 i = 1 := fun i => by fin_cases i <;> simp [sign42]
    rw [eta42Mat6, finrank_eta_skew sign42 hs, card_skewUpperPair_6]
  exact LieEquiv.ofBijective f (LinearEquiv.ofInjectiveOfFinrankEq f.toLinearMap hinj
    (finrank_su22LieSubalgebra.trans hfin_tgt.symm)).bijective

/-- Support `S21 = {0, 1, 5}`: 2 positive (`+1`) and 1 negative (`-1`) indices. -/
def S21 : Finset (Fin 10) := {0, 1, 5}

/-- `so(2,1) ≤ so55KreinLieSubalgebra` (`finrank = 3`). -/
def so21InSo55 : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) :=
  soBlockSubalgebra S21

theorem so21InSo55_le_so55 : so21InSo55 ≤ so55KreinLieSubalgebra :=
  soBlockSubalgebra_le_so55 S21

theorem finrank_so21InSo55 : Module.finrank ℝ so21InSo55 = 3 := by
  rw [so21InSo55, soBlockSubalgebra_finrank]
  decide

private def soBlockSubalgebra_equiv_skewEta {n : ℕ} (S : Finset (Fin 10))
    (e : Fin n ≃ S) (s : Fin n → ℝ) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hs : ∀ i : Fin n, sign55 (e i).1 = ε * s i) :
    soBlockSubalgebra S ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra (Matrix.diagonal s) where
  toFun M :=
    ⟨Matrix.of fun i j => M.1 (e i).1 (e j).1, by
      rw [mem_skewAdjoint_iff_add_eq_zero]
      have hM : M.1ᵀ * J55 + J55 * M.1 = 0 := M.2.1
      ext i j
      have hij := congrFun (congrFun hM (e i).1) (e j).1
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        J55_eq_diagonal_sign55, Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.of_apply,
        Matrix.zero_apply, hs i, hs j] at hij ⊢
      have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
      have hij' : ε * (M.1 (e j).1 (e i).1 * s j + s i * M.1 (e i).1 (e j).1) = 0 := by
        linear_combination hij
      exact (mul_eq_zero.mp hij').resolve_left hε_ne⟩
  invFun A :=
    ⟨Matrix.of fun i j =>
        if hi : i ∈ S then if hj : j ∈ S then A.1 (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩) else 0
        else 0, by
      refine ⟨?_, ?_⟩
      · change _ * J55 + J55 * _ = 0
        have hA := (mem_skewAdjoint_iff_add_eq_zero (Matrix.diagonal s) A.1).mp A.2
        ext i j
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          J55_eq_diagonal_sign55, Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.of_apply,
          Matrix.zero_apply]
        by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
        · simp only [hi, hj, dite_true]
          let a := e.symm ⟨i, hi⟩
          let b := e.symm ⟨j, hj⟩
          have ha : (e a).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
          have hb : (e b).1 = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
          have hab := congrFun (congrFun hA a) b
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul,
            Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
            Matrix.zero_apply] at hab
          have hsi : sign55 i = ε * s a := by rw [← ha]; exact hs a
          have hsj : sign55 j = ε * s b := by rw [← hb]; exact hs b
          rw [hsi, hsj]
          linear_combination ε * hab
        · simp [hi, hj]
        · simp [hi, hj]
        · simp [hi, hj]
      · intro i j hij
        simp only [Matrix.of_apply]
        rcases hij with hi | hj
        · simp [hi]
        · by_cases hi : i ∈ S <;> simp [hi, hj]⟩
  left_inv M := by
    apply Subtype.ext; ext i j
    simp only [Matrix.of_apply]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp only [hi, hj, dite_true]
      have ha : (e (e.symm ⟨i, hi⟩)).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
      have hb : (e (e.symm ⟨j, hj⟩)).1 = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
      rw [ha, hb]
    · simp only [hi, hj, dite_false]
      exact (M.2.2 i j (Or.inr hj)).symm
    · simp only [hi, hj, dite_false]
      exact (M.2.2 i j (Or.inl hi)).symm
    · simp only [hi, hj, dite_false]
      exact (M.2.2 i j (Or.inl hi)).symm
  right_inv A := by
    apply Subtype.ext; ext i j
    simp [Matrix.of_apply]
  map_add' _ _ := by apply Subtype.ext; ext i j; rfl
  map_smul' _ _ := by apply Subtype.ext; ext i j; rfl
  map_lie' {M N} := by
    apply Subtype.ext; ext i j
    change (M.1 * N.1 - N.1 * M.1) (e i).1 (e j).1 =
      ((Matrix.of fun a b => M.1 (e a).1 (e b).1) * (Matrix.of fun a b => N.1 (e a).1 (e b).1) -
       (Matrix.of fun a b => N.1 (e a).1 (e b).1) * (Matrix.of fun a b => M.1 (e a).1 (e b).1)) i j
    have hmul : ∀ X Y : soBlockSubalgebra S,
        (X.1 * Y.1) (e i).1 (e j).1 =
          ((Matrix.of fun a b => X.1 (e a).1 (e b).1) *
            (Matrix.of fun a b => Y.1 (e a).1 (e b).1)) i j := fun X Y => by
      simp only [Matrix.mul_apply, Matrix.of_apply]
      rw [← (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 10))
        (fun x => x ∈ S) (fun x => X.1 (e i).1 x * Y.1 x (e j).1))]
      have hz : ∑ x ∈ Finset.univ.filter (fun x : Fin 10 => x ∉ S),
          X.1 (e i).1 x * Y.1 x (e j).1 = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have hx' := (Finset.mem_filter.mp hx).2
          rw [X.2.2 (e i).1 x (Or.inr hx'), zero_mul]
      rw [hz, add_zero]
      refine Finset.sum_bij (fun x hx => e.symm ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        have h1 := congrArg (fun k => (e k).1) hab
        rw [congrArg Subtype.val (e.apply_symm_apply ⟨a, (Finset.mem_filter.mp ha).2⟩),
          congrArg Subtype.val (e.apply_symm_apply ⟨b, (Finset.mem_filter.mp hb).2⟩)] at h1
        exact h1
      · intro k _
        refine ⟨(e k).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e k).2⟩, ?_⟩
        exact e.symm_apply_apply k
      · intro x hx
        have hx' := congrArg Subtype.val
          (e.apply_symm_apply ⟨x, (Finset.mem_filter.mp hx).2⟩)
        rw [hx']
    rw [Matrix.sub_apply, hmul M N, hmul N M, Matrix.sub_apply]

private def S21Equiv : Fin 3 ≃ S21 where
  toFun i := ⟨![0, 1, 5] i, by fin_cases i <;> simp [S21]⟩
  invFun a := if a.1 = 0 then 0 else if a.1 = 1 then 1 else 2
  left_inv i := by fin_cases i <;> rfl
  right_inv a := by
    rcases a with ⟨v, hv⟩
    fin_cases v <;> first | rfl | (exfalso; simp [S21] at hv)

private def S13Equiv : Fin 4 ≃ S13 where
  toFun i := ⟨![1, 7, 8, 9] i, by fin_cases i <;> simp [S13]⟩
  invFun a := if a.1 = 1 then 0 else if a.1 = 7 then 1 else if a.1 = 8 then 2 else 3
  left_inv i := by fin_cases i <;> rfl
  right_inv a := by
    rcases a with ⟨v, hv⟩
    fin_cases v <;> first | rfl | (exfalso; simp [S13] at hv)

private def S32Equiv : Fin 5 ≃ S32 where
  toFun i := ⟨![0, 1, 2, 5, 6] i, by fin_cases i <;> simp [S32]⟩
  invFun a :=
    if a.1 = 0 then 0 else if a.1 = 1 then 1 else if a.1 = 2 then 2 else if a.1 = 5 then 3 else 4
  left_inv i := by fin_cases i <;> rfl
  right_inv a := by
    rcases a with ⟨v, hv⟩
    fin_cases v <;> first | rfl | (exfalso; simp [S32] at hv)

private def S33Equiv : Fin 6 ≃ S33 where
  toFun i := ⟨![0, 1, 2, 5, 6, 7] i, by fin_cases i <;> simp [S33]⟩
  invFun a :=
    if a.1 = 0 then 0 else if a.1 = 1 then 1 else if a.1 = 2 then 2
    else if a.1 = 5 then 3 else if a.1 = 6 then 4 else 5
  left_inv i := by fin_cases i <;> rfl
  right_inv a := by
    rcases a with ⟨v, hv⟩
    fin_cases v <;> first | rfl | (exfalso; simp [S33] at hv)

private def S24Equiv : Fin 6 ≃ S24 where
  toFun i := ⟨![5, 7, 8, 9, 0, 1] i, by fin_cases i <;> simp [S24]⟩
  invFun a :=
    if a.1 = 5 then 0 else if a.1 = 7 then 1 else if a.1 = 8 then 2
    else if a.1 = 9 then 3 else if a.1 = 0 then 4 else 5
  left_inv i := by fin_cases i <;> rfl
  right_inv a := by
    rcases a with ⟨v, hv⟩
    fin_cases v <;> first | rfl | (exfalso; simp [S24] at hv)

def so21InSo55_equiv_eta21 :
    so21InSo55 ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta21Mat3 :=
  soBlockSubalgebra_equiv_skewEta S21 S21Equiv sign21 1 (Or.inl rfl)
    (fun i => by fin_cases i <;> simp [S21Equiv, sign55, sign21])

def so13InSo55_equiv_eta13 :
    so13LorentzSubalgebra ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta13Mat4 :=
  soBlockSubalgebra_equiv_skewEta S13 S13Equiv sign13 1 (Or.inl rfl)
    (fun i => by fin_cases i <;> simp [S13Equiv, sign55, sign13])

def so32InSo55_equiv_eta32 :
    so32InSo55 ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta32Mat5 :=
  soBlockSubalgebra_equiv_skewEta S32 S32Equiv sign32 1 (Or.inl rfl)
    (fun i => by fin_cases i <;> simp [S32Equiv, sign55, sign32])

def so33InSo55_equiv_eta33 :
    so33InSo55 ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta33Mat6 :=
  soBlockSubalgebra_equiv_skewEta S33 S33Equiv sign33 1 (Or.inl rfl)
    (fun i => by fin_cases i <;> simp [S33Equiv, sign55, sign33])

def so42InSo55_equiv_eta42 :
    so42InSo55 ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta42Mat6 :=
  soBlockSubalgebra_equiv_skewEta S24 S24Equiv sign42 (-1) (Or.inr rfl)
    (fun i => by fin_cases i <;> simp [S24Equiv, sign55, sign42])

def sl2Lie_equiv_so21InSo55 :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ so21InSo55 :=
  sl2Lie_equiv_so21.trans so21InSo55_equiv_eta21.symm

def sl2cLie_equiv_so13InSo55 : sl2CLieReal ≃ₗ⁅ℝ⁆ so13LorentzSubalgebra :=
  sl2cLie_equiv_so13.trans so13InSo55_equiv_eta13.symm

def sp4Lie_equiv_so32InSo55 : sp4LieSubalgebra ≃ₗ⁅ℝ⁆ so32InSo55 :=
  sp4Lie_equiv_so32.trans so32InSo55_equiv_eta32.symm

def sl4Lie_equiv_so33InSo55 :
    LieAlgebra.SpecialLinear.sl (Fin 4) ℝ ≃ₗ⁅ℝ⁆ so33InSo55 :=
  sl4Lie_equiv_so33.trans so33InSo55_equiv_eta33.symm

def su22Lie_equiv_so42InSo55 : su22LieSubalgebra ≃ₗ⁅ℝ⁆ so42InSo55 :=
  su22Lie_equiv_so42.trans so42InSo55_equiv_eta42.symm

/-- Packaged witness structure for all five Cartan low-rank spin coincidences
at Lie-algebra (`eta*` and embedded inside `so55KreinLieSubalgebra`) and group level. -/
structure CartanLowRankSpinCoincidences where
  sl2LieEquiv :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta21Mat3
  sl2LieEquiv_so55 : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ so21InSo55
  sl2GroupHom : Matrix.SpecialLinearGroup (Fin 2) ℝ →* so21Form.IsometryEquiv so21Form
  sl2cLieEquiv : sl2CLieReal ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta31Mat4
  sl2cLieEquiv_so55 : sl2CLieReal ≃ₗ⁅ℝ⁆ so13LorentzSubalgebra
  sl2cGroupHom :
    Matrix.SpecialLinearGroup (Fin 2) ℂ →* minkowskiQuadForm.IsometryEquiv minkowskiQuadForm
  sp4LieEquiv : sp4LieSubalgebra ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta32Mat5
  sp4LieEquiv_so55 : sp4LieSubalgebra ≃ₗ⁅ℝ⁆ so32InSo55
  sp4GroupHom : Sp4Group →* so32Form.IsometryEquiv so32Form
  sl4LieEquiv :
    LieAlgebra.SpecialLinear.sl (Fin 4) ℝ ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta33Mat6
  sl4LieEquiv_so55 : LieAlgebra.SpecialLinear.sl (Fin 4) ℝ ≃ₗ⁅ℝ⁆ so33InSo55
  sl4GroupHom : Matrix.SpecialLinearGroup (Fin 4) ℝ →*
    (InfoGeometry.Erlangen.GrassmannPluckerKleinCrossPillarBridges.kleinQuadricForm ℝ).IsometryEquiv
      (InfoGeometry.Erlangen.GrassmannPluckerKleinCrossPillarBridges.kleinQuadricForm ℝ)
  su22LieEquiv : su22LieSubalgebra ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta42Mat6
  su22LieEquiv_so55 : su22LieSubalgebra ≃ₗ⁅ℝ⁆ so42InSo55
  su22GroupHom : SU22Group →* so42Form.IsometryEquiv so42Form

def cartanLowRankSpinCoincidences : CartanLowRankSpinCoincidences where
  sl2LieEquiv := sl2Lie_equiv_so21
  sl2LieEquiv_so55 := sl2Lie_equiv_so21InSo55
  sl2GroupHom := sl2ToO21Hom
  sl2cLieEquiv := sl2cLie_equiv_so31
  sl2cLieEquiv_so55 := sl2cLie_equiv_so13InSo55
  sl2cGroupHom := sl2cToO13Hom
  sp4LieEquiv := sp4Lie_equiv_so32
  sp4LieEquiv_so55 := sp4Lie_equiv_so32InSo55
  sp4GroupHom := sp4ToO32Hom
  sl4LieEquiv := sl4Lie_equiv_so33
  sl4LieEquiv_so55 := sl4Lie_equiv_so33InSo55
  sl4GroupHom :=
    InfoGeometry.Erlangen.GrassmannPluckerKleinCrossPillarBridges.secondCompoundSL4ToO33 ℝ
  su22LieEquiv := su22Lie_equiv_so42
  su22LieEquiv_so55 := su22Lie_equiv_so42InSo55
  su22GroupHom := su22ToO42Hom

instance : Inhabited CartanLowRankSpinCoincidences := ⟨cartanLowRankSpinCoincidences⟩

end CartanLowRankSpin

/-! ## Section 4: Split `G₂(2) ≤ so(4,3) ≤ so(4,4) ≤ so(5,5)` -/

section SplitG2Hierarchy

/-- Support `S43 = {2, 3, 4, 6, 7, 8, 9} ⊆ S44` (`3` positive `+1`, `4` negative `-1`;
note `Aᵀ (-J) + (-J) A = 0 ↔ Aᵀ J + J A = 0`, realizing `so(4,3)`). -/
def S43 : Finset (Fin 10) := {2, 3, 4, 6, 7, 8, 9}

theorem S43_subset_S44 : S43 ⊆ S44 := by decide

/-- `so(4,3) ≤ so44LeviSubalgebra ≤ so55KreinLieSubalgebra` (`finrank = 21`). -/
def so43InSo55 : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) :=
  soBlockSubalgebra S43

theorem so43_le_so44 : so43InSo55 ≤ so44LeviSubalgebra :=
  soBlockSubalgebra_mono S43_subset_S44

theorem so43InSo55_le_so55 : so43InSo55 ≤ so55KreinLieSubalgebra :=
  soBlockSubalgebra_le_so55 S43

theorem finrank_so43InSo55 : Module.finrank ℝ so43InSo55 = 21 := by
  rw [so43InSo55, soBlockSubalgebra_finrank]
  decide

/-- Embedding `Fin 8 ↪ Fin 10` mapping orthonormal `Fin 8` onto `S44 = {1,2,3,4,6,7,8,9}`
with exact metric compatibility `sign55 (vec8ToS44 k) = if k < 4 then 1 else -1`. -/
def vec8ToS44 : Fin 8 ↪ Fin 10 where
  toFun k := match k with
    | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4
    | 4 => 6 | 5 => 7 | 6 => 8 | 7 => 9
  inj' := by intro a b h; fin_cases a <;> fin_cases b <;> simp at h <;> rfl

theorem vec8ToS44_mem_S44 (k : Fin 8) : vec8ToS44 k ∈ S44 := by
  fin_cases k
  · exact show (1 : Fin 10) ∈ S44 by simp [S44]
  · exact show (2 : Fin 10) ∈ S44 by simp [S44]
  · exact show (3 : Fin 10) ∈ S44 by simp [S44]
  · exact show (4 : Fin 10) ∈ S44 by simp [S44]
  · exact show (6 : Fin 10) ∈ S44 by simp [S44]
  · exact show (7 : Fin 10) ∈ S44 by simp [S44]
  · exact show (8 : Fin 10) ∈ S44 by simp [S44]
  · exact show (9 : Fin 10) ∈ S44 by simp [S44]

theorem vec8ToS44_succ_mem_S43 {k : Fin 8} (hk : k ≠ 0) : vec8ToS44 k ∈ S43 := by
  fin_cases k
  · exact absurd rfl hk
  all_goals decide

theorem sign55_vec8ToS44 (k : Fin 8) :
    sign55 (vec8ToS44 k) = InfoGeometry.Lie.KreinCl44SplitG2DerivationPosetSynthesis.eta44 k k := by
  fin_cases k <;> rfl

/-- Place an `8 × 8` matrix onto the `S44` block inside `Matrix (Fin 10) (Fin 10) ℝ`. -/
def mat8ToS44 (M : Matrix (Fin 8) (Fin 8) ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j =>
    ∑ a : Fin 8, ∑ b : Fin 8, if i = vec8ToS44 a ∧ j = vec8ToS44 b then M a b else 0

private theorem mat8ToS44_entry (M : Matrix (Fin 8) (Fin 8) ℝ) (a b : Fin 8) :
    mat8ToS44 M (vec8ToS44 a) (vec8ToS44 b) = M a b := by
  simp only [mat8ToS44, Matrix.of_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [hb'.symm]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ => ?_
    simp [ha'.symm]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private theorem mat8ToS44_zero_outside (M : Matrix (Fin 8) (Fin 8) ℝ) {i j : Fin 10}
    (hij : i ∉ S44 ∨ j ∉ S44) : mat8ToS44 M i j = 0 := by
  simp only [mat8ToS44, Matrix.of_apply]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    exfalso; rcases hij with hi | hj
    · exact hi (vec8ToS44_mem_S44 a)
    · exact hj (vec8ToS44_mem_S44 b)
  · rfl

private theorem mat8ToS44_add (M N : Matrix (Fin 8) (Fin 8) ℝ) :
    mat8ToS44 (M + N) = mat8ToS44 M + mat8ToS44 N := by
  ext i j
  simp only [mat8ToS44, Matrix.of_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

private theorem mat8ToS44_smul (c : ℝ) (M : Matrix (Fin 8) (Fin 8) ℝ) :
    mat8ToS44 (c • M) = c • mat8ToS44 M := by
  ext i j
  simp only [mat8ToS44, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

private def fin10ToS44Inv (k : Fin 10) : Fin 8 :=
  if k = 1 then 0 else if k = 2 then 1 else if k = 3 then 2 else if k = 4 then 3
  else if k = 6 then 4 else if k = 7 then 5 else if k = 8 then 6 else 7

private theorem vec8ToS44_inv_eq {k : Fin 10} (hk : k ∈ S44) :
    vec8ToS44 (fin10ToS44Inv k) = k := by
  fin_cases k
  · exact absurd hk (by decide)
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd hk (by decide)
  · rfl
  · rfl
  · rfl
  · rfl

private theorem inv_vec8ToS44 (c : Fin 8) : fin10ToS44Inv (vec8ToS44 c) = c := by
  fin_cases c <;> rfl

private theorem mat8ToS44_mul (M N : Matrix (Fin 8) (Fin 8) ℝ) :
    mat8ToS44 (M * N) = mat8ToS44 M * mat8ToS44 N := by
  ext i j
  by_cases hi : i ∈ S44 <;> by_cases hj : j ∈ S44
  · let a := fin10ToS44Inv i
    let b := fin10ToS44Inv j
    have ha : vec8ToS44 a = i := vec8ToS44_inv_eq hi
    have hb : vec8ToS44 b = j := vec8ToS44_inv_eq hj
    rw [← ha, ← hb, mat8ToS44_entry, Matrix.mul_apply, Matrix.mul_apply]
    have hbi := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 10))
      (fun k => k ∈ S44) (fun k => mat8ToS44 M (vec8ToS44 a) k *
        mat8ToS44 N k (vec8ToS44 b))).symm
    rw [hbi]
    have hz : ∑ k ∈ Finset.univ.filter (fun k : Fin 10 => k ∉ S44),
        mat8ToS44 M (vec8ToS44 a) k * mat8ToS44 N k (vec8ToS44 b) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [mat8ToS44_zero_outside M (Or.inr (Finset.mem_filter.mp hk).2), zero_mul]
    rw [hz, add_zero]
    symm
    refine Finset.sum_bij (fun k _ => fin10ToS44Inv k)
      (fun _ _ => Finset.mem_univ _)
      (fun x hx y hy hxy => by
        have hx' := vec8ToS44_inv_eq (Finset.mem_filter.mp hx).2
        have hy' := vec8ToS44_inv_eq (Finset.mem_filter.mp hy).2
        rw [← hx', ← hy', hxy])
      (fun c _ => ⟨vec8ToS44 c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, vec8ToS44_mem_S44 c⟩,
        inv_vec8ToS44 c⟩)
      (fun k hk => by
        have hk' := vec8ToS44_inv_eq (Finset.mem_filter.mp hk).2
        conv_lhs => rw [← hk']
        rw [mat8ToS44_entry, mat8ToS44_entry])
  · rw [mat8ToS44_zero_outside _ (Or.inr hj), Matrix.mul_apply]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [mat8ToS44_zero_outside N (Or.inr hj), mul_zero]
  · rw [mat8ToS44_zero_outside _ (Or.inl hi), Matrix.mul_apply]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [mat8ToS44_zero_outside M (Or.inl hi), zero_mul]
  · rw [mat8ToS44_zero_outside _ (Or.inl hi), Matrix.mul_apply]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [mat8ToS44_zero_outside M (Or.inl hi), zero_mul]

/-- Lie algebra embedding `so(4,4)_{η44} →ₗ⁅ℝ⁆ so44LeviSubalgebra ≤ so55KreinLieSubalgebra`. -/
def so44Krein8ToSo55LieHom :
    skewAdjointMatricesLieSubalgebra
      InfoGeometry.Lie.KreinCl44SplitG2DerivationPosetSynthesis.eta44 →ₗ⁅ℝ⁆
      so44LeviSubalgebra where
  toFun M := ⟨mat8ToS44 M.1, by
    refine ⟨?_, ?_⟩
    · have hM := (mem_skewAdjoint_iff_add_eq_zero
        InfoGeometry.Lie.KreinCl44SplitG2DerivationPosetSynthesis.eta44 M.1).mp M.2
      change (mat8ToS44 M.1)ᵀ * J55 + J55 * mat8ToS44 M.1 = 0
      ext i j
      by_cases hi : i ∈ S44 <;> by_cases hj : j ∈ S44
      · let a := fin10ToS44Inv i; let b := fin10ToS44Inv j
        have ha : vec8ToS44 a = i := vec8ToS44_inv_eq hi
        have hb : vec8ToS44 b = j := vec8ToS44_inv_eq hj
        rw [← ha, ← hb]
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          J55_eq_diagonal_sign55, Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.zero_apply]
        rw [mat8ToS44_entry, mat8ToS44_entry, sign55_vec8ToS44 a, sign55_vec8ToS44 b]
        have hab := congrFun (congrFun hM a) b
        simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          InfoGeometry.Lie.KreinCl44SplitG2DerivationPosetSynthesis.eta44,
          Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hab
      · simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          J55_eq_diagonal_sign55, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.mem_univ,
          mat8ToS44_zero_outside M.1 (Or.inr hj), mat8ToS44_zero_outside M.1 (Or.inl hj)]
      · simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          J55_eq_diagonal_sign55, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.mem_univ,
          mat8ToS44_zero_outside M.1 (Or.inl hi), mat8ToS44_zero_outside M.1 (Or.inr hi)]
      · simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          J55_eq_diagonal_sign55, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.mem_univ,
          mat8ToS44_zero_outside M.1 (Or.inl hi), mat8ToS44_zero_outside M.1 (Or.inr hi)]
    · intro i j hij
      exact mat8ToS44_zero_outside M.1 hij⟩
  map_add' A B := by apply Subtype.ext; exact mat8ToS44_add A.1 B.1
  map_smul' c A := by apply Subtype.ext; exact mat8ToS44_smul c A.1
  map_lie' {A B} := by
    apply Subtype.ext
    change mat8ToS44 (A.1 * B.1 - B.1 * A.1) =
      mat8ToS44 A.1 * mat8ToS44 B.1 - mat8ToS44 B.1 * mat8ToS44 A.1
    rw [sub_eq_add_neg, mat8ToS44_add (A.1 * B.1) (-(B.1 * A.1))]
    rw [show -(B.1 * A.1) = (-1 : ℝ) • (B.1 * A.1) from by simp, mat8ToS44_smul,
      mat8ToS44_mul, mat8ToS44_mul]
    simp [sub_eq_add_neg]

theorem so44Krein8ToSo55LieHom_injective : Function.Injective so44Krein8ToSo55LieHom := by
  intro A B hAB
  apply Subtype.ext; ext a b
  have h := congrArg (fun Z : so44LeviSubalgebra => Z.1 (vec8ToS44 a) (vec8ToS44 b)) hAB
  simpa [so44Krein8ToSo55LieHom, mat8ToS44_entry] using h

/-- Faithful Lie algebra embedding `g₂(2) →ₗ⁅ℝ⁆ so43InSo55` (`finrank = 14`). -/
def g2ToSo43LieHom : g2LieSubalgebra →ₗ⁅ℝ⁆ so43InSo55 where
  toFun x :=
    let M : so44LeviSubalgebra := so44Krein8ToSo55LieHom
      ⟨g2RhoVec8LieHom x, (mem_skewAdjoint_iff_add_eq_zero _ _).mpr (rhoVec8_so44_skew x.1)⟩
    ⟨M.1, ⟨M.2.1, fun i j hij => by
      by_cases hij44 : i ∈ S44 ∧ j ∈ S44
      · have h0 := rhoVec8_zero_first_row_col x.2
        rcases hij with hi | hj
        · have hi1 : i = 1 := by
            have h44 := hij44.1; fin_cases i <;> simp [S43, S44] at hi h44 ⊢
          subst hi1
          have hj8 := vec8ToS44_inv_eq hij44.2
          have h10 : (vec8ToS44 0 : Fin 10) = 1 := rfl
          rw [← hj8, ← h10]
          change mat8ToS44 (g2RhoVec8LieHom x) (vec8ToS44 0) (vec8ToS44 (fin10ToS44Inv j)) = 0
          rw [mat8ToS44_entry]
          exact (h0 (fin10ToS44Inv j)).1
        · have hj1 : j = 1 := by
            have h44 := hij44.2; fin_cases j <;> simp [S43, S44] at hj h44 ⊢
          subst hj1
          have hi8 := vec8ToS44_inv_eq hij44.1
          have h10 : (vec8ToS44 0 : Fin 10) = 1 := rfl
          rw [← hi8, ← h10]
          change mat8ToS44 (g2RhoVec8LieHom x) (vec8ToS44 (fin10ToS44Inv i)) (vec8ToS44 0) = 0
          rw [mat8ToS44_entry]
          exact (h0 (fin10ToS44Inv i)).2
      · rw [not_and_or] at hij44
        exact mat8ToS44_zero_outside _ hij44⟩⟩
  map_add' x y := by
    apply Subtype.ext
    change mat8ToS44 (g2RhoVec8LieHom (x + y)) =
      mat8ToS44 (g2RhoVec8LieHom x) + mat8ToS44 (g2RhoVec8LieHom y)
    rw [map_add, mat8ToS44_add]
  map_smul' c x := by
    apply Subtype.ext
    change mat8ToS44 (g2RhoVec8LieHom (c • x)) = c • mat8ToS44 (g2RhoVec8LieHom x)
    rw [map_smul, mat8ToS44_smul]
  map_lie' {x y} := by
    apply Subtype.ext
    have hl := so44Krein8ToSo55LieHom.map_lie
      (x := ⟨g2RhoVec8LieHom x, (mem_skewAdjoint_iff_add_eq_zero _ _).mpr (rhoVec8_so44_skew x.1)⟩)
      (y := ⟨g2RhoVec8LieHom y, (mem_skewAdjoint_iff_add_eq_zero _ _).mpr (rhoVec8_so44_skew y.1)⟩)
    change mat8ToS44 (g2RhoVec8LieHom ⁅x, y⁆) =
      mat8ToS44 (g2RhoVec8LieHom x) * mat8ToS44 (g2RhoVec8LieHom y) -
        mat8ToS44 (g2RhoVec8LieHom y) * mat8ToS44 (g2RhoVec8LieHom x)
    rw [g2RhoVec8LieHom.map_lie]
    exact congrArg Subtype.val hl

theorem g2ToSo43LieHom_injective : Function.Injective g2ToSo43LieHom := by
  intro x y hxy
  apply g2RhoVec8LieHom_injective
  have h1 := congrArg (fun Z : so43InSo55 => Z.1) hxy
  ext a b
  have h2 := congrFun (congrFun h1 (vec8ToS44 a)) (vec8ToS44 b)
  simpa [g2ToSo43LieHom, so44Krein8ToSo55LieHom, mat8ToS44_entry] using h2

/-- Embedded split exceptional Lie algebra `G₂(2) ≤ so(4,3) ≤ so(4,4) ≤ so(5,5)` (`finrank = 14`). -/
def splitG2InSo43 : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) :=
  (so43InSo55.incl.comp g2ToSo43LieHom).range

theorem splitG2InSo43_le_so43 : splitG2InSo43 ≤ so43InSo55 := by
  rintro _ ⟨x, rfl⟩
  exact (g2ToSo43LieHom x).2

theorem splitG2InSo43_le_so44 : splitG2InSo43 ≤ so44LeviSubalgebra :=
  splitG2InSo43_le_so43.trans so43_le_so44

theorem splitG2InSo43_le_so55 : splitG2InSo43 ≤ so55KreinLieSubalgebra :=
  splitG2InSo43_le_so44.trans so44LeviSubalgebra_le_so55

theorem finrank_splitG2InSo43 : Module.finrank ℝ splitG2InSo43 = 14 := by
  have hinj : Function.Injective (so43InSo55.incl.comp g2ToSo43LieHom) :=
    Subtype.val_injective.comp g2ToSo43LieHom_injective
  change Module.finrank ℝ (LinearMap.range (so43InSo55.incl.comp g2ToSo43LieHom).toLinearMap) = 14
  rw [LinearMap.finrank_range_of_inj hinj, finrank_g2LieSubalgebra]

theorem splitG2_in_so55_finrank_14 :
    splitG2InSo43 ≤ so43InSo55 ∧
    so43InSo55 ≤ so44LeviSubalgebra ∧
    so44LeviSubalgebra ≤ so55KreinLieSubalgebra ∧
    Module.finrank ℝ splitG2InSo43 = 14 ∧
    Module.finrank ℝ so43InSo55 = 21 ∧
    Module.finrank ℝ so44LeviSubalgebra = 28 ∧
    Module.finrank ℝ so55KreinLieSubalgebra = 45 :=
  ⟨splitG2InSo43_le_so43, so43_le_so44, so44LeviSubalgebra_le_so55,
    finrank_splitG2InSo43, finrank_so43InSo55, so44LeviSubalgebra_finrank,
    so55KreinLieSubalgebra_finrank⟩

end SplitG2Hierarchy

/-! ## Section 5: Triality `S₃` Action on `so(4,4) ≤ so(5,5)` -/

section TrialityS3OnSo44

/-- `so(4,4) ≤ so(5,5)` alias highlighting its canonical Krein support `S44`. -/
abbrev so44InSo55 : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) := so44LeviSubalgebra

private theorem rhoVec8Bivector_injective :
    Function.Injective (fun B : cl44BivectorLieSubalgebra =>
      rhoVec8BivectorLieHom B) := by
  rw [injective_iff_map_eq_zero]
  intro B hB
  let idx := { p : Fin 8 × Fin 8 // p.1 < p.2 }
  let gen (p : idx) : Matrix Krein16Idx Krein16Idx ℝ :=
    cl44Bivector p.1.1 p.1.2
  have hspan : (B.1 : Matrix Krein16Idx Krein16Idx ℝ) ∈
      Submodule.span ℝ (Set.range gen) := by
    have hmem : B.1 ∈ cl44BivectorSpan := B.2
    rw [cl44BivectorSpan] at hmem
    refine Submodule.span_induction (hx := hmem) ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
      (fun r _ _ ha => Submodule.smul_mem _ r ha)
    rintro _ ⟨a, b, hab, rfl⟩
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact Submodule.subset_span ⟨⟨(a, b), hlt⟩, rfl⟩
    · have hswap : cl44Bivector a b = -cl44Bivector b a := by
        unfold cl44Bivector
        exact eq_neg_of_add_eq_zero_right (cl44Gen_anticomm hab.symm)
      rw [hswap]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨(b, a), hlt⟩, rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
  have hcoeff : ∀ p : idx, c p = 0 := by
    intro p
    have hev : rhoVec8 B.1 p.1.1 p.1.2 = 0 := congrFun (congrFun hB p.1.1) p.1.2
    rw [← hc, map_sum] at hev
    simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hev
    have hsum : (∑ q : idx, c q * rhoVec8 (gen q) p.1.1 p.1.2) =
        c p * (2 * (if p.1.2.val < 4 then (1 : ℝ) else -1)) := by
      rw [Finset.sum_eq_single p]
      · simp [gen, rhoVec8_bivector_entry (ne_of_lt p.2)]
      · intro q _ hqp
        have hqne : q.1.1 ≠ q.1.2 := ne_of_lt q.2
        have hzero : rhoVec8 (gen q) p.1.1 p.1.2 = 0 := by
          dsimp [gen]
          rw [rhoVec8_bivector_entry hqne p.1.1 p.1.2]
          by_cases h1 : p.1.1 = q.1.1 ∧ p.1.2 = q.1.2
          · exact absurd (Subtype.ext (Prod.ext h1.1.symm h1.2.symm)) hqp
          · by_cases h2 : p.1.1 = q.1.2 ∧ p.1.2 = q.1.1
            · exfalso
              have : q.1.1 < q.1.2 := q.2
              rw [← h2.1, ← h2.2] at this
              exact absurd this (not_lt_of_gt p.2)
            · simp [h1, h2]
        simp [hzero]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    rw [hsum] at hev
    have hnz : 2 * (if p.1.2.val < 4 then (1 : ℝ) else -1) ≠ 0 := by
      split_ifs <;> norm_num
    exact (mul_eq_zero.mp hev).resolve_right hnz
  apply Subtype.ext
  rw [← hc]
  refine Finset.sum_eq_zero fun p _ => by rw [hcoeff p, zero_smul]

/-- Canonical Lie algebra isomorphism `cl44BivectorLieSubalgebra ≃ₗ⁅ℝ⁆ so44InSo55` (`finrank = 28`). -/
def cl44BivectorToSo44LieEquiv : cl44BivectorLieSubalgebra ≃ₗ⁅ℝ⁆ so44InSo55 := by
  let f : cl44BivectorLieSubalgebra →ₗ⁅ℝ⁆ so44InSo55 :=
    so44Krein8ToSo55LieHom.comp
      { toFun := fun B => ⟨rhoVec8BivectorLieHom B,
          (mem_skewAdjoint_iff_add_eq_zero _ _).mpr (rhoVec8_so44_skew B.1)⟩
        map_add' := fun A B => by
          apply Subtype.ext; dsimp only; exact rhoVec8BivectorLieHom.map_add A B
        map_smul' := fun c A => by
          apply Subtype.ext; dsimp only; exact rhoVec8BivectorLieHom.map_smul c A
        map_lie' := fun {A B} => by
          apply Subtype.ext
          change rhoVec8BivectorLieHom ⁅A, B⁆ =
            ⁅rhoVec8BivectorLieHom A, rhoVec8BivectorLieHom B⁆
          rw [rhoVec8BivectorLieHom.map_lie] }
  have hinj : Function.Injective f := by
    intro A B h
    apply rhoVec8Bivector_injective
    have h1 := so44Krein8ToSo55LieHom_injective h
    exact congrArg Subtype.val h1
  have hfin_src : Module.finrank ℝ cl44BivectorLieSubalgebra = 28 := finrank_cl44BivectorSpan
  have hfin_tgt : Module.finrank ℝ so44InSo55 = 28 := so44LeviSubalgebra_finrank
  exact LieEquiv.ofBijective f (LinearEquiv.ofInjectiveOfFinrankEq f.toLinearMap hinj
    (hfin_src.trans hfin_tgt.symm)).bijective

/-- Order-2 Cartan triality involution σ transported onto `so44InSo55 ≤ so(5,5)`. -/
def so44TrialitySigma : so44InSo55 ≃ₗ⁅ℝ⁆ so44InSo55 :=
  (cl44BivectorToSo44LieEquiv.symm.trans trialitySigma3).trans cl44BivectorToSo44LieEquiv

/-- Order-3 Cartan triality automorphism τ transported onto `so44InSo55 ≤ so(5,5)`. -/
def so44TrialityTau : so44InSo55 ≃ₗ⁅ℝ⁆ so44InSo55 :=
  (cl44BivectorToSo44LieEquiv.symm.trans trialityTau3).trans cl44BivectorToSo44LieEquiv

/-- Full `S₃` triality action on `so44InSo55 ≤ so(5,5)` indexed by `RubenthalerE6.TrialityPermutation`. -/
def trialityS3ActionOnSo44 :
    TrialityPermutation → (so44InSo55 ≃ₗ⁅ℝ⁆ so44InSo55)
  | .id => LieEquiv.refl
  | .cycle123 => so44TrialityTau
  | .cycle132 => so44TrialityTau.symm
  | .swap12 => so44TrialitySigma
  | .swap23 => so44TrialitySigma.trans so44TrialityTau
  | .swap13 => so44TrialityTau.trans so44TrialitySigma

theorem trialityS3ActionOnSo44_relations :
    so44TrialitySigma.trans so44TrialitySigma = LieEquiv.refl ∧
    so44TrialityTau.trans (so44TrialityTau.trans so44TrialityTau) = LieEquiv.refl ∧
    so44TrialitySigma.trans (so44TrialityTau.trans so44TrialitySigma) =
      so44TrialityTau.trans so44TrialityTau := by
  have hrel := triality_s3_relations
  refine ⟨?_, ?_, ?_⟩
  · apply LieEquiv.ext; intro X
    have h := LieEquiv.ext_iff.mp hrel.1 (cl44BivectorToSo44LieEquiv.symm X)
    simp only [so44TrialitySigma, LieEquiv.trans_apply, LieEquiv.refl_apply,
      cl44BivectorToSo44LieEquiv.symm_apply_apply] at h ⊢
    rw [h, cl44BivectorToSo44LieEquiv.apply_symm_apply]
  · apply LieEquiv.ext; intro X
    have h := LieEquiv.ext_iff.mp hrel.2.1 (cl44BivectorToSo44LieEquiv.symm X)
    simp only [so44TrialityTau, LieEquiv.trans_apply, LieEquiv.refl_apply,
      cl44BivectorToSo44LieEquiv.symm_apply_apply] at h ⊢
    rw [h, cl44BivectorToSo44LieEquiv.apply_symm_apply]
  · apply LieEquiv.ext; intro X
    have h := LieEquiv.ext_iff.mp hrel.2.2.2 (cl44BivectorToSo44LieEquiv.symm X)
    simp only [so44TrialitySigma, so44TrialityTau, LieEquiv.trans_apply,
      cl44BivectorToSo44LieEquiv.symm_apply_apply] at h ⊢
    rw [h]

/-- Joint `S₃`-fixed subalgebra of `so44InSo55`, isomorphic to `g2LieSubalgebra` (`finrank = 14`),
alongside the chiral spinor matrix split `gamma44CommutantEquivProdMat8`. -/
def trialityFixedSo44Subalgebra : LieSubalgebra ℝ so44InSo55 where
  carrier := {X | so44TrialitySigma X = X ∧ so44TrialityTau X = X}
  zero_mem' := ⟨map_zero _, map_zero _⟩
  add_mem' := fun {X Y} hX hY =>
    ⟨by rw [map_add, hX.1, hY.1], by rw [map_add, hX.2, hY.2]⟩
  smul_mem' := fun c {X} hX =>
    ⟨by rw [map_smul, hX.1], by rw [map_smul, hX.2]⟩
  lie_mem' := fun {X Y} hX hY =>
    ⟨by rw [LieEquiv.map_lie, hX.1, hY.1], by rw [LieEquiv.map_lie, hX.2, hY.2]⟩

def trialityFixedSo44_equiv_g2 : trialityFixedSo44Subalgebra ≃ₗ⁅ℝ⁆ g2LieSubalgebra :=
  let isoTri : trialityFixedSo44Subalgebra ≃ₗ⁅ℝ⁆ trialityFixedBivectorLieSubalgebra :=
    { toFun := fun X => ⟨cl44BivectorToSo44LieEquiv.symm X.1, by
        refine ⟨?_, ?_⟩
        · apply cl44BivectorToSo44LieEquiv.injective
          simpa [so44TrialitySigma] using X.2.1
        · apply cl44BivectorToSo44LieEquiv.injective
          simpa [so44TrialityTau] using X.2.2⟩
      invFun := fun B => ⟨cl44BivectorToSo44LieEquiv B.1, by
        refine ⟨?_, ?_⟩
        · change cl44BivectorToSo44LieEquiv (trialitySigma3 (cl44BivectorToSo44LieEquiv.symm
            (cl44BivectorToSo44LieEquiv B.1))) = cl44BivectorToSo44LieEquiv B.1
          rw [cl44BivectorToSo44LieEquiv.symm_apply_apply, B.2.1]
        · change cl44BivectorToSo44LieEquiv (trialityTau3 (cl44BivectorToSo44LieEquiv.symm
            (cl44BivectorToSo44LieEquiv B.1))) = cl44BivectorToSo44LieEquiv B.1
          rw [cl44BivectorToSo44LieEquiv.symm_apply_apply, B.2.2]⟩
      left_inv := fun X => by
        apply Subtype.ext; exact cl44BivectorToSo44LieEquiv.apply_symm_apply X.1
      right_inv := fun B => by
        apply Subtype.ext; exact cl44BivectorToSo44LieEquiv.symm_apply_apply B.1
      map_add' := fun X Y => by
        apply Subtype.ext; dsimp only; exact cl44BivectorToSo44LieEquiv.symm.map_add X.1 Y.1
      map_smul' := fun c X => by
        apply Subtype.ext; dsimp only; exact cl44BivectorToSo44LieEquiv.symm.map_smul c X.1
      map_lie' := fun {X Y} => by
        apply Subtype.ext
        change cl44BivectorToSo44LieEquiv.symm ⁅X.1, Y.1⁆ =
          ⁅cl44BivectorToSo44LieEquiv.symm X.1, cl44BivectorToSo44LieEquiv.symm Y.1⁆
        rw [LieEquiv.map_lie] }
  isoTri.trans trialityFixedEquivG2LieSubalgebra

theorem finrank_trialityFixedSo44Subalgebra :
    Module.finrank ℝ trialityFixedSo44Subalgebra = 14 := by
  rw [LinearEquiv.finrank_eq trialityFixedSo44_equiv_g2.toLinearEquiv, finrank_g2LieSubalgebra]

theorem cl44Bivector_mem_gamma44Commutant (B : cl44BivectorLieSubalgebra) :
    B.1 ∈ gamma44CommutantSubalgebra := by
  change ∀ g ∈ ({gamma44} : Set (Matrix Krein16Idx Krein16Idx ℝ)), g * B.1 = B.1 * g
  intro g hg
  rw [Set.mem_singleton_iff.mp hg]
  refine Submodule.span_induction (hx := B.2) ?_ ?_ ?_ ?_
  · rintro _ ⟨a, b, hab, rfl⟩
    exact (cl44Bivector_chiral_even_and_krein_skew hab).1.symm
  · simp
  · intro X Y _ _ hX hY; rw [Matrix.mul_add, Matrix.add_mul, hX, hY]
  · intro r X _ hX; rw [Matrix.mul_smul, Matrix.smul_mul, hX]

/-- Chiral `(8_s, 8_c)` half-spinor realization `so44InSo55 →ₗ⁅ℝ⁆ M₈(ℝ) × M₈(ℝ)` via
`gamma44CommutantEquivProdMat8`. -/
def so44ChiralSpinorLieHom :
    so44InSo55 →ₗ⁅ℝ⁆ (Matrix (Fin 8) (Fin 8) ℝ × Matrix (Fin 8) (Fin 8) ℝ) where
  toFun X :=
    gamma44CommutantEquivProdMat8
      ⟨(cl44BivectorToSo44LieEquiv.symm X).1, cl44Bivector_mem_gamma44Commutant _⟩
  map_add' X Y := by
    have hmem : (cl44BivectorToSo44LieEquiv.symm (X + Y)).1 =
        (cl44BivectorToSo44LieEquiv.symm X).1 + (cl44BivectorToSo44LieEquiv.symm Y).1 :=
      congrArg Subtype.val (cl44BivectorToSo44LieEquiv.symm.map_add X Y)
    have hsub : (⟨(cl44BivectorToSo44LieEquiv.symm (X + Y)).1,
          cl44Bivector_mem_gamma44Commutant _⟩ : gamma44CommutantSubalgebra) =
        ⟨(cl44BivectorToSo44LieEquiv.symm X).1, cl44Bivector_mem_gamma44Commutant _⟩ +
        ⟨(cl44BivectorToSo44LieEquiv.symm Y).1, cl44Bivector_mem_gamma44Commutant _⟩ :=
      Subtype.ext hmem
    rw [hsub, map_add]
  map_smul' c X := by
    have hmem : (cl44BivectorToSo44LieEquiv.symm (c • X)).1 =
        c • (cl44BivectorToSo44LieEquiv.symm X).1 :=
      congrArg Subtype.val (cl44BivectorToSo44LieEquiv.symm.map_smul c X)
    have hsub : (⟨(cl44BivectorToSo44LieEquiv.symm (c • X)).1,
          cl44Bivector_mem_gamma44Commutant _⟩ : gamma44CommutantSubalgebra) =
        c • ⟨(cl44BivectorToSo44LieEquiv.symm X).1, cl44Bivector_mem_gamma44Commutant _⟩ :=
      Subtype.ext hmem
    rw [hsub, map_smul]; rfl
  map_lie' {X Y} := by
    have hmem : (cl44BivectorToSo44LieEquiv.symm ⁅X, Y⁆).1 =
        (cl44BivectorToSo44LieEquiv.symm X).1 * (cl44BivectorToSo44LieEquiv.symm Y).1 -
        (cl44BivectorToSo44LieEquiv.symm Y).1 * (cl44BivectorToSo44LieEquiv.symm X).1 :=
      congrArg Subtype.val (cl44BivectorToSo44LieEquiv.symm.map_lie (x := X) (y := Y))
    have hsub : (⟨(cl44BivectorToSo44LieEquiv.symm ⁅X, Y⁆).1,
          cl44Bivector_mem_gamma44Commutant _⟩ : gamma44CommutantSubalgebra) =
        ⟨(cl44BivectorToSo44LieEquiv.symm X).1, cl44Bivector_mem_gamma44Commutant _⟩ *
          ⟨(cl44BivectorToSo44LieEquiv.symm Y).1, cl44Bivector_mem_gamma44Commutant _⟩ -
        ⟨(cl44BivectorToSo44LieEquiv.symm Y).1, cl44Bivector_mem_gamma44Commutant _⟩ *
          ⟨(cl44BivectorToSo44LieEquiv.symm X).1, cl44Bivector_mem_gamma44Commutant _⟩ :=
      Subtype.ext hmem
    rw [hsub, map_sub, map_mul, map_mul]
    rfl

theorem so44ChiralSpinorLieHom_injective : Function.Injective so44ChiralSpinorLieHom := by
  intro X Y hXY
  have h1 := gamma44CommutantEquivProdMat8.injective hXY
  exact cl44BivectorToSo44LieEquiv.symm.injective
    (Subtype.ext (congrArg (fun z : gamma44CommutantSubalgebra => z.1) h1))

private def cl44ParityEquiv : Krein16Idx ≃ (Fin 8 ⊕ Fin 8) where
  toFun i :=
    let idx : Fin 8 := ⟨4 * i.2.1.val + 2 * i.2.2.1.val + i.2.2.2.val, by omega⟩
    if (i.1.val + i.2.1.val + i.2.2.1.val + i.2.2.2.val) % 2 = 0 then Sum.inl idx
    else Sum.inr idx
  invFun s := match s with
    | Sum.inl k =>
        let b1 : Fin 2 := ⟨k.val / 4, by omega⟩
        let b2 : Fin 2 := ⟨(k.val / 2) % 2, by omega⟩
        let b3 : Fin 2 := ⟨k.val % 2, by omega⟩
        (⟨(b1.val + b2.val + b3.val) % 2, by omega⟩, b1, b2, b3)
    | Sum.inr k =>
        let b1 : Fin 2 := ⟨k.val / 4, by omega⟩
        let b2 : Fin 2 := ⟨(k.val / 2) % 2, by omega⟩
        let b3 : Fin 2 := ⟨k.val % 2, by omega⟩
        (⟨(b1.val + b2.val + b3.val + 1) % 2, by omega⟩, b1, b2, b3)
  left_inv i := by
    rcases i with ⟨b0, b1, b2, b3⟩
    fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;> rfl
  right_inv s := by rcases s with k | k <;> fin_cases k <;> rfl

private noncomputable def cl44ParityReindex :
    Matrix Krein16Idx Krein16Idx ℝ ≃ₐ[ℝ] Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ :=
  Matrix.reindexAlgEquiv ℝ ℝ cl44ParityEquiv

private theorem cl11Grad_entry (u v : Fin 2) :
    cl11Grad u v = if u = v then (if u = 0 then (1 : ℝ) else -1) else 0 := by
  fin_cases u <;> fin_cases v <;> simp [cl11Grad]

private theorem gamma44_entry (a b : Krein16Idx) :
    gamma44 a b =
      if a = b then
        (if (a.1.val + a.2.1.val + a.2.2.1.val + a.2.2.2.val) % 2 = 0 then (1 : ℝ) else -1)
      else 0 := by
  change tensor4 cl11Grad cl11Grad cl11Grad cl11Grad a b = _
  simp only [tensor4, cl11Grad_entry]
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
    rcases a with ⟨b0, b1, b2, b3⟩
    fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;> norm_num
  · simp only [hab, ite_false]
    by_cases h0 : a.1 = b.1
    · by_cases h1 : a.2.1 = b.2.1
      · by_cases h2 : a.2.2.1 = b.2.2.1
        · have h3 : a.2.2.2 ≠ b.2.2.2 := fun h3 =>
            hab (Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3)))
          simp [h3]
        · simp [h2]
      · simp [h1]
    · simp [h0]

/-- `(8_v, 8_s, 8_c)` triality tie-in: `so44TrialitySigma` conjugates the chiral split `(8_s, 8_c)`
in `gamma44CommutantEquivProdMat8` by an invertible parity-reversing `8×8` isomorphism `P, Q`
(`P * Q = 1`), exchanging the `+1` (`8_s`) and `-1` (`8_c`) spinor representations while `8_v` acts on
`Fin 8 → ℝ` via `so44InSo55` (`trialityFixedSo44Subalgebra ≃ g₂` stabilizes all three). -/
theorem so44TrialitySigma_chiral_spinor_exchange :
    ∃ (P Q : Matrix (Fin 8) (Fin 8) ℝ), P * Q = 1 ∧ Q * P = 1 ∧
      ∀ X : so44InSo55,
        let S := so44ChiralSpinorLieHom X
        so44ChiralSpinorLieHom (so44TrialitySigma X) = (P * S.2 * Q, Q * S.1 * P) := by
  have hgam : cl44ParityReindex gamma44 =
      Matrix.fromBlocks (1 : Matrix (Fin 8) (Fin 8) ℝ) 0 0 (-1) := by
    ext x y
    change gamma44 (cl44ParityEquiv.symm x) (cl44ParityEquiv.symm y) = _
    rw [gamma44_entry]
    rcases x with i | i <;> rcases y with j | j
    · by_cases hij : i = j
      · subst hij
        have hp : ((cl44ParityEquiv.symm (Sum.inl i)).1.val +
            (cl44ParityEquiv.symm (Sum.inl i)).2.1.val +
            (cl44ParityEquiv.symm (Sum.inl i)).2.2.1.val +
            (cl44ParityEquiv.symm (Sum.inl i)).2.2.2.val) % 2 = 0 := by
          dsimp [cl44ParityEquiv]; omega
        simp [hp]
      · have hne : cl44ParityEquiv.symm (Sum.inl i) ≠ cl44ParityEquiv.symm (Sum.inl j) :=
          cl44ParityEquiv.symm.injective.ne (by simp [hij])
        simp [hne, hij]
    · have hne : cl44ParityEquiv.symm (Sum.inl i) ≠ cl44ParityEquiv.symm (Sum.inr j) :=
        cl44ParityEquiv.symm.injective.ne (by simp)
      simp [hne]
    · have hne : cl44ParityEquiv.symm (Sum.inr i) ≠ cl44ParityEquiv.symm (Sum.inl j) :=
        cl44ParityEquiv.symm.injective.ne (by simp)
      simp [hne]
    · by_cases hij : i = j
      · subst hij
        have hp : ((cl44ParityEquiv.symm (Sum.inr i)).1.val +
            (cl44ParityEquiv.symm (Sum.inr i)).2.1.val +
            (cl44ParityEquiv.symm (Sum.inr i)).2.2.1.val +
            (cl44ParityEquiv.symm (Sum.inr i)).2.2.2.val) % 2 ≠ 0 := by
          dsimp [cl44ParityEquiv]; omega
        simp [hp]
      · have hne : cl44ParityEquiv.symm (Sum.inr i) ≠ cl44ParityEquiv.symm (Sum.inr j) :=
          cl44ParityEquiv.symm.injective.ne (by simp [hij])
        simp [hne, hij]
  have he0_anti : cl44Gen 0 * gamma44 = -(gamma44 * cl44Gen 0) :=
    eq_neg_of_add_eq_zero_left (gamma44_properties.2.2.2 0)
  have he0_sq : cl44Gen 0 * cl44Gen 0 = 1 := by rw [cl44Gen_sq 0]; simp
  have hanti_blk := congrArg cl44ParityReindex he0_anti
  rw [map_mul, map_neg, map_mul, hgam] at hanti_blk
  conv_lhs at hanti_blk => rw [← Matrix.fromBlocks_toBlocks (cl44ParityReindex (cl44Gen 0))]
  conv_rhs at hanti_blk => rw [← Matrix.fromBlocks_toBlocks (cl44ParityReindex (cl44Gen 0))]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.one_mul,
    Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.fromBlocks_neg, neg_neg] at hanti_blk
  have h11 : (cl44ParityReindex (cl44Gen 0)).toBlocks₁₁ = 0 := by
    have ht := congrArg Matrix.toBlocks₁₁ hanti_blk
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M i j) ht
    change (cl44ParityReindex (cl44Gen 0)).toBlocks₁₁ i j =
      -((cl44ParityReindex (cl44Gen 0)).toBlocks₁₁ i j) at hij
    change (cl44ParityReindex (cl44Gen 0)).toBlocks₁₁ i j = 0
    linarith
  have h22 : (cl44ParityReindex (cl44Gen 0)).toBlocks₂₂ = 0 := by
    have ht := congrArg Matrix.toBlocks₂₂ hanti_blk
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M i j) ht
    change -((cl44ParityReindex (cl44Gen 0)).toBlocks₂₂ i j) =
      (cl44ParityReindex (cl44Gen 0)).toBlocks₂₂ i j at hij
    change (cl44ParityReindex (cl44Gen 0)).toBlocks₂₂ i j = 0
    linarith
  let P := (cl44ParityReindex (cl44Gen 0)).toBlocks₁₂
  let Q := (cl44ParityReindex (cl44Gen 0)).toBlocks₂₁
  have he0_blk : cl44ParityReindex (cl44Gen 0) = Matrix.fromBlocks 0 P Q 0 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (cl44ParityReindex (cl44Gen 0)), h11, h22]
  have hsq_blk := congrArg cl44ParityReindex he0_sq
  rw [map_mul, _root_.map_one, he0_blk, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at hsq_blk
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at hsq_blk
  have hPQ : P * Q = 1 := congrArg Matrix.toBlocks₁₁ hsq_blk
  have hQP : Q * P = 1 := congrArg Matrix.toBlocks₂₂ hsq_blk
  refine ⟨P, Q, hPQ, hQP, fun X => ?_⟩
  let B := cl44BivectorToSo44LieEquiv.symm X
  have hsigB : cl44BivectorToSo44LieEquiv.symm (so44TrialitySigma X) = trialitySigma3 B := by
    change cl44BivectorToSo44LieEquiv.symm (cl44BivectorToSo44LieEquiv (trialitySigma3 B)) = _
    exact cl44BivectorToSo44LieEquiv.symm_apply_apply _
  have hgamB : B.1 * gamma44 = gamma44 * B.1 := by
    have hm := (cl44Bivector_mem_gamma44Commutant B gamma44 (Set.mem_singleton _))
    exact hm.symm
  have hgam_B_blk := congrArg cl44ParityReindex hgamB
  rw [map_mul, map_mul, hgam] at hgam_B_blk
  conv_lhs at hgam_B_blk => rw [← Matrix.fromBlocks_toBlocks (cl44ParityReindex B.1)]
  conv_rhs at hgam_B_blk => rw [← Matrix.fromBlocks_toBlocks (cl44ParityReindex B.1)]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.one_mul,
    Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul] at hgam_B_blk
  have hB12 : (cl44ParityReindex B.1).toBlocks₁₂ = 0 := by
    have ht := congrArg Matrix.toBlocks₁₂ hgam_B_blk
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M i j) ht
    change -((cl44ParityReindex B.1).toBlocks₁₂ i j) =
      (cl44ParityReindex B.1).toBlocks₁₂ i j at hij
    change (cl44ParityReindex B.1).toBlocks₁₂ i j = 0
    linarith
  have hB21 : (cl44ParityReindex B.1).toBlocks₂₁ = 0 := by
    have ht := congrArg Matrix.toBlocks₂₁ hgam_B_blk
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M i j) ht
    change (cl44ParityReindex B.1).toBlocks₂₁ i j =
      -((cl44ParityReindex B.1).toBlocks₂₁ i j) at hij
    change (cl44ParityReindex B.1).toBlocks₂₁ i j = 0
    linarith
  have hB_blk : cl44ParityReindex B.1 =
      Matrix.fromBlocks (cl44ParityReindex B.1).toBlocks₁₁ 0 0
        (cl44ParityReindex B.1).toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (cl44ParityReindex B.1), hB12, hB21]
  have hS_eq : so44ChiralSpinorLieHom X =
      ((cl44ParityReindex B.1).toBlocks₁₁, (cl44ParityReindex B.1).toBlocks₂₂) := rfl
  have hSigS_eq : so44ChiralSpinorLieHom (so44TrialitySigma X) =
      ((cl44ParityReindex (trialitySigma3 B).1).toBlocks₁₁,
       (cl44ParityReindex (trialitySigma3 B).1).toBlocks₂₂) := by
    change gamma44CommutantEquivProdMat8 ⟨(cl44BivectorToSo44LieEquiv.symm
      (so44TrialitySigma X)).1, _⟩ = _
    simp only [hsigB]
    rfl
  have hconj : cl44ParityReindex (trialitySigma3 B).1 =
      Matrix.fromBlocks (P * (cl44ParityReindex B.1).toBlocks₂₂ * Q) 0 0
        (Q * (cl44ParityReindex B.1).toBlocks₁₁ * P) := by
    change cl44ParityReindex (cl44Gen 0 * B.1 * cl44Gen 0) = _
    rw [map_mul, map_mul, he0_blk, hB_blk]
    simp [Matrix.fromBlocks_multiply]
  rw [hSigS_eq, hS_eq, hconj]
  rfl

end TrialityS3OnSo44

/-! ## Section 6: `so(5,5) ⊕ ℝ ≤ E₆(6)` 3-Grading (`16 ⊕ 46 ⊕ 16 = 78`) -/

section E66ThreeGrading

private def e6GradingHVec : H3Zorn ℝ :=
  { α₁ := -4 / 3, α₂ := 2 / 3, α₃ := 2 / 3, a := 0, b := 0, c := 0 }

private theorem e6GradingHVec_trace : linearTrace e6GradingHVec = 0 := by
  simp [linearTrace, e6GradingHVec]; ring

/-- Grading element `H_grad = L(-4/3 e₁ + 2/3 (e₂ + e₃)) ∈ h3zornCubicStabilizer`. -/
def e6GradingElement : h3zornCubicStabilizer :=
  ⟨jordanLmulLinear e6GradingHVec,
    (jordanLmul_mem_h3zornCubicStabilizer_iff e6GradingHVec).mpr e6GradingHVec_trace⟩

/-- Grade-0 subalgebra `so(5,5) ⊕ ℝ ≤ h3zornCubicStabilizer` (`⁅H_grad, T⁆ = 0`, `finrank = 46`). -/
def so55PlusR_in_E66 : LieSubalgebra ℝ h3zornCubicStabilizer where
  carrier := {T | ⁅e6GradingElement, T⁆ = 0}
  zero_mem' := lie_zero _
  add_mem' := fun {A B} hA hB => by change ⁅e6GradingElement, A + B⁆ = 0; rw [lie_add, hA, hB, add_zero]
  smul_mem' := fun c {A} hA => by change ⁅e6GradingElement, c • A⁆ = 0; rw [lie_smul, hA, smul_zero]
  lie_mem' := fun {A B} hA hB => by
    change ⁅e6GradingElement, ⁅A, B⁆⁆ = 0
    have hj := leibniz_lie e6GradingElement A B
    rw [hA, hB, zero_lie, lie_zero, add_zero] at hj
    exact hj

/-- Pure `so(5,5)` subalgebra inside `so55PlusR_in_E66` annihilating `h3_diag₁` (`finrank = 45`). -/
def so55InE66 : LieSubalgebra ℝ h3zornCubicStabilizer where
  carrier := {T | T ∈ so55PlusR_in_E66 ∧ T.1 h3_diag₁ = 0}
  zero_mem' := ⟨so55PlusR_in_E66.zero_mem, rfl⟩
  add_mem' := fun {A B} hA hB =>
    ⟨so55PlusR_in_E66.add_mem hA.1 hB.1, by
      change (A.1 + B.1) h3_diag₁ = 0
      simp [hA.2, hB.2]⟩
  smul_mem' := fun c {A} hA =>
    ⟨so55PlusR_in_E66.smul_mem c hA.1, by
      change (c • A.1) h3_diag₁ = 0
      rw [LinearMap.smul_apply, hA.2, smul_zero]⟩
  lie_mem' := fun {A B} hA hB => by
    refine ⟨so55PlusR_in_E66.lie_mem hA.1 hB.1, ?_⟩
    change (A.1 (B.1 h3_diag₁) - B.1 (A.1 h3_diag₁)) = 0
    rw [hA.2, hB.2, map_zero, map_zero, sub_self]

theorem so55InE66_le_so55PlusR : so55InE66 ≤ so55PlusR_in_E66 := fun _ h => h.1

/-- Grade `+1` (`16`-dimensional) subspace `{T ∈ h3zornCubicStabilizer | ⁅H_grad, T⁆ = T}`. -/
def e6GradePlusSubmodule : Submodule ℝ h3zornCubicStabilizer where
  carrier := {T | ⁅e6GradingElement, T⁆ = T}
  zero_mem' := lie_zero _
  add_mem' := fun {A B} hA hB => by change ⁅e6GradingElement, A + B⁆ = A + B; rw [lie_add, hA, hB]
  smul_mem' := fun c {A} hA => by change ⁅e6GradingElement, c • A⁆ = c • A; rw [lie_smul, hA]

/-- Grade `-1` (`16`-dimensional) subspace `{T ∈ h3zornCubicStabilizer | ⁅H_grad, T⁆ = -T}`. -/
def e6GradeMinusSubmodule : Submodule ℝ h3zornCubicStabilizer where
  carrier := {T | ⁅e6GradingElement, T⁆ = -T}
  zero_mem' := by change ⁅e6GradingElement, (0 : h3zornCubicStabilizer)⁆ = -0; simp
  add_mem' := fun {A B} hA hB => by change ⁅e6GradingElement, A + B⁆ = -(A + B); rw [lie_add, hA, hB, neg_add]
  smul_mem' := fun c {A} hA => by change ⁅e6GradingElement, c • A⁆ = -(c • A); rw [lie_smul, hA, smul_neg]

private theorem h3_diag1_mul_ext (X : H3Zorn ℝ) :
    h3_diag₁ * X = ({ α₁ := X.α₁, α₂ := 0, α₃ := 0, a := (1 / 2 : ℝ) • X.a, b := 0, c := (1 / 2 : ℝ) • X.c } : H3Zorn ℝ) := by
  have hdec : X = X.α₁ • h3_diag₁ + X.α₂ • h3_diag₂ + X.α₃ • h3_diag₃ +
      embedJ12 X.a + embedJ23 X.b + embedJ31 X.c := by
    apply ext_h3 <;> simp [h3_diag₁, h3_diag₂, h3_diag₃, embedJ12, embedJ23, embedJ31,
      add_readback, smul_readback, ZornVectorMatrix.add_zero, ZornVectorMatrix.smul_zero]
  conv_lhs => rw [hdec]
  simp only [mul_add, mul_smul_comm, h3_diag₁_mul_h3_diag₁, h3_diag₁_mul_h3_diag₂,
    h3_diag₁_mul_h3_diag₃, h3_diag₁_mul_embedJ12, h3_diag₁_mul_embedJ23, h3_diag₁_mul_embedJ31]
  apply ext_h3 <;> simp [h3_diag₁, embedJ12, embedJ31, add_readback, smul_readback,
    ZornVectorMatrix.add_zero, ZornVectorMatrix.smul_zero]

private theorem e6GradingHVec_eq_comb :
    e6GradingHVec = (-4 / 3 : ℝ) • h3_diag₁ + (2 / 3 : ℝ) • (h3_diag₂ + h3_diag₃) := by
  apply ext_h3 <;> simp [e6GradingHVec, h3_diag₁, h3_diag₂, h3_diag₃,
    add_readback, smul_readback, ZornVectorMatrix.add_zero, ZornVectorMatrix.smul_zero]

private theorem e6GradingElement_lie_eq {T : h3zornCubicStabilizer} :
    (⁅e6GradingElement, T⁆ : Module.End ℝ (H3Zorn ℝ)) =
      (-2 : ℝ) • ⁅jordanLmulLinear h3_diag₁, T.1⁆ := by
  have hL : (e6GradingElement : Module.End ℝ (H3Zorn ℝ)) =
      (2 / 3 : ℝ) • (1 : Module.End ℝ (H3Zorn ℝ)) - (2 : ℝ) • jordanLmulLinear h3_diag₁ := by
    change jordanLmulLinear e6GradingHVec = _
    have h1 : jordanLmulLinear (h3_diag₁ + (h3_diag₂ + h3_diag₃)) = 1 := by
      have h : h3_diag₁ + (h3_diag₂ + h3_diag₃) = (1 : H3Zorn ℝ) := by
        apply ext_h3 <;> simp [h3_diag₁, h3_diag₂, h3_diag₃, one_readback, add_readback,
          ZornVectorMatrix.add_zero]
      rw [h]
      apply LinearMap.ext; intro x
      exact candidateJordanMul_one_left x
    have hvec : e6GradingHVec =
        (2 / 3 : ℝ) • (h3_diag₁ + (h3_diag₂ + h3_diag₃)) - (2 : ℝ) • h3_diag₁ := by
      rw [e6GradingHVec_eq_comb]; module
    rw [hvec, map_sub, map_smul, map_smul, h1]
  rw [show (⁅e6GradingElement, T⁆ : Module.End ℝ (H3Zorn ℝ)) =
      ⁅(e6GradingElement : Module.End ℝ (H3Zorn ℝ)), T.1⁆ from rfl, hL]
  rw [sub_lie, smul_lie, smul_lie]
  have hone : ⁅(1 : Module.End ℝ (H3Zorn ℝ)), T.1⁆ = 0 := by
    change 1 * T.1 - T.1 * 1 = 0; simp
  rw [hone, smul_zero, zero_sub, ← neg_smul]

/-- Peirce-`1/2` carrier `ZornVectorMatrix ℝ × ZornVectorMatrix ℝ` (`dim = 16`). -/
abbrev PeirceHalfPair := ZornVectorMatrix ℝ × ZornVectorMatrix ℝ

def peirceHalfEmbed (p : PeirceHalfPair) : H3Zorn ℝ :=
  embedJ12 p.1 + embedJ31 p.2

private theorem peirceHalfEmbed_injective : Function.Injective peirceHalfEmbed := by
  intro p q hpq
  have ha := congrArg H3Zorn.a hpq
  have hc := congrArg H3Zorn.c hpq
  simp [peirceHalfEmbed, embedJ12, embedJ31, add_readback, ZornVectorMatrix.add_zero] at ha hc
  exact Prod.ext ha hc

private theorem lie_diag1_inner {x : H3Zorn ℝ} :
    ⁅jordanLmulLinear h3_diag₁, jordanLmulLinear x⁆ =
      (h3ZornJordanInnerDerivation h3_diag₁ x : Module.End ℝ (H3Zorn ℝ)) := by
  have h := structureOperator_lie_formula 0 0 h3_diag₁ x
  have h1 : structureOperator (0 : H3ZornF4Derivations) h3_diag₁ = jordanLmulLinear h3_diag₁ := by
    apply LinearMap.ext; intro y; simp [structureOperator, jordanLmulLinear]
  have h2 : structureOperator (0 : H3ZornF4Derivations) x = jordanLmulLinear x := by
    apply LinearMap.ext; intro y; simp [structureOperator, jordanLmulLinear]
  have h00 : ⁅((0 : H3ZornF4Derivations) : Module.End ℝ (H3Zorn ℝ)),
      ((0 : H3ZornF4Derivations) : Module.End ℝ (H3Zorn ℝ))⁆ = 0 := by
    change 0 * (0 : Module.End ℝ (H3Zorn ℝ)) - 0 * 0 = 0; simp
  have hj0 : jordanLmul (R := ℝ) (((0 : H3ZornF4Derivations) : Module.End ℝ (H3Zorn ℝ)) x -
      ((0 : H3ZornF4Derivations) : Module.End ℝ (H3Zorn ℝ)) h3_diag₁) = 0 := by
    apply LinearMap.ext; intro y; change ((0 : H3Zorn ℝ) - 0) * y = 0; rw [sub_self, zero_mul]
  rw [h1, h2, h00, zero_add, hj0, add_zero] at h
  exact h

private theorem lie_diag1_deriv {D : H3ZornF4Derivations} :
    ⁅jordanLmulLinear h3_diag₁, (D : Module.End ℝ (H3Zorn ℝ))⁆ =
      -jordanLmulLinear (D.1 h3_diag₁) := by
  have h := structureOperator_lie_formula 0 D h3_diag₁ 0
  have hL0 : structureOperator (0 : H3ZornF4Derivations) h3_diag₁ = jordanLmulLinear h3_diag₁ := by
    apply LinearMap.ext; intro y; simp [structureOperator, jordanLmulLinear]
  have hD0 : structureOperator D (0 : H3Zorn ℝ) = (D : Module.End ℝ (H3Zorn ℝ)) := by
    apply LinearMap.ext; intro y
    change D.1 y + 0 * y = D.1 y
    rw [zero_mul, add_zero]
  have hinner0 : (h3ZornJordanInnerDerivation h3_diag₁ 0 : Module.End ℝ (H3Zorn ℝ)) = 0 := by
    apply LinearMap.ext; intro y
    rw [h3ZornJordanInnerDerivation_apply, zero_mul, zero_mul, mul_zero, sub_self]; rfl
  have h0D : ⁅((0 : H3ZornF4Derivations) : Module.End ℝ (H3Zorn ℝ)),
      (D : Module.End ℝ (H3Zorn ℝ))⁆ = 0 := by
    change 0 * (D : Module.End ℝ (H3Zorn ℝ)) - (D : Module.End ℝ (H3Zorn ℝ)) * 0 = 0; simp
  have h0app : ((0 : H3ZornF4Derivations) : Module.End ℝ (H3Zorn ℝ)) (0 : H3Zorn ℝ) = 0 := rfl
  rw [hL0, hD0, hinner0, h0D, h0app, zero_add, zero_add, zero_sub] at h
  rw [h]
  apply LinearMap.ext; intro y
  change (-D.1 h3_diag₁) * y = -(D.1 h3_diag₁ * y)
  exact neg_mul _ _

private theorem peirceHalf_inner_apply_diag1 (p : PeirceHalfPair) :
    (h3ZornJordanInnerDerivation h3_diag₁ (peirceHalfEmbed p) : Module.End ℝ (H3Zorn ℝ)) h3_diag₁ =
      (-1 / 4 : ℝ) • peirceHalfEmbed p := by
  rw [h3ZornJordanInnerDerivation_apply]
  have hmul : h3_diag₁ * peirceHalfEmbed p = (1 / 2 : ℝ) • peirceHalfEmbed p := by
    simp [peirceHalfEmbed, mul_add]
  rw [h3_diag₁_mul_h3_diag₁, mul_comm (peirceHalfEmbed p) h3_diag₁, hmul, mul_smul_comm, hmul,
    smul_smul, ← sub_smul]
  norm_num

/-- Explicit `16`-dimensional embedding of `PeirceHalfPair` into `e6GradePlusSubmodule`. -/
def peirceHalfToGradePlus (p : PeirceHalfPair) : e6GradePlusSubmodule :=
  let x := peirceHalfEmbed p
  let Dx : H3ZornF4Derivations :=
    ⟨h3ZornJordanInnerDerivation h3_diag₁ x, h3ZornJordanInnerDerivation_mem_F4 h3_diag₁ x⟩
  let T : h3zornCubicStabilizer :=
    ⟨(2 : ℝ) • Dx.1 - jordanLmulLinear x, h3zornCubicStabilizer.sub_mem
      (h3zornCubicStabilizer.smul_mem 2 (H3ZornF4Derivations_le_h3zornCubicStabilizer Dx.2))
      ((jordanLmul_mem_h3zornCubicStabilizer_iff x).mpr (by
        simp [x, peirceHalfEmbed, linearTrace, embedJ12, embedJ31, add_readback]))⟩
  ⟨T, by
    apply Subtype.ext
    change (⁅e6GradingElement, T⁆ : Module.End ℝ (H3Zorn ℝ)) = T.1
    rw [e6GradingElement_lie_eq]
    have hL1 : ⁅jordanLmulLinear h3_diag₁, jordanLmulLinear x⁆ = Dx.1 := lie_diag1_inner
    have hD1 : ⁅jordanLmulLinear h3_diag₁, Dx.1⁆ = (1 / 4 : ℝ) • jordanLmulLinear x := by
      rw [lie_diag1_deriv, peirceHalf_inner_apply_diag1 p, map_smul, ← neg_smul]
      norm_num
      rfl
    change (-2 : ℝ) • ⁅jordanLmulLinear h3_diag₁, (2 : ℝ) • Dx.1 - jordanLmulLinear x⁆ =
      (2 : ℝ) • Dx.1 - jordanLmulLinear x
    rw [lie_sub, lie_smul, hD1, hL1]
    simp only [smul_sub, smul_smul]
    norm_num
    module⟩

/-- Explicit `16`-dimensional embedding of `PeirceHalfPair` into `e6GradeMinusSubmodule`. -/
def peirceHalfToGradeMinus (p : PeirceHalfPair) : e6GradeMinusSubmodule :=
  let x := peirceHalfEmbed p
  let Dx : H3ZornF4Derivations :=
    ⟨h3ZornJordanInnerDerivation h3_diag₁ x, h3ZornJordanInnerDerivation_mem_F4 h3_diag₁ x⟩
  let T : h3zornCubicStabilizer :=
    ⟨(2 : ℝ) • Dx.1 + jordanLmulLinear x, h3zornCubicStabilizer.add_mem
      (h3zornCubicStabilizer.smul_mem 2 (H3ZornF4Derivations_le_h3zornCubicStabilizer Dx.2))
      ((jordanLmul_mem_h3zornCubicStabilizer_iff x).mpr (by
        simp [x, peirceHalfEmbed, linearTrace, embedJ12, embedJ31, add_readback]))⟩
  ⟨T, by
    apply Subtype.ext
    change (⁅e6GradingElement, T⁆ : Module.End ℝ (H3Zorn ℝ)) = -T.1
    rw [e6GradingElement_lie_eq]
    have hL1 : ⁅jordanLmulLinear h3_diag₁, jordanLmulLinear x⁆ = Dx.1 := lie_diag1_inner
    have hD1 : ⁅jordanLmulLinear h3_diag₁, Dx.1⁆ = (1 / 4 : ℝ) • jordanLmulLinear x := by
      rw [lie_diag1_deriv, peirceHalf_inner_apply_diag1 p, map_smul, ← neg_smul]
      norm_num
      rfl
    change (-2 : ℝ) • ⁅jordanLmulLinear h3_diag₁, (2 : ℝ) • Dx.1 + jordanLmulLinear x⁆ =
      -((2 : ℝ) • Dx.1 + jordanLmulLinear x)
    rw [lie_add, lie_smul, hD1, hL1]
    simp only [smul_add, smul_smul]
    norm_num⟩

private theorem peirceHalfToGradePlus_inj : Function.Injective peirceHalfToGradePlus := by
  intro p q hpq
  apply peirceHalfEmbed_injective
  have h1 := congrArg (fun Z : e6GradePlusSubmodule => Z.1.1 h3_diag₁) hpq
  have hp : (peirceHalfToGradePlus p).1.1 h3_diag₁ = -(peirceHalfEmbed p) := by
    change ((2 : ℝ) • (h3ZornJordanInnerDerivation h3_diag₁ (peirceHalfEmbed p) :
      Module.End ℝ (H3Zorn ℝ)) - jordanLmulLinear (peirceHalfEmbed p)) h3_diag₁ = _
    rw [LinearMap.sub_apply, LinearMap.smul_apply, peirceHalf_inner_apply_diag1 p, smul_smul]
    have hmul : jordanLmulLinear (peirceHalfEmbed p) h3_diag₁ =
        (1 / 2 : ℝ) • peirceHalfEmbed p := by
      change peirceHalfEmbed p * h3_diag₁ = _
      rw [mul_comm]; simp [peirceHalfEmbed, mul_add]
    rw [hmul, ← sub_smul]; norm_num
  have hq : (peirceHalfToGradePlus q).1.1 h3_diag₁ = -(peirceHalfEmbed q) := by
    change ((2 : ℝ) • (h3ZornJordanInnerDerivation h3_diag₁ (peirceHalfEmbed q) :
      Module.End ℝ (H3Zorn ℝ)) - jordanLmulLinear (peirceHalfEmbed q)) h3_diag₁ = _
    rw [LinearMap.sub_apply, LinearMap.smul_apply, peirceHalf_inner_apply_diag1 q, smul_smul]
    have hmul : jordanLmulLinear (peirceHalfEmbed q) h3_diag₁ =
        (1 / 2 : ℝ) • peirceHalfEmbed q := by
      change peirceHalfEmbed q * h3_diag₁ = _
      rw [mul_comm]; simp [peirceHalfEmbed, mul_add]
    rw [hmul, ← sub_smul]; norm_num
  rw [hp, hq] at h1
  exact neg_inj.mp h1

private theorem peirceHalfToGradeMinus_inj : Function.Injective peirceHalfToGradeMinus := by
  intro p q hpq
  apply peirceHalfEmbed_injective
  have h1 := congrArg (fun Z : e6GradeMinusSubmodule => Z.1.1 (1 : H3Zorn ℝ)) hpq
  have heval : ∀ r : PeirceHalfPair, (peirceHalfToGradeMinus r).1.1 (1 : H3Zorn ℝ) =
      peirceHalfEmbed r := fun r => by
    change ((2 : ℝ) • (h3ZornJordanInnerDerivation h3_diag₁ (peirceHalfEmbed r) :
      Module.End ℝ (H3Zorn ℝ)) + jordanLmulLinear (peirceHalfEmbed r)) 1 = _
    rw [LinearMap.add_apply, LinearMap.smul_apply]
    have hd1 : (h3ZornJordanInnerDerivation h3_diag₁ (peirceHalfEmbed r) :
        Module.End ℝ (H3Zorn ℝ)) 1 = 0 :=
      h3ZornF4_derivation_apply_one_eq_zero ⟨_, h3ZornJordanInnerDerivation_mem_F4 _ _⟩
    rw [hd1, smul_zero, zero_add]
    change peirceHalfEmbed r * 1 = _
    exact candidateJordanMul_one_right _
  rw [heval p, heval q] at h1
  exact h1

private theorem peirceHalfEmbed_add (p q : PeirceHalfPair) :
    peirceHalfEmbed (p + q) = peirceHalfEmbed p + peirceHalfEmbed q := by
  apply ext_h3 <;> simp [peirceHalfEmbed, embedJ12, embedJ31, add_readback,
    ZornVectorMatrix.add_zero]

private theorem peirceHalfEmbed_smul (c : ℝ) (p : PeirceHalfPair) :
    peirceHalfEmbed (c • p) = c • peirceHalfEmbed p := by
  apply ext_h3 <;> simp [peirceHalfEmbed, embedJ12, embedJ31, smul_readback,
    ZornVectorMatrix.smul_zero]

/-- Linear maps embedding `PeirceHalfPair` (`dim = 16`) into `e6GradePlusSubmodule` and
`e6GradeMinusSubmodule`, proving `16 ≤ finrank`. -/
private def peirceHalfPlusLM : PeirceHalfPair →ₗ[ℝ] e6GradePlusSubmodule where
  toFun := peirceHalfToGradePlus
  map_add' p q := by
    apply Subtype.ext; apply Subtype.ext; apply LinearMap.ext; intro x
    change (2 : ℝ) • (h3_diag₁ * (peirceHalfEmbed (p + q) * x) -
        peirceHalfEmbed (p + q) * (h3_diag₁ * x)) - peirceHalfEmbed (p + q) * x =
      ((2 : ℝ) • (h3_diag₁ * (peirceHalfEmbed p * x) -
        peirceHalfEmbed p * (h3_diag₁ * x)) - peirceHalfEmbed p * x) +
      ((2 : ℝ) • (h3_diag₁ * (peirceHalfEmbed q * x) -
        peirceHalfEmbed q * (h3_diag₁ * x)) - peirceHalfEmbed q * x)
    rw [peirceHalfEmbed_add, add_mul, add_mul, mul_add, smul_sub, smul_sub, smul_sub]
    module
  map_smul' c p := by
    apply Subtype.ext; apply Subtype.ext; apply LinearMap.ext; intro x
    change (2 : ℝ) • (h3_diag₁ * (peirceHalfEmbed (c • p) * x) -
        peirceHalfEmbed (c • p) * (h3_diag₁ * x)) - peirceHalfEmbed (c • p) * x =
      c • ((2 : ℝ) • (h3_diag₁ * (peirceHalfEmbed p * x) -
        peirceHalfEmbed p * (h3_diag₁ * x)) - peirceHalfEmbed p * x)
    rw [peirceHalfEmbed_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_sub, smul_sub,
      smul_sub, smul_comm 2 c]
    module

private def peirceHalfMinusLM : PeirceHalfPair →ₗ[ℝ] e6GradeMinusSubmodule where
  toFun := peirceHalfToGradeMinus
  map_add' p q := by
    apply Subtype.ext; apply Subtype.ext; apply LinearMap.ext; intro x
    change (2 : ℝ) • (h3_diag₁ * (peirceHalfEmbed (p + q) * x) -
        peirceHalfEmbed (p + q) * (h3_diag₁ * x)) + peirceHalfEmbed (p + q) * x =
      ((2 : ℝ) • (h3_diag₁ * (peirceHalfEmbed p * x) -
        peirceHalfEmbed p * (h3_diag₁ * x)) + peirceHalfEmbed p * x) +
      ((2 : ℝ) • (h3_diag₁ * (peirceHalfEmbed q * x) -
        peirceHalfEmbed q * (h3_diag₁ * x)) + peirceHalfEmbed q * x)
    rw [peirceHalfEmbed_add, add_mul, add_mul, mul_add, smul_sub, smul_sub, smul_sub]
    module
  map_smul' c p := by
    apply Subtype.ext; apply Subtype.ext; apply LinearMap.ext; intro x
    change (2 : ℝ) • (h3_diag₁ * (peirceHalfEmbed (c • p) * x) -
        peirceHalfEmbed (c • p) * (h3_diag₁ * x)) + peirceHalfEmbed (c • p) * x =
      c • ((2 : ℝ) • (h3_diag₁ * (peirceHalfEmbed p * x) -
        peirceHalfEmbed p * (h3_diag₁ * x)) + peirceHalfEmbed p * x)
    rw [peirceHalfEmbed_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
      smul_comm 2 c]
    module

private def f4EvalDiag1 : H3ZornF4Derivations →ₗ[ℝ] PeirceHalfPair where
  toFun D := ((D.1 h3_diag₁).a, (D.1 h3_diag₁).c)
  map_add' D E := by ext <;> simp [add_readback]
  map_smul' c D := by ext <;> simp [smul_readback]

private theorem f4EvalDiag1_surjective : Function.Surjective f4EvalDiag1 := by
  intro p
  let D : H3ZornF4Derivations :=
    ⟨(-4 : ℝ) • (h3ZornJordanInnerDerivation h3_diag₁ (peirceHalfEmbed p) :
        Module.End ℝ (H3Zorn ℝ)),
      Submodule.smul_mem _ (-4) (h3ZornJordanInnerDerivation_mem_F4 h3_diag₁ (peirceHalfEmbed p))⟩
  refine ⟨D, ?_⟩
  have h1 : D.1 h3_diag₁ = peirceHalfEmbed p := by
    change (-4 : ℝ) • ((h3ZornJordanInnerDerivation h3_diag₁ (peirceHalfEmbed p) :
      Module.End ℝ (H3Zorn ℝ)) h3_diag₁) = peirceHalfEmbed p
    rw [peirceHalf_inner_apply_diag1 p, smul_smul]
    norm_num
  ext <;> simp [f4EvalDiag1, h1, peirceHalfEmbed, embedJ12, embedJ31, add_readback,
    ZornVectorMatrix.add_zero]

private theorem f4EvalDiag1_ker_le_so55InE66 (D : H3ZornF4Derivations)
    (hD : D ∈ LinearMap.ker f4EvalDiag1) :
    (⟨D.1, H3ZornF4Derivations_le_h3zornCubicStabilizer D.2⟩ : h3zornCubicStabilizer) ∈
      so55InE66 := by
  have hleib := D.2 h3_diag₁ h3_diag₁
  rw [h3_diag₁_mul_h3_diag₁] at hleib
  have h2 : D.1 h3_diag₁ = (2 : ℝ) • (h3_diag₁ * D.1 h3_diag₁) := by
    conv_lhs => rw [hleib]
    rw [mul_comm (D.1 h3_diag₁) h3_diag₁, ← two_smul ℝ]
  rw [h3_diag1_mul_ext] at h2
  have ha0 : (D.1 h3_diag₁).a = 0 := by simpa [f4EvalDiag1] using congrArg Prod.fst hD
  have hc0 : (D.1 h3_diag₁).c = 0 := by simpa [f4EvalDiag1] using congrArg Prod.snd hD
  have hα₁ : (D.1 h3_diag₁).α₁ = 0 := by
    have := congrArg H3Zorn.α₁ h2; simp [smul_readback] at this; linarith
  have hα₂ : (D.1 h3_diag₁).α₂ = 0 := by
    have := congrArg H3Zorn.α₂ h2; simp [smul_readback] at this; exact this
  have hα₃ : (D.1 h3_diag₁).α₃ = 0 := by
    have := congrArg H3Zorn.α₃ h2; simp [smul_readback] at this; exact this
  have hb : (D.1 h3_diag₁).b = 0 := by
    have := congrArg H3Zorn.b h2; simp [smul_readback] at this; exact this
  have he1 : D.1 h3_diag₁ = 0 := by
    apply ext_h3 <;> simp [hα₁, hα₂, hα₃, ha0, hb, hc0]
  refine ⟨?_, he1⟩
  apply Subtype.ext
  change (⁅e6GradingElement, (⟨D.1, H3ZornF4Derivations_le_h3zornCubicStabilizer D.2⟩ :
    h3zornCubicStabilizer)⁆ : Module.End ℝ (H3Zorn ℝ)) = 0
  rw [e6GradingElement_lie_eq]
  change (-2 : ℝ) • ⁅jordanLmulLinear h3_diag₁, D.1⁆ = 0
  rw [lie_diag1_deriv, he1, map_zero, neg_zero, smul_zero]

private theorem zvm_add_zero (x : ZornVectorMatrix ℝ) : ZornVectorMatrix.add x 0 = x :=
  ZornVectorMatrix.add_zero x

private theorem zvm_zero_add (x : ZornVectorMatrix ℝ) : ZornVectorMatrix.add 0 x = x :=
  ZornVectorMatrix.zero_add x

private theorem zvm_norm_zero : ZornVectorMatrix.norm (0 : ZornVectorMatrix ℝ) = 0 :=
  ZornVectorMatrix.norm_zero

private theorem zvm_smul_zero (r : ℝ) : ZornVectorMatrix.smul r (0 : ZornVectorMatrix ℝ) = 0 :=
  ZornVectorMatrix.smul_zero r

private theorem zvm_sub_zero (x : ZornVectorMatrix ℝ) : ZornVectorMatrix.sub x 0 = x :=
  ZornVectorMatrix.sub_zero x

private theorem zvm_conj_zero : ZornVectorMatrix.conj (0 : ZornVectorMatrix ℝ) = 0 :=
  ZornVectorMatrix.conj_zero

private theorem zvm_mul_zero (x : ZornVectorMatrix ℝ) : ZornVectorMatrix.mul x 0 = 0 :=
  ZornVectorMatrix.mul_zero x

private theorem zvm_zero_mul (x : ZornVectorMatrix ℝ) : ZornVectorMatrix.mul 0 x = 0 :=
  ZornVectorMatrix.zero_mul x

private theorem zvm_trace_zero : ZornVectorMatrix.trace (0 : ZornVectorMatrix ℝ) = 0 :=
  ZornVectorMatrix.trace_zero

private theorem diag1_commutes_peirce01 {a : H3Zorn ℝ} (ha : a.a = 0 ∧ a.c = 0) :
    ⁅jordanLmulLinear h3_diag₁, jordanLmulLinear a⁆ = 0 := by
  rw [lie_diag1_inner]
  apply LinearMap.ext; intro y
  rw [h3ZornJordanInnerDerivation_apply]
  change h3_diag₁ * (a * y) - a * (h3_diag₁ * y) = 0
  let a0 : H3Zorn ℝ := { α₁ := 0, α₂ := a.α₂, α₃ := a.α₃, a := 0, b := a.b, c := 0 }
  let yP0 : H3Zorn ℝ := { α₁ := 0, α₂ := y.α₂, α₃ := y.α₃, a := 0, b := y.b, c := 0 }
  have ha0 : a = a.α₁ • h3_diag₁ + a0 := by
    apply ext_h3 <;> simp [a0, h3_diag₁, add_readback, smul_readback, ha.1, ha.2]
  have hy0 : y = y.α₁ • h3_diag₁ + yP0 + peirceHalfEmbed (y.a, y.c) := by
    apply ext_h3 <;> simp [yP0, h3_diag₁, peirceHalfEmbed, embedJ12, embedJ31, add_readback,
      smul_readback]
  have ha0_e1 : a0 * h3_diag₁ = 0 := by
    rw [mul_comm, h3_diag1_mul_ext]
    apply ext_h3 <;> simp [a0]
  have hy0_e1 : h3_diag₁ * yP0 = 0 := by
    rw [h3_diag1_mul_ext]
    apply ext_h3 <;> simp [yP0]
  have ha0_yP0_e1 : h3_diag₁ * (a0 * yP0) = 0 := by
    have hmul : (a0 * yP0).α₁ = 0 ∧ (a0 * yP0).a = 0 ∧ (a0 * yP0).c = 0 := by
      change (candidateJordanMul a0 yP0).α₁ = 0 ∧ (candidateJordanMul a0 yP0).a = 0 ∧
        (candidateJordanMul a0 yP0).c = 0
      simp only [candidateJordanMul_trace_formula, H3Zorn.crossProduct, adjointQuad, a0, yP0,
        linearTrace, one_readback, add_readback, sub_readback, smul_readback,
        zvm_add_zero, zvm_norm_zero, zvm_smul_zero, zvm_sub_zero,
        zvm_zero_mul, zvm_mul_zero, zvm_conj_zero,
        mul_zero, sub_zero, zero_add, add_zero]
      refine ⟨by ring, ?_, ?_⟩ <;>
        (ext i <;> simp [ZornVectorMatrix.add, ZornVectorMatrix.sub, ZornVectorMatrix.smul,
          ZornVectorMatrix.neg])
    rw [h3_diag1_mul_ext]
    apply ext_h3 <;> simp [hmul.1, hmul.2.1, hmul.2.2]
  have hyhalf_e1 : h3_diag₁ * peirceHalfEmbed (y.a, y.c) =
      (1 / 2 : ℝ) • peirceHalfEmbed (y.a, y.c) := by
    simp [peirceHalfEmbed, mul_add]
  have ha0_yhalf : h3_diag₁ * (a0 * peirceHalfEmbed (y.a, y.c)) =
      (1 / 2 : ℝ) • (a0 * peirceHalfEmbed (y.a, y.c)) := by
    have hm : (a0 * peirceHalfEmbed (y.a, y.c)).α₁ = 0 ∧
        (a0 * peirceHalfEmbed (y.a, y.c)).α₂ = 0 ∧
        (a0 * peirceHalfEmbed (y.a, y.c)).α₃ = 0 ∧
        (a0 * peirceHalfEmbed (y.a, y.c)).b = 0 := by
      change (candidateJordanMul a0 (peirceHalfEmbed (y.a, y.c))).α₁ = 0 ∧
        (candidateJordanMul a0 (peirceHalfEmbed (y.a, y.c))).α₂ = 0 ∧
        (candidateJordanMul a0 (peirceHalfEmbed (y.a, y.c))).α₃ = 0 ∧
        (candidateJordanMul a0 (peirceHalfEmbed (y.a, y.c))).b = 0
      simp only [candidateJordanMul_trace_formula, H3Zorn.crossProduct, adjointQuad, a0,
        peirceHalfEmbed, embedJ12, embedJ31, linearTrace, one_readback, add_readback,
        sub_readback, smul_readback, zvm_add_zero, zvm_zero_add, zvm_norm_zero,
        zvm_smul_zero, zvm_sub_zero, zvm_zero_mul, zvm_mul_zero, zvm_conj_zero,
        mul_zero, zero_mul, sub_zero, add_zero, zero_add]
      refine ⟨by ring, by ring, by ring, ?_⟩
      ext i <;> simp [ZornVectorMatrix.add, ZornVectorMatrix.sub, ZornVectorMatrix.smul,
        ZornVectorMatrix.neg]
    rw [h3_diag1_mul_ext]
    apply ext_h3 <;> simp [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, smul_readback]
  rw [ha0, hy0]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ha0_e1, hy0_e1,
    ha0_yP0_e1, hyhalf_e1, ha0_yhalf, h3_diag₁_mul_h3_diag₁, smul_zero,
    add_zero, zero_add, smul_smul]
  module

/-- Embedding `(D ∈ ker f4EvalDiag1) ⊕ (a ∈ P₀(e₁) ∩ traceZero)` (`36 + 9 = 45`D) into `so55InE66`. -/
abbrev Peirce0TraceZero : Submodule ℝ (H3Zorn ℝ) where
  carrier := {a | a.α₁ = 0 ∧ a.a = 0 ∧ a.c = 0 ∧ linearTrace a = 0}
  zero_mem' := ⟨rfl, rfl, rfl, by simp [linearTrace]⟩
  add_mem' := fun {x y} hx hy =>
    ⟨by simp [add_readback, hx.1, hy.1], by simp [add_readback, hx.2.1, hy.2.1],
      by simp [add_readback, hx.2.2.1, hy.2.2.1],
      by simp [linearTrace, add_readback] at *; linarith⟩
  smul_mem' := fun c {x} hx =>
    ⟨by simp [smul_readback, hx.1], by simp [smul_readback, hx.2.1],
      by simp [smul_readback, hx.2.2.1],
      by have ht := hx.2.2.2; simp only [linearTrace, smul_readback] at ht ⊢; linear_combination c * ht⟩

private def peirce0TraceZeroEquiv : Peirce0TraceZero ≃ₗ[ℝ] (ℝ × ZornVectorMatrix ℝ) where
  toFun a := (a.1.α₂, a.1.b)
  invFun p := ⟨{ α₁ := 0, α₂ := p.1, α₃ := -p.1, a := 0, b := p.2, c := 0 },
    rfl, rfl, rfl, by simp [linearTrace]⟩
  left_inv a := by
    apply Subtype.ext; apply ext_h3
    · exact a.2.1.symm
    · rfl
    · have htr := a.2.2.2.2
      simp [linearTrace, a.2.1] at htr; linarith
    · exact a.2.2.1.symm
    · rfl
    · exact a.2.2.2.1.symm
  right_inv p := by ext <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem finrank_peirce0TraceZero : Module.finrank ℝ Peirce0TraceZero = 9 := by
  rw [LinearEquiv.finrank_eq peirce0TraceZeroEquiv, Module.finrank_prod, Module.finrank_self,
    finrank_zornVectorMatrix]

private theorem peirce0TraceZero_mem_so55InE66 (a : Peirce0TraceZero) :
    (⟨jordanLmulLinear a.1,
      (jordanLmul_mem_h3zornCubicStabilizer_iff a.1).mpr a.2.2.2.2⟩ :
      h3zornCubicStabilizer) ∈ so55InE66 := by
  refine ⟨?_, ?_⟩
  · apply Subtype.ext
    change (⁅e6GradingElement, (⟨jordanLmulLinear a.1,
      (jordanLmul_mem_h3zornCubicStabilizer_iff a.1).mpr a.2.2.2.2⟩ :
      h3zornCubicStabilizer)⁆ : Module.End ℝ (H3Zorn ℝ)) = 0
    rw [e6GradingElement_lie_eq, diag1_commutes_peirce01 ⟨a.2.2.1, a.2.2.2.1⟩, smul_zero]
  · change a.1 * h3_diag₁ = 0
    rw [mul_comm, h3_diag1_mul_ext]
    apply ext_h3 <;> simp [a.2.1, a.2.2.1, a.2.2.2.1]

private noncomputable def e6Embed45Left : LinearMap.ker f4EvalDiag1 →ₗ[ℝ] so55InE66 where
  toFun D := ⟨⟨D.1.1, H3ZornF4Derivations_le_h3zornCubicStabilizer D.1.2⟩,
    f4EvalDiag1_ker_le_so55InE66 D.1 D.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def e6Embed45Right : Peirce0TraceZero →ₗ[ℝ] so55InE66 where
  toFun a := ⟨⟨jordanLmulLinear a.1,
    (jordanLmul_mem_h3zornCubicStabilizer_iff a.1).mpr a.2.2.2.2⟩,
    peirce0TraceZero_mem_so55InE66 a⟩
  map_add' a b := by
    apply Subtype.ext; apply Subtype.ext
    exact jordanLmulLinear.map_add a.1 b.1
  map_smul' c a := by
    apply Subtype.ext; apply Subtype.ext
    exact jordanLmulLinear.map_smul c a.1

private noncomputable def e6Embed45 :
    (LinearMap.ker f4EvalDiag1 × Peirce0TraceZero) →ₗ[ℝ] so55InE66 :=
  e6Embed45Left.comp (LinearMap.fst ℝ (LinearMap.ker f4EvalDiag1) Peirce0TraceZero) +
    e6Embed45Right.comp (LinearMap.snd ℝ (LinearMap.ker f4EvalDiag1) Peirce0TraceZero)

private theorem e6Embed45_injective : Function.Injective e6Embed45 := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨D, a⟩ h
  have h0 : D.1.1 + jordanLmulLinear a.1 = 0 := congrArg (fun z : so55InE66 => z.1.1) h
  have h1 := LinearMap.ext_iff.mp h0 (1 : H3Zorn ℝ)
  have ha1 : a.1 = 0 := by
    change D.1.1 1 + a.1 * (1 : H3Zorn ℝ) = 0 at h1
    rw [h3ZornF4_derivation_apply_one_eq_zero D.1, zero_add] at h1
    exact (candidateJordanMul_one_right a.1).symm.trans h1
  have ha0 : a = 0 := Subtype.ext ha1
  have hD0 : D = 0 := by
    apply Subtype.ext; apply Subtype.ext
    rw [ha1, map_zero, add_zero] at h0
    exact h0
  exact Prod.ext hD0 ha0

private noncomputable def e6Embed46 : (so55InE66 × ℝ) →ₗ[ℝ] so55PlusR_in_E66 where
  toFun := fun p =>
    ⟨p.1.1 + p.2 • e6GradingElement,
      so55PlusR_in_E66.add_mem p.1.2.1 (so55PlusR_in_E66.smul_mem p.2 (lie_self _))⟩
  map_add' := fun p q => by apply Subtype.ext; simp [add_smul]; abel
  map_smul' := fun c p => by apply Subtype.ext; simp [smul_add, smul_smul]

private theorem e6Embed46_injective : Function.Injective e6Embed46 := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨T, c⟩ h
  have hval : (T.1.1 + c • e6GradingElement.1) h3_diag₁ = 0 :=
    congrArg (fun z : so55PlusR_in_E66 => z.1.1 h3_diag₁) h
  have hT0 : T.1.1 h3_diag₁ = 0 := T.2.2
  have hH : e6GradingElement.1 h3_diag₁ = (-4 / 3 : ℝ) • h3_diag₁ := by
    change e6GradingHVec * h3_diag₁ = _
    rw [mul_comm, h3_diag1_mul_ext]
    apply ext_h3 <;> simp [e6GradingHVec, h3_diag₁, smul_readback, ZornVectorMatrix.smul_zero]
  rw [LinearMap.add_apply, LinearMap.smul_apply, hT0, hH, zero_add, smul_smul] at hval
  have hc0 : c = 0 := by
    have ha1 := congrArg H3Zorn.α₁ hval
    simp [h3_diag₁, smul_readback] at ha1
    linarith
  have hT' : T = 0 := by
    apply Subtype.ext
    have h0 := congrArg Subtype.val h
    change T.1 + c • e6GradingElement = 0 at h0
    rw [hc0, zero_smul, add_zero] at h0
    exact h0
  exact Prod.ext hT' hc0

/-- Direct-sum certification of the `E₆(6)` 3-grading `16 ⊕ 46 ⊕ 16 = 78` (`so(5,5) ⊕ ℝ ≤ E₆(6)`):
`e6GradePlusSubmodule` (`16`), `so55PlusR_in_E66` (`46 = 45 + 1`), and `e6GradeMinusSubmodule` (`16`). -/
theorem e6_three_grading_dimensions :
    Module.finrank ℝ h3zornCubicStabilizer = 78 ∧
    Module.finrank ℝ e6GradePlusSubmodule = 16 ∧
    Module.finrank ℝ so55InE66 = 45 ∧
    Module.finrank ℝ so55PlusR_in_E66 = 46 ∧
    Module.finrank ℝ e6GradeMinusSubmodule = 16 ∧
    (e6GradePlusSubmodule ⊔ so55PlusR_in_E66.toSubmodule ⊔ e6GradeMinusSubmodule = ⊤) := by
  have h16_half : Module.finrank ℝ PeirceHalfPair = 16 := by
    rw [Module.finrank_prod, finrank_zornVectorMatrix]
  have hplus_ge : 16 ≤ Module.finrank ℝ e6GradePlusSubmodule := by
    rw [← h16_half]
    have hinj : Function.Injective peirceHalfPlusLM := peirceHalfToGradePlus_inj
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hminus_ge : 16 ≤ Module.finrank ℝ e6GradeMinusSubmodule := by
    rw [← h16_half]
    have hinj : Function.Injective peirceHalfMinusLM := peirceHalfToGradeMinus_inj
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hker_f4 : Module.finrank ℝ (LinearMap.ker f4EvalDiag1) = 36 := by
    have hnd := LinearMap.finrank_range_add_finrank_ker f4EvalDiag1
    have hrng : LinearMap.range f4EvalDiag1 = ⊤ :=
      LinearMap.range_eq_top.mpr f4EvalDiag1_surjective
    rw [hrng, finrank_top, h16_half, finrank_H3ZornF4Derivations] at hnd
    omega
  have h45_le : 45 ≤ Module.finrank ℝ so55InE66 := by
    have h := LinearMap.finrank_le_finrank_of_injective e6Embed45_injective
    rw [Module.finrank_prod, hker_f4, finrank_peirce0TraceZero] at h
    exact h
  have h46_le : 46 ≤ Module.finrank ℝ so55PlusR_in_E66 := by
    have h := LinearMap.finrank_le_finrank_of_injective e6Embed46_injective
    rw [Module.finrank_prod, Module.finrank_self] at h
    omega
  have hsplit3 : ∀ {x y z : h3zornCubicStabilizer},
      x ∈ e6GradePlusSubmodule → y ∈ so55PlusR_in_E66 → z ∈ e6GradeMinusSubmodule →
      x + y + z = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
    intro x y z hx hy hz hsum
    have h1 := congrArg (fun w => ⁅e6GradingElement, w⁆) hsum
    rw [lie_add, lie_add, hx, hy, hz, lie_zero, add_zero] at h1
    have h2 := congrArg (fun w => ⁅e6GradingElement, w⁆) h1
    rw [lie_add, hx, lie_neg, hz, neg_neg, lie_zero] at h2
    have hxx : x + x = 0 := by
      calc x + x = (x + -z) + (x + z) := by abel
        _ = 0 + 0 := by rw [h1, h2]
        _ = 0 := zero_add 0
    have hx2 : (2 : ℝ) • x = 0 := by
      rw [two_smul]; exact hxx
    have hx0 : x = 0 := (smul_eq_zero.mp hx2).resolve_left two_ne_zero
    have hz0 : z = 0 := by rw [hx0, zero_add] at h2; exact h2
    have hy0 : y = 0 := by rw [hx0, hz0, zero_add, add_zero] at hsum; exact hsum
    exact ⟨hx0, hy0, hz0⟩
  have hdisj_p_0m : Disjoint e6GradePlusSubmodule
      (so55PlusR_in_E66.toSubmodule ⊔ e6GradeMinusSubmodule) := by
    rw [Submodule.disjoint_def]
    intro x hx hyz
    rcases Submodule.mem_sup.mp hyz with ⟨y, hy, z, hz, hyzeq⟩
    have := hsplit3 (e6GradePlusSubmodule.neg_mem hx) hy hz (by rw [← hyzeq]; abel)
    exact neg_eq_zero.mp this.1
  have hdisj_0_m : Disjoint so55PlusR_in_E66.toSubmodule e6GradeMinusSubmodule := by
    rw [Submodule.disjoint_def]
    intro y hy hz
    have := hsplit3 e6GradePlusSubmodule.zero_mem hy (e6GradeMinusSubmodule.neg_mem hz) (by simp)
    exact this.2.1
  have hfin_sup : Module.finrank ℝ
      ↥(e6GradePlusSubmodule ⊔ so55PlusR_in_E66.toSubmodule ⊔ e6GradeMinusSubmodule) =
      Module.finrank ℝ e6GradePlusSubmodule + Module.finrank ℝ so55PlusR_in_E66 +
        Module.finrank ℝ e6GradeMinusSubmodule := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq e6GradePlusSubmodule
      (so55PlusR_in_E66.toSubmodule ⊔ e6GradeMinusSubmodule)
    rw [hdisj_p_0m.eq_bot, finrank_bot, add_zero] at h1
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq so55PlusR_in_E66.toSubmodule
      e6GradeMinusSubmodule
    rw [hdisj_0_m.eq_bot, finrank_bot, add_zero] at h2
    rw [sup_assoc, h1, h2]
    exact (add_assoc _ _ _).symm
  have hle_78 : Module.finrank ℝ
      ↥(e6GradePlusSubmodule ⊔ so55PlusR_in_E66.toSubmodule ⊔ e6GradeMinusSubmodule) ≤ 78 := by
    rw [← finrank_h3zornCubicStabilizer]
    exact Submodule.finrank_le _
  have hsum_le : Module.finrank ℝ e6GradePlusSubmodule + Module.finrank ℝ so55PlusR_in_E66 +
      Module.finrank ℝ e6GradeMinusSubmodule ≤ 78 := by
    rw [← hfin_sup]; exact hle_78
  have hfin_p : Module.finrank ℝ e6GradePlusSubmodule = 16 := by omega
  have hfin_0 : Module.finrank ℝ so55PlusR_in_E66 = 46 := by omega
  have hfin_m : Module.finrank ℝ e6GradeMinusSubmodule = 16 := by omega
  have h45_le_46 : Module.finrank ℝ so55InE66 ≤ 46 := by
    have h := Submodule.finrank_mono so55InE66_le_so55PlusR
    change Module.finrank ℝ so55InE66 ≤ Module.finrank ℝ so55PlusR_in_E66 at h
    rw [hfin_0] at h
    exact h
  have hlt_46 : Module.finrank ℝ so55InE66 < 46 := by
    have hproper : so55InE66.toSubmodule < so55PlusR_in_E66.toSubmodule := by
      refine lt_of_le_of_ne so55InE66_le_so55PlusR ?_
      intro heq
      have hmem : e6GradingElement ∈ so55InE66 := by
        change e6GradingElement ∈ so55InE66.toSubmodule
        rw [heq]
        exact lie_self e6GradingElement
      have h0 : e6GradingElement.1 h3_diag₁ = 0 := hmem.2
      have hH : e6GradingElement.1 h3_diag₁ = (-4 / 3 : ℝ) • h3_diag₁ := by
        change e6GradingHVec * h3_diag₁ = _
        rw [mul_comm, h3_diag1_mul_ext]
        apply ext_h3 <;> simp [e6GradingHVec, h3_diag₁, smul_readback, ZornVectorMatrix.smul_zero]
      rw [hH] at h0
      have ha1 := congrArg H3Zorn.α₁ h0
      simp [h3_diag₁, smul_readback] at ha1
    have hlt := Submodule.finrank_lt_finrank_of_lt hproper
    change Module.finrank ℝ so55InE66 < Module.finrank ℝ so55PlusR_in_E66 at hlt
    rw [hfin_0] at hlt
    exact hlt
  have hfin_45 : Module.finrank ℝ so55InE66 = 45 := by omega
  have htop : e6GradePlusSubmodule ⊔ so55PlusR_in_E66.toSubmodule ⊔ e6GradeMinusSubmodule = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hfin_sup, hfin_p, hfin_0, hfin_m, finrank_h3zornCubicStabilizer]
  exact ⟨finrank_h3zornCubicStabilizer, hfin_p, hfin_45, hfin_0, hfin_m, htop⟩

/-- Every operator in `so55InE66` preserves the 10-dimensional Peirce-0 space `V₀(e₁)`
(`H3ZornPeirce0SO55` / `InPeirce0E1`). -/
theorem so55InE66_preserves_peirce0 {T : h3zornCubicStabilizer} (hT : T ∈ so55InE66)
    {x : H3Zorn ℝ} (hx : x.α₁ = 0 ∧ x.a = 0 ∧ x.c = 0) :
    (T.1 x).α₁ = 0 ∧ (T.1 x).a = 0 ∧ (T.1 x).c = 0 := by
  have hcomm : ⁅jordanLmulLinear h3_diag₁, T.1⁆ = 0 := by
    have h := congrArg Subtype.val hT.1
    change (⁅e6GradingElement, T⁆ : Module.End ℝ (H3Zorn ℝ)) = 0 at h
    rw [e6GradingElement_lie_eq] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have hxy : h3_diag₁ * (T.1 x) = T.1 (h3_diag₁ * x) := by
    have h := LinearMap.ext_iff.mp hcomm x
    exact sub_eq_zero.mp h
  have hx0 : h3_diag₁ * x = 0 := by
    rw [h3_diag1_mul_ext]
    apply ext_h3 <;> simp [hx.1, hx.2.1, hx.2.2]
  rw [hx0, map_zero, h3_diag1_mul_ext] at hxy
  have hα₁ := congrArg H3Zorn.α₁ hxy
  have ha := congrArg H3Zorn.a hxy
  have hc := congrArg H3Zorn.c hxy
  have hα₁' : (T.1 x).α₁ = 0 := by simpa using hα₁
  have ha' : (T.1 x).a = 0 := by
    have : (1 / 2 : ℝ) • (T.1 x).a = 0 := by simpa using ha
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have hc' : (T.1 x).c = 0 := by
    have : (1 / 2 : ℝ) • (T.1 x).c = 0 := by simpa using hc
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  exact ⟨hα₁', ha', hc'⟩

private theorem toH3_add (u v : InfoGeometry.Canonical.H3ZornPeirce0SO55.V10) :
    InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3 (u + v) =
      InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3 u +
        InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3 v := by
  apply ext_h3
  · simp [InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3, add_readback]
  · simp [InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3, add_readback]
  · simp [InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3, add_readback]
  · simp [InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3, add_readback]
  · ext i <;> (try fin_cases i) <;>
      simp [InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3,
        InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.zornOfMinkowski10,
        add_readback, ZornVectorMatrix.add]
  · simp [InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3, add_readback]

private theorem toH3_smul (c : ℝ) (u : InfoGeometry.Canonical.H3ZornPeirce0SO55.V10) :
    InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3 (c • u) =
      c • InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3 u := by
  apply ext_h3
  · simp [InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3, smul_readback]
  · simp [InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3, smul_readback]
  · simp [InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3, smul_readback]
  · simp [InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3, smul_readback]
  · ext i <;> (try fin_cases i) <;>
      simp [InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3,
        InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.zornOfMinkowski10,
        smul_readback, ZornVectorMatrix.smul]
  · simp [InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3, smul_readback]

private theorem fromH3_add (X Y : H3Zorn ℝ) :
    InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.fromH3 (X + Y) =
      InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.fromH3 X +
        InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.fromH3 Y := by
  ext i
  fin_cases i <;>
    simp [InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.fromH3, add_readback,
      ZornVectorMatrix.add]

private theorem fromH3_smul (c : ℝ) (X : H3Zorn ℝ) :
    InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.fromH3 (c • X) =
      c • InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.fromH3 X := by
  ext i
  fin_cases i <;>
    simp [InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.fromH3, smul_readback,
      ZornVectorMatrix.smul]

/-- Restriction of an operator `T ∈ so55InE66` to the 10-dimensional Peirce-0 space
`V₀(e₁)` (`H3ZornPeirce0SO55.V10 = Minkowski10`). -/
def peirce0Action (T : so55InE66) : InfoGeometry.Canonical.H3ZornPeirce0SO55.End10 where
  toFun v := InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.fromH3
    (T.1.1 (InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3 v))
  map_add' u v := by rw [toH3_add, map_add, fromH3_add]
  map_smul' c v := by rw [toH3_smul, map_smul, fromH3_smul]; rfl

private theorem toH3_peirce0Action (T : so55InE66)
    (v : InfoGeometry.Canonical.H3ZornPeirce0SO55.V10) :
    InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3 (peirce0Action T v) =
      T.1.1 (InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3 v) := by
  apply InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3_fromH3_of_mem
  have hv := InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3_in_peirce0E1 v
  exact so55InE66_preserves_peirce0 T.2 hv

private theorem peirce0Action_add (A B : so55InE66) :
    peirce0Action (A + B) = peirce0Action A + peirce0Action B := by
  apply LinearMap.ext; intro v
  change InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.fromH3
      (A.1.1 (InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3 v) +
        B.1.1 (InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3 v)) = _
  rw [fromH3_add]
  rfl

private theorem peirce0Action_smul (c : ℝ) (A : so55InE66) :
    peirce0Action (c • A) = c • peirce0Action A := by
  apply LinearMap.ext; intro v
  change InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.fromH3
      (c • A.1.1 (InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3 v)) = _
  rw [fromH3_smul]
  rfl

private theorem peirce0Action_lie (A B : so55InE66) :
    peirce0Action ⁅A, B⁆ = ⁅peirce0Action A, peirce0Action B⁆ := by
  apply LinearMap.ext; intro v
  change InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.fromH3
      (A.1.1 (B.1.1 (InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3 v)) -
        B.1.1 (A.1.1 (InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3 v))) =
    peirce0Action A (peirce0Action B v) - peirce0Action B (peirce0Action A v)
  rw [← toH3_peirce0Action B v, ← toH3_peirce0Action A v, sub_eq_add_neg, fromH3_add,
    ← neg_one_smul ℝ, fromH3_smul, neg_one_smul, ← sub_eq_add_neg]
  rfl

private theorem traceBilin_diag1 (W : H3Zorn ℝ) :
    H3Zorn.traceBilin h3_diag₁ W = W.α₁ := by
  unfold H3Zorn.traceBilin
  simp [h3_diag₁, ZornVectorMatrix.zero_mul, ZornVectorMatrix.trace_zero]

private theorem h3zornNormTrilin_diag1_toH3
    (u v : InfoGeometry.Canonical.H3ZornPeirce0SO55.V10) :
    h3zornNormTrilin h3_diag₁
        (InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3 u)
        (InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3 v) =
      (1 / 3 : ℝ) * InfoGeometry.Canonical.H3ZornPeirce0QuadraticHomothety.BQ10 u v := by
  change (1 / 6 : ℝ) * H3Zorn.traceBilin h3_diag₁
      (H3Zorn.crossProduct
        (InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3 u)
        (InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3 v)) =
    (1 / 3 : ℝ) * InfoGeometry.Canonical.H3ZornPeirce0QuadraticHomothety.BQ10 u v
  rw [traceBilin_diag1, H3ZornCoordinateReadback.crossProduct_α₁,
    H3ZornCoordinateReadback.adjointQuad_α₁, H3ZornCoordinateReadback.adjointQuad_α₁,
    H3ZornCoordinateReadback.adjointQuad_α₁]
  simp [InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3,
    InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.zornOfMinkowski10,
    InfoGeometry.Canonical.H3ZornPeirce0QuadraticHomothety.BQ10,
    InfoGeometry.Canonical.H3ZornPeirce0QuadraticHomothety.BPeirce,
    InfoGeometry.Canonical.H3ZornPeirce0QuadraticHomothety.zornPair,
    H3Zorn.add_readback, ZornVectorMatrix.add, ZornVectorMatrix.norm,
    ZornVectorMatrix.mul, ZornVectorMatrix.conj, ZornVectorMatrix.trace,
    ZornVec3.dot, Fin.sum_univ_three]
  ring

/-- Every operator in `so55InE66` acts on the 10D Peirce-0 subspace `V₀(e₁)` as a
`BQ10`-skew operator (`H3ZornPeirce0SO55.InSO55BQ`). -/
theorem so55InE66_acts_in_InSO55BQ (T : so55InE66) :
    InfoGeometry.Canonical.H3ZornPeirce0SO55.InSO55BQ (peirce0Action T) := by
  intro u v
  have htrilin := T.1.2 h3_diag₁
    (InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3 u)
    (InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3 v)
  have hT0 : h3zornNormTrilin (T.1.1 h3_diag₁)
      (InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3 u)
      (InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3 v) = 0 := by
    rw [T.2.2]
    change (1 / 6 : ℝ) * H3Zorn.traceBilin 0 _ = 0
    simp [H3Zorn.traceBilin, zero_mul]
  rw [hT0, zero_add, ← toH3_peirce0Action T u, ← toH3_peirce0Action T v,
    h3zornNormTrilin_diag1_toH3, h3zornNormTrilin_diag1_toH3, ← mul_add] at htrilin
  exact (mul_eq_zero.mp htrilin).resolve_left (by norm_num)

/-- Rational change-of-basis `bqBasisEquiv : Krein (Fin 10 → ℝ) ≃ₗ[ℝ] Minkowski10` satisfying
`2 * BQ10 (bqBasisEquiv x) (bqBasisEquiv y) = dotProduct x (J55 *ᵥ y)`. -/
private def bqBasisEquiv : (Fin 10 → ℝ) ≃ₗ[ℝ] (Fin 10 → ℝ) where
  toFun x := ![x 0 + x 5, (x 0 - x 5) / 2, x 1 + x 6, x 2 + x 7, x 3 + x 8,
    x 4 + x 9, (x 2 - x 7) / 2, (x 3 - x 8) / 2, (x 4 - x 9) / 2, (x 6 - x 1) / 2]
  invFun v := ![v 0 / 2 + v 1, v 2 / 2 - v 9, v 3 / 2 + v 6, v 4 / 2 + v 7, v 5 / 2 + v 8,
    v 0 / 2 - v 1, v 2 / 2 + v 9, v 3 / 2 - v 6, v 4 / 2 - v 7, v 5 / 2 - v 8]
  left_inv x := by ext i; fin_cases i <;> simp <;> ring
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

private theorem sum_fin10 (f : Fin 10 → ℝ) :
    (∑ k : Fin 10, f k) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  have h0 : (∑ k : Fin 10, f k) =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + 0))))))))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    rfl
  rw [h0]
  ring

private theorem two_BQ10_bqBasisEquiv (x y : Fin 10 → ℝ) :
    2 * InfoGeometry.Canonical.H3ZornPeirce0QuadraticHomothety.BQ10
        (bqBasisEquiv x) (bqBasisEquiv y) =
      dotProduct x (J55 *ᵥ y) := by
  simp [InfoGeometry.Canonical.H3ZornPeirce0QuadraticHomothety.BQ10,
    InfoGeometry.Canonical.H3ZornPeirce0QuadraticHomothety.BPeirce,
    InfoGeometry.Canonical.H3ZornPeirce0QuadraticHomothety.zornPair,
    InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3,
    InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.zornOfMinkowski10,
    ZornVectorMatrix.mul, ZornVectorMatrix.conj, ZornVectorMatrix.trace,
    ZornVec3.dot, Fin.sum_univ_three, bqBasisEquiv,
    Matrix.mulVec, dotProduct, sum_fin10, J55_eq_diagonal_sign55, Matrix.diagonal_apply, sign55]
  ring

private def bqConjEnd (A : InfoGeometry.Canonical.H3ZornPeirce0SO55.End10) :
    InfoGeometry.Canonical.H3ZornPeirce0SO55.End10 :=
  bqBasisEquiv.symm.toLinearMap.comp (A.comp bqBasisEquiv.toLinearMap)

private theorem bqConjEnd_add (A B : InfoGeometry.Canonical.H3ZornPeirce0SO55.End10) :
    bqConjEnd (A + B) = bqConjEnd A + bqConjEnd B := by
  apply LinearMap.ext; intro x; simp [bqConjEnd]

private theorem bqConjEnd_smul (c : ℝ) (A : InfoGeometry.Canonical.H3ZornPeirce0SO55.End10) :
    bqConjEnd (c • A) = c • bqConjEnd A := by
  apply LinearMap.ext; intro x; simp [bqConjEnd]

private theorem bqConjEnd_lie (A B : InfoGeometry.Canonical.H3ZornPeirce0SO55.End10) :
    bqConjEnd ⁅A, B⁆ = ⁅bqConjEnd A, bqConjEnd B⁆ := by
  apply LinearMap.ext; intro x
  change bqBasisEquiv.symm (A (B (bqBasisEquiv x)) - B (A (bqBasisEquiv x))) =
    bqBasisEquiv.symm (A (bqBasisEquiv (bqBasisEquiv.symm (B (bqBasisEquiv x))))) -
      bqBasisEquiv.symm (B (bqBasisEquiv (bqBasisEquiv.symm (A (bqBasisEquiv x)))))
  simp [map_sub]

private theorem peirce0Action_krein_mem (T : so55InE66) :
    LinearMap.toMatrix' (bqConjEnd (peirce0Action T)) ∈ so55KreinLieSubalgebra := by
  change (LinearMap.toMatrix' (bqConjEnd (peirce0Action T)))ᵀ * J55 +
    J55 * LinearMap.toMatrix' (bqConjEnd (peirce0Action T)) = 0
  set M := LinearMap.toMatrix' (bqConjEnd (peirce0Action T))
  have hbil : ∀ x y : Fin 10 → ℝ, dotProduct x ((Mᵀ * J55 + J55 * M) *ᵥ y) = 0 := by
    intro x y
    have hMmul : ∀ z : Fin 10 → ℝ, bqBasisEquiv (M *ᵥ z) = peirce0Action T (bqBasisEquiv z) := by
      intro z
      change bqBasisEquiv (LinearMap.toMatrix' (bqConjEnd (peirce0Action T)) *ᵥ z) = _
      rw [LinearMap.toMatrix'_mulVec]
      exact bqBasisEquiv.apply_symm_apply _
    have hdot : dotProduct x ((Mᵀ * J55 + J55 * M) *ᵥ y) =
        dotProduct (M *ᵥ x) (J55 *ᵥ y) + dotProduct x (J55 *ᵥ (M *ᵥ y)) := by
      rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
        Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
    rw [hdot, ← two_BQ10_bqBasisEquiv (M *ᵥ x) y, ← two_BQ10_bqBasisEquiv x (M *ᵥ y),
      hMmul x, hMmul y, ← mul_add, so55InE66_acts_in_InSO55BQ T, mul_zero]
  ext i j
  have hij := hbil (Pi.single i 1) (Pi.single j 1)
  simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hij
  exact hij

/-- Explicit Lie algebra homomorphism `so55InE66 →ₗ⁅ℝ⁆ so55KreinLieSubalgebra` obtained from the
`InSO55BQ` action on the 10D Peirce-0 space `V₀(e₁)`. -/
def so55InE66_to_so55KreinHom : so55InE66 →ₗ⁅ℝ⁆ so55KreinLieSubalgebra where
  toFun T := ⟨LinearMap.toMatrix' (bqConjEnd (peirce0Action T)), peirce0Action_krein_mem T⟩
  map_add' A B := by
    apply Subtype.ext
    change LinearMap.toMatrix' (bqConjEnd (peirce0Action (A + B))) = _
    rw [peirce0Action_add, bqConjEnd_add, map_add]
    rfl
  map_smul' c A := by
    apply Subtype.ext
    change LinearMap.toMatrix' (bqConjEnd (peirce0Action (c • A))) = _
    rw [peirce0Action_smul, bqConjEnd_smul, map_smul]
    rfl
  map_lie' {A B} := by
    apply Subtype.ext
    change LinearMap.toMatrix' (bqConjEnd (peirce0Action ⁅A, B⁆)) =
      ⁅LinearMap.toMatrix' (bqConjEnd (peirce0Action A)),
        LinearMap.toMatrix' (bqConjEnd (peirce0Action B))⁆
    rw [peirce0Action_lie, bqConjEnd_lie]
    change LinearMap.toMatrix' (bqConjEnd (peirce0Action A) * bqConjEnd (peirce0Action B) -
        bqConjEnd (peirce0Action B) * bqConjEnd (peirce0Action A)) = _
    rw [map_sub, LinearMap.toMatrix'_mul, LinearMap.toMatrix'_mul]
    rfl

private theorem zvm_neg_zero :
    ZornVectorMatrix.neg (ZornVectorMatrix.zero : ZornVectorMatrix ℝ) = ZornVectorMatrix.zero := by
  ext i <;> simp [ZornVectorMatrix.neg, ZornVectorMatrix.zero]

private theorem zvm_conj_neg (x : ZornVectorMatrix ℝ) :
    ZornVectorMatrix.conj (-x) = -ZornVectorMatrix.conj x := by
  ext i <;> simp [ZornVectorMatrix.conj, ZornVectorMatrix.neg]

private theorem zvm_conj_mul (x y : ZornVectorMatrix ℝ) :
    ZornVectorMatrix.conj (ZornVectorMatrix.mul x y) =
      ZornVectorMatrix.mul (ZornVectorMatrix.conj y) (ZornVectorMatrix.conj x) := by
  ext i <;> (try fin_cases i) <;>
    simp [ZornVectorMatrix.conj, ZornVectorMatrix.mul, ZornVec3.dot, ZornVec3.cross,
      Fin.sum_univ_three] <;> ring

private theorem zvm_mul_one (x : ZornVectorMatrix ℝ) :
    ZornVectorMatrix.mul x ZornVectorMatrix.one = x := by
  ext i <;> (try fin_cases i) <;>
    simp [ZornVectorMatrix.mul, ZornVectorMatrix.one, ZornVec3.dot, ZornVec3.cross]

private theorem zvm_one_mul (x : ZornVectorMatrix ℝ) :
    ZornVectorMatrix.mul ZornVectorMatrix.one x = x := by
  ext i <;> (try fin_cases i) <;>
    simp [ZornVectorMatrix.mul, ZornVectorMatrix.one, ZornVec3.dot, ZornVec3.cross]

private theorem zvm_mul_neg (x y : ZornVectorMatrix ℝ) :
    ZornVectorMatrix.mul x (-y) = -ZornVectorMatrix.mul x y := by
  ext i <;> (try fin_cases i) <;>
    simp [ZornVectorMatrix.mul, ZornVectorMatrix.neg, ZornVec3.dot, ZornVec3.cross,
      Fin.sum_univ_three] <;> ring

private theorem zvm_neg_mul (x y : ZornVectorMatrix ℝ) :
    ZornVectorMatrix.mul (-x) y = -ZornVectorMatrix.mul x y := by
  ext i <;> (try fin_cases i) <;>
    simp [ZornVectorMatrix.mul, ZornVectorMatrix.neg, ZornVec3.dot, ZornVec3.cross,
      Fin.sum_univ_three] <;> ring

private theorem zvm_half_eq_zero {x : ZornVectorMatrix ℝ}
    (h : ZornVectorMatrix.zero = ZornVectorMatrix.smul (2⁻¹ : ℝ) x) : x = 0 := by
  ext i
  · have := congrArg ZornVectorMatrix.a h
    simp [ZornVectorMatrix.zero, ZornVectorMatrix.smul] at this
    change x.a = 0; linarith
  · have := congrArg (fun z : ZornVectorMatrix ℝ => z.v i) h
    simp [ZornVectorMatrix.zero, ZornVectorMatrix.smul] at this
    change x.v i = 0; linarith
  · have := congrArg (fun z : ZornVectorMatrix ℝ => z.w i) h
    simp [ZornVectorMatrix.zero, ZornVectorMatrix.smul] at this
    change x.w i = 0; linarith
  · have := congrArg ZornVectorMatrix.b h
    simp [ZornVectorMatrix.zero, ZornVectorMatrix.smul] at this
    change x.b = 0; linarith

private theorem zvm_smul_half_inj {x y : ZornVectorMatrix ℝ}
    (h : ZornVectorMatrix.smul (1 / 2 : ℝ) x = ZornVectorMatrix.smul (1 / 2 : ℝ) y) : x = y := by
  ext i
  · have := congrArg ZornVectorMatrix.a h; simp [ZornVectorMatrix.smul] at this; linarith
  · have := congrArg (fun z : ZornVectorMatrix ℝ => z.v i) h
    simp [ZornVectorMatrix.smul] at this; linarith
  · have := congrArg (fun z : ZornVectorMatrix ℝ => z.w i) h
    simp [ZornVectorMatrix.smul] at this; linarith
  · have := congrArg ZornVectorMatrix.b h; simp [ZornVectorMatrix.smul] at this; linarith

private theorem h3_mul_eq (X Y : H3Zorn ℝ) : X * Y = candidateJordanMul X Y := rfl

private theorem h3_diag3_mul_embedJ12 (u : ZornVectorMatrix ℝ) :
    h3_diag₃ * embedJ12 u = 0 := by
  apply ext_h3 <;>
    (rw [h3_mul_eq, candidateJordanMul_trace_formula];
     simp [H3Zorn.crossProduct, adjointQuad, h3_diag₃,
      embedJ12, linearTrace, one_readback, add_readback, sub_readback, smul_readback])
  ext i <;> simp [ZornVectorMatrix.zero, ZornVectorMatrix.add, ZornVectorMatrix.sub,
    ZornVectorMatrix.smul, ZornVectorMatrix.neg]

private theorem h3_diag2_mul_embedJ31 (w : ZornVectorMatrix ℝ) :
    h3_diag₂ * embedJ31 w = 0 := by
  apply ext_h3 <;>
    (rw [h3_mul_eq, candidateJordanMul_trace_formula];
     simp [H3Zorn.crossProduct, adjointQuad, h3_diag₂,
      embedJ31, linearTrace, one_readback, add_readback, sub_readback, smul_readback])
  ext i <;> simp [ZornVectorMatrix.zero, ZornVectorMatrix.add, ZornVectorMatrix.sub,
    ZornVectorMatrix.smul, ZornVectorMatrix.neg]

private theorem embedJ12_mul_embedJ23 (u z : ZornVectorMatrix ℝ) :
    embedJ12 u * embedJ23 z =
      (1 / 2 : ℝ) • embedJ31 (ZornVectorMatrix.mul (ZornVectorMatrix.conj z)
        (ZornVectorMatrix.conj u)) := by
  apply ext_h3
  · rw [h3_mul_eq, candidateJordanMul_trace_formula]
    simp [H3Zorn.crossProduct, adjointQuad, embedJ12, embedJ23, embedJ31, linearTrace,
      one_readback, add_readback, sub_readback, smul_readback]
  · rw [h3_mul_eq, candidateJordanMul_trace_formula]
    simp [H3Zorn.crossProduct, adjointQuad, embedJ12, embedJ23, embedJ31, linearTrace,
      one_readback, add_readback, sub_readback, smul_readback]
  · rw [h3_mul_eq, candidateJordanMul_trace_formula]
    simp [H3Zorn.crossProduct, adjointQuad, embedJ12, embedJ23, embedJ31, linearTrace,
      one_readback, add_readback, sub_readback, smul_readback]
  · rw [h3_mul_eq, candidateJordanMul_trace_formula]
    ext i <;> simp [H3Zorn.crossProduct, adjointQuad, embedJ12, embedJ23, embedJ31, linearTrace,
      one_readback, add_readback, sub_readback, smul_readback, ZornVectorMatrix.add,
      ZornVectorMatrix.sub, ZornVectorMatrix.smul, ZornVectorMatrix.neg, ZornVectorMatrix.mul,
      ZornVectorMatrix.conj, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
  · rw [h3_mul_eq, candidateJordanMul_trace_formula]
    ext i <;> simp [H3Zorn.crossProduct, adjointQuad, embedJ12, embedJ23, embedJ31, linearTrace,
      one_readback, add_readback, sub_readback, smul_readback, ZornVectorMatrix.add,
      ZornVectorMatrix.sub, ZornVectorMatrix.smul, ZornVectorMatrix.neg, ZornVectorMatrix.mul,
      ZornVectorMatrix.conj, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
  · rw [h3_mul_eq, candidateJordanMul_trace_formula]
    ext i <;> simp [H3Zorn.crossProduct, adjointQuad, embedJ12, embedJ23, embedJ31, linearTrace,
      one_readback, add_readback, sub_readback, smul_readback, ZornVectorMatrix.add,
      ZornVectorMatrix.sub, ZornVectorMatrix.smul, ZornVectorMatrix.neg, ZornVectorMatrix.mul,
      ZornVectorMatrix.conj, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]

private theorem embedJ12_mul_embedJ31 (u w : ZornVectorMatrix ℝ) :
    embedJ12 u * embedJ31 w =
      (1 / 2 : ℝ) • embedJ23 (ZornVectorMatrix.mul (ZornVectorMatrix.conj u)
        (ZornVectorMatrix.conj w)) := by
  apply ext_h3
  · rw [h3_mul_eq, candidateJordanMul_trace_formula]
    simp [H3Zorn.crossProduct, adjointQuad, embedJ12, embedJ23, embedJ31, linearTrace,
      one_readback, add_readback, sub_readback, smul_readback]
  · rw [h3_mul_eq, candidateJordanMul_trace_formula]
    simp [H3Zorn.crossProduct, adjointQuad, embedJ12, embedJ23, embedJ31, linearTrace,
      one_readback, add_readback, sub_readback, smul_readback]
  · rw [h3_mul_eq, candidateJordanMul_trace_formula]
    simp [H3Zorn.crossProduct, adjointQuad, embedJ12, embedJ23, embedJ31, linearTrace,
      one_readback, add_readback, sub_readback, smul_readback]
  · rw [h3_mul_eq, candidateJordanMul_trace_formula]
    ext i <;> simp [H3Zorn.crossProduct, adjointQuad, embedJ12, embedJ23, embedJ31, linearTrace,
      one_readback, add_readback, sub_readback, smul_readback, ZornVectorMatrix.add,
      ZornVectorMatrix.sub, ZornVectorMatrix.smul, ZornVectorMatrix.neg, ZornVectorMatrix.mul,
      ZornVectorMatrix.conj, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
  · rw [h3_mul_eq, candidateJordanMul_trace_formula]
    ext i <;> simp [H3Zorn.crossProduct, adjointQuad, embedJ12, embedJ23, embedJ31, linearTrace,
      one_readback, add_readback, sub_readback, smul_readback, ZornVectorMatrix.add,
      ZornVectorMatrix.sub, ZornVectorMatrix.smul, ZornVectorMatrix.neg, ZornVectorMatrix.mul,
      ZornVectorMatrix.conj, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]
  · rw [h3_mul_eq, candidateJordanMul_trace_formula]
    ext i <;> simp [H3Zorn.crossProduct, adjointQuad, embedJ12, embedJ23, embedJ31, linearTrace,
      one_readback, add_readback, sub_readback, smul_readback, ZornVectorMatrix.add,
      ZornVectorMatrix.sub, ZornVectorMatrix.smul, ZornVectorMatrix.neg, ZornVectorMatrix.mul,
      ZornVectorMatrix.conj, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three]

private theorem embedJ12_one_mul_self :
    embedJ12 ZornVectorMatrix.one * embedJ12 ZornVectorMatrix.one =
      h3_diag₁ + h3_diag₂ := by
  apply ext_h3 <;>
    (rw [h3_mul_eq, candidateJordanMul_trace_formula];
     simp [H3Zorn.crossProduct, adjointQuad, h3_diag₁, h3_diag₂, embedJ12, linearTrace,
      one_readback, add_readback, sub_readback, smul_readback, ZornVectorMatrix.mul,
      ZornVectorMatrix.conj, ZornVectorMatrix.norm, ZornVectorMatrix.one, ZornVec3.dot]) <;>
    (try ext i <;> simp [ZornVectorMatrix.add, ZornVectorMatrix.sub, ZornVectorMatrix.smul,
      ZornVectorMatrix.neg]) <;>
    norm_num

private theorem embedJ12_mul_embedJ12_one_α₁ (p : ZornVectorMatrix ℝ) :
    (embedJ12 p * embedJ12 ZornVectorMatrix.one).α₁ = (1 / 2 : ℝ) * (p.a + p.b) := by
  rw [h3_mul_eq, candidateJordanMul_trace_formula]
  simp [H3Zorn.crossProduct, adjointQuad, embedJ12, linearTrace, one_readback, add_readback,
    sub_readback, smul_readback, ZornVectorMatrix.mul, ZornVectorMatrix.conj,
    ZornVectorMatrix.norm, ZornVectorMatrix.one, ZornVec3.dot, Fin.sum_univ_three]
  ring

private theorem deriv_peirce0_zero_embedJ12_shape (D : H3ZornF4Derivations)
    (hD_e1 : D.1 h3_diag₁ = 0)
    (hD_P0 : ∀ X : H3Zorn ℝ, X.α₁ = 0 ∧ X.a = 0 ∧ X.c = 0 → D.1 X = 0)
    (u : ZornVectorMatrix ℝ) :
    D.1 (embedJ12 u) = embedJ12 ((D.1 (embedJ12 u)).a) := by
  have h1 : h3_diag₁ * D.1 (embedJ12 u) = (1 / 2 : ℝ) • D.1 (embedJ12 u) := by
    have h := D.2 h3_diag₁ (embedJ12 u)
    rw [hD_e1, zero_mul, zero_add, h3_diag₁_mul_embedJ12, map_smul] at h
    exact h.symm
  have h3 : h3_diag₃ * D.1 (embedJ12 u) = 0 := by
    have h := D.2 h3_diag₃ (embedJ12 u)
    rw [hD_P0 h3_diag₃ ⟨rfl, rfl, rfl⟩, zero_mul, zero_add, h3_diag3_mul_embedJ12,
      map_zero] at h
    exact h.symm
  rw [h3_diag1_mul_ext] at h1
  have hα₁ : (D.1 (embedJ12 u)).α₁ = 0 := by
    have := congrArg H3Zorn.α₁ h1; simp [smul_readback] at this; linarith
  have hα₂ : (D.1 (embedJ12 u)).α₂ = 0 := by
    have := congrArg H3Zorn.α₂ h1; simp [smul_readback] at this; exact this
  have hα₃ : (D.1 (embedJ12 u)).α₃ = 0 := by
    have := congrArg H3Zorn.α₃ h1; simp [smul_readback] at this; exact this
  have hb : (D.1 (embedJ12 u)).b = 0 := by
    have := congrArg H3Zorn.b h1; simp [smul_readback] at this
    exact zvm_half_eq_zero this
  have hc : (D.1 (embedJ12 u)).c = 0 := by
    have hdec : D.1 (embedJ12 u) = embedJ12 (D.1 (embedJ12 u)).a +
        embedJ31 (D.1 (embedJ12 u)).c := by
      apply ext_h3
      · rw [hα₁]; simp [embedJ12, embedJ31, add_readback]
      · rw [hα₂]; simp [embedJ12, embedJ31, add_readback]
      · rw [hα₃]; simp [embedJ12, embedJ31, add_readback]
      · simp [embedJ12, embedJ31, add_readback]
      · rw [hb]; simp [embedJ12, embedJ31, add_readback]
      · simp [embedJ12, embedJ31, add_readback]
    rw [hdec, mul_add, h3_diag3_mul_embedJ12, zero_add, h3_diag₃_mul_embedJ31] at h3
    have hc' := congrArg H3Zorn.c h3
    simp [embedJ31, smul_readback] at hc'
    exact zvm_half_eq_zero hc'.symm
  apply ext_h3
  · exact hα₁
  · exact hα₂
  · exact hα₃
  · rfl
  · exact hb
  · exact hc

private theorem deriv_peirce0_zero_embedJ31_shape (D : H3ZornF4Derivations)
    (hD_e1 : D.1 h3_diag₁ = 0)
    (hD_P0 : ∀ X : H3Zorn ℝ, X.α₁ = 0 ∧ X.a = 0 ∧ X.c = 0 → D.1 X = 0)
    (w : ZornVectorMatrix ℝ) :
    D.1 (embedJ31 w) = embedJ31 ((D.1 (embedJ31 w)).c) := by
  have h1 : h3_diag₁ * D.1 (embedJ31 w) = (1 / 2 : ℝ) • D.1 (embedJ31 w) := by
    have h := D.2 h3_diag₁ (embedJ31 w)
    rw [hD_e1, zero_mul, zero_add, h3_diag₁_mul_embedJ31, map_smul] at h
    exact h.symm
  have h2 : h3_diag₂ * D.1 (embedJ31 w) = 0 := by
    have h := D.2 h3_diag₂ (embedJ31 w)
    rw [hD_P0 h3_diag₂ ⟨rfl, rfl, rfl⟩, zero_mul, zero_add, h3_diag2_mul_embedJ31,
      map_zero] at h
    exact h.symm
  rw [h3_diag1_mul_ext] at h1
  have hα₁ : (D.1 (embedJ31 w)).α₁ = 0 := by
    have := congrArg H3Zorn.α₁ h1; simp [smul_readback] at this; linarith
  have hα₂ : (D.1 (embedJ31 w)).α₂ = 0 := by
    have := congrArg H3Zorn.α₂ h1; simp [smul_readback] at this; exact this
  have hα₃ : (D.1 (embedJ31 w)).α₃ = 0 := by
    have := congrArg H3Zorn.α₃ h1; simp [smul_readback] at this; exact this
  have hb : (D.1 (embedJ31 w)).b = 0 := by
    have := congrArg H3Zorn.b h1; simp [smul_readback] at this
    exact zvm_half_eq_zero this
  have ha : (D.1 (embedJ31 w)).a = 0 := by
    have hdec : D.1 (embedJ31 w) = embedJ12 (D.1 (embedJ31 w)).a +
        embedJ31 (D.1 (embedJ31 w)).c := by
      apply ext_h3
      · rw [hα₁]; simp [embedJ12, embedJ31, add_readback]
      · rw [hα₂]; simp [embedJ12, embedJ31, add_readback]
      · rw [hα₃]; simp [embedJ12, embedJ31, add_readback]
      · simp [embedJ12, embedJ31, add_readback]
      · rw [hb]; simp [embedJ12, embedJ31, add_readback]
      · simp [embedJ12, embedJ31, add_readback]
    rw [hdec, mul_add, h3_diag₂_mul_embedJ12, h3_diag2_mul_embedJ31, add_zero] at h2
    have ha' := congrArg H3Zorn.a h2
    simp [embedJ12, smul_readback] at ha'
    exact zvm_half_eq_zero ha'.symm
  apply ext_h3
  · exact hα₁
  · exact hα₂
  · exact hα₃
  · exact ha
  · exact hb
  · rfl

private theorem zorn_associator_zero_imp_scalar {p : ZornVectorMatrix ℝ}
    (hp : ∀ x y : ZornVectorMatrix ℝ,
      ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) p =
        ZornVectorMatrix.mul x (ZornVectorMatrix.mul y p)) :
    p.v = 0 ∧ p.w = 0 ∧ p.a = p.b := by
  let ev : Fin 3 → ZornVectorMatrix ℝ := fun k => ⟨0, fun i => if i = k then 1 else 0, 0, 0⟩
  let ew : Fin 3 → ZornVectorMatrix ℝ := fun k => ⟨0, 0, fun i => if i = k then 1 else 0, 0⟩
  have hw0 : p.w 0 = 0 := by
    have h := congrArg (fun z : ZornVectorMatrix ℝ => z.v 1) (hp (ev 0) (ev 1))
    simp [ev, ZornVectorMatrix.mul, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] at h
    linarith
  have hw1 : p.w 1 = 0 := by
    have h := congrArg (fun z : ZornVectorMatrix ℝ => z.v 0) (hp (ev 0) (ev 1))
    simp [ev, ZornVectorMatrix.mul, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] at h
    linarith
  have hw2 : p.w 2 = 0 := by
    have h := congrArg (fun z : ZornVectorMatrix ℝ => z.v 1) (hp (ev 1) (ev 2))
    simp [ev, ZornVectorMatrix.mul, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] at h
    linarith
  have hv0 : p.v 0 = 0 := by
    have h := congrArg (fun z : ZornVectorMatrix ℝ => z.w 1) (hp (ew 0) (ew 1))
    simp [ew, ZornVectorMatrix.mul, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] at h
    linarith
  have hv1 : p.v 1 = 0 := by
    have h := congrArg (fun z : ZornVectorMatrix ℝ => z.w 0) (hp (ew 0) (ew 1))
    simp [ew, ZornVectorMatrix.mul, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] at h
    linarith
  have hv2 : p.v 2 = 0 := by
    have h := congrArg (fun z : ZornVectorMatrix ℝ => z.w 1) (hp (ew 1) (ew 2))
    simp [ew, ZornVectorMatrix.mul, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] at h
    linarith
  have hab : p.a = p.b := by
    have h := congrArg (fun z : ZornVectorMatrix ℝ => z.v 2) (hp (ew 0) (ew 1))
    simp [ew, ZornVectorMatrix.mul, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three] at h
    linarith
  refine ⟨funext fun i => by fin_cases i <;> assumption,
    funext fun i => by fin_cases i <;> assumption, hab⟩

theorem so55InE66_to_so55KreinHom_injective : Function.Injective so55InE66_to_so55KreinHom := by
  rw [injective_iff_map_eq_zero]
  intro T hT
  have hM : LinearMap.toMatrix' (bqConjEnd (peirce0Action T)) = 0 :=
    congrArg Subtype.val hT
  have hconj0 : bqConjEnd (peirce0Action T) = 0 := LinearMap.toMatrix'.injective (by simpa using hM)
  have hact0 : peirce0Action T = 0 := by
    apply LinearMap.ext; intro v
    have h0 := congrArg (fun f : InfoGeometry.Canonical.H3ZornPeirce0SO55.End10 =>
      bqBasisEquiv (f (bqBasisEquiv.symm v))) hconj0
    simpa [bqConjEnd] using h0
  have hP0_zero : ∀ X : H3Zorn ℝ, X.α₁ = 0 ∧ X.a = 0 ∧ X.c = 0 → T.1.1 X = 0 := by
    intro X hX
    have hX' : InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3
        (InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.fromH3 X) = X :=
      InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3_fromH3_of_mem hX
    rw [← hX', ← toH3_peirce0Action T, hact0]
    apply ext_h3 <;>
      simp [InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.toH3,
        InfoGeometry.Canonical.H3ZornPeirce0QuadraticRepresentation.zornOfMinkowski10]
    ext i <;> (try fin_cases i) <;> rfl
  have hker_f4 : Module.finrank ℝ (LinearMap.ker f4EvalDiag1) = 36 := by
    have hnd := LinearMap.finrank_range_add_finrank_ker f4EvalDiag1
    have hrng : LinearMap.range f4EvalDiag1 = ⊤ :=
      LinearMap.range_eq_top.mpr f4EvalDiag1_surjective
    have h16 : Module.finrank ℝ PeirceHalfPair = 16 := by
      rw [Module.finrank_prod, finrank_zornVectorMatrix]
    rw [hrng, finrank_top, h16, finrank_H3ZornF4Derivations] at hnd
    omega
  have hfin_eq : Module.finrank ℝ (LinearMap.ker f4EvalDiag1 × Peirce0TraceZero) =
      Module.finrank ℝ so55InE66 := by
    rw [Module.finrank_prod, hker_f4, finrank_peirce0TraceZero,
      e6_three_grading_dimensions.2.2.1]
  have he645_surj : Function.Surjective e6Embed45 :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp e6Embed45_injective
  rcases he645_surj T with ⟨⟨D, a⟩, hDa⟩
  have h1_e1 : (1 : H3Zorn ℝ) - h3_diag₁ =
      ({ α₁ := 0, α₂ := 1, α₃ := 1, a := 0, b := 0, c := 0 } : H3Zorn ℝ) := by
    apply ext_h3 <;> simp [h3_diag₁, one_readback, add_readback, neg_readback, sub_eq_add_neg] <;>
      exact zvm_neg_zero
  have hT_1e1 : T.1.1 ((1 : H3Zorn ℝ) - h3_diag₁) = 0 := by
    apply hP0_zero
    rw [h1_e1]
    exact ⟨rfl, rfl, rfl⟩
  have ha_eq : a.1 = 0 := by
    have hTval : T.1.1 = D.1.1 + jordanLmulLinear a.1 := by
      rw [← hDa]
      rfl
    have hDe1 : D.1.1 h3_diag₁ = 0 := (f4EvalDiag1_ker_le_so55InE66 D.1 D.2).2
    have hae1 : a.1 * h3_diag₁ = 0 := by
      rw [mul_comm, h3_diag1_mul_ext]
      apply ext_h3 <;> simp [a.2.1, a.2.2.1, a.2.2.2.1]
    have h1 := congrArg (fun f : Module.End ℝ (H3Zorn ℝ) => f ((1 : H3Zorn ℝ) - h3_diag₁)) hTval
    rw [hT_1e1, LinearMap.add_apply, map_sub, h3ZornF4_derivation_apply_one_eq_zero D.1,
      hDe1, sub_self, zero_add] at h1
    change 0 = a.1 * ((1 : H3Zorn ℝ) - h3_diag₁) at h1
    rw [mul_sub, hae1, sub_zero, show a.1 * (1 : H3Zorn ℝ) = candidateJordanMul a.1 1 from rfl,
      candidateJordanMul_one_right] at h1
    exact h1.symm
  have hTD : T.1.1 = D.1.1 := by
    have hTval : T.1.1 = D.1.1 + jordanLmulLinear a.1 := by rw [← hDa]; rfl
    rw [hTval, ha_eq, map_zero, add_zero]
  have hD_e1 : D.1.1 h3_diag₁ = 0 := (f4EvalDiag1_ker_le_so55InE66 D.1 D.2).2
  have hD_P0 : ∀ X : H3Zorn ℝ, X.α₁ = 0 ∧ X.a = 0 ∧ X.c = 0 → D.1.1 X = 0 := by
    intro X hX; rw [← hTD]; exact hP0_zero X hX
  have hD_12_shape : ∀ u : ZornVectorMatrix ℝ,
      D.1.1 (embedJ12 u) = embedJ12 ((D.1.1 (embedJ12 u)).a) :=
    deriv_peirce0_zero_embedJ12_shape D.1 hD_e1 hD_P0
  have hD_31_shape : ∀ w : ZornVectorMatrix ℝ,
      D.1.1 (embedJ31 w) = embedJ31 ((D.1.1 (embedJ31 w)).c) :=
    deriv_peirce0_zero_embedJ31_shape D.1 hD_e1 hD_P0
  let φ : ZornVectorMatrix ℝ → ZornVectorMatrix ℝ := fun u => (D.1.1 (embedJ12 u)).a
  let ψ : ZornVectorMatrix ℝ → ZornVectorMatrix ℝ := fun w => (D.1.1 (embedJ31 w)).c
  let p : ZornVectorMatrix ℝ := φ ZornVectorMatrix.one
  have hp_trace : p.a + p.b = 0 := by
    have hsq := D.1.2 (embedJ12 ZornVectorMatrix.one) (embedJ12 ZornVectorMatrix.one)
    rw [embedJ12_one_mul_self, map_add, hD_e1, hD_P0 h3_diag₂ ⟨rfl, rfl, rfl⟩, add_zero,
      hD_12_shape ZornVectorMatrix.one, mul_comm (embedJ12 ZornVectorMatrix.one) (embedJ12 p),
      ← two_smul ℝ] at hsq
    have ha1 := congrArg H3Zorn.α₁ hsq
    rw [smul_readback, embedJ12_mul_embedJ12_one_α₁] at ha1
    change (0 : ℝ) = 2 * ((1 / 2 : ℝ) * (p.a + p.b)) at ha1
    linarith
  have hp_conj : ZornVectorMatrix.conj p = -p := by
    apply ZornVectorMatrix.ext
    · change p.b = -p.a; linarith
    · rfl
    · rfl
    · change p.a = -p.b; linarith
  have h23 : ∀ u z : ZornVectorMatrix ℝ,
      ψ (ZornVectorMatrix.mul (ZornVectorMatrix.conj z) (ZornVectorMatrix.conj u)) =
        ZornVectorMatrix.mul (ZornVectorMatrix.conj z) (ZornVectorMatrix.conj (φ u)) := by
    intro u z
    have h := D.1.2 (embedJ12 u) (embedJ23 z)
    rw [hD_P0 (embedJ23 z) ⟨rfl, rfl, rfl⟩, mul_zero, add_zero, hD_12_shape u,
      embedJ12_mul_embedJ23, embedJ12_mul_embedJ23, map_smul, hD_31_shape] at h
    have hc := congrArg H3Zorn.c h
    simp only [smul_readback] at hc
    change ZornVectorMatrix.smul (1 / 2 : ℝ) (ψ (ZornVectorMatrix.mul (ZornVectorMatrix.conj z)
        (ZornVectorMatrix.conj u))) =
      ZornVectorMatrix.smul (1 / 2 : ℝ) (ZornVectorMatrix.mul (ZornVectorMatrix.conj z)
        (ZornVectorMatrix.conj (φ u))) at hc
    exact zvm_smul_half_inj hc
  have h31 : ∀ u w : ZornVectorMatrix ℝ,
      ZornVectorMatrix.mul (ZornVectorMatrix.conj (φ u)) (ZornVectorMatrix.conj w) +
        ZornVectorMatrix.mul (ZornVectorMatrix.conj u) (ZornVectorMatrix.conj (ψ w)) = 0 := by
    intro u w
    have h := D.1.2 (embedJ12 u) (embedJ31 w)
    rw [embedJ12_mul_embedJ31] at h
    have hP0 : D.1.1 ((1 / 2 : ℝ) • embedJ23 (ZornVectorMatrix.mul (ZornVectorMatrix.conj u)
        (ZornVectorMatrix.conj w))) = 0 := by
      apply hD_P0
      simp [embedJ23, smul_readback]
    rw [hP0, hD_12_shape u, hD_31_shape w, embedJ12_mul_embedJ31, embedJ12_mul_embedJ31] at h
    have hb := congrArg H3Zorn.b h
    simp only [add_readback, smul_readback] at hb
    change ZornVectorMatrix.zero = ZornVectorMatrix.add
      (ZornVectorMatrix.smul (1 / 2 : ℝ) (ZornVectorMatrix.mul (ZornVectorMatrix.conj (φ u))
        (ZornVectorMatrix.conj w)))
      (ZornVectorMatrix.smul (1 / 2 : ℝ) (ZornVectorMatrix.mul (ZornVectorMatrix.conj u)
        (ZornVectorMatrix.conj (ψ w)))) at hb
    have hsum : ZornVectorMatrix.smul (1 / 2 : ℝ)
        (ZornVectorMatrix.mul (ZornVectorMatrix.conj (φ u)) (ZornVectorMatrix.conj w) +
          ZornVectorMatrix.mul (ZornVectorMatrix.conj u) (ZornVectorMatrix.conj (ψ w))) =
        ZornVectorMatrix.add
          (ZornVectorMatrix.smul (1 / 2 : ℝ) (ZornVectorMatrix.mul (ZornVectorMatrix.conj (φ u))
            (ZornVectorMatrix.conj w)))
          (ZornVectorMatrix.smul (1 / 2 : ℝ) (ZornVectorMatrix.mul (ZornVectorMatrix.conj u)
            (ZornVectorMatrix.conj (ψ w)))) := by
      ext i
      · simp [ZornVectorMatrix.add, ZornVectorMatrix.smul]; ring
      · simp [ZornVectorMatrix.add, ZornVectorMatrix.smul]; ring
      · simp [ZornVectorMatrix.add, ZornVectorMatrix.smul]; ring
      · simp [ZornVectorMatrix.add, ZornVectorMatrix.smul]; ring
    exact zvm_smul_half_inj ((hsum.trans hb.symm).trans (by
      ext i <;> simp [ZornVectorMatrix.smul, ZornVectorMatrix.zero]))
  have hψ : ∀ w : ZornVectorMatrix ℝ, ψ w = -ZornVectorMatrix.mul w p := by
    intro w
    have h := h23 ZornVectorMatrix.one (ZornVectorMatrix.conj w)
    have hcc : ZornVectorMatrix.conj (ZornVectorMatrix.conj w) = w := by
      ext i <;> simp [ZornVectorMatrix.conj]
    have hc1 : ZornVectorMatrix.conj (ZornVectorMatrix.one : ZornVectorMatrix ℝ) =
        ZornVectorMatrix.one := by
      ext i <;> simp [ZornVectorMatrix.conj, ZornVectorMatrix.one]
    rw [hcc, hc1, zvm_mul_one] at h
    change ψ w = ZornVectorMatrix.mul w (ZornVectorMatrix.conj p) at h
    rw [hp_conj, zvm_mul_neg] at h
    exact h
  have hφ : ∀ u : ZornVectorMatrix ℝ, φ u = ZornVectorMatrix.mul p u := by
    intro u
    have h := h31 u ZornVectorMatrix.one
    have hc1 : ZornVectorMatrix.conj (ZornVectorMatrix.one : ZornVectorMatrix ℝ) =
        ZornVectorMatrix.one := by
      ext i <;> simp [ZornVectorMatrix.conj, ZornVectorMatrix.one]
    have hψ1 : ψ ZornVectorMatrix.one = -p := by rw [hψ ZornVectorMatrix.one, zvm_one_mul]
    rw [hc1, zvm_mul_one, hψ1, zvm_conj_neg, hp_conj, neg_neg] at h
    have hconj_eq : ZornVectorMatrix.conj (φ u) = -ZornVectorMatrix.mul (ZornVectorMatrix.conj u) p :=
      eq_neg_of_add_eq_zero_left h
    have hcc := congrArg ZornVectorMatrix.conj hconj_eq
    have hcc_u : ZornVectorMatrix.conj (ZornVectorMatrix.conj (φ u)) = φ u := by
      ext i <;> simp [ZornVectorMatrix.conj]
    have hcc_u2 : ZornVectorMatrix.conj (ZornVectorMatrix.conj u) = u := by
      ext i <;> simp [ZornVectorMatrix.conj]
    rw [hcc_u, zvm_conj_neg, zvm_conj_mul, hcc_u2, hp_conj, zvm_neg_mul, neg_neg] at hcc
    exact hcc
  have hassoc : ∀ x y : ZornVectorMatrix ℝ,
      ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) p =
        ZornVectorMatrix.mul x (ZornVectorMatrix.mul y p) := by
    intro x y
    have h := h23 (ZornVectorMatrix.conj y) (ZornVectorMatrix.conj x)
    have hx : ZornVectorMatrix.conj (ZornVectorMatrix.conj x) = x := by
      ext i <;> simp [ZornVectorMatrix.conj]
    have hy : ZornVectorMatrix.conj (ZornVectorMatrix.conj y) = y := by
      ext i <;> simp [ZornVectorMatrix.conj]
    rw [hx, hy, hψ (ZornVectorMatrix.mul x y), hφ (ZornVectorMatrix.conj y),
      zvm_conj_mul, hy, hp_conj, zvm_mul_neg, zvm_mul_neg] at h
    exact neg_inj.mp h
  have hp_scal := zorn_associator_zero_imp_scalar hassoc
  have hp0 : p = 0 := by
    apply ZornVectorMatrix.ext
    · change p.a = 0; linarith [hp_trace, hp_scal.2.2]
    · exact hp_scal.1
    · exact hp_scal.2.1
    · change p.b = 0; linarith [hp_trace, hp_scal.2.2]
  have hD_12_zero : ∀ u : ZornVectorMatrix ℝ, D.1.1 (embedJ12 u) = 0 := fun u => by
    rw [hD_12_shape u]
    change embedJ12 (φ u) = 0
    rw [hφ u, hp0, show (0 : ZornVectorMatrix ℝ) = ZornVectorMatrix.zero from rfl,
      ZornVectorMatrix.zero_mul]
    apply ext_h3 <;> simp [embedJ12]
  have hD_31_zero : ∀ w : ZornVectorMatrix ℝ, D.1.1 (embedJ31 w) = 0 := fun w => by
    rw [hD_31_shape w]
    change embedJ31 (ψ w) = 0
    rw [hψ w, hp0, show (0 : ZornVectorMatrix ℝ) = ZornVectorMatrix.zero from rfl,
      ZornVectorMatrix.mul_zero, show -ZornVectorMatrix.zero = ZornVectorMatrix.zero from zvm_neg_zero]
    apply ext_h3 <;> simp [embedJ31]
  have hD0 : D.1.1 = 0 := by
    apply LinearMap.ext; intro X
    let X0 : H3Zorn ℝ := { α₁ := 0, α₂ := X.α₂, α₃ := X.α₃, a := 0, b := X.b, c := 0 }
    have hdec : X = X.α₁ • h3_diag₁ + X0 + embedJ12 X.a + embedJ31 X.c := by
      apply ext_h3 <;> simp [X0, h3_diag₁, embedJ12, embedJ31, add_readback, smul_readback]
    rw [hdec, map_add, map_add, map_add, map_smul, hD_e1, smul_zero, zero_add,
      hD_P0 X0 ⟨rfl, rfl, rfl⟩, zero_add, hD_12_zero, hD_31_zero, add_zero]
    rfl
  apply Subtype.ext; apply Subtype.ext; rw [hTD, hD0]; rfl

/-- Explicit Lie algebra isomorphism `so55InE66 ≃ₗ⁅ℝ⁆ so55KreinLieSubalgebra` (`finrank = 45`). -/
noncomputable def so55InE66_equiv_so55Krein : so55InE66 ≃ₗ⁅ℝ⁆ so55KreinLieSubalgebra :=
  LieEquiv.ofBijective so55InE66_to_so55KreinHom
    (LinearEquiv.ofInjectiveOfFinrankEq so55InE66_to_so55KreinHom.toLinearMap
      so55InE66_to_so55KreinHom_injective
      (e6_three_grading_dimensions.2.2.1.trans so55KreinLieSubalgebra_finrank.symm)).bijective

/-- OpenGauss T16 closed non-commutativity witnesses for `O55SubalgebraHierarchy`:
`so44InSo55` (`Matrix (Fin 10) (Fin 10) ℝ`) and `h3zornCubicStabilizer` (`E₆(6)`). -/
def mat10E12 : Matrix (Fin 10) (Fin 10) ℝ := Matrix.single 1 2 1 - Matrix.single 2 1 1
def mat10E23 : Matrix (Fin 10) (Fin 10) ℝ := Matrix.single 2 3 1 - Matrix.single 3 2 1

theorem so55Hierarchy_noncommutative :
    mat10E12 * mat10E23 ≠ mat10E23 * mat10E12 ∧
    ⁅(j55Unit 1 2 : Matrix (Fin 10) (Fin 10) ℝ), j55Unit 2 3⁆ ≠ 0 := by
  have h1 : mat10E12 * mat10E23 ≠ mat10E23 * mat10E12 := by
    intro h
    have h13 := congrFun (congrFun h 1) 3
    simp [mat10E12, mat10E23, Matrix.mul_apply, Matrix.single_apply] at h13
  refine ⟨h1, ?_⟩
  intro h
  have h13 : (j55Unit 1 2 * j55Unit 2 3 - j55Unit 2 3 * j55Unit 1 2) 1 3 = 0 :=
    congrFun (congrFun h 1) 3
  simp [j55Unit, matUnit, sign55, Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply] at h13

private theorem mat_single01_ne {n : ℕ} {R : Type*} [Semiring R] [Nontrivial R]
    (h1 : 0 < n) (h2 : 1 < n) :
    (Matrix.single (⟨0, h1⟩ : Fin n) (⟨1, h2⟩ : Fin n) (1 : R)) *
        (Matrix.single (⟨1, h2⟩ : Fin n) (⟨0, h1⟩ : Fin n) 1) ≠
      (Matrix.single (⟨1, h2⟩ : Fin n) (⟨0, h1⟩ : Fin n) (1 : R)) *
        (Matrix.single (⟨0, h1⟩ : Fin n) (⟨1, h2⟩ : Fin n) 1) := by
  intro h
  have h00 := congrFun (congrFun h (⟨0, h1⟩ : Fin n)) (⟨0, h1⟩ : Fin n)
  have hne : (⟨0, h1⟩ : Fin n) ≠ ⟨1, h2⟩ := by simp [Fin.ext_iff]
  simp only [Matrix.mul_apply] at h00
  rw [Finset.sum_eq_single (⟨1, h2⟩ : Fin n), Finset.sum_eq_single (⟨0, h1⟩ : Fin n)] at h00
  · simp at h00
  · intro k _ hk; simp [hk.symm]
  · intro hk; exact absurd (Finset.mem_univ _) hk
  · intro k _ hk; simp [hk.symm]
  · intro hk; exact absurd (Finset.mem_univ _) hk

def mat2R_01 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1
def mat2R_10 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 1 0 1
theorem mat2R_noncomm_h : mat2R_01 * mat2R_10 ≠ mat2R_10 * mat2R_01 :=
  mat_single01_ne (by decide) (by decide)

def mat2C_01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
def mat2C_10 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
theorem mat2C_noncomm_h : mat2C_01 * mat2C_10 ≠ mat2C_10 * mat2C_01 :=
  mat_single01_ne (by decide) (by decide)

def mat3R_01 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 1 1
def mat3R_10 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 1 0 1
theorem mat3R_noncomm_h : mat3R_01 * mat3R_10 ≠ mat3R_10 * mat3R_01 :=
  mat_single01_ne (by decide) (by decide)

def mat4R_01 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.single 0 1 1
def mat4R_10 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.single 1 0 1
theorem mat4R_noncomm_h : mat4R_01 * mat4R_10 ≠ mat4R_10 * mat4R_01 :=
  mat_single01_ne (by decide) (by decide)

def mat4C_01 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.single 0 1 1
def mat4C_10 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.single 1 0 1
theorem mat4C_noncomm_h : mat4C_01 * mat4C_10 ≠ mat4C_10 * mat4C_01 :=
  mat_single01_ne (by decide) (by decide)

def mat5R_01 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.single 0 1 1
def mat5R_10 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.single 1 0 1
theorem mat5R_noncomm_h : mat5R_01 * mat5R_10 ≠ mat5R_10 * mat5R_01 :=
  mat_single01_ne (by decide) (by decide)

def mat6R_01 : Matrix (Fin 6) (Fin 6) ℝ := Matrix.single 0 1 1
def mat6R_10 : Matrix (Fin 6) (Fin 6) ℝ := Matrix.single 1 0 1
theorem mat6R_noncomm_h : mat6R_01 * mat6R_10 ≠ mat6R_10 * mat6R_01 :=
  mat_single01_ne (by decide) (by decide)

def mat8R_01 : Matrix (Fin 8) (Fin 8) ℝ := Matrix.single 0 1 1
def mat8R_10 : Matrix (Fin 8) (Fin 8) ℝ := Matrix.single 1 0 1
theorem mat8R_noncomm_h : mat8R_01 * mat8R_10 ≠ mat8R_10 * mat8R_01 :=
  mat_single01_ne (by decide) (by decide)

def mat10R_01 : Matrix (Fin 10) (Fin 10) ℝ := Matrix.single 0 1 1
def mat10R_10 : Matrix (Fin 10) (Fin 10) ℝ := Matrix.single 1 0 1
theorem mat10R_noncomm_h : mat10R_01 * mat10R_10 ≠ mat10R_10 * mat10R_01 :=
  mat_single01_ne (by decide) (by decide)

end E66ThreeGrading

end InfoGeometry.Orthogonal.O55SubalgebraHierarchy




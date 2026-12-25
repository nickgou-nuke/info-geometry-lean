/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.ErlangenLogPotentialOrder01
import InfoGeometry.Analysis.ComplexMatrixLogDetCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Non-Commutative Odds-Density Bijection, Resolvent Calculus, and Polar Parameterization

Formalizes the finite-dimensional and abstract non-commutative algebraic correspondence between
unbounded positive odds operators `X` and bounded density operators `R = X (1 + X)⁻¹`, its
matrix specialization `X = Wᴴ W` and `X = Wᵀ W`, polar exponential parameterization
`W = U exp(-(1/2) H)`, trace-log-determinant identities, and logit inversion.

## Epistemic Boundary
- **Kernel-proved in this module (Lean 4.36.0, standard axioms only):**
  - Abstract `[Ring A]` two-sided bijection `X ↔ R`, resolvent identities
    `1 - R = (1 + X)⁻¹`, `U * X * U = R * (1 - R)`, commutation `[X, U] = 0`, and Cayley
    relations `C = (1 - X) U = 1 - 2 R`.
  - Unconditional positive definiteness `(1 + Wᴴ W).PosDef` and `(1 + Wᵀ W).PosDef` for all
    finite matrices `W` over `ℂ` and `ℝ`, unconditional density bijection, polar exponential
    identities `Wᴴ W = exp(-H)` and `R = (1 + exp H)⁻¹`, real and complex spectral
    `Tr(CFC.log A) = ln det A` bridges, and logit recovery `-CFC.log (R (1 - R)⁻¹) = H`.
  - Closed Trap T16 non-commutativity witnesses on `Matrix (Fin 2) (Fin 2) ℝ` and `ℂ`.
- **CAS-verified identities (external audit artifact):**
  - Concrete `2 × 2` rational checks and multi-matrix Fubini-Study / BKM / Berezinian
    evaluations in `scripts/cas/parakahler_odds_berezinian_twinframe_audit.json`
    (`round_trip_verified: true`).
- **Out-of-scope (not formalized here):**
  - Infinite-dimensional unbounded operator extensions, Type-III von Neumann algebras, and
    infinite-mode QFT state constructions.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace InfoGeometry.PureMath.OddsDensityResolventPolar

section AbstractRingOddsDensity

variable {A : Type*} [Ring A]

def oddsToDensityOfInv (X U : A) : A := X * U

def densityToOddsOfInv (R V : A) : A := R * V

def cayleyOfOddsInv (X U : A) : A := (1 - X) * U

theorem one_sub_odds_to_density_eq_inv {X U : A} (hUr : (1 + X) * U = 1) :
    1 - oddsToDensityOfInv X U = U := by
  have h : U + X * U = 1 := by
    calc
      U + X * U = (1 + X) * U := by noncomm_ring
      _ = 1 := hUr
  unfold oddsToDensityOfInv
  exact sub_eq_of_eq_add h.symm

theorem one_add_odds_inv_eq_one_sub_density {X U : A}
    (hUl : U * (1 + X) = 1) (hUr : (1 + X) * U = 1) :
    (1 + X) * (1 - oddsToDensityOfInv X U) = 1 ∧
      (1 - oddsToDensityOfInv X U) * (1 + X) = 1 := by
  rw [one_sub_odds_to_density_eq_inv hUr]
  exact ⟨hUr, hUl⟩

theorem commute_odds_resolvent {X U : A}
    (hUl : U * (1 + X) = 1) (hUr : (1 + X) * U = 1) :
    X * U = U * X := by
  have h1 : U + X * U = 1 := by
    calc
      U + X * U = (1 + X) * U := by noncomm_ring
      _ = 1 := hUr
  have h2 : U + U * X = 1 := by
    calc
      U + U * X = U * (1 + X) := by noncomm_ring
      _ = 1 := hUl
  exact add_left_cancel (h1.trans h2.symm)

theorem commute_density_one_sub (R : A) :
    R * (1 - R) = (1 - R) * R := by
  noncomm_ring

theorem odds_density_roundtrip_left {X U V : A}
    (hUl : U * (1 + X) = 1) (hUr : (1 + X) * U = 1)
    (hVl : V * (1 - oddsToDensityOfInv X U) = 1) :
    densityToOddsOfInv (oddsToDensityOfInv X U) V = X := by
  have hVU : V * U = 1 := by
    rwa [one_sub_odds_to_density_eq_inv hUr] at hVl
  have hV : V = 1 + X := by
    calc
      V = V * (U * (1 + X)) := by rw [hUl, mul_one]
      _ = (V * U) * (1 + X) := by rw [mul_assoc]
      _ = 1 + X := by rw [hVU, one_mul]
  unfold densityToOddsOfInv oddsToDensityOfInv
  rw [hV, mul_assoc, hUl, mul_one]

theorem odds_density_roundtrip_right {R V U : A}
    (hVl : V * (1 - R) = 1) (hVr : (1 - R) * V = 1)
    (hUr : (1 + densityToOddsOfInv R V) * U = 1) :
    oddsToDensityOfInv (densityToOddsOfInv R V) U = R := by
  have hVeq : 1 + densityToOddsOfInv R V = V := by
    unfold densityToOddsOfInv
    calc
      1 + R * V = (1 - R) * V + R * V := by rw [hVr]
      _ = V := by noncomm_ring
  have hUeq : U = 1 - R := by
    calc
      U = 1 * U := by rw [one_mul]
      _ = ((1 - R) * V) * U := by rw [hVr]
      _ = (1 - R) * (V * U) := by rw [mul_assoc]
      _ = (1 - R) * ((1 + densityToOddsOfInv R V) * U) := by rw [hVeq]
      _ = 1 - R := by rw [hUr, mul_one]
  unfold oddsToDensityOfInv densityToOddsOfInv
  rw [hUeq, mul_assoc, hVl, mul_one]

theorem resolvent_variance_eq_density_one_sub {X U : A}
    (hUl : U * (1 + X) = 1) (hUr : (1 + X) * U = 1) :
    U * X * U = oddsToDensityOfInv X U * (1 - oddsToDensityOfInv X U) := by
  rw [one_sub_odds_to_density_eq_inv hUr, ← commute_odds_resolvent hUl hUr]
  rfl

theorem cayley_of_odds_relations {X U : A} (hUr : (1 + X) * U = 1) :
    cayleyOfOddsInv X U = 1 - 2 * oddsToDensityOfInv X U ∧
      1 - cayleyOfOddsInv X U = 2 * oddsToDensityOfInv X U ∧
      1 + cayleyOfOddsInv X U = 2 * (1 - oddsToDensityOfInv X U) := by
  have hR : 1 - X * U = U := by
    simpa [oddsToDensityOfInv] using one_sub_odds_to_density_eq_inv hUr
  have hC : cayleyOfOddsInv X U = 1 - 2 * oddsToDensityOfInv X U := by
    unfold cayleyOfOddsInv oddsToDensityOfInv
    calc
      (1 - X) * U = U - X * U := by noncomm_ring
      _ = (1 - X * U) - X * U := by rw [hR]
      _ = 1 - 2 * (X * U) := by noncomm_ring
  refine ⟨hC, ?_, ?_⟩
  · rw [hC]
    noncomm_ring
  · rw [hC]
    noncomm_ring

end AbstractRingOddsDensity

section MatrixOddsDensity

variable {n : ℕ}

def gramMatrix (W : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Wᴴ * W

def realGramMatrix (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Wᵀ * W

def densityOfWeight (W : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  gramMatrix W * (1 + gramMatrix W)⁻¹

def realDensityOfWeight (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  realGramMatrix W * (1 + realGramMatrix W)⁻¹

def densityToOddsMat (R : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  R * (1 - R)⁻¹

def realDensityToOddsMat (R : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  R * (1 - R)⁻¹

lemma gram_matrix_pos_semidef (W : Matrix (Fin n) (Fin n) ℂ) :
    (gramMatrix W).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self W

lemma real_gram_matrix_pos_semidef (W : Matrix (Fin n) (Fin n) ℝ) :
    (realGramMatrix W).PosSemidef := by
  change (Wᵀ * W).PosSemidef
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self W

theorem pos_def_one_add_pos_semidef_complex {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.PosSemidef) : (1 + X).PosDef := by
  have hHerm : (1 + X).IsHermitian := Matrix.isHermitian_one.add hX.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx => ?_
  have h1 : 0 < x† ⬝ᵥ x := by
    simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hx
  have h2 : 0 ≤ x† ⬝ᵥ (X *ᵥ x) := hX.dotProduct_mulVec_nonneg x
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  exact add_pos_of_pos_of_nonneg h1 h2

theorem pos_def_one_add_pos_semidef_real {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) : (1 + X).PosDef := by
  have hHerm : (1 + X).IsHermitian := Matrix.isHermitian_one.add hX.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx => ?_
  have h1 : 0 < x† ⬝ᵥ x := by
    simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hx
  have h2 : 0 ≤ x† ⬝ᵥ (X *ᵥ x) := hX.dotProduct_mulVec_nonneg x
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  exact add_pos_of_pos_of_nonneg h1 h2

theorem pos_def_one_add_gram (W : Matrix (Fin n) (Fin n) ℂ) :
    (1 + gramMatrix W).PosDef :=
  pos_def_one_add_pos_semidef_complex (gram_matrix_pos_semidef W)

theorem pos_def_one_add_real_gram (W : Matrix (Fin n) (Fin n) ℝ) :
    (1 + realGramMatrix W).PosDef :=
  pos_def_one_add_pos_semidef_real (real_gram_matrix_pos_semidef W)

theorem is_unit_one_add_gram (W : Matrix (Fin n) (Fin n) ℂ) :
    IsUnit (1 + gramMatrix W) :=
  (pos_def_one_add_gram W).isUnit

theorem is_unit_one_add_real_gram (W : Matrix (Fin n) (Fin n) ℝ) :
    IsUnit (1 + realGramMatrix W) :=
  (pos_def_one_add_real_gram W).isUnit

private lemma inv_mul_self_of_pos_def_c {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosDef) :
    M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M (Matrix.isUnit_iff_isUnit_det M |>.mp hM.isUnit)

private lemma mul_inv_self_of_pos_def_c {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosDef) :
    M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (Matrix.isUnit_iff_isUnit_det M |>.mp hM.isUnit)

private lemma inv_mul_self_of_pos_def_r {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M (Matrix.isUnit_iff_isUnit_det M |>.mp hM.isUnit)

private lemma mul_inv_self_of_pos_def_r {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (Matrix.isUnit_iff_isUnit_det M |>.mp hM.isUnit)

theorem one_sub_density_of_weight_eq_inv (W : Matrix (Fin n) (Fin n) ℂ) :
    1 - densityOfWeight W = (1 + gramMatrix W)⁻¹ :=
  one_sub_odds_to_density_eq_inv (mul_inv_self_of_pos_def_c (pos_def_one_add_gram W))

theorem one_sub_real_density_of_weight_eq_inv (W : Matrix (Fin n) (Fin n) ℝ) :
    1 - realDensityOfWeight W = (1 + realGramMatrix W)⁻¹ :=
  one_sub_odds_to_density_eq_inv (mul_inv_self_of_pos_def_r (pos_def_one_add_real_gram W))

theorem one_sub_density_of_weight_pos_def (W : Matrix (Fin n) (Fin n) ℂ) :
    (1 - densityOfWeight W).PosDef := by
  rw [one_sub_density_of_weight_eq_inv]
  exact (pos_def_one_add_gram W).inv

theorem one_sub_real_density_of_weight_pos_def (W : Matrix (Fin n) (Fin n) ℝ) :
    (1 - realDensityOfWeight W).PosDef := by
  rw [one_sub_real_density_of_weight_eq_inv]
  exact (pos_def_one_add_real_gram W).inv

theorem commute_gram_inv_one_add (W : Matrix (Fin n) (Fin n) ℂ) :
    gramMatrix W * (1 + gramMatrix W)⁻¹ = (1 + gramMatrix W)⁻¹ * gramMatrix W :=
  commute_odds_resolvent (inv_mul_self_of_pos_def_c (pos_def_one_add_gram W))
    (mul_inv_self_of_pos_def_c (pos_def_one_add_gram W))

theorem commute_real_gram_inv_one_add (W : Matrix (Fin n) (Fin n) ℝ) :
    realGramMatrix W * (1 + realGramMatrix W)⁻¹ =
      (1 + realGramMatrix W)⁻¹ * realGramMatrix W :=
  commute_odds_resolvent (inv_mul_self_of_pos_def_r (pos_def_one_add_real_gram W))
    (mul_inv_self_of_pos_def_r (pos_def_one_add_real_gram W))

theorem density_to_odds_of_weight (W : Matrix (Fin n) (Fin n) ℂ) :
    densityToOddsMat (densityOfWeight W) = gramMatrix W := by
  have h1 := one_sub_density_of_weight_pos_def W
  exact odds_density_roundtrip_left
    (inv_mul_self_of_pos_def_c (pos_def_one_add_gram W))
    (mul_inv_self_of_pos_def_c (pos_def_one_add_gram W))
    (inv_mul_self_of_pos_def_c h1)

theorem real_density_to_odds_of_weight (W : Matrix (Fin n) (Fin n) ℝ) :
    realDensityToOddsMat (realDensityOfWeight W) = realGramMatrix W := by
  have h1 := one_sub_real_density_of_weight_pos_def W
  exact odds_density_roundtrip_left
    (inv_mul_self_of_pos_def_r (pos_def_one_add_real_gram W))
    (mul_inv_self_of_pos_def_r (pos_def_one_add_real_gram W))
    (inv_mul_self_of_pos_def_r h1)

theorem resolvent_variance_of_weight (W : Matrix (Fin n) (Fin n) ℂ) :
    (1 + gramMatrix W)⁻¹ * gramMatrix W * (1 + gramMatrix W)⁻¹ =
      densityOfWeight W * (1 - densityOfWeight W) :=
  resolvent_variance_eq_density_one_sub
    (inv_mul_self_of_pos_def_c (pos_def_one_add_gram W))
    (mul_inv_self_of_pos_def_c (pos_def_one_add_gram W))

theorem real_resolvent_variance_of_weight (W : Matrix (Fin n) (Fin n) ℝ) :
    (1 + realGramMatrix W)⁻¹ * realGramMatrix W * (1 + realGramMatrix W)⁻¹ =
      realDensityOfWeight W * (1 - realDensityOfWeight W) :=
  resolvent_variance_eq_density_one_sub
    (inv_mul_self_of_pos_def_r (pos_def_one_add_real_gram W))
    (mul_inv_self_of_pos_def_r (pos_def_one_add_real_gram W))

theorem density_of_weight_hermitian (W : Matrix (Fin n) (Fin n) ℂ) :
    (densityOfWeight W).IsHermitian := by
  have h1 : (1 - densityOfWeight W).IsHermitian := (one_sub_density_of_weight_pos_def W).isHermitian
  have hsub : densityOfWeight W = 1 - (1 - densityOfWeight W) := by abel
  rw [hsub]
  exact Matrix.isHermitian_one.sub h1

theorem density_of_weight_pos_semidef (W : Matrix (Fin n) (Fin n) ℂ) :
    (densityOfWeight W).PosSemidef := by
  let U : Matrix (Fin n) (Fin n) ℂ := (1 + gramMatrix W)⁻¹
  have hU_pd : U.PosDef := (pos_def_one_add_gram W).inv
  have hU_herm : Uᴴ = U := hU_pd.isHermitian
  have hcomm : gramMatrix W * U = U * gramMatrix W := commute_gram_inv_one_add W
  have hinv : (1 + gramMatrix W) * U = 1 := mul_inv_self_of_pos_def_c (pos_def_one_add_gram W)
  have hsplit : densityOfWeight W = (W * U)ᴴ * (W * U) + (gramMatrix W * U)ᴴ * (gramMatrix W * U) := by
    have hWU : (W * U)ᴴ * (W * U) = U * gramMatrix W * U := by
      rw [Matrix.conjTranspose_mul, hU_herm]
      simp only [gramMatrix, mul_assoc]
    have hXU : (gramMatrix W * U)ᴴ * (gramMatrix W * U) = U * gramMatrix W * (gramMatrix W * U) := by
      rw [Matrix.conjTranspose_mul, hU_herm, (gram_matrix_pos_semidef W).isHermitian.eq]
    rw [hWU, hXU]
    calc
      densityOfWeight W = U * gramMatrix W * 1 := by
        rw [densityOfWeight, hcomm, mul_one]
      _ = U * gramMatrix W * ((1 + gramMatrix W) * U) := by rw [hinv]
      _ = U * gramMatrix W * U + U * gramMatrix W * (gramMatrix W * U) := by noncomm_ring
  rw [hsplit]
  exact (Matrix.posSemidef_conjTranspose_mul_self (W * U)).add
    (Matrix.posSemidef_conjTranspose_mul_self (gramMatrix W * U))

theorem odds_density_pos_semidef_bijection_complex :
    (∀ X : Matrix (Fin n) (Fin n) ℂ, X.PosSemidef →
      let R := X * (1 + X)⁻¹
      R.PosSemidef ∧ (1 - R).PosDef ∧ R * (1 - R)⁻¹ = X) ∧
    (∀ R : Matrix (Fin n) (Fin n) ℂ, R.PosSemidef → (1 - R).PosDef →
      let X := R * (1 - R)⁻¹
      X.PosSemidef ∧ X * (1 + X)⁻¹ = R) := by
  refine ⟨fun X hX => ?_, fun R hR h1R => ?_⟩
  · have h1X : (1 + X).PosDef := pos_def_one_add_pos_semidef_complex hX
    let U := (1 + X)⁻¹
    have hUl : U * (1 + X) = 1 := inv_mul_self_of_pos_def_c h1X
    have hUr : (1 + X) * U = 1 := mul_inv_self_of_pos_def_c h1X
    have hcomm : X * U = U * X := commute_odds_resolvent hUl hUr
    have hU_herm : Uᴴ = U := h1X.inv.isHermitian
    have h1R_eq : 1 - X * U = U := one_sub_odds_to_density_eq_inv hUr
    have h1R_pd : (1 - X * U).PosDef := by rw [h1R_eq]; exact h1X.inv
    have hsplit : X * U = Uᴴ * X * U + (X * U)ᴴ * (X * U) := by
      have hXU : (X * U)ᴴ * (X * U) = U * X * (X * U) := by
        rw [Matrix.conjTranspose_mul, hU_herm, hX.isHermitian.eq]
      rw [hU_herm, hXU]
      calc
        X * U = U * X * 1 := by rw [hcomm, mul_one]
        _ = U * X * ((1 + X) * U) := by rw [hUr]
        _ = U * X * U + U * X * (X * U) := by noncomm_ring
    have hR_psd : (X * U).PosSemidef := by
      rw [hsplit]
      exact (hX.conjTranspose_mul_mul_same U).add (Matrix.posSemidef_conjTranspose_mul_self (X * U))
    exact ⟨hR_psd, h1R_pd, odds_density_roundtrip_left hUl hUr (inv_mul_self_of_pos_def_c h1R_pd)⟩
  · let V := (1 - R)⁻¹
    have hVl : V * (1 - R) = 1 := inv_mul_self_of_pos_def_c h1R
    have hVr : (1 - R) * V = 1 := mul_inv_self_of_pos_def_c h1R
    have hcomm_1R : Commute R (1 - R) := commute_density_one_sub R
    have hcomm_RV : R * V = V * R := by
      calc
        R * V = (V * (1 - R)) * R * V := by rw [hVl, one_mul]
        _ = V * ((1 - R) * R) * V := by simp only [mul_assoc]
        _ = V * (R * (1 - R)) * V := by rw [← hcomm_1R.eq]
        _ = V * R := by simp only [mul_assoc, hVr, mul_one]
    have hsqrt_comm : Commute (CFC.sqrt R) V := by
      have hRV : Commute R V := hcomm_RV
      exact hRV.cfcₙ_nnreal NNReal.sqrt
    have hsqrt_sq : CFC.sqrt R * CFC.sqrt R = R :=
      CFC.sqrt_mul_sqrt_self R (Matrix.nonneg_iff_posSemidef.mpr hR)
    have hsqrt_herm : (CFC.sqrt R)ᴴ = CFC.sqrt R :=
      (CFC.sqrt_nonneg R).posSemidef.isHermitian
    have hX_eq : R * V = (CFC.sqrt R)ᴴ * V * CFC.sqrt R := by
      calc
        R * V = (CFC.sqrt R * CFC.sqrt R) * V := by rw [hsqrt_sq]
        _ = CFC.sqrt R * (CFC.sqrt R * V) := by rw [mul_assoc]
        _ = CFC.sqrt R * (V * CFC.sqrt R) := by rw [hsqrt_comm.eq]
        _ = (CFC.sqrt R)ᴴ * V * CFC.sqrt R := by rw [hsqrt_herm, mul_assoc]
    have hX_psd : (R * V).PosSemidef := by
      rw [hX_eq]
      exact h1R.inv.posSemidef.conjTranspose_mul_mul_same (CFC.sqrt R)
    have h1X_pd : (1 + R * V).PosDef := pos_def_one_add_pos_semidef_complex hX_psd
    exact ⟨hX_psd, odds_density_roundtrip_right hVl hVr (mul_inv_self_of_pos_def_c h1X_pd)⟩

theorem odds_density_pos_semidef_bijection_real :
    (∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef →
      let R := X * (1 + X)⁻¹
      R.PosSemidef ∧ (1 - R).PosDef ∧ R * (1 - R)⁻¹ = X) ∧
    (∀ R : Matrix (Fin n) (Fin n) ℝ, R.PosSemidef → (1 - R).PosDef →
      let X := R * (1 - R)⁻¹
      X.PosSemidef ∧ X * (1 + X)⁻¹ = R) := by
  refine ⟨fun X hX => ?_, fun R hR h1R => ?_⟩
  · have h1X : (1 + X).PosDef := pos_def_one_add_pos_semidef_real hX
    let U := (1 + X)⁻¹
    have hUl : U * (1 + X) = 1 := inv_mul_self_of_pos_def_r h1X
    have hUr : (1 + X) * U = 1 := mul_inv_self_of_pos_def_r h1X
    have hcomm : X * U = U * X := commute_odds_resolvent hUl hUr
    have hU_herm : Uᴴ = U := h1X.inv.isHermitian
    have h1R_eq : 1 - X * U = U := one_sub_odds_to_density_eq_inv hUr
    have h1R_pd : (1 - X * U).PosDef := by rw [h1R_eq]; exact h1X.inv
    have hsplit : X * U = Uᴴ * X * U + (X * U)ᴴ * (X * U) := by
      have hXU : (X * U)ᴴ * (X * U) = U * X * (X * U) := by
        rw [Matrix.conjTranspose_mul, hU_herm, hX.isHermitian.eq]
      rw [hU_herm, hXU]
      calc
        X * U = U * X * 1 := by rw [hcomm, mul_one]
        _ = U * X * ((1 + X) * U) := by rw [hUr]
        _ = U * X * U + U * X * (X * U) := by noncomm_ring
    have hR_psd : (X * U).PosSemidef := by
      rw [hsplit]
      exact (hX.conjTranspose_mul_mul_same U).add (Matrix.posSemidef_conjTranspose_mul_self (X * U))
    exact ⟨hR_psd, h1R_pd, odds_density_roundtrip_left hUl hUr (inv_mul_self_of_pos_def_r h1R_pd)⟩
  · let V := (1 - R)⁻¹
    have hVl : V * (1 - R) = 1 := inv_mul_self_of_pos_def_r h1R
    have hVr : (1 - R) * V = 1 := mul_inv_self_of_pos_def_r h1R
    have hcomm_1R : Commute R (1 - R) := commute_density_one_sub R
    have hcomm_RV : R * V = V * R := by
      calc
        R * V = (V * (1 - R)) * R * V := by rw [hVl, one_mul]
        _ = V * ((1 - R) * R) * V := by simp only [mul_assoc]
        _ = V * (R * (1 - R)) * V := by rw [← hcomm_1R.eq]
        _ = V * R := by simp only [mul_assoc, hVr, mul_one]
    have hsqrt_comm : Commute (CFC.sqrt R) V := by
      have hRV : Commute R V := hcomm_RV
      exact hRV.cfcₙ_nnreal NNReal.sqrt
    have hsqrt_sq : CFC.sqrt R * CFC.sqrt R = R :=
      CFC.sqrt_mul_sqrt_self R (Matrix.nonneg_iff_posSemidef.mpr hR)
    have hsqrt_herm : (CFC.sqrt R)ᴴ = CFC.sqrt R :=
      (CFC.sqrt_nonneg R).posSemidef.isHermitian
    have hX_eq : R * V = (CFC.sqrt R)ᴴ * V * CFC.sqrt R := by
      calc
        R * V = (CFC.sqrt R * CFC.sqrt R) * V := by rw [hsqrt_sq]
        _ = CFC.sqrt R * (CFC.sqrt R * V) := by rw [mul_assoc]
        _ = CFC.sqrt R * (V * CFC.sqrt R) := by rw [hsqrt_comm.eq]
        _ = (CFC.sqrt R)ᴴ * V * CFC.sqrt R := by rw [hsqrt_herm, mul_assoc]
    have hX_psd : (R * V).PosSemidef := by
      rw [hX_eq]
      exact h1R.inv.posSemidef.conjTranspose_mul_mul_same (CFC.sqrt R)
    have h1X_pd : (1 + R * V).PosDef := pos_def_one_add_pos_semidef_real hX_psd
    exact ⟨hX_psd, odds_density_roundtrip_right hVl hVr (mul_inv_self_of_pos_def_r h1X_pd)⟩

end MatrixOddsDensity

section PolarAndTraceLogDet

variable {n : ℕ}

theorem polar_gram_eq_exp_neg
    {W U H : Matrix (Fin n) (Fin n) ℂ}
    (hW : W = U * NormedSpace.exp (-(1 / 2 : ℂ) • H))
    (hU : Uᴴ * U = 1) (hH : H.IsHermitian) :
    gramMatrix W = NormedSpace.exp (-H) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ (Matrix (Fin n) (Fin n) ℂ)
  have hH_sa : star H = H := hH.eq
  have hstar_half : star (NormedSpace.exp (-(1 / 2 : ℂ) • H)) =
      NormedSpace.exp (-(1 / 2 : ℂ) • H) := by
    rw [NormedSpace.star_exp, star_smul, hH_sa]
    congr 2
    norm_num
  have hcomm : Commute (-(1 / 2 : ℂ) • H) (-(1 / 2 : ℂ) • H) := Commute.refl _
  have hsum : -(1 / 2 : ℂ) • H + -(1 / 2 : ℂ) • H = -H := by
    rw [← add_smul]
    norm_num
  unfold gramMatrix
  rw [hW, Matrix.conjTranspose_mul]
  change star (NormedSpace.exp (-(1 / 2 : ℂ) • H)) * Uᴴ *
      (U * NormedSpace.exp (-(1 / 2 : ℂ) • H)) = NormedSpace.exp (-H)
  rw [hstar_half]
  calc
    NormedSpace.exp (-(1 / 2 : ℂ) • H) * Uᴴ * (U * NormedSpace.exp (-(1 / 2 : ℂ) • H))
        = NormedSpace.exp (-(1 / 2 : ℂ) • H) * (Uᴴ * U) *
            NormedSpace.exp (-(1 / 2 : ℂ) • H) := by noncomm_ring
    _ = NormedSpace.exp (-(1 / 2 : ℂ) • H) * NormedSpace.exp (-(1 / 2 : ℂ) • H) := by
          rw [hU, mul_one]
    _ = NormedSpace.exp (-(1 / 2 : ℂ) • H + -(1 / 2 : ℂ) • H) :=
          (NormedSpace.exp_add_of_commute hcomm).symm
    _ = NormedSpace.exp (-H) := by rw [hsum]

theorem real_polar_gram_eq_exp_neg
    {W U H : Matrix (Fin n) (Fin n) ℝ}
    (hW : W = U * NormedSpace.exp (-(1 / 2 : ℝ) • H))
    (hU : Uᵀ * U = 1) (hH : H.IsSymm) :
    realGramMatrix W = NormedSpace.exp (-H) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin n) (Fin n) ℝ)
  have hH_sa : star H = H := Matrix.isHermitian_iff_isSymm.mpr hH
  have hstar_half : star (NormedSpace.exp (-(1 / 2 : ℝ) • H)) =
      NormedSpace.exp (-(1 / 2 : ℝ) • H) := by
    rw [NormedSpace.star_exp, star_smul, star_trivial, hH_sa]
  have hcomm : Commute (-(1 / 2 : ℝ) • H) (-(1 / 2 : ℝ) • H) := Commute.refl _
  have hsum : -(1 / 2 : ℝ) • H + -(1 / 2 : ℝ) • H = -H := by
    rw [← add_smul]
    norm_num
  unfold realGramMatrix
  rw [hW, Matrix.transpose_mul]
  have hT_star : (NormedSpace.exp (-(1 / 2 : ℝ) • H))ᵀ =
      star (NormedSpace.exp (-(1 / 2 : ℝ) • H)) := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hT_star, hstar_half]
  calc
    NormedSpace.exp (-(1 / 2 : ℝ) • H) * Uᵀ * (U * NormedSpace.exp (-(1 / 2 : ℝ) • H))
        = NormedSpace.exp (-(1 / 2 : ℝ) • H) * (Uᵀ * U) *
            NormedSpace.exp (-(1 / 2 : ℝ) • H) := by noncomm_ring
    _ = NormedSpace.exp (-(1 / 2 : ℝ) • H) * NormedSpace.exp (-(1 / 2 : ℝ) • H) := by
          rw [hU, mul_one]
    _ = NormedSpace.exp (-(1 / 2 : ℝ) • H + -(1 / 2 : ℝ) • H) :=
          (NormedSpace.exp_add_of_commute hcomm).symm
    _ = NormedSpace.exp (-H) := by rw [hsum]

theorem density_of_polar_eq_inv_one_add_exp
    {W U H : Matrix (Fin n) (Fin n) ℂ}
    (hW : W = U * NormedSpace.exp (-(1 / 2 : ℂ) • H))
    (hU : Uᴴ * U = 1) (hH : H.IsHermitian) :
    densityOfWeight W = (1 + NormedSpace.exp H)⁻¹ := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ (Matrix (Fin n) (Fin n) ℂ)
  have hG : gramMatrix W = NormedSpace.exp (-H) := polar_gram_eq_exp_neg hW hU hH
  have hcomm : Commute H (-H) := Commute.neg_right (Commute.refl H)
  have hexp_mul : NormedSpace.exp H * NormedSpace.exp (-H) = 1 := by
    rw [← NormedSpace.exp_add_of_commute hcomm, add_neg_cancel, NormedSpace.exp_zero]
  have hprod : (1 + NormedSpace.exp H) * densityOfWeight W = 1 := by
    unfold densityOfWeight
    rw [hG, ← mul_assoc, add_mul, one_mul, hexp_mul, add_comm]
    exact mul_inv_self_of_pos_def_c (by
      rw [← hG]
      exact pos_def_one_add_gram W)
  have h1exp_unit : IsUnit (1 + NormedSpace.exp H) := by
    have hpd : (1 + NormedSpace.exp H).PosDef := by
      have hhalf : NormedSpace.exp H =
          (NormedSpace.exp ((1 / 2 : ℂ) • H))ᴴ * NormedSpace.exp ((1 / 2 : ℂ) • H) := by
        have hstar : (NormedSpace.exp ((1 / 2 : ℂ) • H))ᴴ =
            NormedSpace.exp ((1 / 2 : ℂ) • H) := by
          have hH_sa : star H = H := hH.eq
          change star (NormedSpace.exp ((1 / 2 : ℂ) • H)) = _
          rw [NormedSpace.star_exp, star_smul, hH_sa]
          congr 2
          norm_num
        rw [hstar, ← NormedSpace.exp_add_of_commute (Commute.refl _), ← add_smul]
        norm_num
      rw [hhalf]
      exact pos_def_one_add_pos_semidef_complex
        (Matrix.posSemidef_conjTranspose_mul_self _)
    exact hpd.isUnit
  have hinv_l : (1 + NormedSpace.exp H)⁻¹ * (1 + NormedSpace.exp H) = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp h1exp_unit)
  calc
    densityOfWeight W = ((1 + NormedSpace.exp H)⁻¹ * (1 + NormedSpace.exp H)) *
        densityOfWeight W := by rw [hinv_l, one_mul]
    _ = (1 + NormedSpace.exp H)⁻¹ * ((1 + NormedSpace.exp H) * densityOfWeight W) := by
          rw [mul_assoc]
    _ = (1 + NormedSpace.exp H)⁻¹ := by rw [hprod, mul_one]

theorem real_density_of_polar_eq_inv_one_add_exp
    {W U H : Matrix (Fin n) (Fin n) ℝ}
    (hW : W = U * NormedSpace.exp (-(1 / 2 : ℝ) • H))
    (hU : Uᵀ * U = 1) (hH : H.IsSymm) :
    realDensityOfWeight W = (1 + NormedSpace.exp H)⁻¹ := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin n) (Fin n) ℝ)
  have hG : realGramMatrix W = NormedSpace.exp (-H) := real_polar_gram_eq_exp_neg hW hU hH
  have hcomm : Commute H (-H) := Commute.neg_right (Commute.refl H)
  have hexp_mul : NormedSpace.exp H * NormedSpace.exp (-H) = 1 := by
    rw [← NormedSpace.exp_add_of_commute hcomm, add_neg_cancel, NormedSpace.exp_zero]
  have hprod : (1 + NormedSpace.exp H) * realDensityOfWeight W = 1 := by
    unfold realDensityOfWeight
    rw [hG, ← mul_assoc, add_mul, one_mul, hexp_mul, add_comm]
    exact mul_inv_self_of_pos_def_r (by
      rw [← hG]
      exact pos_def_one_add_real_gram W)
  have h1exp_unit : IsUnit (1 + NormedSpace.exp H) := by
    have hpd : (1 + NormedSpace.exp H).PosDef := by
      have hhalf : NormedSpace.exp H =
          (NormedSpace.exp ((1 / 2 : ℝ) • H))ᵀ * NormedSpace.exp ((1 / 2 : ℝ) • H) := by
        have hT : (NormedSpace.exp ((1 / 2 : ℝ) • H))ᵀ =
            NormedSpace.exp ((1 / 2 : ℝ) • H) := by
          have hH_sa : star H = H := Matrix.isHermitian_iff_isSymm.mpr hH
          have hs : star (NormedSpace.exp ((1 / 2 : ℝ) • H)) =
              NormedSpace.exp ((1 / 2 : ℝ) • H) := by
            rw [NormedSpace.star_exp, star_smul, star_trivial, hH_sa]
          simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
            using hs
        rw [hT, ← NormedSpace.exp_add_of_commute (Commute.refl _), ← add_smul]
        norm_num
      rw [hhalf]
      exact pos_def_one_add_real_gram _
    exact hpd.isUnit
  have hinv_l : (1 + NormedSpace.exp H)⁻¹ * (1 + NormedSpace.exp H) = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp h1exp_unit)
  calc
    realDensityOfWeight W = ((1 + NormedSpace.exp H)⁻¹ * (1 + NormedSpace.exp H)) *
        realDensityOfWeight W := by rw [hinv_l, one_mul]
    _ = (1 + NormedSpace.exp H)⁻¹ * ((1 + NormedSpace.exp H) * realDensityOfWeight W) := by
          rw [mul_assoc]
    _ = (1 + NormedSpace.exp H)⁻¹ := by rw [hprod, mul_one]

theorem trace_cfc_log_complex_pos_def (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) :
    Matrix.trace (CFC.log A) = Complex.ofReal (Real.log (Matrix.det A).re) := by
  classical
  let eig := hA.isHermitian.eigenvalues
  let U := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hcfc : CFC.log A =
      Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ)
        hA.isHermitian.eigenvectorUnitary
        (Matrix.diagonal (RCLike.ofReal ∘ (Real.log ∘ eig))) := by
    change cfc Real.log A = _
    exact hA.isHermitian.cfc_eq Real.log
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have htrace_cfc : Matrix.trace (CFC.log A) =
      Complex.ofReal (∑ i : Fin n, Real.log (eig i)) := by
    rw [hcfc]
    simp only [Unitary.conjStarAlgAut_apply]
    change Matrix.trace (U * Matrix.diagonal (fun i => Complex.ofReal (Real.log (eig i))) *
      star U) = _
    rw [Matrix.trace_mul_cycle, hUsU, one_mul, Matrix.trace_diagonal]
    simp
  have hdet : (Matrix.det A).re = ∏ i : Fin n, eig i := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    change (∏ i : Fin n, (eig i : ℂ)).re = ∏ i : Fin n, eig i
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
  rw [htrace_cfc, hdet, Real.log_prod (fun i _ => (hA.eigenvalues_pos i).ne')]

theorem real_trace_cfc_log_one_add_gram (W : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (CFC.log (1 + realGramMatrix W)) = Real.log (Matrix.det (1 + realGramMatrix W)) :=
  InfoGeometry.PureMath.ErlangenLogPotentialOrder01.trace_cfc_log_eq_log_det
    (1 + realGramMatrix W) (pos_def_one_add_real_gram W)

theorem real_trace_cfc_log_polar
    {W U H : Matrix (Fin n) (Fin n) ℝ}
    (hW : W = U * NormedSpace.exp (-(1 / 2 : ℝ) • H))
    (hU : Uᵀ * U = 1) (hH : H.IsSymm) :
    Real.log (Matrix.det (1 + realGramMatrix W)) =
      Matrix.trace (CFC.log (1 + NormedSpace.exp (-H))) := by
  rw [← real_trace_cfc_log_one_add_gram W, real_polar_gram_eq_exp_neg hW hU hH]

theorem complex_log_det_one_add_gram_eq_trace_cfc_log (W : Matrix (Fin n) (Fin n) ℂ) :
    Real.log (Matrix.det (1 + gramMatrix W)).re =
      (Matrix.trace (CFC.log (1 + gramMatrix W))).re := by
  rw [trace_cfc_log_complex_pos_def (1 + gramMatrix W) (pos_def_one_add_gram W),
    Complex.ofReal_re]

theorem complex_log_det_polar_eq_trace_cfc_log
    {W U H : Matrix (Fin n) (Fin n) ℂ}
    (hW : W = U * NormedSpace.exp (-(1 / 2 : ℂ) • H))
    (hU : Uᴴ * U = 1) (hH : H.IsHermitian) :
    Real.log (Matrix.det (1 + gramMatrix W)).re =
      (Matrix.trace (CFC.log (1 + NormedSpace.exp (-H)))).re := by
  rw [complex_log_det_one_add_gram_eq_trace_cfc_log W, polar_gram_eq_exp_neg hW hU hH]

theorem logit_density_recover_gen
    {W H : Matrix (Fin n) (Fin n) ℂ}
    (hG : gramMatrix W = NormedSpace.exp (-H))
    (hH : H.IsHermitian) :
    -CFC.log (densityOfWeight W * (1 - densityOfWeight W)⁻¹) = H := by
  have hodds : densityOfWeight W * (1 - densityOfWeight W)⁻¹ = gramMatrix W :=
    density_to_odds_of_weight W
  rw [hodds, hG, CFC.log_exp (-H) hH.neg, neg_neg]

theorem real_logit_density_recover_gen
    {W H : Matrix (Fin n) (Fin n) ℝ}
    (hG : realGramMatrix W = NormedSpace.exp (-H))
    (hH : H.IsSymm) :
    -CFC.log (realDensityOfWeight W * (1 - realDensityOfWeight W)⁻¹) = H := by
  have hodds : realDensityOfWeight W * (1 - realDensityOfWeight W)⁻¹ = realGramMatrix W :=
    real_density_to_odds_of_weight W
  have hH_sa : IsSelfAdjoint (-H) := (Matrix.isHermitian_iff_isSymm.mpr hH).neg
  rw [hodds, hG, CFC.log_exp (-H) hH_sa, neg_neg]

end PolarAndTraceLogDet

section NoncommutativityWitnesses

theorem mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem mat2_complex_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem real_gram_and_density_noncomm_witness :
    ∃ W₁ W₂ : Matrix (Fin 2) (Fin 2) ℝ,
      realGramMatrix W₁ * realGramMatrix W₂ ≠ realGramMatrix W₂ * realGramMatrix W₁ ∧
      realDensityOfWeight W₁ * realDensityOfWeight W₂ ≠
        realDensityOfWeight W₂ * realDensityOfWeight W₁ := by
  let W₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  let W₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 0]
  refine ⟨W₁, W₂, ?_, ?_⟩
  · have hG₁ : realGramMatrix W₁ = !![1, 0; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [realGramMatrix, W₁, Matrix.mul_apply, Fin.sum_univ_two]
    have hG₂ : realGramMatrix W₂ = !![1, 1; 1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [realGramMatrix, W₂, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hG₁, hG₂]
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01
  · have hG₁ : realGramMatrix W₁ = !![1, 0; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [realGramMatrix, W₁, Matrix.mul_apply, Fin.sum_univ_two]
    have hG₂ : realGramMatrix W₂ = !![1, 1; 1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [realGramMatrix, W₂, Matrix.mul_apply, Fin.sum_univ_two]
    have hR₁ : realDensityOfWeight W₁ = !![(1 / 2 : ℝ), 0; 0, 0] := by
      have h1 : (1 + realGramMatrix W₁) * !![(1 / 2 : ℝ), 0; 0, 1] = 1 := by
        rw [hG₁]
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      have hinv : (1 + realGramMatrix W₁)⁻¹ = !![(1 / 2 : ℝ), 0; 0, 1] := by
        have hl : (1 + realGramMatrix W₁)⁻¹ * (1 + realGramMatrix W₁) = 1 :=
          inv_mul_self_of_pos_def_r (pos_def_one_add_real_gram W₁)
        calc
          (1 + realGramMatrix W₁)⁻¹ = (1 + realGramMatrix W₁)⁻¹ *
              ((1 + realGramMatrix W₁) * !![(1 / 2 : ℝ), 0; 0, 1]) := by rw [h1, mul_one]
          _ = ((1 + realGramMatrix W₁)⁻¹ * (1 + realGramMatrix W₁)) *
              !![(1 / 2 : ℝ), 0; 0, 1] := by rw [mul_assoc]
          _ = !![(1 / 2 : ℝ), 0; 0, 1] := by rw [hl, one_mul]
      rw [realDensityOfWeight, hinv, hG₁]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    have hR₂ : realDensityOfWeight W₂ = !![(1 / 3 : ℝ), 1 / 3; 1 / 3, 1 / 3] := by
      have h2 : (1 + realGramMatrix W₂) * !![(2 / 3 : ℝ), -(1 / 3); -(1 / 3), 2 / 3] = 1 := by
        rw [hG₂]
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      have hinv : (1 + realGramMatrix W₂)⁻¹ = !![(2 / 3 : ℝ), -(1 / 3); -(1 / 3), 2 / 3] := by
        have hl : (1 + realGramMatrix W₂)⁻¹ * (1 + realGramMatrix W₂) = 1 :=
          inv_mul_self_of_pos_def_r (pos_def_one_add_real_gram W₂)
        calc
          (1 + realGramMatrix W₂)⁻¹ = (1 + realGramMatrix W₂)⁻¹ *
              ((1 + realGramMatrix W₂) * !![(2 / 3 : ℝ), -(1 / 3); -(1 / 3), 2 / 3]) := by
            rw [h2, mul_one]
          _ = ((1 + realGramMatrix W₂)⁻¹ * (1 + realGramMatrix W₂)) *
              !![(2 / 3 : ℝ), -(1 / 3); -(1 / 3), 2 / 3] := by rw [mul_assoc]
          _ = !![(2 / 3 : ℝ), -(1 / 3); -(1 / 3), 2 / 3] := by rw [hl, one_mul]
      rw [realDensityOfWeight, hinv, hG₂]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hR₁, hR₂]
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem complex_gram_and_density_noncomm_witness :
    ∃ W₁ W₂ : Matrix (Fin 2) (Fin 2) ℂ,
      gramMatrix W₁ * gramMatrix W₂ ≠ gramMatrix W₂ * gramMatrix W₁ ∧
      densityOfWeight W₁ * densityOfWeight W₂ ≠
        densityOfWeight W₂ * densityOfWeight W₁ := by
  let W₁ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  let W₂ : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 0, 0]
  refine ⟨W₁, W₂, ?_, ?_⟩
  · have hG₁ : gramMatrix W₁ = !![1, 0; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [gramMatrix, W₁, Matrix.mul_apply, Fin.sum_univ_two]
    have hG₂ : gramMatrix W₂ = !![1, Complex.I; -Complex.I, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [gramMatrix, W₂, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hG₁, hG₂]
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  · have hG₁ : gramMatrix W₁ = !![1, 0; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [gramMatrix, W₁, Matrix.mul_apply, Fin.sum_univ_two]
    have hG₂ : gramMatrix W₂ = !![1, Complex.I; -Complex.I, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [gramMatrix, W₂, Matrix.mul_apply, Fin.sum_univ_two]
    have hR₁ : densityOfWeight W₁ = !![(1 / 2 : ℂ), 0; 0, 0] := by
      have h1 : (1 + gramMatrix W₁) * !![(1 / 2 : ℂ), 0; 0, 1] = 1 := by
        rw [hG₁]
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      have hinv : (1 + gramMatrix W₁)⁻¹ = !![(1 / 2 : ℂ), 0; 0, 1] := by
        have hl : (1 + gramMatrix W₁)⁻¹ * (1 + gramMatrix W₁) = 1 :=
          inv_mul_self_of_pos_def_c (pos_def_one_add_gram W₁)
        calc
          (1 + gramMatrix W₁)⁻¹ = (1 + gramMatrix W₁)⁻¹ *
              ((1 + gramMatrix W₁) * !![(1 / 2 : ℂ), 0; 0, 1]) := by rw [h1, mul_one]
          _ = ((1 + gramMatrix W₁)⁻¹ * (1 + gramMatrix W₁)) *
              !![(1 / 2 : ℂ), 0; 0, 1] := by rw [mul_assoc]
          _ = !![(1 / 2 : ℂ), 0; 0, 1] := by rw [hl, one_mul]
      rw [densityOfWeight, hinv, hG₁]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    have hR₂ : densityOfWeight W₂ =
        !![(1 / 3 : ℂ), Complex.I / 3; -Complex.I / 3, 1 / 3] := by
      have h2 : (1 + gramMatrix W₂) *
          !![(2 / 3 : ℂ), -Complex.I / 3; Complex.I / 3, 2 / 3] = 1 := by
        rw [hG₂]
        ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        all_goals norm_num
      have hinv : (1 + gramMatrix W₂)⁻¹ =
          !![(2 / 3 : ℂ), -Complex.I / 3; Complex.I / 3, 2 / 3] := by
        have hl : (1 + gramMatrix W₂)⁻¹ * (1 + gramMatrix W₂) = 1 :=
          inv_mul_self_of_pos_def_c (pos_def_one_add_gram W₂)
        calc
          (1 + gramMatrix W₂)⁻¹ = (1 + gramMatrix W₂)⁻¹ *
              ((1 + gramMatrix W₂) *
                !![(2 / 3 : ℂ), -Complex.I / 3; Complex.I / 3, 2 / 3]) := by rw [h2, mul_one]
          _ = ((1 + gramMatrix W₂)⁻¹ * (1 + gramMatrix W₂)) *
              !![(2 / 3 : ℂ), -Complex.I / 3; Complex.I / 3, 2 / 3] := by rw [mul_assoc]
          _ = !![(2 / 3 : ℂ), -Complex.I / 3; Complex.I / 3, 2 / 3] := by rw [hl, one_mul]
      rw [densityOfWeight, hinv, hG₂]
      ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      all_goals norm_num
    rw [hR₁, hR₂]
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

end NoncommutativityWitnesses

end InfoGeometry.PureMath.OddsDensityResolventPolar

end

#print axioms InfoGeometry.PureMath.OddsDensityResolventPolar.odds_density_roundtrip_left
#print axioms InfoGeometry.PureMath.OddsDensityResolventPolar.odds_density_roundtrip_right
#print axioms InfoGeometry.PureMath.OddsDensityResolventPolar.odds_density_pos_semidef_bijection_complex
#print axioms InfoGeometry.PureMath.OddsDensityResolventPolar.polar_gram_eq_exp_neg
#print axioms InfoGeometry.PureMath.OddsDensityResolventPolar.density_of_polar_eq_inv_one_add_exp
#print axioms InfoGeometry.PureMath.OddsDensityResolventPolar.trace_cfc_log_complex_pos_def
#print axioms InfoGeometry.PureMath.OddsDensityResolventPolar.complex_log_det_polar_eq_trace_cfc_log
#print axioms InfoGeometry.PureMath.OddsDensityResolventPolar.logit_density_recover_gen
#print axioms InfoGeometry.PureMath.OddsDensityResolventPolar.real_gram_and_density_noncomm_witness
#print axioms InfoGeometry.PureMath.OddsDensityResolventPolar.complex_gram_and_density_noncomm_witness

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.SplitAtomDoubling.Basic
import InfoGeometry.OperatorAlgebra.ChiralKreinCayleyDicksonBridge
import InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge
import InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge
import InfoGeometry.OperatorAlgebra.GrassmannFixedPointLoci
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

/-!
# Pin± Reflections, Krein/Euclidean Star Involutions, & Unified Grassmann–Krein Projectors (F23–F25)

This module integrates `PinKreinGrassmannAction` and `PinKreinGrassmannUnified` (F23–F25) into
the repository's operator-algebraic spine while strictly deduplicating shared primitives against:
- `SplitAtomDoubling.Basic` (`Block2`, `twisted`, `negative`),
- `TomitaMobiusKreinR3Bridge` (`gradeEps`, `bivectorK`, `hermKernel`, `star_inv_of_selfAdjoint`,
  `hermKernel_diag_selfAdjoint`),
- `ChiralKreinCayleyDicksonBridge` (`sheetSwap`, `chiralDiag`, `kreinMetric`, `kreinMetricInv`,
  `kreinAdj`, `projPlus`, `projMinus`),
- `KleinCartanDeRhamArnoldBridge` (`homCol`, `grassmannProjector`, `cartanInv`,
  `grassmannProjector_idem_krein_equivariant`), and
- `GrassmannFixedPointLoci` (`negUnit`, `starUnit`, `kreinOmega_complement_fixed_iff_norm_zero`,
  `kreinOmega_complement_no_fixed_of_norm_isUnit`, `bivectorK_congruence_kreinDiag`).

It also provides explicit algebraic compatibility bridges (without importing untracked
`Candidates/` modules) matching:
- `PinAdjointKleinFour` (`pinPlusAdjoint`, `pinMinusAdjoint`, `spinor_relations`, involutivity,
  commutation, and projective Klein-four compatibility),
- `PinKreinGrassmannFalsification` (`kreinNorm`, `kreinInversion`, F23–F24 fixed-point and
  order-defect laws), and
- `GrassmannKreinProjectorCore` (generic `[Ring R]` sandwich laws and the heterogeneous
  `(2×1) * (1×1) * (1×2)` matrix sandwich core `grassmannProjector_sandwich_core`).

These statements are ring-theoretic identities on `Block2 A` and `Aˣ`; they do not construct
smooth Grassmannians, projective quotients, or C*-algebraic positivity.
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.PinKreinGrassmannBridge

open Matrix
open InfoGeometry.Clifford.SplitAtomDoubling
open InfoGeometry.OperatorAlgebra.ChiralKreinCayleyDicksonBridge
open InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge
open InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge
open InfoGeometry.OperatorAlgebra.GrassmannFixedPointLoci

/-! ## Part 1: `PinKreinGrassmannAction` — `Pin±`, Krein Adjoint, & Complementary Projectors -/

section PinKreinGrassmannAction

variable {A : Type*} [Ring A] [StarRing A]

omit [StarRing A] in
private theorem h1x1_mul (a b : A) :
    (!![a] : Matrix (Fin 1) (Fin 1) A) * !![b] = !![a * b] := by
  ext i j; fin_cases i; fin_cases j; simp [mul_apply]

private theorem h1x1_conj (a : A) :
    (!![a] : Matrix (Fin 1) (Fin 1) A)ᴴ = !![star a] := by
  ext i j; fin_cases i; fin_cases j; simp

private theorem homCol_quad_eq_hermKernel (J : Block2 A) (z : A) :
    (homCol z)ᴴ * J * homCol z = !![hermKernel J z z] := by
  ext i j; fin_cases i; fin_cases j
  simp [homCol, hermKernel, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  noncomm_ring

private theorem grassmannProjector_chiralDiag_eq (a d z : A) (nU : Aˣ) :
    grassmannProjector (chiralDiag a d) z nU =
      !![z * (↑nU⁻¹ : A) * star z * a, z * (↑nU⁻¹ : A) * d;
         (↑nU⁻¹ : A) * star z * a, (↑nU⁻¹ : A) * d] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [grassmannProjector, homCol, chiralDiag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.vecMul_apply, Matrix.vecHead, mul_assoc]

/-- General Krein adjoint `X ↦ J⁻¹ Xᴴ J` for an arbitrary invertible block matrix `J : (Block2 A)ˣ`
(generalizing `ChiralKreinCayleyDicksonBridge.kreinAdj` from diagonal `diag(1, Ω)` to arbitrary `J`). -/
def kreinAdjUnit (J : (Block2 A)ˣ) (X : Block2 A) : Block2 A :=
  ((J⁻¹ : (Block2 A)ˣ) : Block2 A) * Xᴴ * (J : Block2 A)

omit [StarRing A] in
/-- Diagonal Krein metric unit `diag(1, Ω)` in `(Block2 A)ˣ`. -/
def kreinMetricUnit (Ω : Aˣ) : (Block2 A)ˣ where
  val := kreinMetric (Ω : A)
  inv := kreinMetricInv Ω
  val_inv := kreinMetric_mul_kreinMetricInv Ω
  inv_val := kreinMetricInv_mul_kreinMetric Ω

/-- Compatibility bridge: on `kreinMetricUnit Ω = diag(1, Ω)`, `kreinAdjUnit` coincides
definitionally with `ChiralKreinCayleyDicksonBridge.kreinAdj Ω`. -/
theorem kreinAdjUnit_kreinMetric_eq_kreinAdj (Ω : Aˣ) (X : Block2 A) :
    kreinAdjUnit (kreinMetricUnit Ω) X = kreinAdj Ω X := rfl

theorem kreinAdjUnit_eq_kreinAdj_of_eq {Ω : Aˣ} {J : (Block2 A)ˣ}
    (hJ : (J : Block2 A) = kreinMetric (Ω : A)) (X : Block2 A) :
    kreinAdjUnit J X = kreinAdj Ω X := by
  have hJ_unit : J = kreinMetricUnit Ω := Units.ext hJ
  rw [hJ_unit]
  rfl

private theorem conjTranspose_inv_of_hermitian (J : (Block2 A)ˣ)
    (hJ : (J : Block2 A)ᴴ = (J : Block2 A)) :
    ((J⁻¹ : (Block2 A)ˣ) : Block2 A)ᴴ = ((J⁻¹ : (Block2 A)ˣ) : Block2 A) := by
  have h1 : ((J⁻¹ : (Block2 A)ˣ) : Block2 A)ᴴ * (J : Block2 A) = 1 := by
    calc
      ((J⁻¹ : (Block2 A)ˣ) : Block2 A)ᴴ * (J : Block2 A)
          = ((J⁻¹ : (Block2 A)ˣ) : Block2 A)ᴴ * (J : Block2 A)ᴴ := by rw [hJ]
      _ = ((J : Block2 A) * ((J⁻¹ : (Block2 A)ˣ) : Block2 A))ᴴ := by
            rw [← Matrix.conjTranspose_mul]
      _ = 1 := by rw [Units.mul_inv, Matrix.conjTranspose_one]
  simpa [Matrix.mul_assoc] using congr_arg (· * ((J⁻¹ : (Block2 A)ˣ) : Block2 A)) h1

theorem kreinAdj_anti_involution (J : (Block2 A)ˣ)
    (hJ : (J : Block2 A)ᴴ = (J : Block2 A)) (X Y : Block2 A) :
    kreinAdjUnit J (X * Y) = kreinAdjUnit J Y * kreinAdjUnit J X ∧
    kreinAdjUnit J (kreinAdjUnit J X) = X ∧
    kreinAdjUnit J 1 = 1 := by
  have hJinv : ((J⁻¹ : (Block2 A)ˣ) : Block2 A)ᴴ = ((J⁻¹ : (Block2 A)ˣ) : Block2 A) :=
    conjTranspose_inv_of_hermitian J hJ
  refine ⟨?_, ?_, ?_⟩
  · unfold kreinAdjUnit
    calc
      ((J⁻¹ : (Block2 A)ˣ) : Block2 A) * (X * Y)ᴴ * (J : Block2 A)
          = ((J⁻¹ : (Block2 A)ˣ) : Block2 A) * Yᴴ *
              ((J : Block2 A) * ((J⁻¹ : (Block2 A)ˣ) : Block2 A)) * Xᴴ * (J : Block2 A) := by
                rw [Matrix.conjTranspose_mul, Units.mul_inv]; simp [Matrix.mul_assoc]
      _ = (((J⁻¹ : (Block2 A)ˣ) : Block2 A) * Yᴴ * (J : Block2 A)) *
            (((J⁻¹ : (Block2 A)ˣ) : Block2 A) * Xᴴ * (J : Block2 A)) := by
              simp [Matrix.mul_assoc]
  · unfold kreinAdjUnit
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hJ, hJinv,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((J⁻¹ : (Block2 A)ˣ) : Block2 A) (J : Block2 A), Units.inv_mul,
      Matrix.one_mul, Matrix.mul_one]
  · unfold kreinAdjUnit
    rw [Matrix.conjTranspose_one, Matrix.mul_one, Units.inv_mul]

theorem grassmannProjector_neg_metric (J : Block2 A) (z : A) (nU : Aˣ) :
    grassmannProjector (-J) z (negUnit nU) = grassmannProjector J z nU := by
  have h1 : (!![-(↑nU⁻¹ : A)] : Matrix (Fin 1) (Fin 1) A) = - !![(↑nU⁻¹ : A)] := by
    ext i j; fin_cases i; fin_cases j; simp
  unfold grassmannProjector
  change homCol z * !![-(↑nU⁻¹ : A)] * (homCol z)ᴴ * (-J) = _
  rw [h1]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]

theorem kreinAdj_fixes_grassmannProjector (J : (Block2 A)ˣ)
    (hJ : (J : Block2 A)ᴴ = (J : Block2 A))
    (z : A) (nU : Aˣ) (hnU : (nU : A) = hermKernel (J : Block2 A) z z) :
    kreinAdjUnit J (grassmannProjector (J : Block2 A) z nU) =
      grassmannProjector (J : Block2 A) z nU ∧
    (grassmannProjector (J : Block2 A) z nU)ᴴ =
      (J : Block2 A) * grassmannProjector (J : Block2 A) z nU *
        ((J⁻¹ : (Block2 A)ˣ) : Block2 A) := by
  have hsa := (grassmannProjector_idem_krein_equivariant hJ z nU hnU).2.1
  constructor
  · unfold kreinAdjUnit
    have h := congr_arg (((J⁻¹ : (Block2 A)ˣ) : Block2 A) * ·) hsa
    simpa [Matrix.mul_assoc] using h
  · have h := congr_arg (· * ((J⁻¹ : (Block2 A)ˣ) : Block2 A)) hsa
    simpa [Matrix.mul_assoc] using h

theorem star_grassmannProjector_kreinOmega (Ω : Aˣ) (hΩ : IsSelfAdjoint (Ω : A))
    (z : A) (nU : Aˣ) (hnU : (nU : A) = hermKernel (chiralDiag 1 (-(Ω : A))) z z) :
    let KΩ : Block2 A := chiralDiag 1 (-(Ω : A))
    let KΩinv : Block2 A := chiralDiag 1 (-(↑Ω⁻¹ : A))
    let nDual : Aˣ := Ω⁻¹ * nU * Ω⁻¹
    ((nDual : A) = hermKernel KΩinv (-(z * (↑Ω⁻¹ : A))) (-(z * (↑Ω⁻¹ : A)))) ∧
    (grassmannProjector KΩ z nU)ᴴ = grassmannProjector KΩinv (-(z * (↑Ω⁻¹ : A))) nDual := by
  intro KΩ KΩinv nDual
  have hΩinv_sa : star (↑Ω⁻¹ : A) = (↑Ω⁻¹ : A) := star_inv_of_selfAdjoint hΩ
  have hKΩ_h : KΩᴴ = KΩ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [KΩ, chiralDiag, hΩ.star_eq]
  have hKΩ_mul : KΩ * KΩinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [KΩ, KΩinv, chiralDiag, mul_apply, Fin.sum_univ_two]
  have hcol : KΩ * homCol z = homCol (-(z * (↑Ω⁻¹ : A))) * !![-(Ω : A)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [KΩ, chiralDiag, homCol, mul_apply, Fin.sum_univ_two, mul_assoc]
  have hnU_sa : IsSelfAdjoint (nU : A) := hnU.symm ▸ hermKernel_diag_selfAdjoint hKΩ_h z
  have hnU_inv_sa : star (↑nU⁻¹ : A) = (↑nU⁻¹ : A) := star_inv_of_selfAdjoint hnU_sa
  have h1nU : (!![(↑nU⁻¹ : A)] : Matrix (Fin 1) (Fin 1) A)ᴴ = !![(↑nU⁻¹ : A)] := by
    rw [h1x1_conj, hnU_inv_sa]
  have h1Ω : (!![-(Ω : A)] : Matrix (Fin 1) (Fin 1) A)ᴴ = !![-(Ω : A)] := by
    rw [h1x1_conj, star_neg, hΩ.star_eq]
  have hnorm : (nDual : A) = hermKernel KΩinv (-(z * (↑Ω⁻¹ : A))) (-(z * (↑Ω⁻¹ : A))) := by
    have hKΩ_z : hermKernel KΩ z z = star z * z - (Ω : A) := by
      simp [hermKernel, KΩ, chiralDiag, sub_eq_add_neg]
    have hKΩinv_z : hermKernel KΩinv (-(z * (↑Ω⁻¹ : A))) (-(z * (↑Ω⁻¹ : A))) =
        (↑Ω⁻¹ : A) * star z * z * (↑Ω⁻¹ : A) - (↑Ω⁻¹ : A) := by
      simp [hermKernel, KΩinv, chiralDiag, star_neg, star_mul, hΩinv_sa, mul_assoc, sub_eq_add_neg]
    rw [hKΩinv_z]
    change (↑Ω⁻¹ : A) * (nU : A) * (↑Ω⁻¹ : A) = _
    rw [hnU, hKΩ_z]
    calc
      (↑Ω⁻¹ : A) * (star z * z - (Ω : A)) * (↑Ω⁻¹ : A)
          = (↑Ω⁻¹ : A) * star z * z * (↑Ω⁻¹ : A) - ((↑Ω⁻¹ : A) * (Ω : A)) * (↑Ω⁻¹ : A) := by
              noncomm_ring
      _ = (↑Ω⁻¹ : A) * star z * z * (↑Ω⁻¹ : A) - (↑Ω⁻¹ : A) := by rw [Units.inv_mul, one_mul]
  have hnDual_inv : (↑nDual⁻¹ : A) = (-(Ω : A)) * (↑nU⁻¹ : A) * (-(Ω : A)) := by
    simp [nDual, _root_.mul_inv_rev, Units.val_mul, mul_assoc]
  refine ⟨hnorm, ?_⟩
  unfold grassmannProjector
  calc
    (homCol z * !![(↑nU⁻¹ : A)] * (homCol z)ᴴ * KΩ)ᴴ
        = KΩ * homCol z * !![(↑nU⁻¹ : A)] * (homCol z)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hKΩ_h, h1nU,
              Matrix.mul_assoc]
    _ = KΩ * homCol z * !![(↑nU⁻¹ : A)] * (homCol z)ᴴ * (KΩᴴ * KΩinv) := by
          rw [hKΩ_h, hKΩ_mul, Matrix.mul_one]
    _ = (KΩ * homCol z) * !![(↑nU⁻¹ : A)] * (KΩ * homCol z)ᴴ * KΩinv := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (homCol (-(z * (↑Ω⁻¹ : A))) * !![-(Ω : A)]) * !![(↑nU⁻¹ : A)] *
          (homCol (-(z * (↑Ω⁻¹ : A))) * !![-(Ω : A)])ᴴ * KΩinv := by rw [hcol]
    _ = homCol (-(z * (↑Ω⁻¹ : A))) * (!![-(Ω : A)] * !![(↑nU⁻¹ : A)] * !![-(Ω : A)]ᴴ) *
          (homCol (-(z * (↑Ω⁻¹ : A))))ᴴ * KΩinv := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = homCol (-(z * (↑Ω⁻¹ : A))) * !![(↑nDual⁻¹ : A)] *
          (homCol (-(z * (↑Ω⁻¹ : A))))ᴴ * KΩinv := by
          rw [h1Ω, h1x1_mul, h1x1_mul, hnDual_inv]

theorem pinPlus_action_grassmannProjector (J : Block2 A) (z : A) (nU : Aˣ) :
    hermKernel (gradeEps * J * gradeEps) (-z) (-z) = hermKernel J z z ∧
    gradeEps * grassmannProjector J z nU * gradeEps =
      grassmannProjector (gradeEps * J * gradeEps) (-z) nU := by
  have heps_h : (gradeEps : Block2 A)ᴴ = gradeEps := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gradeEps, twisted]
  have heps_sq : (gradeEps : Block2 A) * gradeEps = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gradeEps, twisted, mul_apply, Fin.sum_univ_two]
  have heps_col : ((gradeEps : Block2 A) * homCol z : Matrix (Fin 2) (Fin 1) A) =
      homCol (-z) * !![(-1 : A)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gradeEps, twisted, homCol, mul_apply, Fin.sum_univ_two]
  have heps_col_h : ((homCol z)ᴴ * (gradeEps : Block2 A) : Matrix (Fin 1) (Fin 2) A) *
      (gradeEps : Block2 A) = (homCol z)ᴴ := by
    rw [Matrix.mul_assoc, heps_sq, Matrix.mul_one]
  have heps_mul_left1 : ∀ (M : Matrix (Fin 2) (Fin 1) A),
      (gradeEps : Block2 A) * ((gradeEps : Block2 A) * M) = M := by
    intro M; rw [← Matrix.mul_assoc, heps_sq, Matrix.one_mul]
  have h1neg : (!![(-1 : A)] : Matrix (Fin 1) (Fin 1) A)ᴴ = !![(-1 : A)] := by
    rw [h1x1_conj, star_neg, star_one]
  have hnorm : hermKernel (gradeEps * J * gradeEps) (-z) (-z) = hermKernel J z z := by
    have hmat : !![hermKernel (gradeEps * J * gradeEps) (-z) (-z)] = !![hermKernel J z z] := by
      have hcol' : homCol (-z) =
          ((gradeEps : Block2 A) * homCol z : Matrix (Fin 2) (Fin 1) A) * !![(-1 : A)] := by
        rw [heps_col, Matrix.mul_assoc, h1x1_mul]
        have h1 : (!![(-1 : A) * (-1 : A)] : Matrix (Fin 1) (Fin 1) A) = 1 := by
          ext i j; fin_cases i; fin_cases j; simp
        rw [h1, Matrix.mul_one]
      calc
        !![hermKernel (gradeEps * J * gradeEps) (-z) (-z)]
            = (homCol (-z))ᴴ * (gradeEps * J * gradeEps) * homCol (-z) :=
                (homCol_quad_eq_hermKernel _ _).symm
        _ = !![(-1 : A)]ᴴ *
              (((homCol z)ᴴ * (gradeEps : Block2 A) * (gradeEps : Block2 A)) * J *
                ((gradeEps : Block2 A) * ((gradeEps : Block2 A) * (homCol z * !![(-1 : A)])))) := by
                rw [hcol', Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
                simp only [heps_h, Matrix.mul_assoc]
        _ = !![(-1 : A)] * ((homCol z)ᴴ * J * (homCol z * !![(-1 : A)])) := by
                rw [h1neg, heps_col_h, heps_mul_left1]
        _ = !![(-1 : A)] * ((homCol z)ᴴ * J * homCol z) * !![(-1 : A)] := by
                simp only [Matrix.mul_assoc]
        _ = !![hermKernel J z z] := by
                rw [homCol_quad_eq_hermKernel, h1x1_mul, h1x1_mul]; simp
    simpa using congr_fun (congr_fun hmat 0) 0
  have hRight : (homCol z)ᴴ * J * (gradeEps : Block2 A) =
      ((gradeEps : Block2 A) * homCol z : Matrix (Fin 2) (Fin 1) A)ᴴ *
        ((gradeEps : Block2 A) * J * gradeEps) := by
    simp only [Matrix.conjTranspose_mul, heps_h, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (gradeEps : Block2 A) gradeEps, heps_sq, Matrix.one_mul]
  refine ⟨hnorm, ?_⟩
  unfold grassmannProjector
  calc
    (gradeEps : Block2 A) * (homCol z * !![(↑nU⁻¹ : A)] * (homCol z)ᴴ * J) * gradeEps
        = ((gradeEps : Block2 A) * homCol z : Matrix (Fin 2) (Fin 1) A) * !![(↑nU⁻¹ : A)] *
            ((homCol z)ᴴ * J * (gradeEps : Block2 A)) := by
            simp [Matrix.mul_assoc]
    _ = ((gradeEps : Block2 A) * homCol z : Matrix (Fin 2) (Fin 1) A) * !![(↑nU⁻¹ : A)] *
          (((gradeEps : Block2 A) * homCol z : Matrix (Fin 2) (Fin 1) A)ᴴ *
            ((gradeEps : Block2 A) * J * gradeEps)) := by rw [hRight]
    _ = (homCol (-z) * !![(-1 : A)]) * !![(↑nU⁻¹ : A)] *
          ((homCol (-z) * !![(-1 : A)])ᴴ * (gradeEps * J * gradeEps)) := by rw [heps_col]
    _ = homCol (-z) * (!![(-1 : A)] * !![(↑nU⁻¹ : A)] * !![(-1 : A)]ᴴ) *
          (homCol (-z))ᴴ * (gradeEps * J * gradeEps) := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = homCol (-z) * !![(↑nU⁻¹ : A)] * (homCol (-z))ᴴ * (gradeEps * J * gradeEps) := by
            rw [h1neg, h1x1_mul, h1x1_mul]; simp

theorem pinPlus_and_star_coincide_on_canonical_krein (z : A) (nU : Aˣ)
    (hnU : (nU : A) = hermKernel gradeEps z z) :
    gradeEps * grassmannProjector gradeEps z nU * gradeEps =
      grassmannProjector gradeEps (-z) nU ∧
    (grassmannProjector gradeEps z nU)ᴴ = grassmannProjector gradeEps (-z) nU := by
  have heps_diag : gradeEps * (gradeEps : Block2 A) * gradeEps = gradeEps := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gradeEps, twisted, mul_apply, Fin.sum_univ_two]
  have hpin := (pinPlus_action_grassmannProjector (gradeEps : Block2 A) z nU).2
  rw [heps_diag] at hpin
  have heps_h : (gradeEps : Block2 A)ᴴ = gradeEps := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gradeEps, twisted]
  have heps_sq : (gradeEps : Block2 A) * gradeEps = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gradeEps, twisted, mul_apply, Fin.sum_univ_two]
  have hsa := (grassmannProjector_idem_krein_equivariant heps_h z nU hnU).2.1
  have hstar : (grassmannProjector gradeEps z nU)ᴴ =
      gradeEps * grassmannProjector gradeEps z nU * gradeEps := by
    have h := congr_arg (· * (gradeEps : Block2 A)) hsa
    rw [Matrix.mul_assoc, heps_sq, Matrix.mul_one] at h
    simpa [Matrix.mul_assoc] using h
  exact ⟨hpin, hstar.trans hpin⟩

theorem pinMinus_action_grassmannProjector (J : Block2 A) (z nU : Aˣ)
    (hnU : (nU : A) = hermKernel J (z : A) (z : A)) :
    let J_K : Block2 A := bivectorKᴴ * J * bivectorK
    let nU_K : Aˣ := (starUnit z)⁻¹ * nU * z⁻¹
    ((nU_K : A) = hermKernel J_K (-(↑z⁻¹ : A)) (-(↑z⁻¹ : A))) ∧
    bivectorK * grassmannProjector J (z : A) nU * (-bivectorK) =
      grassmannProjector J_K (-(↑z⁻¹ : A)) nU_K := by
  intro J_K nU_K
  have hK_h : (bivectorK : Block2 A)ᴴ = -bivectorK := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bivectorK, negative]
  have hK_sq : (bivectorK : Block2 A) * bivectorK = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [bivectorK, negative, mul_apply, Fin.sum_univ_two]
  have hKh_sq : (bivectorK : Block2 A)ᴴ * bivectorKᴴ = -1 := by
    rw [hK_h, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hK_sq]
  have hcol : (bivectorK : Block2 A) * homCol (z : A) = homCol (-(↑z⁻¹ : A)) * !![-(z : A)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [bivectorK, negative, homCol, mul_apply, Fin.sum_univ_two]
  have hcol' : homCol (-(↑z⁻¹ : A)) =
      ((bivectorK : Block2 A) * homCol (z : A)) * !![-(↑z⁻¹ : A)] := by
    rw [hcol, Matrix.mul_assoc, h1x1_mul]
    have h1 : (!![-(z : A) * -(↑z⁻¹ : A)] : Matrix (Fin 1) (Fin 1) A) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [h1, Matrix.mul_one]
  have hK_col : (bivectorK : Block2 A) * ((bivectorK : Block2 A) * homCol (z : A)) =
      -homCol (z : A) := by
    rw [← Matrix.mul_assoc, hK_sq, Matrix.neg_mul, Matrix.one_mul]
  have hKh_col : ((homCol (z : A))ᴴ * (bivectorK : Block2 A)ᴴ) *
      (bivectorK : Block2 A)ᴴ = -(homCol (z : A))ᴴ := by
    rw [Matrix.mul_assoc, hKh_sq, Matrix.mul_neg, Matrix.mul_one]
  have hnorm : (nU_K : A) = hermKernel J_K (-(↑z⁻¹ : A)) (-(↑z⁻¹ : A)) := by
    have hmat : !![hermKernel J_K (-(↑z⁻¹ : A)) (-(↑z⁻¹ : A))] = !![(nU_K : A)] := by
      calc
        !![hermKernel J_K (-(↑z⁻¹ : A)) (-(↑z⁻¹ : A))]
            = (homCol (-(↑z⁻¹ : A)))ᴴ * (bivectorKᴴ * J * bivectorK) * homCol (-(↑z⁻¹ : A)) :=
                (homCol_quad_eq_hermKernel _ _).symm
        _ = !![-(↑z⁻¹ : A)]ᴴ *
              ((((homCol (z : A))ᴴ * (bivectorK : Block2 A)ᴴ) * (bivectorK : Block2 A)ᴴ) * J *
                ((bivectorK : Block2 A) * ((bivectorK : Block2 A) * homCol (z : A)))) *
              !![-(↑z⁻¹ : A)] := by
                rw [hcol']; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = !![-(↑z⁻¹ : A)]ᴴ * ((homCol (z : A))ᴴ * J * homCol (z : A)) * !![-(↑z⁻¹ : A)] := by
                rw [hKh_col, hK_col]
                simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = !![-star (↑z⁻¹ : A)] * !![(nU : A)] * !![-(↑z⁻¹ : A)] := by
                rw [homCol_quad_eq_hermKernel, ← hnU, h1x1_conj, star_neg]
        _ = !![(nU_K : A)] := by
                rw [h1x1_mul, h1x1_mul]
                have hval : (nU_K : A) = star (↑z⁻¹ : A) * (nU : A) * (↑z⁻¹ : A) := rfl
                rw [hval]; simp [neg_mul, mul_neg]
    simpa using (congr_fun (congr_fun hmat 0) 0).symm
  have hRight : (homCol (z : A))ᴴ * J * (-(bivectorK : Block2 A)) =
      ((bivectorK : Block2 A) * homCol (z : A))ᴴ * J_K := by
    dsimp only [J_K]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (bivectorK : Block2 A)ᴴ bivectorKᴴ, hKh_sq]
    simp
  have hnU_K_inv : (↑nU_K⁻¹ : A) = (-(z : A)) * (↑nU⁻¹ : A) * (-(star (z : A))) := by
    have hsz : (starUnit z : A) = star (z : A) := rfl
    simp [nU_K, _root_.mul_inv_rev, Units.val_mul, mul_assoc, hsz]
  refine ⟨hnorm, ?_⟩
  unfold grassmannProjector
  calc
    (bivectorK : Block2 A) * (homCol (z : A) * !![(↑nU⁻¹ : A)] * (homCol (z : A))ᴴ * J) *
        (-(bivectorK : Block2 A))
        = ((bivectorK : Block2 A) * homCol (z : A)) * !![(↑nU⁻¹ : A)] *
            ((homCol (z : A))ᴴ * J * (-(bivectorK : Block2 A))) := by simp [Matrix.mul_assoc]
    _ = ((bivectorK : Block2 A) * homCol (z : A)) * !![(↑nU⁻¹ : A)] *
          (((bivectorK : Block2 A) * homCol (z : A))ᴴ * J_K) := by rw [hRight]
    _ = (homCol (-(↑z⁻¹ : A)) * !![-(z : A)]) * !![(↑nU⁻¹ : A)] *
          ((homCol (-(↑z⁻¹ : A)) * !![-(z : A)])ᴴ * J_K) := by rw [hcol]
    _ = homCol (-(↑z⁻¹ : A)) * (!![-(z : A)] * !![(↑nU⁻¹ : A)] * !![-(z : A)]ᴴ) *
          (homCol (-(↑z⁻¹ : A)))ᴴ * J_K := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = homCol (-(↑z⁻¹ : A)) * !![(↑nU_K⁻¹ : A)] * (homCol (-(↑z⁻¹ : A)))ᴴ * J_K := by
            rw [h1x1_conj, star_neg, h1x1_mul, h1x1_mul, hnU_K_inv]

theorem pinMinus_on_canonical_krein (z nU : Aˣ)
    (hnU : (nU : A) = hermKernel gradeEps (z : A) (z : A)) :
    let nNeg : Aˣ := negUnit ((starUnit z)⁻¹ * nU * z⁻¹)
    ((nNeg : A) = hermKernel gradeEps (-(↑z⁻¹ : A)) (-(↑z⁻¹ : A))) ∧
    bivectorK * grassmannProjector gradeEps (z : A) nU * (-bivectorK) =
      grassmannProjector gradeEps (-(↑z⁻¹ : A)) nNeg := by
  intro nNeg
  have hKε : (bivectorK : Block2 A)ᴴ * gradeEps * bivectorK = -gradeEps := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [bivectorK, negative, gradeEps, twisted, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hpin := pinMinus_action_grassmannProjector (gradeEps : Block2 A) z nU hnU
  rw [hKε] at hpin
  have hnorm_neg : hermKernel (-gradeEps) (-(↑z⁻¹ : A)) (-(↑z⁻¹ : A)) =
      -(hermKernel gradeEps (-(↑z⁻¹ : A)) (-(↑z⁻¹ : A))) := by
    simp [hermKernel, gradeEps, twisted]
    abel
  have hnorm : (nNeg : A) = hermKernel gradeEps (-(↑z⁻¹ : A)) (-(↑z⁻¹ : A)) := by
    have h1 := congr_arg Neg.neg hpin.1
    rw [hnorm_neg, neg_neg] at h1
    exact h1
  have hproj : bivectorK * grassmannProjector gradeEps (z : A) nU * (-bivectorK) =
      grassmannProjector gradeEps (-(↑z⁻¹ : A)) nNeg := by
    rw [hpin.2]
    have hnn : negUnit (negUnit ((starUnit z)⁻¹ * nU * z⁻¹)) = (starUnit z)⁻¹ * nU * z⁻¹ := by
      apply Units.ext; change -(-(((starUnit z)⁻¹ * nU * z⁻¹ : Aˣ) : A)) = _; rw [neg_neg]
    have hneg2 := grassmannProjector_neg_metric (gradeEps : Block2 A) (-(↑z⁻¹ : A)) nNeg
    rw [show negUnit nNeg = (starUnit z)⁻¹ * nU * z⁻¹ from hnn] at hneg2
    exact hneg2
  exact ⟨hnorm, hproj⟩

theorem pin_spinor_anticomm_vs_projective_klein4 (z nU : Aˣ)
    (hnU : (nU : A) = hermKernel gradeEps (z : A) (z : A)) :
    let nNeg : Aˣ := negUnit ((starUnit z)⁻¹ * nU * z⁻¹)
    ((gradeEps : Block2 A) * gradeEps = 1 ∧
      (bivectorK : Block2 A) * bivectorK = -1 ∧
      (gradeEps : Block2 A) * bivectorK = sheetSwap ∧
      (bivectorK : Block2 A) * gradeEps = -sheetSwap) ∧
    (∀ X : Block2 A,
      gradeEps * (bivectorK * X * (-bivectorK)) * gradeEps =
        bivectorK * (gradeEps * X * gradeEps) * (-bivectorK) ∧
      gradeEps * (bivectorK * X * (-bivectorK)) * gradeEps =
        sheetSwap * X * sheetSwap) ∧
    (sheetSwap * grassmannProjector gradeEps (z : A) nU * sheetSwap =
      grassmannProjector gradeEps (↑z⁻¹ : A) nNeg) := by
  intro nNeg
  have hspin : (gradeEps : Block2 A) * gradeEps = 1 ∧
      (bivectorK : Block2 A) * bivectorK = -1 ∧
      (gradeEps : Block2 A) * bivectorK = sheetSwap ∧
      (bivectorK : Block2 A) * gradeEps = -sheetSwap := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [gradeEps, twisted, bivectorK, negative, sheetSwap, mul_apply, Fin.sum_univ_two])
  have hproj : ∀ X : Block2 A,
      gradeEps * (bivectorK * X * (-bivectorK)) * gradeEps =
        bivectorK * (gradeEps * X * gradeEps) * (-bivectorK) ∧
      gradeEps * (bivectorK * X * (-bivectorK)) * gradeEps =
        sheetSwap * X * sheetSwap := by
    intro X
    have hL : gradeEps * (bivectorK * X * (-bivectorK)) * gradeEps =
        sheetSwap * X * sheetSwap := by
      calc
        gradeEps * (bivectorK * X * (-bivectorK)) * gradeEps
            = (gradeEps * bivectorK) * X * (-(bivectorK * gradeEps)) := by
                simp only [mul_neg, neg_mul, Matrix.mul_assoc]
        _ = sheetSwap * X * sheetSwap := by rw [hspin.2.2.1, hspin.2.2.2, neg_neg]
    have hR : bivectorK * (gradeEps * X * gradeEps) * (-bivectorK) =
        sheetSwap * X * sheetSwap := by
      calc
        bivectorK * (gradeEps * X * gradeEps) * (-bivectorK)
            = (bivectorK * gradeEps) * X * (-(gradeEps * bivectorK)) := by
                simp only [mul_neg, Matrix.mul_assoc]
        _ = sheetSwap * X * sheetSwap := by
              rw [hspin.2.2.1, hspin.2.2.2]
              simp only [mul_neg, neg_mul, neg_neg]
    exact ⟨hL.trans hR.symm, hL⟩
  have hS_proj : sheetSwap * grassmannProjector gradeEps (z : A) nU * sheetSwap =
      grassmannProjector gradeEps (↑z⁻¹ : A) nNeg := by
    rw [← (hproj _).2]
    have hK := pinMinus_on_canonical_krein z nU hnU
    rw [hK.2]
    have hE := (pinPlus_and_star_coincide_on_canonical_krein (-(↑z⁻¹ : A)) nNeg hK.1).1
    simpa [neg_neg] using hE
  exact ⟨hspin, hproj, hS_proj⟩

theorem grassmannProjector_krein_complement (z u : Aˣ)
    (hu : (u : A) = star (z : A) * (z : A) - 1) :
    ∃ (nComp : Aˣ),
      (nComp : A) = hermKernel gradeEps (↑(starUnit z)⁻¹ : A) (↑(starUnit z)⁻¹ : A) ∧
      grassmannProjector gradeEps (z : A) u +
        grassmannProjector gradeEps (↑(starUnit z)⁻¹ : A) nComp = 1 ∧
      grassmannProjector gradeEps (z : A) u *
        grassmannProjector gradeEps (↑(starUnit z)⁻¹ : A) nComp = 0 ∧
      (grassmannProjector gradeEps (z : A) u)ᴴ +
        grassmannProjector gradeEps (-(↑(starUnit z)⁻¹ : A)) nComp = 1 := by
  let v : A := (z : A) * (↑u⁻¹ : A) * star (z : A) - 1
  have hv_right : ((z : A) * star (z : A) - 1) * v = 1 := by
    dsimp only [v]
    calc
      ((z : A) * star (z : A) - 1) * ((z : A) * (↑u⁻¹ : A) * star (z : A) - 1)
          = (z : A) * (star (z : A) * (z : A) - 1) * (↑u⁻¹ : A) * star (z : A) -
              (z : A) * star (z : A) + 1 := by noncomm_ring
      _ = (z : A) * ((u : A) * (↑u⁻¹ : A)) * star (z : A) - (z : A) * star (z : A) + 1 := by
            rw [← hu]; noncomm_ring
      _ = 1 := by rw [Units.mul_inv]; noncomm_ring
  have hv_left : v * ((z : A) * star (z : A) - 1) = 1 := by
    dsimp only [v]
    calc
      ((z : A) * (↑u⁻¹ : A) * star (z : A) - 1) * ((z : A) * star (z : A) - 1)
          = (z : A) * (↑u⁻¹ : A) * (star (z : A) * (z : A) - 1) * star (z : A) -
              (z : A) * star (z : A) + 1 := by noncomm_ring
      _ = (z : A) * ((↑u⁻¹ : A) * (u : A)) * star (z : A) - (z : A) * star (z : A) + 1 := by
            rw [← hu]; noncomm_ring
      _ = 1 := by rw [Units.inv_mul]; noncomm_ring
  let wU : Aˣ := ⟨(z : A) * star (z : A) - 1, v, hv_right, hv_left⟩
  let nComp : Aˣ := negUnit (z⁻¹ * wU * (starUnit z)⁻¹)
  have hsz_val : (starUnit z : A) = star (z : A) := rfl
  have hsz_inv : (↑(starUnit z)⁻¹ : A) = star (↑z⁻¹ : A) := rfl
  have hwU_inv : (↑wU⁻¹ : A) = v := rfl
  have hneg_val : (nComp : A) = -((↑z⁻¹ : A) * ((z : A) * star (z : A) - 1) * star (↑z⁻¹ : A)) := rfl
  have hneg_inv : (↑nComp⁻¹ : A) = -(star (z : A) * v * (z : A)) := by
    change -(((z⁻¹ * wU * (starUnit z)⁻¹)⁻¹ : Aˣ) : A) = _
    simp [_root_.mul_inv_rev, Units.val_mul, mul_assoc, hsz_val, hwU_inv]
  have hstar_mul_inv : star (z : A) * star (↑z⁻¹ : A) = 1 := by
    rw [← star_mul, Units.inv_mul, star_one]
  have hstar_inv_mul : star (↑z⁻¹ : A) * star (z : A) = 1 := by
    rw [← star_mul, Units.mul_inv, star_one]
  have hnComp : (nComp : A) = hermKernel gradeEps (↑(starUnit z)⁻¹ : A) (↑(starUnit z)⁻¹ : A) := by
    rw [hneg_val]
    have hK : hermKernel gradeEps (↑(starUnit z)⁻¹ : A) (↑(starUnit z)⁻¹ : A) =
        (↑z⁻¹ : A) * star (↑z⁻¹ : A) - 1 := by
      simp [hermKernel, gradeEps, twisted, hsz_inv, sub_eq_add_neg]
    rw [hK]
    calc
      -((↑z⁻¹ : A) * ((z : A) * star (z : A) - 1) * star (↑z⁻¹ : A))
          = (↑z⁻¹ : A) * star (↑z⁻¹ : A) -
              ((↑z⁻¹ : A) * (z : A)) * (star (z : A) * star (↑z⁻¹ : A)) := by noncomm_ring
      _ = (↑z⁻¹ : A) * star (↑z⁻¹ : A) - 1 := by rw [Units.inv_mul, hstar_mul_inv, one_mul]
  have hvz : v * (z : A) = (z : A) * (↑u⁻¹ : A) := by
    dsimp only [v]
    have hzz : star (z : A) * (z : A) = (u : A) + 1 := eq_add_of_sub_eq hu.symm
    calc
      ((z : A) * (↑u⁻¹ : A) * star (z : A) - 1) * (z : A)
          = (z : A) * (↑u⁻¹ : A) * (star (z : A) * (z : A)) - (z : A) := by noncomm_ring
      _ = (z : A) * ((↑u⁻¹ : A) * (u : A)) + (z : A) * (↑u⁻¹ : A) - (z : A) := by
            rw [hzz]; noncomm_ring
      _ = (z : A) * (↑u⁻¹ : A) := by rw [Units.inv_mul]; noncomm_ring
  have hszv : star (z : A) * v = (↑u⁻¹ : A) * star (z : A) := by
    dsimp only [v]
    have hzz : star (z : A) * (z : A) = (u : A) + 1 := eq_add_of_sub_eq hu.symm
    calc
      star (z : A) * ((z : A) * (↑u⁻¹ : A) * star (z : A) - 1)
          = (star (z : A) * (z : A)) * (↑u⁻¹ : A) * star (z : A) - star (z : A) := by noncomm_ring
      _ = ((u : A) * (↑u⁻¹ : A)) * star (z : A) + (↑u⁻¹ : A) * star (z : A) - star (z : A) := by
            rw [hzz]; noncomm_ring
      _ = (↑u⁻¹ : A) * star (z : A) := by rw [Units.mul_inv]; noncomm_ring
  have hεdiag : (gradeEps : Block2 A) = chiralDiag (1 : A) (-1 : A) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gradeEps, twisted, chiralDiag]
  have hsum : grassmannProjector gradeEps (z : A) u +
      grassmannProjector gradeEps (↑(starUnit z)⁻¹ : A) nComp = 1 := by
    rw [hεdiag, grassmannProjector_chiralDiag_eq, grassmannProjector_chiralDiag_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hsz_inv, hneg_inv, star_star]
    · have hterm : star (↑z⁻¹ : A) * (star (z : A) * v * (z : A)) * (↑z⁻¹ : A) = v := by
        calc
          star (↑z⁻¹ : A) * (star (z : A) * v * (z : A)) * (↑z⁻¹ : A)
              = (star (↑z⁻¹ : A) * star (z : A)) * v * ((z : A) * (↑z⁻¹ : A)) := by noncomm_ring
          _ = v := by rw [hstar_inv_mul, Units.mul_inv]; simp
      rw [hterm]; dsimp only [v]; noncomm_ring
    · have hterm : star (↑z⁻¹ : A) * (star (z : A) * v * (z : A)) = v * (z : A) := by
        rw [← mul_assoc, ← mul_assoc, hstar_inv_mul, one_mul]
      rw [hterm, hvz]; abel
    · rw [hszv]; abel
    · rw [mul_assoc (star (z : A)) v (z : A), hvz]
      calc
        -(↑u⁻¹ : A) + star (z : A) * ((z : A) * (↑u⁻¹ : A))
            = (star (z : A) * (z : A) - 1) * (↑u⁻¹ : A) := by noncomm_ring
        _ = 1 := by rw [← hu, Units.mul_inv]
  have hidem : grassmannProjector gradeEps (z : A) u *
      grassmannProjector gradeEps (z : A) u = grassmannProjector gradeEps (z : A) u := by
    have hnorm_u : (u : A) = hermKernel gradeEps (z : A) (z : A) := by
      simpa [hermKernel, gradeEps, twisted, sub_eq_add_neg] using hu
    have heps_h : (gradeEps : Block2 A)ᴴ = gradeEps := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [gradeEps, twisted]
    exact (grassmannProjector_idem_krein_equivariant heps_h (z : A) u hnorm_u).1
  have horth : grassmannProjector gradeEps (z : A) u *
      grassmannProjector gradeEps (↑(starUnit z)⁻¹ : A) nComp = 0 := by
    have h := congr_arg (grassmannProjector gradeEps (z : A) u * ·) hsum
    rw [Matrix.mul_add, hidem, Matrix.mul_one] at h
    simpa using h
  have hstar_sum : (grassmannProjector gradeEps (z : A) u)ᴴ +
      grassmannProjector gradeEps (-(↑(starUnit z)⁻¹ : A)) nComp = 1 := by
    have hnorm_u : (u : A) = hermKernel gradeEps (z : A) (z : A) := by
      simpa [hermKernel, gradeEps, twisted, sub_eq_add_neg] using hu
    have h1 := pinPlus_and_star_coincide_on_canonical_krein (z : A) u hnorm_u
    have h2 := pinPlus_and_star_coincide_on_canonical_krein (↑(starUnit z)⁻¹ : A) nComp hnComp
    have heps_sq : (gradeEps : Block2 A) * gradeEps = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [gradeEps, twisted, mul_apply, Fin.sum_univ_two]
    have hconj := congr_arg (fun X => gradeEps * X * gradeEps) hsum
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, heps_sq, h1.1, h2.1, ← h1.2] at hconj
    exact hconj
  exact ⟨nComp, hnComp, hsum, horth, hstar_sum⟩

end PinKreinGrassmannAction

/-! ## Part 2: `PinKreinGrassmannUnified` (F23–F25) — General `Ω` & Weighted `Pin⁻` -/

section PinKreinGrassmannUnified

variable {A : Type*} [Ring A] [StarRing A]

/-- **F23 Bridge**: fixed points of `z ↦ (z*)⁻¹ Ω` are precisely the zero locus `z* z - Ω = 0`,
delegating directly to `GrassmannFixedPointLoci.kreinOmega_complement_fixed_iff_norm_zero`. -/
theorem complement_fixed_point_iff_norm_zero (Ω : A) (z : Aˣ) :
    (↑(starUnit z)⁻¹ : A) * Ω = (z : A) ↔ star (z : A) * (z : A) - Ω = 0 :=
  kreinOmega_complement_fixed_iff_norm_zero Ω z

theorem complement_no_fixed_of_norm_isUnit [Nontrivial A] (Ω : A) (z : Aˣ)
    (hnorm : IsUnit (star (z : A) * (z : A) - Ω)) :
    (↑(starUnit z)⁻¹ : A) * Ω ≠ (z : A) :=
  kreinOmega_complement_no_fixed_of_norm_isUnit Ω z hnorm

theorem pinMinus_swaps_zero_and_infinity (Ω : Aˣ) :
    let KΩ : Block2 A := chiralDiag 1 (-(Ω : A))
    grassmannProjector KΩ 0 (negUnit Ω) = !![(0 : A), 0; 0, 1] ∧
    bivectorK * grassmannProjector KΩ 0 (negUnit Ω) * (-bivectorK) =
      1 - grassmannProjector KΩ 0 (negUnit Ω) := by
  intro KΩ
  have h0 : grassmannProjector KΩ 0 (negUnit Ω) = !![(0 : A), 0; 0, 1] := by
    change grassmannProjector (chiralDiag 1 (-(Ω : A))) 0 (negUnit Ω) = _
    rw [grassmannProjector_chiralDiag_eq]
    have hinv : (↑(negUnit Ω)⁻¹ : A) = -(↑Ω⁻¹ : A) := rfl
    ext i j; fin_cases i <;> fin_cases j <;> simp [hinv]
  refine ⟨h0, ?_⟩
  rw [h0]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [bivectorK, negative, mul_apply, Fin.sum_univ_two]

/-- Peirce-projection bridge for `pinMinus_swaps_zero_and_infinity`: at `z = 0`,
`grassmannProjector KΩ 0 (negUnit Ω) = projMinus` and its `Pin⁻` conjugate equals `projPlus`. -/
theorem pinMinus_swaps_zero_and_infinity_peirce (Ω : Aˣ) :
    let KΩ : Block2 A := chiralDiag 1 (-(Ω : A))
    grassmannProjector KΩ 0 (negUnit Ω) = projMinus ∧
    bivectorK * grassmannProjector KΩ 0 (negUnit Ω) * (-bivectorK) = projPlus := by
  intro KΩ
  have h := pinMinus_swaps_zero_and_infinity Ω
  refine ⟨h.1, ?_⟩
  rw [h.2, h.1]
  ext i j; fin_cases i <;> fin_cases j <;> simp [projPlus]

/-- **F24 Orthogonality-Order Defect**: reversed candidate `Ω (z*)⁻¹` fails `K_Ω`-orthogonality
with exact commutator defect `(z* Ω - Ω z*) (z*)⁻¹`. -/
theorem reversed_krein_complement_orthog_defect (Ω : A) (z : Aˣ) :
    hermKernel (chiralDiag 1 (-Ω)) (z : A) (Ω * (↑(starUnit z)⁻¹ : A)) =
      (star (z : A) * Ω - Ω * star (z : A)) * (↑(starUnit z)⁻¹ : A) := by
  have hsz_inv : (↑(starUnit z)⁻¹ : A) = star (↑z⁻¹ : A) := rfl
  have hcancel : star (z : A) * star (↑z⁻¹ : A) = 1 := by
    rw [← star_mul, Units.inv_mul, star_one]
  simp only [hermKernel, chiralDiag, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, zero_mul, add_zero, hsz_inv]
  calc
    star (z : A) * (Ω * star (↑z⁻¹ : A)) + -Ω
        = star (z : A) * Ω * star (↑z⁻¹ : A) - Ω * (star (z : A) * star (↑z⁻¹ : A)) := by
            rw [hcancel, mul_one, sub_eq_add_neg, mul_assoc]
    _ = (star (z : A) * Ω - Ω * star (z : A)) * star (↑z⁻¹ : A) := by noncomm_ring

theorem grassmannProjector_kreinOmega_complement (Ω : Aˣ) (hΩ : IsSelfAdjoint (Ω : A))
    (z u : Aˣ) (hu : (u : A) = star (z : A) * (z : A) - (Ω : A)) :
    let KΩ : Block2 A := chiralDiag 1 (-(Ω : A))
    let w : A := (↑(starUnit z)⁻¹ : A) * (Ω : A)
    ∃ (nComp : Aˣ),
      (nComp : A) = hermKernel KΩ w w ∧
      grassmannProjector KΩ (z : A) u + grassmannProjector KΩ w nComp = 1 ∧
      grassmannProjector KΩ (z : A) u * grassmannProjector KΩ w nComp = 0 := by
  intro KΩ w
  let v : A := (z : A) * (↑u⁻¹ : A) * star (z : A) - 1
  have hzz : star (z : A) * (z : A) = (u : A) + (Ω : A) := eq_add_of_sub_eq hu.symm
  have hv_right : ((z : A) * (↑Ω⁻¹ : A) * star (z : A) - 1) * v = 1 := by
    dsimp only [v]
    calc
      ((z : A) * (↑Ω⁻¹ : A) * star (z : A) - 1) * ((z : A) * (↑u⁻¹ : A) * star (z : A) - 1)
          = (z : A) * (↑Ω⁻¹ : A) * (star (z : A) * (z : A)) * (↑u⁻¹ : A) * star (z : A) -
              (z : A) * (↑u⁻¹ : A) * star (z : A) - (z : A) * (↑Ω⁻¹ : A) * star (z : A) + 1 := by
                noncomm_ring
      _ = (z : A) * (↑Ω⁻¹ : A) * ((u : A) * (↑u⁻¹ : A)) * star (z : A) +
            (z : A) * ((↑Ω⁻¹ : A) * (Ω : A)) * (↑u⁻¹ : A) * star (z : A) -
            (z : A) * (↑u⁻¹ : A) * star (z : A) - (z : A) * (↑Ω⁻¹ : A) * star (z : A) + 1 := by
              rw [hzz]; noncomm_ring
      _ = 1 := by rw [Units.mul_inv, Units.inv_mul]; noncomm_ring
  have hv_left : v * ((z : A) * (↑Ω⁻¹ : A) * star (z : A) - 1) = 1 := by
    dsimp only [v]
    calc
      ((z : A) * (↑u⁻¹ : A) * star (z : A) - 1) * ((z : A) * (↑Ω⁻¹ : A) * star (z : A) - 1)
          = (z : A) * (↑u⁻¹ : A) * (star (z : A) * (z : A)) * (↑Ω⁻¹ : A) * star (z : A) -
              (z : A) * (↑Ω⁻¹ : A) * star (z : A) - (z : A) * (↑u⁻¹ : A) * star (z : A) + 1 := by
                noncomm_ring
      _ = (z : A) * ((↑u⁻¹ : A) * (u : A)) * (↑Ω⁻¹ : A) * star (z : A) +
            (z : A) * (↑u⁻¹ : A) * ((Ω : A) * (↑Ω⁻¹ : A)) * star (z : A) -
            (z : A) * (↑Ω⁻¹ : A) * star (z : A) - (z : A) * (↑u⁻¹ : A) * star (z : A) + 1 := by
              rw [hzz]; noncomm_ring
      _ = 1 := by rw [Units.inv_mul, Units.mul_inv]; noncomm_ring
  let wU : Aˣ := ⟨(z : A) * (↑Ω⁻¹ : A) * star (z : A) - 1, v, hv_right, hv_left⟩
  let nComp : Aˣ := negUnit (Ω * z⁻¹ * wU * (starUnit z)⁻¹ * Ω)
  have hsz_val : (starUnit z : A) = star (z : A) := rfl
  have hsz_inv : (↑(starUnit z)⁻¹ : A) = star (↑z⁻¹ : A) := rfl
  have hwU_inv : (↑wU⁻¹ : A) = v := rfl
  have hneg_val : (nComp : A) =
      -((Ω : A) * (↑z⁻¹ : A) * ((z : A) * (↑Ω⁻¹ : A) * star (z : A) - 1) * star (↑z⁻¹ : A) * (Ω : A)) := rfl
  have hneg_inv : (↑nComp⁻¹ : A) = -((↑Ω⁻¹ : A) * star (z : A) * v * (z : A) * (↑Ω⁻¹ : A)) := by
    change -(((Ω * z⁻¹ * wU * (starUnit z)⁻¹ * Ω)⁻¹ : Aˣ) : A) = _
    simp [_root_.mul_inv_rev, Units.val_mul, mul_assoc, hsz_val, hwU_inv]
  have hstar_mul_inv : star (z : A) * star (↑z⁻¹ : A) = 1 := by
    rw [← star_mul, Units.inv_mul, star_one]
  have hstar_inv_mul : star (↑z⁻¹ : A) * star (z : A) = 1 := by
    rw [← star_mul, Units.mul_inv, star_one]
  have hnComp : (nComp : A) = hermKernel KΩ w w := by
    rw [hneg_val]
    have hK : hermKernel KΩ w w = (Ω : A) * (↑z⁻¹ : A) * star (↑z⁻¹ : A) * (Ω : A) - (Ω : A) := by
      simp [hermKernel, KΩ, chiralDiag, w, hsz_inv, star_mul, hΩ.star_eq, mul_assoc, sub_eq_add_neg]
    rw [hK]
    calc
      -((Ω : A) * (↑z⁻¹ : A) * ((z : A) * (↑Ω⁻¹ : A) * star (z : A) - 1) * star (↑z⁻¹ : A) * (Ω : A))
          = (Ω : A) * (↑z⁻¹ : A) * star (↑z⁻¹ : A) * (Ω : A) -
              (Ω : A) * ((↑z⁻¹ : A) * (z : A)) * (↑Ω⁻¹ : A) *
                (star (z : A) * star (↑z⁻¹ : A)) * (Ω : A) := by noncomm_ring
      _ = (Ω : A) * (↑z⁻¹ : A) * star (↑z⁻¹ : A) * (Ω : A) - ((Ω : A) * (↑Ω⁻¹ : A)) * (Ω : A) := by
            rw [Units.inv_mul, hstar_mul_inv]; noncomm_ring
      _ = (Ω : A) * (↑z⁻¹ : A) * star (↑z⁻¹ : A) * (Ω : A) - (Ω : A) := by
            rw [Units.mul_inv, one_mul]
  have hvz : v * (z : A) = (z : A) * (↑u⁻¹ : A) * (Ω : A) := by
    dsimp only [v]
    calc
      ((z : A) * (↑u⁻¹ : A) * star (z : A) - 1) * (z : A)
          = (z : A) * (↑u⁻¹ : A) * (star (z : A) * (z : A)) - (z : A) := by noncomm_ring
      _ = (z : A) * ((↑u⁻¹ : A) * (u : A)) + (z : A) * (↑u⁻¹ : A) * (Ω : A) - (z : A) := by
            rw [hzz]; noncomm_ring
      _ = (z : A) * (↑u⁻¹ : A) * (Ω : A) := by rw [Units.inv_mul]; noncomm_ring
  have hszv : star (z : A) * v = (Ω : A) * (↑u⁻¹ : A) * star (z : A) := by
    dsimp only [v]
    calc
      star (z : A) * ((z : A) * (↑u⁻¹ : A) * star (z : A) - 1)
          = (star (z : A) * (z : A)) * (↑u⁻¹ : A) * star (z : A) - star (z : A) := by noncomm_ring
      _ = ((u : A) * (↑u⁻¹ : A)) * star (z : A) + (Ω : A) * (↑u⁻¹ : A) * star (z : A) -
            star (z : A) := by rw [hzz]; noncomm_ring
      _ = (Ω : A) * (↑u⁻¹ : A) * star (z : A) := by rw [Units.mul_inv]; noncomm_ring
  have hsum : grassmannProjector KΩ (z : A) u + grassmannProjector KΩ w nComp = 1 := by
    dsimp only [KΩ]
    rw [grassmannProjector_chiralDiag_eq, grassmannProjector_chiralDiag_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [w, hsz_inv, hneg_inv, star_mul, star_star, hΩ.star_eq]
    · have hterm : star (↑z⁻¹ : A) * (Ω : A) *
          ((↑Ω⁻¹ : A) * star (z : A) * v * (z : A) * (↑Ω⁻¹ : A)) * ((Ω : A) * (↑z⁻¹ : A)) = v := by
        calc
          star (↑z⁻¹ : A) * (Ω : A) *
              ((↑Ω⁻¹ : A) * star (z : A) * v * (z : A) * (↑Ω⁻¹ : A)) * ((Ω : A) * (↑z⁻¹ : A))
              = star (↑z⁻¹ : A) * ((Ω : A) * (↑Ω⁻¹ : A)) * star (z : A) * v * (z : A) *
                  ((↑Ω⁻¹ : A) * (Ω : A)) * (↑z⁻¹ : A) := by noncomm_ring
          _ = (star (↑z⁻¹ : A) * star (z : A)) * v * ((z : A) * (↑z⁻¹ : A)) := by
                rw [Units.mul_inv, Units.inv_mul]; noncomm_ring
          _ = v := by rw [hstar_inv_mul, Units.mul_inv]; simp
      rw [hterm]; dsimp only [v]; noncomm_ring
    · have hterm : star (↑z⁻¹ : A) * (Ω : A) *
          ((↑Ω⁻¹ : A) * star (z : A) * v * (z : A) * (↑Ω⁻¹ : A)) * (Ω : A) = v * (z : A) := by
        calc
          star (↑z⁻¹ : A) * (Ω : A) *
              ((↑Ω⁻¹ : A) * star (z : A) * v * (z : A) * (↑Ω⁻¹ : A)) * (Ω : A)
              = star (↑z⁻¹ : A) * ((Ω : A) * (↑Ω⁻¹ : A)) * star (z : A) * v * (z : A) *
                  ((↑Ω⁻¹ : A) * (Ω : A)) := by noncomm_ring
          _ = (star (↑z⁻¹ : A) * star (z : A)) * v * (z : A) := by
                rw [Units.mul_inv, Units.inv_mul]; noncomm_ring
          _ = v * (z : A) := by rw [hstar_inv_mul, one_mul]
      rw [hterm, hvz]; noncomm_ring
    · have hterm : (↑Ω⁻¹ : A) * star (z : A) * v * (z : A) * (↑Ω⁻¹ : A) * ((Ω : A) * (↑z⁻¹ : A)) =
          (↑Ω⁻¹ : A) * (star (z : A) * v) := by
        calc
          (↑Ω⁻¹ : A) * star (z : A) * v * (z : A) * (↑Ω⁻¹ : A) * ((Ω : A) * (↑z⁻¹ : A))
              = (↑Ω⁻¹ : A) * star (z : A) * v * (z : A) * ((↑Ω⁻¹ : A) * (Ω : A)) * (↑z⁻¹ : A) := by
                  noncomm_ring
          _ = (↑Ω⁻¹ : A) * star (z : A) * v * ((z : A) * (↑z⁻¹ : A)) := by
                rw [Units.inv_mul]; noncomm_ring
          _ = (↑Ω⁻¹ : A) * (star (z : A) * v) := by rw [Units.mul_inv]; noncomm_ring
      rw [hterm, hszv]
      calc
        (↑u⁻¹ : A) * star (z : A) + -((↑Ω⁻¹ : A) * ((Ω : A) * (↑u⁻¹ : A) * star (z : A)))
            = (↑u⁻¹ : A) * star (z : A) - ((↑Ω⁻¹ : A) * (Ω : A)) * (↑u⁻¹ : A) * star (z : A) := by
                noncomm_ring
        _ = 0 := by rw [Units.inv_mul]; noncomm_ring
    · rw [show (↑Ω⁻¹ : A) * star (z : A) * v * (z : A) =
          (↑Ω⁻¹ : A) * star (z : A) * (v * (z : A)) by noncomm_ring, hvz]
      calc
        -((↑u⁻¹ : A) * (Ω : A)) + (↑Ω⁻¹ : A) * star (z : A) * ((z : A) * (↑u⁻¹ : A) * (Ω : A))
            = -((↑u⁻¹ : A) * (Ω : A)) +
                (↑Ω⁻¹ : A) * (star (z : A) * (z : A)) * (↑u⁻¹ : A) * (Ω : A) := by noncomm_ring
        _ = -((↑u⁻¹ : A) * (Ω : A)) +
              (↑Ω⁻¹ : A) * ((u : A) * (↑u⁻¹ : A)) * (Ω : A) +
              ((↑Ω⁻¹ : A) * (Ω : A)) * (↑u⁻¹ : A) * (Ω : A) := by rw [hzz]; noncomm_ring
        _ = 1 := by
              rw [Units.mul_inv, Units.inv_mul]
              simp only [mul_one, one_mul]
              rw [Units.inv_mul]; abel
  have hidem : grassmannProjector KΩ (z : A) u * grassmannProjector KΩ (z : A) u =
      grassmannProjector KΩ (z : A) u := by
    have hnorm_u : (u : A) = hermKernel KΩ (z : A) (z : A) := by
      simpa [hermKernel, KΩ, chiralDiag, sub_eq_add_neg] using hu
    have hKΩ_h : KΩᴴ = KΩ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [KΩ, chiralDiag, hΩ.star_eq]
    exact (grassmannProjector_idem_krein_equivariant hKΩ_h (z : A) u hnorm_u).1
  have horth : grassmannProjector KΩ (z : A) u * grassmannProjector KΩ w nComp = 0 := by
    have h := congr_arg (grassmannProjector KΩ (z : A) u * ·) hsum
    rw [Matrix.mul_add, hidem, Matrix.mul_one] at h
    simpa using h
  exact ⟨nComp, hnComp, hsum, horth⟩

theorem krein_complement_cor (z u : Aˣ) (hu : (u : A) = star (z : A) * (z : A) - 1) :
    ∃ nComp : Aˣ,
      (nComp : A) = hermKernel gradeEps (↑(starUnit z)⁻¹ : A) (↑(starUnit z)⁻¹ : A) ∧
      grassmannProjector gradeEps (z : A) u +
        grassmannProjector gradeEps (↑(starUnit z)⁻¹ : A) nComp = 1 ∧
      grassmannProjector gradeEps (z : A) u *
        grassmannProjector gradeEps (↑(starUnit z)⁻¹ : A) nComp = 0 := by
  have h := grassmannProjector_kreinOmega_complement (1 : Aˣ) (by show star (1 : A) = 1; simp) z u hu
  have hε : chiralDiag (1 : A) (-(1 : A)) = (gradeEps : Block2 A) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [chiralDiag, gradeEps, twisted]
  simpa [hε] using h

theorem euclidean_complement_cor (z u : Aˣ) (hu : (u : A) = star (z : A) * (z : A) + 1) :
    ∃ nComp : Aˣ,
      (nComp : A) = hermKernel 1 (-(↑(starUnit z)⁻¹ : A)) (-(↑(starUnit z)⁻¹ : A)) ∧
      grassmannProjector 1 (z : A) u +
        grassmannProjector 1 (-(↑(starUnit z)⁻¹ : A)) nComp = 1 ∧
      grassmannProjector 1 (z : A) u *
        grassmannProjector 1 (-(↑(starUnit z)⁻¹ : A)) nComp = 0 := by
  have h := grassmannProjector_kreinOmega_complement (negUnit (1 : Aˣ))
    (by show star (-(1 : A)) = -(1 : A); simp) z u
    (by change (u : A) = star (z : A) * (z : A) - (-(1 : A)); simpa [sub_neg_eq_add] using hu)
  have h1 : chiralDiag (1 : A) (-(-(1 : A))) = (1 : Block2 A) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [chiralDiag]
  simpa [h1, negUnit] using h

theorem grassmannProjector_euclidean_complement (z u : Aˣ)
    (hu : (u : A) = star (z : A) * (z : A) + 1) :
    ∃ (nComp : Aˣ),
      (nComp : A) = hermKernel 1 (-(↑(starUnit z)⁻¹ : A)) (-(↑(starUnit z)⁻¹ : A)) ∧
      grassmannProjector 1 (z : A) u +
        grassmannProjector 1 (-(↑(starUnit z)⁻¹ : A)) nComp = 1 ∧
      grassmannProjector 1 (z : A) u *
        grassmannProjector 1 (-(↑(starUnit z)⁻¹ : A)) nComp = 0 :=
  euclidean_complement_cor z u hu

/-- **F25 Sharp Dichotomy**: unweighted `bivectorK` preserves `diag(1, -Ω)` up to sign if and
only if `Ω = 1` or `Ω = -1`, delegating directly to `GrassmannFixedPointLoci.bivectorK_congruence_kreinDiag`. -/
theorem bivectorK_preserves_kreinOmega_iff (Ω : A) :
    ((bivectorK : Block2 A)ᴴ * chiralDiag 1 (-Ω) * bivectorK = -chiralDiag 1 (-Ω) ↔ Ω = 1) ∧
    ((bivectorK : Block2 A)ᴴ * chiralDiag 1 (-Ω) * bivectorK = chiralDiag 1 (-Ω) ↔ Ω = -1) :=
  bivectorK_congruence_kreinDiag Ω

omit [StarRing A] in
/-- Weighted `Pin⁻` generator `K_w = !![0, w; -w⁻¹, 0]` resolving F25 for `Ω = w^2`. -/
def weightedBivectorK (w : Aˣ) : Block2 A := !![(0 : A), (w : A); -(↑w⁻¹ : A), 0]

/-- **F25 General `Ω = w^2` Resolution**: `weightedBivectorK w` satisfies `K_w^2 = -1`,
anticommutes with `gradeEps`, satisfies `K_wᴴ K_{w^2} K_w = -K_{w^2}`, and acts on
`Π_{K_{w^2}}(z)` via `z ↦ -w z⁻¹ w`. -/
theorem pinMinus_weighted_on_kreinSqrt (w : Aˣ) (hw : IsSelfAdjoint (w : A))
    (z nU : Aˣ) (hnU : (nU : A) = hermKernel (chiralDiag 1 (-((w : A) * (w : A)))) (z : A) (z : A)) :
    let KΩ : Block2 A := chiralDiag 1 (-((w : A) * (w : A)))
    let Kw : Block2 A := weightedBivectorK w
    let z' : A := -((w : A) * (↑z⁻¹ : A) * (w : A))
    let nNeg : Aˣ := negUnit (w * (starUnit z)⁻¹ * nU * z⁻¹ * w)
    (Kw * Kw = -1 ∧ gradeEps * Kw = -(Kw * gradeEps) ∧ Kwᴴ * KΩ * Kw = -KΩ) ∧
    ((nNeg : A) = hermKernel KΩ z' z') ∧
    Kw * grassmannProjector KΩ (z : A) nU * (-Kw) = grassmannProjector KΩ z' nNeg := by
  intro KΩ Kw z' nNeg
  have hwinv_sa : star (↑w⁻¹ : A) = (↑w⁻¹ : A) := star_inv_of_selfAdjoint hw
  have hKw_sq : Kw * Kw = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Kw, weightedBivectorK, mul_apply, Fin.sum_univ_two]
  have hanti : gradeEps * Kw = -(Kw * gradeEps) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Kw, gradeEps, twisted, weightedBivectorK, mul_apply, Fin.sum_univ_two]
  have hKw_krein : Kwᴴ * KΩ * Kw = -KΩ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Kw, KΩ, weightedBivectorK, chiralDiag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, hw.star_eq, hwinv_sa, mul_assoc]
  have hcol : (Kw : Block2 A) * homCol (z : A) = homCol z' * !![-((↑w⁻¹ : A) * (z : A))] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Kw, z', weightedBivectorK, homCol, mul_apply, Fin.sum_univ_two, mul_assoc]
  have hcol' : homCol z' = ((Kw : Block2 A) * homCol (z : A)) * !![-((↑z⁻¹ : A) * (w : A))] := by
    rw [hcol, Matrix.mul_assoc, h1x1_mul]
    have h1 : (!![-((↑w⁻¹ : A) * (z : A)) * -((↑z⁻¹ : A) * (w : A))] : Matrix (Fin 1) (Fin 1) A) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [mul_assoc]
    rw [h1, Matrix.mul_one]
  have hnorm : (nNeg : A) = hermKernel KΩ z' z' := by
    have hmat : !![hermKernel KΩ z' z'] = !![(nNeg : A)] := by
      calc
        !![hermKernel KΩ z' z'] = (homCol z')ᴴ * KΩ * homCol z' :=
            (homCol_quad_eq_hermKernel _ _).symm
        _ = !![-((↑z⁻¹ : A) * (w : A))]ᴴ * ((homCol (z : A))ᴴ * (Kwᴴ * KΩ * Kw) *
              homCol (z : A)) * !![-((↑z⁻¹ : A) * (w : A))] := by
                rw [hcol']; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = !![-((↑z⁻¹ : A) * (w : A))]ᴴ * (-((homCol (z : A))ᴴ * KΩ * homCol (z : A))) *
              !![-((↑z⁻¹ : A) * (w : A))] := by
                rw [hKw_krein]; simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = !![-((w : A) * star (↑z⁻¹ : A))] * !![-(nU : A)] * !![-((↑z⁻¹ : A) * (w : A))] := by
                rw [homCol_quad_eq_hermKernel, ← hnU, h1x1_conj, star_neg, star_mul, hw.star_eq]
                have hneg1 : -(!![(nU : A)] : Matrix (Fin 1) (Fin 1) A) = !![-(nU : A)] := by
                  ext i j; fin_cases i; fin_cases j; simp
                rw [hneg1]
        _ = !![(nNeg : A)] := by
                rw [h1x1_mul, h1x1_mul]
                have hval : (nNeg : A) = -((w : A) * star (↑z⁻¹ : A) * (nU : A) * (↑z⁻¹ : A) * (w : A)) := rfl
                rw [hval]; congr 1; noncomm_ring
    simpa using (congr_fun (congr_fun hmat 0) 0).symm
  have hRight : KΩ * (-Kw) = Kwᴴ * (-KΩ) := by
    have h : -(Kwᴴ * KΩ) = -(KΩ * Kw) := by
      have h0 := congr_arg (· * Kw) hKw_krein
      simpa [Matrix.mul_assoc, hKw_sq] using h0
    have h' : Kwᴴ * KΩ = KΩ * Kw := neg_inj.mp h
    calc
      KΩ * (-Kw) = -(KΩ * Kw) := Matrix.mul_neg _ _
      _ = -(Kwᴴ * KΩ) := by rw [h']
      _ = Kwᴴ * (-KΩ) := (Matrix.mul_neg _ _).symm
  have hnNeg_inv : (↑nNeg⁻¹ : A) =
      -((↑w⁻¹ : A) * (z : A)) * (↑nU⁻¹ : A) * (-(star (z : A) * (↑w⁻¹ : A))) * (-1) := by
    have hsz : (starUnit z : A) = star (z : A) := rfl
    change -(((w * (starUnit z)⁻¹ * nU * z⁻¹ * w)⁻¹ : Aˣ) : A) = _
    simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, hsz]
    noncomm_ring
  have hmid : (!![-((↑w⁻¹ : A) * (z : A))] : Matrix (Fin 1) (Fin 1) A) * !![(↑nU⁻¹ : A)] *
      !![-((↑w⁻¹ : A) * (z : A))]ᴴ = -(!![(↑nNeg⁻¹ : A)]) := by
    rw [h1x1_conj, star_neg, star_mul, hwinv_sa, h1x1_mul, h1x1_mul]
    ext i j; fin_cases i; fin_cases j
    simp [hnNeg_inv]
  refine ⟨⟨hKw_sq, hanti, hKw_krein⟩, hnorm, ?_⟩
  unfold grassmannProjector
  calc
    Kw * (homCol (z : A) * !![(↑nU⁻¹ : A)] * (homCol (z : A))ᴴ * KΩ) * (-Kw)
        = ((Kw : Block2 A) * homCol (z : A)) * !![(↑nU⁻¹ : A)] * (homCol (z : A))ᴴ * (KΩ * (-Kw)) := by
            simp [Matrix.mul_assoc]
    _ = ((Kw : Block2 A) * homCol (z : A)) * !![(↑nU⁻¹ : A)] *
          (((Kw : Block2 A) * homCol (z : A))ᴴ * (-KΩ)) := by
          rw [hRight]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (homCol z' * !![-((↑w⁻¹ : A) * (z : A))]) * !![(↑nU⁻¹ : A)] *
          ((homCol z' * !![-((↑w⁻¹ : A) * (z : A))])ᴴ * (-KΩ)) := by rw [hcol]
    _ = homCol z' * (!![-((↑w⁻¹ : A) * (z : A))] * !![(↑nU⁻¹ : A)] *
          !![-((↑w⁻¹ : A) * (z : A))]ᴴ) * (homCol z')ᴴ * (-KΩ) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = homCol z' * (-(!![(↑nNeg⁻¹ : A)])) * (homCol z')ᴴ * (-KΩ) := by
          rw [hmid]
    _ = homCol z' * !![(↑nNeg⁻¹ : A)] * (homCol z')ᴴ * KΩ := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]

end PinKreinGrassmannUnified

/-! ## Part 3: Compatibility Bridges for `PinAdjointKleinFour`, `PinKreinGrassmannFalsification`, & `GrassmannKreinProjectorCore` -/

section CandidateCompatibilityBridges

section KleinFourBridge

variable {A : Type*} [Ring A]

/-- Conjugation by the positive-square reflection `gradeEps` (coincides with `cartanInv`). -/
def pinPlusAdjoint (X : Block2 A) : Block2 A := gradeEps * X * gradeEps

/-- Conjugation by the negative-square bivector `bivectorK`, whose inverse is `-bivectorK`. -/
def pinMinusAdjoint (X : Block2 A) : Block2 A := bivectorK * X * (-bivectorK)

theorem pinPlusAdjoint_eq_cartanInv (X : Block2 A) :
    pinPlusAdjoint X = cartanInv X := rfl

theorem spinor_relations :
    (gradeEps : Block2 A) * gradeEps = 1 ∧
    (bivectorK : Block2 A) * bivectorK = -1 ∧
    (gradeEps : Block2 A) * bivectorK = sheetSwap ∧
    (bivectorK : Block2 A) * gradeEps = -sheetSwap := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [gradeEps, twisted, bivectorK, negative, sheetSwap, mul_apply, Fin.sum_univ_two])

theorem pinPlusAdjoint_involutive (X : Block2 A) :
    pinPlusAdjoint (pinPlusAdjoint X) = X := by
  obtain ⟨hε, _, _, _⟩ := spinor_relations (A := A)
  unfold pinPlusAdjoint
  calc
    (gradeEps : Block2 A) * (gradeEps * X * gradeEps) * gradeEps
        = (gradeEps * gradeEps) * X * (gradeEps * gradeEps) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hε, Matrix.one_mul, Matrix.mul_one]

theorem pinMinusAdjoint_involutive (X : Block2 A) :
    pinMinusAdjoint (pinMinusAdjoint X) = X := by
  obtain ⟨_, hK, _, _⟩ := spinor_relations (A := A)
  unfold pinMinusAdjoint
  calc
    bivectorK * (bivectorK * X * (-bivectorK)) * (-bivectorK) =
        (bivectorK * bivectorK) * X * ((-bivectorK) * (-bivectorK)) := by
          noncomm_ring
    _ = (-1 : Block2 A) * X * ((-bivectorK) * (-bivectorK)) := by rw [hK]
    _ = (-1 : Block2 A) * X * (bivectorK * bivectorK) := by simp
    _ = (-1 : Block2 A) * X * (-1) := by rw [hK]
    _ = X := by simp

theorem pinAdjoints_commute (X : Block2 A) :
    pinPlusAdjoint (pinMinusAdjoint X) = pinMinusAdjoint (pinPlusAdjoint X) := by
  obtain ⟨_, _, hεK, hKε⟩ := spinor_relations (A := A)
  have hnegKε : (-(bivectorK : Block2 A)) * gradeEps = sheetSwap := by
    rw [neg_mul, hKε, neg_neg]
  have hεnegK : (gradeEps : Block2 A) * (-bivectorK) = -sheetSwap := by
    rw [mul_neg, hεK]
  unfold pinPlusAdjoint pinMinusAdjoint
  calc
    gradeEps * (bivectorK * X * (-bivectorK)) * gradeEps =
        (gradeEps * bivectorK) * X * ((-bivectorK) * gradeEps) := by
          noncomm_ring
    _ = sheetSwap * X * sheetSwap := by rw [hεK, hnegKε]
    _ = (bivectorK * gradeEps) * X * (gradeEps * (-bivectorK)) := by
          rw [hKε, hεnegK]
          noncomm_ring
    _ = bivectorK * (gradeEps * X * gradeEps) * (-bivectorK) := by
          noncomm_ring

theorem pinAdjoints_square_to_identity (X : Block2 A) :
    pinPlusAdjoint (pinPlusAdjoint X) = X ∧
    pinMinusAdjoint (pinMinusAdjoint X) = X :=
  ⟨pinPlusAdjoint_involutive X, pinMinusAdjoint_involutive X⟩

theorem pinAdjoints_projective_klein4_bridge [StarRing A] (z nU : Aˣ)
    (hnU : (nU : A) = hermKernel gradeEps (z : A) (z : A)) :
    let nNeg : Aˣ := negUnit ((starUnit z)⁻¹ * nU * z⁻¹)
    pinPlusAdjoint (grassmannProjector gradeEps (z : A) nU) =
      grassmannProjector gradeEps (-(z : A)) nU ∧
    pinMinusAdjoint (grassmannProjector gradeEps (z : A) nU) =
      grassmannProjector gradeEps (-(↑z⁻¹ : A)) nNeg ∧
    pinPlusAdjoint (pinMinusAdjoint (grassmannProjector gradeEps (z : A) nU)) =
      grassmannProjector gradeEps (↑z⁻¹ : A) nNeg := by
  intro nNeg
  have hplus := (pinPlus_and_star_coincide_on_canonical_krein (z : A) nU hnU).1
  have hminus := (pinMinus_on_canonical_krein z nU hnU).2
  have hklein := pin_spinor_anticomm_vs_projective_klein4 z nU hnU
  refine ⟨hplus, hminus, ?_⟩
  calc
    pinPlusAdjoint (pinMinusAdjoint (grassmannProjector gradeEps (z : A) nU))
        = sheetSwap * grassmannProjector gradeEps (z : A) nU * sheetSwap :=
            (hklein.2.1 (grassmannProjector gradeEps (z : A) nU)).2
    _ = grassmannProjector gradeEps (↑z⁻¹ : A) nNeg := hklein.2.2

end KleinFourBridge

section FalsificationF23F24Bridge

variable {A : Type*} [Ring A] [StarRing A]

/-- Scalar Krein norm `z* z - Ω` in the diagonal convention `diag(1, -Ω)`. -/
def kreinNorm (z Ω : A) : A := star z * z - Ω

/-- Chart inversion `z ↦ (z*)⁻¹ Ω` appearing in the Krein complement map. -/
def kreinInversion (z : Aˣ) (Ω : A) : A := star (↑z⁻¹ : A) * Ω

theorem kreinInversion_eq_starUnit_inv_mul (z : Aˣ) (Ω : A) :
    kreinInversion z Ω = (↑(starUnit z)⁻¹ : A) * Ω := rfl

theorem kreinNorm_eq_hermKernel (z Ω : A) :
    kreinNorm z Ω = hermKernel (chiralDiag 1 (-Ω)) z z := by
  simp [kreinNorm, hermKernel, chiralDiag, sub_eq_add_neg]

theorem kreinInversion_fixed_point_iff_norm_zero (z : Aˣ) (Ω : A) :
    kreinInversion z Ω = (z : A) ↔ kreinNorm (z : A) Ω = 0 :=
  complement_fixed_point_iff_norm_zero Ω z

theorem kreinInversion_no_fixed_of_norm_isUnit [Nontrivial A] (z : Aˣ) (Ω : A)
    (hnorm : IsUnit (kreinNorm (z : A) Ω)) :
    kreinInversion z Ω ≠ (z : A) :=
  complement_no_fixed_of_norm_isUnit Ω z hnorm

theorem reversed_krein_complement_orthog_defect_norm (z : Aˣ) (Ω : A) :
    star (z : A) * (Ω * star (↑z⁻¹ : A)) - Ω =
      (star (z : A) * Ω - Ω * star (z : A)) * star (↑z⁻¹ : A) := by
  have hk : hermKernel (chiralDiag 1 (-Ω)) (z : A) (Ω * (↑(starUnit z)⁻¹ : A)) =
      star (z : A) * (Ω * star (↑z⁻¹ : A)) - Ω := by
    simp [hermKernel, chiralDiag, starUnit, sub_eq_add_neg]
  have h := reversed_krein_complement_orthog_defect Ω z
  rw [hk] at h
  simpa [starUnit] using h

end FalsificationF23F24Bridge

section SandwichCoreBridge

/-- Generic associative rank-1 sandwich idempotency. -/
theorem sandwich_idempotent {R : Type*} [Ring R] (v w : R) (u : Rˣ)
    (hcontraction : w * v = (u : R)) :
    (v * (↑u⁻¹ : R) * w) * (v * (↑u⁻¹ : R) * w) = v * (↑u⁻¹ : R) * w := by
  calc
    (v * (↑u⁻¹ : R) * w) * (v * (↑u⁻¹ : R) * w) =
        v * (↑u⁻¹ : R) * (w * v) * (↑u⁻¹ : R) * w := by noncomm_ring
    _ = v * (↑u⁻¹ : R) * (u : R) * (↑u⁻¹ : R) * w := by rw [hcontraction]
    _ = v * (↑u⁻¹ : R) * w := by simp [mul_assoc]

/-- Generic associative rank-1 sandwich conjugation. -/
theorem sandwich_conjugation {R : Type*} [Ring R] (v w : R) (u g : Rˣ) :
    ((g : R) * v) * (↑u⁻¹ : R) * (w * (↑g⁻¹ : R)) =
      (g : R) * (v * (↑u⁻¹ : R) * w) * (↑g⁻¹ : R) := by
  noncomm_ring

/-- Generic associative conjugated rank-1 sandwich idempotency. -/
theorem conjugated_sandwich_idempotent {R : Type*} [Ring R] (v w : R) (u g : Rˣ)
    (hcontraction : w * v = (u : R)) :
    (((g : R) * v) * (↑u⁻¹ : R) * (w * (↑g⁻¹ : R))) *
        (((g : R) * v) * (↑u⁻¹ : R) * (w * (↑g⁻¹ : R))) =
      ((g : R) * v) * (↑u⁻¹ : R) * (w * (↑g⁻¹ : R)) := by
  rw [sandwich_conjugation]
  calc
    ((g : R) * (v * (↑u⁻¹ : R) * w) * (↑g⁻¹ : R)) *
        ((g : R) * (v * (↑u⁻¹ : R) * w) * (↑g⁻¹ : R)) =
      (g : R) * (v * (↑u⁻¹ : R) * w) * ((↑g⁻¹ : R) * (g : R)) *
        (v * (↑u⁻¹ : R) * w) * (↑g⁻¹ : R) := by noncomm_ring
    _ = (g : R) * ((v * (↑u⁻¹ : R) * w) * (v * (↑u⁻¹ : R) * w)) * (↑g⁻¹ : R) := by
      rw [Units.inv_mul]; noncomm_ring
    _ = (g : R) * (v * (↑u⁻¹ : R) * w) * (↑g⁻¹ : R) := by
      rw [sandwich_idempotent v w u hcontraction]

/-- Lift a unit `u : Aˣ` to a `1 × 1` matrix unit `(Matrix (Fin 1) (Fin 1) A)ˣ`. -/
def mat1x1Unit {A : Type*} [Ring A] (u : Aˣ) : (Matrix (Fin 1) (Fin 1) A)ˣ where
  val := !![(u : A)]
  inv := !![(↑u⁻¹ : A)]
  val_inv := by
    ext i j; fin_cases i; fin_cases j; simp [mul_apply]
  inv_val := by
    ext i j; fin_cases i; fin_cases j; simp [mul_apply]

/-- **Heterogeneous `(2×1) * (1×1) * (1×2)` Matrix Sandwich Core**:
idempotency and `G`-conjugation for genuine heterogeneous rank-1 Grassmann sandwiches
`v * u⁻¹ * w` with `v : Matrix (Fin 2) (Fin 1) A`, `w : Matrix (Fin 1) (Fin 2) A`,
`u : (Matrix (Fin 1) (Fin 1) A)ˣ`, and `G : (Block2 A)ˣ`. -/
theorem grassmannProjector_sandwich_core {A : Type*} [Ring A]
    (v : Matrix (Fin 2) (Fin 1) A) (w : Matrix (Fin 1) (Fin 2) A)
    (u : (Matrix (Fin 1) (Fin 1) A)ˣ) (G : (Block2 A)ˣ)
    (hcontraction : w * v = (u : Matrix (Fin 1) (Fin 1) A)) :
    ((v * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * w) *
        (v * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * w) =
      v * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * w) ∧
    (((G : Block2 A) * v) * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * (w * (↑G⁻¹ : Block2 A)) =
      (G : Block2 A) * (v * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * w) * (↑G⁻¹ : Block2 A)) ∧
    ((((G : Block2 A) * v) * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * (w * (↑G⁻¹ : Block2 A))) *
        (((G : Block2 A) * v) * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * (w * (↑G⁻¹ : Block2 A))) =
      ((G : Block2 A) * v) * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * (w * (↑G⁻¹ : Block2 A))) := by
  have hidem : (v * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * w) *
      (v * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * w) =
      v * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * w := by
    calc
      (v * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * w) *
          (v * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * w)
          = v * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * (w * v) *
              (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * w := by
                simp only [Matrix.mul_assoc]
      _ = v * ((↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * (u : Matrix (Fin 1) (Fin 1) A)) *
            (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * w := by
              rw [hcontraction]; simp only [Matrix.mul_assoc]
      _ = v * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * w := by
            rw [Units.inv_mul, Matrix.mul_one]
  have hconj : ((G : Block2 A) * v) * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) *
      (w * (↑G⁻¹ : Block2 A)) =
      (G : Block2 A) * (v * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * w) * (↑G⁻¹ : Block2 A) := by
    simp only [Matrix.mul_assoc]
  have hconj_idem :
      (((G : Block2 A) * v) * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * (w * (↑G⁻¹ : Block2 A))) *
          (((G : Block2 A) * v) * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * (w * (↑G⁻¹ : Block2 A))) =
        ((G : Block2 A) * v) * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * (w * (↑G⁻¹ : Block2 A)) := by
    rw [hconj]
    calc
      ((G : Block2 A) * (v * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * w) * (↑G⁻¹ : Block2 A)) *
          ((G : Block2 A) * (v * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * w) * (↑G⁻¹ : Block2 A))
          = (G : Block2 A) * (v * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * w) *
              ((↑G⁻¹ : Block2 A) * (G : Block2 A)) *
              (v * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * w) * (↑G⁻¹ : Block2 A) := by
                simp only [Matrix.mul_assoc]
      _ = (G : Block2 A) *
            ((v * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * w) *
              (v * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * w)) * (↑G⁻¹ : Block2 A) := by
                rw [Units.inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (G : Block2 A) * (v * (↑u⁻¹ : Matrix (Fin 1) (Fin 1) A) * w) * (↑G⁻¹ : Block2 A) := by
            rw [hidem]
  exact ⟨hidem, hconj, hconj_idem⟩

/-- Direct instantiation of `grassmannProjector_sandwich_core` at `v = homCol z`,
`w = (homCol z)ᴴ * J`, and `u = mat1x1Unit nU` (`!![(nU : A)]`). -/
theorem grassmannProjector_eq_sandwich_core {A : Type*} [Ring A] [StarRing A]
    (J : Block2 A) (z : A) (nU : Aˣ) (G : (Block2 A)ˣ)
    (hnU : (nU : A) = hermKernel J z z) :
    grassmannProjector J z nU =
      homCol z * (↑(mat1x1Unit nU)⁻¹ : Matrix (Fin 1) (Fin 1) A) * ((homCol z)ᴴ * J) ∧
    grassmannProjector J z nU * grassmannProjector J z nU = grassmannProjector J z nU ∧
    ((G : Block2 A) * homCol z) * (↑(mat1x1Unit nU)⁻¹ : Matrix (Fin 1) (Fin 1) A) *
        (((homCol z)ᴴ * J) * (↑G⁻¹ : Block2 A)) =
      (G : Block2 A) * grassmannProjector J z nU * (↑G⁻¹ : Block2 A) := by
  have hproj : grassmannProjector J z nU =
      homCol z * (↑(mat1x1Unit nU)⁻¹ : Matrix (Fin 1) (Fin 1) A) * ((homCol z)ᴴ * J) := by
    change homCol z * !![(↑nU⁻¹ : A)] * (homCol z)ᴴ * J =
      homCol z * !![(↑nU⁻¹ : A)] * ((homCol z)ᴴ * J)
    simp only [Matrix.mul_assoc]
  have hcontr : ((homCol z)ᴴ * J) * homCol z = (mat1x1Unit nU : Matrix (Fin 1) (Fin 1) A) := by
    have hq : (homCol z)ᴴ * J * homCol z = !![hermKernel J z z] :=
      homCol_quad_eq_hermKernel J z
    simpa [mat1x1Unit, ← hnU, Matrix.mul_assoc] using hq
  have hcore := grassmannProjector_sandwich_core (homCol z) ((homCol z)ᴴ * J) (mat1x1Unit nU) G hcontr
  refine ⟨hproj, ?_, ?_⟩
  · rw [hproj]
    exact hcore.1
  · rw [hproj]
    exact hcore.2.1

end SandwichCoreBridge

end CandidateCompatibilityBridges

end InfoGeometry.OperatorAlgebra.PinKreinGrassmannBridge

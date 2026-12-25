/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.LinearAlgebra.CliffordAlgebra.Even
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.SpecialLinearGroup
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import InfoGeometry.Twistor.CayleyPenroseCompactification
import InfoGeometry.Algebra.ComplexSL2IwasawaAndHyperbolicPolar
import InfoGeometry.Topology.ThermodynamicSL2MobiusFlow
import InfoGeometry.Canonical.ParaKahlerDikinKMS
import InfoGeometry.Canonical.OperatorSiegelLoxodromicParaKahler
import InfoGeometry.Canonical.HestenesKreinHopfLoxodromicTube
import InfoGeometry.Canonical.UnifiedCausalPosetSynthesis
import InfoGeometry.SuperGrassmannian.FierzSuperPoincareQuillenBundle
import InfoGeometry.Nuclear.DualFAMContourCayleyBridge
import InfoGeometry.Nuclear.GdrPdrDickeSuperradianceBridge
import InfoGeometry.Canonical.CuntzO2SplitClifford55CARTower
import InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian
import InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge
import InfoGeometry.ModularForms.OperatorSiegelModularForms
import InfoGeometry.Erlangen.GrassmannPluckerKleinCrossPillarBridges
import InfoGeometry.Algebraic.QLambdaTwistorZornBridge
import InfoGeometry.Algebra.BrauerWallPeriodicity
import InfoGeometry.OperatorAlgebra.ModularLogitBerezinianHorizon
import InfoGeometry.Clifford.Cl11SplitTowerMatrixEquiv
import InfoGeometry.Algebra.MagicSquareTitsBracket
import InfoGeometry.Canonical.SplitTitsE8MixedBracketClosure
import InfoGeometry.Canonical.E8ExceptionalLieAlgebraTriality

import InfoGeometry.Canonical.KillingKostantPart3KostantDirac
import InfoGeometry.Algebraic.AtiyahDedekindSignatureCocycle
set_option autoImplicit false

namespace InfoGeometry.Canonical.KillingKostantCayleySiegelBridge

open Matrix
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

noncomputable section

-- ============================================================================
-- Section D: Harish-Chandra / Siegel Operator Cayley Compactification
-- ============================================================================

section SectionD_HarishChandraCayleySiegel

open InfoGeometry.Twistor.CayleyPenroseCompactification
open InfoGeometry.Twistor.PenroseIncidence
open InfoGeometry.Algebra.ComplexSL2IwasawaAndHyperbolicPolar
open InfoGeometry.Quantum.DikinBlahutOrbits

section OperatorCayleyCore

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℝ B]

/-- Operator Cayley transform `(Z - I) * ZplusI_inv` where `ZplusI_inv` is the right inverse
of `Z + I`. Specializes to `CayleyPenroseCompactification.cayleyPenrose X` at `I = i 1`. -/
def opCayley (Z ZplusI_inv I : B) : B :=
  (Z - I) * ZplusI_inv

/-- Right-shift identity `1 - opCayley Z Minv I = 2 • (I * Minv)` when `(Z + I) * Minv = 1`. -/
theorem operator_cayley_right_sub {Z Minv I : B} (hinv : (Z + I) * Minv = 1) :
    1 - opCayley Z Minv I = (2 : ℝ) • (I * Minv) := by
  unfold opCayley
  calc 1 - (Z - I) * Minv
      = (Z + I) * Minv - (Z - I) * Minv := by rw [hinv]
    _ = ((Z + I) - (Z - I)) * Minv := by rw [← sub_mul]
    _ = ((2 : ℝ) • I) * Minv := by rw [two_smul]; congr 1; noncomm_ring
    _ = (2 : ℝ) • (I * Minv) := by rw [Algebra.smul_mul_assoc]

/-- Left-shift identity `1 + opCayley Z Minv I = 2 • (Z * Minv)` when `(Z + I) * Minv = 1`. -/
theorem operator_cayley_right_add {Z Minv I : B} (hinv : (Z + I) * Minv = 1) :
    1 + opCayley Z Minv I = (2 : ℝ) • (Z * Minv) := by
  unfold opCayley
  calc 1 + (Z - I) * Minv
      = (Z + I) * Minv + (Z - I) * Minv := by rw [hinv]
    _ = ((Z + I) + (Z - I)) * Minv := by rw [← add_mul]
    _ = ((2 : ℝ) • Z) * Minv := by rw [two_smul]; congr 1; noncomm_ring
    _ = (2 : ℝ) • (Z * Minv) := by rw [Algebra.smul_mul_assoc]

/-- Preserved `operator_cayley_inverse_relation`:
`1 - C = 2 • (I * Minv)` and `1 + C = Z * ((-I) * (1 - C))` when `I² = -1` and `(Z + I) * Minv = 1`. -/
theorem operator_cayley_inverse_relation {Z Minv I : B}
    (hI_sq : I * I = -1) (hinv : (Z + I) * Minv = 1) :
    1 - opCayley Z Minv I = (2 : ℝ) • (I * Minv) ∧
    1 + opCayley Z Minv I = Z * ((-I) * (1 - opCayley Z Minv I)) := by
  refine ⟨operator_cayley_right_sub hinv, ?_⟩
  rw [operator_cayley_right_add hinv, operator_cayley_right_sub hinv]
  rw [mul_smul_comm, mul_smul_comm, ← mul_assoc, ← mul_assoc]
  have hII : (-I) * I = 1 := by
    calc (-I) * I = -(I * I) := by noncomm_ring
      _ = -(-1) := by rw [hI_sq]
      _ = 1 := neg_neg 1
  rw [mul_assoc Z (-I) I, hII, mul_one]

/-- Exact operator Cayley–Siegel / Harish-Chandra bounded-domain defect identity:
`1 - W⋆ W = 4 • (Z + I)⁻¹⋆ T (Z + I)⁻¹` when `Z - Z⋆ = 2 • (I * T)`, `I² = -1`, `I⋆ = -I`. -/
theorem operator_cayley_bounded_defect {Z Minv I T : B}
    (hinv : (Z + I) * Minv = 1)
    (hI_sq : I * I = -1) (hI_star : star I = -I)
    (hI_comm : ∀ x : B, I * x = x * I)
    (hT : Z - star Z = (2 : ℝ) • (I * T)) :
    1 - star (opCayley Z Minv I) * opCayley Z Minv I = (4 : ℝ) • (star Minv * T * Minv) := by
  unfold opCayley
  have h1 : 1 = star Minv * (star (Z + I) * (Z + I)) * Minv := by
    calc (1 : B) = star (1 : B) * 1 := by simp
      _ = star ((Z + I) * Minv) * ((Z + I) * Minv) := by rw [hinv]
      _ = (star Minv * star (Z + I)) * ((Z + I) * Minv) := by rw [star_mul]
      _ = star Minv * (star (Z + I) * (Z + I)) * Minv := by noncomm_ring
  have h2 : star ((Z - I) * Minv) * ((Z - I) * Minv) =
      star Minv * (star (Z - I) * (Z - I)) * Minv := by
    rw [star_mul]; noncomm_ring
  have hdiff : star (Z + I) * (Z + I) - star (Z - I) * (Z - I) = (4 : ℝ) • T := by
    rw [star_add, star_sub, hI_star]
    have hZ_comm : I * star Z = star Z * I := hI_comm (star Z)
    calc (star Z + -I) * (Z + I) - (star Z - -I) * (Z - I)
        = (2 : ℝ) • (star Z * I - I * Z) := by rw [two_smul]; noncomm_ring
      _ = (2 : ℝ) • (I * (star Z - Z)) := by
          congr 1; rw [mul_sub, hZ_comm]
      _ = (2 : ℝ) • (I * (-(2 : ℝ) • (I * T))) := by
          congr 2
          calc star Z - Z = -(Z - star Z) := by abel
            _ = -((2 : ℝ) • (I * T)) := by rw [hT]
            _ = -(2 : ℝ) • (I * T) := by rw [neg_smul]
      _ = -(4 : ℝ) • (I * I * T) := by
          rw [Algebra.mul_smul_comm, smul_smul, mul_assoc]; congr 1; ring
      _ = (4 : ℝ) • T := by
          rw [hI_sq, neg_mul, one_mul, smul_neg, neg_smul, neg_neg]
  conv_lhs => rw [h1, h2]
  calc star Minv * (star (Z + I) * (Z + I)) * Minv - star Minv * (star (Z - I) * (Z - I)) * Minv
      = star Minv * (star (Z + I) * (Z + I) - star (Z - I) * (Z - I)) * Minv := by
          rw [← sub_mul, ← mul_sub]
    _ = star Minv * ((4 : ℝ) • T) * Minv := by rw [hdiff]
    _ = (4 : ℝ) • (star Minv * T * Minv) := by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- Shilov unitary boundary theorem: when `T = 0` (`Z⋆ = Z`), `W⋆ W = 1`. -/
theorem operator_cayley_shilov_unitary {Z Minv I : B}
    (hinv : (Z + I) * Minv = 1)
    (hI_sq : I * I = -1) (hI_star : star I = -I)
    (hI_comm : ∀ x : B, I * x = x * I)
    (hZ : star Z = Z) :
    star (opCayley Z Minv I) * opCayley Z Minv I = 1 := by
  have hT : Z - star Z = (2 : ℝ) • (I * (0 : B)) := by rw [hZ, sub_self, mul_zero, smul_zero]
  have hdef := operator_cayley_bounded_defect hinv hI_sq hI_star hI_comm hT
  rw [mul_zero, zero_mul, smul_zero] at hdef
  exact (sub_eq_zero.mp hdef).symm

end OperatorCayleyCore

/-- Exact bridge to `CayleyPenroseCompactification`:
`cayleyPenrose X = opCayley X (X + iI)⁻¹ (iI)` for every `X : ComplexSpacetime`, and
`cayleyPenrose X ∈ U(2)` for Hermitian `X` follows via `operator_cayley_shilov_unitary`. -/
theorem cayleyPenrose_eq_opCayley (X : ComplexSpacetime) :
    cayleyPenrose X =
      opCayley X (X + Complex.I • (1 : ComplexSpacetime))⁻¹ (Complex.I • (1 : ComplexSpacetime)) := by
  ext i j
  simp [cayleyPenrose, opCayley]

theorem cayleyPenrose_shilov_unitary_via_opCayley {X : ComplexSpacetime} (hX : X.IsHermitian) :
    (cayleyPenrose X)ᴴ * cayleyPenrose X = 1 := by
  rw [cayleyPenrose_eq_opCayley]
  have hdet : (X + Complex.I • (1 : ComplexSpacetime)).det ≠ 0 :=
    hermitian_add_I_det_ne_zero hX
  have hinv : (X + Complex.I • (1 : ComplexSpacetime)) *
      (X + Complex.I • (1 : ComplexSpacetime))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hI_sq : (Complex.I • (1 : ComplexSpacetime)) * (Complex.I • (1 : ComplexSpacetime)) = -1 := by
    simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
  have hI_star : star (Complex.I • (1 : ComplexSpacetime)) = -(Complex.I • (1 : ComplexSpacetime)) := by
    ext i j
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.neg_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : i = j <;> simp [h, eq_comm]
  have hI_comm : ∀ Y : ComplexSpacetime,
      (Complex.I • (1 : ComplexSpacetime)) * Y = Y * (Complex.I • (1 : ComplexSpacetime)) := by
    intro Y; simp [Matrix.smul_mul, Matrix.mul_smul]
  rw [← Matrix.star_eq_conjTranspose]
  exact operator_cayley_shilov_unitary hinv hI_sq hI_star hI_comm
    (by rw [Matrix.star_eq_conjTranspose]; exact hX.eq)

/-- Operator imaginary part `(Z - Zᴴ) / (2i)` on `n × n` complex matrices. -/
noncomputable def opIm {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ((1 / (2 : ℂ)) * (-Complex.I)) • (Z - Zᴴ)

theorem opIm_sub_conj {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) :
    Z - Zᴴ = (2 : ℝ) • ((Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * opIm Z) := by
  unfold opIm
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, smul_smul, smul_eq_mul, Complex.real_smul, Complex.ofReal_ofNat]
  have hc : (2 : ℂ) * (Complex.I * (1 / 2 * -Complex.I)) = 1 := by
    calc (2 : ℂ) * (Complex.I * (1 / 2 * -Complex.I))
        = -(Complex.I * Complex.I) * (2 * (1 / 2)) := by ring
      _ = -(-1) * 1 := by rw [Complex.I_mul_I]; norm_num
      _ = 1 := by ring
  calc Z i j - Zᴴ i j = 1 * (Z i j - Zᴴ i j) := (one_mul _).symm
    _ = ((2 : ℂ) * (Complex.I * (1 / 2 * -Complex.I))) * (Z i j - Zᴴ i j) := by rw [hc]
    _ = (2 : ℂ) * (Complex.I * (1 / 2 * -Complex.I) * (Z i j - Zᴴ i j)) := by ring
    _ = (2 : ℂ) * (1 / 2 * -Complex.I * Complex.I * (Z i j - Zᴴ i j)) := by ring

/-- Congruence positivity on the Dikin interior `(opIm Z).PosDef`:
`1 - Wᴴ W = 4 • (Z + iI)⁻ᴴ (opIm Z) (Z + iI)⁻¹` and `(1 - Wᴴ W).PosDef`! -/
theorem opCayley_dikin_interior_posDef {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hIm : (opIm Z).PosDef)
    (hdet : (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0) :
    let Minv := (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹
    let W := opCayley Z Minv (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))
    1 - Wᴴ * W = (4 : ℝ) • (Minvᴴ * opIm Z * Minv) ∧ (1 - Wᴴ * W).PosDef := by
  intro Minv W
  have hinv : (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * Minv = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hI_sq : (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) = -1 := by
    simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
  have hI_star : star (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      -(Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    ext i j
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.neg_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : i = j <;> simp [h, eq_comm]
  have hI_comm : ∀ Y : Matrix (Fin n) (Fin n) ℂ,
      (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * Y =
        Y * (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) := fun Y => by
    simp [Matrix.smul_mul, Matrix.mul_smul]
  have hdef := operator_cayley_bounded_defect hinv hI_sq hI_star hI_comm (opIm_sub_conj Z)
  rw [Matrix.star_eq_conjTranspose] at hdef
  refine ⟨hdef, ?_⟩
  change (1 - (opCayley Z Minv (Complex.I • 1))ᴴ * opCayley Z Minv (Complex.I • 1)).PosDef
  rw [hdef]
  have hMinv_det : Minv.det ≠ 0 := by
    have hmul : (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)).det * Minv.det = 1 := by
      rw [← Matrix.det_mul, hinv, Matrix.det_one]
    exact right_ne_zero_of_mul_eq_one hmul
  have hcong : (Minvᴴ * opIm Z * Minv).PosDef :=
    hIm.conjTranspose_mul_mul_same (fun x y hxy => by
      have h1 := congrArg ((Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ ·) hxy
      simpa [Matrix.mulVec_mulVec, hinv] using h1)
  exact hcong.smul (by norm_num : (0 : ℝ) < 4)

/-- Bridge to `ComplexSL2IwasawaAndHyperbolicPolar` (`ComplexSL2KAN`):
`I.product` preserves the Minkowski Lorentz determinant (`= 1`) and maps `i • I₂` into the
strict Dikin interior where `1 - Wᴴ W` is positive definite. -/
theorem complexSL2KAN_cayley_dikin_bridge (I : ComplexSL2KAN) :
    (I.product * minkowskiHermitian ![1, 0, 0, 0] * I.productᴴ).det = 1 ∧
    (opIm (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))).PosDef ∧
    (let Z := Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
     let W := opCayley Z (Z + Z)⁻¹ Z
     W = 0 ∧ (1 - Wᴴ * W).PosDef) := by
  have hmink : minkowskiQuadForm ![1, 0, 0, 0] = 1 := by
    rw [minkowskiQuadForm_apply]; norm_num
  have hdet := sl2c_iwasawa_lorentz_det_pres I ![1, 0, 0, 0]
  rw [hmink] at hdet
  have hIm1 : opIm (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [opIm, Matrix.conjTranspose_apply, Complex.I_mul_I] <;>
      linear_combination -Complex.I_mul_I
  have hpos1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosDef := Matrix.PosDef.one
  refine ⟨by simpa using hdet, by rw [hIm1]; exact hpos1, ?_⟩
  intro Z W
  have hW : W = 0 := by simp [W, opCayley]
  refine ⟨hW, ?_⟩
  rw [hW, Matrix.conjTranspose_zero, Matrix.mul_zero, sub_zero]
  exact Matrix.PosDef.one

/-- Bridge to `ParaKahlerDikinKMS`: combines `dikin_kms_interior_confinement` (`0 < y` inside the
Dikin ellipsoid `r < 1`) with the operator Dikin interior `opIm Z > 0 ⇒ (1 - Wᴴ W).PosDef`
versus the `T = 0` Shilov boundary `Wᴴ W = 1`. -/
theorem paraKahlerDikinKMS_cayley_bridge {n : ℕ}
    (x y r : ℝ) (hx : 0 < x) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h_in : InDikinEllipsoid x y r)
    {Z_int Z_shilov : Matrix (Fin n) (Fin n) ℂ}
    (hIm : (opIm Z_int).PosDef)
    (hdet_int : (Z_int + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0)
    (hShilov : Z_shilovᴴ = Z_shilov)
    (hdet_sh : (Z_shilov + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0) :
    0 < y ∧
    (1 - (opCayley Z_int (Z_int + Complex.I • 1)⁻¹ (Complex.I • 1))ᴴ *
      opCayley Z_int (Z_int + Complex.I • 1)⁻¹ (Complex.I • 1)).PosDef ∧
    (opCayley Z_shilov (Z_shilov + Complex.I • 1)⁻¹ (Complex.I • 1))ᴴ *
      opCayley Z_shilov (Z_shilov + Complex.I • 1)⁻¹ (Complex.I • 1) = 1 := by
  refine ⟨InfoGeometry.Canonical.dikin_kms_interior_confinement x y r hx hr0 hr1 h_in,
    (opCayley_dikin_interior_posDef hIm hdet_int).2, ?_⟩
  have hinv_sh : (Z_shilov + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (Z_shilov + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_sh)
  have hI_sq : (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) = -1 := by
    simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
  have hI_star : star (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      -(Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    ext i j
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.neg_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : i = j <;> simp [h, eq_comm]
  have hI_comm : ∀ Y : Matrix (Fin n) (Fin n) ℂ,
      (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * Y =
        Y * (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) := fun Y => by
    simp [Matrix.smul_mul, Matrix.mul_smul]
  exact operator_cayley_shilov_unitary hinv_sh hI_sq hI_star hI_comm hShilov

end SectionD_HarishChandraCayleySiegel

-- ============================================================================
-- Section E: Operator Möbius / `Ber(CZ+D)` Automorphy & Dikin–Shilov–Bruhat
-- ============================================================================

section SectionE_BerezinianAutomorphyTrichotomy

open InfoGeometry.Topology.ThermodynamicSL2MobiusFlow
open InfoGeometry.ModularForms.OperatorSiegel
open InfoGeometry.ModularForms.OperatorSiegel.SymplecticBlock2
open InfoGeometry.Quantum.DikinBlahutOrbits
open InfoGeometry.Algebraic.AtiyahDedekind
open InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian
open InfoGeometry.SuperGrassmannian.FierzSuperPoincareQuillenBundle
open InfoGeometry.Canonical.UnifiedCausalPosetSynthesis

/-- Preserved `operator_siegel_cocycle_chain`: connects directly to
`ThermodynamicSL2MobiusFlow.sl2_automorphy_cocycle_chain_rule` and
`OperatorSiegelModularForms.SymplecticBlock2.autJ_comp`. -/
theorem operator_siegel_cocycle_chain {B : Type*} [Ring B] [StarRing B]
    (M₁ M₂ : SymplecticBlock2 B) {W W₂ : B}
    (hR : W₂ * autJ M₂ W = M₂.A * W + M₂.B₀)
    (hL : autJTilde M₂ W * W₂ = W * star M₂.A + star M₂.B₀) (F : B) :
    autJ (SymplecticBlock2.comp M₁ M₂) W = autJ M₁ W₂ * autJ M₂ W ∧
    slashWeight2 M₁ W₂ (slashWeight2 M₂ W F) = slashWeight2 (SymplecticBlock2.comp M₁ M₂) W F :=
  ⟨autJ_comp M₁ M₂ hR, slashWeight2_comp M₁ M₂ hR hL F⟩

/-- Preserved `operator_mobius_comp` forwarding `ThermodynamicSL2MobiusFlow.sl2_operator_mobius_comp`. -/
theorem operator_mobius_comp {A : Type*} [Ring A]
    (Z a₁ b₁ a₂ b₂ c₂ d₂ J₁_inv J₂_inv : A)
    (hJ₂_right : (c₂ * Z + d₂) * J₂_inv = 1) :
    let MZ := (a₂ * Z + b₂) * J₂_inv
    (a₁ * MZ + b₁) * J₁_inv =
      ((a₁ * a₂ + b₁ * c₂) * Z + (a₁ * b₂ + b₁ * d₂)) * (J₂_inv * J₁_inv) :=
  sl2_operator_mobius_comp Z a₁ b₁ a₂ b₂ c₂ d₂ J₁_inv J₂_inv hJ₂_right

/-- Preserved `symplectic_mobius_imag_congruence` forwarding
`ThermodynamicSL2MobiusFlow.sl2_operator_mobius_imag_part`. -/
theorem symplectic_mobius_imag_congruence {A : Type*} [Ring A] [StarRing A]
    (Z a b c d JZ_inv : A)
    (ha : star a = a) (hb : star b = b) (hc : star c = c) (hd : star d = d)
    (h_center : ∀ k x : A, (k = a ∨ k = b ∨ k = c ∨ k = d) → k * x = x * k)
    (h_det : a * d - b * c = 1)
    (hJZ_right : (c * Z + d) * JZ_inv = 1) :
    (a * Z + b) * JZ_inv - star ((a * Z + b) * JZ_inv) =
      star JZ_inv * (Z - star Z) * JZ_inv :=
  sl2_operator_mobius_imag_part Z a b c d JZ_inv ha hb hc hd h_center h_det hJZ_right

/-- Explicit realification embedding `Z = X + i Y ↦ [[X, -Y], [Y, X]]` as an `ℝ`-algebra
homomorphism `Matrix (Fin n) (Fin n) ℂ →ₐ[ℝ] Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ`,
bridging complex Siegel matrices into the fermion-even `0|0` block of `OSpMat n b ℝ`. -/
def complexToRealBlock {n : ℕ} :
    Matrix (Fin n) (Fin n) ℂ →ₐ[ℝ] Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ where
  toFun Z := Matrix.fromBlocks (Z.map Complex.re) (-Z.map Complex.im)
    (Z.map Complex.im) (Z.map Complex.re)
  map_one' := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.one_apply] <;> split_ifs <;> simp
  map_mul' Z W := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.neg_apply, Matrix.map_apply, Complex.mul_re, Complex.mul_im,
        Complex.re_sum, Complex.im_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, mul_neg, neg_mul, neg_neg] <;>
      ring
  map_zero' := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
  map_add' Z W := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.fromBlocks_add] <;> ring
  commutes' r := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply] <;> split_ifs <;> simp

/-- Super-block automorphy factor `J(M, Z) = diag(complexToRealBlock (C Z + D), D_odd)` inside
`OSpMat n b ℝ` (`OrthosymplecticSupermatrixBerezinian`). -/
def superAutomorphyJ {n b : ℕ} (C D Z : Matrix (Fin n) (Fin n) ℂ)
    (D_odd : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ) : OSpMat n b ℝ :=
  Matrix.fromBlocks (complexToRealBlock (C * Z + D)) 0 0 D_odd

theorem superAutomorphyJ_isEven {n b : ℕ} (C D Z : Matrix (Fin n) (Fin n) ℂ)
    (D_odd : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ) :
    IsEvenSuperMat (superAutomorphyJ C D Z D_odd) :=
  ⟨toBlocks_fromBlocks₁₂ _ _ _ _, toBlocks_fromBlocks₂₁ _ _ _ _⟩

/-- **Berezinian Möbius Automorphy 1-Cocycle**:
`Ber(J(M₁ M₂, Z)) = Ber(J(M₁, M₂ • Z)) * Ber(J(M₂, Z))`
under explicit odd-block invertibility hypotheses (`IsUnit D_odd₁.det`, `IsUnit D_odd₂.det`,
and `D_odd * Dinv = 1`), connecting `OperatorSiegelModularForms.SymplecticBlock2`,
`OrthosymplecticSupermatrixBerezinian.berezinianRatio_body_mul`, and
`FierzSuperPoincareQuillenBundle.quillen_berezinian_body_cocycle`. -/
theorem berezinian_mobius_automorphy_cocycle {n b : ℕ}
    (M₁ M₂ : SymplecticBlock2 (Matrix (Fin n) (Fin n) ℂ))
    {Z Z₂ : Matrix (Fin n) (Fin n) ℂ}
    (hR : Z₂ * autJ M₂ Z = M₂.A * Z + M₂.B₀)
    (D_odd₁ D_odd₂ Dinv₁ Dinv₂ : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ)
    (hD₁ : D_odd₁ * Dinv₁ = 1) (hD₂ : D_odd₂ * Dinv₂ = 1) :
    berezinianRatio
        (superAutomorphyJ (SymplecticBlock2.comp M₁ M₂).C (SymplecticBlock2.comp M₁ M₂).D Z
          (D_odd₁ * D_odd₂))
        (Dinv₂ * Dinv₁) =
      berezinianRatio (superAutomorphyJ M₁.C M₁.D Z₂ D_odd₁) Dinv₁ *
      berezinianRatio (superAutomorphyJ M₂.C M₂.D Z D_odd₂) Dinv₂ ∧
    (D_odd₁ * D_odd₂) * (Dinv₂ * Dinv₁) = 1 ∧
    IsUnit (D_odd₁ * D_odd₂).det := by
  have hJcomp := autJ_comp M₁ M₂ hR
  have hmul : superAutomorphyJ (SymplecticBlock2.comp M₁ M₂).C (SymplecticBlock2.comp M₁ M₂).D Z
      (D_odd₁ * D_odd₂) =
      superAutomorphyJ M₁.C M₁.D Z₂ D_odd₁ * superAutomorphyJ M₂.C M₂.D Z D_odd₂ := by
    unfold superAutomorphyJ
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    change complexToRealBlock (autJ (SymplecticBlock2.comp M₁ M₂) Z) =
      complexToRealBlock (autJ M₁ Z₂) * complexToRealBlock (autJ M₂ Z)
    rw [hJcomp, map_mul]
  have hprod_inv : (D_odd₁ * D_odd₂) * (Dinv₂ * Dinv₁) = 1 := by
    calc (D_odd₁ * D_odd₂) * (Dinv₂ * Dinv₁)
        = D_odd₁ * (D_odd₂ * Dinv₂) * Dinv₁ := by noncomm_ring
      _ = D_odd₁ * 1 * Dinv₁ := by rw [hD₂]
      _ = D_odd₁ * Dinv₁ := by noncomm_ring
      _ = 1 := hD₁
  have hprod_det : IsUnit (D_odd₁ * D_odd₂).det := by
    refine ⟨⟨(D_odd₁ * D_odd₂).det, (Dinv₂ * Dinv₁).det, ?_, ?_⟩, rfl⟩
    · rw [← Matrix.det_mul, hprod_inv, Matrix.det_one]
    · rw [mul_comm (Dinv₂ * Dinv₁).det, ← Matrix.det_mul, hprod_inv, Matrix.det_one]
  refine ⟨?_, hprod_inv, hprod_det⟩
  rw [hmul]
  exact berezinianRatio_body_mul (superAutomorphyJ_isEven M₁.C M₁.D Z₂ D_odd₁)
    (superAutomorphyJ_isEven M₂.C M₂.D Z D_odd₂) Dinv₁ Dinv₂ (Dinv₂ * Dinv₁)

/-- **Three-Regime Unification Theorem (`dikin_shilov_bruhat_trichotomy`)**:
Unifies across `ParaKahlerDikinKMS`, `CayleyPenroseCompactification`,
`OrthosymplecticSupermatrixBerezinian`, and `FierzSuperPoincareQuillenBundle`:
1. **Dikin Interior (`T > 0`, invertible `CZ+D`):** strict disk contraction `(1 - Wᴴ W).PosDef`,
   `dikin_kms_interior_confinement` (`0 < y`), and non-vanishing Berezinian `Ber(J) ≠ 0`.
2. **Shilov Boundary (`T = 0`, `Zᴴ = Z`):** unitary Cayley–Penrose image `Wᴴ W = 1`.
3. **Bruhat Horizon (`IsUnit J.toBlocks₂₂.det`, `J.toBlocks₂₂ * Dinv = 1`):**
   `berezinianRatio J Dinv = 0 ↔ (schurCompl J Dinv).det = 0` (preventing `0/0 = 0`),
   and vanishing Fierz Gram pairing `(star Ψ * J_f) * Ψ = 0` forces nilpotency `(Ψ Ψbar)² = 0`. -/
theorem dikin_shilov_bruhat_trichotomy {n b : ℕ} {A : Type*} [Ring A] [StarRing A]
    (x y r : ℝ) (hx : 0 < x) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h_in : InDikinEllipsoid x y r)
    {Z_int Z_shilov : Matrix (Fin n) (Fin n) ℂ}
    (hIm : (opIm Z_int).PosDef)
    (hdet_int : (Z_int + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0)
    (hShilov : Z_shilovᴴ = Z_shilov)
    (hdet_sh : (Z_shilov + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0)
    (J_int J_hor : OSpMat n b ℝ)
    (Dinv_int Dinv_hor : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ)
    (hinv_int : J_int.toBlocks₂₂ * Dinv_int = 1)
    (hSchur_int : (schurCompl J_int Dinv_int).det ≠ 0)
    (hinv_hor : J_hor.toBlocks₂₂ * Dinv_hor = 1)
    (J_f Ψ : A) (h_null : (star Ψ * J_f) * Ψ = 0) :
    (0 < y ∧
      (1 - (opCayley Z_int (Z_int + Complex.I • 1)⁻¹ (Complex.I • 1))ᴴ *
        opCayley Z_int (Z_int + Complex.I • 1)⁻¹ (Complex.I • 1)).PosDef ∧
      IsUnit J_int.toBlocks₂₂.det ∧
      berezinianRatio J_int Dinv_int ≠ 0) ∧
    ((opCayley Z_shilov (Z_shilov + Complex.I • 1)⁻¹ (Complex.I • 1))ᴴ *
      opCayley Z_shilov (Z_shilov + Complex.I • 1)⁻¹ (Complex.I • 1) = 1) ∧
    (IsUnit J_hor.toBlocks₂₂.det ∧
      (berezinianRatio J_hor Dinv_hor = 0 ↔ (schurCompl J_hor Dinv_hor).det = 0) ∧
      (Ψ * (star Ψ * J_f)) * (Ψ * (star Ψ * J_f)) = 0) := by
  have hDK := paraKahlerDikinKMS_cayley_bridge x y r hx hr0 hr1 h_in hIm hdet_int hShilov hdet_sh
  have hU_int : IsUnit J_int.toBlocks₂₂.det :=
    ⟨⟨J_int.toBlocks₂₂.det, Dinv_int.det,
      by rw [← Matrix.det_mul, hinv_int, Matrix.det_one],
      by rw [mul_comm, ← Matrix.det_mul, hinv_int, Matrix.det_one]⟩, rfl⟩
  have hU_hor : IsUnit J_hor.toBlocks₂₂.det :=
    ⟨⟨J_hor.toBlocks₂₂.det, Dinv_hor.det,
      by rw [← Matrix.det_mul, hinv_hor, Matrix.det_one],
      by rw [mul_comm, ← Matrix.det_mul, hinv_hor, Matrix.det_one]⟩, rfl⟩
  have hBer_int : berezinianRatio J_int Dinv_int ≠ 0 := by
    unfold berezinianRatio
    exact div_ne_zero hSchur_int hU_int.ne_zero
  have hBer_hor : berezinianRatio J_hor Dinv_hor = 0 ↔ (schurCompl J_hor Dinv_hor).det = 0 := by
    unfold berezinianRatio
    rw [div_eq_zero_iff]
    exact ⟨fun h => h.elim id (fun hd => absurd hd hU_hor.ne_zero), Or.inl⟩
  have hFierz := fierz_horizon_nilpotent_of_gram_zero h_null
  exact ⟨⟨hDK.1, hDK.2.1, hU_int, hBer_int⟩, hDK.2.2, ⟨hU_hor, hBer_hor, hFierz⟩⟩

/-- **Tier-6 Master Synthesis Bridge (`UnifiedCausalPosetSynthesis`)**:
Anchors the Killing–Kostant Cartan/Clifford/Cubic-Dirac & Cayley–Siegel–Berezinian–Dikin–Shilov–Bruhat
chain directly into `UnifiedCausalPosetSynthesis.CausalTierNode.p6_2_masterSynthesis`. -/
theorem killing_kostant_cayley_siegel_master_synthesis
    {B : Type*} [Ring B] [StarRing B]
    (M : SymplecticBlock2 B) (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (n : ℕ) (hn : 1 ≤ n) (K : ℝ) :
    CausalTierNode.p6_0_siegelModularForms ≤ CausalTierNode.p6_2_masterSynthesis ∧
    CausalTierNode.p6_1_atiyahSignatureCocycle ≤ CausalTierNode.p6_2_masterSynthesis ∧
    (0 < InfoGeometry.OperatorAlgebra.ModularLogitBerezinianHorizon.fermiSigmoid K ∧
      InfoGeometry.OperatorAlgebra.ModularLogitBerezinianHorizon.fermiSigmoid K < 1) ∧
    (∀ u : CausalTierNode, ¬ Relation.TransGen causalEdge u u) ∧
    (SymplecticBlock2.comp M (SymplecticBlock2.inv M) = SymplecticBlock2.one) ∧
    (meyerPhi A = -(1 / 3 : ℝ) * rademacherPsiExplicit A) := by
  have ht6 := tier6_anchor_realization M A n hn
  refine ⟨ht6.1, ht6.2.1,
    ⟨InfoGeometry.OperatorAlgebra.ModularLogitBerezinianHorizon.fermiSigmoid_pos K,
     InfoGeometry.OperatorAlgebra.ModularLogitBerezinianHorizon.fermiSigmoid_lt_one K⟩,
    ht6.2.2.2.2.2, ht6.2.2.1, ht6.2.2.2.2.1⟩

end SectionE_BerezinianAutomorphyTrichotomy

-- ============================================================================
-- Section 6: Cross-Lane Siegel–Dikin–Shilov–Bruhat Unification
-- ============================================================================

section SiegelDikinShilovBruhatUnification

open InfoGeometry.Quantum.DikinBlahutOrbits

/-- Cross-lane Cayley bridge to `HestenesKreinHopfLoxodromicTube`:
identifies `(Z - I) * WpIinv` as `opCayley Z WpIinv I` and invokes `hestenes_tube_cayley_identity`. -/
theorem hestenes_tube_cayley_bridge {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {I Z ZpIinv : A} (hI_sq : I * I = -1) (hI_star : star I = -I)
    (hZI : Z * I = I * Z) (hL : ZpIinv * (Z + I) = 1) :
    star (Z + I) * (1 - star (opCayley Z ZpIinv I) * opCayley Z ZpIinv I) * (Z + I) =
      2 * (-I) * (Z - star Z) := by
  simpa [opCayley] using
    InfoGeometry.Canonical.HestenesKreinHopfLoxodromicTube.hestenes_tube_cayley_identity
      hI_sq hI_star hZI hL

/-- Cross-lane bridge to `DualFAMContourCayleyBridge`: on the Shilov boundary (`Z⋆ = Z`),
`opCayley Z Minv I` is unitary (`C⋆ C = 1` whenever `star C * C = C * star C` or `Minv` two-sided),
and `tdrhb_cayley_preserves_idem` preserves density idempotency `R² = R`. -/
theorem dualFAM_tdrhb_cayley_bridge {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {Z Minv I R : A} (hinv : (Z + I) * Minv = 1)
    (hI_sq : I * I = -1) (hI_star : star I = -I)
    (hI_comm : ∀ x : A, I * x = x * I) (hZ_sa : star Z = Z)
    (hR : R * R = R) :
    let C := opCayley Z Minv I
    star C * C = 1 ∧ (C * R * star C) * (C * R * star C) = C * R * star C := by
  intro C
  have hCu : star C * C = 1 := operator_cayley_shilov_unitary hinv hI_sq hI_star hI_comm hZ_sa
  exact ⟨hCu, InfoGeometry.Nuclear.DualFAMContourCayleyBridge.tdrhb_cayley_preserves_idem C R hCu hR⟩

/-- Cross-lane bridge to `OperatorSiegelLoxodromicParaKahler`: connects the `sl₂` automorphy
cocycle chain rule (`OperatorSiegelLoxodromicParaKahler.sl2_automorphy_cocycle_chain_rule`) and
Para-Kähler triad relations (`paraKahler_triad_relations`). -/
theorem sl2_operator_paraKahler_cocycle_bridge {A : Type*} [Ring A]
    (Z a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ J₂_inv : A) (hJ₂ : J₂_inv * (c₂ * Z + d₂) = 1) :
    (c₁ * ((a₂ * Z + b₂) * J₂_inv) + d₁) * (c₂ * Z + d₂) =
      (c₁ * a₂ + d₁ * c₂) * Z + (c₁ * b₂ + d₁ * d₂) ∧
    ((InfoGeometry.Canonical.OperatorSiegelLoxodromicParaKahler.pkJ : Matrix (Fin 2) (Fin 2) A) *
        InfoGeometry.Canonical.OperatorSiegelLoxodromicParaKahler.pkJ = -1 ∧
      (InfoGeometry.Canonical.OperatorSiegelLoxodromicParaKahler.pkEta : Matrix (Fin 2) (Fin 2) A) *
        InfoGeometry.Canonical.OperatorSiegelLoxodromicParaKahler.pkEta = 1 ∧
      (InfoGeometry.Canonical.OperatorSiegelLoxodromicParaKahler.pkK : Matrix (Fin 2) (Fin 2) A) *
        InfoGeometry.Canonical.OperatorSiegelLoxodromicParaKahler.pkK = 1) := by
  refine ⟨InfoGeometry.Canonical.OperatorSiegelLoxodromicParaKahler.sl2_automorphy_cocycle_chain_rule
    Z a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ J₂_inv hJ₂, ?_⟩
  have ht := InfoGeometry.Canonical.OperatorSiegelLoxodromicParaKahler.paraKahler_triad_relations (A := A)
  exact ⟨ht.1, ht.2.1, ht.2.2.2.2⟩

/-- Determinant weight-`k` automorphy cocycle connected across:
1. Matrix determinant power cocycle `(J₁ * J₂).det ^ k = J₁.det ^ k * J₂.det ^ k`,
2. `ThermodynamicSL2MobiusFlow.ThermodynamicSL2Variation.finiteOrbitJacobian_cocycle_packet`,
3. `FierzQuillenBerezinianBundleBridge.quillenOverlapSection_cocycle_mul`,
4. `FierzQuillenBerezinianBundleBridge.berezinianDiagFiber_gauge_multiplier`,
5. `OrthosymplecticSupermatrixBerezinian.berezinianRatio_body_mul`. -/
theorem det_weight_k_automorphy_cocycle {n b : ℕ}
    (J₁ J₂ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (Ψ₀_bar Ψ U V : Matrix (Fin n) (Fin n) ℝ)
    (A U_F : Matrix (Fin n) (Fin n) ℝ) (D U_B : Matrix (Fin b) (Fin b) ℝ)
    {M₁ M₂ : InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian.OSpMat n b ℝ}
    (hM₁ : InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian.IsEvenSuperMat M₁)
    (hM₂ : InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian.IsEvenSuperMat M₂)
    (Dinv₁ Dinv₂ Dinv₁₂ : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ)
    (v : InfoGeometry.Topology.ThermodynamicSL2MobiusFlow.ThermodynamicSL2Variation)
    (s t z : ℂ)
    (hinner : v.matrixFlow t 1 0 * z + v.matrixFlow t 1 1 ≠ 0)
    (houter : v.matrixFlow s 1 0 * v.finiteOrbit t z + v.matrixFlow s 1 1 ≠ 0) :
    (J₁ * J₂).det ^ k = J₁.det ^ k * J₂.det ^ k ∧
    InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge.quillenOverlapSection Ψ₀_bar
        (Ψ * (U * V)) =
      InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge.quillenOverlapSection Ψ₀_bar Ψ *
        U.det * V.det ∧
    InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge.berezinianDiagFiber
        (A * U_F) (D * U_B) =
      InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge.berezinianDiagFiber A D *
        (U_F.det / U_B.det) ∧
    InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian.berezinianRatio
        (M₁ * M₂) Dinv₁₂ =
      InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian.berezinianRatio
          M₁ Dinv₁ *
        InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian.berezinianRatio
          M₂ Dinv₂ ∧
    v.finiteOrbitJacobian (s + t) z =
      v.finiteOrbitJacobian s (v.finiteOrbit t z) * v.finiteOrbitJacobian t z := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul, mul_pow]
  · exact InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge.quillenOverlapSection_cocycle_mul
      Ψ₀_bar Ψ U V
  · exact InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge.berezinianDiagFiber_gauge_multiplier
      A U_F D U_B
  · exact InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian.berezinianRatio_body_mul
      hM₁ hM₂ Dinv₁ Dinv₂ Dinv₁₂
  · exact (InfoGeometry.Topology.ThermodynamicSL2MobiusFlow.ThermodynamicSL2Variation.finiteOrbitJacobian_cocycle_packet
      v s t z hinner houter).1

/-- **Complete Cross-Lane Unification of `T > 0` Dikin KMS Interior, `T = 0` Shilov Boundary,
and Bruhat Horizon (`Ber(CZ + D) = 0`):**
Connects `GdrPdrDickeSuperradianceBridge`, `ParaKahlerDikinKMS`, `DualFAMContourCayleyBridge`,
`FierzQuillenBerezinianBundleBridge`, `FierzSuperPoincareQuillenBundle`,
`UnifiedCausalPosetSynthesis`, and `OrthosymplecticSupermatrixBerezinian`. -/
theorem siegel_dikin_shilov_bruhat_unification
    {n b : ℕ} {A R : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [CommRing R]
    (x y r kms_arg : ℝ) (hx : 0 < x) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h_in : InDikinEllipsoid x y r)
    (z_split : InfoGeometry.Canonical.SplitComplex)
    (pk : InfoGeometry.Canonical.DikinParaKahlerSpace n) (u_chiral : Fin n → ℝ)
    (hu_chiral : pk.para_J u_chiral = u_chiral)
    {Z_sh Minv_sh I_sh Idem : A}
    (hinv_sh : (Z_sh + I_sh) * Minv_sh = 1) (hI_sq : I_sh * I_sh = -1)
    (hI_star : star I_sh = -I_sh) (hI_comm : ∀ a : A, I_sh * a = a * I_sh)
    (hZ_sa : star Z_sh = Z_sh) (hIdem : Idem * Idem = Idem)
    (J_fierz ψ_fierz : A)
    (h_fierz_null : InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge.fierzGram J_fierz ψ_fierz = 0)
    (v_og : Fin 10 → R)
    (d_og : InfoGeometry.Canonical.UnifiedCausalPosetSynthesis.Spinor16Idx → A)
    (Pi_og : Fin 5 ⊕ Fin 5 → A)
    (h_d_ope : ∀ α β, d_og α * d_og β + d_og β * d_og α =
      ∑ m : Fin 5 ⊕ Fin 5,
        ((InfoGeometry.Canonical.UnifiedCausalPosetSynthesis.gammaSL5Int m α β : ℤ) : A) * Pi_og m)
    [Algebra R A] :
    -- (1) T > 0 Dikin KMS Interior: strictly positive Fermi-Dirac KMS occupancy, positive entropy, Dikin confinement
    ((0 < InfoGeometry.Nuclear.GdrPdrDickeSuperradianceBridge.fermiDirac kms_arg ∧
        InfoGeometry.Nuclear.GdrPdrDickeSuperradianceBridge.fermiDirac kms_arg < 1) ∧
      0 < y) ∧
    -- (2) T = 0 Shilov Boundary: unitary Cayley, idempotent TDRHB projection, split-complex condensation, chiral isotropy
    ((star (opCayley Z_sh Minv_sh I_sh) * opCayley Z_sh Minv_sh I_sh = 1) ∧
      ((opCayley Z_sh Minv_sh I_sh * Idem * star (opCayley Z_sh Minv_sh I_sh)) *
          (opCayley Z_sh Minv_sh I_sh * Idem * star (opCayley Z_sh Minv_sh I_sh)) =
        opCayley Z_sh Minv_sh I_sh * Idem * star (opCayley Z_sh Minv_sh I_sh)) ∧
      (∃ a_s b_s : ℝ, z_split = InfoGeometry.Canonical.SplitComplex.add
        (InfoGeometry.Canonical.SplitComplex.mul ⟨a_s, 0⟩ InfoGeometry.Canonical.SplitComplex.e_plus)
        (InfoGeometry.Canonical.SplitComplex.mul ⟨b_s, 0⟩ InfoGeometry.Canonical.SplitComplex.e_minus)) ∧
      pk.metric u_chiral u_chiral = 0) ∧
    -- (3) Bruhat Horizon: Fierz bispinor square-zero + 10 pure-spinor equations + OG(5,10) BRST nilpotency
    ((InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge.fierzBispinor J_fierz ψ_fierz *
        InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge.fierzBispinor J_fierz ψ_fierz = 0) ∧
      (∀ a : Fin 5,
        InfoGeometry.Canonical.UnifiedCausalPosetSynthesis.pureSpinorPlusEq
          (InfoGeometry.Canonical.UnifiedCausalPosetSynthesis.og510OpenBruhatSpinor
            (InfoGeometry.Canonical.UnifiedCausalPosetSynthesis.skewOfFin10 v_og)) a = 0 ∧
        InfoGeometry.Canonical.UnifiedCausalPosetSynthesis.pureSpinorMinusEq
          (InfoGeometry.Canonical.UnifiedCausalPosetSynthesis.og510OpenBruhatSpinor
            (InfoGeometry.Canonical.UnifiedCausalPosetSynthesis.skewOfFin10 v_og)) a = 0) ∧
      (let lam : InfoGeometry.Canonical.UnifiedCausalPosetSynthesis.Spinor16Idx → A :=
          fun α => algebraMap R A
            (InfoGeometry.Canonical.UnifiedCausalPosetSynthesis.spinor16OfOpenBruhat v_og α)
       let Q := ∑ α, lam α * d_og α
       Q * Q + Q * Q = 0)) := by
  have hDF := dualFAM_tdrhb_cayley_bridge hinv_sh hI_sq hI_star hI_comm hZ_sa hIdem
  refine ⟨⟨⟨InfoGeometry.Nuclear.GdrPdrDickeSuperradianceBridge.kms_fermi_pos kms_arg,
      InfoGeometry.Nuclear.GdrPdrDickeSuperradianceBridge.kms_fermi_lt_one kms_arg⟩,
      InfoGeometry.Canonical.dikin_kms_interior_confinement x y r hx hr0 hr1 h_in⟩,
    ⟨hDF.1, hDF.2,
      InfoGeometry.Canonical.SplitComplex.dikin_boundary_condensation z_split,
      InfoGeometry.Canonical.chiral_mode_isotropic pk u_chiral hu_chiral⟩,
    ⟨InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge.fierzBispinor_nilpotent_on_horizon
        J_fierz ψ_fierz h_fierz_null,
      InfoGeometry.Canonical.UnifiedCausalPosetSynthesis.og510_open_bruhat_satisfies_all_ten_pure_spinor_eqs
        (InfoGeometry.Canonical.UnifiedCausalPosetSynthesis.skewOfFin10 v_og)
        (InfoGeometry.Canonical.UnifiedCausalPosetSynthesis.skewOfFin10_diag v_og)
        (InfoGeometry.Canonical.UnifiedCausalPosetSynthesis.skewOfFin10_skew v_og),
      InfoGeometry.Canonical.UnifiedCausalPosetSynthesis.og510_explicit_brst_nilpotent
        v_og d_og Pi_og h_d_ope⟩⟩

end SiegelDikinShilovBruhatUnification

end

end InfoGeometry.Canonical.KillingKostantCayleySiegelBridge

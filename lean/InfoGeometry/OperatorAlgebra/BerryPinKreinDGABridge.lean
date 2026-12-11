/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge
import InfoGeometry.OperatorAlgebra.StarGradedBerry
import InfoGeometry.Canonical.NoncommCyclotomicGaloisBridge
import InfoGeometry.OperatorAlgebra.GrassmannFixedPointLoci
import InfoGeometry.OperatorAlgebra.PinKreinGrassmannBridge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

/-!
# Berry Connection & Curvature Under `StarGradedDGA`, `kreinAdj`, `Pin⁺`, `Pin⁻`, & `sheetSwap`

This module formalizes the `*-graded` DGA extension `StarGradedDGA` and its Grassmann–Berry
connection and curvature covariance under `kreinAdj`, `Pin⁺` (`gradeEps` / `invEpsUnit`),
`Pin⁻` (`bivectorK` / `bivectorKUnit`), and `sheetSwap` (`sheetSwapUnit`), while deduplicating all
shared primitives against:
- `SplitAtomDoubling.Basic` (`Block2`, `twisted`, `negative`, `positive`),
- `KleinCartanDeRhamArnoldBridge` (`GradedDGA`, `cartanInv`,
  `homCol`, `grassmannProjector`, `GradedDGA.grassmannConn`, `GradedDGA.curvature`,
  `GradedDGA.bianchi_identity`, `GradedDGA.grassmannConn_parallel_curvature_bianchi`,
  `GradedDGA.liftBlock2`, `grassmannProjector_idem_krein_equivariant`),
- `TomitaMobiusKreinR3Bridge` (`gradeEps`, `bivectorK`, `hermKernel`,
  `star_inv_of_selfAdjoint`, `hermKernel_diag_selfAdjoint`),
- `ChiralKreinCayleyDicksonBridge` (`sheetSwap`, `chiralDiag`),
- `NoncommCyclotomicGaloisBridge` (`invEpsUnit`, `sheetSwapUnit`),
- `GrassmannFixedPointLoci` (`negUnit`, `starUnit`),
- `PinKreinGrassmannBridge` (`kreinAdjUnit`, `grassmannProjector_neg_metric`,
  `pinPlus_action_grassmannProjector`, `pinMinus_action_grassmannProjector`,
  `pinMinus_on_canonical_krein`, `pinPlus_and_star_coincide_on_canonical_krein`), and
- `OpCDCayleyDicksonCocycle` (`mat2C_noncomm_witness`).

These statements are algebraic identities over rings and `*-rings`; they do not construct smooth
manifolds, smooth connections, or `C*`-algebraic positivity.
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.BerryPinKreinDGABridge

open Matrix
open InfoGeometry.Clifford.SplitAtomDoubling
open InfoGeometry.OperatorAlgebra.ChiralKreinCayleyDicksonBridge
open InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge
open InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge
open InfoGeometry.Canonical.NoncommCyclotomicGaloisBridge
open InfoGeometry.OperatorAlgebra.GrassmannFixedPointLoci
open InfoGeometry.OperatorAlgebra.PinKreinGrassmannBridge
open InfoGeometry.OperatorAlgebra.StarGradedBerry

/-- On `Block2 A`, the canonical generic Krein adjoint agrees with the existing
matrix-specific Krein adjoint used by the Pin action API. -/
theorem kreinAdj_block2_eq_kreinAdjUnit {A : Type*} [Ring A] [StarRing A]
    (J : (Block2 A)ˣ) (X : Block2 A) :
    InfoGeometry.OperatorAlgebra.StarGradedBerry.kreinAdj J X = kreinAdjUnit J X := by
  unfold InfoGeometry.OperatorAlgebra.StarGradedBerry.kreinAdj kreinAdjUnit
  rw [Matrix.star_eq_conjTranspose]

/-! ## Node 0: Reuse the canonical star-graded DGA and Krein-adjoint owner. -/

/-! ## Node 1 & Node 2: Grassmann–Berry Connection & Curvature Under `kreinAdj`, `Pin⁺`, `Pin⁻`, `sheetSwap` -/

section GrassmannBerryPinKrein

variable {A : Type*} [Ring A] [StarRing A]

/-- Symplectic bivector `bivectorK = !![0, 1; -1, 0]` as a unit in `(Block2 A)ˣ`
(reusing `NoncommCyclotomicGaloisBridge.{invEpsUnit, sheetSwapUnit}`). -/
def bivectorKUnit : (Block2 A)ˣ where
  val := bivectorK
  inv := -bivectorK
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [bivectorK, negative, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [bivectorK, negative, Matrix.mul_apply, Fin.sum_univ_two]

private theorem grassmannProjector_even
    (D : (A ≃+* A) × (A →+ A)) (hStar : starLaws D)
    {J : Block2 A} (hJ_even : (StarGradedDGA.liftBlock2 D).1 J = J)
    (z : A) (hz : D.1 z = z) (nU : Aˣ) (hnU : (nU : A) = hermKernel J z z) :
    (StarGradedDGA.liftBlock2 D).1 (grassmannProjector J z nU) =
      grassmannProjector J z nU := by
  have hz_star : D.1 (star z) = star z := by rw [hStar.1, hz]
  have hJ00 : D.1 (J 0 0) = J 0 0 := by
    simpa [StarGradedDGA.liftBlock2, GradedDGA.liftBlock2] using congr_fun (congr_fun hJ_even 0) 0
  have hJ01 : D.1 (J 0 1) = J 0 1 := by
    simpa [StarGradedDGA.liftBlock2, GradedDGA.liftBlock2] using congr_fun (congr_fun hJ_even 0) 1
  have hJ10 : D.1 (J 1 0) = J 1 0 := by
    simpa [StarGradedDGA.liftBlock2, GradedDGA.liftBlock2] using congr_fun (congr_fun hJ_even 1) 0
  have hJ11 : D.1 (J 1 1) = J 1 1 := by
    simpa [StarGradedDGA.liftBlock2, GradedDGA.liftBlock2] using congr_fun (congr_fun hJ_even 1) 1
  have hnU_even : D.1 (nU : A) = (nU : A) := by
    rw [hnU]
    simp [hermKernel, map_add, map_mul, hz, hz_star, hJ00, hJ01, hJ10, hJ11]
  have hnU_inv_even : D.1 (↑nU⁻¹ : A) = (↑nU⁻¹ : A) :=
    GradedDGA.ε_inv_of_even D nU hnU_even
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [StarGradedDGA.liftBlock2, GradedDGA.liftBlock2, grassmannProjector, homCol,
        RingEquiv.coe_mk, Equiv.coe_fn_mk, Matrix.map_apply, Matrix.mul_apply]
      simp [Fin.sum_univ_two, hz, hz_star, hnU_inv_even, hJ00, hJ01, hJ10, hJ11]

private theorem gradeEps_even_flat
    (D : (A ≃+* A) × (A →+ A)) (hD : GradedDGA.GradedLaws D) :
    (StarGradedDGA.liftBlock2 D).1 (gradeEps : Block2 A) = gradeEps ∧
    (StarGradedDGA.liftBlock2 D).2 (gradeEps : Block2 A) = 0 := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [StarGradedDGA.liftBlock2, GradedDGA.liftBlock2, gradeEps, twisted,
      GradedDGA.d_one D hD])

private theorem bivectorK_even_flat
    (D : (A ≃+* A) × (A →+ A)) (hD : GradedDGA.GradedLaws D) :
    (StarGradedDGA.liftBlock2 D).1 (bivectorK : Block2 A) = bivectorK ∧
    (StarGradedDGA.liftBlock2 D).2 (bivectorK : Block2 A) = 0 := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [StarGradedDGA.liftBlock2, GradedDGA.liftBlock2, bivectorK, negative,
      GradedDGA.d_one D hD])

private theorem sheetSwap_even_flat
    (D : (A ≃+* A) × (A →+ A)) (hD : GradedDGA.GradedLaws D) :
    (StarGradedDGA.liftBlock2 D).1 (sheetSwap : Block2 A) = sheetSwap ∧
    (StarGradedDGA.liftBlock2 D).2 (sheetSwap : Block2 A) = 0 := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [StarGradedDGA.liftBlock2, GradedDGA.liftBlock2, sheetSwap,
      GradedDGA.d_one D hD])

omit [StarRing A] in
private theorem h1x1_mul (a b : A) :
    (!![a] : Matrix (Fin 1) (Fin 1) A) * !![b] = !![a * b] := by
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

private theorem h1x1_conj (a : A) :
    (!![a] : Matrix (Fin 1) (Fin 1) A)ᴴ = !![star a] := by
  ext i j; fin_cases i; fin_cases j; simp

/-- **Euclidean Star Duality on `diag(1, -Ω)`**: taking the conjugate transpose `Pᴴ` flips
the metric `diag(1, -Ω) ↦ diag(1, -Ω⁻¹)` and transports `dP`, `ω`, and `F` via `star` (`ᴴ`). -/
theorem grassmannProjector_berry_euclidean_star_kreinOmega
    (D : (A ≃+* A) × (A →+ A)) (hD : GradedDGA.GradedLaws D) (hStar : starLaws D)
    (Ω : Aˣ) (hΩ : IsSelfAdjoint (Ω : A)) (hΩ_even : D.1 (Ω : A) = (Ω : A))
    (z : A) (hz : D.1 z = z)
    (nU : Aˣ) (hnU : (nU : A) = hermKernel (chiralDiag 1 (-(Ω : A))) z z) :
    let D2 := StarGradedDGA.liftBlock2 D
    let P : Block2 A := grassmannProjector (chiralDiag 1 (-(Ω : A))) z nU
    let P_dual : Block2 A :=
      grassmannProjector (chiralDiag 1 (-(↑Ω⁻¹ : A))) (-(z * (↑Ω⁻¹ : A))) (Ω⁻¹ * nU * Ω⁻¹)
    P_dual = Pᴴ ∧
    D2.2 P_dual = (D2.2 P)ᴴ ∧
    GradedDGA.grassmannConn D2 P_dual = -(GradedDGA.grassmannConn D2 P)ᴴ ∧
    GradedDGA.curvature D2 (GradedDGA.grassmannConn D2 P_dual) =
      (GradedDGA.curvature D2 (GradedDGA.grassmannConn D2 P))ᴴ := by
  intro D2 P P_dual
  set KΩ : Block2 A := chiralDiag 1 (-(Ω : A))
  set KΩinv : Block2 A := chiralDiag 1 (-(↑Ω⁻¹ : A))
  set nDual : Aˣ := Ω⁻¹ * nU * Ω⁻¹
  have hKΩ_h : KΩᴴ = KΩ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [KΩ, chiralDiag, hΩ.star_eq]
  have hKΩ_even : D2.1 KΩ = KΩ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D2, StarGradedDGA.liftBlock2, GradedDGA.liftBlock2, KΩ, chiralDiag, hΩ_even]
  have hKΩ_mul : KΩ * KΩinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [KΩ, KΩinv, chiralDiag, Matrix.mul_apply, Fin.sum_univ_two]
  have hcol : KΩ * homCol z = homCol (-(z * (↑Ω⁻¹ : A))) * !![-(Ω : A)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [KΩ, chiralDiag, homCol, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]
  have hnU_sa : IsSelfAdjoint (nU : A) := hnU.symm ▸ hermKernel_diag_selfAdjoint hKΩ_h z
  have h1nU : (!![(↑nU⁻¹ : A)] : Matrix (Fin 1) (Fin 1) A)ᴴ = !![(↑nU⁻¹ : A)] := by
    rw [h1x1_conj, star_inv_of_selfAdjoint hnU_sa]
  have h1Ω : (!![-(Ω : A)] : Matrix (Fin 1) (Fin 1) A)ᴴ = !![-(Ω : A)] := by
    rw [h1x1_conj, star_neg, hΩ.star_eq]
  have hnDual_inv : (↑nDual⁻¹ : A) = (-(Ω : A)) * (↑nU⁻¹ : A) * (-(Ω : A)) := by
    simp [nDual, _root_.mul_inv_rev, Units.val_mul, mul_assoc]
  have hdual : P_dual = Pᴴ := by
    symm
    dsimp only [P, P_dual]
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
  have hP_even : D2.1 P = P := grassmannProjector_even D hStar hKΩ_even z hz nU hnU
  have hst := StarGradedDGA.star_grassmannConn_and_curvature D2
    (StarGradedDGA.liftBlock2_gradedLaws D hD) (StarGradedDGA.liftBlock2_starLaws D hStar) P hP_even
  simp only [Matrix.star_eq_conjTranspose] at hst
  rw [← hdual] at hst
  exact ⟨hdual, hst.1, hst.2.1, hst.2.2⟩

/-- **Canonical Krein (`J = gradeEps`) `Pin⁺` vs `star` Coincidence on Berry Connection & Curvature**:
for `P = grassmannProjector gradeEps z nU` and `P_neg = grassmannProjector gradeEps (-z) nU`,
`P_neg = gradeEps * P * gradeEps = Pᴴ`, so `Pin⁺` conjugation and Hermitian adjoint coincide on `P`
and transport Berry connection and Berry curvature identically. -/
theorem grassmannProjector_berry_pinPlus_vs_star_canonical_krein
    (D : (A ≃+* A) × (A →+ A)) (hD : GradedDGA.GradedLaws D) (hStar : starLaws D)
    (z : A) (hz : D.1 z = z) (nU : Aˣ) (hnU : (nU : A) = hermKernel gradeEps z z) :
    let D2 := StarGradedDGA.liftBlock2 D
    let P : Block2 A := grassmannProjector gradeEps z nU
    let P_neg : Block2 A := grassmannProjector gradeEps (-z) nU
    (P_neg = gradeEps * P * gradeEps ∧ P_neg = Pᴴ) ∧
    (GradedDGA.grassmannConn D2 P_neg = gradeEps * GradedDGA.grassmannConn D2 P * gradeEps ∧
      GradedDGA.grassmannConn D2 P_neg = -(GradedDGA.grassmannConn D2 P)ᴴ) ∧
    (GradedDGA.curvature D2 (GradedDGA.grassmannConn D2 P_neg) =
        gradeEps * GradedDGA.curvature D2 (GradedDGA.grassmannConn D2 P) * gradeEps ∧
      GradedDGA.curvature D2 (GradedDGA.grassmannConn D2 P_neg) =
        (GradedDGA.curvature D2 (GradedDGA.grassmannConn D2 P))ᴴ) := by
  intro D2 P P_neg
  have ⟨hε_even, hε_flat⟩ := gradeEps_even_flat D hD
  have hcoinc := pinPlus_and_star_coincide_on_canonical_krein z nU hnU
  have hP_pin : P_neg = gradeEps * P * gradeEps := hcoinc.1.symm
  have hP_star : P_neg = Pᴴ := hcoinc.2.symm
  have hP_even : D2.1 P = P := grassmannProjector_even D hStar hε_even z hz nU hnU
  have hconj := InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn_conj_of_flat_even
    D2 (StarGradedDGA.liftBlock2_gradedLaws D hD) invEpsUnit hε_even hε_flat P
  have hconj' : D2.2 (gradeEps * P * gradeEps) = gradeEps * D2.2 P * gradeEps ∧
      GradedDGA.grassmannConn D2 (gradeEps * P * gradeEps) =
        gradeEps * GradedDGA.grassmannConn D2 P * gradeEps ∧
      GradedDGA.curvature D2 (GradedDGA.grassmannConn D2 (gradeEps * P * gradeEps)) =
        gradeEps * GradedDGA.curvature D2 (GradedDGA.grassmannConn D2 P) * gradeEps := by
    simpa [invEps, gradeEps] using hconj
  have hst := StarGradedDGA.star_grassmannConn_and_curvature D2
    (StarGradedDGA.liftBlock2_gradedLaws D hD) (StarGradedDGA.liftBlock2_starLaws D hStar) P hP_even
  simp only [Matrix.star_eq_conjTranspose] at hst
  change D2.2 (gradeEps * P * gradeEps) = gradeEps * D2.2 P * gradeEps ∧
    GradedDGA.grassmannConn D2 (gradeEps * P * gradeEps) =
      gradeEps * GradedDGA.grassmannConn D2 P * gradeEps ∧
    GradedDGA.curvature D2 (GradedDGA.grassmannConn D2 (gradeEps * P * gradeEps)) =
      gradeEps * GradedDGA.curvature D2 (GradedDGA.grassmannConn D2 P) * gradeEps at hconj'
  rw [← hP_pin] at hconj'
  rw [← hP_star] at hst
  exact ⟨⟨hP_pin, hP_star⟩, ⟨hconj'.2.1, hst.2.1⟩, ⟨hconj'.2.2, hst.2.2⟩⟩

/-- **Krein-Adjoint / `Pin⁻` Commutation**: `kreinAdj invEpsUnit` commutes with conjugation
by `bivectorK`, even though `bivectorK` anticommutes with `gradeEps`. -/
theorem kreinAdj_gradeEps_commutes_bivectorK (X : Block2 A) :
    InfoGeometry.OperatorAlgebra.StarGradedBerry.kreinAdj (invEpsUnit : (Block2 A)ˣ)
        (bivectorK * X * (-bivectorK)) =
      bivectorK * InfoGeometry.OperatorAlgebra.StarGradedBerry.kreinAdj
        (invEpsUnit : (Block2 A)ˣ) X * (-bivectorK) := by
  have hεK : (gradeEps : Block2 A) * bivectorK = -(bivectorK * gradeEps) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gradeEps, twisted, bivectorK, negative, Matrix.mul_apply, Fin.sum_univ_two]
  have hKε : (bivectorK : Block2 A) * gradeEps = -(gradeEps * bivectorK) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gradeEps, twisted, bivectorK, negative, Matrix.mul_apply, Fin.sum_univ_two]
  have hnegKε : (-(bivectorK : Block2 A)) * gradeEps = gradeEps * bivectorK := by
    rw [Matrix.neg_mul, hKε, neg_neg]
  have hK_h : (bivectorK : Block2 A)ᴴ = -bivectorK := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bivectorK, negative]
  unfold InfoGeometry.OperatorAlgebra.StarGradedBerry.kreinAdj
  change gradeEps * star (bivectorK * X * (-bivectorK)) * gradeEps =
    bivectorK * (gradeEps * star X * gradeEps) * (-bivectorK)
  rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose]
  calc
    gradeEps * (bivectorK * X * (-bivectorK))ᴴ * gradeEps
        = gradeEps * ((-bivectorK)ᴴ * (Xᴴ * bivectorKᴴ)) * gradeEps := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    _ = gradeEps * (bivectorK * (Xᴴ * (-bivectorK))) * gradeEps := by
            rw [Matrix.conjTranspose_neg, hK_h, neg_neg]
    _ = (gradeEps * bivectorK) * Xᴴ * ((-bivectorK) * gradeEps) := by
            simp only [Matrix.mul_assoc]
    _ = (-(bivectorK * gradeEps)) * Xᴴ * (gradeEps * bivectorK) := by
            conv_lhs => rw [hεK, hnegKε]
    _ = bivectorK * (gradeEps * Xᴴ * gradeEps) * (-bivectorK) := by noncomm_ring

/-- **Canonical Krein (`J = gradeEps`) `Pin⁻` & `sheetSwap` Berry Covariance**:
both `bivectorK` (`z ↦ -z⁻¹`) and `sheetSwap` (`z ↦ z⁻¹`) conjugate `P`, `ω`, and `F`, while
preserving `kreinAdj invEpsUnit ω = -ω`. -/
theorem grassmannProjector_berry_pinMinus_and_sheetSwap_canonical_krein
    (D : (A ≃+* A) × (A →+ A)) (hD : GradedDGA.GradedLaws D) (hStar : starLaws D)
    (z nU : Aˣ) (hz : D.1 (z : A) = (z : A))
    (hnU : (nU : A) = hermKernel gradeEps (z : A) (z : A)) :
    let D2 := StarGradedDGA.liftBlock2 D
    let nNeg : Aˣ := negUnit ((starUnit z)⁻¹ * nU * z⁻¹)
    let P : Block2 A := grassmannProjector gradeEps (z : A) nU
    let P_K : Block2 A := grassmannProjector gradeEps (-(↑z⁻¹ : A)) nNeg
    let P_S : Block2 A := grassmannProjector gradeEps (↑z⁻¹ : A) nNeg
    ((nNeg : A) = hermKernel gradeEps (-(↑z⁻¹ : A)) (-(↑z⁻¹ : A)) ∧
      P_K = bivectorK * P * (-bivectorK) ∧
      GradedDGA.grassmannConn D2 P_K =
        bivectorK * GradedDGA.grassmannConn D2 P * (-bivectorK) ∧
      GradedDGA.curvature D2 (GradedDGA.grassmannConn D2 P_K) =
        bivectorK * GradedDGA.curvature D2 (GradedDGA.grassmannConn D2 P) * (-bivectorK) ∧
      InfoGeometry.OperatorAlgebra.StarGradedBerry.kreinAdj
        (invEpsUnit : (Block2 A)ˣ) (GradedDGA.grassmannConn D2 P_K) =
        -(GradedDGA.grassmannConn D2 P_K)) ∧
    ((nNeg : A) = hermKernel gradeEps (↑z⁻¹ : A) (↑z⁻¹ : A) ∧
      P_S = sheetSwap * P * sheetSwap ∧
      GradedDGA.grassmannConn D2 P_S =
        sheetSwap * GradedDGA.grassmannConn D2 P * sheetSwap ∧
      GradedDGA.curvature D2 (GradedDGA.grassmannConn D2 P_S) =
        sheetSwap * GradedDGA.curvature D2 (GradedDGA.grassmannConn D2 P) * sheetSwap) := by
  intro D2 nNeg P P_K P_S
  have ⟨hε_even, hε_flat⟩ := gradeEps_even_flat D hD
  have ⟨hK_even, hK_flat⟩ := bivectorK_even_flat D hD
  have ⟨hS_even, hS_flat⟩ := sheetSwap_even_flat D hD
  have hpinK := pinMinus_on_canonical_krein z nU hnU
  have hnorm_K : (nNeg : A) = hermKernel gradeEps (-(↑z⁻¹ : A)) (-(↑z⁻¹ : A)) := hpinK.1
  have hP_K : P_K = bivectorK * P * (-bivectorK) := hpinK.2.symm
  have hnorm_S : (nNeg : A) = hermKernel gradeEps (↑z⁻¹ : A) (↑z⁻¹ : A) := by
    rw [hnorm_K]
    simp only [hermKernel, gradeEps, twisted, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, star_neg]
    noncomm_ring
  have hP_S : P_S = sheetSwap * P * sheetSwap :=
    (pin_spinor_anticomm_vs_projective_klein4 z nU hnU).2.2.symm
  have hconjK := InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn_conj_of_flat_even
    D2 (StarGradedDGA.liftBlock2_gradedLaws D hD) bivectorKUnit hK_even hK_flat P
  have hconjK' : D2.2 (bivectorK * P * (-bivectorK)) = bivectorK * D2.2 P * (-bivectorK) ∧
    GradedDGA.grassmannConn D2 (bivectorK * P * (-bivectorK)) =
      bivectorK * GradedDGA.grassmannConn D2 P * (-bivectorK) ∧
    GradedDGA.curvature D2 (GradedDGA.grassmannConn D2 (bivectorK * P * (-bivectorK))) =
      bivectorK * GradedDGA.curvature D2 (GradedDGA.grassmannConn D2 P) * (-bivectorK) := by
    change D2.2 (bivectorK * P * (-bivectorK)) = bivectorK * D2.2 P * (-bivectorK) ∧
      GradedDGA.grassmannConn D2 (bivectorK * P * (-bivectorK)) =
        bivectorK * GradedDGA.grassmannConn D2 P * (-bivectorK) ∧
      GradedDGA.curvature D2
        (GradedDGA.grassmannConn D2 (bivectorK * P * (-bivectorK))) =
        bivectorK * GradedDGA.curvature D2 (GradedDGA.grassmannConn D2 P) *
          (-bivectorK) at hconjK
    exact hconjK
  rw [← hP_K] at hconjK'
  have hconjS := InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge.GradedDGA.grassmannConn_conj_of_flat_even
    D2 (StarGradedDGA.liftBlock2_gradedLaws D hD) sheetSwapUnit hS_even hS_flat P
  have hconjS' : D2.2 (sheetSwap * P * sheetSwap) = sheetSwap * D2.2 P * sheetSwap ∧
    GradedDGA.grassmannConn D2 (sheetSwap * P * sheetSwap) =
      sheetSwap * GradedDGA.grassmannConn D2 P * sheetSwap ∧
    GradedDGA.curvature D2 (GradedDGA.grassmannConn D2 (sheetSwap * P * sheetSwap)) =
      sheetSwap * GradedDGA.curvature D2 (GradedDGA.grassmannConn D2 P) * sheetSwap := by
    simpa only [sheetSwapUnit_val, sheetSwapUnit_inv_val] using hconjS
  rw [← hP_S] at hconjS'
  have hε_h : (gradeEps : Block2 A)ᴴ = gradeEps := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gradeEps, twisted]
  have hω_skew : InfoGeometry.OperatorAlgebra.StarGradedBerry.kreinAdj
      (invEpsUnit : (Block2 A)ˣ) (GradedDGA.grassmannConn D2 P) =
      -(GradedDGA.grassmannConn D2 P) :=
    (grassmannProjector_berry_kreinAdj_and_bianchi D hD hStar invEpsUnit hε_h hε_even hε_flat
      (z : A) hz nU hnU).2.2.1
  have hωK_skew : InfoGeometry.OperatorAlgebra.StarGradedBerry.kreinAdj
      (invEpsUnit : (Block2 A)ˣ) (GradedDGA.grassmannConn D2 P_K) =
      -(GradedDGA.grassmannConn D2 P_K) := by
    rw [hconjK'.2.1, kreinAdj_gradeEps_commutes_bivectorK, hω_skew]
    simp
  exact ⟨⟨hnorm_K, hP_K, hconjK'.2.1, hconjK'.2.2, hωK_skew⟩,
    ⟨hnorm_S, hP_S, hconjS'.2.1, hconjS'.2.2⟩⟩

/-- **Berry Fixed-Point Loci Theorem**: fixed points of `Pin⁺` (`-z = z`), `Pin⁻` (`z² = -1`),
and `sheetSwap` (`z² = 1`) lift directly to Cartan (`cartanInv`), `bivectorK`, and `sheetSwap`
invariance of both the Grassmann–Berry connection `ω` and the Berry curvature `F`. -/
theorem grassmannProjector_berry_fixed_loci
    (D : (A ≃+* A) × (A →+ A)) (hD : GradedDGA.GradedLaws D) (hStar : starLaws D)
    (z nU : Aˣ) (hz : D.1 (z : A) = (z : A))
    (hnU : (nU : A) = hermKernel gradeEps (z : A) (z : A)) :
    let D2 := StarGradedDGA.liftBlock2 D
    let P : Block2 A := grassmannProjector gradeEps (z : A) nU
    let ω : Block2 A := GradedDGA.grassmannConn D2 P
    let F : Block2 A := GradedDGA.curvature D2 ω
    ((-(z : A) = (z : A)) → cartanInv ω = ω ∧ cartanInv F = F) ∧
    (((z : A) * (z : A) = -1) →
      bivectorK * ω * (-bivectorK) = ω ∧ bivectorK * F * (-bivectorK) = F) ∧
    (((z : A) * (z : A) = 1) →
      sheetSwap * ω * sheetSwap = ω ∧ sheetSwap * F * sheetSwap = F) := by
  intro D2 P ω F
  have hpinP := grassmannProjector_berry_pinPlus_vs_star_canonical_krein D hD hStar (z : A) hz nU hnU
  have hpinMS := grassmannProjector_berry_pinMinus_and_sheetSwap_canonical_krein D hD hStar z nU hz hnU
  refine ⟨?_, ?_, ?_⟩
  · intro hfix
    have hP : grassmannProjector gradeEps (-(z : A)) nU = P := by rw [hfix]
    refine ⟨?_, ?_⟩
    · unfold cartanInv; rw [← hpinP.2.1.1, hP]
    · unfold cartanInv; rw [← hpinP.2.2.1, hP]
  · intro hsq
    have hfix : -(↑z⁻¹ : A) = (z : A) := by
      have h1 := congr_arg ((↑z⁻¹ : A) * ·) hsq
      rw [← mul_assoc, Units.inv_mul, one_mul, mul_neg, mul_one] at h1
      exact h1.symm
    have hnEq : negUnit ((starUnit z)⁻¹ * nU * z⁻¹) = nU := by
      apply Units.ext
      rw [hpinMS.1.1, hfix, ← hnU]
    have hP : grassmannProjector gradeEps (-(↑z⁻¹ : A))
        (negUnit ((starUnit z)⁻¹ * nU * z⁻¹)) = P := by
      rw [hfix, hnEq]
    exact ⟨by rw [← hpinMS.1.2.2.1, hP], by rw [← hpinMS.1.2.2.2.1, hP]⟩
  · intro hsq
    have hfix : (↑z⁻¹ : A) = (z : A) := by
      have h1 := congr_arg ((↑z⁻¹ : A) * ·) hsq
      rw [← mul_assoc, Units.inv_mul, one_mul, mul_one] at h1
      exact h1.symm
    have hnEq : negUnit ((starUnit z)⁻¹ * nU * z⁻¹) = nU := by
      apply Units.ext
      rw [hpinMS.2.1, hfix, ← hnU]
    have hP : grassmannProjector gradeEps (↑z⁻¹ : A)
        (negUnit ((starUnit z)⁻¹ * nU * z⁻¹)) = P := by
      rw [hfix, hnEq]
    exact ⟨by rw [← hpinMS.2.2.2.1, hP], by rw [← hpinMS.2.2.2.2, hP]⟩

end GrassmannBerryPinKrein

end InfoGeometry.OperatorAlgebra.BerryPinKreinDGABridge

end

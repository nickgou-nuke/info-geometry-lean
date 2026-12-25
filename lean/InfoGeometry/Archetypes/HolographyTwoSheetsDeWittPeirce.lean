/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Twistor.RealTwistorIncidence
import InfoGeometry.Epistemology.HolographicTensorNetwork
import InfoGeometry.Canonical.ChiralStokesPauliBasis
import InfoGeometry.Krein.HestenesKreinFinite
import InfoGeometry.Categorical.TwoSheetKreinStageSystem
import InfoGeometry.Geometry.PuncturedCrossRatioDoubleCover
import InfoGeometry.Algebra.DeWittPeirceSuperalgebra
import InfoGeometry.Supergeometry.PeirceDeWittSupertraceBerezinian
import InfoGeometry.OperatorAlgebra.PeirceDefectBridge

/-!
# Archetypes 4, 5, and 6: Holography, The Two Sheets, and DeWitt–Peirce Split

This module formalizes Archetypes 4, 5, and 6 grounded directly in the
existing repository owners:

1. **Archetype 4 — Holography ("a sphere with the stars")**:
   - Real bulk spacetime points `x : Matrix (Fin 2) (Fin 2) ℝ` map injectively
     into twistor incidence subspaces `RealTwistorIncidence.incidenceSpace`
     of incident spinor stars `{(x π, π) | π ∈ ℝ²}`.
   - Two bulk points `x, y` are null-separated (`(x - y).det = 0`) if and only
     if their celestial skies share a nonzero incident twistor star
     (`celestial_sky_null_separation_iff_det_zero`).
   - Bulk operators are uniquely reconstructed from their `incidenceMap` lifts
     on the two basis stars `![1, 0]` and `![0, 1]`
     (`holographic_bulk_point_determined_by_basis_stars`).
   - Holographic isometries `W_adj * W = 1` preserve operator multiplication
     and idempotency defects under bulk-to-boundary encoding
     (`holographic_isometry_preserves_mul_and_defect`).

2. **Archetype 5 — The Two Sheets**:
   - Any associative ring equipped with anticommuting involutions `J, Σ` and
     a central inverse `inv2` of `2` induces a `ChiralPeirceSystem` via
     `PL = inv2 * (1 + Σ)` and `PR = inv2 * (1 - Σ)`
     (`cl11_induces_chiralPeirceSystem`).
   - Conjugation by `J` exchanges the two sheets `PL ↔ PR`, swaps the
     off-diagonal corners `soul_LR ↔ soul_RL`, and preserves `body`
     (`krein_swap_exchanges_sheets_and_soul_corners`).
   - Instantiating on `SheetMatrix` (`fundamentalSymmetry`, `sheetParity`,
     `(1 / 2 : ℂ) • 1`) recovers `fPlus` and `fMinus` and bridges directly to
     `TwoSheetKreinStageSystem.twoSheetKrein_peirce_spine_and_colimit_bridge`
     and `PuncturedCrossRatioDoubleCover.crossRatios_fiber` /
     `crossRatios_discriminant_eq_zero_iff`.

3. **Archetype 6 — DeWitt–Pierce Split**:
   - In any ring with `[ChiralPeirceSystem A]`, DeWitt `body` and `soul`
     coincide identically with `PeirceSpine.evenGrade S.PL` and
     `PeirceSpine.oddGrade S.PL` (`dewitt_body_eq_evenGrade`,
     `dewitt_soul_eq_oddGrade`).
   - The DeWitt pinching defect equals the square of the fermionic `soul`
     and `genV S.PL X X` (`dewitt_pinching_defect_eq_soul_sq`).
   - A constructive `Matrix (Fin 2) (Fin 2) ℚ` witness exhibits genuine
     noncommutativity between `body` and `soul` together with an oblique
     idempotent whose pinched body carries a nonzero idempotency defect
     (`dewitt_peirce_noncomm_witness_rat`).
-/

noncomputable section

namespace InfoGeometry.Archetypes.HolographyTwoSheetsDeWittPeirce

open Matrix
open InfoGeometry.Twistor
open InfoGeometry.Epistemology
open InfoGeometry.Canonical.ChiralStokesPauliBasis
open InfoGeometry.Krein.HestenesKreinFinite
open InfoGeometry.Categorical.TwoSheetKreinStageSystem
open InfoGeometry.Geometry.PuncturedCrossRatioDoubleCover
open InfoGeometry.Algebra.DeWittPeirceSuperalgebra
open InfoGeometry.Supergeometry.PeirceDeWittSupertraceBerezinian
open InfoGeometry.OperatorAlgebra.PeirceSpine
open InfoGeometry.OperatorAlgebra.PeirceDefectBridge
open InfoGeometry.Core.IdempotentGraphGrassmannian

/-! ## Archetype 4: Holography ("a sphere with the stars") -/

section Archetype4Holography

/-- Two real bulk spacetime operators `x, y : Matrix (Fin 2) (Fin 2) ℝ` are
null-separated (`(x - y).det = 0`) if and only if their celestial twistor skies
share a nonzero incident spinor star. -/
theorem celestial_sky_null_separation_iff_det_zero
    (x y : Matrix (Fin 2) (Fin 2) ℝ) :
    (∃ z : RealTwistorIncidence.Carrier (Fin 2 → ℝ) (Fin 2 → ℝ),
      z ≠ 0 ∧
      z ∈ RealTwistorIncidence.incidenceSpace x.mulVecLin ∧
      z ∈ RealTwistorIncidence.incidenceSpace y.mulVecLin) ↔
      (x - y).det = 0 := by
  rw [RealTwistorIncidence.shared_nonzero_twistor_iff x.mulVecLin y.mulVecLin]
  have hdiff : ∀ π : Fin 2 → ℝ,
      (x.mulVecLin - y.mulVecLin) π = (x - y).mulVec π := by
    intro π
    simp only [LinearMap.sub_apply, Matrix.mulVecLin_apply, Matrix.sub_mulVec]
  simp_rw [hdiff]
  exact Matrix.exists_mulVec_eq_zero_iff (M := x - y)

/-- A real bulk operator `x : Matrix (Fin 2) (Fin 2) ℝ` is uniquely determined
by the `RealTwistorIncidence.incidenceMap` lifts of the two basis stars
`![1, 0]` and `![0, 1]`. -/
theorem holographic_bulk_point_determined_by_basis_stars
    (x y : Matrix (Fin 2) (Fin 2) ℝ) :
    x = y ↔
      RealTwistorIncidence.incidenceMap x.mulVecLin ![1, 0] =
        RealTwistorIncidence.incidenceMap y.mulVecLin ![1, 0] ∧
      RealTwistorIncidence.incidenceMap x.mulVecLin ![0, 1] =
        RealTwistorIncidence.incidenceMap y.mulVecLin ![0, 1] := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    have hv0 : x *ᵥ ![1, 0] = y *ᵥ ![1, 0] := congrArg Prod.fst h0
    have hv1 : x *ᵥ ![0, 1] = y *ᵥ ![0, 1] := congrArg Prod.fst h1
    ext i j
    fin_cases j
    · have hi := congrFun hv0 i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi
    · have hi := congrFun hv1 i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi

/-- Bulk-to-boundary holographic operator encoding `A ↦ W * A * W_adj`. -/
def holographicEncode {R : Type*} [Ring R] (W W_adj A : R) : R :=
  W * A * W_adj

/-- Any holographic isometry `W_adj * W = 1` induces a multiplicative
bulk-to-boundary embedding `Phi(A) = W * A * W_adj` that commutes with the
Peirce idempotency defect `idempotencyDefect A = A * A - A`. -/
theorem holographic_isometry_preserves_mul_and_defect
    {R : Type*} [Ring R] (W W_adj A B : R) (h_iso : W_adj * W = 1) :
    holographicEncode W W_adj (A * B) =
      holographicEncode W W_adj A * holographicEncode W W_adj B ∧
    idempotencyDefect (holographicEncode W W_adj A) =
      holographicEncode W W_adj (idempotencyDefect A) := by
  have hmul : ∀ X Y : R,
      holographicEncode W W_adj (X * Y) =
        holographicEncode W W_adj X * holographicEncode W W_adj Y := by
    intro X Y
    unfold holographicEncode
    calc
      W * (X * Y) * W_adj = (W * X) * 1 * (Y * W_adj) := by
        simp only [mul_one, mul_assoc]
      _ = (W * X) * (W_adj * W) * (Y * W_adj) := by rw [h_iso]
      _ = (W * X * W_adj) * (W * Y * W_adj) := by simp only [mul_assoc]
  refine ⟨hmul A B, ?_⟩
  unfold idempotencyDefect
  rw [← hmul A A]
  unfold holographicEncode
  noncomm_ring

/-- Tie-in to `HolographicTensorNetwork`: code projector idempotency and exact
pullback reconstruction fidelity for `holographicEncode`. -/
theorem holographic_isometry_code_fidelity
    {R : Type*} [Ring R] (W W_adj O_bulk : R) (h_iso : W_adj * W = 1) :
    (W * W_adj) * (W * W_adj) = W * W_adj ∧
    W_adj * holographicEncode W W_adj O_bulk * W = O_bulk :=
  ⟨HolographicTensorNetwork.code_projector_idempotent W W_adj h_iso,
    HolographicTensorNetwork.operator_reconstruction_fidelity
      W W_adj O_bulk h_iso⟩

/-- Constructive noncommutativity witness in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem real_mat2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01

end Archetype4Holography

/-! ## Archetype 5: The Two Sheets -/

section Archetype5TwoSheets

/-- Algebraic `Cl(1,1)` data `(J, Σ, inv2)` in an associative ring `A`
canonically constructs a `ChiralPeirceSystem A` with orthogonal sheet
idempotents `PL = inv2 * (1 + Σ)` and `PR = inv2 * (1 - Σ)`. -/
@[instance_reducible]
def cl11_induces_chiralPeirceSystem {A : Type*} [Ring A]
    (J Sigma inv2 : A)
    (_hJ : J * J = 1)
    (hSigma : Sigma * Sigma = 1)
    (_hJS : J * Sigma + Sigma * J = 0)
    (h2_mul : (2 : A) * inv2 = 1)
    (h_comm : ∀ x : A, inv2 * x = x * inv2) :
    ChiralPeirceSystem A where
  PL := inv2 * (1 + Sigma)
  PR := inv2 * (1 - Sigma)
  h_PL_sq := by
    have h2 : (1 + Sigma) * (1 + Sigma) = (2 : A) * (1 + Sigma) := by
      calc
        (1 + Sigma) * (1 + Sigma) = 1 + Sigma + Sigma + Sigma * Sigma := by
          noncomm_ring
        _ = 1 + Sigma + Sigma + 1 := by rw [hSigma]
        _ = (1 + Sigma) + (1 + Sigma) := by abel
        _ = (2 : A) * (1 + Sigma) := (two_mul (1 + Sigma)).symm
    calc
      (inv2 * (1 + Sigma)) * (inv2 * (1 + Sigma)) =
          inv2 * ((1 + Sigma) * inv2) * (1 + Sigma) := by
        simp only [mul_assoc]
      _ = inv2 * (inv2 * (1 + Sigma)) * (1 + Sigma) := by
        rw [h_comm (1 + Sigma)]
      _ = inv2 * (inv2 * ((1 + Sigma) * (1 + Sigma))) := by
        simp only [mul_assoc]
      _ = inv2 * (inv2 * ((2 : A) * (1 + Sigma))) := by rw [h2]
      _ = inv2 * (((2 : A) * inv2) * (1 + Sigma)) := by
        rw [← mul_assoc inv2 (2 : A) (1 + Sigma), ← h_comm (2 : A), mul_assoc]
      _ = inv2 * (1 + Sigma) := by rw [h2_mul, one_mul]
  h_PR_sq := by
    have h2 : (1 - Sigma) * (1 - Sigma) = (2 : A) * (1 - Sigma) := by
      calc
        (1 - Sigma) * (1 - Sigma) = 1 - Sigma - Sigma + Sigma * Sigma := by
          noncomm_ring
        _ = 1 - Sigma - Sigma + 1 := by rw [hSigma]
        _ = (1 - Sigma) + (1 - Sigma) := by abel
        _ = (2 : A) * (1 - Sigma) := (two_mul (1 - Sigma)).symm
    calc
      (inv2 * (1 - Sigma)) * (inv2 * (1 - Sigma)) =
          inv2 * ((1 - Sigma) * inv2) * (1 - Sigma) := by
        simp only [mul_assoc]
      _ = inv2 * (inv2 * (1 - Sigma)) * (1 - Sigma) := by
        rw [h_comm (1 - Sigma)]
      _ = inv2 * (inv2 * ((1 - Sigma) * (1 - Sigma))) := by
        simp only [mul_assoc]
      _ = inv2 * (inv2 * ((2 : A) * (1 - Sigma))) := by rw [h2]
      _ = inv2 * (((2 : A) * inv2) * (1 - Sigma)) := by
        rw [← mul_assoc inv2 (2 : A) (1 - Sigma), ← h_comm (2 : A), mul_assoc]
      _ = inv2 * (1 - Sigma) := by rw [h2_mul, one_mul]
  h_sum := by
    calc
      inv2 * (1 + Sigma) + inv2 * (1 - Sigma) =
          inv2 * ((1 + Sigma) + (1 - Sigma)) := by rw [← mul_add]
      _ = inv2 * (2 : A) := by
        have hsum2 : (1 + Sigma) + (1 - Sigma) = (2 : A) := by
          calc
            (1 + Sigma) + (1 - Sigma) = (1 : A) + 1 := by abel
            _ = 2 := one_add_one_eq_two
        rw [hsum2]
      _ = (2 : A) * inv2 := h_comm (2 : A)
      _ = 1 := h2_mul
  h_PL_PR := by
    have hzero : (1 + Sigma) * (1 - Sigma) = 0 := by
      calc
        (1 + Sigma) * (1 - Sigma) = 1 - Sigma * Sigma := by noncomm_ring
        _ = 1 - 1 := by rw [hSigma]
        _ = 0 := sub_self 1
    calc
      (inv2 * (1 + Sigma)) * (inv2 * (1 - Sigma)) =
          inv2 * ((1 + Sigma) * inv2) * (1 - Sigma) := by
        simp only [mul_assoc]
      _ = inv2 * (inv2 * (1 + Sigma)) * (1 - Sigma) := by
        rw [h_comm (1 + Sigma)]
      _ = inv2 * (inv2 * ((1 + Sigma) * (1 - Sigma))) := by
        simp only [mul_assoc]
      _ = 0 := by rw [hzero, mul_zero, mul_zero]

/-- Under `cl11_induces_chiralPeirceSystem`, conjugation by `J` exchanges the
two sheets `PL ↔ PR`, swaps the off-diagonal corners `soul_LR ↔ soul_RL`,
and leaves `body` invariant. -/
theorem krein_swap_exchanges_sheets_and_soul_corners {A : Type*} [Ring A]
    (J Sigma inv2 X : A)
    (hJ : J * J = 1)
    (hSigma : Sigma * Sigma = 1)
    (hJS : J * Sigma + Sigma * J = 0)
    (h2_mul : (2 : A) * inv2 = 1)
    (h_comm : ∀ x : A, inv2 * x = x * inv2) :
    letI := cl11_induces_chiralPeirceSystem J Sigma inv2 hJ hSigma hJS h2_mul h_comm
    J * ChiralPeirceSystem.PL * J = ChiralPeirceSystem.PR ∧
    J * ChiralPeirceSystem.PR * J = ChiralPeirceSystem.PL ∧
    J * soul_LR X * J = soul_RL (J * X * J) ∧
    J * body X * J = body (J * X * J) := by
  let _inst : ChiralPeirceSystem A :=
    cl11_induces_chiralPeirceSystem J Sigma inv2 hJ hSigma hJS h2_mul h_comm
  have hJSigJ : J * Sigma * J = -Sigma := by
    have hneg : J * Sigma = -(Sigma * J) := eq_neg_of_add_eq_zero_left hJS
    calc
      J * Sigma * J = -(Sigma * J) * J := by rw [hneg]
      _ = -(Sigma * (J * J)) := by simp only [neg_mul, mul_assoc]
      _ = -Sigma := by rw [hJ, mul_one]
  have hJPL : J * ChiralPeirceSystem.PL * J = ChiralPeirceSystem.PR := by
    change J * (inv2 * (1 + Sigma)) * J = inv2 * (1 - Sigma)
    calc
      J * (inv2 * (1 + Sigma)) * J = (J * inv2) * (1 + Sigma) * J := by
        simp only [mul_assoc]
      _ = (inv2 * J) * (1 + Sigma) * J := by rw [← h_comm J]
      _ = inv2 * (J * (1 + Sigma) * J) := by simp only [mul_assoc]
      _ = inv2 * (J * J + J * Sigma * J) := by
        rw [mul_add, mul_one, add_mul]
      _ = inv2 * (1 - Sigma) := by rw [hJ, hJSigJ, sub_eq_add_neg]
  have hJPR : J * ChiralPeirceSystem.PR * J = ChiralPeirceSystem.PL := by
    change J * (inv2 * (1 - Sigma)) * J = inv2 * (1 + Sigma)
    calc
      J * (inv2 * (1 - Sigma)) * J = (J * inv2) * (1 - Sigma) * J := by
        simp only [mul_assoc]
      _ = (inv2 * J) * (1 - Sigma) * J := by rw [← h_comm J]
      _ = inv2 * (J * (1 - Sigma) * J) := by simp only [mul_assoc]
      _ = inv2 * (J * J - J * Sigma * J) := by
        rw [mul_sub, mul_one, sub_mul]
      _ = inv2 * (1 + Sigma) := by rw [hJ, hJSigJ, sub_neg_eq_add]
  have hConjMul : ∀ Y Z : A, J * (Y * Z) * J = (J * Y * J) * (J * Z * J) := by
    intro Y Z
    calc
      J * (Y * Z) * J = J * Y * 1 * Z * J := by
        simp only [mul_one, mul_assoc]
      _ = J * Y * (J * J) * Z * J := by rw [hJ]
      _ = (J * Y * J) * (J * Z * J) := by simp only [mul_assoc]
  have hLR : J * soul_LR X * J = soul_RL (J * X * J) := by
    unfold soul_LR soul_RL
    rw [hConjMul, hConjMul, hJPL, hJPR]
  have hBody : J * body X * J = body (J * X * J) := by
    unfold body
    rw [mul_add, add_mul, hConjMul, hConjMul, hConjMul, hConjMul,
      hJPL, hJPR, add_comm]
  exact ⟨hJPL, hJPR, hLR, hBody⟩

lemma sheetParity_sq : sheetParity * sheetParity = (1 : SheetMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sheetParity, Matrix.mul_apply, Fin.sum_univ_two]

lemma fundamentalSymmetry_anticomm_sheetParity :
    fundamentalSymmetry * sheetParity + sheetParity * fundamentalSymmetry = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fundamentalSymmetry, sheetFlip, sheetParity]

lemma two_mul_half_one :
    (2 : SheetMatrix) * ((1 / 2 : ℂ) • (1 : SheetMatrix)) = 1 := by
  rw [two_mul, ← add_smul]
  norm_num

lemma half_one_comm (X : SheetMatrix) :
    ((1 / 2 : ℂ) • (1 : SheetMatrix)) * X =
      X * ((1 / 2 : ℂ) • (1 : SheetMatrix)) := by
  rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-- Instantiation of `cl11_induces_chiralPeirceSystem` on `SheetMatrix` using
`fundamentalSymmetry`, `sheetParity`, and `(1 / 2 : ℂ) • 1`. -/
@[instance_reducible]
def sheetMatrixCl11PeirceSystem : ChiralPeirceSystem SheetMatrix :=
  cl11_induces_chiralPeirceSystem fundamentalSymmetry sheetParity
    ((1 / 2 : ℂ) • (1 : SheetMatrix))
    fundamentalSymmetry_sq sheetParity_sq
    fundamentalSymmetry_anticomm_sheetParity
    two_mul_half_one half_one_comm

theorem sheetMatrixCl11_PL_eq_fPlus :
    sheetMatrixCl11PeirceSystem.PL = fPlus := by
  change ((1 / 2 : ℂ) • (1 : SheetMatrix)) * (1 + sheetParity) = fPlus
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fPlus, uPlus, sheetIdentity, sheetParity, Matrix.mul_apply,
      Fin.sum_univ_two]

theorem sheetMatrixCl11_PR_eq_fMinus :
    sheetMatrixCl11PeirceSystem.PR = fMinus := by
  change ((1 / 2 : ℂ) • (1 : SheetMatrix)) * (1 - sheetParity) = fMinus
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fMinus, uMinus, sheetIdentity, sheetParity, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- Joint algebraic, categorical colimit, and branched double-cover bridge
for the two-sheeted `SheetMatrix` system:
1. `cl11_induces_chiralPeirceSystem` recovers `PL = fPlus` and `PR = fMinus`
   with `kreinAction` exchanging the two sheets;
2. `TwoSheetKreinStageSystem.twoSheetKrein_peirce_spine_and_colimit_bridge`
   lifts the finite sheet system to the filtered colimit `P_colim`;
3. `PuncturedCrossRatioDoubleCover` realizes the sheet-exchange fiber
   `{(z, w), (w, z)}` with ramification locus `(z - w)^2 = 0 ↔ z = w`. -/
theorem sheetMatrix_twoSheet_colimit_and_doubleCover_bridge
    (X A C : SheetMatrix)
    (X_colim A_colim C_colim :
      Module.End ℝ
        (InfoGeometry.Categorical.TwoSheetKreinFilteredColimit.Carrier
          StageFunctor))
    {K : Type*} [CommRing K] [IsDomain K] (z w : K) :
    let P_colim := twoSheetColimitEnd plusStage
    sheetMatrixCl11PeirceSystem.PL = fPlus ∧
    sheetMatrixCl11PeirceSystem.PR = fMinus ∧
    kreinAction fPlus = fMinus ∧
    (evenGrade fPlus (idempotencyDefect X) -
        idempotencyDefect (evenGrade fPlus X) = genV fPlus X X ∧
      P_colim * P_colim = P_colim ∧
      peirceCovariantDeriv P_colim A_colim C_colim
        (genV P_colim A_colim C_colim) = 0) ∧
    ({p : K × K | crossRatios p.1 p.2 = crossRatios z w} = {(z, w), (w, z)} ∧
      ((1 + (crossRatios z w).1 - (crossRatios z w).2) ^ 2 -
        4 * (crossRatios z w).1 = 0 ↔ z = w)) := by
  dsimp only
  have hBridge := twoSheetKrein_peirce_spine_and_colimit_bridge
    X A C X_colim A_colim C_colim
  have hKrein : kreinAction fPlus = fMinus := by
    change fundamentalSymmetry * (fPlus * fundamentalSymmetry) = fMinus
    rw [← mul_assoc]
    exact fundamentalSymmetry_fPlus_fundamentalSymmetry
  exact ⟨sheetMatrixCl11_PL_eq_fPlus,
    sheetMatrixCl11_PR_eq_fMinus,
    hKrein,
    ⟨hBridge.2.1, hBridge.2.2.2.2.2.1, hBridge.2.2.2.2.2.2.2⟩,
    ⟨crossRatios_fiber z w, crossRatios_discriminant_eq_zero_iff z w⟩⟩

/-- Constructive noncommutativity witness in `SheetMatrix`
(`Matrix (Fin 2) (Fin 2) ℂ`). -/
theorem sheetMatrix_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨fundamentalSymmetry, sheetParity, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp [fundamentalSymmetry, sheetFlip, sheetParity,
    Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

end Archetype5TwoSheets

/-! ## Archetype 6: DeWitt–Pierce Split -/

section Archetype6DeWittPeirce

open InfoGeometry.SuperGrassmannian.WeylBerezinian

/-- In any associative ring `A` with `[S : ChiralPeirceSystem A]`, the
DeWitt `body` projection equals `PeirceSpine.evenGrade S.PL`. -/
theorem dewitt_body_eq_evenGrade {A : Type*} [Ring A] [S : ChiralPeirceSystem A]
    (X : A) :
    body X = evenGrade S.PL X := by
  have hPR : S.PR = 1 - S.PL := eq_sub_of_add_eq' S.h_sum
  unfold body evenGrade
  rw [hPR]

/-- In any associative ring `A` with `[S : ChiralPeirceSystem A]`, the
DeWitt `soul` projection equals `PeirceSpine.oddGrade S.PL`. -/
theorem dewitt_soul_eq_oddGrade {A : Type*} [Ring A] [S : ChiralPeirceSystem A]
    (X : A) :
    soul X = oddGrade S.PL X := by
  have hPR : S.PR = 1 - S.PL := eq_sub_of_add_eq' S.h_sum
  unfold soul soul_LR soul_RL oddGrade
  rw [hPR]

/-- The DeWitt–Peirce pinching defect `body (idempotencyDefect X) -
idempotencyDefect (body X)` equals both `soul X * soul X` and `genV S.PL X X`. -/
theorem dewitt_pinching_defect_eq_soul_sq {A : Type*} [Ring A]
    [S : ChiralPeirceSystem A] (X : A) :
    body (idempotencyDefect X) - idempotencyDefect (body X) =
        soul X * soul X ∧
      soul X * soul X = genV S.PL X X := by
  have h1 := even_idempotencyDefect_sub S.PL X S.h_PL_sq
  have h2 := oddGrade_square_eq_genV S.PL X S.h_PL_sq
  rw [← dewitt_body_eq_evenGrade, ← dewitt_body_eq_evenGrade] at h1
  rw [← dewitt_soul_eq_oddGrade] at h2
  exact ⟨h1.trans h2.symm, h2⟩

/-- Constructive noncommutativity witness in `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem rat_mat2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℚ, A * B ≠ B * A := by
  refine ⟨!![1, 0; 0, 0], !![0, 1; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 1) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Constructive `Matrix (Fin 2) (Fin 2) ℚ` witness under
`mat2ChiralPeirceSystem ℚ`:
1. `body` and `soul` fail to commute (`body X * soul Y ≠ soul Y * body X`),
   with an explicit noncommuting pair `A * B ≠ B * A`;
2. An oblique idempotent `P'` (`P' * P' = P'`) yields a nonzero pinching
   defect `idempotencyDefect (body P') = -(soul P' * soul P') ≠ 0`. -/
theorem dewitt_peirce_noncomm_witness_rat :
    letI := mat2ChiralPeirceSystem ℚ
    ∃ X Y P' : Matrix (Fin 2) (Fin 2) ℚ,
      X * Y ≠ Y * X ∧
      body X * soul Y ≠ soul Y * body X ∧
      P' * P' = P' ∧
      idempotencyDefect (body P') = -(soul P' * soul P') ∧
      idempotencyDefect (body P') ≠ 0 := by
  let _inst : ChiralPeirceSystem (Matrix (Fin 2) (Fin 2) ℚ) :=
    mat2ChiralPeirceSystem ℚ
  let X : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 0]
  let Y : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
  let P' : Matrix (Fin 2) (Fin 2) ℚ := !![(1 / 2 : ℚ), 1 / 2; 1 / 2, 1 / 2]
  have hXY : X * Y ≠ Y * X := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 1) h
    norm_num [X, Y, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hBodyX : body X = X := by
    rw [mat2_body_eq_evenPart]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [evenPart, X]
  have hSoulY : soul Y = Y := by
    rw [mat2_soul_eq_oddPart]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [oddPart, Y]
  have hNoncomm : body X * soul Y ≠ soul Y * body X := by
    rw [hBodyX, hSoulY]
    exact hXY
  have hP' : P' * P' = P' := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P', Matrix.mul_apply, Fin.sum_univ_two]
  have hPinch := dewitt_pinching_defect_eq_soul_sq (A := Matrix (Fin 2) (Fin 2) ℚ) P'
  have hP'def : idempotencyDefect P' = 0 := by
    simp [idempotencyDefect, hP']
  have hDefectEq : idempotencyDefect (body P') = -(soul P' * soul P') := by
    have h := hPinch.1
    rw [hP'def] at h
    have hBody0 : body (0 : Matrix (Fin 2) (Fin 2) ℚ) = 0 := by
      simp [body]
    rw [hBody0, zero_sub] at h
    exact neg_eq_iff_eq_neg.mp h
  have hDefectNe : idempotencyDefect (body P') ≠ 0 := by
    have hBodyP' : body P' = !![(1 / 2 : ℚ), 0; 0, 1 / 2] := by
      rw [mat2_body_eq_evenPart]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [evenPart, P']
    intro hzero
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 0) hzero
    rw [idempotencyDefect, hBodyP'] at h00
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00
  exact ⟨X, Y, P', hXY, hNoncomm, hP', hDefectEq, hDefectNe⟩

end Archetype6DeWittPeirce

end InfoGeometry.Archetypes.HolographyTwoSheetsDeWittPeirce

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras
import InfoGeometry.Orthogonal.O55SubalgebraHierarchy
import InfoGeometry.Clifford.CliffordPQCayleyRotor
import InfoGeometry.Twistor.CliffordPQConformalCompactification
import InfoGeometry.Krein.DoubleRealKreinGrading
import InfoGeometry.Krein.CayleyDicksonKreinEmbeddings
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Acceptance & Integration Tests: `O(5,5)` / `Cl(5,5)`, Cayley–Hestenes Rotors,
# Conformal Compactification, `4N` Double Real Krein Grading, and Cayley–Dickson Embeddings

Black-box acceptance suite verifying every mathematical requirement in `ORIGINAL_REQUEST.md`
and `SPEC.md` across all six M1–M3 modules:
- **R1**: `Cl(5,5) ≃ M₃₂(ℝ)`, `so(5,5) ↪ Cl(5,5)`, Witt Levi `gl(5,ℝ)` 3-grading
  (`10 + 25 + 10 = 45`), `sl(3) ⊕ sl(2) ⊕ u(1)` (`12`), compact Cartan `so(5) ⊕ so(5)` (`20`)
  `⊕ p` (`25`), and all 8 entries of the embedded subalgebra hierarchy (`so(4,2) ≃ su(2,2)`
  dim 15 `⊃ iso(3,1)` dim 10 `⊃ so(3,1)` dim 6, `so(3,2) ≃ sp(4,ℝ)` dim 10 & 5-graded
  super-Poincaré bridge, `so(4,1)` dim 10, `so(3,3) ≃ sl(4,ℝ)` dim 15 & all 5 Cartan spin
  coincidences, `so(4,3)` dim 21 `⊃ G₂'` dim 14, `so(4,4)` dim 28 & `S₃` triality, and
  `SO(5,5) ⊂ E₆(6)` with `16 + 46 + 16 = 78`).
- **R2**: Generic `Cl(p,q)` rational `cayleyRotor` (`R * R̃ = 1`, even parity, `Q`-skew
  `adBivector`, `cayleyOrthogonal ∈ O(V,Q)`), simple-plane `Spin(V,Q)` membership and
  `cayleyRotor55_simple_equivariant_cayleyMat55`, unconditional `cayleyMat55_mem_O55` /
  `SO55` / `SO0_55`, `ℝ^{1,1}` conformal compactification & `ℝ^{4,2} → ℝ^{3,1}` Minkowskian
  chart, and `{det(1 + B) = 0}` Bruhat horizon witnesses contrasted with compact
  `so(5) ⊕ so(5)` invertibility.
- **R3**: Odd `sigPos = 5` obstruction (`no_orthogonal_complex_structure_55`) & `4N` double
  real Krein `(10,10)` metric, `ℤ₂ × ℤ₂` double grading `(τ₃, σ₃)` + particle–hole `Ξ`,
  `Cl(p+1,q+1) ≃ M₂(Cl(p,q)) ≃ Cl(p,q) ⊗ Cl(1,1)` with `Γ = e₊e₋`, all 5 injective
  associative embeddings (`ℝ, ℂ, ℍ, split-ℂ, ℍ' ≃ M₂(ℝ)`), non-embedding of `𝕆` and `𝕆'`
  in `Cl(5,5)`, `Cl(0,7)` (8D) / `Cl(7,0)` (16D) / `Spin(8)` triality, and `𝕆'` action on
  the 8-dimensional spinor space inside `Cl(4,4) ⊂ Cl(5,5)`.
-/

set_option autoImplicit false

namespace O55Cl55KreinCayleyAcceptanceTests

open scoped Matrix TensorProduct
open Matrix

-- ============================================================================
-- Section 0: Module-Wide Axiom & Safety Audit Across All 6 M1–M3 Modules
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras,
    `InfoGeometry.Orthogonal.O55SubalgebraHierarchy,
    `InfoGeometry.Clifford.CliffordPQCayleyRotor,
    `InfoGeometry.Twistor.CliffordPQConformalCompactification,
    `InfoGeometry.Krein.DoubleRealKreinGrading,
    `InfoGeometry.Krein.CayleyDicksonKreinEmbeddings
  ]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Required M1-M3 module not imported: {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalCount : Nat := 0
  let mut allAxioms : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !targets.contains owner then continue
    let isCtorIdxImpl := match name with
      | .str (.str _ "ctorIdx") "_impl" => name.isInternalDetail
      | _ => false
    if isCtorIdxImpl then continue
    if info.isUnsafe || info.isPartial then
      throwError "Unsafe or partial declaration detected: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    totalCount := totalCount + 1
  if totalCount == 0 then
    throwError "Zero declarations audited across M1-M3 modules"
  logInfo m!"M1_M3_AUDIT_COUNT: {totalCount}"
  logInfo m!"M1_M3_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 1: R1 — Witt Levi, Compact Cartan k ⊕ p, and Subalgebra Hierarchy
-- ============================================================================

section R1Acceptance

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Lie.Pin55NondegenerateKreinBridge
open InfoGeometry.Canonical.Orthogonal55FourComponents
open InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction
open InfoGeometry.Orthogonal.O55RelativisticSubalgebras
open InfoGeometry.Orthogonal.O55CartanClassification
open InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras
open InfoGeometry.Orthogonal.O55SubalgebraHierarchy

-- 1.1 `Cl(5,5) ≃ M₃₂(ℝ)` and injective `so(5,5) ↪ Cl(5,5)` bivector realization
noncomputable example : Cl55 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ :=
  cl55EquivMat32Bridge

example : Function.Injective so55ToCl55BivectorLieHom :=
  so55ToCl55BivectorLieHom_injective

example : Function.Injective so55ToMat32LieHom :=
  so55ToMat32LieHom_injective

example {X : Matrix (Fin 10) (Fin 10) ℝ}
    (hX : X ∈ so55KreinLieSubalgebra) (k : Fin 10) :
    ⁅InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.bivector55 X, ι55 (kreinVec55 k)⁆ =
      ∑ i : Fin 10, X i k • ι55 (kreinVec55 i) :=
  bivector55_comm_kreinVec55 hX k

-- 1.2 Witt Levi `gl(5,ℝ)` 3-grading (`10 + 25 + 10 = 45`), `sl(3)⊕sl(2)⊕u(1)` (`12`),
--     `gl(4,ℝ)` (`16`), `so(3,1)` (`6`), `so(3,2)` (`10`), and group lifts into `SO₀(5,5)`
noncomputable example : wittGrade0Subalgebra ≃ₗ⁅ℝ⁆ Matrix (Fin 5) (Fin 5) ℝ :=
  wittGrade0_equiv_gl5

noncomputable example : wittGrade0Subalgebra ≃ₗ⁅ℝ⁆ (sl5WittSubalgebra × ℝ) :=
  wittGrade0_sl5_prod_R_equiv

example : IsCompl sl5InWittGrade0.toSubmodule (Submodule.span ℝ {wittGradingInGrade0}) :=
  sl5Witt_isCompl_gradingSpan

example :
    Module.finrank ℝ so55Witt55Lie = 45 ∧
    Module.finrank ℝ wittGrade0Subalgebra +
      Module.finrank ℝ wittGradePlusSubalgebra +
      Module.finrank ℝ wittGradeMinusSubalgebra = 45 :=
  witt_three_grading_finrank

example :
    Module.finrank ℝ wittGradePlusSubalgebra = 10 ∧
    Module.finrank ℝ wittGrade0Subalgebra = 25 ∧
    Module.finrank ℝ wittGradeMinusSubalgebra = 10 :=
  ⟨finrank_wittGradePlusSubalgebra, finrank_wittGrade0Subalgebra, finrank_wittGradeMinusSubalgebra⟩

example {X Y : so55Witt55Lie}
    (hX0 : X ∈ wittGrade0Subalgebra) (hYp : Y ∈ wittGradePlusSubalgebra)
    (hYm : Y ∈ wittGradeMinusSubalgebra) :
    ⁅X, Y⁆ ∈ wittGradePlusSubalgebra ∧ ⁅X, Y⁆ ∈ wittGradeMinusSubalgebra :=
  ⟨witt_bracket_grade0_plus hX0 hYp, witt_bracket_grade0_minus hX0 hYm⟩

example {X Y : so55Witt55Lie}
    (hX : X ∈ wittGradePlusSubalgebra) (hY : Y ∈ wittGradeMinusSubalgebra) :
    ⁅X, Y⁆ ∈ wittGrade0Subalgebra :=
  witt_bracket_plus_minus hX hY

example (g : Matrix.SpecialLinearGroup (Fin 5) ℝ) :
    sl5ToO55Hom g ∈ SO0_55 :=
  sl5ToO55Hom_mem_SO0 g

example :
    Module.finrank ℝ sl5WittSubalgebra = 24 ∧
    Module.finrank ℝ gl4WittSubalgebra = 16 ∧
    Module.finrank ℝ sl3xSl2xU1Subalgebra = 12 ∧
    Module.finrank ℝ so31InWittLevi = 6 ∧
    Module.finrank ℝ so32InWittLevi = 10 :=
  ⟨finrank_sl5WittSubalgebra, finrank_gl4WittSubalgebra,
   finrank_sl3xSl2xU1Subalgebra, finrank_so31InWittLevi, finrank_so32InWittLevi⟩

example : Function.Injective su3_su2_u1_in_sl5C :=
  su3_su2_u1_in_sl5C_injective

example : Function.Injective so31ToO55Hom ∧ Function.Injective so32ToO55Hom :=
  ⟨so31ToO55Hom_injective, so32ToO55Hom_injective⟩

-- 1.3 Compactified Cartan `so(5,5) = (so(5) ⊕ so(5)) ⊕ p` (`20 + 25 = 45`),
--     `SO(4)×SO(4)` & `SO(3)×SO(3)` in `K_SO5xSO5`, and Clifford bivector realization
noncomputable example : compactKSubalgebra ≃ₗ⁅ℝ⁆ (so5Lie × so5Lie) :=
  compactK_equiv_so5_prod_so5

example :
    Module.finrank ℝ compactKSubalgebra = 20 ∧
    Module.finrank ℝ noncompactPSubmodule = 25 ∧
    IsCompl compactKSubalgebra.toSubmodule noncompactPSubmodule :=
  ⟨finrank_compactKSubalgebra, finrank_noncompactPSubmodule, cartan_kp_directSum⟩

example {X Y : so55SplitLie}
    (hXk : X ∈ compactKSubalgebra) (hYk : Y ∈ compactKSubalgebra)
    (hYp : Y ∈ noncompactPSubmodule) :
    ⁅X, Y⁆ ∈ compactKSubalgebra ∧ ⁅X, Y⁆ ∈ noncompactPSubmodule :=
  ⟨compactK_bracket_compactK hXk hYk, compactK_bracket_noncompactP hXk hYp⟩

example {X Y : so55SplitLie}
    (hX : X ∈ noncompactPSubmodule) (hY : Y ∈ noncompactPSubmodule) :
    ⁅X, Y⁆ ∈ compactKSubalgebra :=
  noncompactP_bracket_noncompactP hX hY

noncomputable example :
    (Matrix.specialOrthogonalGroup (Fin 4) ℝ × Matrix.specialOrthogonalGroup (Fin 4) ℝ) →*
      K_SO5xSO5 :=
  embedSO4xSO4_in_K

noncomputable example :
    (Matrix.specialOrthogonalGroup (Fin 3) ℝ × Matrix.specialOrthogonalGroup (Fin 3) ℝ) →*
      K_SO5xSO5 :=
  embedSO3xSO3_in_K

example : Function.Injective embedSO4xSO4_in_K ∧ Function.Injective embedSO3xSO3_in_K :=
  ⟨embedSO4xSO4_in_K_injective, embedSO3xSO3_in_K_injective⟩

noncomputable example : spacelikeBivectorSubalgebra ≃ₗ⁅ℝ⁆ so5Lie :=
  spacelikeBivector_equiv_so5

noncomputable example : timelikeBivectorSubalgebra ≃ₗ⁅ℝ⁆ so5Lie :=
  timelikeBivector_equiv_so5

example :
    Module.finrank ℝ spacelikeBivectorSubalgebra = 10 ∧
    Module.finrank ℝ timelikeBivectorSubalgebra = 10 ∧
    Module.finrank ℝ mixedBivectorSubmodule = 25 :=
  ⟨finrank_spacelikeBivectorSubalgebra, finrank_timelikeBivectorSubalgebra,
   finrank_mixedBivectorSubmodule⟩

example (X : compactKSubalgebra) (Y : noncompactPSubmodule) :
    so55ToCl55BivectorLieHom (kreinToSplitLieEquiv.symm X.1) ∈
      (spacelikeBivectorSubalgebra ⊔ timelikeBivectorSubalgebra : LieSubalgebra ℝ Cl55) ∧
    so55ToCl55BivectorLieHom (kreinToSplitLieEquiv.symm Y.1) ∈ mixedBivectorSubmodule :=
  ⟨bivector55_maps_compactK_to_spacelike_sup_timelike X,
   bivector55_maps_noncompactP_to_mixed Y⟩

example (Z : Cl55)
    (hK : Z ∈ (spacelikeBivectorSubalgebra ⊔ timelikeBivectorSubalgebra : LieSubalgebra ℝ Cl55)) :
    ∃ X : compactKSubalgebra,
      so55ToCl55BivectorLieHom (kreinToSplitLieEquiv.symm X.1) = Z :=
  bivector55_compactK_surj_spacelike_sup_timelike Z hK

example (Z : Cl55) (hP : Z ∈ mixedBivectorSubmodule) :
    ∃ Y : noncompactPSubmodule,
      so55ToCl55BivectorLieHom (kreinToSplitLieEquiv.symm Y.1) = Z :=
  bivector55_noncompactP_surj_mixed Z hP

-- 1.4 Full 8-Entry Subalgebra Hierarchy inside `so(5,5)` & `SO(5,5) ⊂ E₆(6)`
-- Entry 1: `so(4,2) ≃ su(2,2)` (dim 15) ⊃ `iso(3,1)` (dim 10) ⊃ `so(3,1)` (dim 6)
example :
    so42InSo55 ≤ so55KreinLieSubalgebra ∧
    iso13Subalgebra ≤ so42InSo55 ∧
    so13LorentzSubalgebra ≤ iso13Subalgebra ∧
    Module.finrank ℝ so42InSo55 = 15 ∧
    Module.finrank ℝ iso13Subalgebra = 10 ∧
    Module.finrank ℝ so13LorentzSubalgebra = 6 :=
  ⟨so42InSo55_le_so55, iso31_le_so42InSo55, so31_le_iso31,
   finrank_so42InSo55, finrank_iso31, finrank_so31⟩

-- Entry 2: `so(3,2) ≃ sp(4,ℝ)` (dim 10) & 5-graded super-Poincaré bridge
example {A : Type*} [Ring A]
    (F : InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame A)
    (half Θ₁ X₁ Θ₂ X₂ : A) (h2 : half + half = 1) (hcomm : ∀ Z : A, half * Z = Z * half) :
    Module.finrank ℝ so32InSo55 = 10 ∧
    Module.finrank ℝ InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.so55Submodule = 45 ∧
    (∀ k : Fin 4,
      InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.so55Q k ∈
        InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.so55Submodule ∧
      InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.so55Qb k ∈
        InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.so55Submodule) ∧
    (∀ k : Fin 6,
      InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.so55P k ∈
        InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.so55Submodule) ∧
    (F.superPoincareTrans half Θ₁ X₁ * F.superPoincareTrans half Θ₂ X₂ =
      F.superPoincareTrans half (Θ₁ + Θ₂)
        (X₁ + X₂ + half * (Θ₁ * F.P0 * Θ₂ - Θ₂ * F.P0 * Θ₁))) :=
  so32_five_graded_superPoincare_bridge F half Θ₁ X₁ Θ₂ X₂ h2 hcomm

example (X : so32InSo55)
    (half Θ₁ X₁ Θ₂ X₂ :
      InfoGeometry.Categorical.FiveGradedSuperalgebraCategory.GLThreeSector 4 2 4 ℝ)
    (h2 : half + half = 1)
    (h_comm : ∀ Z :
      InfoGeometry.Categorical.FiveGradedSuperalgebraCategory.GLThreeSector 4 2 4 ℝ,
      half * Z = Z * half) :
    (so32ToFiveGradedMap X).1 =
      so55FiveGradedTripotentFrame.gradeP2 (so32ToFiveGradedMap X).1 +
      so55FiveGradedTripotentFrame.gradeP1 (so32ToFiveGradedMap X).1 +
      so55FiveGradedTripotentFrame.grade0 (so32ToFiveGradedMap X).1 +
      so55FiveGradedTripotentFrame.gradeM1 (so32ToFiveGradedMap X).1 +
      so55FiveGradedTripotentFrame.gradeM2 (so32ToFiveGradedMap X).1 ∧
    so55FiveGradedTripotentFrame.gradeP2 (so32ToFiveGradedMap X).1 ∈
      InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.so55Submodule ∧
    so55FiveGradedTripotentFrame.gradeP1 (so32ToFiveGradedMap X).1 ∈
      InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.so55Submodule ∧
    so55FiveGradedTripotentFrame.grade0 (so32ToFiveGradedMap X).1 ∈
      InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.so55Submodule ∧
    (so55FiveGradedTripotentFrame.superPoincareTrans half Θ₁ X₁ *
        so55FiveGradedTripotentFrame.superPoincareTrans half Θ₂ X₂ =
      so55FiveGradedTripotentFrame.superPoincareTrans half (Θ₁ + Θ₂)
        (X₁ + X₂ + half * (Θ₁ * so55FiveGradedTripotentFrame.P0 * Θ₂ -
          Θ₂ * so55FiveGradedTripotentFrame.P0 * Θ₁))) :=
  so55_and_so32_five_graded_tripotent_bridge X half Θ₁ X₁ Θ₂ X₂ h2 h_comm

-- Entries 3–4 & All 5 Cartan Low-Rank Spin Coincidences:
-- `so(4,1)` (dim 10), `so(3,3) ≃ sl(4,ℝ)` (dim 15), and all 5 coincidences in `CartanLowRankSpinCoincidences`
example :
    so21InSo55 ≤ so55KreinLieSubalgebra ∧
    so41InSo55 ≤ so55KreinLieSubalgebra ∧
    so33InSo55 ≤ so55KreinLieSubalgebra ∧
    Module.finrank ℝ so21InSo55 = 3 ∧
    Module.finrank ℝ so41InSo55 = 10 ∧
    Module.finrank ℝ so33InSo55 = 15 :=
  ⟨so21InSo55_le_so55, so41InSo55_le_so55, so33InSo55_le_so55,
   finrank_so21InSo55, finrank_so41InSo55, finrank_so33InSo55⟩

noncomputable example : CartanLowRankSpinCoincidences :=
  cartanLowRankSpinCoincidences

noncomputable example :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ so21InSo55 :=
  sl2Lie_equiv_so21InSo55

noncomputable example : sl2CLieReal ≃ₗ⁅ℝ⁆ so13LorentzSubalgebra :=
  sl2cLie_equiv_so13InSo55

noncomputable example : sp4LieSubalgebra ≃ₗ⁅ℝ⁆ so32InSo55 :=
  sp4Lie_equiv_so32InSo55

noncomputable example :
    LieAlgebra.SpecialLinear.sl (Fin 4) ℝ ≃ₗ⁅ℝ⁆ so33InSo55 :=
  sl4Lie_equiv_so33InSo55

noncomputable example :
    InfoGeometry.Canonical.KillingKostantCayleySiegelBridge.su22LieSubalgebra ≃ₗ⁅ℝ⁆ so42InSo55 :=
  su22Lie_equiv_so42InSo55

noncomputable example :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta21Mat3 :=
  cartanLowRankSpinCoincidences.sl2LieEquiv

noncomputable example : sl2CLieReal ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta31Mat4 :=
  cartanLowRankSpinCoincidences.sl2cLieEquiv

noncomputable example : sp4LieSubalgebra ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta32Mat5 :=
  cartanLowRankSpinCoincidences.sp4LieEquiv

noncomputable example :
    LieAlgebra.SpecialLinear.sl (Fin 4) ℝ ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta33Mat6 :=
  cartanLowRankSpinCoincidences.sl4LieEquiv

noncomputable example :
    InfoGeometry.Canonical.KillingKostantCayleySiegelBridge.su22LieSubalgebra ≃ₗ⁅ℝ⁆
      skewAdjointMatricesLieSubalgebra eta42Mat6 :=
  cartanLowRankSpinCoincidences.su22LieEquiv

-- Entry 5–6: `G₂' ⊂ so(4,3) ⊂ so(4,4) ⊂ so(5,5)` (`14 ≤ 21 ≤ 28 ≤ 45`)
example :
    splitG2InSo43 ≤ so43InSo55 ∧
    so43InSo55 ≤ so44LeviSubalgebra ∧
    so44LeviSubalgebra ≤ so55KreinLieSubalgebra ∧
    Module.finrank ℝ splitG2InSo43 = 14 ∧
    Module.finrank ℝ so43InSo55 = 21 ∧
    Module.finrank ℝ so44LeviSubalgebra = 28 ∧
    Module.finrank ℝ so55KreinLieSubalgebra = 45 :=
  splitG2_in_so55_finrank_14

-- Entry 7: `so(4,4)` (dim 28) & `S₃` triality `(8_v, 8_s, 8_c)`
example :
    so44TrialitySigma.trans so44TrialitySigma = LieEquiv.refl ∧
    so44TrialityTau.trans (so44TrialityTau.trans so44TrialityTau) = LieEquiv.refl ∧
    so44TrialitySigma.trans (so44TrialityTau.trans so44TrialitySigma) =
      so44TrialityTau.trans so44TrialityTau :=
  trialityS3ActionOnSo44_relations

example : Module.finrank ℝ trialityFixedSo44Subalgebra = 14 :=
  finrank_trialityFixedSo44Subalgebra

example : Function.Injective so44ChiralSpinorLieHom :=
  so44ChiralSpinorLieHom_injective

example :
    ∃ (P Q : Matrix (Fin 8) (Fin 8) ℝ), P * Q = 1 ∧ Q * P = 1 ∧
      ∀ X : so44InSo55,
        let S := so44ChiralSpinorLieHom X
        so44ChiralSpinorLieHom (so44TrialitySigma X) = (P * S.2 * Q, Q * S.1 * P) :=
  so44TrialitySigma_chiral_spinor_exchange

-- Entry 8: `SO(5,5) ⊂ E₆(6)` (`16 ⊕ (45 ⊕ 1) ⊕ 16 = 78`)
example :
    Module.finrank ℝ InfoGeometry.Algebra.h3zornCubicStabilizer = 78 ∧
    Module.finrank ℝ e6GradePlusSubmodule = 16 ∧
    Module.finrank ℝ so55InE66 = 45 ∧
    Module.finrank ℝ so55PlusR_in_E66 = 46 ∧
    Module.finrank ℝ e6GradeMinusSubmodule = 16 ∧
    (e6GradePlusSubmodule ⊔ so55PlusR_in_E66.toSubmodule ⊔ e6GradeMinusSubmodule = ⊤) :=
  e6_three_grading_dimensions

example {T : InfoGeometry.Algebra.h3zornCubicStabilizer} (hT : T ∈ so55InE66)
    {x : InfoGeometry.Algebra.H3Zorn ℝ} (hx : x.α₁ = 0 ∧ x.a = 0 ∧ x.c = 0) :
    (T.1 x).α₁ = 0 ∧ (T.1 x).a = 0 ∧ (T.1 x).c = 0 :=
  so55InE66_preserves_peirce0 hT hx

example (T : so55InE66) :
    InfoGeometry.Canonical.H3ZornPeirce0SO55.InSO55BQ (peirce0Action T) :=
  so55InE66_acts_in_InSO55BQ T

noncomputable example : so55InE66 ≃ₗ⁅ℝ⁆ so55KreinLieSubalgebra :=
  so55InE66_equiv_so55Krein

end R1Acceptance

-- ============================================================================
-- Section 2: R2 — Generalized Cayley–Hestenes Rotor & Conformal Compactification
-- ============================================================================

section R2Acceptance

open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Algebra.BrauerWallPeriodicity
open InfoGeometry.Canonical.O55Representation
open InfoGeometry.Canonical.Orthogonal55FourComponents
open InfoGeometry.Lie.Pin55NondegenerateKreinBridge
open InfoGeometry.Orthogonal.O55RelativisticSubalgebras
open InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction
open InfoGeometry.Clifford.O55SymmetricBlockGrading
open InfoGeometry.Clifford.CliffordPQCayleyRotor
open InfoGeometry.Twistor.CliffordPQConformalCompactification
open InfoGeometry.Twistor
open InfoGeometry.Twistor.Cl55MinkowskiCelestialSlice
open InfoGeometry.Twistor.PenroseIncidence

-- 2.1 Generic `Cl(p,q)` rational `cayleyRotor`: `R * R̃ = 1`, even parity, `Q`-skew `adBivector`,
--     `cayleyOrthogonal ∈ O(V, Q)`
example {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)
    {B : CliffordAlgebra Q} (hB : B ∈ bivectorSubmodule Q) (hU : IsUnit (1 + B)) :
    cayleyRotor Q B * CliffordAlgebra.reverse (cayleyRotor Q B) = 1 ∧
    CliffordAlgebra.reverse (cayleyRotor Q B) * cayleyRotor Q B = 1 ∧
    cayleyRotor Q B ∈ CliffordAlgebra.evenOdd Q 0 ∧
    cayleyRotor Q B ∈ unitary (CliffordAlgebra Q) :=
  ⟨cayleyRotor_mul_reverse Q hB hU,
   reverse_mul_cayleyRotor Q hB hU,
   cayleyRotor_mem_even Q hB hU,
   cayleyRotor_mem_unitary Q hB hU⟩

example {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)
    {B : CliffordAlgebra Q} (hB : B ∈ bivectorSubmodule Q) (u v : V) :
    B * CliffordAlgebra.ι Q v - CliffordAlgebra.ι Q v * B ∈ Set.range (CliffordAlgebra.ι Q) ∧
    QuadraticMap.polar Q (adBivector Q B hB u) v +
      QuadraticMap.polar Q u (adBivector Q B hB v) = 0 :=
  ⟨ad_bivector_mem_range_iota Q hB v, adBivector_skew Q hB u v⟩

noncomputable example {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)
    {B : CliffordAlgebra Q} (hB : B ∈ bivectorSubmodule Q)
    (hU : IsUnit (1 + adBivector Q B hB)) (hUsub : IsUnit (1 - adBivector Q B hB)) :
    Q.IsometryEquiv Q :=
  cayleyOrthogonal Q (adBivector_skew Q hB) hU hUsub

-- 2.2 Simple-plane `Spin(V, Q)` membership, finite products, and `Cl(5,5)` equivariance
example {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)
    {u w : V} (huw : Q.IsOrtho u w) (hu : Q u ≠ 0) (a : ℝ)
    (hU : IsUnit (1 + a • (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q w))) :
    cayleyRotor Q (a • (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q w)) ∈ spinGroup Q :=
  cayleyRotor_simple_mem_spinGroup Q huw hu a hU

example {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)
    (rs : List (CliffordAlgebra Q)) (hrs : ∀ R ∈ rs, R ∈ spinGroup Q) :
    rs.prod ∈ spinGroup Q :=
  cayleyRotor_list_prod_mem_spinGroup Q rs hrs

example {X : Matrix (Fin 10) (Fin 10) ℝ} (hX : X ∈ so55KreinLieSubalgebra)
    {c : ℝ}
    (hc : bivector55 X * bivector55 X = c • (1 : Cl55))
    (hU : IsUnit (1 + bivector55 X)) (v : V55) :
    (1 + X).det ≠ 0 ∧
    cayleyRotor Q55 (bivector55 X) * ι55 v *
        CliffordAlgebra.reverse (cayleyRotor Q55 (bivector55 X)) =
      ι55 (v55EquivFin10.symm
        ((cayleyMat55 X * cayleyMat55 X) *ᵥ v55EquivFin10 v)) ∧
    (1 + c ≠ 0 →
      let X_cay := (2 / (1 + c)) • X
      (1 + X_cay).det ≠ 0 ∧
      cayleyRotor Q55 (bivector55 X) * ι55 v *
          CliffordAlgebra.reverse (cayleyRotor Q55 (bivector55 X)) =
        ι55 (v55EquivFin10.symm
          (cayleyMat55 X_cay *ᵥ v55EquivFin10 v))) :=
  cayleyRotor55_simple_equivariant_cayleyMat55 hX hc hU v

-- 2.3 Unconditional `cayleyMat55` into `O(5,5)`, `SO(5,5)`, and `SO₀(5,5)`
example {X : Matrix (Fin 10) (Fin 10) ℝ} (hX : X ∈ so55KreinLieSubalgebra)
    (hDet : (1 + X).det ≠ 0) :
    cayleyMat55GL hX hDet ∈ OrthogonalGroup55 ∧
    ⟨cayleyMat55GL hX hDet, cayleyMat55_mem_O55 hX hDet⟩ ∈ specialOrthogonal55 :=
  ⟨cayleyMat55_mem_O55 hX hDet, cayleyMat55_mem_SO55 hX hDet⟩

example {X : Matrix (Fin 10) (Fin 10) ℝ} (hX : X ∈ so55KreinLieSubalgebra)
    (hPath : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 + t • X).det ≠ 0) :
    ⟨cayleyMat55GL hX (by simpa [one_smul] using hPath 1 ⟨by norm_num, by norm_num⟩),
      cayleyMat55_mem_O55 hX (by simpa [one_smul] using hPath 1 ⟨by norm_num, by norm_num⟩)⟩ ∈
      SO0_55 :=
  cayleyMat55_mem_SO0_55 hX hPath

-- 2.4 `ℝ^{1,1}` conformal compactification & `ℝ^{4,2} → ℝ^{3,1}` Minkowskian chart
noncomputable example (p q : ℕ) :
    (Q_conf (realQuad p q)).IsometryEquiv (realQuad (p + 1) (q + 1)) :=
  adjoinHyperbolic_equiv_realQuad p q

example {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V) :
    Function.Injective (conformalNullEmbed Q) :=
  conformalNullEmbed_injective Q

example :
    Function.Injective minkowskiConformalChart :=
  minkowskiConformalChart_injective

noncomputable example :
    { p : TwistorSpace (realQuad 4 2) // p ∈ Set.range minkowskiConformalChart } ≃
      { V : ComplexSpacetime //
        V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ ((1 : ComplexSpacetime) - V).det ≠ 0 } :=
  twistorAffineChartEquivUnitaryChart

example (z : Minkowski13) :
    let X := minkowski13ToHermitian z
    let U := InfoGeometry.Twistor.CayleyPenroseCompactification.cayleyPenrose X
    U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    ((1 : ComplexSpacetime) - U).det ≠ 0 ∧
    InfoGeometry.Twistor.CayleyPenroseCompactification.invCayleyPenrose U = X ∧
    (U = InfoGeometry.Twistor.CayleyPenroseCompactification.cayleyPenrose
      (minkowski13ToHermitian 0) → z = 0) ∧
    (twistorAffineChartEquivUnitaryChart ⟨minkowskiConformalChart z, ⟨z, rfl⟩⟩).1 = U ∧
    (∀ V : ComplexSpacetime, V ∈ Matrix.unitaryGroup (Fin 2) ℂ →
      (((1 : ComplexSpacetime) - V).det ≠ 0 ↔
        ∃ z' : Minkowski13,
          InfoGeometry.Twistor.CayleyPenroseCompactification.cayleyPenrose
            (minkowski13ToHermitian z') = V)) ∧
    (∀ (xy : (Fin 4 → ℝ) × (Fin 2 → ℝ)) (hne : xy ≠ 0) (hnull : realQuad 4 2 xy = 0),
      twistorMk (realQuad 4 2) xy hne hnull ∉ Set.range minkowskiConformalChart ↔
        xy.1 0 + xy.2 0 = 0) ∧
    (∀ V : ComplexSpacetime,
      ((1 : ComplexSpacetime) - V).det = 0 ↔
        ∃ π : Fin 2 → ℂ, π ≠ 0 ∧ V *ᵥ π = π) :=
  minkowskiConformal_cayleyPenrose_bridge z

-- 2.5 Bruhat / Cayley horizon `{det(1 + B) = 0}` vs compact `so(5) ⊕ so(5)` regularity
example {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V) {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℝ) (hDet : (1 + X).det ≠ 0) :
    let U := (1 - X) * (1 + X)⁻¹
    1 + U = (2 : ℝ) • (1 + X)⁻¹ ∧
    U ∉ cayleySingularityLocus n ∧
    (∀ (v : V) (u w : ℝ) (hne : (v, u, w) ≠ (0 : AdjoinHyperbolic V))
        (hnull : Q_conf Q (v, u, w) = 0),
      (twistorMk (Q_conf Q) (v, u, w) hne hnull ∉ Set.range (conformalNullEmbed Q) ↔ u = 0) ∧
      (u = 0 → Q v = 0)) ∧
    (∀ v : V,
      twistorMk (Q_conf Q) (v, -Q v, 1)
          (fun h => by
            have h2 := congrArg (fun z : AdjoinHyperbolic V => z.2.2) h
            norm_num at h2)
          (by simp [Q_conf_apply, mul_comm]) ∉ Set.range (conformalNullEmbed Q) ↔ Q v = 0) :=
  cayley_horizon_corresponds_to_quadric_infinity Q X hDet

example :
    (∃ X ∈ so55KreinLieSubalgebra, (1 + X).det = 0) ∧
    (∃ U ∈ OrthogonalGroup55, ((U : GL10) : O55Matrix) ∈ cayleySingularityLocus 10) :=
  ⟨exists_so55_cayley_horizon_witness, exists_O55_cayley_horizon_witness⟩

example :
    let X : Matrix (Fin 10) (Fin 10) ℝ := (2 : ℝ) • splitHorizonLieGen
    let U : Matrix (Fin 10) (Fin 10) ℝ := (1 - X) * (1 + X)⁻¹
    X ∈ so55KreinLieSubalgebra ∧
    (1 + (1 / 2 : ℝ) • X).det = 0 ∧
    (1 + X).det ≠ 0 ∧
    U.det = 1 ∧
    ∃ g : OrthogonalGroup55,
      ((g : GL10) : O55Matrix) = U ∧
      g ∈ specialOrthogonal55 ∧
      (block11 g).det = -5 / 3 ∧
      (block11 g).det < 0 ∧
      g ∉ SO0_55 :=
  splitHorizon_path_crosses_to_other_SO_component

noncomputable example :
    ∀ {X : InfoGeometry.Clifford.O55SymmetricBlockGrading.Mat55},
      InfoGeometry.Clifford.O55SymmetricBlockGrading.IsO55Even X → 0 < (1 + X).det :=
  @compact_so5xso5_cayley_invertible

end R2Acceptance

-- ============================================================================
-- Section 3: R3 — `4N` Double Real Krein Space, `ℤ₂ × ℤ₂` Grading, & Cayley–Dickson
-- ============================================================================

section R3Acceptance

open InfoGeometry.Algebra.BrauerWallPeriodicity
open InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction
open InfoGeometry.Clifford.O55SymmetricBlockGrading
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Algebra
open InfoGeometry.Algebra.CliffordCl8SpinorTriality
open InfoGeometry.Lie.KreinCl44TrialityBottCayleyClosure
open InfoGeometry.Krein.DoubleRealKreinGrading
open InfoGeometry.Krein.CayleyDicksonKreinEmbeddings
open InfoGeometry.Algebra.PauliQuaternionSplitComparison
open InfoGeometry.Canonical.SplitOctonionParaKahlerNullCone
open InfoGeometry.Canonical.SplitOctonionClifford33Soldering
open InfoGeometry.Canonical.SplitOctonionJordanWignerIntertwiner
open InfoGeometry.Canonical.MajoranaEightByEightJW

-- 3.1 Odd `sigPos = 5` obstruction & `(10,10)` doubled real Krein metric on `ℝ^{20}`
example :
    (¬ ∃ J : Mat55, Jᵀ * splitMetric * J = splitMetric ∧ J * J = -1) ∧
    sigPos (LinearMap.BilinMap.toQuadraticMap (doubledKreinBilin 5 5)) = 10 ∧
    Even (sigPos (LinearMap.BilinMap.toQuadraticMap (doubledKreinBilin 5 5))) ∧
    2 * (5 + 5) = 20 ∧ 2 * (5 + 5) ≠ 32 ∧
    (doubledComplexJ 10 * doubledComplexJ 10 = -1) ∧
    ((doubledComplexJ 10)ᵀ * doubledKreinMetric 5 5 * doubledComplexJ 10 =
      doubledKreinMetric 5 5) :=
  parity_forcing_55_vs_doubled_krein

-- 3.2 `ℤ₂ × ℤ₂` double grading `(τ₃, σ₃)`, particle–hole `Ξ`, and rotor coexistence
example (N : ℕ) :
    tau3Mat (N + 1) ^ 2 = -1 ∧
    sigma3Mat (N + 1) ^ 2 = 1 ∧
    tau3Mat (N + 1) * sigma3Mat (N + 1) = sigma3Mat (N + 1) * tau3Mat (N + 1) :=
  z2_z2_grading_laws N

example (N : ℕ) :
    particleHoleXi N * particleHoleXi N = 1 ∧
    particleHoleXi N * tau3Mat N + tau3Mat N * particleHoleXi N = 0 ∧
    particleHoleXi N * sigma3Mat N = sigma3Mat N * particleHoleXi N :=
  ⟨particleHoleXi_sq N, particleHoleXi_anticomm_tau3Mat N, particleHoleXi_comm_sigma3Mat N⟩

example (N : ℕ)
    {B inv1pB : KreinMat4N (N + 1)}
    (h_skew : sigma3Mat (N + 1) * B + Bᵀ * sigma3Mat (N + 1) = 0)
    (h_comm : tau3Mat (N + 1) * B = B * tau3Mat (N + 1))
    (hL : inv1pB * (1 + B) = 1) (hR : (1 + B) * inv1pB = 1) :
    (InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge.cayley B inv1pB)ᵀ *
        sigma3Mat (N + 1) *
        InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge.cayley B inv1pB =
      sigma3Mat (N + 1) ∧
    tau3Mat (N + 1) * InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge.cayley B inv1pB =
      InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge.cayley B inv1pB * tau3Mat (N + 1) :=
  coexistence_krein_cayley_rotor N h_skew h_comm hL hR

-- 3.3 `Cl(p+1, q+1) ≃ M₂(Cl(p,q)) ≃ Cl(p,q) ⊗ Cl(1,1)` with `Γ = e₊e₋`
noncomputable example (p q : ℕ) :
    ClPQ (p + 1) (q + 1) ≃ₐ[ℝ] ClPQ p q ⊗[ℝ] ClPQ 1 1 :=
  clPQ_succ_succ_equiv_tensor p q

example :
    cl11VolumeGamma ^ 2 = 1 ∧
    cl11VolumeGamma * cl11PosGen + cl11PosGen * cl11VolumeGamma = 0 ∧
    cl11VolumeGamma * cl11NegGen + cl11NegGen * cl11VolumeGamma = 0 :=
  ⟨cl11VolumeGamma_sq, cl11VolumeGamma_anticomm.1, cl11VolumeGamma_anticomm.2⟩

example (p q : ℕ) :
    clPQ_succ_succ_equiv_tensor p q
      (CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (Pi.single 0 (1 : ℝ), 0) *
        CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (0, Pi.single 0 (1 : ℝ))) =
      (1 : ClPQ p q) ⊗ₜ[ℝ] cl11VolumeGamma :=
  clPQ_succ_succ_equiv_tensor_gamma p q

example :
    Module.finrank ℝ (ClPQ 5 5) = 32 ^ 2 ∧
    Module.finrank ℝ (ClPQ 4 4 ⊗[ℝ] ClPQ 1 1) = 32 ^ 2 ∧
    4 * 8 = 32 ∧
    Nonempty (ClPQ 5 5 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ) ∧
    Nonempty (ClPQ 5 5 ≃ₐ[ℝ] ClPQ 4 4 ⊗[ℝ] ClPQ 1 1) ∧
    Nonempty (GradedAlgEquiv (clPQGraded 5 5) ((superMatAlg 1 1).koszulTensor (clPQGraded 4 4))) :=
  cl55_koszul_and_ungraded_periodicity

-- 3.4 All 5 injective associative embeddings (`ℝ, ℂ, ℍ, split-ℂ, ℍ' ≃ M₂(ℝ)`) & `K`-compatibility
example (N : ℕ) :
    Function.Injective (embedRealInKrein4N N) ∧
    Function.Injective (embedComplexInKrein4N N) ∧
    Function.Injective (embedQuaternionInKrein4N N) ∧
    Function.Injective (embedSplitComplexInKrein4N N) ∧
    Function.Injective (embedSplitQuaternionInKrein4N N) :=
  ⟨embedRealInKrein4N_injective N,
   embedComplexInKrein4N_injective N,
   embedQuaternionInKrein4N_injective N,
   embedSplitComplexInKrein4N_injective N,
   embedSplitQuaternionInKrein4N_injective N⟩

example (N : ℕ) (x : ℝ × ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    sigma3Mat (N + 1) * embedSplitComplexInKrein4N N x * sigma3Mat (N + 1) =
      embedSplitComplexInKrein4N N (x.2, x.1) ∧
    sigma3Mat (N + 1) * (embedSplitQuaternionInKrein4N N X)ᵀ * sigma3Mat (N + 1) =
      embedSplitQuaternionInKrein4N N
        (SplitQuaternionMatrices.sqK * Xᵀ * SplitQuaternionMatrices.sqK) :=
  ⟨embedSplitComplexInKrein4N_K_conj N x, embedSplitQuaternionInKrein4N_kreinAdjoint N X⟩

example (N : ℕ) :
    (embedQuaternionInKrein4N N ⟨0, 1, 0, 0⟩ ^ 2 = -1 ∧
     embedQuaternionInKrein4N N ⟨0, 0, 1, 0⟩ ^ 2 = -1 ∧
     embedQuaternionInKrein4N N ⟨0, 0, 0, 1⟩ ^ 2 = -1) ∧
    (embedSplitQuaternionInKrein4N N SplitQuaternionMatrices.sqI ^ 2 = -1 ∧
     embedSplitQuaternionInKrein4N N SplitQuaternionMatrices.sqJ ^ 2 = 1 ∧
     embedSplitQuaternionInKrein4N N SplitQuaternionMatrices.sqK ^ 2 = 1) ∧
    (quatI * quatI = -1 ∧ quatJ * quatJ = -1 ∧ quatK * quatK = -1) :=
  compact_vs_split_quaternion_in_krein4N N

-- 3.5 Non-associativity and non-embedding of `𝕆` and `𝕆'` in `Cl(5,5)`
example :
    ∃ x y z : CompactOctonion ℝ,
      CompactOctonion.mul (CompactOctonion.mul x y) z ≠
        CompactOctonion.mul x (CompactOctonion.mul y z) :=
  compactOctonion_nonassociative_witness

example (f : CompactOctonion ℝ → Cl55)
    (hmul : ∀ x y : CompactOctonion ℝ, f (CompactOctonion.mul x y) = f x * f y) :
    ¬ Function.Injective f :=
  no_associative_embedding_compactOctonion_cl55 f hmul

example :
    ∃ x y z : ZornVectorMatrix ℝ,
      ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) z ≠
        ZornVectorMatrix.mul x (ZornVectorMatrix.mul y z) :=
  zornVectorMatrix_nonassociative_witness

example (f : ZornVectorMatrix ℝ → Cl55)
    (hmul : ∀ x y : ZornVectorMatrix ℝ, f (ZornVectorMatrix.mul x y) = f x * f y) :
    ¬ Function.Injective f :=
  no_associative_embedding_zornVectorMatrix_cl55 f hmul

example :
    ¬ ∃ φ : ZornMatrix ℝ → Cl55,
        Function.Injective φ ∧ (∀ x y : ZornMatrix ℝ, φ (x * y) = φ x * φ y) :=
  no_associative_embedding_splitOctonion_cl55

-- 3.6 `Cl(0,7)` (8D), `Cl(7,0)` (16D), `Spin(8)` triality, and `𝕆'` 8D spinor action in `Cl(4,4) ⊂ Cl(5,5)`
noncomputable example : ClPQ 0 7 →ₐ[ℝ] Module.End ℝ (CompactOctonion ℝ) :=
  cl07CompactOctonionLeftHom

noncomputable example : ClPQ 0 7 →ₐ[ℝ] Module.End ℝ (CompactOctonion ℝ) :=
  cl07CompactOctonionRightHom

noncomputable example :
    ClPQ 7 0 →ₐ[ℝ] Module.End ℝ (CompactOctonion ℝ × CompactOctonion ℝ) :=
  cl70CompactOctonionDoubledHom

example :
    let g := compactOctonionClifford8Generators
    (Gamma g * Gamma g = 1) ∧
    (Gamma g * g.g1 + g.g1 * Gamma g = 0) ∧
    (PPlus g + PMinus g = 1) ∧
    (PPlus g * PPlus g = PPlus g) ∧
    (PPlus g * PMinus g = 0) ∧
    (PPlus g * g.g1 = g.g1 * PMinus g) ∧
    Module.finrank ℝ (CompactOctonion ℝ) = 8 ∧
    Module.finrank ℝ (CompactOctonion ℝ × CompactOctonion ℝ) = 16 ∧
    Module.finrank ℝ (ClPQ 7 0) = 128 :=
  compactOctonion_spin8_triality

noncomputable example : ClPQ 3 3 →ₐ[ℝ] Cl55 :=
  splitOctonionCl33InCl55Hom

example :
    (¬ ∃ φ : ZornMatrix ℝ → Cl55,
      Function.Injective φ ∧ (∀ x y : ZornMatrix ℝ, φ (x * y) = φ x * φ y)) ∧
    Function.Injective mat8ToCl55ViaCl44 ∧
    Module.finrank ℝ gamma44CommutantSubalgebra = 128 ∧
    Module.finrank ℝ (Matrix (Fin 8) (Fin 8) ℝ) = 64 ∧
    (∀ a b : Fin 6,
      zornLeftActMatrix (embedVec (zornMajoranaVec a)) *
          zornLeftActMatrix (embedVec (zornMajoranaVec b)) +
        zornLeftActMatrix (embedVec (zornMajoranaVec b)) *
          zornLeftActMatrix (embedVec (zornMajoranaVec a)) =
        (if a = b then 2 * majoranaSignatureR a else 0) •
          (1 : Matrix (Fin 8) (Fin 8) ℝ)) :=
  splitOctonion_acts_on_cl44_8dim_spinor_in_cl55

end R3Acceptance

-- ============================================================================
-- Section 4: Closed Non-Commutativity Witness & `#print axioms` on Headline Theorems
-- ============================================================================

section NoncommAndAxioms

theorem acceptance_noncommutative_witnesses :
    (InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.clE0 *
      InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.clF0 ≠
      InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.clF0 *
      InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.clE0) ∧
    (InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.mat32E0 *
      InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.mat32F0 ≠
      InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.mat32F0 *
      InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.mat32E0) ∧
    (InfoGeometry.Krein.DoubleRealKreinGrading.tau3Mat 5 *
      InfoGeometry.Krein.DoubleRealKreinGrading.particleHoleXi 5 ≠
      InfoGeometry.Krein.DoubleRealKreinGrading.particleHoleXi 5 *
      InfoGeometry.Krein.DoubleRealKreinGrading.tau3Mat 5) :=
  ⟨InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.cl55_mat32_noncommutative.1,
   InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.cl55_mat32_noncommutative.2,
   InfoGeometry.Krein.DoubleRealKreinGrading.krein20_noncommutative⟩

-- M1.1: O55WittLeviAndCompactSubalgebras
#print axioms InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.cl55EquivMat32Bridge
#print axioms InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.so55ToCl55BivectorLieHom_injective
#print axioms InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.witt_three_grading_finrank
#print axioms InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.sl5Witt_isCompl_gradingSpan
#print axioms InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.wittGrade0_sl5_prod_R_equiv
#print axioms InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.sl5ToO55Hom_mem_SO0
#print axioms InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.finrank_sl3xSl2xU1Subalgebra
#print axioms InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.su3_su2_u1_in_sl5C_injective
#print axioms InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.cartan_kp_directSum
#print axioms InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.embedSO4xSO4_in_K_injective
#print axioms InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.embedSO3xSO3_in_K_injective
#print axioms InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.spacelikeBivector_equiv_so5
#print axioms InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.timelikeBivector_equiv_so5
#print axioms InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.finrank_spacelikeBivectorSubalgebra
#print axioms InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.finrank_timelikeBivectorSubalgebra
#print axioms InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.finrank_mixedBivectorSubmodule
#print axioms InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.bivector55_maps_compactK_to_spacelike_sup_timelike
#print axioms InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.bivector55_compactK_surj_spacelike_sup_timelike
#print axioms InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.bivector55_maps_noncompactP_to_mixed
#print axioms InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.bivector55_noncompactP_surj_mixed

-- M1.2: O55SubalgebraHierarchy
#print axioms InfoGeometry.Orthogonal.O55SubalgebraHierarchy.sl2Lie_equiv_so21InSo55
#print axioms InfoGeometry.Orthogonal.O55SubalgebraHierarchy.sl2cLie_equiv_so31
#print axioms InfoGeometry.Orthogonal.O55SubalgebraHierarchy.sl2cLie_equiv_so13InSo55
#print axioms InfoGeometry.Orthogonal.O55SubalgebraHierarchy.sp4Lie_equiv_so32
#print axioms InfoGeometry.Orthogonal.O55SubalgebraHierarchy.sp4Lie_equiv_so32InSo55
#print axioms InfoGeometry.Orthogonal.O55SubalgebraHierarchy.so32_five_graded_superPoincare_bridge
#print axioms InfoGeometry.Orthogonal.O55SubalgebraHierarchy.so55_and_so32_five_graded_tripotent_bridge
#print axioms InfoGeometry.Orthogonal.O55SubalgebraHierarchy.sl4Lie_equiv_so33
#print axioms InfoGeometry.Orthogonal.O55SubalgebraHierarchy.sl4Lie_equiv_so33InSo55
#print axioms InfoGeometry.Orthogonal.O55SubalgebraHierarchy.su22Lie_equiv_so42
#print axioms InfoGeometry.Orthogonal.O55SubalgebraHierarchy.su22Lie_equiv_so42InSo55
#print axioms InfoGeometry.Orthogonal.O55SubalgebraHierarchy.cartanLowRankSpinCoincidences
#print axioms InfoGeometry.Orthogonal.O55SubalgebraHierarchy.splitG2_in_so55_finrank_14
#print axioms InfoGeometry.Orthogonal.O55SubalgebraHierarchy.so44ChiralSpinorLieHom_injective
#print axioms InfoGeometry.Orthogonal.O55SubalgebraHierarchy.so44TrialitySigma_chiral_spinor_exchange
#print axioms InfoGeometry.Orthogonal.O55SubalgebraHierarchy.trialityS3ActionOnSo44_relations
#print axioms InfoGeometry.Orthogonal.O55SubalgebraHierarchy.e6_three_grading_dimensions
#print axioms InfoGeometry.Orthogonal.O55SubalgebraHierarchy.so55InE66_preserves_peirce0
#print axioms InfoGeometry.Orthogonal.O55SubalgebraHierarchy.so55InE66_acts_in_InSO55BQ
#print axioms InfoGeometry.Orthogonal.O55SubalgebraHierarchy.so55InE66_equiv_so55Krein

-- M2.1: CliffordPQCayleyRotor
#print axioms InfoGeometry.Clifford.CliffordPQCayleyRotor.cayleyRotor_mul_reverse
#print axioms InfoGeometry.Clifford.CliffordPQCayleyRotor.cayleyRotor_mem_even
#print axioms InfoGeometry.Clifford.CliffordPQCayleyRotor.cayleyOrthogonal
#print axioms InfoGeometry.Clifford.CliffordPQCayleyRotor.cayleyRotor_simple_mem_spinGroup
#print axioms InfoGeometry.Clifford.CliffordPQCayleyRotor.cayleyMat55_mem_O55
#print axioms InfoGeometry.Clifford.CliffordPQCayleyRotor.cayleyMat55_mem_SO55
#print axioms InfoGeometry.Clifford.CliffordPQCayleyRotor.cayleyMat55_mem_SO0_55
#print axioms InfoGeometry.Clifford.CliffordPQCayleyRotor.cayleyRotor55_simple_equivariant_cayleyMat55

-- M2.2: CliffordPQConformalCompactification
#print axioms InfoGeometry.Twistor.CliffordPQConformalCompactification.adjoinHyperbolic_equiv_realQuad
#print axioms InfoGeometry.Twistor.CliffordPQConformalCompactification.conformalNullEmbed_injective
#print axioms InfoGeometry.Twistor.CliffordPQConformalCompactification.conformalNullEmbed_chart_surjective
#print axioms InfoGeometry.Twistor.CliffordPQConformalCompactification.minkowskiConformalChart_injective
#print axioms InfoGeometry.Twistor.CliffordPQConformalCompactification.twistorAffineChartEquivUnitaryChart
#print axioms InfoGeometry.Twistor.CliffordPQConformalCompactification.minkowskiConformal_cayleyPenrose_bridge
#print axioms InfoGeometry.Twistor.CliffordPQConformalCompactification.cayley_horizon_corresponds_to_quadric_infinity
#print axioms InfoGeometry.Twistor.CliffordPQConformalCompactification.exists_so55_cayley_horizon_witness
#print axioms InfoGeometry.Twistor.CliffordPQConformalCompactification.exists_O55_cayley_horizon_witness
#print axioms InfoGeometry.Twistor.CliffordPQConformalCompactification.splitHorizon_path_crosses_to_other_SO_component
#print axioms InfoGeometry.Twistor.CliffordPQConformalCompactification.compact_so5xso5_cayley_invertible

-- M3.1: DoubleRealKreinGrading
#print axioms InfoGeometry.Krein.DoubleRealKreinGrading.parity_forcing_55_vs_doubled_krein
#print axioms InfoGeometry.Krein.DoubleRealKreinGrading.j_orthogonal_doubled_krein
#print axioms InfoGeometry.Krein.DoubleRealKreinGrading.z2_z2_grading_laws
#print axioms InfoGeometry.Krein.DoubleRealKreinGrading.coexistence_krein_cayley_rotor
#print axioms InfoGeometry.Krein.DoubleRealKreinGrading.clPQ_succ_succ_equiv_tensor_gamma
#print axioms InfoGeometry.Krein.DoubleRealKreinGrading.cl55_koszul_and_ungraded_periodicity

-- M3.2: CayleyDicksonKreinEmbeddings
#print axioms InfoGeometry.Krein.CayleyDicksonKreinEmbeddings.embedRealInKrein4N_injective
#print axioms InfoGeometry.Krein.CayleyDicksonKreinEmbeddings.embedComplexInKrein4N_injective
#print axioms InfoGeometry.Krein.CayleyDicksonKreinEmbeddings.embedQuaternionInKrein4N_injective
#print axioms InfoGeometry.Krein.CayleyDicksonKreinEmbeddings.embedSplitComplexInKrein4N_K_conj
#print axioms InfoGeometry.Krein.CayleyDicksonKreinEmbeddings.embedSplitQuaternionInKrein4N_kreinAdjoint
#print axioms InfoGeometry.Krein.CayleyDicksonKreinEmbeddings.no_associative_embedding_compactOctonion_cl55
#print axioms InfoGeometry.Krein.CayleyDicksonKreinEmbeddings.compactOctonion_spin8_triality
#print axioms InfoGeometry.Krein.CayleyDicksonKreinEmbeddings.no_associative_embedding_splitOctonion_cl55
#print axioms InfoGeometry.Krein.CayleyDicksonKreinEmbeddings.splitOctonion_acts_on_cl44_8dim_spinor_in_cl55

end NoncommAndAxioms

-- ============================================================================
-- Section 5: Gate 2 Adversarial Regression — Horizon Component Jump
-- ============================================================================

section Gate2HorizonRegression

open InfoGeometry.Canonical.O55Representation
open InfoGeometry.Canonical.Orthogonal55FourComponents
open InfoGeometry.Lie.Pin55NondegenerateKreinBridge
open InfoGeometry.Orthogonal.O55RelativisticSubalgebras
open InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction
open InfoGeometry.Clifford.CliffordPQCayleyRotor
open InfoGeometry.Twistor.CliffordPQConformalCompactification

private lemma single_mul_single_fin10_reg (a b c d : Fin 10) :
    Matrix.single a b (1 : ℝ) * Matrix.single c d (1 : ℝ) =
      if b = c then Matrix.single a d (1 : ℝ) else 0 := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hbc : b = c
  · subst hbc
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single b]
    · by_cases ha : a = i <;> by_cases hd : d = j <;> simp [ha, hd]
    · intro k _ hk
      have hk' : ¬ (b = k) := hk.symm
      simp [hk']
    · intro h; exact absurd (Finset.mem_univ b) h
  · simp only [hbc, ↓reduceIte]
    apply Finset.sum_eq_zero; intro k _
    by_cases hkb : b = k
    · subst hkb; simp [Ne.symm hbc]
    · simp [hkb]

private lemma splitHorizon_block11_det_reg (g : OrthogonalGroup55)
    (hg : (g.1 : Matrix (Fin 10) (Fin 10) ℝ) = cayleyMat55 ((2 : ℝ) • splitHorizonLieGen)) :
    (block11 g).det = -5 / 3 := by
  let X : Matrix (Fin 10) (Fin 10) ℝ := (2 : ℝ) • splitHorizonLieGen
  have h1 : splitHorizonLieGen * splitHorizonLieGen =
      Matrix.single (0 : Fin 10) 0 (1 : ℝ) + Matrix.single (5 : Fin 10) 5 (1 : ℝ) := by
    dsimp [splitHorizonLieGen]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      single_mul_single_fin10_reg 0 5 0 5, single_mul_single_fin10_reg 0 5 5 0,
      single_mul_single_fin10_reg 5 0 0 5, single_mul_single_fin10_reg 5 0 5 0]
    simp
  have hX2 : X * X = (4 : ℝ) • (Matrix.single (0 : Fin 10) 0 (1 : ℝ) +
      Matrix.single (5 : Fin 10) 5 (1 : ℝ)) := by
    change ((2 : ℝ) • splitHorizonLieGen) * ((2 : ℝ) • splitHorizonLieGen) = _
    rw [Matrix.smul_mul, Matrix.mul_smul, h1, smul_smul]
    norm_num
  have hX3 : X * (X * X) = (4 : ℝ) • X := by
    have hmul : splitHorizonLieGen * (Matrix.single (0 : Fin 10) 0 (1 : ℝ) +
        Matrix.single (5 : Fin 10) 5 (1 : ℝ)) = splitHorizonLieGen := by
      dsimp [splitHorizonLieGen]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        single_mul_single_fin10_reg 0 5 0 0, single_mul_single_fin10_reg 0 5 5 5,
        single_mul_single_fin10_reg 5 0 0 0, single_mul_single_fin10_reg 5 0 5 5]
      simp
    change ((2 : ℝ) • splitHorizonLieGen) * (X * X) = _
    rw [hX2, Matrix.mul_smul, Matrix.smul_mul, hmul, smul_smul]
  have hinv_eq : (1 + X) * ((1 : Matrix (Fin 10) (Fin 10) ℝ) -
      (1 / 3 : ℝ) • (X * X) + (1 / 3 : ℝ) • X) = 1 := by
    rw [add_mul, one_mul, mul_add, mul_sub, mul_one,
      mul_smul_comm (1 / 3 : ℝ) X (X * X), mul_smul_comm (1 / 3 : ℝ) X X, hX3]
    module
  have hinv : (1 + X)⁻¹ = (1 : Matrix (Fin 10) (Fin 10) ℝ) -
      (1 / 3 : ℝ) • (X * X) + (1 / 3 : ℝ) • X :=
    Matrix.inv_eq_right_inv hinv_eq
  have hU : cayleyMat55 X = 1 - (2 / 3 : ℝ) • (X * X) + (2 / 3 : ℝ) • X := by
    dsimp [cayleyMat55]
    rw [hinv, sub_mul, one_mul, mul_add, mul_sub, mul_one,
      mul_smul_comm (1 / 3 : ℝ) X (X * X), mul_smul_comm (1 / 3 : ℝ) X X, hX3]
    module
  have hblk : block11 g = Matrix.diagonal (fun k : Fin 5 => if k = 0 then (-5 / 3 : ℝ) else 1) := by
    ext i j
    have hij : block11 g i j = (g.1 : Matrix (Fin 10) (Fin 10) ℝ) (i.castAdd 5) (j.castAdd 5) := rfl
    rw [hij, hg]
    change cayleyMat55 X (i.castAdd 5) (j.castAdd 5) = _
    rw [hU, hX2]
    dsimp [X, splitHorizonLieGen]
    have h0i : (0 : Fin 10) = i.castAdd 5 ↔ i = 0 :=
      ⟨fun h => Fin.ext (by simpa using (congrArg Fin.val h).symm), fun h => by subst h; rfl⟩
    have h0j : (0 : Fin 10) = j.castAdd 5 ↔ j = 0 :=
      ⟨fun h => Fin.ext (by simpa using (congrArg Fin.val h).symm), fun h => by subst h; rfl⟩
    have h5i : (5 : Fin 10) ≠ i.castAdd 5 := fun h => by
      have hv := congrArg Fin.val h; simp at hv; omega
    have h5j : (5 : Fin 10) ≠ j.castAdd 5 := fun h => by
      have hv := congrArg Fin.val h; simp at hv; omega
    simp only [Matrix.one_apply, Matrix.single_apply, Matrix.diagonal_apply, Fin.castAdd_inj,
      h0i, h0j, h5i, h5j, false_and, and_false, ↓reduceIte, mul_zero, add_zero]
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hj0 : j = 0
      · subst hj0; simp; norm_num
      · simp [hj0, Ne.symm hj0]
    · by_cases hij' : i = j
      · subst hij'; simp [hi0]
      · simp [hi0, hij']
  rw [hblk, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_five]

private lemma not_mem_SO0_55_of_block11_det_neg_reg (M : OrthogonalGroup55)
    (hneg : (block11 M).det = -5 / 3) : M ∉ SO0_55 := by
  intro hSO0
  have hpair : componentPair55 M = 1 := MonoidHom.mem_ker.mp hSO0
  have h1 : detPlus55 M = 1 := congrArg Prod.fst hpair
  have hval : detPlus55 M = signUnit (block11 M).det := rfl
  rw [hval, hneg] at h1
  simp [signUnit] at h1

/-- Regression test for the statement gap in
`CliffordPQConformalCompactification.splitHorizon_path_crosses_to_other_SO_component`
(whose docstring claims `U ∈ SO(5, 5) \ SO₀(5, 5)` while the theorem statement only asserts
`U.det = 1`): proves explicitly that `U = cayleyMat55 (2 • splitHorizonLieGen)` lies in
`specialOrthogonal55`, has `(block11 g).det = -5 / 3`, and lies outside `SO₀(5, 5)`. -/
theorem splitHorizon_crosses_to_other_SO_component_regression :
    let X : Matrix (Fin 10) (Fin 10) ℝ := (2 : ℝ) • splitHorizonLieGen
    X ∈ so55KreinLieSubalgebra ∧
    (1 + (1 / 2 : ℝ) • X).det = 0 ∧
    (1 + X).det ≠ 0 ∧
    ∃ g : OrthogonalGroup55,
      (g.1 : Matrix (Fin 10) (Fin 10) ℝ) = (1 - X) * (1 + X)⁻¹ ∧
      g ∈ specialOrthogonal55 ∧
      (block11 g).det = -5 / 3 ∧
      g ∉ SO0_55 := by
  intro X
  have hbase := splitHorizon_path_crosses_to_other_SO_component
  have hX : X ∈ so55KreinLieSubalgebra := hbase.1
  have hDet : (1 + X).det ≠ 0 := hbase.2.2.1
  let g : OrthogonalGroup55 := ⟨cayleyMat55GL hX hDet, cayleyMat55_mem_O55 hX hDet⟩
  have hg : (g.1 : Matrix (Fin 10) (Fin 10) ℝ) = cayleyMat55 X := cayleyMat55GL_val hX hDet
  have hSO : g ∈ specialOrthogonal55 := cayleyMat55_mem_SO55 hX hDet
  have hdet_blk : (block11 g).det = -5 / 3 := splitHorizon_block11_det_reg g hg
  exact ⟨hX, hbase.2.1, hDet, g, hg, hSO, hdet_blk,
    not_mem_SO0_55_of_block11_det_neg_reg g hdet_blk⟩

#print axioms O55Cl55KreinCayleyAcceptanceTests.splitHorizon_crosses_to_other_SO_component_regression

end Gate2HorizonRegression

end O55Cl55KreinCayleyAcceptanceTests

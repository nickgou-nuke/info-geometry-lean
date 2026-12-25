/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Archetypes.PuncturedCelestialDeRhamMonodromy
import InfoGeometry.Archetypes.HolographyTwoSheetsDeWittPeirce
import InfoGeometry.Archetypes.ProjectiveNucleusContextualCompany

set_option autoImplicit false

/-!
# Cross-Archetype Synthesis of the Eight Mathematical Archetypes

This module unifies the formalizations of all eight mathematical archetypes in a
single cross-archetype synthesis theorem `eight_archetypes_master_synthesis`
together with explicit bridge corollaries linking distinct lanes:

1. **Archetype 1 (Punctured Celestial Spheres)**:
   `celestial_threePuncture_twistor_embedding`, `puncturedToConf3_injective`,
   and the `S₃` cross-ratio relations on `ConfN ℂ 4`.
2. **Archetype 2 (de Rham Cohomology)**:
   `confN_arnold_relation`, `ℂˣ` de Rham Betti dimensions `finrank = 1`, and
   `puncturedAffine_deRham_period_residue_match`.
3. **Archetype 3 (Log Monodromy)**:
   `unipotentMonodromyHom_period_injective`,
   `unipotentMonodromy_universalCover_shift`, and `hadjiivanovMonodromyZ_apply`.
4. **Archetype 4 (Holography)**:
   `celestial_sky_null_separation_iff_det_zero`,
   `holographic_bulk_point_determined_by_basis_stars`, and
   `holographic_isometry_preserves_mul_and_defect`.
5. **Archetype 5 (The Two Sheets)**:
   `krein_swap_exchanges_sheets_and_soul_corners` and
   `sheetMatrix_twoSheet_colimit_and_doubleCover_bridge`.
6. **Archetype 6 (DeWitt–Peirce Split)**:
   `dewitt_pinching_defect_eq_soul_sq` and `dewitt_peirce_noncomm_witness_rat`.
7. **Archetype 7 (Projective Encoding of the Associative Nucleus)**:
   `nucleus_mul_mem`, `projectiveNucleusEmbed_injective`,
   `splitOctonion_inNucleus_iff_scalar`, and
   `splitOctonion_projectiveNucleus_unique`.
8. **Archetype 8 (Contextual Meaning)**:
   `proper_company_injective_iff`, `diagCompanyTrace_ker_eq_soul`,
   `fullCompanyTrace_ker_eq_bot`, and `yoneda_meaning_iso_iff`.

Cross-archetype bridges:
- `diagCompanyTrace_ker_eq_mat2_soul_image` identifies the diagonal-trace
  context radical of Archetype 8 with the Peirce `oddGrade` / DeWitt `soul`
  image of `mat2ChiralPeirceSystem` from Archetype 6, showing every element in
  that radical has `body X = 0` and pinching defect `body (idempotencyDefect X) = X * X`.
- `sheetMatrixCl11_pinching_defect_and_swap` connects the `Cl(1,1)` two-sheet
  involution of Archetype 5 (`sheetMatrixCl11PeirceSystem`) directly to the
  DeWitt–Peirce pinching defect law `soul X * soul X = genV fPlus X X` of
  Archetype 6.
- `puncturedConf3_arnold_and_monodromy_bridge` links `puncturedToConf3`
  (Archetype 1), `confN_arnold_relation` and period normalization (Archetype 2),
  and the universal-cover `ℤ`-monodromy shift (Archetype 3).
-/

noncomputable section

namespace InfoGeometry.Archetypes.EightArchetypesSynthesis

open scoped LinearAlgebra.Projectivization
open Matrix CategoryTheory
open InfoGeometry.Twistor
open InfoGeometry.Twistor.Cl55MinkowskiCelestialSlice
open InfoGeometry.Twistor.RealPuncturedCelestialCone
open InfoGeometry.Geometry.AnharmonicPunctures
open InfoGeometry.Projective.PuncturedAffineLogDeRhamBridge
open InfoGeometry.Projective.ThreePointLogarithmicForms
open InfoGeometry.Projective.KleinQuadric.LogDeRhamClass
open InfoGeometry.Clifford.LogCftMonodromy
open InfoGeometry.Clifford.UniversalCoverLog
open InfoGeometry.Canonical.ChiralStokesPauliBasis
open InfoGeometry.Krein.HestenesKreinFinite
open InfoGeometry.Categorical.TwoSheetKreinStageSystem
open InfoGeometry.Geometry.PuncturedCrossRatioDoubleCover
open InfoGeometry.Algebra.DeWittPeirceSuperalgebra
open InfoGeometry.Supergeometry.PeirceDeWittSupertraceBerezinian
open InfoGeometry.OperatorAlgebra.PeirceSpine
open InfoGeometry.OperatorAlgebra.PeirceDefectBridge
open InfoGeometry.Core.IdempotentGraphGrassmannian
open InfoGeometry.Superalgebra.GunaydinGursey

open InfoGeometry.Archetypes.PuncturedCelestialDeRhamMonodromy
open InfoGeometry.Archetypes.HolographyTwoSheetsDeWittPeirce
open InfoGeometry.Archetypes.ProjectiveNucleusContextualCompany

section CrossArchetypeBridges

/-- **Archetypes 6 ↔ 8 Bridge**: Under `mat2ChiralPeirceSystem K`, the kernel
`contextRadical (diagCompanyTrace K)` of the diagonal trace pairing coincides
with the Peirce `oddGrade` / DeWitt `soul` fixed subspace, and every matrix
`X` annihilated by the diagonal company satisfies `body X = 0` and
`body (idempotencyDefect X) = X * X`. -/
theorem diagCompanyTrace_ker_eq_mat2_soul_image (K : Type*) [Field K] :
    letI := mat2ChiralPeirceSystem K
    (contextRadical (diagCompanyTrace K) : Set (Matrix (Fin 2) (Fin 2) K)) =
      {X : Matrix (Fin 2) (Fin 2) K | oddGrade (mat2ChiralPeirceSystem K).PL X = X} ∧
    ∀ X ∈ contextRadical (diagCompanyTrace K),
      body X = 0 ∧
      body (idempotencyDefect X) - idempotencyDefect (body X) = X * X ∧
      body (idempotencyDefect X) = X * X := by
  let _inst : ChiralPeirceSystem (Matrix (Fin 2) (Fin 2) K) :=
    mat2ChiralPeirceSystem K
  have hKer : contextRadical (diagCompanyTrace K) = soulSubmodule K :=
    (diagCompanyTrace_ker_eq_soul K).1
  refine ⟨?_, ?_⟩
  · ext X
    change X ∈ contextRadical (diagCompanyTrace K) ↔
      oddGrade (mat2ChiralPeirceSystem K).PL X = X
    rw [hKer]
    change soul X = X ↔ oddGrade (mat2ChiralPeirceSystem K).PL X = X
    rw [dewitt_soul_eq_oddGrade]
  · intro X hX
    rw [hKer] at hX
    have hSoul : soul X = X := hX
    have hBodyZero : body X = 0 := by
      have hSplit : body X + soul X = X := (dewitt_split X).symm
      rw [hSoul] at hSplit
      exact add_eq_right.mp hSplit
    have hPinch := (dewitt_pinching_defect_eq_soul_sq
      (A := Matrix (Fin 2) (Fin 2) K) X).1
    rw [hSoul] at hPinch
    have hIdemZero : idempotencyDefect (body X) = 0 := by
      rw [hBodyZero]
      simp [idempotencyDefect]
    have hBodyDefect : body (idempotencyDefect X) = X * X := by
      simpa [hIdemZero] using hPinch
    exact ⟨hBodyZero, hPinch, hBodyDefect⟩

/-- **Archetypes 5 ↔ 6 Bridge**: In `sheetMatrixCl11PeirceSystem`, the
DeWitt–Peirce pinching defect equals `soul X * soul X = genV fPlus X X`, while
conjugation by `fundamentalSymmetry` swaps `PL ↔ PR` (`fPlus ↔ fMinus`),
exchanges `soul_LR ↔ soul_RL`, and commutes with `body`. -/
theorem sheetMatrixCl11_pinching_defect_and_swap (X : SheetMatrix) :
    letI := sheetMatrixCl11PeirceSystem
    body (idempotencyDefect X) - idempotencyDefect (body X) = soul X * soul X ∧
    soul X * soul X = genV fPlus X X ∧
    fundamentalSymmetry * sheetMatrixCl11PeirceSystem.PL * fundamentalSymmetry =
      sheetMatrixCl11PeirceSystem.PR ∧
    fundamentalSymmetry * soul_LR X * fundamentalSymmetry =
      soul_RL (fundamentalSymmetry * X * fundamentalSymmetry) ∧
    fundamentalSymmetry * body X * fundamentalSymmetry =
      body (fundamentalSymmetry * X * fundamentalSymmetry) := by
  let _inst : ChiralPeirceSystem SheetMatrix := sheetMatrixCl11PeirceSystem
  have hPinch := dewitt_pinching_defect_eq_soul_sq (A := SheetMatrix) X
  have hSwap := krein_swap_exchanges_sheets_and_soul_corners
    fundamentalSymmetry sheetParity ((1 / 2 : ℂ) • (1 : SheetMatrix)) X
    fundamentalSymmetry_sq sheetParity_sq
    InfoGeometry.Archetypes.HolographyTwoSheetsDeWittPeirce.fundamentalSymmetry_anticomm_sheetParity
    InfoGeometry.Archetypes.HolographyTwoSheetsDeWittPeirce.two_mul_half_one
    InfoGeometry.Archetypes.HolographyTwoSheetsDeWittPeirce.half_one_comm
  have hGen : genV sheetMatrixCl11PeirceSystem.PL X X = genV fPlus X X := by
    rw [sheetMatrixCl11_PL_eq_fPlus]
  exact ⟨hPinch.1, hPinch.2.trans hGen, hSwap.1, hSwap.2.2.1, hSwap.2.2.2⟩

/-- **Archetypes 1 ↔ 2 ↔ 3 Bridge**: Embedding a triply punctured celestial
coordinate `z : Punctured` into `ConfN ℂ 3` yields an Arnold 2-form cocycle
identity, while the `n`-th de Rham winding residue ratio matches the `n`-step
universal-cover log jump realized by the `(0, 1)` shear entry of
`unipotentMonodromyHom (logarithmicPeriod R)`. -/
theorem puncturedConf3_arnold_and_monodromy_bridge
    (z : Punctured) (R : ℝ) (hR : 0 < R) (w : ℂ) (k n : ℤ) :
    wedge (edgeFormN (puncturedToConf3 z).1 0 1)
        (edgeFormN (puncturedToConf3 z).1 1 2) +
      wedge (edgeFormN (puncturedToConf3 z).1 1 2)
        (edgeFormN (puncturedToConf3 z).1 2 0) +
      wedge (edgeFormN (puncturedToConf3 z).1 2 0)
        (edgeFormN (puncturedToConf3 z).1 0 1) = 0 ∧
    puncturedAffineH1EquivComplex (puncturedAffineWindingClass n) *
        (2 * Real.pi * Complex.I) =
      (n : ℂ) *
        ((unipotentMonodromyHom (logarithmicPeriod R)
            (Multiplicative.ofAdd (1 : ℤ)) :
          (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ∧
    ((unipotentMonodromyHom (logarithmicPeriod R)
        (Multiplicative.ofAdd n) :
      (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      uLog (w, k + n) - uLog (w, k) := by
  refine ⟨confN_arnold_relation (puncturedToConf3 z)
    (by decide) (by decide) (by decide), ?_, ?_⟩
  · have hRes := puncturedAffine_deRham_period_residue_match R hR n
    have hLog :
        ((unipotentMonodromyHom (logarithmicPeriod R)
            (Multiplicative.ofAdd (1 : ℤ)) :
          (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
          logarithmicPeriod R := by
      rw [unipotentMonodromyHom_apply]
      simp [upperJordan]
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      apply mul_ne_zero
      · apply mul_ne_zero
        · exact two_ne_zero
        · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Complex.I_ne_zero
    rw [hRes, hLog, div_mul_cancel₀ _ h2pi]
  · exact unipotentMonodromy_universalCover_shift R hR w k n

end CrossArchetypeBridges

section MasterSynthesis

universe v u

/-- **Master Synthesis of the Eight Mathematical Archetypes**:
a direct conjunction combining the core formal theorems across all eight
archetype lanes without wrapping them in an auxiliary `Prop` structure. -/
theorem eight_archetypes_master_synthesis
    {K : Type*} [Field K] {m : ℕ} (zN : ConfN K m)
    {i j k : Fin m} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (z4 : ConfN ℂ 4)
    (R : ℝ) (hR : 0 < R) (zC h : ℂ) (kZ nZ : ℤ)
    (xBulk yBulk : Matrix (Fin 2) (Fin 2) ℝ)
    {RingW : Type*} [Ring RingW] (W W_adj Aop Bop : RingW) (hIso : W_adj * W = 1)
    {RingCl : Type*} [Ring RingCl] (J Sigma inv2 XCl : RingCl)
    (hJ : J * J = 1) (hSigma : Sigma * Sigma = 1)
    (hJS : J * Sigma + Sigma * J = 0)
    (h2_mul : (2 : RingCl) * inv2 = 1)
    (h_comm : ∀ x : RingCl, inv2 * x = x * inv2)
    (XSheet ASheet CSheet : SheetMatrix)
    (X_colim A_colim C_colim :
      Module.End ℝ
        (InfoGeometry.Categorical.TwoSheetKreinFilteredColimit.Carrier
          StageFunctor))
    {KDom : Type*} [CommRing KDom] [IsDomain KDom] (zD wD : KDom)
    {RingDW : Type*} [Ring RingDW] [ChiralPeirceSystem RingDW] (XDW : RingDW)
    {KNuc ANuc : Type*} [Field KNuc] [AddCommGroup ANuc] [Module KNuc ANuc]
    (mulNuc : ANuc →ₗ[KNuc] ANuc →ₗ[KNuc] ANuc)
    (aNuc bNuc : ANuc)
    (haNuc : aNuc ∈ nucleusSubmodule mulNuc)
    (hbNuc : bNuc ∈ nucleusSubmodule mulNuc)
    (XOct : SplitOctonion KNuc)
    {RCtx WCtx CCtx : Type*} [Ring RCtx] [AddCommGroup WCtx] [Module RCtx WCtx]
    (evalCtx : WCtx →ₗ[RCtx] (CCtx → RCtx))
    {Cat : Type u} [Category.{v} Cat] (XCat YCat : Cat) :
    -- Archetype 1: Punctured celestial sphere & ConfN / S₃ cross-ratio action
    ((Function.Injective (fun p : PuncturedPlane =>
        celestialNullPoint (puncturedCelestialEquiv p).1) ∧
      ∀ p : PuncturedPlane,
        chartInverse (puncturedCelestialEquiv p).1 = p.1) ∧
      Function.Injective puncturedToConf3 ∧
      (conf4CrossRatioComplex
          (confPermute (Equiv.swap 1 3 * Equiv.swap 1 2 * Equiv.swap 1 3) z4) =
        conf4CrossRatioComplex
          (confPermute (Equiv.swap 1 2 * Equiv.swap 1 3 * Equiv.swap 1 2) z4) ∧
      conf4CrossRatioComplex
          (confPermute ((Equiv.swap 1 3 * Equiv.swap 1 2) ^ 3) z4) =
        conf4CrossRatioComplex z4)) ∧
    -- Archetype 2: ConfN Arnold 2-form cocycle, ℂˣ de Rham Betti dims, & residue
    ((wedge (edgeFormN zN.1 i j) (edgeFormN zN.1 j k) +
        wedge (edgeFormN zN.1 j k) (edgeFormN zN.1 k i) +
        wedge (edgeFormN zN.1 k i) (edgeFormN zN.1 i j) = 0) ∧
      (Module.finrank ℂ puncturedAffineH0 = 1 ∧
        Module.finrank ℂ puncturedAffineH1 = 1) ∧
      puncturedAffineH1EquivComplex (puncturedAffineWindingClass nZ) =
        ((nZ : ℂ) * logarithmicPeriod R) / (2 * Real.pi * Complex.I)) ∧
    -- Archetype 3: Unipotent ℤ-monodromy, universal-cover uLog shift, & Hadjiivanov
    (Function.Injective (unipotentMonodromyHom (logarithmicPeriod R)) ∧
      ((unipotentMonodromyHom (logarithmicPeriod R)
          (Multiplicative.ofAdd nZ) :
        (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
        uLog (zC, kZ + nZ) - uLog (zC, kZ) ∧
      ((hadjiivanovMonodromyZ h (Multiplicative.ofAdd nZ) :
        (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) =
        lcftPhaseZ h nZ •
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
            ((nZ : ℂ) * logShearBase) • jordanNilpotent)) ∧
    -- Archetype 4: Holographic star-sky null separation, basis stars, & isometry
    (((∃ z : RealTwistorIncidence.Carrier (Fin 2 → ℝ) (Fin 2 → ℝ),
        z ≠ 0 ∧
        z ∈ RealTwistorIncidence.incidenceSpace xBulk.mulVecLin ∧
        z ∈ RealTwistorIncidence.incidenceSpace yBulk.mulVecLin) ↔
        (xBulk - yBulk).det = 0) ∧
      (xBulk = yBulk ↔
        RealTwistorIncidence.incidenceMap xBulk.mulVecLin ![1, 0] =
          RealTwistorIncidence.incidenceMap yBulk.mulVecLin ![1, 0] ∧
        RealTwistorIncidence.incidenceMap xBulk.mulVecLin ![0, 1] =
          RealTwistorIncidence.incidenceMap yBulk.mulVecLin ![0, 1]) ∧
      (holographicEncode W W_adj (Aop * Bop) =
        holographicEncode W W_adj Aop * holographicEncode W W_adj Bop ∧
      idempotencyDefect (holographicEncode W W_adj Aop) =
        holographicEncode W W_adj (idempotencyDefect Aop))) ∧
    -- Archetype 5: Cl(1,1) sheet swap, SheetMatrix colimit, & double cover
    ((letI := cl11_induces_chiralPeirceSystem J Sigma inv2 hJ hSigma hJS h2_mul h_comm
      J * ChiralPeirceSystem.PL * J = ChiralPeirceSystem.PR ∧
      J * ChiralPeirceSystem.PR * J = ChiralPeirceSystem.PL ∧
      J * soul_LR XCl * J = soul_RL (J * XCl * J) ∧
      J * body XCl * J = body (J * XCl * J)) ∧
      (let P_colim := twoSheetColimitEnd plusStage
      sheetMatrixCl11PeirceSystem.PL = fPlus ∧
      sheetMatrixCl11PeirceSystem.PR = fMinus ∧
      kreinAction fPlus = fMinus ∧
      (evenGrade fPlus (idempotencyDefect XSheet) -
          idempotencyDefect (evenGrade fPlus XSheet) = genV fPlus XSheet XSheet ∧
        P_colim * P_colim = P_colim ∧
        peirceCovariantDeriv P_colim A_colim C_colim
          (genV P_colim A_colim C_colim) = 0) ∧
      ({p : KDom × KDom | crossRatios p.1 p.2 = crossRatios zD wD} =
          {(zD, wD), (wD, zD)} ∧
        ((1 + (crossRatios zD wD).1 - (crossRatios zD wD).2) ^ 2 -
          4 * (crossRatios zD wD).1 = 0 ↔ zD = wD)))) ∧
    -- Archetype 6: DeWitt-Peirce pinching defect = soul² & noncomm M₂(ℚ) witness
    ((body (idempotencyDefect XDW) - idempotencyDefect (body XDW) =
        soul XDW * soul XDW ∧
      soul XDW * soul XDW = genV (ChiralPeirceSystem.PL (A := RingDW)) XDW XDW) ∧
      (letI := mat2ChiralPeirceSystem ℚ
      ∃ X Y P' : Matrix (Fin 2) (Fin 2) ℚ,
        X * Y ≠ Y * X ∧
        body X * soul Y ≠ soul Y * body X ∧
        P' * P' = P' ∧
        idempotencyDefect (body P') = -(soul P' * soul P') ∧
        idempotencyDefect (body P') ≠ 0)) ∧
    -- Archetype 7: Associative nucleus closure, projective embed, & SplitOctonion
    (mulNuc aNuc bNuc ∈ nucleusSubmodule mulNuc ∧
      Function.Injective (projectiveNucleusEmbed mulNuc) ∧
      (XOct ∈ SplitOctonionNucleus KNuc ↔
        ∃ c : KNuc, XOct = SplitOctonion.scale c SplitOctonion.one) ∧
      (Nonempty (ℙ KNuc (SplitOctonionNucleus KNuc)) ∧
        Subsingleton (ℙ KNuc (SplitOctonionNucleus KNuc)))) ∧
    -- Archetype 8: Proper company, diag vs full M₂ trace kernel, & Yoneda iso
    ((Function.Injective evalCtx ↔ contextRadical evalCtx = ⊥) ∧
      (contextRadical (diagCompanyTrace KNuc) = soulSubmodule KNuc ∧
        soulSubmodule KNuc ≠ ⊥) ∧
      contextRadical (fullCompanyTrace KNuc) = ⊥ ∧
      (Nonempty (XCat ≅ YCat) ↔ Nonempty (yoneda.obj XCat ≅ yoneda.obj YCat))) := by
  refine ⟨⟨celestial_threePuncture_twistor_embedding,
      puncturedToConf3_injective,
      conf4CrossRatio_s3_relations z4⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨confN_arnold_relation zN hij hjk hki,
      ⟨puncturedAffineH0_finrank, puncturedAffineH1_finrank⟩,
      puncturedAffine_deRham_period_residue_match R hR nZ⟩
  · exact ⟨unipotentMonodromyHom_period_injective R hR,
      unipotentMonodromy_universalCover_shift R hR zC kZ nZ,
      hadjiivanovMonodromyZ_apply h nZ⟩
  · exact ⟨celestial_sky_null_separation_iff_det_zero xBulk yBulk,
      holographic_bulk_point_determined_by_basis_stars xBulk yBulk,
      holographic_isometry_preserves_mul_and_defect W W_adj Aop Bop hIso⟩
  · exact ⟨krein_swap_exchanges_sheets_and_soul_corners
        J Sigma inv2 XCl hJ hSigma hJS h2_mul h_comm,
      sheetMatrix_twoSheet_colimit_and_doubleCover_bridge
        XSheet ASheet CSheet X_colim A_colim C_colim zD wD⟩
  · exact ⟨dewitt_pinching_defect_eq_soul_sq XDW,
      dewitt_peirce_noncomm_witness_rat⟩
  · exact ⟨nucleus_mul_mem mulNuc haNuc hbNuc,
      projectiveNucleusEmbed_injective mulNuc,
      splitOctonion_inNucleus_iff_scalar XOct,
      splitOctonion_projectiveNucleus_unique KNuc⟩
  · exact ⟨proper_company_injective_iff evalCtx,
      diagCompanyTrace_ker_eq_soul KNuc,
      fullCompanyTrace_ker_eq_bot KNuc,
      yoneda_meaning_iso_iff XCat YCat⟩

end MasterSynthesis

end InfoGeometry.Archetypes.EightArchetypesSynthesis

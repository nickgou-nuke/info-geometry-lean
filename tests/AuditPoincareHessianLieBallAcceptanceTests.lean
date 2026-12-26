/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.HessianAmariMongeAmpereCurvature
import InfoGeometry.Categorical.PoincareMathPoetryDuality
import InfoGeometry.Clifford.Cl55Spinor32AndSignatureSplit
import InfoGeometry.Projective.LieBallCartanD4AndKleinParity
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Black-Box Acceptance Tests & Axiom Audit: Hessian/Monge-Ampère, Poincaré, `Cl(5,5)`, Lie Ball

Verifies:
1. Programmatic `Lean.collectAxioms` and safety (`isUnsafe` / `isPartial`) audit across EVERY
   declaration in the 4 audited modules:
   - `InfoGeometry.PureMath.HessianAmariMongeAmpereCurvature`
   - `InfoGeometry.Categorical.PoincareMathPoetryDuality`
   - `InfoGeometry.Clifford.Cl55Spinor32AndSignatureSplit`
   - `InfoGeometry.Projective.LieBallCartanD4AndKleinParity`
   confirming non-zero declaration counts, zero `unsafe`/`partial` declarations, and axioms
   strictly a subset of `[propext, Classical.choice, Quot.sound]`.
2. Closed Trap T16 non-commutativity witnesses for all matrix/operator carriers used directly.
3. Non-vacuous black-box acceptance witnesses across all 4 modules.
4. Explicit `#print axioms` spot checks on key main theorems from each module and test witnesses.
-/

set_option autoImplicit false

noncomputable section

namespace AuditPoincareHessianLieBallAcceptanceTests

open scoped BigOperators Matrix ComplexOrder Topology Matrix.Norms.L2Operator

-- ============================================================================
-- Section 1: Module-Wide Programmatic `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name :=
    #[ `InfoGeometry.PureMath.HessianAmariMongeAmpereCurvature
     , `InfoGeometry.Categorical.PoincareMathPoetryDuality
     , `InfoGeometry.Clifford.Cl55Spinor32AndSignatureSplit
     , `InfoGeometry.Projective.LieBallCartanD4AndKleinParity
     ]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Required audited module not imported: {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut ownerCounts : NameMap Nat := {}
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
      throwError "Unsafe or partial declaration in audited module: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    count := count + 1
    ownerCounts := ownerCounts.insert owner ((ownerCounts.find? owner).getD 0 + 1)
  for target in targets do
    let moduleCount := (ownerCounts.find? target).getD 0
    logInfo m!"AUDIT_MODULE_COUNT: {target}: {moduleCount}"
    if moduleCount == 0 then
      throwError "Zero declarations audited in module: {target}"
  if count == 0 then
    throwError "Zero declarations audited across target modules"
  logInfo m!"AUDIT_TOTAL_COUNT: {count}"
  logInfo m!"AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: Trap T16 Non-Commutativity Witnesses for Test Carriers
-- ============================================================================

section NoncommWitnesses

open InfoGeometry.PureMath.HessianAmariMongeAmpereCurvature
open InfoGeometry.Clifford.Cl55Spinor32AndSignatureSplit
open InfoGeometry.Projective.LieBallCartanD4AndKleinParity

theorem test_mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  mat2_real_noncomm_witness

theorem test_mat2_complex_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  matrix2_complex_noncomm

theorem test_mat4_real_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  mat4_real_noncommutative

theorem test_mat6_real_noncomm :
    ∃ A B : Matrix (Fin 6) (Fin 6) ℝ, A * B ≠ B * A :=
  mat6_real_noncommutative

theorem test_mat10_real_noncomm :
    ∃ A B : Matrix (Fin 10) (Fin 10) ℝ, A * B ≠ B * A :=
  mat10_real_noncommutative

theorem test_mat32_real_noncomm :
    ∃ A B : Matrix (Fin 32) (Fin 32) ℝ, A * B ≠ B * A :=
  mat32_real_noncommutative

theorem test_mat55witt_real_noncomm :
    ∃ A B : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ, A * B ≠ B * A :=
  mat55witt_real_noncommutative

theorem test_cl_split5_noncomm :
    ∃ a b : InfoGeometry.Clifford.SpinorRep.Cl_split 5, a * b ≠ b * a :=
  cl_split5_noncommutative

end NoncommWitnesses

-- ============================================================================
-- Section 3: Module 1 — Hessian/Amari-Chentsov Curvature, Monge-Ampère, Para-Kähler
-- ============================================================================

section HessianAcceptance

open InfoGeometry.PureMath.HessianAmariMongeAmpereCurvature

private def testDikinEllipsoid2 : DikinEllipsoid 2 where
  g := !![4, 0; 0, 1]
  g_symm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  g_pos := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> rfl)) ?_
    intro v hv
    simp only [star_trivial]
    have hq : dotProduct v ((!![(4 : ℝ), 0; 0, 1]).mulVec v) = 4 * v 0 ^ 2 + v 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hq]
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1
        apply hv
        ext i
        fin_cases i <;> assumption
      have hs : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
      linarith [sq_nonneg (v 0)]
    · have hs : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
      linarith [sq_nonneg (v 1)]
  radius := 2

theorem test_hessian_curvature_separation_and_bianchi :
    coordRiemannAlpha (default : HessianJetData 2) 0 0 1 0 1 = 0 ∧
    ∃ data : HessianJetData 2,
      data.g = 1 ∧
      data.T 0 0 0 = 1 ∧
      data.T 0 1 1 = -1 ∧
      coordRiemannAlpha data 0 0 1 0 1 = (1 / 2 : ℝ) ∧
      coordRiemannAlpha data 0 0 1 0 1 ≠ 0 ∧
      coordRiemannAlpha data 1 0 1 0 1 = 0 ∧
      coordRiemannAlpha data (-1) 0 1 0 1 = 0 ∧
      riemannLowered data 0 1 0 1 = (1 / 2 : ℝ) ∧
      riemannLowered data 0 1 0 1 + riemannLowered data 0 0 1 1 +
        riemannLowered data 0 1 1 0 = 0 ∧
      riemannLowered data 0 1 0 1 = -riemannLowered data 0 1 1 0 := by
  have hflat : coordRiemannAlpha (default : HessianJetData 2) 0 0 1 0 1 = 0 :=
    (hessian_riemann_zero_of_t_zero (default : HessianJetData 2) (fun _ _ _ => rfl)).1 0 0 1 0 1
  obtain ⟨data, hg, hT000, hT011, hcurv, hne, hlow⟩ := hessian_riemann_nonzero_cubic_witness
  exact ⟨hflat, data, hg, hT000, hT011, hcurv, hne,
    alpha_riemann_plus_one_zero data 0 1 0 1,
    alpha_riemann_minus_one_zero data 0 1 0 1,
    hlow,
    riemann_lowered_first_bianchi data 0 1 0 1,
    riemann_lowered_skew_last data 0 1 0 1⟩

theorem test_monge_ampere_koszul_vs_riemannian_ricci :
    (∀ j k : Fin 2, ricciLeviCivita (default : HessianJetData 2) j k = 0) ∧
    ∃ data : HessianJetData 2,
      (∀ k, koszulOneForm data k = 0) ∧
      (∀ j k, koszulTwoForm data j k = 0) ∧
      data.T 0 0 0 ≠ 0 ∧
      ricciLeviCivita data 0 0 = (1 / 2 : ℝ) ∧
      0 ≤ ricciLeviCivita data 0 0 ∧
      ricciLeviCivita data 0 0 ≠ 0 := by
  have hflat := monge_ampere_riemannian_ricci_flat_of_t_zero
    (default : HessianJetData 2) (fun _ _ _ => rfl)
  obtain ⟨data, hα, hβ, hT, hRic, hRic_ne⟩ :=
    monge_ampere_local_nonzero_riemannian_ricci_witness
  have hma := monge_ampere_koszul_ricci_flat data hα hβ
  exact ⟨hflat, data, hα, hma.1, hT, hRic, hma.2.2 0, hRic_ne⟩

theorem test_hessian_inv_metric_fderiv_witness :
    let gMap : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun x => (1 + x 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    fderiv ℝ (fun y => (gMap y)⁻¹) 0 (Pi.single 0 1) =
      -(1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (fderiv ℝ (fun y => (gMap y)⁻¹) 0 (Pi.single 0 1)) 0 0 = -1 := by
  let gMap : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun x => (1 + x 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let dg : (Fin 2 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    ContinuousLinearMap.smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)
      (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hg : HasFDerivAt gMap dg 0 := by
    have h0 : HasFDerivAt (fun x : Fin 2 → ℝ => 1 + x 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) 0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt).const_add 1
    simpa [gMap, dg] using h0.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hpos : (gMap 0).PosDef := by
    simpa [gMap] using (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef)
  have hderiv := coord_deriv_inv_metric_eq hg hpos 0 0 0
  have hgx : gMap 0 = 1 := by simp [gMap]
  have hdg0 : dg (Pi.single 0 1) = 1 := by simp [dg]
  refine ⟨?_, ?_⟩
  · simpa [hgx, hdg0] using hderiv.1
  · simpa [hgx, hdg0] using hderiv.2

theorem test_para_kahler_and_dikin_ellipsoid_witness :
    (∃ (P : ParaKahlerHessianSpace 2) (X Y : (Fin 2 → ℝ) × (Fin 2 → ℝ)),
      ParaKahlerHessianSpace.productStructure X ≠ X ∧
      P.neutralMetric (ParaKahlerHessianSpace.productStructure X)
        (ParaKahlerHessianSpace.productStructure Y) = -P.neutralMetric X Y ∧
      P.neutralMetric X Y ≠ 0 ∧
      P.symplecticForm X Y = -P.symplecticForm Y X ∧
      P.symplecticForm X Y ≠ 0) ∧
    (0 < harmonicCubicJet2.toParaKahler.neutralMetric (![1, 0], 0) (![1, 0], 0) ∧
      harmonicCubicJet2.toParaKahler.neutralMetric (0, ![0, 1]) (0, ![0, 1]) < 0) ∧
    harmonicCubicJet2.toParaKahler.symplecticForm (![1, 2], ![1, 2]) (![3, 4], ![3, 4]) = 0 ∧
    (0 : Fin 2 → ℝ) ∈ testDikinEllipsoid2.toSet ∧
    (![(1 / 2 : ℝ), 1] : Fin 2 → ℝ) ∈ testDikinEllipsoid2.toSet ∧
    (![(1 : ℝ), 0] : Fin 2 → ℝ) ∉ testDikinEllipsoid2.toSet ∧
    Convex ℝ testDikinEllipsoid2.toSet := by
  have hsplit := harmonicCubicJet2.toParaKahler.neutral_metric_split_signature
    (u := ![1, 0]) (v := ![0, 1])
    (by intro h; have h0 := congrFun h 0; norm_num at h0)
    (by intro h; have h1 := congrFun h 1; norm_num at h1)
  have hlag := (harmonicCubicJet2.toParaKahler.eigenspaces_null_and_lagrangian ![1, 2] ![3, 4]).2.2.2.2.1
  have hmem : (![(1 / 2 : ℝ), 1] : Fin 2 → ℝ) ∈ testDikinEllipsoid2.toSet := by
    rw [DikinEllipsoid.mem_to_set_iff]
    simp [testDikinEllipsoid2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  have hnot : (![(1 : ℝ), 0] : Fin 2 → ℝ) ∉ testDikinEllipsoid2.toSet := by
    rw [DikinEllipsoid.mem_to_set_iff]
    simp [testDikinEllipsoid2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  exact ⟨para_kahler_nontrivial_two_witness, hsplit, hlag,
    testDikinEllipsoid2.zero_mem_dikin_ellipsoid (by norm_num [testDikinEllipsoid2]),
    hmem, hnot, testDikinEllipsoid2.convex_dikin_ellipsoid⟩

end HessianAcceptance

-- ============================================================================
-- Section 4: Module 2 — Corrected Poincaré Mathematics vs. Poetry Duality
-- ============================================================================

section PoincareAcceptance

open InfoGeometry.Categorical.PoincareMathPoetryDuality

theorem test_poincare_is_math_and_poetry_quotient_witness :
    (IsMath (0 : Fin 2) 1 ↔ ∃ f : (0 : Fin 2) ⟶ 1, CategoryTheory.IsIso f) ∧
    (0 : Fin 2) ≠ 1 ∧
    mathClassMk (0 : Fin 2) = mathClassMk (1 : Fin 2) ∧
    poetryQuotientMk venusSynonymRel "morning_star" =
      poetryQuotientMk venusSynonymRel "evening_star" ∧
    poetryQuotientLift
      (fun s => if s = "morning_star" ∨ s = "evening_star" then "venus" else s)
      (by
        intro x y hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
      (poetryQuotientMk venusSynonymRel "morning_star") = "venus" := by
  refine ⟨is_math_iff_exists_is_iso 0 1, fin2_zero_ne_one,
    math_class_mk_eq_iff.mpr fin2_zero_iso_one,
    poetry_quotient_mk_eq_of_rel (Or.inl ⟨rfl, rfl⟩), ?_⟩
  change (if ("morning_star" = "morning_star" ∨ "morning_star" = "evening_star")
    then "venus" else "morning_star") = "venus"
  simp

theorem test_poincare_repaired_structure_and_skeletal_collapse_contrast :
    ((0 : Fin 2) ≠ 1 ∧
      IsMath (0 : Fin 2) 1 ∧
      fin2PoincareStructure.mathName 0 = fin2PoincareStructure.mathName 1 ∧
      ¬ Function.Injective fin2PoincareStructure.mathName) ∧
    (IsPoeticRel fin2PoincareStructure.poetryRel ∧
      poetryQuotientMk venusSynonymRel "morning_star" =
        poetryQuotientMk venusSynonymRel "evening_star") ∧
    (IsProperMathAbstraction threeThingPoincareStructure ∧
      IsPoeticRel threeThingPoincareStructure.poetryRel) ∧
    (mathNameOnClasses threeThingPoincareStructure (mathClassMk ThreeThing.venusMorning) =
      mathNameOnClasses threeThingPoincareStructure (mathClassMk ThreeThing.venusEvening) ∧
      ThreeThing.venusMorning ≠ ThreeThing.venusEvening) ∧
    (IsPoeticRel threeThingPoincareStructure.poetryRel ↔
      IsMathRel (transposeNamingRel threeThingPoincareStructure.poetryRel)) ∧
    (¬ ∃ math : Fin 2 ≃ Fin 2,
      ∀ {x y : Fin 2}, Nonempty (x ≅ y) → math x = math y) := by
  refine ⟨fin2_poincare_math_witness, fin2_poincare_poetry_witness,
    three_thing_poincare_proper_abstraction_and_poetry,
    ⟨?_, by decide⟩,
    (poincare_structure_duality_and_collision threeThingPoincareStructure).1,
    no_iso_invariant_equiv_on_fin2⟩
  change threeThingPoincareStructure.mathName ThreeThing.venusMorning =
    threeThingPoincareStructure.mathName ThreeThing.venusEvening
  rfl

end PoincareAcceptance

-- ============================================================================
-- Section 5: Module 3 — `Cl(5,5)` 32D Spinors, Parabolic `p`, Drazin, `(1,3)⊕(4,2)`
-- ============================================================================

section Cl55AndSignatureAcceptance

open InfoGeometry.Clifford.Cl55Spinor32AndSignatureSplit
open InfoGeometry.Clifford.SpinorRep
open InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras
open InfoGeometry.Orthogonal.O55RelativisticSubalgebras
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Algebra

private def testSo13Elt :
    skewAdjointMatricesLieSubalgebra eta13Split where
  val := !![0, 0, 0, 0; 0, 0, 1, 0; 0, -1, 0, 0; 0, 0, 0, 0]
  property := by
    rw [mem_skewAdjoint_iff_add_eq_zero]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [eta13Split, sign13Split, Matrix.mul_apply, Fin.sum_univ_four]

private def testSo42Elt :
    skewAdjointMatricesLieSubalgebra eta42Split where
  val := !![0, 1, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0;
            0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0]
  property := by
    rw [mem_skewAdjoint_iff_add_eq_zero]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [eta42Split, sign42Split, Matrix.mul_apply, Fin.sum_univ_six]

theorem test_cl55_associative_32d_spinor_vs_split_octonion :
    (∀ a b c : Cl_split 5, (a * b) * c = a * (b * c)) ∧
    Module.finrank ℝ (Cl_split 5) = 1024 ∧
    Module.finrank ℝ SpinorExterior5 = 32 ∧
    (IsCompl spinorExterior5Even spinorExterior5Odd ∧
      Module.finrank ℝ spinorExterior5Even = 16 ∧
      Module.finrank ℝ spinorExterior5Odd = 16) ∧
    ((∃ x y z : ZornVectorMatrix ℝ,
      ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) z ≠
        ZornVectorMatrix.mul x (ZornVectorMatrix.mul y z)) ∧
      Module.finrank ℝ (ZornVectorMatrix ℝ) = 8 ∧
      (∀ f : ZornVectorMatrix ℝ → Cl_split 5,
        (∀ x y : ZornVectorMatrix ℝ, f (ZornVectorMatrix.mul x y) = f x * f y) →
        ¬ Function.Injective f)) := by
  exact ⟨cl55_assoc.1, cl55_finrank.2, spinor_exterior5_finrank.2.2,
    ⟨spinor_exterior5_chiral_split.1, spinor_exterior5_chiral_split.2.1,
      spinor_exterior5_chiral_split.2.2.1⟩,
    split_octonion_nonassoc_witness⟩

theorem test_parabolic_p35_tractor_and_infinity_twistor :
    Module.finrank ℝ wittIsotropicSubspace = 5 ∧
    Module.finrank ℝ wittParabolicSubalgebra = 35 ∧
    (∀ X Y : so55Witt55Lie,
      X ∈ wittGradePlusSubalgebra → Y ∈ wittGradePlusSubalgebra → ⁅X, Y⁆ = 0) ∧
    (Module.finrank ℝ tractorF1 = 1 ∧
      Module.finrank ℝ tractorF0 = 9 ∧
      Module.finrank ℝ (Fin 5 ⊕ Fin 5 → ℝ) = 10) ∧
    (infinityTwistorRad ≠ 0 ∧ infinityTwistorRad * infinityTwistorRad = 0) ∧
    (LinearMap.range (Matrix.mulVecLin infinityTwistorRad) ≤
      LinearMap.ker (Matrix.mulVecLin infinityTwistorRad) ∧
      LinearMap.range (Matrix.mulVecLin infinityTwistorRad) ≤ wittIsotropicSubspace) := by
  exact ⟨witt_isotropic_finrank, parabolic_subalgebra_finrank.1,
    parabolic_nilradical_abelian_closure.1,
    ⟨tractor_filtration_preserved.2.2.2.1, tractor_filtration_preserved.2.2.2.2.1,
      tractor_filtration_preserved.2.2.2.2.2.1⟩,
    infinity_twistor_sq_zero,
    ⟨infinity_twistor_scale_selection.1, infinity_twistor_scale_selection.2.1⟩⟩

theorem test_drazin_index2_split_concrete_witness :
    let C : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 3]
    let C_inv : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, 1 / 3]
    let N : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let A : Matrix (Fin 4) (Fin 4) ℝ := blockDiag C N
    let drazinInv : Matrix (Fin 4) (Fin 4) ℝ := blockDiag C_inv (0 : Matrix (Fin 2) (Fin 2) ℝ)
    let projCore : Matrix (Fin 4) (Fin 4) ℝ :=
      blockDiag (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)
    IsIndexTwoNilpotent N ∧
    IsDrazinInverse N (0 : Matrix (Fin 2) (Fin 2) ℝ) 2 ∧
    IsDrazinInverse A drazinInv 2 ∧
    A * drazinInv = projCore ∧
    projCore * blockDiag (0 : Matrix (Fin 2) (Fin 2) ℝ) N = 0 := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 3]
  let C_inv : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, 1 / 3]
  let N : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  have hC1 : C * C_inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [C, C_inv, Matrix.mul_apply]
  have hC2 : C_inv * C = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [C, C_inv, Matrix.mul_apply]
  have hN : IsIndexTwoNilpotent N := by
    refine ⟨?_, ?_⟩
    · intro h
      have h01 := congrFun (congrFun h 0) 1
      norm_num [N] at h01
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [N, Matrix.mul_apply]
  have hd := drazin_core_nilpotent_split C C_inv hC1 hC2 N hN
  exact ⟨hN, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.2⟩

theorem test_signature55_split_13_42_witness :
    blockDiag46 eta13Split eta42Split = eta55Split1342 ∧
    (Finset.univ.filter fun i : Fin 10 => sign55Split1342 i = 1).card = 5 ∧
    (Finset.univ.filter fun i : Fin 10 => sign55Split1342 i = -1).card = 5 ∧
    so13EmbedIn55Split testSo13Elt ≠ 0 ∧
    so42EmbedIn55Split testSo42Elt ≠ 0 ∧
    ⁅so13EmbedIn55Split testSo13Elt, so42EmbedIn55Split testSo42Elt⁆ = 0 := by
  refine ⟨signature55_split_13_42.1, signature55_split_13_42.2.1,
    signature55_split_13_42.2.2.1, ?_, ?_, so13_so42_commute_in_so55 testSo13Elt testSo42Elt⟩
  · intro h
    have h12 := congrFun (congrFun (congrArg Subtype.val h) 1) 2
    simp [so13EmbedIn55Split, embed13In10, blockDiag46, blockDiag, testSo13Elt,
      Matrix.reindex_apply, finSumFinEquiv, Fin.addCases] at h12
  · intro h
    have h45 := congrFun (congrFun (congrArg Subtype.val h) 4) 5
    simp [so42EmbedIn55Split, embed42In10, blockDiag46, blockDiag, testSo42Elt,
      Matrix.reindex_apply, finSumFinEquiv, Fin.addCases] at h45

end Cl55AndSignatureAcceptance

-- ============================================================================
-- Section 6: Module 4 — Lie Ball `D_IV^4`, Minkowski Cayley, Dikin Barrier, Klein Parity
-- ============================================================================

section LieBallAndKleinAcceptance

open InfoGeometry.Projective.LieBallCartanD4AndKleinParity

private def testInteriorZ : Fin 4 → ℂ :=
  ![(1 / 2 : ℂ), Complex.I / 3, 0, 0]

private def testShilovZ : Fin 4 → ℂ :=
  ![(1 : ℂ), 0, 0, 0]

theorem test_lie_ball4_dikin_equivalence_witness :
    InLieBall (0 : Fin 4 → ℂ) ∧
    InLieBall testInteriorZ ∧
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (pauliMatrixOfVec testInteriorZ)ᴴ * pauliMatrixOfVec testInteriorZ).PosDef ∧
    0 < dikinBarrier testInteriorZ ∧
    OnShilovBoundary testShilovZ ∧
    ¬ InLieBall testShilovZ ∧
    (pauliMatrixOfVec testShilovZ)ᴴ * pauliMatrixOfVec testShilovZ = 1 ∧
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (pauliMatrixOfVec testShilovZ)ᴴ * pauliMatrixOfVec testShilovZ).det = 0 := by
  have hnorm_int : lieNormSq testInteriorZ = (13 / 36 : ℝ) := by
    simp [lieNormSq, testInteriorZ, Fin.sum_univ_four]
    norm_num
  have hhol_int : Complex.normSq (lieHolomorphicSq testInteriorZ) = (25 / 1296 : ℝ) := by
    have hsq : lieHolomorphicSq testInteriorZ = ((5 / 36 : ℝ) : ℂ) := by
      simp [lieHolomorphicSq, testInteriorZ, Fin.sum_univ_four]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hsq, Complex.normSq_ofReal]
    norm_num
  have hin_int : InLieBall testInteriorZ := by
    unfold InLieBall
    rw [hnorm_int, hhol_int]
    constructor <;> norm_num
  have hpd_int : ((1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (pauliMatrixOfVec testInteriorZ)ᴴ * pauliMatrixOfVec testInteriorZ).PosDef :=
    (in_lie_ball4_iff_dikin_pos_def testInteriorZ).mp hin_int
  have hbar_int : 0 < dikinBarrier testInteriorZ :=
    dikin_barrier_pos hin_int (by rw [hnorm_int]; norm_num)
  have hshilov : OnShilovBoundary testShilovZ := by
    have hreal : testShilovZ = fun i => ((![(1 : ℝ), 0, 0, 0] i : ℝ) : ℂ) := by
      ext i
      fin_cases i <;> simp [testShilovZ]
    rw [hreal, shilov_real_unit_sphere]
    simp [Fin.sum_univ_four]
  have hnot_in : ¬ InLieBall testShilovZ := by
    intro h
    have h1 : lieNormSq testShilovZ = 1 := hshilov.1
    linarith [h.1]
  have hhor := shilov_implies_horizon_det_zero hshilov
  exact ⟨in_lie_ball_zero 4, hin_int, hpd_int, hbar_int, hshilov, hnot_in, hhor.1, hhor.2⟩

theorem test_cayley_minkowski_shilov_and_future_tube_witness :
    let Z_herm : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let ZpI_inv_herm : Matrix (Fin 2) (Fin 2) ℂ :=
      !![(1 - Complex.I) / 2, 0; 0, (-1 - Complex.I) / 2]
    let W_shilov := cayleyTransform2 Z_herm ZpI_inv_herm
    let Z_tube : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let ZpI_inv_tube : Matrix (Fin 2) (Fin 2) ℂ :=
      (-(Complex.I / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let W_tube := cayleyTransform2 Z_tube ZpI_inv_tube
    (W_shilovᴴ * W_shilov = 1 ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) - W_shilovᴴ * W_shilov).det = 0) ∧
    (((1 : Matrix (Fin 2) (Fin 2) ℂ) - W_tubeᴴ * W_tube).PosDef ∧
      InLieBall (vecOfPauliMatrix W_tube)) := by
  let Z_herm : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  let ZpI_inv_herm : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(1 - Complex.I) / 2, 0; 0, (-1 - Complex.I) / 2]
  have hHerm : Z_herm.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z_herm, Matrix.conjTranspose_apply]
  have hL_herm : ZpI_inv_herm * (Z_herm + Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z_herm, ZpI_inv_herm, Matrix.mul_apply, Fin.sum_univ_two] <;>
      (ring_nf; rw [Complex.I_sq]; ring)
  have hshilov := cayley_minkowski_shilov_unitary Z_herm ZpI_inv_herm hHerm hL_herm
  let Z_tube : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let ZpI_inv_tube : Matrix (Fin 2) (Fin 2) ℂ :=
    (-(Complex.I / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hIm_eq : imagPart2 Z_tube = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    unfold imagPart2
    have hZ_conj : Z_tubeᴴ = (-Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp [Z_tube, Matrix.conjTranspose_smul, Complex.conj_I]
    rw [hZ_conj, ← sub_smul, smul_smul]
    have hc : -(Complex.I / 2) * (Complex.I - -Complex.I) = 1 := by
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hc, one_smul]
  have hIm_pd : (imagPart2 Z_tube).PosDef := by
    rw [hIm_eq]
    exact Matrix.PosDef.one
  have hL_tube : ZpI_inv_tube * (Z_tube + Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
    rw [← add_smul, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]
    have hc : -(Complex.I / 2) * (Complex.I + Complex.I) = 1 := by
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hc, one_smul]
  exact ⟨hshilov, cayley_future_tube_in_lie_ball4 Z_tube ZpI_inv_tube hIm_pd hL_tube⟩

theorem test_dikin_barrier_hessian_pos_def_witness :
    pauliSigma1 ≠ 0 ∧
    (∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (dikinBarrierLine pauliSigma1) (dikinBarrierLineDeriv pauliSigma1 t) t) ∧
    HasDerivAt (dikinBarrierLineDeriv pauliSigma1)
      (2 * (pauliSigma1ᴴ * pauliSigma1).trace.re) 0 ∧
    (pauliSigma1ᴴ * pauliSigma1).trace.re = 2 ∧
    0 < (pauliSigma1ᴴ * pauliSigma1).trace.re := by
  have hne : pauliSigma1 ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [pauliSigma1] at h01
  have hd := dikin_barrier_hessian_pos_def pauliSigma1
  have htr : (pauliSigma1ᴴ * pauliSigma1).trace.re = 2 := by
    have hsq : pauliSigma1ᴴ * pauliSigma1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pauliSigma1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    rw [hsq, Matrix.trace_one, Fintype.card_fin]
    norm_num
  exact ⟨hne, hd.1, hd.2.1, htr, (hd.2.2 hne).1⟩

theorem test_klein_glide_and_conjugation_involution_witness :
    lieConj (lieConj testInteriorZ) = testInteriorZ ∧
    InLieBall (lieConj testInteriorZ) ∧
    pauliSigma2 * (pauliMatrixOfVec testInteriorZ).map star * pauliSigma2 =
      pauliMatrixOfVec (lieConj testInteriorZ) ∧
    ((kleinGlide (kleinGlide (1 / 2) (Real.pi / 4)).1
        (kleinGlide (1 / 2) (Real.pi / 4)).2).1 = (1 / 2 : ℝ) + 2 * Real.pi ∧
      (kleinGlide (kleinGlide (1 / 2) (Real.pi / 4)).1
        (kleinGlide (1 / 2) (Real.pi / 4)).2).2 = Real.pi / 4) ∧
    (¬ ∃ k₁ k₂ : ℤ,
      (kleinGlide (1 / 2) (Real.pi / 4)).1 - (1 / 2 : ℝ) = (k₁ : ℝ) * (2 * Real.pi) ∧
      (kleinGlide (1 / 2) (Real.pi / 4)).2 - (Real.pi / 4) = (k₂ : ℝ) * (2 * Real.pi)) ∧
    kleinGlideJacobian.det = -1 ∧
    (∃ k : ℤ, (crosscapReflect 0 0).2 - 0 = (k : ℝ) * (2 * Real.pi)) ∧
    (¬ ∃ k : ℤ, (crosscapReflect 0 (Real.pi / 4)).2 - (Real.pi / 4) =
      (k : ℝ) * (2 * Real.pi)) := by
  have hfix0 : ∃ k : ℤ, (crosscapReflect 0 0).2 - 0 = (k : ℝ) * (2 * Real.pi) :=
    (crosscap_fixed_locus_iff_sin_zero 0 0).mpr Real.sin_zero
  have hnofix : ¬ ∃ k : ℤ, (crosscapReflect 0 (Real.pi / 4)).2 - (Real.pi / 4) =
      (k : ℝ) * (2 * Real.pi) := by
    rw [crosscap_fixed_locus_iff_sin_zero, Real.sin_pi_div_four]
    positivity
  exact ⟨lie_conj_involutive 4 testInteriorZ,
    (in_lie_ball_lie_conj testInteriorZ).mpr (test_lie_ball4_dikin_equivalence_witness.2.1),
    (pauli_conj_equivariant testInteriorZ).1,
    klein_glide_sq_mod_two_pi (1 / 2) (Real.pi / 4),
    klein_glide_no_fixed_point_mod_two_pi (1 / 2) (Real.pi / 4),
    klein_glide_det_neg_one.1,
    hfix0, hnofix⟩

end LieBallAndKleinAcceptance

-- ============================================================================
-- Section 7: `#print axioms` Spot Checks Across All 4 Modules & Test Witnesses
-- ============================================================================

#print axioms InfoGeometry.PureMath.HessianAmariMongeAmpereCurvature.coord_riemann_alpha_eq
#print axioms InfoGeometry.PureMath.HessianAmariMongeAmpereCurvature.has_fderiv_at_inv_metric_comp
#print axioms InfoGeometry.PureMath.HessianAmariMongeAmpereCurvature.monge_ampere_koszul_ricci_flat
#print axioms InfoGeometry.PureMath.HessianAmariMongeAmpereCurvature.monge_ampere_local_nonzero_riemannian_ricci_witness
#print axioms InfoGeometry.PureMath.HessianAmariMongeAmpereCurvature.para_kahler_nontrivial_two_witness
#print axioms InfoGeometry.PureMath.HessianAmariMongeAmpereCurvature.DikinEllipsoid.convex_dikin_ellipsoid

#print axioms InfoGeometry.Categorical.PoincareMathPoetryDuality.is_math_iff_exists_is_iso
#print axioms InfoGeometry.Categorical.PoincareMathPoetryDuality.math_name_factors_through_math_classes
#print axioms InfoGeometry.Categorical.PoincareMathPoetryDuality.three_thing_poincare_proper_abstraction_and_poetry
#print axioms InfoGeometry.Categorical.PoincareMathPoetryDuality.equiv_math_forces_skeletal_collapse
#print axioms InfoGeometry.Categorical.PoincareMathPoetryDuality.no_iso_invariant_equiv_on_fin2

#print axioms InfoGeometry.Clifford.Cl55Spinor32AndSignatureSplit.cl55_assoc
#print axioms InfoGeometry.Clifford.Cl55Spinor32AndSignatureSplit.spinor_exterior5_finrank
#print axioms InfoGeometry.Clifford.Cl55Spinor32AndSignatureSplit.spinor_exterior5_chiral_split
#print axioms InfoGeometry.Clifford.Cl55Spinor32AndSignatureSplit.split_octonion_nonassoc_witness
#print axioms InfoGeometry.Clifford.Cl55Spinor32AndSignatureSplit.parabolic_subalgebra_finrank
#print axioms InfoGeometry.Clifford.Cl55Spinor32AndSignatureSplit.infinity_twistor_sq_zero
#print axioms InfoGeometry.Clifford.Cl55Spinor32AndSignatureSplit.drazin_core_nilpotent_split
#print axioms InfoGeometry.Clifford.Cl55Spinor32AndSignatureSplit.signature55_split_13_42

#print axioms InfoGeometry.Projective.LieBallCartanD4AndKleinParity.in_lie_ball4_iff_dikin_pos_def
#print axioms InfoGeometry.Projective.LieBallCartanD4AndKleinParity.cayley_minkowski_shilov_unitary
#print axioms InfoGeometry.Projective.LieBallCartanD4AndKleinParity.cayley_future_tube_in_lie_ball4
#print axioms InfoGeometry.Projective.LieBallCartanD4AndKleinParity.dikin_barrier_hessian_pos_def
#print axioms InfoGeometry.Projective.LieBallCartanD4AndKleinParity.pauli_conj_equivariant
#print axioms InfoGeometry.Projective.LieBallCartanD4AndKleinParity.klein_glide_no_fixed_point_mod_two_pi

#print axioms AuditPoincareHessianLieBallAcceptanceTests.test_hessian_curvature_separation_and_bianchi
#print axioms AuditPoincareHessianLieBallAcceptanceTests.test_monge_ampere_koszul_vs_riemannian_ricci
#print axioms AuditPoincareHessianLieBallAcceptanceTests.test_hessian_inv_metric_fderiv_witness
#print axioms AuditPoincareHessianLieBallAcceptanceTests.test_para_kahler_and_dikin_ellipsoid_witness
#print axioms AuditPoincareHessianLieBallAcceptanceTests.test_poincare_is_math_and_poetry_quotient_witness
#print axioms AuditPoincareHessianLieBallAcceptanceTests.test_poincare_repaired_structure_and_skeletal_collapse_contrast
#print axioms AuditPoincareHessianLieBallAcceptanceTests.test_cl55_associative_32d_spinor_vs_split_octonion
#print axioms AuditPoincareHessianLieBallAcceptanceTests.test_parabolic_p35_tractor_and_infinity_twistor
#print axioms AuditPoincareHessianLieBallAcceptanceTests.test_drazin_index2_split_concrete_witness
#print axioms AuditPoincareHessianLieBallAcceptanceTests.test_signature55_split_13_42_witness
#print axioms AuditPoincareHessianLieBallAcceptanceTests.test_lie_ball4_dikin_equivalence_witness
#print axioms AuditPoincareHessianLieBallAcceptanceTests.test_cayley_minkowski_shilov_and_future_tube_witness
#print axioms AuditPoincareHessianLieBallAcceptanceTests.test_dikin_barrier_hessian_pos_def_witness
#print axioms AuditPoincareHessianLieBallAcceptanceTests.test_klein_glide_and_conjugation_involution_witness

end AuditPoincareHessianLieBallAcceptanceTests

end

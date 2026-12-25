/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering
import InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Ellipsoid → Plücker–Klein → Drazin & Parafermion Acceptance & Axiom Audit

Black-box acceptance tests, concrete non-vacuous witnesses, Trap T16 witnesses,
and programmatic `Lean.collectAxioms` / `#print axioms` verification across:
1. `InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering` (M1)
2. `InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge` (M2)
-/

set_option autoImplicit false

noncomputable section

namespace EllipsoidKleinDrazinAcceptanceTests

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
open Lean Elab Command
open InfoGeometry.Projective.KleinQuadricPlucker
open InfoGeometry.Projective.KleinQuadricPlucker.Plucker6
open InfoGeometry.Quantum.PauliSoldering
open InfoGeometry.Twistor.PenroseIncidence
open InfoGeometry.Twistor.PluckerInfinityChart
open InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Canonical.TwoSheetedNilpotentCondensateVortexMass
open InfoGeometry.Algebra.OperatorCyclotomicParafermions
open InfoGeometry.Algebra.ZornMatrix
open InfoGeometry.QuantumPhysics.ParafermionicFourVector
open InfoGeometry.Analysis.ComplexMatrixLogDetCalculus
open InfoGeometry.Analysis.PositiveMatrixDikin
open InfoGeometry.Geometry.LegendreDifferential
open InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering
open InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering,
    `InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge
  ]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Target module not imported: {target}"

  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut ownerCounts : NameMap Nat := {}
  let mut totalDecls : Nat := 0
  let mut disallowedAxiomCount : Nat := 0
  let mut unsafeCount : Nat := 0
  let mut allAxioms : Array Name := #[]
  let mut errors : Array String := #[]

  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !targets.contains owner then continue
    let isCompilerCtorIdxImpl := !info.isAxiom && match name with
      | .str (.str _ "ctorIdx") "_impl" => name.isInternalDetail
      | _ => false
    if isCompilerCtorIdxImpl then continue
    let isUnsafeRec := !info.isAxiom && name.isInternalDetail && name.toString.endsWith "_unsafe_rec"
    if isUnsafeRec then continue
    if info.isUnsafe || info.isPartial then
      unsafeCount := unsafeCount + 1
      errors := errors.push s!"Unsafe or partial declaration in {owner}: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        disallowedAxiomCount := disallowedAxiomCount + 1
        errors := errors.push s!"Disallowed axiom {ax} in {name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    totalDecls := totalDecls + 1
    ownerCounts := ownerCounts.insert owner ((ownerCounts.find? owner).getD 0 + 1)

  for target in targets do
    let mc := (ownerCounts.find? target).getD 0
    if mc == 0 then
      errors := errors.push s!"Zero declarations audited in {target}"
    logInfo m!"AUDIT_MODULE|{target}|{mc}"

  let requiredDecls : Array (Name × Name) := #[
    (`InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering,
      `InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering.triaxial_eq_whitening_quad_form),
    (`InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering,
      `InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering.ellipsoid_plucker_on_klein),
    (`InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering,
      `InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering.ellipsoid_plucker_fixed_radial_section),
    (`InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering,
      `InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering.ellipsoid_plucker_injective_and_skew_incidence),
    (`InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering,
      `InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering.ellipsoid_pole_free_null_spinor_atlas),
    (`InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering,
      `InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering.ellipsoid_interior_strictly_positive_and_barrier),
    (`InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering,
      `InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering.dikin_hessian_traceless_pauli_ellipsoid),
    (`InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge,
      `InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge.ellipsoid_is_drazin_inverse_index_one),
    (`InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge,
      `InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge.ellipsoid_drazin_projectors_and_null_condensate),
    (`InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge,
      `InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge.ellipsoid_boundary_vortex_mass_and_cyclotomic_clock),
    (`InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge,
      `InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge.ellipsoid_split_zorn_twin_state_null_iff),
    (`InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge,
      `InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge.ellipsoid_parafermion_four_vector_general_k),
    (`InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge,
      `InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge.ellipsoid_klein_twistor_drazin_parafermion_master)
  ]

  for (expectedOwner, decl) in requiredDecls do
    match env.getModuleIdxFor? decl with
    | none => errors := errors.push s!"Missing required declaration: {decl}"
    | some idx =>
      let owner := env.header.moduleNames[idx.toNat]!
      if owner != expectedOwner then
        errors := errors.push s!"Declaration {decl} owned by {owner}, expected {expectedOwner}"

  let allAxiomsSorted := allAxioms.qsort Name.lt
  logInfo m!"AUDIT_SUMMARY|total={totalDecls}|disallowed={disallowedAxiomCount}|unsafe={unsafeCount}|axioms={allAxiomsSorted}"
  unless errors.isEmpty do
    throwError (String.intercalate "\n" errors.toList)

-- ============================================================================
-- Section 2: Trap T16 Non-Commutativity Witnesses
-- ============================================================================

section TrapT16Witnesses

theorem t16_mat2_complex : ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  mat2c_noncomm_witness

theorem t16_mat2_real : ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  mat2r_drazin_noncomm_witness

theorem t16_mat3_real : ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  mat3r_noncomm_witness

theorem t16_mat4_bruhat_complex :
    ∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, A * B ≠ B * A :=
  mat4c_bruhat_noncomm_witness

end TrapT16Witnesses

-- ============================================================================
-- Section 3: Concrete Triaxial (a,b,c) = (2,3,4) Acceptance Checks
-- ============================================================================

section TriaxialAcceptance

private def sampleWhitening : DikinMetricWhitening :=
  DikinMetricWhitening.ofTriaxial sampleTriaxialParams

private def samplePtX : Fin 3 → ℝ := ![2, 0, 0]
private def samplePtY : Fin 3 → ℝ := ![0, 3, 0]
private def samplePtInterior : Fin 3 → ℝ := ![1, 0, 0]

private lemma sample_pt_x_on_shell :
    ellipsoidQuadForm sampleWhitening samplePtX = sampleWhitening.R ^ 2 := by
  rw [sampleWhitening, triaxial_eq_whitening_quad_form]
  simp [DikinMetricWhitening.ofTriaxial, sampleTriaxialParams, triaxialQuadForm, samplePtX]

private lemma sample_pt_y_on_shell :
    ellipsoidQuadForm sampleWhitening samplePtY = sampleWhitening.R ^ 2 := by
  rw [sampleWhitening, triaxial_eq_whitening_quad_form]
  simp [DikinMetricWhitening.ofTriaxial, sampleTriaxialParams, triaxialQuadForm, samplePtY]

private lemma sample_pt_x_ne_y : samplePtX ≠ samplePtY := by
  intro h
  have h0 := congrFun h 0
  norm_num [samplePtX, samplePtY] at h0

private def sampleNullSpinor : Spinor2 :=
  ![-(1 / Real.sqrt 2 : ℂ), (1 / Real.sqrt 2 : ℂ)]

private lemma sample_null_spinor_ker :
    ellipsoidSolder sampleWhitening.R sampleWhitening.L samplePtX *ᵥ sampleNullSpinor = 0 := by
  have hLx0 : (sampleWhitening.L *ᵥ samplePtX) 0 = 1 := by
    simp [sampleWhitening, DikinMetricWhitening.ofTriaxial, triaxialWhiteningMatrix,
      sampleTriaxialParams, samplePtX, Matrix.mulVec_diagonal]
  have hLx1 : (sampleWhitening.L *ᵥ samplePtX) 1 = 0 := by
    simp [sampleWhitening, DikinMetricWhitening.ofTriaxial, triaxialWhiteningMatrix,
      sampleTriaxialParams, samplePtX, Matrix.mulVec_diagonal]
  have hLx2 : (sampleWhitening.L *ᵥ samplePtX) 2 = 0 := by
    have h2 : (![(2 : ℝ)⁻¹, 3⁻¹, 4⁻¹] : Fin 3 → ℝ) 2 = 4⁻¹ := rfl
    simp [sampleWhitening, DikinMetricWhitening.ofTriaxial, triaxialWhiteningMatrix,
      sampleTriaxialParams, samplePtX, Matrix.mulVec_diagonal, h2]
  unfold ellipsoidSolder ellipsoidVec4
  rw [solder_explicit, hLx0, hLx1, hLx2]
  ext i
  fin_cases i <;>
    simp [sampleWhitening, DikinMetricWhitening.ofTriaxial, sampleNullSpinor,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma sample_null_spinor_unit :
    star sampleNullSpinor ⬝ᵥ sampleNullSpinor = 1 := by
  have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hconj : (starRingEnd ℂ) (1 / (Real.sqrt 2 : ℂ)) = 1 / (Real.sqrt 2 : ℂ) := by simp
  have hconj2 : (starRingEnd ℂ) (-(1 / (Real.sqrt 2 : ℂ))) = -(1 / (Real.sqrt 2 : ℂ)) := by simp
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, sampleNullSpinor,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, hconj, hconj2]
  field_simp [hsqrt_ne]
  rw [hsq]
  norm_num

theorem triaxial_234_plucker_klein_and_incidence_acceptance :
    let P₁ := ellipsoidPlucker sampleWhitening.R sampleWhitening.L samplePtX
    let P₂ := ellipsoidPlucker sampleWhitening.R sampleWhitening.L samplePtY
    let X₁ := ellipsoidSolder sampleWhitening.R sampleWhitening.L samplePtX
    let X₂ := ellipsoidSolder sampleWhitening.R sampleWhitening.L samplePtY
    triaxialQuadForm sampleTriaxialParams samplePtX = 1 ∧
      triaxialQuadForm sampleTriaxialParams samplePtY = 1 ∧
      kleinQ P₁ = 0 ∧
      kleinQ P₂ = 0 ∧
      P₁.p01 = 0 ∧
      P₂.p01 = 0 ∧
      P₁.p03 - P₁.p12 = 2 ∧
      P₂.p03 - P₂.p12 = 2 ∧
      P₁.p23 = 1 ∧
      P₁ ≠ P₂ ∧
      incidencePlane X₁ ⊓ incidencePlane X₂ = ⊥ ∧
      kleinPolar P₁ P₂ ≠ 0 := by
  have ht1 : triaxialQuadForm sampleTriaxialParams samplePtX = 1 := by
    simp [sampleTriaxialParams, triaxialQuadForm, samplePtX]
  have ht2 : triaxialQuadForm sampleTriaxialParams samplePtY = 1 := by
    simp [sampleTriaxialParams, triaxialQuadForm, samplePtY]
  have hq1 := ellipsoid_plucker_on_klein sampleWhitening samplePtX
  have hq2 := ellipsoid_plucker_on_klein sampleWhitening samplePtY
  have hp01_1 := (ellipsoid_shell_iff_klein_p01_zero sampleWhitening samplePtX).mp sample_pt_x_on_shell
  have hp01_2 := (ellipsoid_shell_iff_klein_p01_zero sampleWhitening samplePtY).mp sample_pt_y_on_shell
  have hsec1 := ellipsoid_plucker_fixed_radial_section sampleWhitening samplePtX
  have hsec2 := ellipsoid_plucker_fixed_radial_section sampleWhitening samplePtY
  have hR1 : (sampleWhitening.R : ℂ) = 1 := by
    simp [sampleWhitening, DikinMetricWhitening.ofTriaxial]
  have hdiff1 :
      (ellipsoidPlucker sampleWhitening.R sampleWhitening.L samplePtX).p03 -
        (ellipsoidPlucker sampleWhitening.R sampleWhitening.L samplePtX).p12 = 2 := by
    simpa [hR1] using hsec1.1
  have hdiff2 :
      (ellipsoidPlucker sampleWhitening.R sampleWhitening.L samplePtY).p03 -
        (ellipsoidPlucker sampleWhitening.R sampleWhitening.L samplePtY).p12 = 2 := by
    simpa [hR1] using hsec2.1
  have hinj := ellipsoid_plucker_injective_and_skew_incidence sampleWhitening samplePtX samplePtY
  have hP_ne :
      ellipsoidPlucker sampleWhitening.R sampleWhitening.L samplePtX ≠
        ellipsoidPlucker sampleWhitening.R sampleWhitening.L samplePtY := by
    intro h
    exact sample_pt_x_ne_y (hinj.1.mp h)
  have hskew :
      incidencePlane (ellipsoidSolder sampleWhitening.R sampleWhitening.L samplePtX) ⊓
        incidencePlane (ellipsoidSolder sampleWhitening.R sampleWhitening.L samplePtY) = ⊥ := by
    by_contra hne
    exact sample_pt_x_ne_y (hinj.2.mp hne)
  have hpol_ne :
      kleinPolar (ellipsoidPlucker sampleWhitening.R sampleWhitening.L samplePtX)
        (ellipsoidPlucker sampleWhitening.R sampleWhitening.L samplePtY) ≠ 0 := by
    rw [ellipsoid_two_point_klein_polar, neg_ne_zero, Complex.ofReal_ne_zero]
    intro h0
    exact sample_pt_x_ne_y (sub_eq_zero.mp ((ellipsoid_quad_form_eq_zero_iff sampleWhitening _).mp h0))
  exact ⟨ht1, ht2, hq1, hq2, hp01_1, hp01_2, hdiff1, hdiff2, hsec1.2.1, hP_ne, hskew, hpol_ne⟩

theorem triaxial_234_pole_free_drazin_vortex_zorn_acceptance :
    let X := ellipsoidSolder sampleWhitening.R sampleWhitening.L samplePtX
    let D := ellipsoidDrazinInv sampleWhitening samplePtX
    let P := ellipsoidCoreProj sampleWhitening samplePtX
    let E_N := ellipsoidNullShellProj sampleWhitening samplePtX
    let u := ellipsoidPeirceRaise sampleNullSpinor
    let v := uᴴ
    let p := ellipsoidFourVector sampleWhitening samplePtX
    let Lx := sampleWhitening.L *ᵥ samplePtX
    (X *ᵥ nullSpinorNorth sampleWhitening.R Lx = 0 ∧
      X *ᵥ nullSpinorSouth sampleWhitening.R Lx = 0 ∧
      (nullSpinorNorth sampleWhitening.R Lx ≠ 0 ∨ nullSpinorSouth sampleWhitening.R Lx ≠ 0)) ∧
      IsDrazinInverse X D 1 ∧
      E_N * E_N = E_N ∧
      X * E_N = 0 ∧
      (((0 : Spinor2), sampleNullSpinor) ∈ incidencePlane X ⊓ incidencePlane 0 ↔
        E_N *ᵥ sampleNullSpinor = sampleNullSpinor) ∧
      opVortexMassSq P u v = (4 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (bruhatUnit u v
          (kramers_dual_rank1_core_null_identity sampleWhitening samplePtX sample_pt_x_on_shell
            sampleNullSpinor sample_null_spinor_ker sample_null_spinor_unit).1
          (kramers_dual_rank1_core_null_identity sampleWhitening samplePtX sample_pt_x_on_shell
            sampleNullSpinor sample_null_spinor_ker sample_null_spinor_unit).2.1) ^ 6 = 1 ∧
      zornNorm (FourVector.twinStateZorn p p) = 0 ∧
      FourVector.IsNull p := by
  have hatlas :=
    ellipsoid_pole_free_null_spinor_atlas sampleWhitening samplePtX sample_pt_x_on_shell
  have hmaster :=
    ellipsoid_klein_twistor_drazin_parafermion_master sampleWhitening samplePtX
      sample_pt_x_on_shell sampleNullSpinor sample_null_spinor_ker sample_null_spinor_unit
  exact ⟨hatlas, hmaster.2.2.2.1, hmaster.2.2.2.2.1, hmaster.2.2.2.2.2.1,
    hmaster.2.2.2.2.2.2.1, hmaster.2.2.2.2.2.2.2.1, hmaster.2.2.2.2.2.2.2.2.1,
    hmaster.2.2.2.2.2.2.2.2.2.1, hmaster.2.2.2.2.2.2.2.2.2.2⟩

theorem triaxial_234_interior_strictly_positive_acceptance :
    ellipsoidQuadForm sampleWhitening samplePtInterior < sampleWhitening.R ^ 2 ∧
      IsStrictlyPositive (ellipsoidSolder sampleWhitening.R sampleWhitening.L samplePtInterior) ∧
      negLogDet (ellipsoidSolder sampleWhitening.R sampleWhitening.L samplePtInterior) =
        -Real.log (3 / 4 : ℝ) := by
  have hquad : ellipsoidQuadForm sampleWhitening samplePtInterior = 1 / 4 := by
    rw [sampleWhitening, triaxial_eq_whitening_quad_form]
    simp [sampleTriaxialParams, triaxialQuadForm, samplePtInterior]
    norm_num
  have hR1 : sampleWhitening.R ^ 2 = 1 := by
    simp [sampleWhitening, DikinMetricWhitening.ofTriaxial]
  have hlt : ellipsoidQuadForm sampleWhitening samplePtInterior < sampleWhitening.R ^ 2 := by
    rw [hquad, hR1]; norm_num
  have hpos := ellipsoid_interior_strictly_positive_and_barrier sampleWhitening samplePtInterior hlt
  have hbar : negLogDet (ellipsoidSolder sampleWhitening.R sampleWhitening.L samplePtInterior) =
      -Real.log (3 / 4 : ℝ) := by
    rw [hpos.2, hquad, hR1]
    norm_num
  exact ⟨hlt, hpos.1, hbar⟩

end TriaxialAcceptance

-- ============================================================================
-- Section 4: Concrete 2 × 2 Dikin Hessian Ellipsoid `P₀ = diag(1, 2)`
-- ============================================================================

section DikinHessianAcceptance

theorem dikin_diag_1_2_hessian_ellipsoid_acceptance :
    let P0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), (2 : ℂ)]
    let xShell : Fin 3 → ℝ := ![1, 0, 0]
    let xInt : Fin 3 → ℝ := ![0, 0, 1 / 2]
    let HShell : Matrix (Fin 2) (Fin 2) ℂ :=
      solder (0, (xShell 0 : ℂ), (xShell 1 : ℂ), (xShell 2 : ℂ))
    let HInt : Matrix (Fin 2) (Fin 2) ℂ :=
      solder (0, (xInt 0 : ℂ), (xInt 1 : ℂ), (xInt 2 : ℂ))
    let M := dikinEllipsoidWhitening 1 2 zero_lt_one (by norm_num : (0 : ℝ) < 2)
    hessianMap negLogDet P0 HShell HShell = 1 ∧
      kleinQ (ellipsoidPlucker M.R M.L xShell) = 0 ∧
      (ellipsoidPlucker M.R M.L xShell).p01 = 0 ∧
      hessianMap negLogDet P0 HInt HInt = 5 / 16 ∧
      IsStrictlyPositive (P0 + HInt) := by
  dsimp only
  have hShell :=
    dikin_hessian_traceless_pauli_ellipsoid 1 2 zero_lt_one (by norm_num : (0 : ℝ) < 2) ![1, 0, 0]
  have hInt :=
    dikin_hessian_traceless_pauli_ellipsoid 1 2 zero_lt_one (by norm_num : (0 : ℝ) < 2) ![0, 0, 1 / 2]
  simp only [Complex.ofReal_one, Complex.ofReal_ofNat] at hShell hInt
  have hvShell :
      hessianMap negLogDet (Matrix.diagonal ![(1 : ℂ), (2 : ℂ)])
          (solder (0, ((![1, 0, 0] : Fin 3 → ℝ) 0 : ℂ),
            ((![1, 0, 0] : Fin 3 → ℝ) 1 : ℂ), ((![1, 0, 0] : Fin 3 → ℝ) 2 : ℂ)))
          (solder (0, ((![1, 0, 0] : Fin 3 → ℝ) 0 : ℂ),
            ((![1, 0, 0] : Fin 3 → ℝ) 1 : ℂ), ((![1, 0, 0] : Fin 3 → ℝ) 2 : ℂ))) = 1 := by
    rw [hShell.1]
    norm_num
  have hp01 :
      (ellipsoidPlucker
        (dikinEllipsoidWhitening 1 2 zero_lt_one (by norm_num : (0 : ℝ) < 2)).R
        (dikinEllipsoidWhitening 1 2 zero_lt_one (by norm_num : (0 : ℝ) < 2)).L
        ![1, 0, 0]).p01 = 0 :=
    hShell.2.2.2.1.mp hvShell
  have hvInt :
      hessianMap negLogDet (Matrix.diagonal ![(1 : ℂ), (2 : ℂ)])
          (solder (0, ((![0, 0, 1 / 2] : Fin 3 → ℝ) 0 : ℂ),
            ((![0, 0, 1 / 2] : Fin 3 → ℝ) 1 : ℂ), ((![0, 0, 1 / 2] : Fin 3 → ℝ) 2 : ℂ)))
          (solder (0, ((![0, 0, 1 / 2] : Fin 3 → ℝ) 0 : ℂ),
            ((![0, 0, 1 / 2] : Fin 3 → ℝ) 1 : ℂ), ((![0, 0, 1 / 2] : Fin 3 → ℝ) 2 : ℂ))) =
        5 / 16 := by
    rw [hInt.1]
    norm_num
  have hposInt :
      IsStrictlyPositive
        (Matrix.diagonal ![(1 : ℂ), (2 : ℂ)] +
          solder (0, ((![0, 0, 1 / 2] : Fin 3 → ℝ) 0 : ℂ),
            ((![0, 0, 1 / 2] : Fin 3 → ℝ) 1 : ℂ), ((![0, 0, 1 / 2] : Fin 3 → ℝ) 2 : ℂ))) :=
    hInt.2.2.2.2 (by rw [hvInt]; norm_num)
  exact ⟨hvShell, hShell.2.2.1, hp01, hvInt, hposInt⟩

end DikinHessianAcceptance

-- ============================================================================
-- Section 5: Explicit `#print axioms` Checks on M1 & M2 Flagship Theorems
-- ============================================================================

section AxiomPrints

#print axioms InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering.triaxial_eq_whitening_quad_form
#print axioms InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering.ellipsoid_plucker_on_klein
#print axioms InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering.ellipsoid_plucker_fixed_radial_section
#print axioms InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering.ellipsoid_plucker_injective_and_skew_incidence
#print axioms InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering.ellipsoid_pole_free_null_spinor_atlas
#print axioms InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering.ellipsoid_interior_strictly_positive_and_barrier
#print axioms InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering.ellipsoid_radial_barrier_diverges
#print axioms InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering.dikin_hessian_traceless_pauli_ellipsoid

#print axioms InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge.ellipsoid_is_drazin_inverse_index_one
#print axioms InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge.ellipsoid_drazin_projectors_and_null_condensate
#print axioms InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge.ellipsoid_real_slice_nilpotent_absorption
#print axioms InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge.ellipsoid_penrose_incidence_iff_drazin_null_shell
#print axioms InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge.ellipsoid_drazin_chiral_null_cone
#print axioms InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge.ellipsoid_boundary_vortex_mass_and_cyclotomic_clock
#print axioms InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge.ellipsoid_conformal_projective_condensate_vev
#print axioms InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge.ellipsoid_split_zorn_twin_state_null_iff
#print axioms InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge.ellipsoid_split_zorn_andreev_anticomm
#print axioms InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge.ellipsoid_parafermion_four_vector_dirac_nilpotent
#print axioms InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge.ellipsoid_parafermion_four_vector_general_k
#print axioms InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge.ellipsoid_klein_twistor_drazin_parafermion_master

#print axioms triaxial_234_plucker_klein_and_incidence_acceptance
#print axioms triaxial_234_pole_free_drazin_vortex_zorn_acceptance
#print axioms triaxial_234_interior_strictly_positive_acceptance
#print axioms dikin_diag_1_2_hessian_ellipsoid_acceptance

end AxiomPrints

end EllipsoidKleinDrazinAcceptanceTests

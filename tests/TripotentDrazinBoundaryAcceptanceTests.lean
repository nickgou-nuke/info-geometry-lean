/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Synthesis.Tripotent5FrameTangentDrazin
import InfoGeometry.Synthesis.TripotentDrazinMetriplectic
import InfoGeometry.Synthesis.SO55RealFormSU3Obstruction
import InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Black-Box Acceptance & Axiom-Audit Suite:
# Tripotent 5/3-Grading, Drazin Core–Radical Splitting, and Three Boundary Invariants

Black-box acceptance and axiom-audit suite across the four synthesis modules:
- **Section 0**: Programmatic `Lean.collectAxioms` audit across every declaration in all 4 modules
  (`InfoGeometry.Synthesis.Tripotent5FrameTangentDrazin`,
  `InfoGeometry.Synthesis.TripotentDrazinMetriplectic`,
  `InfoGeometry.Synthesis.SO55RealFormSU3Obstruction`,
  `InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge`), verifying strictly
  `[propext, Classical.choice, Quot.sound]` and zero unsafe/partial declarations.
- **Section 1 (Target 1)**: Concrete tripotent `T` (`T³ = T`, `T² ≠ 1`) and involution `W`
  (`W² = 1`), Peirce projectors, `IsFiveGraded`, `[g_i, g_j] ⊆ g_{i+j}` and vanishing outside
  `[-2, 2]`, `ad_five_grading_poly`, `ad_adDrazin4_ad`, and involution 3-grading collapse
  (`g_{±1} = 0`, `involution_ad_cubic_poly`).
- **Section 2 (Target 2)**: Concrete oblique `goldstoneStab3 2 3` (`IsDrazinInverse` at index 2,
  `[M, P_core] = 0`, `P_core * Q_rad = 0`, `(M * Q_rad)² = 0`, `P_coreᵀ ≠ P_core`,
  `jordan2_mp_projectors_fail_comm`) and core metriplectic tangent invariance
  (`core_metriplectic_tangent_stays_in_core`, `core_metriplectic_dissipation_trace`).
- **Section 3 (Target 3a)**: Real-form signature obstruction (`no_injective_su3_in_so5`,
  `no_injective_su3_in_compactKSubalgebra`, `su3_to_so6_injective`, `weyl_A2_not_dvd_weyl_B2`,
  `real_split_vs_complex_vs_clifford_carriers`).
- **Section 4 (Target 3b)**: Cayley chart boundary (`dirac_krein_cayley_defect_identity`,
  `cayley_add_one_is_unit`, `cayley_no_neg_one_eigenvector`, `neg_one_outside_cayley_chart`,
  `pin_involution_outside_cayley_chart`, `kreinHouseholder_properties`, `kreinHouseholder_det`,
  `pin_chart_preserves_krein_form`).
- **Section 5 (Target 3c)**: Nilpotent `M Q_rad` Thouless–Valatin coupling interface
  (`radCoupling_sq_zero_of_index2`, `blockTVStability_isDrazinInverse`,
  `blockTVStability_extract_inertia_on_rad`), `PairPoincareSeparation`
  (`concretePairPoincareSeparation`), and `N ≥ 3` Bakamjian–Thomas cluster-separability boundary
  (`bt_cluster_agree_when_free`, `bt_cluster_separability_obstruction_N3`,
  `bt_boost_coupling_obstruction`).
- **Section 6**: Closed Trap T16 non-commutativity witnesses for all `Matrix` carriers and
  `#print axioms` checks on headline theorems.
-/

set_option autoImplicit false

namespace TripotentDrazinBoundaryAcceptanceTests

open scoped BigOperators Matrix
open Matrix

-- ============================================================================
-- Section 0: Module-Wide Axiom & Safety Audit Across All 4 Modules
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `InfoGeometry.Synthesis.Tripotent5FrameTangentDrazin,
    `InfoGeometry.Synthesis.TripotentDrazinMetriplectic,
    `InfoGeometry.Synthesis.SO55RealFormSU3Obstruction,
    `InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge
  ]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Required module not imported: {target}"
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
    throwError "Zero declarations audited across the 4 target synthesis modules"
  logInfo m!"TRIPOTENT_DRAZIN_BOUNDARY_AUDIT_COUNT: {totalCount}"
  logInfo m!"TRIPOTENT_DRAZIN_BOUNDARY_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 6 (Forward T16 Witnesses for All Matrix Carriers Used Here)
-- ============================================================================

section NoncommutativityWitnesses

private theorem t16_mat_single01_ne {n : ℕ} {K : Type*} [Semiring K] [Nontrivial K]
    (h0 : 0 < n) (h1 : 1 < n) :
    Matrix.single (⟨0, h0⟩ : Fin n) (⟨1, h1⟩ : Fin n) (1 : K) *
      Matrix.single (⟨1, h1⟩ : Fin n) (⟨0, h0⟩ : Fin n) (1 : K) ≠
    Matrix.single (⟨1, h1⟩ : Fin n) (⟨0, h0⟩ : Fin n) (1 : K) *
      Matrix.single (⟨0, h0⟩ : Fin n) (⟨1, h1⟩ : Fin n) (1 : K) := by
  intro h
  have h00 := congrFun (congrFun h (⟨0, h0⟩ : Fin n)) (⟨0, h0⟩ : Fin n)
  have hne : (⟨1, h1⟩ : Fin n) ≠ ⟨0, h0⟩ := by simp [Fin.ext_iff]
  simp only [Matrix.mul_apply, Matrix.single_apply, hne, false_and, and_false, ite_false,
    mul_zero, Finset.sum_const_zero, true_and, and_true] at h00
  rw [Finset.sum_eq_single (⟨1, h1⟩ : Fin n)] at h00
  · simp only [ite_true, mul_one] at h00
    exact one_ne_zero h00
  · intro x _ hx
    simp [hx.symm]
  · intro hm
    exact absurd (Finset.mem_univ (⟨1, h1⟩ : Fin n)) hm

theorem accept_mat2R_noncomm : ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, t16_mat_single01_ne (by decide) (by decide)⟩

theorem accept_mat3R_noncomm : ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, t16_mat_single01_ne (by decide) (by decide)⟩

theorem accept_mat4R_noncomm : ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, t16_mat_single01_ne (by decide) (by decide)⟩

theorem accept_mat5R_noncomm : ∃ A B : Matrix (Fin 5) (Fin 5) ℝ, A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, t16_mat_single01_ne (by decide) (by decide)⟩

theorem accept_mat6R_noncomm : ∃ A B : Matrix (Fin 6) (Fin 6) ℝ, A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, t16_mat_single01_ne (by decide) (by decide)⟩

theorem accept_mat32R_noncomm : ∃ A B : Matrix (Fin 32) (Fin 32) ℝ, A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, t16_mat_single01_ne (by decide) (by decide)⟩

theorem accept_mat3C_noncomm : ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, t16_mat_single01_ne (by decide) (by decide)⟩

theorem accept_mat5C_noncomm : ∃ A B : Matrix (Fin 5) (Fin 5) ℂ, A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, t16_mat_single01_ne (by decide) (by decide)⟩

end NoncommutativityWitnesses

-- ============================================================================
-- Section 1: Target 1 — Tripotent 5-Grading vs. Involution 3-Grading Collapse
-- ============================================================================

section Target1Acceptance

open InfoGeometry.Tripotent5FrameDynamics
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Algebra.FiveGradedIwasawa
open InfoGeometry.Algebra.LinearInvolutionProjectors

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- Concrete non-involution tripotent `T = diag(1, 0, -1)` (`T³ = T`, `T² ≠ 1`). -/
private def testTripotent3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 0, 0; 0, 0, -1]

private theorem testTripotent3_cube :
    testTripotent3 * testTripotent3 * testTripotent3 = testTripotent3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [testTripotent3, Matrix.mul_apply, Fin.sum_univ_three]

private theorem testTripotent3_sq_ne_one :
    testTripotent3 * testTripotent3 ≠ (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  intro h
  have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) h
  simp [testTripotent3, Matrix.mul_apply, Fin.sum_univ_three] at h11

/-- Concrete involution `W = diag(1, 1, -1)` (`W² = 1`, `W ≠ 1`). -/
private def testInvolution3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, -1]

private theorem testInvolution3_sq :
    testInvolution3 * testInvolution3 = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [testInvolution3, Matrix.mul_apply, Fin.sum_univ_three]

private noncomputable def testTripotentFrame :
    TripotentFrame (Matrix (Fin 3) (Fin 3) ℝ) :=
  tripotentFrameOfTripotent testTripotent3_cube

private noncomputable def testInvolutionFrame :
    TripotentFrame (Matrix (Fin 3) (Fin 3) ℝ) :=
  tripotentFrameOfTripotent (involution_is_tripotent testInvolution3_sq)

-- 1.1 Tripotent Peirce projectors, `IsFiveGraded`, and non-involution separation
example :
    peircePlus testTripotent3 = !![1, 0, 0; 0, 0, 0; 0, 0, 0] ∧
    peirceZero testTripotent3 = !![0, 0, 0; 0, 1, 0; 0, 0, 0] ∧
    peirceMinus testTripotent3 = !![0, 0, 0; 0, 0, 0; 0, 0, 1] ∧
    peircePlus testTripotent3 * peircePlus testTripotent3 = peircePlus testTripotent3 ∧
    peircePlus testTripotent3 + peirceZero testTripotent3 + peirceMinus testTripotent3 = 1 ∧
    peirceZero testTripotent3 ≠ 0 ∧
    testTripotent3 * testTripotent3 ≠ 1 ∧
    testTripotentFrame.J = testTripotent3 ∧
    testTripotentFrame.P0 = peirceZero testTripotent3 ∧
    IsFiveGraded testTripotent3 := by
  have hrel := peirce_relations_of_tripotent testTripotent3_cube
  refine ⟨?_, ?_, ?_, hrel.1, hrel.2.2.2.2.2.2.2.2.2.1, ?_, testTripotent3_sq_ne_one,
    tripotentFrameOfTripotent_J testTripotent3_cube,
    tripotentFrameOfTripotent_P0 testTripotent3_cube,
    isFiveGraded_of_tripotent testTripotent3_cube⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [peircePlus, testTripotent3]
    norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [peirceZero, testTripotent3]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [peirceMinus, testTripotent3]
    norm_num
  · intro h0
    have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) h0
    simp [peirceZero, testTripotent3] at h11

-- 1.2 Concrete nonzero witnesses in all 5 grades `g_{-2}, g_{-1}, g_0, g_{+1}, g_{+2}`,
-- bracket closure `[g_i, g_j] ⊆ g_{i+j}`, and vanishing outside `[-2, 2]`
example :
    let E02 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 2 1
    let E01 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 1 1
    let E12 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 1 2 1
    let E11 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 1 1 1
    let E10 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 1 0 1
    let E20 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 2 0 1
    E02 ≠ 0 ∧ E02 ∈ gradeSubmodule testTripotentFrame 2 ∧
    E01 ≠ 0 ∧ E01 ∈ gradeSubmodule testTripotentFrame 1 ∧
    E11 ≠ 0 ∧ E11 ∈ gradeSubmodule testTripotentFrame 0 ∧
    E10 ≠ 0 ∧ E10 ∈ gradeSubmodule testTripotentFrame (-1) ∧
    E20 ≠ 0 ∧ E20 ∈ gradeSubmodule testTripotentFrame (-2) ∧
    gradeSubmodule testTripotentFrame 3 = ⊥ ∧
    gradeSubmodule testTripotentFrame (-3) = ⊥ ∧
    ⁅E01, E12⁆ ∈ gradeSubmodule testTripotentFrame 2 ∧
    ⁅E01, E12⁆ ≠ 0 ∧
    ⁅E02, E20⁆ ∈ gradeSubmodule testTripotentFrame 0 ∧
    ⁅E01, E02⁆ = 0 ∧
    ⁅E10, E20⁆ = 0 ∧
    ⁅E02, E02⁆ = 0 ∧
    ⁅E20, E20⁆ = 0 := by
  intro E02 E01 E12 E11 E10 E20
  have hJ : testTripotentFrame.J = testTripotent3 :=
    tripotentFrameOfTripotent_J testTripotent3_cube
  have hE02 : E02 ∈ gradeSubmodule testTripotentFrame 2 := by
    change testTripotentFrame.J * E02 - E02 * testTripotentFrame.J = (2 : ℝ) • E02
    rw [hJ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E02, testTripotent3, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    norm_num
  have hE01 : E01 ∈ gradeSubmodule testTripotentFrame 1 := by
    change testTripotentFrame.J * E01 - E01 * testTripotentFrame.J = (1 : ℝ) • E01
    rw [hJ]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E01, testTripotent3, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have hE12 : E12 ∈ gradeSubmodule testTripotentFrame 1 := by
    change testTripotentFrame.J * E12 - E12 * testTripotentFrame.J = (1 : ℝ) • E12
    rw [hJ]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E12, testTripotent3, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have hE11 : E11 ∈ gradeSubmodule testTripotentFrame 0 := by
    change testTripotentFrame.J * E11 - E11 * testTripotentFrame.J = (0 : ℝ) • E11
    rw [hJ]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E11, testTripotent3, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have hE10 : E10 ∈ gradeSubmodule testTripotentFrame (-1) := by
    change testTripotentFrame.J * E10 - E10 * testTripotentFrame.J = (-1 : ℝ) • E10
    rw [hJ]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E10, testTripotent3, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have hE20 : E20 ∈ gradeSubmodule testTripotentFrame (-2) := by
    change testTripotentFrame.J * E20 - E20 * testTripotentFrame.J = (-2 : ℝ) • E20
    rw [hJ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E20, testTripotent3, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    norm_num
  have hne : ∀ a b : Fin 3, Matrix.single a b (1 : ℝ) ≠ 0 := fun a b h => by
    have hab := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M a b) h
    simp at hab
  have h01_12_ne : ⁅E01, E12⁆ ≠ 0 := by
    intro h
    have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) h
    change (E01 * E12 - E12 * E01) 0 2 = 0 at h02
    simp [E01, E12] at h02
  refine ⟨hne 0 2, hE02, hne 0 1, hE01, hne 1 1, hE11, hne 1 0, hE10, hne 2 0, hE20,
    gradeSubmodule_eq_bot_of_outside testTripotentFrame (by decide),
    gradeSubmodule_eq_bot_of_outside testTripotentFrame (by decide), ?_, h01_12_ne,
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa using tripotent_five_grade_lie_closure testTripotentFrame 1 1 hE01 hE12
  · simpa using tripotent_five_grade_lie_closure testTripotentFrame 2 (-2) hE02 hE20
  · exact tripotent_five_grade_lie_vanish_outside testTripotentFrame (by decide) hE01 hE02
  · exact tripotent_five_grade_lie_vanish_outside testTripotentFrame (by decide) hE10 hE20
  · exact tripotent_five_grade_lie_vanish_outside testTripotentFrame (by decide) hE02 hE02
  · exact tripotent_five_grade_lie_vanish_outside testTripotentFrame (by decide) hE20 hE20

-- 1.3 `ad_five_grading_poly`, `ad_adDrazin4_ad`, `tanProj4`, and grade decomposition on concrete `X`
example :
    let X : Matrix (Fin 3) (Fin 3) ℝ := !![1, 2, 3; 4, 5, 6; 7, 8, 9]
    let V := ad testTripotent3 X
    ad testTripotent3 (ad testTripotent3 (ad testTripotent3 (ad testTripotent3 V))) -
      5 * ad testTripotent3 (ad testTripotent3 V) + 4 * V = 0 ∧
    ad testTripotent3 (adDrazin4 testTripotent3 V) = 4 * V ∧
    adDrazin4 testTripotent3 (ad testTripotent3 (adDrazin4 testTripotent3 X)) =
      4 * adDrazin4 testTripotent3 X ∧
    ad testTripotent3 (adDrazin4 testTripotent3 X) = tanProj4 testTripotent3 X ∧
    testTripotent3 * testTripotent3 * V + testTripotent3 * V * testTripotent3 +
      V * testTripotent3 * testTripotent3 = V ∧
    tanProj4 testTripotent3 V = 4 * V ∧
    X = gradeProj testTripotentFrame (-2) X + gradeProj testTripotentFrame (-1) X +
      gradeProj testTripotentFrame 0 X + gradeProj testTripotentFrame 1 X +
      gradeProj testTripotentFrame 2 X ∧
    gradeProj testTripotentFrame 1 X ∈ gradeSubmodule testTripotentFrame 1 ∧
    gradeProj testTripotentFrame 1 (Matrix.single 0 1 1) = Matrix.single 0 1 1 := by
  intro X V
  refine ⟨ad_five_grading_poly testTripotent3 X testTripotent3_cube,
    ad_adDrazin4_ad testTripotent3 X testTripotent3_cube,
    adDrazin4_ad_adDrazin4 testTripotent3 X testTripotent3_cube,
    ad_adDrazin4_eq_tanProj4 testTripotent3 X testTripotent3_cube,
    tangent_of_ad testTripotent3 X testTripotent3_cube,
    tanProj4_eq_of_tangent testTripotent3 V testTripotent3_cube
      (tangent_of_ad testTripotent3 X testTripotent3_cube),
    tripotent_five_grade_sum_eq_top testTripotentFrame X,
    gradeProj_mem_gradeSubmodule testTripotentFrame 1 X, ?_⟩
  rw [← mem_gradeSubmodule_iff_gradeProj]
  change testTripotentFrame.J * Matrix.single 0 1 1 -
    Matrix.single 0 1 1 * testTripotentFrame.J = (1 : ℝ) • Matrix.single 0 1 1
  dsimp only [testTripotentFrame]
  rw [tripotentFrameOfTripotent_J testTripotent3_cube]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [testTripotent3, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

-- 1.4 Involution (`W² = 1`) 3-grading collapse: `P₀ = 0`, `g_{±1} = 0`, `ad_W³ = 4 ad_W`
example :
    let X : Matrix (Fin 3) (Fin 3) ℝ := !![1, 2, 3; 4, 5, 6; 7, 8, 9]
    let E02 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 2 1
    let E20 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 2 0 1
    peirceZero testInvolution3 = 0 ∧
    peircePlus testInvolution3 + peirceMinus testInvolution3 = 1 ∧
    testInvolutionFrame.gradeP1 X = 0 ∧
    testInvolutionFrame.gradeM1 X = 0 ∧
    gradeSubmodule testInvolutionFrame 1 = ⊥ ∧
    gradeSubmodule testInvolutionFrame (-1) = ⊥ ∧
    X = testInvolutionFrame.gradeM2 X + testInvolutionFrame.grade0 X +
      testInvolutionFrame.gradeP2 X ∧
    ad testInvolution3 (ad testInvolution3 (ad testInvolution3 X)) =
      4 * ad testInvolution3 X ∧
    E02 ∈ gradeSubmodule testInvolutionFrame 2 ∧
    E20 ∈ gradeSubmodule testInvolutionFrame (-2) ∧
    ⁅E02, E20⁆ ∈ gradeSubmodule testInvolutionFrame 0 ∧
    ⁅E02, E02⁆ = 0 := by
  intro X E02 E20
  have hJ : testInvolutionFrame.J = testInvolution3 :=
    tripotentFrameOfTripotent_J (involution_is_tripotent testInvolution3_sq)
  have hE02 : E02 ∈ gradeSubmodule testInvolutionFrame 2 := by
    change testInvolutionFrame.J * E02 - E02 * testInvolutionFrame.J = (2 : ℝ) • E02
    rw [hJ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E02, testInvolution3, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    norm_num
  have hE20 : E20 ∈ gradeSubmodule testInvolutionFrame (-2) := by
    change testInvolutionFrame.J * E20 - E20 * testInvolutionFrame.J = (-2 : ℝ) • E20
    rw [hJ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E20, testInvolution3, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    norm_num
  have hbr := involution_three_grade_brackets testInvolution3_sq
  refine ⟨(involution_peirceZero_eq_zero testInvolution3_sq).1,
    (involution_peirceZero_eq_zero testInvolution3_sq).2,
    (involution_odd_grades_zero testInvolution3_sq X).1,
    (involution_odd_grades_zero testInvolution3_sq X).2,
    (involution_gradeSubmodule_odd_bot testInvolution3_sq).1,
    (involution_gradeSubmodule_odd_bot testInvolution3_sq).2,
    involution_three_grade_resolution testInvolution3_sq X,
    involution_ad_cubic_poly testInvolution3_sq X,
    hE02, hE20, hbr.2.2.1 hE02 hE20, hbr.1 hE02 hE02⟩

end Target1Acceptance

-- ============================================================================
-- Section 2: Target 2 — Drazin Core–Radical Splitting & Core Metriplectic Flow
-- ============================================================================

section Target2Acceptance

open InfoGeometry.Canonical.Drazin
open InfoGeometry.Synthesis.DrazinMoorePenroseCoreBridge
open InfoGeometry.Synthesis.TripotentDrazinMetriplectic

-- 2.1 Concrete oblique `goldstoneStab3 2 3` (index-2, `[M, P_core] = 0`, `P_coreᵀ ≠ P_core`)
-- and Moore–Penrose failure to commute (`jordan2_mp_projectors_fail_comm`)
example :
    let M := goldstoneStab3 2 3
    let MD := goldstoneStab3Drazin 2 3
    let P_core := IsDrazinInverse.projection M MD
    let Q_rad := IsDrazinInverse.complementaryProjection M MD
    let v : Fin 3 → ℝ := ![3, 1, 0]
    let w : Fin 3 → ℝ := ![0, 0, 1]
    v ≠ 0 ∧ M *ᵥ w = v ∧ M *ᵥ v = 0 ∧
    IsDrazinInverse M MD 2 ∧
    M * P_core = P_core * M ∧
    P_core * Q_rad = 0 ∧
    Q_rad * P_core = 0 ∧
    (M * Q_rad) * (M * Q_rad) = 0 ∧
    M * Q_rad ≠ 0 ∧
    P_coreᵀ ≠ P_core ∧
    jordan2 * (jordan2 * jordan2MP) ≠ (jordan2 * jordan2MP) * jordan2 ∧
    jordan2 * ((1 : Matrix (Fin 2) (Fin 2) ℝ) - jordan2MP * jordan2) ≠
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - jordan2MP * jordan2) * jordan2 := by
  have hker := goldstoneStab3_ker_inter_im_nonempty 2 3
  have hsplit := goldstoneStab3_drazin_split (c := 2) (by norm_num) 3
  have hmp := jordan2_mp_projectors_fail_comm
  exact ⟨hker.1, hker.2.1, hker.2.2,
    hsplit.1, hsplit.2.1, hsplit.2.2.1, hsplit.2.2.2.1,
    hsplit.2.2.2.2.1, hsplit.2.2.2.2.2.1, hsplit.2.2.2.2.2.2 (by norm_num),
    hmp.1, hmp.2.1⟩

-- 2.2 Core tangent invariance on `goldstoneStab3 2 3` and nontrivial `4×4` core metriplectic flow
example :
    let M := goldstoneStab3 2 3
    let MD := goldstoneStab3Drazin 2 3
    let P_core := IsDrazinInverse.projection M MD
    let Q_rad := IsDrazinInverse.complementaryProjection M MD
    let Xdot : Matrix (Fin 3) (Fin 3) ℝ := !![1, 2, 3; 4, 5, 6; 7, 8, 9]
    let Xdot_core := P_core * Xdot * P_core
    P_core * Xdot_core * P_core = Xdot_core ∧
    Q_rad * Xdot_core = 0 ∧
    Xdot_core * Q_rad = 0 := by
  have hsplit := goldstoneStab3_drazin_split (c := 2) (by norm_num) 3
  exact drazin_core_tangent_invariant hsplit.1 !![1, 2, 3; 4, 5, 6; 7, 8, 9]

private def testCoreP4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, 1, 0, 0]

private def testCoreT4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, -1, 0, 0]

private def testCoreK4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 2, 0; 0, 0, 0, 3; 0, 0, 0, 1; 0, 0, 0, 0]

private def testCoreH4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 1; 1, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]

example :
    let Tc := testCoreP4 * testCoreT4 * testCoreP4
    let Kc := testCoreP4 * testCoreK4 * testCoreP4
    let Hc := testCoreP4 * testCoreH4 * testCoreP4
    let Q := 1 - testCoreP4
    let γ : ℝ := 1 / 2
    let dTc := (Kc * Tc - Tc * Kc) - γ • (Tc * (Tc * Hc - Hc * Tc) - (Tc * Hc - Hc * Tc) * Tc)
    let τ := Matrix.traceLinearMap (Fin 4) ℝ ℝ
    Tc * Tc * Tc = Tc ∧
    Q * Tc = 0 ∧
    Tc * Q = 0 ∧
    IsTripotentTangent Tc dTc ∧
    testCoreP4 * dTc * testCoreP4 = dTc ∧
    Q * dTc = 0 ∧
    dTc * Q = 0 ∧
    τ (Hc * dTc) = γ • τ ((Tc * Hc - Hc * Tc) * (Tc * Hc - Hc * Tc)) ∧
    τ (Hc * dTc) = -4 := by
  have hP : testCoreP4 * testCoreP4 = testCoreP4 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [testCoreP4, Matrix.mul_apply, Fin.sum_univ_four]
  have hPT : testCoreP4 * testCoreT4 = testCoreT4 * testCoreP4 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [testCoreP4, testCoreT4, Matrix.mul_apply, Fin.sum_univ_four]
  have hT : testCoreT4 * testCoreT4 * testCoreT4 = testCoreT4 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [testCoreT4, Matrix.mul_apply, Fin.sum_univ_four]
  have hKc_zero : testCoreP4 * testCoreK4 * testCoreP4 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [testCoreP4, testCoreK4, Matrix.mul_apply, Fin.sum_univ_four]
  have hKH : (testCoreP4 * testCoreK4 * testCoreP4) * (testCoreP4 * testCoreH4 * testCoreP4) =
      (testCoreP4 * testCoreH4 * testCoreP4) * (testCoreP4 * testCoreK4 * testCoreP4) := by
    rw [hKc_zero, zero_mul, mul_zero]
  have hcyc : ∀ x y : Matrix (Fin 4) (Fin 4) ℝ,
      Matrix.traceLinearMap (Fin 4) ℝ ℝ (x * y) =
        Matrix.traceLinearMap (Fin 4) ℝ ℝ (y * x) :=
    fun x y => Matrix.trace_mul_comm x y
  have hpres := core_preserves_tripotent hP hPT hT
  have hstay := core_metriplectic_tangent_stays_in_core hP hPT hT (K := testCoreK4) (H := testCoreH4) (1 / 2)
  have hdiss := core_metriplectic_dissipation_trace (Matrix.traceLinearMap (Fin 4) ℝ ℝ) hcyc
    (testCoreP4 * testCoreK4 * testCoreP4) (testCoreP4 * testCoreH4 * testCoreP4)
    (testCoreP4 * testCoreT4 * testCoreP4) hKH (1 / 2)
  have hval : Matrix.traceLinearMap (Fin 4) ℝ ℝ
      ((testCoreP4 * testCoreH4 * testCoreP4) *
        (((testCoreP4 * testCoreK4 * testCoreP4) * (testCoreP4 * testCoreT4 * testCoreP4) -
            (testCoreP4 * testCoreT4 * testCoreP4) * (testCoreP4 * testCoreK4 * testCoreP4)) -
          (1 / 2 : ℝ) • ((testCoreP4 * testCoreT4 * testCoreP4) *
            ((testCoreP4 * testCoreT4 * testCoreP4) * (testCoreP4 * testCoreH4 * testCoreP4) -
              (testCoreP4 * testCoreH4 * testCoreP4) * (testCoreP4 * testCoreT4 * testCoreP4)) -
            ((testCoreP4 * testCoreT4 * testCoreP4) * (testCoreP4 * testCoreH4 * testCoreP4) -
              (testCoreP4 * testCoreH4 * testCoreP4) * (testCoreP4 * testCoreT4 * testCoreP4)) *
              (testCoreP4 * testCoreT4 * testCoreP4)))) = -4 := by
    rw [hdiss]
    simp [Matrix.traceLinearMap_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_four,
      testCoreP4, testCoreT4, testCoreH4, Matrix.mul_apply]
    norm_num
  exact ⟨hpres.1, hpres.2.1, hpres.2.2, hstay.1, hstay.2.1, hstay.2.2.1, hstay.2.2.2, hdiss, hval⟩

end Target2Acceptance

-- ============================================================================
-- Section 3: Target 3a — Real-Form Signature Obstruction (`so(5)⊕so(5)` vs `su(3)`)
-- ============================================================================

section Target3aAcceptance

open InfoGeometry.Orthogonal.O55RelativisticSubalgebras
open InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras
open InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction
open InfoGeometry.Synthesis.SO55RealFormSU3Obstruction

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private def testSO5Elem : so5Lie :=
  ⟨Matrix.single 0 1 (1 : ℝ) - Matrix.single 1 0 (1 : ℝ), by
    rw [mem_skewAdjoint_iff_add_eq_zero, Matrix.mul_one, Matrix.one_mul]
    ext i j
    simp [Matrix.add_apply, Matrix.single_apply]⟩

private theorem testSO5Elem_ne_zero : testSO5Elem ≠ 0 := by
  intro h
  have h01 := congrArg (fun X : so5Lie => X.1 0 1) h
  simp [testSO5Elem] at h01

example :
    (⁅(⊤ : LieIdeal ℝ (suLieSubalgebra 3)), (⊤ : LieIdeal ℝ (suLieSubalgebra 3))⁆ :
      LieIdeal ℝ (suLieSubalgebra 3)) = ⊤ ∧
    ((⊥ : LieIdeal ℝ (suLieSubalgebra 3)) = ⊥ ∨
      (⊥ : LieIdeal ℝ (suLieSubalgebra 3)) = ⊤) ∧
    (3 ≤ Module.finrank ℝ (LinearMap.range (LieAlgebra.ad ℝ so5Lie testSO5Elem))) ∧
    (Module.finrank ℝ (LinearMap.ker (LieAlgebra.ad ℝ so5Lie testSO5Elem)) ≤ 7) ∧
    (¬ ∃ f : suLieSubalgebra 3 →ₗ⁅ℝ⁆ so5Lie, Function.Injective f) ∧
    (¬ ∃ f : suLieSubalgebra 3 →ₗ⁅ℝ⁆ (so5Lie × so5Lie), Function.Injective f) ∧
    (¬ ∃ f : suLieSubalgebra 3 →ₗ⁅ℝ⁆ compactKSubalgebra, Function.Injective f) ∧
    Function.Injective su3_to_so6 ∧
    su3_to_so6 (suR 0 1 (by decide)) ≠ 0 ∧
    Nat.factorial 3 = 6 ∧
    2 ^ 2 * Nat.factorial 2 = 8 ∧
    ¬ (Nat.factorial 3 ∣ 2 ^ 2 * Nat.factorial 2) ∧
    Fintype.card WeylB5 = 3840 := by
  refine ⟨su3_perfect, su3_simple_ideal_dichotomy ⊥,
    so5_ad_range_finrank_ge_three testSO5Elem_ne_zero,
    so5_centralizer_finrank_le_seven testSO5Elem_ne_zero,
    no_injective_su3_in_so5,
    no_injective_su3_in_so5_prod_so5,
    no_injective_su3_in_compactKSubalgebra,
    su3_to_so6_injective, ?_,
    weyl_A2_not_dvd_weyl_B2.1,
    weyl_A2_not_dvd_weyl_B2.2.1,
    weyl_A2_not_dvd_weyl_B2.2.2.1,
    weyl_A2_not_dvd_weyl_B2.2.2.2⟩
  intro h0
  have hR0 : suR 0 1 (by decide) = 0 := su3_to_so6_injective (by simpa using h0)
  have h01 := congrArg (fun X : suLieSubalgebra 3 => X.1 0 1) hR0
  simp [suR] at h01

example :
    Module.finrank ℝ so55Witt55Lie = 45 ∧
    Module.finrank ℝ compactKSubalgebra = 20 ∧
    Module.finrank ℝ noncompactPSubmodule = 25 ∧
    Module.finrank ℝ (suLieSubalgebra 3 × suLieSubalgebra 2 × ℝ) = 12 ∧
    Function.Injective su3_su2_u1_in_sl5C ∧
    Module.finrank ℝ sl5ComplexAsRealLieSubalgebra = 48 ∧
    Nonempty (InfoGeometry.Clifford.Clifford55.Cl55 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ) ∧
    Module.finrank ℝ (Matrix (Fin 32) (Fin 32) ℝ) = 1024 ∧
    Function.Injective so55ToMat32LieHom :=
  real_split_vs_complex_vs_clifford_carriers

end Target3aAcceptance

-- ============================================================================
-- Section 4: Target 3b — Cayley Chart Boundary (`-1 ∈ σ(S)`) & Dirac–Krein
-- ============================================================================

section Target3bAcceptance

open InfoGeometry.Synthesis.TripotentDrazinMetriplectic
open InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge
open InfoGeometry.Twistor.CayleyMinkowskiCartanDomain

private def testEta2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, -1]

private noncomputable def testSkewB2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1 / 2; 1 / 2, 0]

private noncomputable def testInvV2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![4 / 3, -2 / 3; -2 / 3, 4 / 3]

private def testHouseholderU2 : Matrix (Fin 2) (Fin 1) ℝ :=
  !![1; 2]

example :
    let S := (1 - testSkewB2) * testInvV2
    testEta2 * testEta2 = 1 ∧
    star testEta2 = testEta2 ∧
    testEta2 ≠ 1 ∧
    star testSkewB2 * testEta2 + testEta2 * testSkewB2 = 0 ∧
    (1 + testSkewB2) * testInvV2 = 1 ∧
    testInvV2 * (1 + testSkewB2) = 1 ∧
    testEta2 - star S * testEta2 * S =
      (2 : ℝ) • (star testInvV2 * (star testSkewB2 * testEta2 + testEta2 * testSkewB2) *
        testInvV2) ∧
    star S * testEta2 * S = testEta2 ∧
    IsUnit (S + 1) ∧
    diracAdjoint testEta2 S * S = 1 ∧
    (¬ ∃ B V : Matrix (Fin 2) (Fin 2) ℝ,
      (1 + B) * V = 1 ∧ V * (1 + B) = 1 ∧ (1 - B) * V = -1) ∧
    (star testEta2 * testEta2 * testEta2 = testEta2 ∧
      (∃ v : Matrix (Fin 2) (Fin 2) ℝ, v ≠ 0 ∧ testEta2 * v = -v) ∧
      ¬ ∃ B V : Matrix (Fin 2) (Fin 2) ℝ,
        (1 + B) * V = 1 ∧ V * (1 + B) = 1 ∧ (1 - B) * V = testEta2) ∧
    star (testEta2 * S) * testEta2 * (testEta2 * S) = testEta2 := by
  intro S
  have heta_sq : testEta2 * testEta2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [testEta2, Matrix.mul_apply, Fin.sum_univ_two]
  have heta_sa : star testEta2 = testEta2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [testEta2]
  have heta_ne : testEta2 ≠ 1 := by
    intro h
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) h
    simp [testEta2] at h11
    norm_num at h11
  have hskew : star testSkewB2 * testEta2 + testEta2 * testSkewB2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [testSkewB2, testEta2, Matrix.mul_apply, Fin.sum_univ_two]
  have hR : (1 + testSkewB2) * testInvV2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [testSkewB2, testInvV2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hL : testInvV2 * (1 + testSkewB2) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [testSkewB2, testInvV2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hdef := dirac_krein_cayley_defect_identity testEta2 testSkewB2 testInvV2 hR hL
  have huni := dirac_krein_cayley_unitary_of_skew hskew hR hL
  have hda := dirac_krein_cayley_diracAdjoint_unitary heta_sq hskew hR hL
  have hpin := pin_involution_outside_cayley_chart heta_sq heta_sa heta_ne
  have hpin_mul := pin_factor_cayley_preserves_krein hpin.1 huni.1
  exact ⟨heta_sq, heta_sa, heta_ne, hskew, hR, hL, hdef, huni.1, huni.2, hda,
    neg_one_outside_cayley_chart, hpin, hpin_mul⟩

-- 4.2 Householder `-1` reflection and `kreinCayleyRotor` boundary on `Matrix (Fin 2) (Fin 2) ℝ`
example :
    let R := kreinHouseholder testEta2 testHouseholderU2 (-3)
    let S := kreinCayleyRotor testSkewB2
    R * R = 1 ∧
    Rᵀ * testEta2 * R = testEta2 ∧
    R * testHouseholderU2 = -testHouseholderU2 ∧
    testHouseholderU2 ≠ 0 ∧
    R.det = -1 ∧
    Sᵀ * testEta2 * S = testEta2 ∧
    R ≠ S ∧
    (R * S)ᵀ * testEta2 * (R * S) = testEta2 := by
  have hetaT : testEta2ᵀ = testEta2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [testEta2]
  have hskewT : testSkewB2ᵀ * testEta2 + testEta2 * testSkewB2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [testSkewB2, testEta2, Matrix.mul_apply, Fin.sum_univ_two]
  have hU : IsUnit (1 + testSkewB2) := by
    have hR : (1 + testSkewB2) * testInvV2 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [testSkewB2, testInvV2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hL : testInvV2 * (1 + testSkewB2) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [testSkewB2, testInvV2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    exact ⟨⟨1 + testSkewB2, testInvV2, hR, hL⟩, rfl⟩
  have hnorm : (testHouseholderU2ᵀ * testEta2 * testHouseholderU2) 0 0 = -3 := by
    simp [testHouseholderU2, testEta2, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hhh := kreinHouseholder_properties testEta2 hetaT testHouseholderU2 (-3) (by norm_num) hnorm
  have hdet := kreinHouseholder_det testEta2 testHouseholderU2 (-3) (by norm_num) hnorm
  have hcay := kreinCayleyRotor_preserves_form testEta2 testSkewB2 hskewT hU
  have hne := kreinHouseholder_not_cayley testEta2 hetaT testHouseholderU2 (-3) (by norm_num)
    hnorm testSkewB2 hU
  have hpin := pin_chart_preserves_krein_form testEta2
    (kreinHouseholder testEta2 testHouseholderU2 (-3)) (kreinCayleyRotor testSkewB2)
    hhh.2.1 hcay
  exact ⟨hhh.1, hhh.2.1, hhh.2.2.1, hhh.2.2.2, hdet, hcay, hne, hpin⟩

end Target3bAcceptance

-- ============================================================================
-- Section 5: Target 3c — Nilpotent `M Q_rad` Interface & BT Cluster Boundary
-- ============================================================================

section Target3cAcceptance

open InfoGeometry.Canonical.Drazin
open InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge
open InfoGeometry.Synthesis.CovariantSouriauBakamjianThomasBridge

-- 5.1 Nilpotent `M Q_rad` Thouless–Valatin coupling interface & inertia extraction
example :
    let Mc : Matrix (Fin 1) (Fin 1) ℝ := !![5]
    let M := blockTVStability Mc 7
    let MD := blockTVDrazin (1 / 5)
    let Qrad := IsDrazinInverse.complementaryProjection M MD
    let q_rad : Fin 3 → ℝ := Qrad *ᵥ ![0, 0, 1]
    let ω_rad : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 tvSymplectic2)
    IsDrazinInverse (tvGoldstoneBlock 7) 0 2 ∧
    (tvGoldstoneBlock 7 * tvGoldstoneBlock 7 = 0 ∧ tvGoldstoneBlock 7 ≠ 0) ∧
    NormedSpace.exp ((3 : ℝ) • tvGoldstoneBlock 7) = 1 + (3 : ℝ) • tvGoldstoneBlock 7 ∧
    dotProduct (tvGoldstoneBlock 7 *ᵥ tvGoldstoneQ) (tvSymplectic2 *ᵥ tvGoldstoneQ) = 7 ∧
    nilpotentCollectiveFlow (radCoupling (tvGoldstoneBlock 7) 0) 2 *
        nilpotentCollectiveFlow (radCoupling (tvGoldstoneBlock 7) 0) 3 =
      nilpotentCollectiveFlow (radCoupling (tvGoldstoneBlock 7) 0) 5 ∧
    IsDrazinInverse M MD 2 ∧
    radCoupling M MD * radCoupling M MD = 0 ∧
    (1 + (2 : ℝ) • radCoupling M MD) * (1 + (3 : ℝ) • radCoupling M MD) =
      1 + (5 : ℝ) • radCoupling M MD ∧
    dotProduct ((radCoupling M MD) *ᵥ q_rad) (ω_rad *ᵥ q_rad) = 7 := by
  have hc : (!![(5 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * (1 / 5) = 1 := by norm_num
  have hD3 := blockTVStability_isDrazinInverse hc 7
  have hsemi : nilpotentCollectiveFlow (radCoupling (tvGoldstoneBlock 7) 0) 2 *
      nilpotentCollectiveFlow (radCoupling (tvGoldstoneBlock 7) 0) 3 =
    nilpotentCollectiveFlow (radCoupling (tvGoldstoneBlock 7) 0) 5 := by
    simpa [show (2 : ℝ) + 3 = 5 by norm_num] using
      tvGoldstoneBlock_radCoupling_semigroup 7 2 3
  have hflow3 : (1 + (2 : ℝ) • radCoupling (blockTVStability !![5] 7) (blockTVDrazin (1 / 5))) *
      (1 + (3 : ℝ) • radCoupling (blockTVStability !![5] 7) (blockTVDrazin (1 / 5))) =
    1 + (5 : ℝ) • radCoupling (blockTVStability !![5] 7) (blockTVDrazin (1 / 5)) := by
    simpa [show (2 : ℝ) + 3 = 5 by norm_num] using radCoupling_nilpotentFlow hD3 2 3
  exact ⟨tvGoldstoneBlock_drazin_zero 7,
    tvGoldstoneBlock_exact_index_two (by norm_num),
    tvGoldstoneBlock_exp 7 3,
    tvGoldstoneBlock_extract_inverse_inertia 7,
    hsemi,
    hD3,
    radCoupling_sq_zero_of_index2 hD3,
    hflow3,
    blockTVStability_extract_inertia_on_rad hc 7⟩

-- 5.2 Strict separation between internal `g_{±2}` pair operators and `P_μ`
example :
    let sep := concretePairPoincareSeparation
    sep.H_0 * sep.E_pair - sep.E_pair * sep.H_0 = (2 : ℝ) • sep.E_pair ∧
    sep.E_pair * sep.F_pair - sep.F_pair * sep.E_pair = sep.H_0 ∧
    sep.E_pair * sep.F_pair ≠ sep.F_pair * sep.E_pair ∧
    LinearIndependent ℝ sep.P ∧
    (∀ μ ν : Fin 4, sep.P μ * sep.P ν = sep.P ν * sep.P μ) ∧
    (∀ μ : Fin 4, sep.P μ * sep.H_0 = sep.H_0 * sep.P μ) ∧
    ¬ (sep.E_pair ∈ Algebra.adjoin ℝ (Set.range sep.P) ∧
      sep.F_pair ∈ Algebra.adjoin ℝ (Set.range sep.P)) := by
  intro sep
  exact ⟨sep.comm_H_E, sep.comm_E_F, sep.noncomm_EF, sep.P_linIndep, sep.comm_PP,
    sep.comm_P_H0, sep.pair_not_both_in_translation_adjoin⟩

-- 5.3 Covariant BT Casimirs & `N ≥ 3` cluster-separability boundary
example :
    let P : Fin 3 → ℝ := ![1, 2, -2]
    let j : Fin 3 → ℝ := ![0, 1, 1]
    (btEnergy 3 P ^ 2 - btMomentumSquared P = 3 ^ 2 ∧
      btPauliLubanskiTime P j * btEnergy 3 P -
        (∑ i : Fin 3, btPauliLubanskiSpace 3 P j i * P i) = 0 ∧
      btPauliLubanskiTime P j ^ 2 -
        (∑ i : Fin 3, (btPauliLubanskiSpace 3 P j i) ^ 2) =
          -(3 ^ 2 * btSpinSquared j)) ∧
    (btClusterKallenKSq 1 1 ![1, 0, 0] 0 = (Real.sqrt 2 - 1) / 2 ∧
      btSingleCenterEnergy 1 1 1 ![1, 0, 0] 0 = clusterAdditiveEnergy 1 1 ![1, 0, 0] 0) ∧
    btSingleCenterEnergy 1 2 1 ![1, 0, 0] 0 ≠ clusterAdditiveEnergy 2 1 ![1, 0, 0] 0 :=
  ⟨bakamjianThomas_covariant_casimirs 3 (by norm_num) ![1, 2, -2] ![0, 1, 1],
    bt_cluster_agree_when_free,
    bt_cluster_separability_obstruction_N3⟩

noncomputable example :
    let bt : BakamjianThomasAlgebra (Module.End ℂ SmoothRHBWavefunction) := default
    (bt.P0 ^ 2 - (bt.P 0 ^ 2 + bt.P 1 ^ 2 + bt.P 2 ^ 2) = bt.M_inv ^ 2 ∧
      (∀ i, bt.X i * bt.M_inv = bt.M_inv * bt.X i) ∧
      (∀ i, bt.P i * bt.M_inv = bt.M_inv * bt.P i)) ∧
    (clusterAdditiveEnergy 2 1 0 0 ^ 2 - btMomentumSquared (0 + 0) = 9 ∧
      clusterAdditiveEnergy 2 1 ![1, 0, 0] 0 ^ 2 -
        btMomentumSquared ((![1, 0, 0] : Fin 3 → ℝ) + 0) = 5 + 2 * Real.sqrt 5 ∧
      (9 : ℝ) ≠ 5 + 2 * Real.sqrt 5) :=
  bt_boost_coupling_obstruction (default : BakamjianThomasAlgebra (Module.End ℂ SmoothRHBWavefunction))

end Target3cAcceptance

-- ============================================================================
-- Section 6b: `#print axioms` Checks Across All Four Synthesis Modules
-- ============================================================================

section AxiomChecks

-- Module 1: Tripotent5FrameTangentDrazin
#print axioms InfoGeometry.Tripotent5FrameDynamics.ad_five_grading_poly
#print axioms InfoGeometry.Tripotent5FrameDynamics.ad_adDrazin4_ad
#print axioms InfoGeometry.Tripotent5FrameDynamics.peirce_relations_of_tripotent
#print axioms InfoGeometry.Tripotent5FrameDynamics.isFiveGraded_of_tripotent
#print axioms InfoGeometry.Tripotent5FrameDynamics.tripotent_five_grade_lie_closure
#print axioms InfoGeometry.Tripotent5FrameDynamics.tripotent_five_grade_lie_vanish_outside
#print axioms InfoGeometry.Tripotent5FrameDynamics.involution_peirceZero_eq_zero
#print axioms InfoGeometry.Tripotent5FrameDynamics.involution_odd_grades_zero
#print axioms InfoGeometry.Tripotent5FrameDynamics.involution_ad_cubic_poly
#print axioms InfoGeometry.Tripotent5FrameDynamics.involution_three_grade_brackets

-- Module 2: TripotentDrazinMetriplectic
#print axioms InfoGeometry.Synthesis.TripotentDrazinMetriplectic.drazin_core_tangent_invariant
#print axioms InfoGeometry.Synthesis.TripotentDrazinMetriplectic.core_metriplectic_tangent_stays_in_core
#print axioms InfoGeometry.Synthesis.TripotentDrazinMetriplectic.core_metriplectic_dissipation_trace
#print axioms InfoGeometry.Synthesis.TripotentDrazinMetriplectic.goldstoneStab3_ker_inter_im_nonempty
#print axioms InfoGeometry.Synthesis.TripotentDrazinMetriplectic.goldstoneStab3_drazin_split
#print axioms InfoGeometry.Synthesis.TripotentDrazinMetriplectic.jordan2_mp_projectors_fail_comm
#print axioms InfoGeometry.Synthesis.TripotentDrazinMetriplectic.dirac_krein_cayley_defect_identity
#print axioms InfoGeometry.Synthesis.TripotentDrazinMetriplectic.dirac_krein_cayley_unitary_of_skew
#print axioms InfoGeometry.Synthesis.TripotentDrazinMetriplectic.neg_one_outside_cayley_chart
#print axioms InfoGeometry.Synthesis.TripotentDrazinMetriplectic.pin_involution_outside_cayley_chart
#print axioms InfoGeometry.Synthesis.TripotentDrazinMetriplectic.pin_factor_cayley_preserves_krein

-- Module 3: SO55RealFormSU3Obstruction
#print axioms InfoGeometry.Synthesis.SO55RealFormSU3Obstruction.su3_perfect
#print axioms InfoGeometry.Synthesis.SO55RealFormSU3Obstruction.su3_simple_ideal_dichotomy
#print axioms InfoGeometry.Synthesis.SO55RealFormSU3Obstruction.so5_ad_range_finrank_ge_three
#print axioms InfoGeometry.Synthesis.SO55RealFormSU3Obstruction.so5_centralizer_finrank_le_seven
#print axioms InfoGeometry.Synthesis.SO55RealFormSU3Obstruction.no_injective_su3_in_so5
#print axioms InfoGeometry.Synthesis.SO55RealFormSU3Obstruction.no_injective_su3_in_so5_prod_so5
#print axioms InfoGeometry.Synthesis.SO55RealFormSU3Obstruction.no_injective_su3_in_compactKSubalgebra
#print axioms InfoGeometry.Synthesis.SO55RealFormSU3Obstruction.su3_to_so6_injective
#print axioms InfoGeometry.Synthesis.SO55RealFormSU3Obstruction.weyl_A2_not_dvd_weyl_B2
#print axioms InfoGeometry.Synthesis.SO55RealFormSU3Obstruction.real_split_vs_complex_vs_clifford_carriers

-- Module 4: GoldstoneThoulessValatinBakamjianBridge
#print axioms InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge.radCoupling_sq_zero_of_index2
#print axioms InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge.radCoupling_nilpotentFlow
#print axioms InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge.blockTVStability_isDrazinInverse
#print axioms InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge.blockTVStability_extract_inertia_on_rad
#print axioms InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge.PairPoincareSeparation.pair_not_both_in_translation_adjoin
#print axioms InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge.concretePairPoincareSeparation
#print axioms InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge.bakamjianThomas_covariant_casimirs
#print axioms InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge.kreinHouseholder_properties
#print axioms InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge.kreinHouseholder_det
#print axioms InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge.kreinHouseholder_not_cayley
#print axioms InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge.pin_chart_preserves_krein_form
#print axioms InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge.bt_cluster_agree_when_free
#print axioms InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge.bt_cluster_separability_obstruction_N3
#print axioms InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge.bt_boost_coupling_obstruction

end AxiomChecks

end TripotentDrazinBoundaryAcceptanceTests

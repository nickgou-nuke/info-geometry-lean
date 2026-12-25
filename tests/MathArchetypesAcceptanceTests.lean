/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import MathArchetypes
import InfoGeometry.Synthesis.OperatorLogErlangenCurvature
import InfoGeometry.PureMath.Order12OperatorCalculusAbstract
import InfoGeometry.PureMath.Order12OperatorCalculusMatrix
import InfoGeometry.Algebraic.OperatorModularFormsAbstract
import InfoGeometry.Modular.OperatorModularFormsMatrix
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Black-Box Acceptance & Axiom-Audit Tests: `MathArchetypes` (Archetypes 1–8)

Independent acceptance checks, concrete non-vacuous witness instantiations,
and programmatic `Lean.collectAxioms` + `#print axioms` verification covering:
- Archetypes 1–8 (including sub-lanes 8a, 8b, 8c)
- `MathArchetypes.LieCocycleHessian`
- `MathArchetypes.MetriplecticAndSU11`
- `MathArchetypes.OzakiIIModularGEMM`
- `MathArchetypes.HessianCurvatureJordan`
-/

set_option autoImplicit false

noncomputable section

namespace MathArchetypesAcceptanceTests

open scoped BigOperators Matrix
open MathArchetypes

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name :=
    #[`MathArchetypes,
      `InfoGeometry.PureMath.HessianCurvatureJordan,
      `InfoGeometry.Synthesis.OperatorLogErlangenCurvature,
      `InfoGeometry.PureMath.Order12OperatorCalculusAbstract,
      `InfoGeometry.PureMath.Order12OperatorCalculusMatrix,
      `InfoGeometry.Algebraic.OperatorModularFormsAbstract,
      `InfoGeometry.Modular.OperatorModularFormsMatrix]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Required module not imported: {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut allAxioms : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !targets.contains owner then continue
    let isCtorIdxImpl := match name with
      | .str (.str _ "ctorIdx") "_impl" => name.isInternalDetail
      | _ => false
    if isCtorIdxImpl then continue
    if (info.isUnsafe || info.isPartial) && !name.toString.endsWith "_unsafe_rec" then
      throwError "Unsafe or partial declaration in reviewed module: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    count := count + 1
  if count == 0 then
    throwError "Zero declarations audited in MathArchetypes"
  logInfo m!"MATH_ARCHETYPES_AUDIT_COUNT: {count}"
  logInfo m!"MATH_ARCHETYPES_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: Archetype 1 — Tripotent 5-Grading & Krein–Cayley / Pin Atlas
-- ============================================================================

section Archetype1Acceptance

open Archetype1

private def tripMat3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 1; 0, 0, 0; 0, 0, -1]

private lemma tripMat3_cube : tripMat3 * tripMat3 * tripMat3 = tripMat3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tripMat3, Matrix.mul_apply, Fin.sum_univ_three]

private noncomputable instance : Invertible (2 : Matrix (Fin 3) (Fin 3) ℝ) :=
  ⟨(2⁻¹ : ℝ) • 1,
   by
     rw [show (2 : Matrix (Fin 3) (Fin 3) ℝ) = 1 + 1 from one_add_one_eq_two.symm,
       mul_add, mul_one, ← two_smul ℝ, smul_smul]
     norm_num,
   by
     rw [show (2 : Matrix (Fin 3) (Fin 3) ℝ) = 1 + 1 from one_add_one_eq_two.symm,
       add_mul, one_mul, ← two_smul ℝ, smul_smul]
     norm_num⟩

private def probeMat3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 2; -1, 0, 3; 2, -3, 1]

/-- Explicit non-commutativity witnesses (`T16`) for all matrix carriers declared in this test. -/
private theorem tripMat3_probeMat3_noncomm :
    tripMat3 * probeMat3 ≠ probeMat3 * tripMat3 := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  norm_num [tripMat3, probeMat3, Matrix.mul_apply, Fin.sum_univ_three] at h01

private theorem mat2_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  Archetype1.mat2_complex_noncomm

private theorem mat2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  Archetype2.mat2_real_noncomm

private theorem mat2_int_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A :=
  Archetype7.mat2_int_noncomm

private def kreinGamma2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
private def kreinDiagS2 : Matrix (Fin 2) (Fin 2) ℂ := !![-1, 0; 0, 1]
private def kreinVecU2 : Fin 2 → ℂ := ![1, 0]

private lemma kreinGamma2_herm : kreinGamma2ᴴ = kreinGamma2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kreinGamma2]

private lemma kreinDiagS2_iso : kreinDiagS2ᴴ * kreinGamma2 * kreinDiagS2 = kreinGamma2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kreinDiagS2, kreinGamma2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma kreinDiagS2_eig : kreinDiagS2 *ᵥ kreinVecU2 = -kreinVecU2 := by
  ext i
  fin_cases i <;> simp [kreinDiagS2, kreinVecU2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma kreinVecU2_noniso :
    dotProduct (star kreinVecU2) (kreinGamma2 *ᵥ kreinVecU2) ≠ 0 := by
  have hval : dotProduct (star kreinVecU2) (kreinGamma2 *ᵥ kreinVecU2) = 1 := by
    simp [kreinVecU2, kreinGamma2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  rw [hval]
  exact one_ne_zero

theorem archetype1_acceptance :
    ad tripMat3 (ad tripMat3 (ad tripMat3 probeMat3)) =
      ad tripMat3 probeMat3 - 3 * (tripMat3 * ad tripMat3 probeMat3 * tripMat3) ∧
    (4 : Matrix (Fin 3) (Fin 3) ℝ) *
      (sandwichProj2 tripMat3 probeMat3 + sandwichProj1 tripMat3 probeMat3) =
      tanProj4 tripMat3 probeMat3 ∧
    (ad tripMat3 probeMat3 ∈ Set.range (ad tripMat3) ↔
      sandwichProj2 tripMat3 (ad tripMat3 probeMat3) +
        sandwichProj1 tripMat3 (ad tripMat3 probeMat3) = ad tripMat3 probeMat3) ∧
    (let R := krein_householder_reflection kreinGamma2 kreinVecU2
     (R * kreinDiagS2)ᴴ * kreinGamma2 * (R * kreinDiagS2) = kreinGamma2 ∧
     (R * kreinDiagS2) *ᵥ kreinVecU2 = kreinVecU2) := by
  have hcube := ad_cube_identity tripMat3 probeMat3 tripMat3_cube
  have hsum := sandwich_proj_sum_eq_tan_proj tripMat3 probeMat3
  have hmem := (mem_range_ad_iff_tangent_eq tripMat3 (ad tripMat3 probeMat3) tripMat3_cube).2
  have hpin := pin_reflection_atlas_reduces_neg_one kreinGamma2 kreinDiagS2
    kreinGamma2_herm kreinDiagS2_iso kreinVecU2 kreinDiagS2_eig kreinVecU2_noniso
  exact ⟨hcube, hsum, hmem, hpin.1, hpin.2.1⟩

end Archetype1Acceptance

-- ============================================================================
-- Section 3: Archetype 2 — Symmetric Cones & Matrix Log-Det Bregman Gap
-- ============================================================================

section Archetype2Acceptance

open Archetype2

private def spd2A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

private lemma spd2A_posDef : spd2A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spd2A]
  · have hquad : star x ⬝ᵥ spd2A *ᵥ x = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp only [star_trivial, spd2A, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i <;> [exact h.1; exact h.2]
    rcases hne with h0 | h1
    · have hpos : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · have hpos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

theorem archetype2_acceptance :
    0 ≤ (2.5 : ℝ) *
      (Real.log (1 : Matrix (Fin 2) (Fin 2) ℝ).det - Real.log spd2A.det +
        ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * spd2A).trace - (2 : ℕ)) ∧
    0 ≤ spd2A.trace - Real.log spd2A.det - (2 : ℕ) :=
  ⟨matrix_logdet_bregman_nonneg (2.5 : ℝ) (by norm_num) spd2A 1 spd2A_posDef Matrix.PosDef.one,
   posdef_trace_log_ineq spd2A spd2A_posDef⟩

end Archetype2Acceptance

-- ============================================================================
-- Section 4: Archetype 3 — Barriers, Dyadic Partition, & Binary Work Duality
-- ============================================================================

section Archetype3Acceptance

open Archetype3

private def prefixLen : Fin 3 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 2

theorem archetype3_acceptance :
    (∑ x ∈ (Finset.univ : Finset (Fin 3)),
      Real.exp (-(Real.log 2) * (prefixLen x : ℝ))) = 1 ∧
    ∀ lam : ℝ, 0 ≤ lam → InfoGeometry.Analysis.SelfConcordant.dikinDampedStep lam < 1 := by
  have hpart := dyadic_partition_duality (Finset.univ : Finset (Fin 3)) prefixLen
  have hsum : (∑ x ∈ (Finset.univ : Finset (Fin 3)), (2 : ℝ) ^ (-(prefixLen x : ℤ))) = 1 := by
    simp [Fin.sum_univ_three, prefixLen]
    norm_num
  refine ⟨hpart.trans hsum, fun lam hlam => ?_⟩
  exact damped_step_lt_one hlam

end Archetype3Acceptance

-- ============================================================================
-- Section 5: Archetype 4 — Singular Response, Fitting Split, & Jordan-2
-- ============================================================================

section Archetype4Acceptance

open Archetype4

theorem archetype4_acceptance :
    IsDrazinInverse
      (InfoGeometry.Algebraic.DrazinSchurSylvester.transition
        (!![(2 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ)
        (!![(1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ)
        (!![(0 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ))
      (InfoGeometry.Algebraic.DrazinSchurSylvester.drazinBlock
        (!![(1 / 2 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ)
        (!![(1 / 2 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ)) 2 ∧
    (let J := InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin.jordan2 (1 : ℝ)
     let P_mp := J * InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin.jordan2MP (1 : ℝ)
     P_mp * P_mp = P_mp ∧ P_mpᴴ = P_mp ∧ J * P_mp ≠ P_mp * J) := by
  refine ⟨block_schur_sylvester_drazin _ _ _ _ _ ?_ ?_ ?_ ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply]
  · ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply]
  · exact moore_penrose_jordan2_obstruction 1 one_ne_zero

theorem archetype4_fitting_acceptance {𝕜 : Type*} [CommRing 𝕜] {V : Type*}
    [AddCommGroup V] [Module 𝕜 V] (D : Index2Drazin 𝕜 V) :
    IsCompl (LinearMap.range (D.M ^ 2)) (LinearMap.ker (D.M ^ 2)) ∧
    LinearMap.range D.Pcore = LinearMap.range (D.M ^ 2) ∧
    LinearMap.range D.Qrad = LinearMap.ker (D.M ^ 2) :=
  ⟨index2_fitting_isCompl D, index2_core_range_eq_sq D, index2_radical_range_eq_ker_sq D⟩

end Archetype4Acceptance

-- ============================================================================
-- Section 6: Archetype 5, LieCocycleHessian, & MetriplecticAndSU11
-- ============================================================================

section Archetype5AndFollowupsAcceptance

open Archetype5
open LieCocycleHessian
open MetriplecticAndSU11

theorem archetype5_brockett_acceptance (H R : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.trace (H * (R * (R * H - H * R) - (R * H - H * R) * R)) =
      -(Matrix.trace ((R * H - H * R) * (R * H - H * R))) :=
  brockett_double_bracket_trace H R

private def concreteMetriplecticSys : MetriplecticSystem ℝ :=
  { poisson := fun _ _ => 0
    metric := fun f g => f 0 * g 0
    H := fun _ => 0
    S := fun x => x + 1
    poisson_skew := fun _ _ => by norm_num
    poisson_sub_right := fun _ _ _ => by norm_num
    metric_symm := fun f g => mul_comm (f 0) (g 0)
    metric_sub_right := fun f g₁ g₂ => by ring
    metric_psd := fun f => mul_self_nonneg (f 0)
    poisson_casimir_S := fun _ => rfl
    metric_degenerate_H := fun _ => by simp }

theorem metriplectic_su11_acceptance :
    concreteMetriplecticSys.bracket concreteMetriplecticSys.H = 0 ∧
    0 ≤ concreteMetriplecticSys.bracket concreteMetriplecticSys.S ∧
    su11Elem 5 (3 + 4 * Complex.I) * su11Elem 5 (3 + 4 * Complex.I) = 0 ∧
    (5 : ℝ) ^ 2 - (3 : ℝ) ^ 2 - (0 : ℝ) ^ 2 = (4 : ℝ) ^ 2 := by
  have hnull : Complex.normSq (3 + 4 * Complex.I) = (5 : ℝ) ^ 2 := by
    rw [Complex.normSq_apply]
    norm_num
  have hcone : (5 : ℝ) ^ 2 - Complex.normSq (3 : ℂ) = (4 : ℝ) ^ 2 := by
    rw [Complex.normSq_apply]
    norm_num
  refine ⟨concreteMetriplecticSys.conserves_H, concreteMetriplecticSys.monotone_S,
    su11Elem_sq_zero_of_null 5 (3 + 4 * Complex.I) hnull, ?_⟩
  simpa using su11_moment_hyperboloid 5 4 (3 : ℂ) hcone

end Archetype5AndFollowupsAcceptance

-- ============================================================================
-- Section 7: Archetype 6 — Concrete 3-Site su(2) IBR & Gaudin Commutativity
-- ============================================================================

section Archetype6Acceptance

open Archetype6

private def distinctPunctures3 : Fin 3 → ℂ
  | 0 => 0
  | 1 => 1
  | 2 => 2

private lemma distinctPunctures3_inj : Function.Injective distinctPunctures3 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [distinctPunctures3] at hab ⊢

theorem archetype6_acceptance (a b : Fin 3) :
    InfoGeometry.Canonical.KZLogarithmicConnection.bracket
      (gaudin_operator distinctPunctures3 concrete_3site_ibr a)
      (gaudin_operator distinctPunctures3 concrete_3site_ibr b) = 0 ∧
    ∃ (ψ : Fin 6 → ℂ) (roots : Fin 5 → ℂ),
      (∑ k : Fin 6, Complex.normSq (ψ k) ≠ 0) ∧
      (∀ z : ℂ, binaryRootPolynomial 5 ψ z = ∏ i : Fin 5, (z - roots i)) ∧
      binaryFormStarBarycenter roots = (0, 0, 0) ∧
      diagonalSymmetricMoment ψ ≠ 0 :=
  ⟨concrete_3site_gaudin_commute distinctPunctures3 distinctPunctures3_inj a b,
   binary_form_barycenter_vs_moment_separation⟩

end Archetype6Acceptance

-- ============================================================================
-- Section 8: Archetype 7 — Split Unimodular Lattices & Twisted Commutants
-- ============================================================================

section Archetype7Acceptance

open Archetype7

theorem archetype7_acceptance :
    IsEvenUnimodularIntGram (balanced_split_gram 1 (fun _ => 0)) ∧
    (2 : ℤ) ∣ dotProduct (![3, 5] : Fin 2 → ℤ)
      (balanced_split_gram 1 (fun _ => 0) *ᵥ ![3, 5]) :=
  ⟨balanced_split_gram_even_unimodular 1 (fun _ => 0),
   even_quad_form_of_symm_even_diag (balanced_split_gram_even_unimodular 1 (fun _ => 0)) ![3, 5]⟩

end Archetype7Acceptance

-- ============================================================================
-- Section 9: Archetype 8 (8a, 8b, OzakiIIModularGEMM, 8c)
-- ============================================================================

section Archetype8Acceptance

open Archetype8
open OzakiIIModularGEMM

private def crtMatA : Matrix (Fin 2) (Fin 2) ℤ := !![20, -3; 7, 19]
private def crtMatB : Matrix (Fin 2) (Fin 2) ℤ := !![18, 5; -2, 35]
private def crtMatA_mod : Matrix (Fin 2) (Fin 2) ℤ := !![3, -3; 7, 2]
private def crtMatB_mod : Matrix (Fin 2) (Fin 2) ℤ := !![1, 5; -2, 1]

private lemma crtMatA_modEq : ∀ i t, crtMatA_mod i t ≡ crtMatA i t [ZMOD (17 : ℤ)] := by
  intro i t
  fin_cases i <;> fin_cases t <;> simp [crtMatA_mod, crtMatA, Int.ModEq]

private lemma crtMatB_modEq : ∀ t j, crtMatB_mod t j ≡ crtMatB t j [ZMOD (17 : ℤ)] := by
  intro t j
  fin_cases t <;> fin_cases j <;> simp [crtMatB_mod, crtMatB, Int.ModEq]

theorem archetype8_acceptance (i j : Fin 2) :
    (crtMatA_mod * crtMatB_mod) i j ≡ (crtMatA * crtMatB) i j [ZMOD (17 : ℤ)] ∧
    smod 24 (17 : ℕ) = 7 :=
  ⟨crt_matrix_entry_modEq 17 crtMatA crtMatB crtMatA_mod crtMatB_mod crtMatA_modEq crtMatB_modEq i j,
   smod_eq_of_modEq 7 (by norm_num) ⟨by norm_num, by norm_num⟩ 24 (by decide)⟩

end Archetype8Acceptance

-- ============================================================================
-- Section 10: Order-3 Hessian Curvature (`MathArchetypes.HessianCurvatureJordan`)
-- ============================================================================

section HessianCurvatureJordanAcceptance

open HessianCurvatureJordan
open InfoGeometry.Jordan
open InfoGeometry.PureMath.SymmetricConeCayleyLegendre
open InfoGeometry.Modular.AmariChentsovDualConnections

private def hcjU2Mat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
private def hcjV2Mat : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private def hcjU2 : SymmMat 2 :=
  ⟨hcjU2Mat, by ext i j; fin_cases i <;> fin_cases j <;> simp [hcjU2Mat]⟩

private def hcjV2 : SymmMat 2 :=
  ⟨hcjV2Mat, by ext i j; fin_cases i <;> fin_cases j <;> simp [hcjV2Mat]⟩

private def hcjGL2 : GL (Fin 2) ℝ :=
  ⟨!![2, 1; 0, 1], !![(1 / 2 : ℝ), -(1 / 2); 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem hessian_curvature_jordan_acceptance :
    skewnessTensor (SPD.identity 2) hcjU2Mat hcjV2Mat hcjU2Mat =
      skewnessTensor (SPD.identity 2) hcjV2Mat hcjU2Mat hcjU2Mat ∧
    (spdDualConnectionManifold (SPD.identity 2)).nabla_m hcjU2 hcjV2 =
      tTensor (spdInvSymm (SPD.identity 2)) hcjU2 hcjV2 ∧
    alphaRiemannCurvature 0 (SPD.identity 2) hcjU2 hcjV2 hcjV2 =
      (-1 / 4 : ℝ) • cartanTriple (spdInvSymm (SPD.identity 2)) hcjU2 hcjV2 hcjV2 ∧
    riemannCurvature (SPD.identity 2) hcjU2 hcjV2 hcjU2 +
      riemannCurvature (SPD.identity 2) hcjV2 hcjU2 hcjU2 +
      riemannCurvature (SPD.identity 2) hcjU2 hcjU2 hcjV2 = 0 ∧
    riemannCurvature (glCongrSPD hcjGL2 (SPD.identity 2))
        (glCongrSymm hcjGL2 hcjU2) (glCongrSymm hcjGL2 hcjV2) (glCongrSymm hcjGL2 hcjV2) =
      glCongrSymm hcjGL2 (riemannCurvature (SPD.identity 2) hcjU2 hcjV2 hcjV2) ∧
    coneHessianMetric 1 (SPD.identity 2)
        (riemannCurvature (SPD.identity 2) hcjU2 hcjV2 hcjV2).1 hcjU2.1 = -2 ∧
    coneHessianMetric 1 (glCongrSPD hcjGL2 (SPD.identity 2))
        (riemannCurvature (glCongrSPD hcjGL2 (SPD.identity 2))
          (glCongrSymm hcjGL2 hcjU2) (glCongrSymm hcjGL2 hcjV2) (glCongrSymm hcjGL2 hcjV2)).1
        (glCongrSymm hcjGL2 hcjU2).1 ≤ 0 ∧
    (∃ U V : SymmMat 2, U.1 * V.1 ≠ V.1 * U.1 ∧
      coneHessianMetric 1 (SPD.identity 2)
        (riemannCurvature (SPD.identity 2) U V V).1 U.1 < 0) := by
  refine ⟨skewness_tensor_symm_12 _ _ _ _, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [levi_civita_curvature_eq_shima_koszul, LinearMap.smul_apply,
      end_comm_t_tensor_eq_cartan_triple]
  · exact first_bianchi_identity (SPD.identity 2) hcjU2 hcjV2 hcjU2
  · exact riemann_curvature_gl_congr_equivariant hcjGL2 (SPD.identity 2) hcjU2 hcjV2 hcjV2
  · rw [sectional_curvature_at_identity_frobenius]
    have hcomm : hcjU2.1 * hcjV2.1 - hcjV2.1 * hcjU2.1 = !![(0 : ℝ), 2; -2, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [hcjU2, hcjV2, hcjU2Mat, hcjV2Mat, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hcomm, frobeniusNormSq]
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · exact sectional_curvature_spd_nonpos _ _ _
  · obtain ⟨U, V, hne, _, hlt⟩ := sectional_curvature_strict_neg_witness_mat2
    exact ⟨U, V, hne, hlt⟩

/-- Concrete black-box acceptance test exercising all 7 pasted declarations in
`MathArchetypes.HessianCurvatureJordan`: `jordanNeg`, `lieBracket`,
`shima_commutator_eq_lieTriple`, `shima_first_bianchi`, `jordanNeg_congruence`,
`shima_curvature_congruence`, and `sym_sectional_curvature_eq_and_nonpos`. -/
theorem hessian_curvature_jordan_7decls_acceptance :
    jordanNeg (SPD.identity 2) hcjU2 (jordanNeg (SPD.identity 2) hcjV2 hcjU2) -
      jordanNeg (SPD.identity 2) hcjV2 (jordanNeg (SPD.identity 2) hcjU2 hcjU2) =
      cartanTriple (spdInvSymm (SPD.identity 2)) hcjU2 hcjV2 hcjU2 ∧
    riemannCurvature (SPD.identity 2) hcjU2 hcjV2 hcjU2 +
      riemannCurvature (SPD.identity 2) hcjV2 hcjU2 hcjU2 +
      riemannCurvature (SPD.identity 2) hcjU2 hcjU2 hcjV2 = 0 ∧
    jordanNeg (glCongrSPD hcjGL2 (SPD.identity 2)) (glCongrSymm hcjGL2 hcjU2)
        (glCongrSymm hcjGL2 hcjV2) =
      glCongrSymm hcjGL2 (jordanNeg (SPD.identity 2) hcjU2 hcjV2) ∧
    riemannCurvature (glCongrSPD hcjGL2 (SPD.identity 2))
        (glCongrSymm hcjGL2 hcjU2) (glCongrSymm hcjGL2 hcjV2) (glCongrSymm hcjGL2 hcjV2) =
      glCongrSymm hcjGL2 (riemannCurvature (SPD.identity 2) hcjU2 hcjV2 hcjV2) ∧
    (coneHessianMetric 1 (SPD.identity 2)
        (riemannCurvature (SPD.identity 2) hcjU2 hcjV2 hcjV2).1 hcjU2.1 =
      -(1 / 4 : ℝ) * frobeniusNormSq (lieBracket hcjU2.1 hcjV2.1) ∧
    coneHessianMetric 1 (SPD.identity 2)
        (riemannCurvature (SPD.identity 2) hcjU2 hcjV2 hcjV2).1 hcjU2.1 ≤ 0) :=
  ⟨shima_commutator_eq_lieTriple (SPD.identity 2) hcjU2 hcjV2 hcjU2,
   shima_first_bianchi (SPD.identity 2) hcjU2 hcjV2 hcjU2,
   jordanNeg_congruence hcjGL2 (SPD.identity 2) hcjU2 hcjV2,
   shima_curvature_congruence hcjGL2 (SPD.identity 2) hcjU2 hcjV2 hcjV2,
   sym_sectional_curvature_eq_and_nonpos hcjU2 hcjV2⟩

end HessianCurvatureJordanAcceptance

-- ============================================================================
-- Section 10b: Operator-Logarithm Erlangen Curvature Synthesis (M1)
-- ============================================================================

section OperatorLogErlangenCurvatureAcceptance

open InfoGeometry.Synthesis.OperatorLogErlangenCurvature
open InfoGeometry.Jordan
open InfoGeometry.Architecture.MatrixSymmetricCone
open InfoGeometry.PureMath.SymmetricConeCayleyLegendre
open InfoGeometry.PureMath.HessianCurvatureJordan

private def olecU2 : SymmMat 2 :=
  ⟨!![1, 0; 0, -1], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private def olecV2 : SymmMat 2 :=
  ⟨!![0, 1; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private def olecGL2 : GL (Fin 2) ℝ :=
  ⟨!![2, 1; 0, 1], !![(1 / 2 : ℝ), -(1 / 2); 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- Concrete black-box acceptance test exercising all 12 declarations in
`InfoGeometry.Synthesis.OperatorLogErlangenCurvature`. -/
theorem operator_log_erlangen_curvature_acceptance :
    weylLogCocycle (olecGL2 * olecGL2) =
      weylLogCocycle olecGL2 + weylLogCocycle olecGL2 ∧
    logDetPotential (olecGL2 • SPD.identity 2) =
      logDetPotential (SPD.identity 2) + weylLogCocycle olecGL2 ∧
    dikinMetric (olecGL2 • SPD.identity 2)
        (congruenceAction olecGL2.val olecU2.1) (congruenceAction olecGL2.val olecV2.1) =
      dikinMetric (SPD.identity 2) olecU2.1 olecV2.1 ∧
    amariT (SPD.identity 2) olecU2 (amariT (SPD.identity 2) olecV2 olecU2) -
      amariT (SPD.identity 2) olecV2 (amariT (SPD.identity 2) olecU2 olecU2) =
      cartanTriple (spdInvSymm (SPD.identity 2)) olecU2 olecV2 olecU2 ∧
    shimaCurvature (SPD.identity 2) olecU2 olecV2 olecV2 =
      (-1 / 4 : ℝ) • cartanTriple (spdInvSymm (SPD.identity 2)) olecU2 olecV2 olecV2 ∧
    shimaCurvature (SPD.identity 2) olecU2 olecV2 olecU2 +
      shimaCurvature (SPD.identity 2) olecV2 olecU2 olecU2 +
      shimaCurvature (SPD.identity 2) olecU2 olecU2 olecV2 = 0 ∧
    dikinMetric (SPD.identity 2)
        (shimaCurvature (SPD.identity 2) olecU2 olecV2 olecV2).1 olecU2.1 ≤ 0 :=
  ⟨weylLogCocycle_mul olecGL2 olecGL2,
   logDetPotential_quasi_invariant olecGL2 (SPD.identity 2),
   dikinMetric_congruence_invariant olecGL2 (SPD.identity 2) olecU2.1 olecV2.1,
   amariT_comm_eq_lie_triple (SPD.identity 2) olecU2 olecV2 olecU2,
   shimaCurvature_eq_cartan_triple (SPD.identity 2) olecU2 olecV2 olecV2,
   shimaCurvature_bianchi (SPD.identity 2) olecU2 olecV2 olecU2,
   shimaCurvature_sectional_nonpos (SPD.identity 2) olecU2 olecV2⟩

end OperatorLogErlangenCurvatureAcceptance

-- ============================================================================
-- Section 10c: Order 1–2 Operator Calculus & Operator Modular Forms (M2 & M3)
-- ============================================================================

section Order12AndModularAcceptance

open scoped MatrixOrder ComplexOrder
open InfoGeometry.PureMath.Order12OperatorCalculusAbstract
open InfoGeometry.PureMath.Order12OperatorCalculusMatrix
open InfoGeometry.Algebraic.OperatorModularFormsAbstract
open InfoGeometry.Modular.OperatorModularFormsMatrix

theorem order12_operator_calculus_acceptance :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A) ∧
    (∃ Z : Matrix (Fin 2) (Fin 2) ℂ,
      (InfoGeometry.Algebraic.OperatorModularForms.opIm Z).PosDef ∧ Zᵀ ≠ Z) :=
  ⟨(matrix_real_noncomm_witness 0).1,
   (matrix_complex_noncomm_witness 0).1,
   nonsymmetric_siegel_upper_half_witness⟩

theorem operator_modular_forms_acceptance :
    (noncommSiegelNonSymmMatᵀ ≠ noncommSiegelNonSymmMat ∧
      (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm
        noncommSiegelNonSymmMat).PosDef) ∧
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A) ∧
    (∃ f g : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
      rcBracket (1 : ℝ) (1 : ℝ) 1 f g ≠ -rcBracket (1 : ℝ) (1 : ℝ) 1 g f) :=
  ⟨noncommSiegel_nonSymmetric_witness,
   matrix_trapT16_real,
   matrix_trapT16_complex,
   matrixRC1_not_skew_symm_witness⟩

end Order12AndModularAcceptance

-- ============================================================================
-- Section 11: Explicit `#print axioms` Across Every Archetype & Follow-up
-- ============================================================================

-- Archetype 1
#print axioms Archetype1.sandwich_proj_even2
#print axioms Archetype1.sandwich_proj_odd1
#print axioms Archetype1.mem_range_ad_iff_tangent_eq
#print axioms Archetype1.krein_cayley_chart_identity
#print axioms Archetype1.pin_reflection_atlas_reduces_neg_one
#print axioms archetype1_acceptance

-- Archetype 2
#print axioms Archetype2.unified_eps_cayley_identity
#print axioms Archetype2.legendre_hessian_metric_duality
#print axioms Archetype2.riccati_to_linear_cone_flow
#print axioms Archetype2.matrix_logdet_bregman_nonneg
#print axioms archetype2_acceptance

-- Archetype 3
#print axioms Archetype3.birkhoff_contraction
#print axioms Archetype3.birkhoff_contraction_tendsto_zero
#print axioms Archetype3.dyadic_partition_duality
#print axioms Archetype3.information_cycle_efficiency_pos
#print axioms archetype3_acceptance

-- Archetype 4
#print axioms Archetype4.posteriori_response_error_identity
#print axioms Archetype4.symplectic_core_radical_orthogonal
#print axioms Archetype4.index2_fitting_isCompl
#print axioms Archetype4.moore_penrose_jordan2_obstruction
#print axioms archetype4_acceptance
#print axioms archetype4_fitting_acceptance

-- Archetype 5
#print axioms Archetype5.sp2_automorphy_cocycle_mul
#print axioms Archetype5.sp2_mobius_mul
#print axioms Archetype5.brockett_double_bracket_trace
#print axioms Archetype5.fourier_inversion
#print axioms archetype5_brockett_acceptance

-- Follow-up 1: LieCocycleHessian
#print axioms LieCocycleHessian.LieTwoCocycle.inducedForm_symm
#print axioms LieCocycleHessian.LieTwoCocycle.inducedForm_wellDefined
#print axioms LieCocycleHessian.legendre_dual_invariant_under_affine_cocycle
#print axioms LieCocycleHessian.drazin_inducedForm_symm_and_ker_vanish

-- Follow-up 3: MetriplecticAndSU11
#print axioms MetriplecticAndSU11.MetriplecticSystem.conserves_H
#print axioms MetriplecticAndSU11.MetriplecticSystem.monotone_S
#print axioms MetriplecticAndSU11.su11Elem_sq
#print axioms MetriplecticAndSU11.su11Elem_sq_zero_of_null
#print axioms MetriplecticAndSU11.su11_moment_hyperboloid
#print axioms metriplectic_su11_acceptance

-- Archetype 6
#print axioms Archetype6.arnold_partial_fraction
#print axioms Archetype6.gaudin_operators_commute
#print axioms Archetype6.concrete_3site_ibr
#print axioms Archetype6.concrete_3site_gaudin_commute
#print axioms Archetype6.binary_form_barycenter_vs_moment_separation
#print axioms archetype6_acceptance

-- Archetype 7
#print axioms Archetype7.z2_quotient_operator_sq_zero
#print axioms Archetype7.z2_twisted_bipartite_unification
#print axioms Archetype7.balanced_split_gram_even_unimodular
#print axioms Archetype7.even_quad_form_of_symm_even_diag
#print axioms archetype7_acceptance

-- Archetype 8 (8a, 8b, OzakiIIModularGEMM, 8c)
#print axioms Archetype8.radix_slice_dot_product_exact
#print axioms Archetype8.crt_moduli_table16_valid
#print axioms Archetype8.crt_dot_product_exact
#print axioms Archetype8.garner_dot_product_exact
#print axioms OzakiIIModularGEMM.smod_eq_of_modEq
#print axioms OzakiIIModularGEMM.int8_dotProduct_no_int32_overflow
#print axioms OzakiIIModularGEMM.crt_matrix_entry_modEq
#print axioms Archetype8.hyperpower_iter_annihilates_radical
#print axioms Archetype8.hyperpower_iter_preserves_core
#print axioms archetype8_acceptance

-- Order-3 Hessian Curvature (MathArchetypes.HessianCurvatureJordan)
#print axioms HessianCurvatureJordan.skewness_tensor_totally_symmetric
#print axioms HessianCurvatureJordan.has_deriv_at_dikin_metric
#print axioms HessianCurvatureJordan.spd_dual_conn_levi_civita
#print axioms HessianCurvatureJordan.nabla_minus_one_flat
#print axioms HessianCurvatureJordan.levi_civita_curvature_eq_shima_koszul
#print axioms HessianCurvatureJordan.riemann_curvature_eq_cartan_triple
#print axioms HessianCurvatureJordan.first_bianchi_identity
#print axioms HessianCurvatureJordan.riemann_curvature_gl_congr_equivariant
#print axioms HessianCurvatureJordan.sectional_curvature_at_identity_frobenius
#print axioms HessianCurvatureJordan.sectional_curvature_spd_nonpos
#print axioms HessianCurvatureJordan.sectional_curvature_strict_neg_witness_mat2
#print axioms HessianCurvatureJordan.jordanNeg
#print axioms HessianCurvatureJordan.lieBracket
#print axioms HessianCurvatureJordan.shima_commutator_eq_lieTriple
#print axioms HessianCurvatureJordan.shima_first_bianchi
#print axioms HessianCurvatureJordan.jordanNeg_congruence
#print axioms HessianCurvatureJordan.shima_curvature_congruence
#print axioms HessianCurvatureJordan.sym_sectional_curvature_eq_and_nonpos
#print axioms hessian_curvature_jordan_acceptance
#print axioms hessian_curvature_jordan_7decls_acceptance

-- M1: OperatorLogErlangenCurvature (all 12 declarations)
#print axioms InfoGeometry.Synthesis.OperatorLogErlangenCurvature.logDetPotential
#print axioms InfoGeometry.Synthesis.OperatorLogErlangenCurvature.weylLogCocycle
#print axioms InfoGeometry.Synthesis.OperatorLogErlangenCurvature.weylLogCocycle_mul
#print axioms InfoGeometry.Synthesis.OperatorLogErlangenCurvature.logDetPotential_quasi_invariant
#print axioms InfoGeometry.Synthesis.OperatorLogErlangenCurvature.dikinMetric
#print axioms InfoGeometry.Synthesis.OperatorLogErlangenCurvature.dikinMetric_congruence_invariant
#print axioms InfoGeometry.Synthesis.OperatorLogErlangenCurvature.amariT
#print axioms InfoGeometry.Synthesis.OperatorLogErlangenCurvature.shimaCurvature
#print axioms InfoGeometry.Synthesis.OperatorLogErlangenCurvature.amariT_comm_eq_lie_triple
#print axioms InfoGeometry.Synthesis.OperatorLogErlangenCurvature.shimaCurvature_eq_cartan_triple
#print axioms InfoGeometry.Synthesis.OperatorLogErlangenCurvature.shimaCurvature_bianchi
#print axioms InfoGeometry.Synthesis.OperatorLogErlangenCurvature.shimaCurvature_sectional_nonpos
#print axioms operator_log_erlangen_curvature_acceptance

-- M2: Order12OperatorCalculusAbstract & Order12OperatorCalculusMatrix
#print axioms InfoGeometry.PureMath.Order12OperatorCalculusAbstract.noncomm_resolvent_perturb_left
#print axioms InfoGeometry.PureMath.Order12OperatorCalculusAbstract.banach_duhamel_comp_logFDeriv_eq_id
#print axioms InfoGeometry.PureMath.Order12OperatorCalculusAbstract.mcLeft_maurerCartan_eq
#print axioms InfoGeometry.PureMath.Order12OperatorCalculusAbstract.cotangentLiftH_preserves_paraKahler
#print axioms InfoGeometry.PureMath.Order12OperatorCalculusAbstract.alg_wirtinger_second_var_eq
#print axioms InfoGeometry.PureMath.Order12OperatorCalculusAbstract.AbstractModularTriple.kms_identity
#print axioms InfoGeometry.PureMath.Order12OperatorCalculusMatrix.has_fderiv_within_at_neg_cfc_log_complex
#print axioms InfoGeometry.PureMath.Order12OperatorCalculusMatrix.complex_kubo_mori_two_sided_inv
#print axioms InfoGeometry.PureMath.Order12OperatorCalculusMatrix.mc_solder_complex_gram_pullback
#print axioms InfoGeometry.PureMath.Order12OperatorCalculusMatrix.unitary_cotangent_lift_preserves_paraKahler_and_kks
#print axioms InfoGeometry.PureMath.Order12OperatorCalculusMatrix.wirtingerMixedSecondFDeriv_tubeLogDetPotential
#print axioms InfoGeometry.PureMath.Order12OperatorCalculusMatrix.tube_sp2_invariance_via_pluriharmonicity
#print axioms InfoGeometry.PureMath.Order12OperatorCalculusMatrix.hasDerivAt_modularAutomorphismComplex_zero
#print axioms order12_operator_calculus_acceptance

-- M3: OperatorModularFormsAbstract & OperatorModularFormsMatrix
#print axioms InfoGeometry.Algebraic.OperatorModularFormsAbstract.operatorSiegelConeAlg_sp2_invariant
#print axioms InfoGeometry.Algebraic.OperatorModularFormsAbstract.psi_opIm_cocycle
#print axioms InfoGeometry.Algebraic.OperatorModularFormsAbstract.OpEisenstein.bimodule_comp
#print axioms InfoGeometry.Algebraic.OperatorModularFormsAbstract.abstractNarainTheta_orthogonal_invariant
#print axioms InfoGeometry.Algebraic.OperatorModularFormsAbstract.rcStarTrunc_two_assoc_coeffs
#print axioms InfoGeometry.Modular.OperatorModularFormsMatrix.noncommSiegel_mobius_posDef
#print axioms InfoGeometry.Modular.OperatorModularFormsMatrix.realifiedPsi_cocycle
#print axioms InfoGeometry.Modular.OperatorModularFormsMatrix.summable_matrixEisenstein
#print axioms InfoGeometry.Modular.OperatorModularFormsMatrix.matrixEisenstein_sl2z_covariant
#print axioms InfoGeometry.Modular.OperatorModularFormsMatrix.narainSiegelTheta_orthogonal_transport
#print axioms InfoGeometry.Modular.OperatorModularFormsMatrix.narainSiegelTheta_translation_even
#print axioms InfoGeometry.Modular.OperatorModularFormsMatrix.matrixRCStar2_assoc_coeffs_complex
#print axioms operator_modular_forms_acceptance

end MathArchetypesAcceptanceTests

end noncomputable section

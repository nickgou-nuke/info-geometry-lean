/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Synthesis.GaloisDrazinPicardVessiot
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Black-Box Acceptance & Axiom-Audit Tests: `MathArchetypes.GaloisDrazinPicardVessiot`

Independent black-box acceptance checks, concrete non-vacuous witnesses, Trap T16
noncommutativity witnesses, and programmatic `Lean.collectAxioms` + `#print axioms`
verification across `InfoGeometry.Synthesis.GaloisDrazinPicardVessiot`:
- Programmatic `Lean.collectAxioms` and `isUnsafe`/`isPartial` audit over every
  declaration owned by `InfoGeometry.Synthesis.GaloisDrazinPicardVessiot`
- Starting Kernel (`PicardVessiotUnipotent`, `CyclotomicCRTUnits`, `MajoranaGaloisInvariants`)
- Face 1: Abelian / Cyclotomic Galois Theory & Bost–Connes / Ozaki-II Duality
- Face 2: Drazin One-Parameter Dynamics (Parabolic, Elliptic, Hyperbolic, Loxodromic,
  Core–Radical Split, Differential Constant Ratio, and `ChiralDrazinBridge`/`EmergentCollectiveMetricBridge`)
- Face 3: Classical Galois Theory of the Majorana Polynomial, Newton–Girard, Multipoles, & Quartic
- Face 4: Finite-Field Frobenius (`F₂` Golay, `F₄` Hexacode) & Covering Galois Theory (`T² → K²`, pro-2 odometer)
- Section 5: Trap T16 Noncommutativity Witnesses
-/

set_option autoImplicit false

noncomputable section

namespace GaloisDrazinPicardVessiotAcceptanceTests

open scoped BigOperators Matrix Polynomial
open Lean Elab Command

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

run_cmd do
  let env ← getEnv
  let target : Name := `InfoGeometry.Synthesis.GaloisDrazinPicardVessiot
  unless env.header.moduleNames.contains target do
    throwError "Required module not imported: {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut allAxioms : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if owner != target then continue
    let isCtorIdxImpl := !info.isAxiom && match name with
      | .str (.str _ "ctorIdx") "_impl" => name.isInternalDetail
      | _ => false
    if isCtorIdxImpl then continue
    let isUnsafeRec := !info.isAxiom && name.isInternalDetail && name.toString.endsWith "_unsafe_rec"
    if isUnsafeRec then continue
    if info.isUnsafe || info.isPartial then
      throwError "Unsafe or partial declaration in {owner}: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    count := count + 1
  if count == 0 then
    throwError "Zero declarations audited in {target}"
  let requiredDecls : Array Name := #[
    `MathArchetypes.GaloisDrazinPicardVessiot.unipotentGa_add,
    `MathArchetypes.GaloisDrazinPicardVessiot.cyclotomicUnit_crt_injective,
    `MathArchetypes.GaloisDrazinPicardVessiot.majorana_galois_power_sum_invariant,
    `MathArchetypes.GaloisDrazinPicardVessiot.cyclotomicGalEquivZMod,
    `MathArchetypes.GaloisDrazinPicardVessiot.cyclotomicGal_restrict_compat,
    `MathArchetypes.GaloisDrazinPicardVessiot.cyclotomicGalProjLimitEquivZHatUnits,
    `MathArchetypes.GaloisDrazinPicardVessiot.zHatUnits_bostConnes_equivariance,
    `MathArchetypes.GaloisDrazinPicardVessiot.drazinParabolicFlow,
    `MathArchetypes.GaloisDrazinPicardVessiot.ellipticU1Hom,
    `MathArchetypes.GaloisDrazinPicardVessiot.hyperbolicGmHom,
    `MathArchetypes.GaloisDrazinPicardVessiot.loxodromicGroupHom,
    `MathArchetypes.GaloisDrazinPicardVessiot.drazin_core_radical_split,
    `MathArchetypes.GaloisDrazinPicardVessiot.drazinRadical_conjugationCompatibility,
    `MathArchetypes.GaloisDrazinPicardVessiot.differential_constant_ratio,
    `MathArchetypes.GaloisDrazinPicardVessiot.tacWitness_core_radical_bridge,
    `MathArchetypes.GaloisDrazinPicardVessiot.majoranaPolynomial_eval,
    `MathArchetypes.GaloisDrazinPicardVessiot.majoranaGalEmbedPerm_injective,
    `MathArchetypes.GaloisDrazinPicardVessiot.newton_girard_recurrence,
    `MathArchetypes.GaloisDrazinPicardVessiot.not_root_in_solvableByRad_of_gal_bijective,
    `MathArchetypes.GaloisDrazinPicardVessiot.multipoleT_legendre_gal_invariant,
    `MathArchetypes.GaloisDrazinPicardVessiot.permutedQuartet_eq_sign_smul,
    `MathArchetypes.GaloisDrazinPicardVessiot.golay_cyclotomic23_factor_degree,
    `MathArchetypes.GaloisDrazinPicardVessiot.zmod23_frobenius_three_orbits,
    `MathArchetypes.GaloisDrazinPicardVessiot.f4_frobenius_nontrivial,
    `MathArchetypes.GaloisDrazinPicardVessiot.hexacode_min_weight_four,
    `MathArchetypes.GaloisDrazinPicardVessiot.hexacode_frobenius_swap_invariant,
    `MathArchetypes.GaloisDrazinPicardVessiot.kleinCover_free_action,
    `MathArchetypes.GaloisDrazinPicardVessiot.klein_fiber_bijective,
    `MathArchetypes.GaloisDrazinPicardVessiot.pro2Trunc_odometerSucc,
    `MathArchetypes.GaloisDrazinPicardVessiot.mat2_real_noncomm_t16,
    `MathArchetypes.GaloisDrazinPicardVessiot.mat2_complex_noncomm_t16,
    `MathArchetypes.GaloisDrazinPicardVessiot.mat3_real_noncomm_t16,
    `MathArchetypes.GaloisDrazinPicardVessiot.mat4_real_noncomm_t16,
    `MathArchetypes.GaloisDrazinPicardVessiot.mat4_complex_noncomm_t16,
    `MathArchetypes.GaloisDrazinPicardVessiot.mat8_real_noncomm_t16,
    `MathArchetypes.GaloisDrazinPicardVessiot.pnatShiftOp_noncomm_t16,
    `MathArchetypes.GaloisDrazinPicardVessiot.endV_noncomm_t16
  ]
  for decl in requiredDecls do
    match env.getModuleIdxFor? decl with
    | none => throwError "Missing required declaration: {decl}"
    | some idx =>
      let owner := env.header.moduleNames[idx.toNat]!
      if owner != target then
        throwError "Declaration {decl} owned by {owner}, expected {target}"
  logInfo m!"GALOIS_DPV_AUDIT_COUNT: {count}"
  logInfo m!"GALOIS_DPV_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

open MathArchetypes.GaloisDrazinPicardVessiot

-- ============================================================================
-- Section 2: Closed Trap T16 Noncommutativity Witnesses
-- ============================================================================

section TrapT16TestWitnesses

open InfoGeometry.PureMath.FilteredColimitProjectiveLimit
open KleinBrillouinBase

theorem test_mat2_real_noncomm_t16 :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![(0 : ℝ), 1; 0, 0], !![(0 : ℝ), 0; 1, 0], fun h => ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem test_mat2_complex_noncomm_t16 :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  mat2_complex_noncomm_t16

theorem test_mat2_zmod2_noncomm_t16 :
    ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod 2), A * B ≠ B * A :=
  mat2_zmod2_noncomm_t16

theorem test_mat3_real_noncomm_t16 :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  mat3_real_noncomm_t16

theorem test_mat4_real_noncomm_t16 :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  mat4_real_noncomm_t16

theorem test_mat4_complex_noncomm_t16 :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A * B ≠ B * A :=
  mat4_complex_noncomm_t16

theorem test_mat8_real_noncomm_t16 :
    ∃ A B : Matrix (Fin 8) (Fin 8) ℝ, A * B ≠ B * A :=
  mat8_real_noncomm_t16

theorem test_pnatShiftOp_noncomm_t16 :
    ∃ A B : PNatShiftOp, A * B ≠ B * A :=
  pnatShiftOp_noncomm_t16

theorem test_endV_noncomm_t16 :
    ∃ A B : Module.End ℝ (Fin 2 → ℝ), A * B ≠ B * A :=
  endV_noncomm_t16

theorem test_endBrillouin_noncomm_t16 :
    ∃ A B : Module.End ℝ (BrillouinTorus → ℝ), A * B ≠ B * A :=
  endBrillouin_noncomm_t16

end TrapT16TestWitnesses

-- ============================================================================
-- Section 3: Starting Kernel Acceptance Checks
-- ============================================================================

section StartingKernelAcceptance

private def nilpMat2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

private lemma nilpMat2_sq : nilpMat2 * nilpMat2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nilpMat2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma nilpMat2_ne : nilpMat2 ≠ 0 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  norm_num [nilpMat2] at h01

private def conjUnit2 : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
  ⟨!![2, 0; 0, 1], !![(1 / 2 : ℝ), 0; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem starting_kernel_acceptance :
    unipotentGa nilpMat2 (0 : ℝ) = 1 ∧
    unipotentGa nilpMat2 ((2 : ℝ) + 3) = unipotentGa nilpMat2 (2 : ℝ) * unipotentGa nilpMat2 (3 : ℝ) ∧
    unipotentGa nilpMat2 (2 : ℝ) * unipotentGa nilpMat2 (-2 : ℝ) = 1 ∧
    Function.Injective (unipotentGaHom (𝕜 := ℝ) nilpMat2 nilpMat2_sq) ∧
    ((conjUnit2 : Matrix (Fin 2) (Fin 2) ℝ) * unipotentGa nilpMat2 (3 : ℝ) *
        ((conjUnit2⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) =
      unipotentGa ((conjUnit2 : Matrix (Fin 2) (Fin 2) ℝ) * nilpMat2 *
        ((conjUnit2⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ)) (3 : ℝ)) ∧
    Nat.card (ZMod (3 * 4))ˣ = Nat.card (ZMod 3)ˣ * Nat.card (ZMod 4)ˣ ∧
    Function.Bijective (cyclotomicUnitListCRT [3, 4, 5]) ∧
    ((∑ a : Fin 3, ((![(1 : ℝ), 2, 3] : Fin 3 → ℝ) (Equiv.swap (0 : Fin 3) 1 a)) ^ 2) =
      ∑ a : Fin 3, ((![(1 : ℝ), 2, 3] : Fin 3 → ℝ) a) ^ 2) := by
  have hpair : ([3, 4, 5] : List ℕ).Pairwise Nat.Coprime := by decide
  refine ⟨unipotentGa_zero nilpMat2, unipotentGa_add nilpMat2 nilpMat2_sq (2 : ℝ) (3 : ℝ),
    unipotentGa_inv nilpMat2 nilpMat2_sq (2 : ℝ),
    unipotentGaHom_injective_of_field nilpMat2 nilpMat2_sq nilpMat2_ne,
    unipotentGa_conj conjUnit2 nilpMat2 (3 : ℝ),
    cyclotomicUnitCRTEquiv_card 3 4 (by norm_num),
    cyclotomicUnit_list_bijective [3, 4, 5] hpair,
    majorana_galois_power_sum_invariant (Equiv.swap (0 : Fin 3) 1)
      (![(1 : ℝ), 2, 3] : Fin 3 → ℝ) (fun x => x ^ 2)⟩

end StartingKernelAcceptance

-- ============================================================================
-- Section 4: Face 1 Acceptance Checks (Cyclotomic Galois, ZHatUnits, Bost–Connes)
-- ============================================================================

section Face1Acceptance

open InfoGeometry.PureMath.DyadicColimitProfiniteLimit
open InfoGeometry.PureMath.FilteredColimitProjectiveLimit
open InfoGeometry.PureMath.OzakiLimitDuality
open InfoGeometry.Algebra.BostConnesGenerators
open InfoGeometry.Algebra.BostConnesModularAutomorphism
open InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge

private local instance (N : ℕ+) : NeZero (N : ℕ) := ⟨N.pos.ne'⟩

private def negOneZHatUnits : ZHatUnits where
  val _ := -1
  compat {_ _} _ := by
    apply Units.ext
    simp [ZMod.unitsMap]

private lemma negOneZHatUnits_ne_one : negOneZHatUnits ≠ 1 := by
  intro h
  have h3 := congrArg (fun u : ZHatUnits => u.val 3) h
  change (-1 : (ZMod 3)ˣ) = 1 at h3
  exact (by decide : (-1 : (ZMod 3)ˣ) ≠ 1) h3

private def trivialPNatPhaseFlow : ModularPhaseFlow PNatShiftOp where
  u _ _ := 1
  central _ _ _ := by rw [one_mul, mul_one]
  unitary _ _ := by simp
  mul _ _ _ := by rw [one_mul]
  one _ := rfl
  time_zero _ := rfl
  time_add _ _ _ := by rw [one_mul]

theorem face1_cyclotomic_bostConnes_acceptance
    (σ τ : Gal(CyclotomicField 12 ℚ / ℚ)) :
    σ * τ = τ * σ ∧
    cyclotomicGalEquivZMod 3 (cyclotomicRestrict (by decide : 3 ∣ 12) σ) =
      cyclotomicUnitProj (by decide : 3 ∣ 12) (cyclotomicGalEquivZMod 12 σ) ∧
    ((cyclotomicGalCRTEquiv (by decide : Nat.Coprime 3 4) σ).1 =
        cyclotomicRestrict (dvd_mul_right 3 4) σ ∧
      (cyclotomicGalCRTEquiv (by decide : Nat.Coprime 3 4) σ).2 =
        cyclotomicRestrict (dvd_mul_left 4 3) σ) ∧
    cyclotomicGalProjLimitEquivZHatUnits.symm negOneZHatUnits ≠ 1 ∧
    zHatUnitsProj (3 : ℕ+) negOneZHatUnits = -1 ∧
    negOneZHatUnits * negOneZHatUnits = 1 ∧
    (bostConnesStructureWitness.P 2 * bostConnesStructureWitness.P 2 =
      bostConnesStructureWitness.P 2) ∧
    ((zHatUnitsRatModIntGaloisAction.galois_structure bostConnesStructureWitness
        negOneZHatUnits).P 2 = bostConnesStructureWitness.P 2 ∧
      heckeRangeProj (toBostConnesHeckeAlgebra
        (zHatUnitsRatModIntGaloisAction.galois_structure bostConnesStructureWitness
          negOneZHatUnits)) 2 =
        heckeRangeProj (toBostConnesHeckeAlgebra bostConnesStructureWitness) 2) ∧
    ((trivialPNatPhaseFlow.sigma_structure
        (zHatUnitsRatModIntGaloisAction.galois_structure bostConnesStructureWitness
          negOneZHatUnits) 1).e (QuotientAddGroup.mk (1 / 3 : ℚ)) =
      (zHatUnitsRatModIntGaloisAction.galois_structure
        (trivialPNatPhaseFlow.sigma_structure bostConnesStructureWitness 1)
          negOneZHatUnits).e (QuotientAddGroup.mk (1 / 3 : ℚ))) ∧
    zHatUnitsColimitAut ℤ (negOneZHatUnits * negOneZHatUnits) =
      zHatUnitsColimitAut ℤ negOneZHatUnits * zHatUnitsColimitAut ℤ negOneZHatUnits := by
  have : IsCyclotomicExtension {12} ℚ (CyclotomicField 12 ℚ) :=
    CyclotomicField.isCyclotomicExtension 12 ℚ
  have : NumberField (CyclotomicField 12 ℚ) :=
    IsCyclotomicExtension.numberField {12} ℚ (CyclotomicField 12 ℚ)
  have hbc := zHatUnits_bostConnes_equivariance
    bostConnesStructureWitness trivialPNatPhaseFlow
    negOneZHatUnits negOneZHatUnits 1 2
    (QuotientAddGroup.mk (1 / 3 : ℚ)) (0 : ProfiniteIntegers) ℤ
  have hne : cyclotomicGalProjLimitEquivZHatUnits.symm negOneZHatUnits ≠ 1 := by
    intro h
    apply negOneZHatUnits_ne_one
    have h' := congrArg cyclotomicGalProjLimitEquivZHatUnits h
    simpa [map_one] using h'
  have hsq : negOneZHatUnits * negOneZHatUnits = 1 := by
    apply ZHatUnits.ext
    funext N
    apply Units.ext
    change (-1 : ZMod (N : ℕ)) * (-1) = 1
    ring
  exact ⟨ratCyclotomicGal_comm 12 (CyclotomicField 12 ℚ) σ τ,
    cyclotomicGal_restrict_compat (by decide : 3 ∣ 12) σ,
    ⟨(cyclotomicGalCRTEquiv_compat (by decide : Nat.Coprime 3 4) σ).2.1,
     (cyclotomicGalCRTEquiv_compat (by decide : Nat.Coprime 3 4) σ).2.2⟩,
    hne, rfl, hsq,
    bostConnesStructureWitness.P_idem 2,
    ⟨hbc.1.1, hbc.1.2⟩, hbc.2.1.1, hbc.2.2.2⟩

end Face1Acceptance

-- ============================================================================
-- Section 5: Face 2 Acceptance Checks (Drazin One-Parameter Modes & Splits)
-- ============================================================================

section Face2Acceptance

open InfoGeometry.Nuclear.ChiralDrazinBridge
open InfoGeometry.Nuclear.EmergentCollectiveMetricBridge
open InfoGeometry.PureMath.OperatorMobiusLoxodromic
open InfoGeometry.PureMath.BicomplexLoxodromicKreinBlock

private local instance : LieRing (Matrix (Fin 2) (Fin 2) ℂ) := LieRing.ofAssociativeRing
private local instance : LieAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := LieAlgebra.ofAssociativeAlgebra

private def polyDeriv : Derivation ℝ (Polynomial ℝ) (Polynomial ℝ) where
  toFun := Polynomial.derivative
  map_add' p q := Polynomial.derivative_add
  map_smul' c p := Polynomial.derivative_smul c p
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' p q := by
    change Polynomial.derivative (p * q) =
      p • Polynomial.derivative q + q • Polynomial.derivative p
    rw [Polynomial.derivative_mul, smul_eq_mul, smul_eq_mul]
    ring

theorem face2_drazin_four_modes_acceptance :
    (KreinLangerMode.parabolic ≠ KreinLangerMode.elliptic ∧
      KreinLangerMode.hyperbolic ≠ KreinLangerMode.loxodromic) ∧
    ((ellipticRot2D (Real.pi / 2)).det = 1 ∧
      (ellipticRot2D (Real.pi / 2))ᵀ * ellipticRot2D (Real.pi / 2) = 1 ∧
      ellipticU1Hom (Multiplicative.ofAdd (Real.pi / 2)) *
        ellipticU1Hom (Multiplicative.ofAdd (-(Real.pi / 2))) = 1) ∧
    (let s2 : ℝˣ := Units.mk0 2 (by norm_num);
      (hyperbolicDiag2D s2).det = 1 ∧
      (hyperbolicDiag2D s2)ᵀ * eta2 * hyperbolicDiag2D s2 = eta2 ∧
      (hyperbolicGmHom s2 : Matrix (Fin 2) (Fin 2) ℝ) = hyperbolicDiag2D s2) ∧
    (let s2 : ℝˣ := Units.mk0 2 (by norm_num);
      ((loxodromicModeHom 1 2 (Multiplicative.ofAdd (1 / 2 : ℝ)) : ℂˣ) : ℂ) =
        ((hyperbolicModeHom 1 (Multiplicative.ofAdd (1 / 2 : ℝ)) : ℝˣ) : ℝ) *
          ((ellipticModeHom 2 (Multiplicative.ofAdd (1 / 2 : ℝ)) : Circle) : ℂ) ∧
      (loxodromicM4 s2 (Real.pi / 2))ᵀ * eta4 * loxodromicM4 s2 (Real.pi / 2) = eta4 ∧
      loxodromicTraceIC2.det = 1 ∧
      loxodromicTraceIC2.trace = Complex.I) := by
  let s2 : ℝˣ := Units.mk0 2 (by norm_num)
  refine ⟨⟨by decide, by decide⟩,
    ⟨ellipticRot2D_det (Real.pi / 2), ellipticRot2D_orthog (Real.pi / 2), ?_⟩,
    ⟨hyperbolicDiag2D_det s2, hyperbolicDiag2D_preserves_eta2 s2, rfl⟩,
    ⟨loxodromic_eq_hyperbolic_mul_elliptic 1 2 (Multiplicative.ofAdd (1 / 2 : ℝ)),
      loxodromicM4_preserves_eta4 s2 (Real.pi / 2),
      loxodromicTraceIC2_det, loxodromicTraceIC2_trace⟩⟩
  rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]

theorem face2_core_radical_and_differential_acceptance
    (ω : LinearMap.BilinForm ℝ (Fin 8 → ℝ)) :
    (witnessECM.drazin.M = drazinCorePart witnessECM.drazin + witnessECM.drazin.N_rad ∧
      drazinCorePart witnessECM.drazin * witnessECM.drazin.N_rad = 0 ∧
      witnessECM.drazin.N_rad * drazinCorePart witnessECM.drazin = 0 ∧
      witnessECM.drazin.N_rad * witnessECM.drazin.N_rad = 0) ∧
    (((drazinParabolicFlow witnessECM.drazin (Multiplicative.ofAdd (3 : ℂ)) :
        Module.End ℂ (Fin 2 → ℂ)) witnessU = witnessU + (3 : ℂ) • witnessQ) ∧
      witnessECM.totalMetric 0 witnessU witnessU = 1) ∧
    ((∀ v ∈ LinearMap.range tacWitnessSystem.drazin.P_core,
        v ≠ 0 → tacWitnessSystem.M_tac v ≠ 0) ∧
      ((drazinParabolicFlow tacWitnessSystem.drazin (Multiplicative.ofAdd (2 : ℝ)) :
          Module.End ℝ (Fin 8 → ℝ)) * tacWitnessSystem.drazin.P_core =
        tacWitnessSystem.drazin.P_core)) ∧
    (Polynomial.C (5 : ℝ) ∈ diffConstSubring polyDeriv ∧
      MathArchetypes.GaloisDrazinPicardVessiot.logDeriv polyDeriv (1 : (Polynomial ℝ)ˣ) = 0 ∧
      ∀ (σ : Polynomial ℝ ≃ₐ[ℝ] Polynomial ℝ),
        (∀ a : Polynomial ℝ, polyDeriv (σ a) = σ (polyDeriv a)) →
        ∀ (Φ : (Polynomial ℝ)ˣ),
          σ (MathArchetypes.GaloisDrazinPicardVessiot.logDeriv polyDeriv Φ) =
            MathArchetypes.GaloisDrazinPicardVessiot.logDeriv polyDeriv Φ →
          polyDeriv (((Φ⁻¹ : (Polynomial ℝ)ˣ) : Polynomial ℝ) * σ (Φ : Polynomial ℝ)) = 0) := by
  have hsplit := drazin_core_radical_split witnessECM.drazin
  have hecm := witnessECM_core_radical_bridge 3
  have htac := tacWitness_core_radical_bridge 2 ω
  have hc5 : Polynomial.C (5 : ℝ) ∈ diffConstSubring polyDeriv := by
    rw [mem_diffConstSubring_iff]
    exact Polynomial.derivative_C
  have hlog1 : MathArchetypes.GaloisDrazinPicardVessiot.logDeriv polyDeriv (1 : (Polynomial ℝ)ˣ) = 0 := by
    change polyDeriv (1 : Polynomial ℝ) * ((1⁻¹ : (Polynomial ℝ)ˣ) : Polynomial ℝ) = 0
    rw [polyDeriv.map_one_eq_zero, zero_mul]
  exact ⟨hsplit, ⟨hecm.2.1, hecm.2.2⟩, ⟨htac.1, htac.2.2.1⟩,
    ⟨hc5, hlog1, fun σ hσ Φ hconn => differential_constant_ratio polyDeriv σ hσ Φ hconn⟩⟩

end Face2Acceptance

-- ============================================================================
-- Section 6: Face 3 Acceptance Checks (Majorana Polynomial, Newton–Girard, Quartic)
-- ============================================================================

section Face3Acceptance

open InfoGeometry.Algebra.MajoranaClockReencoding
open InfoGeometry.Algebra.MajoranaQuartic
open InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge
open InfoGeometry.Canonical.MajoranaStellarMultipoleBridge
open InfoGeometry.Quantum.MajoranaQuarticFour

private def majSamplePsi2 : Fin 3 → ℂ := ![1, 0, -1]

theorem face3_majorana_galois_acceptance
    (p : Polynomial ℚ) (e : p.rootSet p.SplittingField ≃ Fin 4) (σ : p.Gal)
    (r : Fin 4 → ℂ) :
    Polynomial.eval (1 : ℂ) (majoranaPolynomial 2 majSamplePsi2) = 0 ∧
    Function.Injective (majoranaGalEmbedPerm p 4 e) ∧
    (rootPowerSum 4 2 (r ∘ majoranaGalEmbedPerm p 4 e σ) = rootPowerSum 4 2 r ∧
      multipoleT (InfoGeometry.Canonical.MajoranaStellarMultipoleBridge.stereoS2 ∘
          (r ∘ majoranaGalEmbedPerm p 4 e σ)) legendreP4 =
        multipoleT (InfoGeometry.Canonical.MajoranaStellarMultipoleBridge.stereoS2 ∘ r)
          legendreP4) ∧
    (multipoleT (regularTetrahedronStars ∘ Equiv.swap (0 : Fin 4) 1) legendreP3 = 5 / 9 ∧
      multipoleT (regularOctahedronStars ∘ Equiv.swap (0 : Fin 6) 5) legendreP4 = 7 / 12) ∧
    permutedQuartet majoranaSystem (Equiv.swap (0 : Fin 4) 1) = -(quartet majoranaSystem) ∧
    permutedQuartet majoranaSystem (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3) =
      quartet majoranaSystem ∧
    (Matrix.charpoly (-(3 : ℂ) • permutedQuartet majoranaSystem
        (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3)) =
      (Polynomial.X - Polynomial.C (3 : ℂ)) ^ 2 *
        (Polynomial.X + Polynomial.C (3 : ℂ)) ^ 2) := by
  have heval1 : Polynomial.eval (1 : ℂ) (majoranaPolynomial 2 majSamplePsi2) = 0 := by
    rw [majoranaPolynomial_eval]
    simp [majoranaPoly, majSamplePsi2, Fin.sum_univ_three]
  have hswap01 : Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) = (-1 : ℤˣ) :=
    Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)
  have hquart_neg : permutedQuartet majoranaSystem (Equiv.swap (0 : Fin 4) 1) =
      -(quartet majoranaSystem) := by
    rw [permutedQuartet_eq_sign_smul, hswap01]
    simp
  have ha4 : Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3) = 1 := by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
    simp
  have hquart_pos : permutedQuartet majoranaSystem
      (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3) = quartet majoranaSystem :=
    permutedQuartet_a4_invariant majoranaSystem ha4
  have hmult := multipoleT_legendre_gal_invariant p 2 e r σ
  have hplat := platonic_multipoles_perm_invariant
    (Equiv.swap (0 : Fin 4) 1) (Equiv.swap (0 : Fin 6) 5)
  have hchar := (majoranaQuartic_hamiltonian_charpoly_perm (3 : ℂ)
    (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3) ha4).1
  exact ⟨heval1, majoranaGalEmbedPerm_injective p 4 e,
    ⟨powerSum_perm_invariant (majoranaGalEmbedPerm p 4 e σ) r 2, hmult.2.2.2⟩,
    ⟨hplat.2.1.2.2.1, hplat.2.2.2.2.2⟩,
    hquart_neg, hquart_pos, hchar⟩

end Face3Acceptance

-- ============================================================================
-- Section 7: Face 4 Acceptance Checks (Golay, F₄ Hexacode, Klein Cover, Odometer)
-- ============================================================================

section Face4Acceptance

open InfoGeometry.Algebraic.FrobeniusGolayPerfection
open InfoGeometry.PureMath.FiniteFieldCoveringGalois
open InfoGeometry.PureMath.ColimitLimitLatticeBridge
open KleinBrillouinBase
open KleinBottleOrbitQuotient

open Classical in
private def sampleHexWord : Fin 6 → F4 := hexacodeEncode hexOmega ![1, 0, 0]

private lemma sampleHexWord_ne_zero : sampleHexWord ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  change (1 : F4) = 0 at h0
  exact one_ne_zero h0

private def sampleOdometer : Pro2Odometer := fun k => if k = 0 then 1 else 0

open Classical in
theorem face4_frobenius_covering_acceptance :
    (orderOf (ZMod.unitOfCoprime (2 ^ 1) (by decide : Nat.Coprime (2 ^ 1) 23)) = 11 ∧
      golayPoly.natDegree = 11 ∧
      zmod23QROrbit.card = 11 ∧
      zmod23NQROrbit.card = 11) ∧
    (∃ x : F4, f4FrobeniusAut x ≠ x) ∧
    (sampleHexWord ∈ Hexacode ∧
      4 ≤ (Finset.univ.filter fun i : Fin 6 => sampleHexWord i ≠ 0).card ∧
      (fun i => FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F4
        (sampleHexWord (Equiv.swap (4 : Fin 6) 5 i))) ∈ Hexacode) ∧
    ((∀ g : Multiplicative (ZMod 2), g • (0 : BrillouinTorus) = 0 → g = 1) ∧
      kleinGlide (kleinGlide ((0 : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) = (0, 0) ∧
      kleinGlide ((0 : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))) ≠ (0, 0) ∧
      Function.Bijective (fun a : ZMod 2 =>
        (⟨a +ᵥ ((0 : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))), Quotient.sound ⟨a, rfl⟩⟩ :
          {q : Torus2 // kleinProj q = kleinProj ((0 : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))})) ∧
      torus2EquivBrillouinTorus (kleinGlide ((0 : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ)))) =
        torusGlide (torus2EquivBrillouinTorus ((0 : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))))) ∧
    (odometerSucc sampleOdometer 0 = 0 ∧
      odometerSucc sampleOdometer 1 = 1 ∧
      odometerSuccHomeo.symm (odometerSuccHomeo sampleOdometer) = sampleOdometer ∧
      pro2Trunc 4 (odometerSucc sampleOdometer) = odometerStep 4 (pro2Trunc 4 sampleOdometer)) := by
  let _ : Fintype F4 := Fintype.ofFinite F4
  have hcard : Fintype.card F4 = 4 := by
    rw [Fintype.card_eq_nat_card, f4_card]
  have hfrob : ∃ x : F4, f4FrobeniusAut x ≠ x := by
    obtain ⟨x, hx⟩ := f4_frobenius_nontrivial F4 hcard
    rw [f4_frobenius_algEquiv_eq_f4FrobeniusAut] at hx
    exact ⟨x, hx⟩
  have hhex_mem : sampleHexWord ∈ Hexacode := ⟨![1, 0, 0], rfl⟩
  have hhex_wt := hexacode_min_weight_four hhex_mem sampleHexWord_ne_zero
  have hhex_swap := hexacode_frobenius_swap_invariant hhex_mem
  have horb := zmod23_frobenius_three_orbits
  have hodo0 : odometerSucc sampleOdometer 0 = 0 := by
    dsimp [odometerSucc, sampleOdometer]
    decide
  have hodo1 : odometerSucc sampleOdometer 1 = 1 := by
    dsimp [odometerSucc, sampleOdometer]
    decide
  have hodot := (pro2Trunc_odometerSucc 4 sampleOdometer 0).1
  exact ⟨⟨orderOf_two_mod_23, golayPoly_natDegree, horb.2.1, horb.2.2.1⟩,
    hfrob,
    ⟨hhex_mem, hhex_wt, hhex_swap⟩,
    ⟨fun g hg => kleinCover_free_action g 0 hg,
      kleinGlide_involutive (0, 0),
      kleinGlide_fixedPointFree (0, 0),
      klein_fiber_bijective (0, 0),
      torus2EquivBrillouinTorus_glide (0, 0)⟩,
    ⟨hodo0, hodo1, odometerSuccHomeo.left_inv sampleOdometer, hodot⟩⟩

end Face4Acceptance

-- ============================================================================
-- Section 8: Explicit `#print axioms` Spot Checks
-- ============================================================================

-- Starting Kernel
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.unipotentGa_add
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.cyclotomicUnit_crt_injective
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.majorana_galois_power_sum_invariant

-- Face 1: Abelian / Cyclotomic Galois & Bost–Connes
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.cyclotomicGalEquivZMod
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.cyclotomicGal_restrict_compat
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.cyclotomicGalProjLimitEquivZHatUnits
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.zHatUnits_bostConnes_equivariance

-- Face 2: Drazin One-Parameter Modes & Core–Radical Split
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.drazinParabolicFlow
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.ellipticU1Hom
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.hyperbolicGmHom
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.loxodromicGroupHom
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.drazin_core_radical_split
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.drazinRadical_conjugationCompatibility
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.differential_constant_ratio
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.tacWitness_core_radical_bridge

-- Face 3: Classical Majorana Polynomial Galois & Invariants
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.majoranaPolynomial_eval
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.majoranaGalEmbedPerm_injective
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.newton_girard_recurrence
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.not_root_in_solvableByRad_of_gal_bijective
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.multipoleT_legendre_gal_invariant
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.permutedQuartet_eq_sign_smul

-- Face 4: Finite-Field Frobenius & Covering Galois
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.golay_cyclotomic23_factor_degree
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.zmod23_frobenius_three_orbits
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.f4_frobenius_nontrivial
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.hexacode_min_weight_four
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.hexacode_frobenius_swap_invariant
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.kleinCover_free_action
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.klein_fiber_bijective
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.pro2Trunc_odometerSucc

-- Trap T16 Witnesses
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.mat2_real_noncomm_t16
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.mat2_complex_noncomm_t16
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.mat2_zmod2_noncomm_t16
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.mat3_real_noncomm_t16
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.mat4_real_noncomm_t16
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.mat4_complex_noncomm_t16
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.mat8_real_noncomm_t16
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.pnatShiftOp_noncomm_t16
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.endV_noncomm_t16
#print axioms MathArchetypes.GaloisDrazinPicardVessiot.endBrillouin_noncomm_t16

-- Acceptance Theorems
#print axioms starting_kernel_acceptance
#print axioms face1_cyclotomic_bostConnes_acceptance
#print axioms face2_drazin_four_modes_acceptance
#print axioms face2_core_radical_and_differential_acceptance
#print axioms face3_majorana_galois_acceptance
#print axioms face4_frobenius_covering_acceptance

end GaloisDrazinPicardVessiotAcceptanceTests

end noncomputable section

/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.GaloisDrazinPicardVessiot
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Black-Box Acceptance Tests for `InfoGeometry.PureMath.GaloisDrazinPicardVessiot`

Verifies all four requirements (R1–R4) and the unified Galois–Drazin–Picard–Vessiot kernel:
1. Programmatic `Lean.collectAxioms` and safety audit over all 5 new modules:
   - `InfoGeometry.PureMath.GaloisCyclotomicCRTUnits`
   - `InfoGeometry.PureMath.PicardVessiotKreinDrazin`
   - `InfoGeometry.PureMath.MajoranaPolynomialGalois`
   - `InfoGeometry.PureMath.FiniteFieldCoveringGalois`
   - `InfoGeometry.PureMath.GaloisDrazinPicardVessiot`
   confirming zero `unsafe`/`partial` declarations and dependency strictly on
   `[propext, Classical.choice, Quot.sound]`.
2. R1 acceptance tests: CRT unit `MulEquiv` on `(ZMod 12)ˣ ≃* (ZMod 3)ˣ × (ZMod 4)ˣ`,
   `CyclotomicField 12 ℚ` CRT decomposition and abelianness, `ZHatUnits` ↔
   `ProfiniteCyclotomicGaloisLimit` ↔ `cyclotomicUnitLimit`, `zHatUnitsRatModIntAut` &
   `BostConnesGalois` phase compatibility, Ozaki-II `gb10Moduli15`, and Pontryagin dualities.
3. R2 acceptance tests: all 4 Krein–Langer Picard–Vessiot exponential homomorphisms
   (parabolic unipotent `𝔾_a`, elliptic `U(1)` with `2π`-periodicity, hyperbolic `𝔾_m`,
   loxodromic `𝔾_m × U(1)` preserving `eta4`), plus Drazin index-2 Jordan–Chevalley splitting on
   `mat4WitnessM` and `chiralRotMat6Real`.
4. R3 acceptance tests: Majorana polynomial `Gal(p_ψ) ↪ S_{2J}`, Newton–Girard identities, and
   concrete `J = 2` quartic `I₂`, `I₃`, `K₄` cross-differences, `V₄`-invariance, and Ferrari
   resolvent cubic.
5. R4 acceptance tests: Golay `X^23 - 1 = (X - 1) g₁ g₂` with irreducible 11-degree factors and
   11-element orbits, `Gal(𝔽₄/𝔽₂) ≃* ℤ/2ℤ` Hexacode weight ≥ 4 & sheet-swap symmetry, Klein bottle
   `Gal(T²/K²) ≃* ℤ/2ℤ` degree-2 cover, and Cantor pro-2 odometer `CantorBoundary ≃ₜ TwoAdicSequence`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisDrazinPicardVessiotTests

open scoped BigOperators Matrix Polynomial
open scoped InfoGeometry.PureMath.OzakiLimitDuality.DiscreteQuotientTopology
open CategoryTheory CategoryTheory.Limits

open InfoGeometry.Algebra.BostConnesGalois
open InfoGeometry.Arithmetic.ProfiniteCyclotomicUnitLimit
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge
open InfoGeometry.Canonical.OzakiIICRTExactness
open InfoGeometry.Canonical.UHFInductiveColimitBoundary
open InfoGeometry.Canonical.UHFInductiveColimitBoundaryInverseLimit
open InfoGeometry.Combinatorics.BinaryCyclicGolayPolynomial
open InfoGeometry.Combinatorics.BinaryGolayCyclotomicCosets
open InfoGeometry.Combinatorics.BinaryGolayFrobeniusQRBridge
open InfoGeometry.Combinatorics.BinaryGolayRootField
open InfoGeometry.Combinatorics.BinaryPCGolayBridge
open InfoGeometry.Nuclear.ChiralDrazin
open InfoGeometry.PureMath.BicomplexLoxodromicKreinBlock
open InfoGeometry.PureMath.ColimitLimitLatticeBridge
open InfoGeometry.PureMath.DrazinCoreCartanBridge
open InfoGeometry.PureMath.DyadicColimitProfiniteLimit
open InfoGeometry.PureMath.FilteredColimitProjectiveLimit
open InfoGeometry.PureMath.GolayLeechNarain
open InfoGeometry.PureMath.OzakiLimitDuality
open InfoGeometry.PureMath.StonePontryaginDuality

open InfoGeometry.PureMath.GaloisCyclotomicCRTUnits
open InfoGeometry.PureMath.PicardVessiotKreinDrazin
open InfoGeometry.PureMath.MajoranaPolynomialGalois
open InfoGeometry.PureMath.FiniteFieldCoveringGalois
open InfoGeometry.PureMath.GaloisDrazinPicardVessiot

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name :=
    #[ `InfoGeometry.PureMath.GaloisCyclotomicCRTUnits
     , `InfoGeometry.PureMath.PicardVessiotKreinDrazin
     , `InfoGeometry.PureMath.MajoranaPolynomialGalois
     , `InfoGeometry.PureMath.FiniteFieldCoveringGalois
     , `InfoGeometry.PureMath.GaloisDrazinPicardVessiot
     ]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Required module not imported: {target}"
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
    if (info.isUnsafe || info.isPartial) && !name.toString.endsWith "_unsafe_rec" then
      throwError "Unsafe or partial declaration in reviewed module: {name}"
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
    logInfo m!"GALOIS_AUDIT_MODULE_COUNT: {target}: {moduleCount}"
    if moduleCount == 0 then
      throwError "No declarations audited in module: {target}"
  if count == 0 then
    throwError "Zero declarations audited across the 5 Galois modules"
  logInfo m!"GALOIS_AUDIT_TOTAL_COUNT: {count}"
  logInfo m!"GALOIS_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: Trap T16 Non-Commutativity Witnesses for Test Carrier Rings
-- ============================================================================

section NonCommutativityWitnesses

theorem test_gdpv_mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  gdpv_mat2_real_noncomm

theorem test_gdpv_mat3_real_noncomm :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  gdpv_mat3_real_noncomm

theorem test_gdpv_mat4_real_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  gdpv_mat4_real_noncomm

theorem test_gdpv_mat6_real_noncomm :
    ∃ A B : Matrix (Fin 6) (Fin 6) ℝ, A * B ≠ B * A :=
  gdpv_mat6_real_noncomm

end NonCommutativityWitnesses

-- ============================================================================
-- Section 3: R1 Acceptance Tests (Cyclotomic Galois, CRT Units, Bost–Connes, Ozaki-II)
-- ============================================================================

section R1Acceptance

private def unit5Mod12 : (ZMod (3 * 4))ˣ where
  val := 5
  inv := 5
  val_inv := by decide
  inv_val := by decide

private def unit2Mod3 : (ZMod 3)ˣ where
  val := 2
  inv := 2
  val_inv := by decide
  inv_val := by decide

private def unit1Mod4 : (ZMod 4)ˣ := 1

theorem test_r1_crt_units_mod12_concrete :
    zmodUnitsChineseRemainder (by decide : Nat.Coprime 3 4) unit5Mod12 =
      (unit2Mod3, unit1Mod4) ∧
    ((zmodUnitsChineseRemainder (by decide : Nat.Coprime 3 4) unit5Mod12).1 : ZMod 3) =
      ZMod.castHom (dvd_mul_right 3 4) (ZMod 3) (unit5Mod12 : ZMod (3 * 4)) ∧
    ((zmodUnitsChineseRemainder (by decide : Nat.Coprime 3 4) unit5Mod12).2 : ZMod 4) =
      ZMod.castHom (dvd_mul_left 4 3) (ZMod 4) (unit5Mod12 : ZMod (3 * 4)) := by
  have h := zmod_units_chinese_remainder_apply (by decide : Nat.Coprime 3 4) unit5Mod12
  refine ⟨?_, h.1, h.2.1⟩
  ext1
  · exact Units.ext (by
      rw [h.1]
      change ZMod.castHom (dvd_mul_right 3 4) (ZMod 3) (5 : ZMod 12) = (2 : ZMod 3)
      decide)
  · exact Units.ext (by
      rw [h.2.1]
      change ZMod.castHom (dvd_mul_left 4 3) (ZMod 4) (5 : ZMod 12) = (1 : ZMod 4)
      decide)

theorem test_r1_cyclotomic12_galois_crt_and_profinite_limit
    (σ τ : Gal(CyclotomicField 12 ℚ / ℚ)) (i : DivisibilityIndex) :
    Nonempty (Gal(CyclotomicField (3 * 4) ℚ / ℚ) ≃*
        Gal(CyclotomicField 3 ℚ / ℚ) × Gal(CyclotomicField 4 ℚ / ℚ)) ∧
    σ * τ = τ * σ ∧
    profiniteCyclotomicGaloisEquivZHatUnits profiniteCyclotomicGaloisOne = 1 ∧
    (limit.π cyclotomicUnitDiagram (Opposite.op i))
      (zHatUnitsEquivCyclotomicUnitLimit (1 : ZHatUnits)) = ((1 : ZHatUnits).val i.value) ∧
    Function.Injective profiniteCarrierToZHatUnits := by
  have hcop : Nat.Coprime 3 4 := by decide
  refine ⟨⟨cyclotomicGalCRTMulEquiv hcop⟩, cyclotomic_gal_comm 12 σ τ, ?_, ?_,
    profinite_carrier_to_zhat_units_injective⟩
  · exact map_one profiniteCyclotomicGaloisEquivZHatUnits
  · exact zhat_units_equiv_cyclotomic_unit_limit_proj i 1

theorem test_r1_bost_connes_ozaki_and_pontryagin
    (u : ZHatUnits) (q : RatModInt) (z : ZHat)
    (v : (ZMod (∏ i : Fin gb10Moduli15.length, listModuli gb10Moduli15 i))ˣ)
    (i : Fin gb10Moduli15.length) :
    cyclotomicPhase (galoisAction (-1) (1 / 4 : ℚ)) = -Complex.I ∧
    (ratModIntZHatPairing (QuotientAddGroup.mk (1 / 4 : ℚ)) (ZHat.ofInt (-1)) : ℂ) =
      -Complex.I ∧
    ratModIntZHatPairing (zHatUnitsRatModIntAut u q) z =
      ratModIntZHatPairing q ((zHatUnitsEquivZHatUnits u : ZHat) * z) ∧
    gb10Moduli15UnitsCRTEquiv v i =
      ZMod.unitsMap (Finset.dvd_prod_of_mem (listModuli gb10Moduli15) (Finset.mem_univ i)) v ∧
    symmetricCenter gb10Moduli15.prod
      (garnerReconstruct gb10Moduli15 (gb10Moduli15.map fun m => (123456789 : ℤ) % (m : ℤ))) =
        123456789 ∧
    Nonempty (PontryaginDual (Multiplicative DyadicModInt) ≃ₜ PadicInt 2) ∧
    Nonempty (PontryaginDual (Multiplicative RatModInt) ≃ₜ ProfiniteIntegers) := by
  have hbc := (bost_connes_algebra_phase_galois_compat (-1) (1 / 4 : ℚ) 3).1
  have hphase : cyclotomicPhase (galoisAction (-1) (1 / 4 : ℚ)) = -Complex.I := by
    unfold cyclotomicPhase galoisAction
    have harg : (2 : ℂ) * Real.pi * Complex.I * (((((-1 : ℤ) : ℚ) * (1 / 4 : ℚ) : ℚ) : ℝ) : ℂ) =
        (-(Real.pi / 2) : ℝ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hpair : (ratModIntZHatPairing (QuotientAddGroup.mk (1 / 4 : ℚ)) (ZHat.ofInt (-1)) : ℂ) =
      -Complex.I := hbc.symm.trans hphase
  have hoz := bost_connes_galois_ozaki_pontryagin_bridge u ⟨12⟩ 1 q z (-1) (1 / 4 : ℚ)
    123456789 (by norm_num) v i
  exact ⟨hphase, hpair, hoz.1.1, hoz.2.1.1, hoz.2.1.2, hoz.2.2.1, hoz.2.2.2⟩

end R1Acceptance

-- ============================================================================
-- Section 4: R2 Acceptance Tests (Picard–Vessiot 4 Krein–Langer Modes & Drazin)
-- ============================================================================

section R2Acceptance

open scoped Matrix.Norms.Operator

theorem test_r2_parabolic_and_elliptic_modes (t θ : ℝ) :
    ((expHom parabolicNilp2 (Multiplicative.ofAdd t) :
        (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) =
      1 + t • parabolicNilp2 ∧
    ((expHom parabolicNilp2 (Multiplicative.ofAdd (2 : ℝ)) :
        (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) *
      ((expHom parabolicNilp2 (Multiplicative.ofAdd (3 : ℝ)) :
          (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) =
      1 + (5 : ℝ) • parabolicNilp2 ∧
    Matrix.det (NormedSpace.exp (t • parabolicNilp2)) = 1 ∧
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • parabolicNilp2))
      (parabolicNilp2 * NormedSpace.exp (t • parabolicNilp2)) t ∧
    NormedSpace.exp (θ • ellipticGen2) = ellipticRot2 θ ∧
    NormedSpace.exp ((Real.pi / 2) • ellipticGen2) = ellipticGen2 ∧
    (ellipticRot2 θ)ᵀ * ellipticRot2 θ = 1 ∧
    Matrix.det (ellipticRot2 θ) = 1 ∧
    NormedSpace.exp ((θ + 2 * Real.pi) • ellipticGen2) =
      NormedSpace.exp (θ • ellipticGen2) := by
  have hmul :
      ((expHom parabolicNilp2 (Multiplicative.ofAdd (2 : ℝ)) :
          (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) *
        ((expHom parabolicNilp2 (Multiplicative.ofAdd (3 : ℝ)) :
            (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) =
        1 + (5 : ℝ) • parabolicNilp2 := by
    rw [exp_hom_apply, exp_hom_apply, ← parabolic_unipotent_add_hom 2 3,
      show (2 : ℝ) + 3 = 5 by norm_num, parabolic_unipotent_exp_eq]
  have hell : NormedSpace.exp (θ • ellipticGen2) = ellipticRot2 θ := by
    rw [elliptic_exp_eq, ← elliptic_rot2_eq_cos_sin]
  have hpi2 : NormedSpace.exp ((Real.pi / 2) • ellipticGen2) = ellipticGen2 := by
    rw [elliptic_exp_eq, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add]
  have horth := elliptic_rot2_orthogonal_det θ
  exact ⟨(exp_hom_apply parabolicNilp2 t).trans (parabolic_unipotent_exp_eq t), hmul,
    parabolic_unipotent_det t, picard_vessiot_exp_has_deriv_at parabolicNilp2 t,
    hell, hpi2, horth.1, horth.2, elliptic_exp_periodic θ⟩

theorem test_r2_hyperbolic_and_loxodromic_krein_modes (γ ω t : ℝ) :
    NormedSpace.exp (γ • hyperbolicGen2) = Matrix.diagonal ![Real.exp γ, Real.exp (-γ)] ∧
    NormedSpace.exp (γ • hyperbolicGen2) =
      Real.cosh γ • 1 + Real.sinh γ • hyperbolicGen2 ∧
    Matrix.det (NormedSpace.exp (γ • hyperbolicGen2)) = 1 ∧
    NormedSpace.exp (t • aLox γ ω) =
      NormedSpace.exp ((t * γ) • jPara) * NormedSpace.exp ((t * ω) • iOsc) ∧
    NormedSpace.exp (t • aLox γ ω) =
      (Real.cosh (t * γ) • (1 : M4) + Real.sinh (t * γ) • jPara) *
        (Real.cos (t * ω) • (1 : M4) + Real.sin (t * ω) • iOsc) ∧
    (NormedSpace.exp (t • aLox γ ω))ᵀ * eta4 * NormedSpace.exp (t • aLox γ ω) = eta4 ∧
    (![(1 : ℝ), 0, 1, 0] ⬝ᵥ (eta4 *ᵥ ![(1 : ℝ), 0, 1, 0]) = 2 ∧
      ![(1 : ℝ), 0, -1, 0] ⬝ᵥ (eta4 *ᵥ ![(1 : ℝ), 0, -1, 0]) = -2) := by
  have hindef1 : ![(1 : ℝ), 0, 1, 0] ⬝ᵥ (eta4 *ᵥ ![(1 : ℝ), 0, 1, 0]) = 2 := by
    norm_num [eta4, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  have hindef2 : ![(1 : ℝ), 0, -1, 0] ⬝ᵥ (eta4 *ᵥ ![(1 : ℝ), 0, -1, 0]) = -2 := by
    norm_num [eta4, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  exact ⟨hyperbolic_exp_eq_diagonal γ, hyperbolic_exp_eq_cosh_sinh γ, hyperbolic_exp_det γ,
    loxodromic_exp_factorization γ ω t, loxodromic_exp_closed_form γ ω t,
    loxodromic_exp_preserves_krein γ ω t, ⟨hindef1, hindef2⟩⟩

theorem test_r2_drazin_index2_splitting_witnesses (t : ℝ) :
    (IsDrazinInverse mat4WitnessM mat4WitnessMD 2 ∧
      ¬ IsDrazinInverse mat4WitnessM mat4WitnessMD 1) ∧
    mat4WitnessM =
      drazinCorePart mat4WitnessM mat4WitnessMD +
        drazinRadPart mat4WitnessM mat4WitnessMD ∧
    drazinCorePart mat4WitnessM mat4WitnessMD * drazinRadPart mat4WitnessM mat4WitnessMD = 0 ∧
    drazinRadPart mat4WitnessM mat4WitnessMD ^ 2 = 0 ∧
    NormedSpace.exp (t • mat4WitnessM) =
      NormedSpace.exp (t • drazinCorePart mat4WitnessM mat4WitnessMD) *
        (1 + t • drazinRadPart mat4WitnessM mat4WitnessMD) ∧
    NormedSpace.exp (t • chiralRotMat6Real) = 1 + t • chiralRotMat6Real := by
  have hsplit := drazin_jordan_chevalley_split mat4_witness_is_drazin
  have hexp := mat4_witness_drazin_exp_splitting t
  have hchiral := chiral_rot_mat6_real_drazin_exp t
  exact ⟨⟨mat4_witness_is_drazin, mat4_witness_not_index_one.2⟩, hsplit.1, hsplit.2.2.1, hexp.2,
    hexp.1, hchiral.2.2.2⟩

end R2Acceptance

-- ============================================================================
-- Section 5: R3 Acceptance Tests (Majorana Polynomial Galois, Newton–Girard, J = 2)
-- ============================================================================

section R3Acceptance

private def quarticRoots1234 : Fin 4 → ℝ := ![1, 2, 3, 4]

theorem test_r3_majorana_galois_perm_and_newton_girard
    {K E : Type*} [Field K] [Field E] [Algebra K E]
    (p : K[X]) [Fact ((p.map (algebraMap K E)).Splits)]
    (J k : ℕ) (r : Fin (2 * J) ↪ E) (hr : Set.range r = (p.rootSet E : Set E))
    (ϕ : Gal(E/K)) :
    Function.Injective (majoranaGalToFinPerm p E J r hr) ∧
    (∀ i : Fin (2 * J),
      r (majoranaGalToFinPerm p E J r hr (Polynomial.Gal.restrict p E ϕ) i) = ϕ (r i)) ∧
    ϕ (majoranaElemSymm (2 * J) k r) = majoranaElemSymm (2 * J) k r ∧
    ϕ (majoranaPowerSum (2 * J) k r) = majoranaPowerSum (2 * J) k r ∧
    (k : E) * majoranaElemSymm (2 * J) k r =
      (-1 : E) ^ (k + 1) *
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
          (-1 : E) ^ a.1 * majoranaElemSymm (2 * J) a.1 r * majoranaPowerSum (2 * J) a.2 r := by
  have hfix := majorana_gal_restrict_fixes_esymm_and_psum p J k r hr ϕ
  exact ⟨majorana_gal_to_fin_perm_injective p E J r hr,
    majorana_gal_to_fin_perm_restrict_equivariant p E J r hr ϕ,
    hfix.1, hfix.2, majorana_newton_girard_recurrence (2 * J) k r⟩

theorem test_r3_quartic_j2_concrete_invariants :
    majoranaPowerSum 4 1 quarticRoots1234 = 10 ∧
    majoranaPowerSum 4 2 quarticRoots1234 = 30 ∧
    majoranaPowerSum 4 3 quarticRoots1234 = 100 ∧
    majoranaPowerSum 4 4 quarticRoots1234 = 354 ∧
    majoranaElemSymm 4 1 quarticRoots1234 = 10 ∧
    majoranaElemSymm 4 2 quarticRoots1234 = 35 ∧
    majoranaElemSymm 4 3 quarticRoots1234 = 50 ∧
    majoranaElemSymm 4 4 quarticRoots1234 = 24 ∧
    quarticCrossA quarticRoots1234 = 1 ∧
    quarticCrossB quarticRoots1234 = 4 ∧
    quarticCrossC quarticRoots1234 = 3 ∧
    quarticRootI2 quarticRoots1234 = 13 ∧
    quarticCatalecticantI3 (1 : ℝ) 0 1 0 1 = 0 ∧
    quarticCrossA (quarticRoots1234 ∘ kleinPerm0123) = quarticCrossA quarticRoots1234 ∧
    (Polynomial.X - Polynomial.C (quarticMatchPairA quarticRoots1234)) *
      (Polynomial.X - Polynomial.C (quarticMatchPairB quarticRoots1234)) *
      (Polynomial.X - Polynomial.C (quarticMatchPairC quarticRoots1234)) =
        Polynomial.X ^ 3 - Polynomial.C (35 : ℝ) * Polynomial.X ^ 2 +
          Polynomial.C (404 : ℝ) * Polynomial.X - Polynomial.C (1540 : ℝ) := by
  have hp1 : majoranaPowerSum 4 1 quarticRoots1234 = 10 := by
    unfold majoranaPowerSum; rw [Fin.sum_univ_four]; norm_num [quarticRoots1234]
  have hp2 : majoranaPowerSum 4 2 quarticRoots1234 = 30 := by
    unfold majoranaPowerSum; rw [Fin.sum_univ_four]; norm_num [quarticRoots1234]
  have hp3 : majoranaPowerSum 4 3 quarticRoots1234 = 100 := by
    unfold majoranaPowerSum; rw [Fin.sum_univ_four]; norm_num [quarticRoots1234]
  have hp4 : majoranaPowerSum 4 4 quarticRoots1234 = 354 := by
    unfold majoranaPowerSum; rw [Fin.sum_univ_four]; norm_num [quarticRoots1234]
  have he1 : majoranaElemSymm 4 1 quarticRoots1234 = 10 := by
    rw [majorana_elem_symm_one, Fin.sum_univ_four]; norm_num [quarticRoots1234]
  have he2 : majoranaElemSymm 4 2 quarticRoots1234 = 35 := by
    rw [majorana_elem_symm_eq_multiset_esymm, Finset.esymm_map_val quarticRoots1234 Finset.univ 2]
    have hcards : (Finset.univ : Finset (Fin 4)).powersetCard 2 =
        {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
    rw [hcards, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [quarticRoots1234]
  have he3 : majoranaElemSymm 4 3 quarticRoots1234 = 50 := by
    rw [majorana_elem_symm_eq_multiset_esymm, Finset.esymm_map_val quarticRoots1234 Finset.univ 3]
    have hcards : (Finset.univ : Finset (Fin 4)).powersetCard 3 =
        {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by decide
    rw [hcards, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [quarticRoots1234]
  have he4 : majoranaElemSymm 4 4 quarticRoots1234 = 24 := by
    rw [majorana_elem_symm_eq_multiset_esymm, Finset.esymm_map_val quarticRoots1234 Finset.univ 4]
    have hcards : (Finset.univ : Finset (Fin 4)).powersetCard 4 = {{0, 1, 2, 3}} := by decide
    rw [hcards, Finset.sum_singleton]
    norm_num [quarticRoots1234]
  have hca : quarticCrossA quarticRoots1234 = 1 := by
    unfold quarticCrossA; norm_num [quarticRoots1234]
  have hcb : quarticCrossB quarticRoots1234 = 4 := by
    unfold quarticCrossB; norm_num [quarticRoots1234]
  have hcc : quarticCrossC quarticRoots1234 = 3 := by
    unfold quarticCrossC; norm_num [quarticRoots1234]
  have hi2 : quarticRootI2 quarticRoots1234 = 13 := by
    unfold quarticRootI2; rw [he1, he2, he3, he4]; norm_num
  have hi3 : quarticCatalecticantI3 (1 : ℝ) 0 1 0 1 = 0 := by
    rw [quartic_catalecticant_i3_formula]; norm_num
  have hv4 : quarticCrossA (quarticRoots1234 ∘ kleinPerm0123) = quarticCrossA quarticRoots1234 :=
    (quartic_cross_v4_invariant quarticRoots1234 (Or.inr (Or.inl rfl))).1.1
  have hferrari :
      (Polynomial.X - Polynomial.C (quarticMatchPairA quarticRoots1234)) *
        (Polynomial.X - Polynomial.C (quarticMatchPairB quarticRoots1234)) *
        (Polynomial.X - Polynomial.C (quarticMatchPairC quarticRoots1234)) =
          Polynomial.X ^ 3 - Polynomial.C (35 : ℝ) * Polynomial.X ^ 2 +
            Polynomial.C (404 : ℝ) * Polynomial.X - Polynomial.C (1540 : ℝ) := by
    rw [quartic_ferrari_resolvent_cubic, he1, he2, he3, he4]
    norm_num
  exact ⟨hp1, hp2, hp3, hp4, he1, he2, he3, he4, hca, hcb, hcc, hi2, hi3, hv4, hferrari⟩

end R3Acceptance

-- ============================================================================
-- Section 6: R4 Acceptance Tests (Golay, F4/Hexacode, Klein Cover, Cantor Pro-2)
-- ============================================================================

section R4Acceptance

private noncomputable def hexMsgWitness : Fin 3 → F4 := ![1, hexOmega, 0]

private lemma hex_msg_witness_ne_zero : hexMsgWitness ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num [hexMsgWitness] at h0

private def cantorZeroSeq : CantorBoundary := fun _ => false

theorem test_r4_golay_and_f4_hexacode :
    ((Polynomial.X ^ 23 - 1 : Polynomial (ZMod 2)) =
      (Polynomial.X - 1) * generator * checkPolynomial) ∧
    Irreducible generator ∧
    Irreducible checkPolynomial ∧
    orderOf golayFrobeniusAut = 11 ∧
    quadraticResidueCoset.card = 11 ∧
    nonResidueCoset.card = 11 ∧
    Nat.card (F4 ≃ₐ[ZMod 2] F4) = 2 ∧
    f4FrobeniusAut ≠ 1 ∧
    4 ≤ hexacodeWeight (hexacodeEncode hexOmega hexMsgWitness) ∧
    16 ≤ hammingWeight24 (embed6to24 (hexSupportWord6 (hexacodeEncode hexOmega hexMsgWitness))) ∧
    ((fun i => f4FrobeniusAut (hexacodeEncode hexOmega hexMsgWitness i)) =
      (hexacodeEncode hexOmega (fun j => f4FrobeniusAut (hexMsgWitness j))) ∘ Equiv.swap 4 5) ∧
    (∑ i : Fin 6, hexacodeEncode hexOmega hexMsgWitness i *
      f4FrobeniusAut (hexacodeEncode hexOmega hexMsgWitness i) = 0) := by
  have hgol := golay_two_eleven_orbits_and_code
  have hirr := golay_generator_and_check_irreducible
  have hmogs := hexacode_mog_lift_doubly_even hexOmega hex_omega_minimal_poly hexMsgWitness
  have hsym := hexacode_frobenius_sheet_symmetry hexOmega hex_omega_minimal_poly hexMsgWitness
  have hself := hexacode_hermitian_self_orthogonal hexOmega hex_omega_minimal_poly
    hexMsgWitness hexMsgWitness
  exact ⟨x23_sub_one_factorization_f2, hirr.1, hirr.2, golay_frobenius_order,
    hgol.1.1, hgol.1.2.1, gal_f4_over_f2_card, f4_frobenius_ne_one,
    hexacode_min_weight_four hexOmega hex_omega_minimal_poly hex_msg_witness_ne_zero,
    hmogs.2.2 hex_msg_witness_ne_zero, hsym.2.2, hself⟩

theorem test_r4_klein_cover_and_cantor_pro2_odometer
    (q : KleinBottleOrbitQuotient.KleinBrillouinQuotient)
    (k : KleinBrillouinBase.BrillouinTorus) :
    Nonempty (KleinCoverDeckAut ≃* Multiplicative (ZMod 2)) ∧
    Nat.card KleinCoverDeckAut = 2 ∧
    torusGlideDeck.toHomeomorph k ≠ k ∧
    Nat.card {x : KleinBrillouinBase.BrillouinTorus //
      KleinBottleOrbitQuotient.quotientMap x = q} = 2 ∧
    Nonempty (CantorBoundary ≃ₜ TwoAdicSequence) ∧
    Nonempty (CantorBoundary ≃ₜ PadicInt 2) ∧
    cantorCarryOdometer cantorZeroSeq 0 = true ∧
    cantorCarryOdometer cantorZeroSeq 1 = false ∧
    cantorCarryOdometer (cantorCarryOdometer cantorZeroSeq) 0 = false ∧
    cantorCarryOdometer (cantorCarryOdometer cantorZeroSeq) 1 = true ∧
    cantorToTwoAdicSequence (cantorCarryOdometer (cantorCarryOdometer cantorZeroSeq)) =
      odometerStepTwoAdic (odometerStepTwoAdic (cantorToTwoAdicSequence cantorZeroSeq)) := by
  have hstep1_0 : cantorCarryOdometer cantorZeroSeq 0 = true := by decide
  have hstep1_1 : cantorCarryOdometer cantorZeroSeq 1 = false := by decide
  have hstep2_0 : cantorCarryOdometer (cantorCarryOdometer cantorZeroSeq) 0 = false := by decide
  have hstep2_1 : cantorCarryOdometer (cantorCarryOdometer cantorZeroSeq) 1 = true := by decide
  have hodo :
      cantorToTwoAdicSequence (cantorCarryOdometer (cantorCarryOdometer cantorZeroSeq)) =
        odometerStepTwoAdic (odometerStepTwoAdic (cantorToTwoAdicSequence cantorZeroSeq)) := by
    rw [cantor_odometer_intertwines_two_adic, cantor_odometer_intertwines_two_adic]
  exact ⟨⟨galTorusKleinEquivZMod2⟩, klein_deck_card,
    klein_deck_free_action torusGlideDeck torus_glide_deck_ne_one k,
    klein_cover_fiber_card q, ⟨cantorBoundaryHomeoTwoAdicSequence⟩,
    ⟨cantorBoundaryHomeoPadic2⟩, hstep1_0, hstep1_1, hstep2_0, hstep2_1, hodo⟩

end R4Acceptance

-- ============================================================================
-- Section 7: Unified Kernel `GaloisDrazinPicardVessiot` Acceptance Tests
-- ============================================================================

section UnifiedKernelAcceptance

open scoped Matrix.Norms.Operator

theorem test_unified_kernel_and_cross_bridges (t : ℝ)
    {K E : Type*} [Field K] [Field E] [Algebra K E]
    (p : K[X]) [Fact ((p.map (algebraMap K E)).Splits)]
    (J k : ℕ) (rMaj : Fin (2 * J) ↪ E) (hrMaj : Set.range rMaj = (p.rootSet E : Set E))
    (ϕ : Gal(E/K)) :
    (cyclotomicPhase (galoisAction (-1) (1 / 4 : ℚ)) =
        (ratModIntZHatPairing (QuotientAddGroup.mk (1 / 4 : ℚ)) (ZHat.ofInt (-1)) : ℂ)) ∧
    (Matrix.trace (mat4WitnessM ^ 3) = majoranaPowerSum 4 3 ![(1 : ℝ), 1, 0, 0] ∧
      quarticRootI2 ![(1 : ℝ), 1, 0, 0] = 1) ∧
    ((fun i => f4FrobeniusAut (hexacodeEncode hexOmega hexMsgWitness i)) =
      (hexacodeEncode hexOmega (fun j => f4FrobeniusAut (hexMsgWitness j))) ∘ Equiv.swap 4 5) ∧
    (Nonempty (Gal(CyclotomicField (3 * 4) ℚ / ℚ) ≃*
        Gal(CyclotomicField 3 ℚ / ℚ) × Gal(CyclotomicField 4 ℚ / ℚ)) ∧
      NormedSpace.exp (t • mat4WitnessM) =
        NormedSpace.exp (t • drazinCorePart mat4WitnessM mat4WitnessMD) *
          (1 + t • drazinRadPart mat4WitnessM mat4WitnessMD) ∧
      Function.Injective (majoranaGalToFinPerm p E J rMaj hrMaj) ∧
      Nonempty (CantorBoundary ≃ₜ TwoAdicSequence)) := by
  have hA := cyclotomic_phase_picard_vessiot_elliptic_bridge (-1) (1 / 4 : ℚ)
  have hB := majorana_picard_vessiot_drazin_splitting_bridge 3 (by decide) t kleinPerm0123
  have hD := z2_galois_involution_and_pro2_odometer_bridge cantorZeroSeq hexMsgWitness
  have hU := galois_drazin_picard_vessiot_unification
    (by decide : Nat.Coprime 3 4) 1 0 0 (-1) (1 / 4 : ℚ) 123456789 (by norm_num)
    mat4WitnessM mat4WitnessMD mat4_witness_is_drazin t t t t p J k rMaj hrMaj ϕ
    quarticRoots1234 hexMsgWitness cantorZeroSeq
  rcases hU with ⟨hI, hII, hIII, hIV⟩
  rcases hI with ⟨hCycCRT, -⟩
  rcases hII with ⟨-, -, -, -, -, -, -, -, -, -, -, -, hDrazinExp⟩
  rcases hIII with ⟨hMajInj, -⟩
  rcases hIV with ⟨-, -, -, -, -, -, -, -, -, hCantor, -⟩
  exact ⟨hA.2.2.2.2, ⟨hB.2.2.1, hB.2.2.2.2.1⟩, hD.2.2.2.1,
    ⟨hCycCRT, hDrazinExp, hMajInj, hCantor⟩⟩

end UnifiedKernelAcceptance

-- ============================================================================
-- Section 8: `#print axioms` Spot Checks Across All 5 Modules & Acceptance Tests
-- ============================================================================

#print axioms InfoGeometry.PureMath.GaloisCyclotomicCRTUnits.zmod_units_chinese_remainder_apply
#print axioms InfoGeometry.PureMath.GaloisCyclotomicCRTUnits.cyclotomic_gal_crt_restrict_compat
#print axioms InfoGeometry.PureMath.GaloisCyclotomicCRTUnits.profiniteCyclotomicGaloisEquivZHatUnits
#print axioms InfoGeometry.PureMath.GaloisCyclotomicCRTUnits.bost_connes_galois_ozaki_pontryagin_bridge
#print axioms InfoGeometry.PureMath.PicardVessiotKreinDrazin.parabolic_unipotent_exp_eq
#print axioms InfoGeometry.PureMath.PicardVessiotKreinDrazin.elliptic_exp_eq
#print axioms InfoGeometry.PureMath.PicardVessiotKreinDrazin.hyperbolic_exp_eq_diagonal
#print axioms InfoGeometry.PureMath.PicardVessiotKreinDrazin.loxodromic_exp_preserves_krein
#print axioms InfoGeometry.PureMath.PicardVessiotKreinDrazin.drazin_picard_vessiot_exp_splitting
#print axioms InfoGeometry.PureMath.MajoranaPolynomialGalois.majorana_gal_to_fin_perm_injective
#print axioms InfoGeometry.PureMath.MajoranaPolynomialGalois.majorana_newton_girard_recurrence
#print axioms InfoGeometry.PureMath.MajoranaPolynomialGalois.quartic_root_i2_newton_girard_and_cross_identities
#print axioms InfoGeometry.PureMath.MajoranaPolynomialGalois.quartic_ferrari_resolvent_cubic
#print axioms InfoGeometry.PureMath.FiniteFieldCoveringGalois.golay_generator_and_check_irreducible
#print axioms InfoGeometry.PureMath.FiniteFieldCoveringGalois.hexacode_frobenius_sheet_symmetry
#print axioms InfoGeometry.PureMath.FiniteFieldCoveringGalois.galTorusKleinEquivZMod2
#print axioms InfoGeometry.PureMath.FiniteFieldCoveringGalois.cantor_odometer_intertwines_two_adic
#print axioms InfoGeometry.PureMath.GaloisDrazinPicardVessiot.galois_drazin_picard_vessiot_unification
#print axioms GaloisDrazinPicardVessiotTests.test_r1_crt_units_mod12_concrete
#print axioms GaloisDrazinPicardVessiotTests.test_r1_cyclotomic12_galois_crt_and_profinite_limit
#print axioms GaloisDrazinPicardVessiotTests.test_r1_bost_connes_ozaki_and_pontryagin
#print axioms GaloisDrazinPicardVessiotTests.test_r2_parabolic_and_elliptic_modes
#print axioms GaloisDrazinPicardVessiotTests.test_r2_hyperbolic_and_loxodromic_krein_modes
#print axioms GaloisDrazinPicardVessiotTests.test_r2_drazin_index2_splitting_witnesses
#print axioms GaloisDrazinPicardVessiotTests.test_r3_majorana_galois_perm_and_newton_girard
#print axioms GaloisDrazinPicardVessiotTests.test_r3_quartic_j2_concrete_invariants
#print axioms GaloisDrazinPicardVessiotTests.test_r4_golay_and_f4_hexacode
#print axioms GaloisDrazinPicardVessiotTests.test_r4_klein_cover_and_cantor_pro2_odometer
#print axioms GaloisDrazinPicardVessiotTests.test_unified_kernel_and_cross_bridges

end GaloisDrazinPicardVessiotTests

end

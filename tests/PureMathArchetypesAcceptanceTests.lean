/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.All
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Acceptance Tests for `InfoGeometry.PureMath` (Archetypes 1–8 and Bridges 1–7)

Standalone acceptance test suite verifying:
1. Programmatic `Lean.collectAxioms` and safety audit across all 11 modules of `InfoGeometry.PureMath`
   (every declaration depends solely on `[propext, Classical.choice, Quot.sound]`, zero `unsafe`/`partial`).
2. Concrete non-vacuous witness instantiations across all 8 archetypes and all 7 cross-archetype
   unification bridges (`[1] ↔ [2] ↔ [3] ↔ [4] ↔ [5] ↔ [6] ↔ [7] ↔ [8]`).
3. `#print axioms` spot checks for key archetype theorems and all 7 bridge theorems.
-/

set_option autoImplicit false

noncomputable section

namespace PureMathArchetypesAcceptanceTests

open scoped BigOperators Matrix RealInnerProductSpace Matrix.Norms.L2Operator
open InfoGeometry.PureMath

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name :=
    #[ `InfoGeometry.PureMath.TripotentCliffordKrein
     , `InfoGeometry.PureMath.SymmetricConeCayleyLegendre
     , `InfoGeometry.PureMath.SelfConcordantConeContraction
     , `InfoGeometry.PureMath.SingularSymplecticDrazin
     , `InfoGeometry.PureMath.SymplecticCocycleDoubleBracket
     , `InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice
     , `InfoGeometry.PureMath.ExactModularNoncommIdentities
     , `InfoGeometry.PureMath.BinaryFormsMomentMaps
     , `InfoGeometry.PureMath.PolygonModuliPentagon
     , `InfoGeometry.PureMath.ConfluentKZGaudinPotential
     , `InfoGeometry.PureMath.ArchetypeUnificationBridges
     ]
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
    throwError "Zero declarations audited in InfoGeometry.PureMath"
  logInfo m!"PUREMATH_AUDIT_COUNT: {count}"
  logInfo m!"PUREMATH_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: T16 Non-Commutativity Witnesses for Test Carrier Rings
-- ============================================================================

section NoncommWitnesses

theorem test_mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ArchetypeUnificationBridges.bridge_mat2_real_noncomm

theorem test_mat2_complex_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  ArchetypeUnificationBridges.bridge_mat2_complex_noncomm

theorem test_mat3_real_noncomm :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  PolygonModuliPentagon.mat3_real_not_commute

theorem test_mat2_int_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A :=
  ArchetypeUnificationBridges.bridge_mat2_int_noncomm

theorem test_mat8_complex_noncomm :
    ∃ A B : Matrix (Fin 8) (Fin 8) ℂ, A * B ≠ B * A :=
  ArchetypeUnificationBridges.bridge_mat8_complex_noncomm

end NoncommWitnesses

-- ============================================================================
-- Section 3: Archetype 1 & Bridge 1 (`[1] ↔ [2]`) Acceptance Tests
-- ============================================================================

section Bridge1Acceptance

open TripotentCliffordKrein
open ArchetypeUnificationBridges

private def testTripMat3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 1; 0, 0, 0; 0, 0, -1]

private def testInvMat2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, -1]

theorem test_archetype1_tripotent_witness :
    testTripMat3 * testTripMat3 * testTripMat3 = testTripMat3 ∧
    adProjP1 testInvMat2 !![(1 : ℝ), 1; 0, -1] = 0 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [testTripMat3, Matrix.mul_apply, Fin.sum_univ_three]
  · have hW : testInvMat2 * testInvMat2 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [testInvMat2, Matrix.mul_apply]
    obtain ⟨hgrades, _⟩ := involution_peirce_null_split_bridge testInvMat2 hW
    exact (hgrades !![(1 : ℝ), 1; 0, -1]).1

theorem test_bridge1_complex_cayley_witness :
    let Z : ℂ := 0 + Complex.I * 0
    let W : ℂ := (Z - Complex.I) * (-Complex.I)
    let B : ℂ := (-1 : ℝ) • (Complex.I * Z)
    let V' : ℂ := Complex.I * (-Complex.I)
    let S : ℂ := (1 - B) * V'
    (1 + B) * V' = 1 ∧ S = -W ∧ kreinAdjoint (1 : ℂ) S * S = 1 ∧ star W * W = 1 := by
  have h := tripotent_unified_cayley_bridge (A := ℂ) Complex.I 0 0 (-Complex.I) (-1)
    (by norm_num)
    (by simp)
    (by simp)
    (fun a => mul_comm Complex.I a)
    (by simp)
    (by simp)
    (by ring_nf; simp)
    (by ring_nf; simp)
  obtain ⟨h1B, _, hSW, _, _, _, hβ0⟩ := h
  obtain ⟨_, hunit, hWW⟩ := hβ0 rfl
  exact ⟨h1B, hSW, hunit, hWW⟩

theorem test_bridge1_involution_null_split_witness :
    ∀ X : Matrix (Fin 2) (Fin 2) ℝ,
      adProjP1 testInvMat2 X = 0 ∧
      adProjM1 testInvMat2 X = 0 ∧
      X + (1 / 2 : ℝ) • testInvMat2 =
        (X + (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
            InfoGeometry.Tripotent5FrameDynamics.peircePlus testInvMat2 +
          (X - (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
            InfoGeometry.Tripotent5FrameDynamics.peirceMinus testInvMat2 := by
  intro X
  have hW : testInvMat2 * testInvMat2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [testInvMat2, Matrix.mul_apply]
  obtain ⟨hgrades, _, hsplit, _⟩ := involution_peirce_null_split_bridge testInvMat2 hW
  refine ⟨(hgrades X).1, (hgrades X).2.1, ?_⟩
  have hs := hsplit X ((1 / 2 : ℝ) • 1)
  simpa [Algebra.smul_mul_assoc] using hs

end Bridge1Acceptance

-- ============================================================================
-- Section 4: Archetypes 2 & 3 & Bridge 2 (`[2] ↔ [3]`) Acceptance Tests
-- ============================================================================

section Bridge2Acceptance

open SymmetricConeCayleyLegendre
open SelfConcordantConeContraction
open InfoGeometry.Jordan
open InfoGeometry.Architecture.MatrixSymmetricCone
open InfoGeometry.Erlangen.BirkhoffHilbertConeMetric
open InfoGeometry.Projective.GeneralHilbertConeMetric
open InfoGeometry.Analysis.SelfConcordant
open InfoGeometry.Erlangen.ThompsonSymmetricConeMetric
open ArchetypeUnificationBridges

private def idSPD2 : SPD 2 where
  mat := 1
  symm := Matrix.isSymm_one
  pos := Matrix.PosDef.one

private def pertMat2 : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private lemma pert_mat2_ne_zero : pertMat2 ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [pertMat2] at h00

private lemma pert_mat2_isSymm : pertMat2.IsSymm :=
  Matrix.isSymm_one.smul (1 / 4 : ℝ)

private lemma pert_mat2_dikin_le :
    ‖normalizedSymmMat idSPD2.mat pertMat2‖ ≤ (1 / 2 : ℝ) := by
  have hnorm1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := by
    have hdiag : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ => 1) := rfl
    rw [hdiag, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ => by norm_num)
  have hconj : normalizedSymmMat idSPD2.mat pertMat2 = pertMat2 := by
    dsimp [normalizedSymmMat, pertMat2, idSPD2]
    rw [Matrix.mul_smul, Matrix.smul_mul, invSqrtMat_conjugate_self Matrix.PosDef.one]
  rw [hconj]
  dsimp [pertMat2]
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  calc (1 / 4 : ℝ) * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ (1 / 4 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hnorm1 (by norm_num)
    _ ≤ (1 / 2 : ℝ) := by norm_num

theorem test_bridge2_dikin_hilbert_and_koufany_witness :
    let hZ := normalizedSymmMat_isHermitian (B := idSPD2.mat)
      (Matrix.isHermitian_iff_isSymm.mpr (idSPD2.symm.add pert_mat2_isSymm))
    pertMat2 ≠ 0 ∧
    coneHessianMetric 1 idSPD2 pertMat2 pertMat2 =
      (2 : ℝ) * fisherRaoMetric idSPD2.mat⁻¹ pertMat2 pertMat2 ∧
    (idSPD2.mat + pertMat2).PosDef ∧
    birkhoffHilbertMetric (symmPSDCone 2) ⟨idSPD2.mat, idSPD2.symm⟩
        ⟨idSPD2.mat + pertMat2, idSPD2.symm.add pert_mat2_isSymm⟩ ≤
      (1 / 2 : ℝ) * Real.log ((1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ))) ∧
    hilbertOrderDistance (symmPSDCone 2) ⟨idSPD2.mat, idSPD2.symm⟩
        ⟨idSPD2.mat + pertMat2, idSPD2.symm.add pert_mat2_isSymm⟩ ≤
      Real.log ((1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ))) ∧
    thompsonMetric (symmPSDCone 2) ⟨idSPD2.mat, idSPD2.symm⟩
        ⟨idSPD2.mat + pertMat2, idSPD2.symm.add pert_mat2_isSymm⟩ ≤
      max (Real.log (1 + (1 / 2 : ℝ))) (-Real.log (1 - (1 / 2 : ℝ))) ∧
    maxEigenvalue (by decide) hZ ≤ 1 + (1 / 2 : ℝ) ∧
    1 - (1 / 2 : ℝ) ≤ minEigenvalue (by decide) hZ := by
  have hdikin := pert_mat2_dikin_le
  have hb := symmetric_cone_dikin_hilbert_bound (n := 2)
    1 zero_lt_one idSPD2 pertMat2 pertMat2 pert_mat2_isSymm
    (by norm_num) (by norm_num) hdikin
  have hk := symmetric_cone_dikin_koufany_spectral_bounds (n := 2) (by decide)
    idSPD2 pert_mat2_isSymm (by norm_num) (by norm_num) hdikin
  have h1 : coneHessianMetric 1 idSPD2 pertMat2 pertMat2 =
      (2 : ℝ) * fisherRaoMetric idSPD2.mat⁻¹ pertMat2 pertMat2 := by
    simpa using hb.1.2.1
  exact ⟨pert_mat2_ne_zero, h1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2, hk.1, hk.2⟩

end Bridge2Acceptance

-- ============================================================================
-- Section 5: Archetype 4, 5 & Bridges 3, 4 (`[3] ↔ [4] ↔ [5]`) Acceptance Tests
-- ============================================================================

section Bridge3And4Acceptance

open SingularSymplecticDrazin
open SymplecticCocycleDoubleBracket
open ArchetypeUnificationBridges

private def testSymmMat2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]

private lemma test_symm_mat2_symm : testSymmMat2ᵀ = testSymmMat2 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private def mixedEnd4 : Module.End ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) where
  toFun p := (![-p.1 1, p.1 0], ![p.2 1, 0])
  map_add' p q := Prod.ext
    (funext fun i => by fin_cases i <;> simp [Pi.add_apply, add_comm])
    (funext fun i => by fin_cases i <;> simp [Pi.add_apply])
  map_smul' r p := Prod.ext
    (funext fun i => by fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, mul_neg])
    (funext fun i => by fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul])

private def mixedDrazin4 : Module.End ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) where
  toFun p := (![p.1 1, -p.1 0], 0)
  map_add' p q := Prod.ext
    (funext fun i => by fin_cases i <;> simp [Pi.add_apply, add_comm])
    (funext fun i => by fin_cases i <;> simp)
  map_smul' r p := Prod.ext
    (funext fun i => by fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, mul_neg])
    (funext fun i => by fin_cases i <;> simp [smul_eq_mul])

private def mixedSympSplit4 : SymplecticIndexTwoSplit ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) where
  toSymp :=
    { M := mixedEnd4
      MD := mixedDrazin4
      drazin := by
        refine InfoGeometry.Canonical.Drazin.IsDrazinInverse.mk ?_ ?_ ?_
        · refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;>
            exact funext fun i => by fin_cases i <;> simp [mixedEnd4, mixedDrazin4]
        · refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;>
            exact funext fun i => by fin_cases i <;> simp [mixedEnd4, mixedDrazin4]
        · rw [pow_three, pow_two]
          refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;>
            exact funext fun i => by fin_cases i <;> simp [mixedEnd4, mixedDrazin4]
      ω :=
        { toFun := fun p =>
            { toFun := fun q => (p.1 1 * q.1 0 - p.1 0 * q.1 1) + (p.2 0 * q.2 1 - p.2 1 * q.2 0)
              map_add' := fun q₁ q₂ => by simp [Pi.add_apply]; ring
              map_smul' := fun r q => by simp [Pi.smul_apply, smul_eq_mul]; ring }
          map_add' := fun p₁ p₂ => LinearMap.ext fun q => by
            change ((p₁.1 1 + p₂.1 1) * q.1 0 - (p₁.1 0 + p₂.1 0) * q.1 1) +
                ((p₁.2 0 + p₂.2 0) * q.2 1 - (p₁.2 1 + p₂.2 1) * q.2 0) =
              ((p₁.1 1 * q.1 0 - p₁.1 0 * q.1 1) + (p₁.2 0 * q.2 1 - p₁.2 1 * q.2 0)) +
                ((p₂.1 1 * q.1 0 - p₂.1 0 * q.1 1) + (p₂.2 0 * q.2 1 - p₂.2 1 * q.2 0))
            ring
          map_smul' := fun r p => LinearMap.ext fun q => by
            change ((r * p.1 1) * q.1 0 - (r * p.1 0) * q.1 1) +
                ((r * p.2 0) * q.2 1 - (r * p.2 1) * q.2 0) =
              r * ((p.1 1 * q.1 0 - p.1 0 * q.1 1) + (p.2 0 * q.2 1 - p.2 1 * q.2 0))
            ring }
      ω_alt := fun p => by
        change (p.1 1 * p.1 0 - p.1 0 * p.1 1) + (p.2 0 * p.2 1 - p.2 1 * p.2 0) = 0
        ring
      ω_nondegenerate := fun p hp => by
        have h10 : p.1 0 = 0 := by
          have h' := hp (![0, 1], 0)
          change (p.1 1 * 0 - p.1 0 * 1) + (p.2 0 * 0 - p.2 1 * 0) = 0 at h'
          linarith
        have h11 : p.1 1 = 0 := by
          have h' := hp (![-1, 0], 0)
          change (p.1 1 * (-1) - p.1 0 * 0) + (p.2 0 * 0 - p.2 1 * 0) = 0 at h'
          linarith
        have h20 : p.2 0 = 0 := by
          have h' := hp (0, ![0, 1])
          change (p.1 1 * 0 - p.1 0 * 0) + (p.2 0 * 1 - p.2 1 * 0) = 0 at h'
          linarith
        have h21 : p.2 1 = 0 := by
          have h' := hp (0, ![-1, 0])
          change (p.1 1 * 0 - p.1 0 * 0) + (p.2 0 * 0 - p.2 1 * (-1)) = 0 at h'
          linarith
        ext i <;> fin_cases i <;> assumption
      ham := fun p q => by
        change ((p.1 0 * q.1 0 - (-p.1 1) * q.1 1) + (p.2 1 * q.2 1 - 0 * q.2 0)) +
            ((p.1 1 * (-q.1 1) - p.1 0 * q.1 0) + (p.2 0 * 0 - p.2 1 * q.2 1)) = 0
        ring }

theorem test_bridge3_dikin_radical_witness :
    (∃ c : ℝ, 0 < c ∧
      ∀ v ∈ LinearMap.range mixedSympSplit4.toSymp.Pcore,
        c * ‖v‖ ^ 2 ≤ mixedSympSplit4.toSymp.stab v v) ∧
    (0 < mixedSympSplit4.toSymp.stab (![1, 0], 0) (![1, 0], 0)) ∧
    (mixedSympSplit4.toSymp.stab (0, ![1, 0]) (0, ![1, 0]) = 0) := by
  have hcore : ∀ v ∈ LinearMap.range mixedSympSplit4.toSymp.Pcore,
      v ≠ 0 → 0 < mixedSympSplit4.toSymp.stab v v := by
    rintro v ⟨u, rfl⟩ hne
    have hp : mixedSympSplit4.toSymp.Pcore u = (u.1, 0) := by
      change mixedEnd4 (mixedDrazin4 u) = (u.1, 0)
      ext i <;> fin_cases i <;> simp [mixedEnd4, mixedDrazin4]
    rw [hp] at hne ⊢
    have hu1 : u.1 ≠ 0 := fun hz => hne (Prod.ext hz rfl)
    have hstab : mixedSympSplit4.toSymp.stab (u.1, (0 : Fin 2 → ℝ)) (u.1, 0) =
        u.1 0 ^ 2 + u.1 1 ^ 2 := by
      change mixedSympSplit4.toSymp.ω (mixedEnd4 (u.1, 0)) (u.1, 0) = u.1 0 ^ 2 + u.1 1 ^ 2
      have hM : mixedEnd4 (u.1, (0 : Fin 2 → ℝ)) = (![-u.1 1, u.1 0], 0) :=
        Prod.ext (funext fun i => by fin_cases i <;> simp [mixedEnd4])
          (funext fun i => by fin_cases i <;> simp [mixedEnd4])
      rw [hM]
      change (u.1 0 * u.1 0 - (-u.1 1) * u.1 1) + ((0 : ℝ) * 0 - 0 * 0) =
        u.1 0 ^ 2 + u.1 1 ^ 2
      ring
    rw [hstab]
    by_cases h0 : u.1 0 = 0
    · have h1 : u.1 1 ≠ 0 := fun hz => hu1 (by ext i; fin_cases i <;> assumption)
      have hsq : 0 < u.1 1 ^ 2 := sq_pos_of_ne_zero h1
      linarith [sq_nonneg (u.1 0)]
    · have hsq : 0 < u.1 0 ^ 2 := sq_pos_of_ne_zero h0
      linarith [sq_nonneg (u.1 1)]
  have h := dikin_radical_flatness_and_core_coercivity mixedSympSplit4 hcore
  have hcore_mem : ((![1, 0], 0) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) ∈
      LinearMap.range mixedSympSplit4.toSymp.Pcore := by
    refine ⟨(![1, 0], 0), ?_⟩
    change mixedEnd4 (mixedDrazin4 (![1, 0], 0)) = (![1, 0], 0)
    refine Prod.ext ?_ ?_ <;>
      exact funext fun i => by fin_cases i <;> norm_num [mixedEnd4, mixedDrazin4]
  have hrad_ker : mixedSympSplit4.toSymp.M (0, ![1, 0]) = 0 := by
    change mixedEnd4 (0, ![1, 0]) = 0
    refine Prod.ext ?_ ?_ <;>
      exact funext fun i => by fin_cases i <;> norm_num [mixedEnd4]
  exact ⟨⟨h.2.2.2.2.choose, h.2.2.2.2.choose_spec.1, h.2.2.2.2.choose_spec.2.1⟩,
    hcore (![1, 0], 0) hcore_mem (by intro hz; have h0 := congrArg (fun p => p.1 0) hz; norm_num at h0),
    (h.2.2.2.1 0 0 (0, ![1, 0]) 0 hrad_ker).1⟩

theorem test_bridge4_sp2_double_bracket_applied :
    let H : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let Umat : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]
    Matrix.trace (doubleBracketField (Umat * H * Umatᴴ) 1 (Umat * ρ * Umatᴴ)) = 0 ∧
    doubleBracketField (Umat * H * Umatᴴ) 1 (Umat * ρ * Umatᴴ) =
      Umat * doubleBracketField H 1 ρ * Umatᴴ ∧
    (parabolicSymplecticGroupHom (symmetricMatrixShearDrazin testSymmMat2 test_symm_mat2_symm)
        (Multiplicative.ofAdd (1 : ℝ)) (![1, 0], ![0, 1])) =
      ((parabolicShearHom testSymmMat2 test_symm_mat2_symm (Multiplicative.ofAdd 1)).a *ᵥ ![1, 0] +
        (parabolicShearHom testSymmMat2 test_symm_mat2_symm (Multiplicative.ofAdd 1)).b *ᵥ ![0, 1],
       (parabolicShearHom testSymmMat2 test_symm_mat2_symm (Multiplicative.ofAdd 1)).c *ᵥ ![1, 0] +
        (parabolicShearHom testSymmMat2 test_symm_mat2_symm (Multiplicative.ofAdd 1)).d *ᵥ ![0, 1]) := by
  let Umat : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]
  have hUmem : Umat ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Unitary.mem_iff]
    constructor <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Umat, Matrix.mul_apply, Matrix.conjTranspose_apply]
  let U : unitary (Matrix (Fin 2) (Fin 2) ℂ) := ⟨Umat, hUmem⟩
  have hH : (!![(1 : ℂ), 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  have hρ : (!![(0 : ℂ), 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  have hb := symplectic_parabolic_sp2_and_double_bracket
    testSymmMat2 test_symm_mat2_symm 1 ![1, 0] ![0, 1]
    0 !![1, 0; 0, -1] !![0, 1; 1, 0] U 1
  exact ⟨(hb.2.2.2 hH hρ).2.1, hb.2.2.1, hb.1⟩

end Bridge3And4Acceptance

-- ============================================================================
-- Section 6: Archetypes 5, 6, 8a, 8b, 8c & Bridge 5 (`[5] ↔ [6]`)
-- ============================================================================

section Bridge5AndArchetypes8abcAcceptance

open SymplecticCocycleDoubleBracket
open BinaryFormsMomentMaps
open PolygonModuliPentagon
open ConfluentKZGaudinPotential
open ArchetypeUnificationBridges

theorem test_bridge5_sp2_moduli_and_weil_gaudin_witness
    (z : InfoGeometry.Geometry.AnharmonicPunctures.Punctured) :
    (sp2IntEquivSL2Int sp2Cycle3 : Matrix (Fin 2) (Fin 2) ℤ) ^ 3 = -1 ∧
    InfoGeometry.Geometry.ModuliM04BranchedCover.jInvariant
      (InfoGeometry.Geometry.ModuliM04BranchedCover.cycle3 z) =
      InfoGeometry.Geometry.ModuliM04BranchedCover.jInvariant z ∧
    crossRatio (1 : ℂ) 0 2 3 = (crossRatio (0 : ℂ) 1 2 3)⁻¹ ∧
    (let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
     tensor3 (weilSMat2 c) (weilSMat2 c) (weilSMat2 c) *
       gaudinOperatorFamily (fun i : Fin 3 => (i : ℂ)) 0 =
       gaudinOperatorFamily (fun i : Fin 3 => (i : ℂ)) 0 *
         tensor3 (weilSMat2 c) (weilSMat2 c) (weilSMat2 c)) ∧
    (tensor3 weilTMat2 weilTMat2 weilTMat2 *
      gaudinOperatorFamily (fun i : Fin 3 => (i : ℂ)) 0 =
      gaudinOperatorFamily (fun i : Fin 3 => (i : ℂ)) 0 *
        tensor3 weilTMat2 weilTMat2 weilTMat2) := by
  have hm := sp2_anharmonic_moduli_bridge z 0 1 2 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hw := weil_generators_commute_with_gaudin (fun i : Fin 3 => (i : ℂ)) 0 1
  exact ⟨hm.2.1, hm.2.2.2.1, hm.2.2.2.2.2.2.2.1, hw.2.1, hw.2.2.2⟩

theorem test_archetypes8abc_key_witnesses :
    (∃ z : Fin 3 → ℂ, Function.Injective z ∧
      gaudinOperatorFamily z 0 * gaudinOperatorFamily z 1 =
        gaudinOperatorFamily z 1 * gaudinOperatorFamily z 0) ∧
    (racahF1ᵀ * racahF1 = 1 ∧ racahF1 * racahF1 = 1) ∧
    gaudinOperatorFamily (fun k : Fin 3 => (k : ℂ)) 0 ≠ 0 := by
  refine ⟨⟨fun k : Fin 3 => (k : ℂ), fun a b h => ?_, ?_⟩, racah_f1_orthog,
    gaudin_operator_family_nontrivial⟩
  · fin_cases a <;> fin_cases b <;> first | rfl | norm_num at h
  · exact gaudin_operator_family_commute (fun k : Fin 3 => (k : ℂ))
      (fun a b h => by fin_cases a <;> fin_cases b <;> first | rfl | norm_num at h) 0 1

end Bridge5AndArchetypes8abcAcceptance

-- ============================================================================
-- Section 7: Archetype 7 & Bridge 6 (`[1] ↔ [7]`) Acceptance Tests
-- ============================================================================

section Bridge6Acceptance

open TripotentCliffordKrein
open InvolutiveDescentUnimodularLattice
open InfoGeometry.Algebra.KleinBottleTwistedCommutantBridge
open InfoGeometry.CliffordTower
open InfoGeometry.Algebraic.GeneralizedNarainLattice
open ArchetypeUnificationBridges

private def testFlipMat2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, (1 : ℝ); 1, 0]

private lemma test_flip_mat2_sq : testFlipMat2 * testFlipMat2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [testFlipMat2, Matrix.mul_apply, Fin.sum_univ_two]

private def testFlipAuth2 : Matrix (Fin 2) (Fin 2) ℝ ≃+* Matrix (Fin 2) (Fin 2) ℝ where
  toFun M := testFlipMat2 * M * testFlipMat2
  invFun M := testFlipMat2 * M * testFlipMat2
  left_inv M := by
    calc testFlipMat2 * (testFlipMat2 * M * testFlipMat2) * testFlipMat2
        = (testFlipMat2 * testFlipMat2) * M * (testFlipMat2 * testFlipMat2) := by
          simp only [Matrix.mul_assoc]
      _ = M := by rw [test_flip_mat2_sq, Matrix.one_mul, Matrix.mul_one]
  right_inv M := by
    calc testFlipMat2 * (testFlipMat2 * M * testFlipMat2) * testFlipMat2
        = (testFlipMat2 * testFlipMat2) * M * (testFlipMat2 * testFlipMat2) := by
          simp only [Matrix.mul_assoc]
      _ = M := by rw [test_flip_mat2_sq, Matrix.one_mul, Matrix.mul_one]
  map_mul' M N := by
    calc testFlipMat2 * (M * N) * testFlipMat2
        = testFlipMat2 * M * 1 * N * testFlipMat2 := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = testFlipMat2 * M * (testFlipMat2 * testFlipMat2) * N * testFlipMat2 := by
          rw [test_flip_mat2_sq]
      _ = (testFlipMat2 * M * testFlipMat2) * (testFlipMat2 * N * testFlipMat2) := by
          simp only [Matrix.mul_assoc]
  map_add' M N := by
    rw [Matrix.mul_add, Matrix.add_mul]

theorem test_bridge6_twisted_commutant_and_split_isometry_witness (w1 : SplitSpace 1) :
    let W2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let D2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 2, 0]
    (D2 ∈ twistedCommutant ({W2} : Set (Matrix (Fin 2) (Fin 2) ℝ)) testFlipAuth2 →
      D2 * D2 ∈ ordinaryCommutant ({W2} : Set (Matrix (Fin 2) (Fin 2) ℝ))) ∧
    Qsplit 1 w1 = (1 / 2 : ℝ) *
      ((splitSpaceToHyperbolicEquiv 1 w1) ⬝ᵥ
        ((standardHyperbolicGram 1).map (Int.cast : ℤ → ℝ) *ᵥ
          (splitSpaceToHyperbolicEquiv 1 w1))) := by
  have hW : (!![(1 : ℝ), 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, -1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hα : testFlipAuth2 !![1, 0; 0, -1] = -!![1, 0; 0, -1] := by
    change testFlipMat2 * !![1, 0; 0, -1] * testFlipMat2 = -!![1, 0; 0, -1]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [testFlipMat2, Matrix.mul_apply, Fin.sum_univ_two]
  have hb := involution_twisted_commutant_descent_and_split_form
    (A := Matrix (Fin 2) (Fin 2) ℝ) !![1, 0; 0, -1] hW testFlipAuth2 hα
    (V := ℝ) 1 w1
  exact ⟨(hb.1 !![0, 1; 2, 0]).2.2, hb.2.2⟩

end Bridge6Acceptance

-- ============================================================================
-- Section 8: Archetype 8 & Bridge 7 (`[4] ↔ [8]`) Acceptance Tests
-- ============================================================================

section Bridge7Acceptance

open SingularSymplecticDrazin
open ExactModularNoncommIdentities
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open ArchetypeUnificationBridges

private def testMatM3 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 1; 0, 0, 0]
private def testMatMD3 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]

private def testIndex2Drazin3 : Index2Drazin ℝ (Fin 3 → ℝ) where
  M := LinearMap.toMatrixAlgEquiv'.symm testMatM3
  MD := LinearMap.toMatrixAlgEquiv'.symm testMatMD3
  drazin := by
    refine InfoGeometry.Canonical.Drazin.IsDrazinInverse.mk ?_ ?_ ?_
    · apply LinearMap.toMatrixAlgEquiv'.injective
      simp only [map_mul, AlgEquiv.apply_symm_apply]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [testMatM3, testMatMD3, Matrix.mul_apply, Fin.sum_univ_three]
    · apply LinearMap.toMatrixAlgEquiv'.injective
      simp only [map_mul, AlgEquiv.apply_symm_apply]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [testMatM3, testMatMD3, Matrix.mul_apply, Fin.sum_univ_three]
    · apply LinearMap.toMatrixAlgEquiv'.injective
      simp only [map_mul, map_pow, AlgEquiv.apply_symm_apply]
      rw [pow_three, pow_two]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [testMatM3, testMatMD3, Matrix.mul_apply, Fin.sum_univ_three]

theorem test_bridge7_projected_ns_drazin_witness :
    let X₀ : Module.End ℝ (Fin 3 → ℝ) := LinearMap.toMatrixAlgEquiv'.symm testMatMD3
    projectedNsIter testIndex2Drazin3.M X₀ testIndex2Drazin3.Pcore 1 = testIndex2Drazin3.MD ∧
    projectedNsIter testIndex2Drazin3.M X₀ testIndex2Drazin3.Pcore 2 = testIndex2Drazin3.MD := by
  let X₀ : Module.End ℝ (Fin 3 → ℝ) := LinearMap.toMatrixAlgEquiv'.symm testMatMD3
  have hPcore_mat : LinearMap.toMatrixAlgEquiv' testIndex2Drazin3.Pcore = testMatMD3 := by
    change LinearMap.toMatrixAlgEquiv' (testIndex2Drazin3.M * testIndex2Drazin3.MD) = testMatMD3
    simp only [map_mul, testIndex2Drazin3, AlgEquiv.apply_symm_apply]
    ext i j
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;>
      norm_num [testMatM3, testMatMD3, Matrix.mul_apply, Fin.sum_univ_three]
  have hQrad_mat : LinearMap.toMatrixAlgEquiv' testIndex2Drazin3.Qrad =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) - testMatMD3 := by
    change LinearMap.toMatrixAlgEquiv' (LinearMap.id - testIndex2Drazin3.Pcore) = 1 - testMatMD3
    rw [map_sub, show LinearMap.toMatrixAlgEquiv' (LinearMap.id : Module.End ℝ (Fin 3 → ℝ)) = 1 from
      map_one _, hPcore_mat]
  have hXQ : X₀ * testIndex2Drazin3.Qrad = 0 := by
    apply LinearMap.toMatrixAlgEquiv'.injective
    rw [map_mul, map_zero, hQrad_mat]
    simp only [X₀, AlgEquiv.apply_symm_apply]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [testMatMD3, Matrix.mul_apply, Fin.sum_univ_three]
  have hPX : testIndex2Drazin3.Pcore * X₀ = X₀ := by
    apply LinearMap.toMatrixAlgEquiv'.injective
    rw [map_mul, hPcore_mat]
    simp only [X₀, AlgEquiv.apply_symm_apply]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [testMatMD3, Matrix.mul_apply, Fin.sum_univ_three]
  have hnil : (testIndex2Drazin3.Pcore - testIndex2Drazin3.M * X₀) ^ 1 = 0 := by
    apply LinearMap.toMatrixAlgEquiv'.injective
    rw [pow_one, map_sub, map_mul, map_zero, hPcore_mat]
    simp only [X₀, testIndex2Drazin3, AlgEquiv.apply_symm_apply]
    ext i j
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;>
      norm_num [testMatM3, testMatMD3, Matrix.mul_apply, Fin.sum_univ_three]
  have hb := crt_exact_projected_newton_schulz_drazin testIndex2Drazin3 X₀ hXQ hPX
  exact ⟨hb.2.1 1 (le_refl 1) hnil 1 (le_refl 1), hb.2.1 1 (le_refl 1) hnil 2 (by decide)⟩

end Bridge7Acceptance

-- ============================================================================
-- Section 9: `#print axioms` Spot Checks Across All 7 Bridges & Archetypes
-- ============================================================================

#print axioms ArchetypeUnificationBridges.tripotent_unified_cayley_bridge
#print axioms ArchetypeUnificationBridges.involution_peirce_null_split_bridge
#print axioms ArchetypeUnificationBridges.symmetric_cone_dikin_hilbert_bound
#print axioms ArchetypeUnificationBridges.symmetric_cone_dikin_koufany_spectral_bounds
#print axioms ArchetypeUnificationBridges.dikin_radical_flatness_and_core_coercivity
#print axioms ArchetypeUnificationBridges.symplectic_parabolic_sp2_and_double_bracket
#print axioms ArchetypeUnificationBridges.sp2_anharmonic_moduli_bridge
#print axioms ArchetypeUnificationBridges.unitary_tensor3_gaudin_covariance
#print axioms ArchetypeUnificationBridges.weil_generators_commute_with_gaudin
#print axioms ArchetypeUnificationBridges.involution_twisted_commutant_descent_and_split_form
#print axioms ArchetypeUnificationBridges.crt_exact_projected_newton_schulz_drazin
#print axioms ArchetypeUnificationBridges.crt_exact_matrix_gemm_step_bridge
#print axioms PureMathArchetypesAcceptanceTests.test_bridge1_complex_cayley_witness
#print axioms PureMathArchetypesAcceptanceTests.test_bridge2_dikin_hilbert_and_koufany_witness
#print axioms PureMathArchetypesAcceptanceTests.test_bridge3_dikin_radical_witness
#print axioms PureMathArchetypesAcceptanceTests.test_bridge4_sp2_double_bracket_applied
#print axioms PureMathArchetypesAcceptanceTests.test_bridge5_sp2_moduli_and_weil_gaudin_witness
#print axioms PureMathArchetypesAcceptanceTests.test_bridge6_twisted_commutant_and_split_isometry_witness
#print axioms PureMathArchetypesAcceptanceTests.test_bridge7_projected_ns_drazin_witness

end PureMathArchetypesAcceptanceTests

end

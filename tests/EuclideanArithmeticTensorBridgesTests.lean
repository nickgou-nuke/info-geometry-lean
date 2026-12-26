/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Spectral.TriangleAPBehrendBridge
import InfoGeometry.Geometry.CrossingWireCAT0FlatBridge
import InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Mathlib.Tactic

/-!
# Black-Box Acceptance Tests: Euclidean & Arithmetic Tensor Geometry Bridges (M1–M3)

Independent black-box acceptance suite verifying:
1. Programmatic `Lean.collectAxioms` and safety audit across all three bridge modules:
   - `InfoGeometry.Spectral.TriangleAPBehrendBridge`
   - `InfoGeometry.Geometry.CrossingWireCAT0FlatBridge`
   - `InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge`
   confirming zero `unsafe`/`partial` declarations and all axioms strictly within
   `[propext, Classical.choice, Quot.sound]`.
2. Trap T16 matrix non-commutativity witnesses over `ℝ`, `ℚ`, and `ℤ`.
3. M1 acceptance checks: Behrend sphere-shell 3-AP-free collapse, OAI triangle-AP
   diagonal comparison & intersecting submodularity, Gaussian vs. planar 3-4-5
   mean width, and `7 → 6` per-bit cost reduction.
4. M2 acceptance checks: `IsCAT0` / `IsCAT0FourPoint`, all-dimension
   `EuclideanSpace ℝ (Fin D)` CAT(0), `SquaredDistance` & `FacetCube.coordinateCube`
   patch convexity, `√(2 ± σ)` / `√(5 ± σ)` crossing trade-offs, and
   `ConformalCutPrice.pointTensor_twoSitePrice` along flats.
5. M3 acceptance checks: moving-cut rank conservation & `matrixPrice` bounds,
   `colMatroid` + `hasBasisMinor` determinant worth, `QuadraticSqrt2` adelic
   trace-multiplier transfer, `BranchedSheetPoly` `y^2 = x` recovery, and
   joint `ERHArithmeticTensor` bridges.
6. Explicit `#print axioms` verification on every public declaration in all
   three bridge modules and on all acceptance theorems in this suite.
-/

set_option autoImplicit false

noncomputable section

namespace EuclideanArithmeticTensorBridgesTests

open Matrix
open scoped BigOperators Matrix

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name :=
    #[ `InfoGeometry.Spectral.TriangleAPBehrendBridge
     , `InfoGeometry.Geometry.CrossingWireCAT0FlatBridge
     , `InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge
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
    logInfo m!"EUCLIDEAN_ARITH_BRIDGE_AUDIT_COUNT: {target}: {moduleCount}"
    if moduleCount == 0 then
      throwError "Zero declarations audited in {target}"
  if count == 0 then
    throwError "Zero declarations audited"
  logInfo m!"EUCLIDEAN_ARITH_BRIDGE_AUDIT_TOTAL: {count}"
  logInfo m!"EUCLIDEAN_ARITH_BRIDGE_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: Trap T16 Non-Commutativity Witnesses
-- ============================================================================

section TrapT16Witnesses

theorem t16_matrix2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  InfoGeometry.Spectral.TriangleAPBehrendBridge.matrix2_noncomm_witness

theorem t16_matrix2_rat_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℚ, A * B ≠ B * A :=
  InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.codeMatroid_matrix2_noncomm_witness

theorem t16_matrix2_int_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A :=
  InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.codeMatroid_matrix2_noncomm_witness

end TrapT16Witnesses

-- ============================================================================
-- Section 3: M1 Acceptance Checks (Behrend AP-Free, OAI Submodularity, 7 → 6)
-- ============================================================================

section M1Acceptance

open InfoGeometry.Spectral.TriangleAPBehrendBridge
open InfoGeometry.Geometry.PlanarMeanWidth
open InfoGeometry.Arithmetic.ERHArithmeticTensor
open InfoGeometry.Spectral.MatrixCutPrice

theorem m1_behrend_ap_free_acceptance :
    IsThreeAPFree (behrendShell 2 5) ∧
    (![1, 2] : Fin 2 → ℤ) ∈ behrendShell 2 5 ∧
    (![2, 1] : Fin 2 → ℤ) ∈ behrendShell 2 5 ∧
    (∀ x y z : Fin 2 → ℤ,
      y - x ∈ behrendShell 2 5 →
      z - y ∈ behrendShell 2 5 →
      z - x = 2 • (![1, 2] : Fin 2 → ℤ) →
      y - x = ![1, 2] ∧ z - y = ![1, 2] ∧
      y = x + ![1, 2] ∧ z = x + 2 • (![1, 2] : Fin 2 → ℤ)) := by
  refine ⟨behrendShell_isThreeAPFree 2 5,
    behrendShell_two_five_witness.1,
    behrendShell_two_five_witness.2, ?_⟩
  intro x y z hxy hyz hxz
  exact behrendShell_threeWire_collapse 2 5 hxy hyz behrendShell_two_five_witness.1 hxz

theorem m1_oai_submodularity_and_cost_drop_acceptance
    {K X : Type*} [Field K] [MetricSpace X] [DecidableEq X]
    (r : ℕ)
    (φ : OAI.LinearAlgebra.SpectralBooks.normalizedSpectrum
      ((· ≤ ·) : OAI.LinearAlgebra.SpectralBooks.SiteTensor.TensorClass.{0} (Fin 3) K → _ → Prop))
    (P : OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices K X)
    {I A : Finset X} (hI : I.Nonempty) (hIA : I ⊆ A) (S : Finset X) (hdis : Disjoint S A) :
    (OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue φ
        (OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff ≤
      OAI.LinearAlgebra.SpectralBooks.SiteTensor.coeffValue φ
        (OAI.LinearAlgebra.SpectralBooks.Crossing.basisTensor (F := K)
          (OAI.LinearAlgebra.SpectralBooks.triangleWireTerm (2 * r))) ∧
      OAI.LinearAlgebra.SpectralBooks.IntersectingSubmodular (placementDiagonal P) ∧
      OAI.LinearAlgebra.SpectralBooks.DiminishingIncrements (placementDiagonal P) ∧
      placementDiagonal P (A ∪ S) - placementDiagonal P A ≤
        placementDiagonal P (I ∪ S) - placementDiagonal P I) ∧
    (OAI.LinearAlgebra.SpectralBooks.meanWidth {triAE, triBE, triCE}
        (Finset.insert_nonempty triAE {triBE, triCE}) = 6 ∧
      InfoGeometry.Geometry.PlanarMeanWidth.sharedInfoCost {triA, triB, triC}
        (Finset.insert_nonempty triA {triB, triC}) 2 = 6 ∧
      InfoGeometry.Geometry.PlanarMeanWidth.sharedInfoCost {triA, triB, triC}
        (Finset.insert_nonempty triA {triB, triC}) 2 < 7 ∧
      (twoSitePrice triAE triBE (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        twoSitePrice triBE triCE (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        twoSitePrice triCE triAE (1 : Matrix (Fin 2) (Fin 2) ℝ)) / 2 = 6 ∧
      InfoGeometry.Geometry.PlanarMeanWidth.sharedInfoCost {triA, triB, triC}
        (Finset.insert_nonempty triA {triB, triC}) (2 ^ 3) = 18 ∧
      InfoGeometry.Geometry.PlanarMeanWidth.sharedInfoCost {triA, triB, triC}
        (Finset.insert_nonempty triA {triB, triC}) (2 ^ 3) < 21) := by
  have hcomp := oai_triangleAP_spectral_comparison r φ P hI hIA S hdis
  have hgw := gaussian_vs_planar_tri345_meanWidth
  have hper := tri345_per_bit_cost_six_lt_seven
  have hhalf := tri345_twoSitePrice_half_perimeter_eq_six
  have hpow3 := tri345_pow_two_cost_reduction 3 (by norm_num)
  norm_num at hpow3
  refine ⟨hcomp, hgw.2.1, hper.1, hper.2, hhalf, hpow3.1, hpow3.2⟩

end M1Acceptance

-- ============================================================================
-- Section 4: M2 Acceptance Checks (CAT(0), Flats, Crossing Trade-Offs)
-- ============================================================================

section M2Acceptance

open InfoGeometry.Geometry.CrossingWireCAT0FlatBridge
open InfoGeometry.Geometry.PlanarMeanWidth
open InfoGeometry.Spectral.MatrixCutPrice
open InfoGeometry.Spectral.ConformalCutPrice
open InfoGeometry.Clifford.RealConformalIncidence
open HestenesCl14

theorem m2_cat0_all_dimensions_and_cube_acceptance
    (D : ℕ) (a v w : EuclideanSpace ℝ (Fin D)) (t : ℝ)
    (q p : EuclideanSpace ℝ (Fin 3)) :
    IsCAT0 (EuclideanSpace ℝ (Fin D)) ∧
    IsCAT0FourPoint (EuclideanSpace ℝ (Fin D)) ∧
    dist (AffineMap.lineMap a v t) w ^ 2 =
      (1 - t) * dist a w ^ 2 + t * dist v w ^ 2 - t * (1 - t) * dist a v ^ 2 ∧
    (IsCompact (OAI.LinearAlgebra.SpectralBooks.coordinateCube (Fin 3) 1) ∧
      OAI.LinearAlgebra.SpectralBooks.coordinateCube (Fin 3) 1 ⊆
        interior (OAI.LinearAlgebra.SpectralBooks.coordinateCube (Fin 3) 2) ∧
      ConvexOn ℝ (OAI.LinearAlgebra.SpectralBooks.coordinateCube (Fin 3) 1)
        (fun u : EuclideanSpace ℝ (Fin 3) => dist u q ^ 2 - ‖u - p‖ ^ 2)) := by
  have hcube := isCAT0_coordinateCube_one_bridge (euclideanSpace_isCAT0 3) 3
    (f := id) (fun _ _ _ _ => rfl) q p
  exact ⟨euclideanSpace_isCAT0 D, euclideanSpace_isCAT0FourPoint D,
    euclidean_lineMap_dist_sq a v w t, hcube⟩

theorem m2_crossing_tradeoffs_and_flat_prices_acceptance
    (D : ℕ) (a v b : EuclideanSpace ℝ (Fin D)) (t : ℝ) (x : V14)
    (p2 q2 : Fin 2 → ℝ) :
    (Real.sqrt (2 + 1) + Real.sqrt (2 - 1) < 2 * Real.sqrt 2 ∧
      Real.sqrt (5 + 3) + Real.sqrt (5 - 3) < 2 * Real.sqrt 5) ∧
    (twoSitePrice (AffineMap.lineMap a v t) b (actionMatrix x) =
        4 * dist (AffineMap.lineMap a v t) b ∧
      twoSitePrice (AffineMap.lineMap a v t) b (actionMatrix x) ^ 2 =
        (1 - t) * twoSitePrice a b (actionMatrix x) ^ 2 +
          t * twoSitePrice v b (actionMatrix x) ^ 2 -
          t * (1 - t) * twoSitePrice a v (actionMatrix x) ^ 2) ∧
    twoSitePrice (WithLp.toLp 2 p2) (WithLp.toLp 2 q2) (actionMatrix x) =
      4 * InfoGeometry.Geometry.PlanarMeanWidth.meanWidth {p2, q2}
        (Finset.insert_nonempty p2 {q2}) := by
  have h2 := (crossing_circle_rate_two_tradeoff 1 (by norm_num)).2 (by norm_num)
  have h5 := (crossing_circle_rate_five_tradeoff 3 (by norm_num)).2 (by norm_num)
  exact ⟨⟨h2, h5⟩,
    ⟨pointTensor_twoSitePrice_lineMap D a v b t x,
      pointTensor_twoSitePrice_lineMap_sq D a v b t x⟩,
    pointTensor_twoSitePrice_euclideanSpace_two_eq_meanWidth p2 q2 x⟩

end M2Acceptance

-- ============================================================================
-- Section 5: M3 Acceptance Checks (Linear Codes, Matroids, Adelic Transfer)
-- ============================================================================

section M3Acceptance

open InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge
open InfoGeometry.Arithmetic.ERHArithmeticTensor
open InfoGeometry.Geometry.PlanarMeanWidth
open InfoGeometry.Spectral.MatrixCutPrice

private def sampleCodeG : Matrix (Fin 2) (Fin 4) ℚ :=
  !![1, 0, 1, 1; 0, 1, 1, 2]

private def sampleBasisSet : Finset (Fin 4) := {0, 1}

private theorem sampleBasisSet_card : sampleBasisSet.card = 2 := by decide

private theorem sampleBasisSet_det_ne_zero :
    (basisMinorMatrix sampleCodeG sampleBasisSet sampleBasisSet_card).det ≠ 0 := by
  let e := sampleBasisSet.equivFinOfCardEq sampleBasisSet_card
  have hdistinct : (e.symm 0).1 ≠ (e.symm 1).1 := by
    intro heq
    have h01 : (0 : Fin 2) = 1 := e.symm.injective (Subtype.ext heq)
    omega
  have hmem0 : (e.symm 0).1 = 0 ∨ (e.symm 0).1 = 1 := by
    have hm := (e.symm 0).2
    simp only [sampleBasisSet, Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm
  have hmem1 : (e.symm 1).1 = 0 ∨ (e.symm 1).1 = 1 := by
    have hm := (e.symm 1).2
    simp only [sampleBasisSet, Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm
  rw [Matrix.det_fin_two]
  rcases hmem0 with h0 | h0 <;> rcases hmem1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hdistinct
  · simp [basisMinorMatrix, sampleCodeG, e, h0, h1]
  · simp [basisMinorMatrix, sampleCodeG, e, h0, h1]
  · exact absurd (h0.trans h1.symm) hdistinct

theorem m3_linear_code_matroid_and_moving_cut_acceptance :
    hasBasisMinor sampleCodeG sampleBasisSet sampleBasisSet_card ∧
    sampleCodeG.rank = 2 ∧
    (colMatroid sampleCodeG).eRank = 2 ∧
    (colMatroid sampleCodeG).IsBase (sampleBasisSet : Set (Fin 4)) ∧
    sampleCodeG.rank ≤ (cutLeft sampleCodeG sampleBasisSet).rank +
      (cutRight sampleCodeG sampleBasisSet).rank ∧
    matrixPrice (1 : ℝ) (cutLeft sampleCodeG sampleBasisSet) ≤ matrixPrice (1 : ℝ) sampleCodeG ∧
    matrixPrice (1 : ℝ) (cutRight sampleCodeG sampleBasisSet) ≤ matrixPrice (1 : ℝ) sampleCodeG ∧
    matrixPrice (1 : ℝ) sampleCodeG = 1 ∧
    matrixPrice (1 : ℝ) (basisMinorMatrix sampleCodeG sampleBasisSet sampleBasisSet_card) = 1 := by
  have hminor : hasBasisMinor sampleCodeG sampleBasisSet sampleBasisSet_card :=
    sampleBasisSet_det_ne_zero
  have hrank : sampleCodeG.rank = 2 :=
    hasBasisMinor_rank_eq sampleCodeG sampleBasisSet sampleBasisSet_card hminor
  have heRank : (colMatroid sampleCodeG).eRank = 2 := by
    rw [colMatroid_eRank_eq_rank, hrank]
    rfl
  have hbase : (colMatroid sampleCodeG).IsBase (sampleBasisSet : Set (Fin 4)) :=
    (hasBasisMinor_iff_isBase sampleCodeG sampleBasisSet sampleBasisSet_card).mp hminor
  have hcut := movingCut_rank_sum_ge sampleCodeG sampleBasisSet
  have hcutL := cutLeft_matrixPrice_le (by norm_num : (0 : ℝ) ≤ 1) sampleCodeG sampleBasisSet
  have hcutR := cutRight_matrixPrice_le (by norm_num : (0 : ℝ) ≤ 1) sampleCodeG sampleBasisSet
  have hpriceG : matrixPrice (1 : ℝ) sampleCodeG = 1 := by
    rw [code_matrixPrice_eq 1 sampleCodeG hrank]
    norm_num [Real.logb_self_eq_one]
  have hpriceB : matrixPrice (1 : ℝ)
      (basisMinorMatrix sampleCodeG sampleBasisSet sampleBasisSet_card) = 1 := by
    rw [basisMinor_matrixPrice_eq 1 sampleCodeG sampleBasisSet sampleBasisSet_card hminor]
    norm_num [Real.logb_self_eq_one]
  exact ⟨hminor, hrank, heRank, hbase, hcut, hcutL, hcutR, hpriceG, hpriceB⟩

theorem m3_adelic_sqrt2_and_branched_sheet_acceptance :
    (QuadraticSqrt2.fundamentalUnit.norm = 1 ∧
      QuadraticSqrt2.fundamentalUnit.trace = 6 ∧
      QuadraticSqrt2.embFront QuadraticSqrt2.fundamentalUnit *
        QuadraticSqrt2.embBack QuadraticSqrt2.fundamentalUnit = 1 ∧
      |QuadraticSqrt2.embFront QuadraticSqrt2.twoFaceMultiplierSplit - 1| < 1 / 100 ∧
      |QuadraticSqrt2.embBack QuadraticSqrt2.twoFaceMultiplierSplit| < 1 / 100 ∧
      ((QuadraticSqrt2.twoFaceMultiplierSplit * QuadraticSqrt2.fundamentalUnit).trace : ℝ) =
        QuadraticSqrt2.embFront QuadraticSqrt2.twoFaceMultiplierSplit *
          QuadraticSqrt2.embFront QuadraticSqrt2.fundamentalUnit +
        QuadraticSqrt2.embBack QuadraticSqrt2.twoFaceMultiplierSplit *
          QuadraticSqrt2.embBack QuadraticSqrt2.fundamentalUnit) ∧
    (evalBranchedSheet sampleBranchedSheetPoly 4 2 = 29 ∧
      (evalBranchedSheet sampleBranchedSheetPoly 4 (Real.sqrt 4) +
        evalBranchedSheet sampleBranchedSheetPoly 4 (-Real.sqrt 4)) / 2 =
        sampleBranchedSheetPoly.p0.eval 4 ∧
      (evalBranchedSheet sampleBranchedSheetPoly 4 (Real.sqrt 4) -
        evalBranchedSheet sampleBranchedSheetPoly 4 (-Real.sqrt 4)) / (2 * Real.sqrt 4) =
        sampleBranchedSheetPoly.p1.eval 4 ∧
      evalBranchedSheet sampleBranchedSheetPoly 0 0 = sampleBranchedSheetPoly.p0.eval 0) := by
  have hunit_mul :
      QuadraticSqrt2.embFront QuadraticSqrt2.fundamentalUnit *
        QuadraticSqrt2.embBack QuadraticSqrt2.fundamentalUnit = 1 := by
    rw [QuadraticSqrt2.embFront_mul_embBack, QuadraticSqrt2.fundamentalUnit_norm]
    norm_num
  have hbounds := QuadraticSqrt2.twoFace_multiplier_split_bounds
  have htr := QuadraticSqrt2.adelic_trace_multiplier_transfer
    QuadraticSqrt2.twoFaceMultiplierSplit (fun _ : Unit => QuadraticSqrt2.fundamentalUnit) ()
  have heval : evalBranchedSheet sampleBranchedSheetPoly 4 2 = 29 := by
    simp [evalBranchedSheet, sampleBranchedSheetPoly]
    norm_num
  exact ⟨⟨QuadraticSqrt2.fundamentalUnit_norm,
      QuadraticSqrt2.fundamentalUnit_trace,
      hunit_mul, hbounds.1, hbounds.2, htr⟩,
    ⟨heval,
      branchedSheet_trace_recovery sampleBranchedSheetPoly 4,
      branchedSheet_diff_recovery sampleBranchedSheetPoly (by norm_num),
      branchedSheet_branch_collapse sampleBranchedSheetPoly⟩⟩

theorem m3_joint_erh_arithmetic_tensor_acceptance
    (Z : Matrix (Fin 2) (Fin 2) ℤ)
    (h00 : Z 0 0 % 2 = 1) (h11 : Z 1 1 % 2 = 1)
    (h01 : Z 0 1 % 2 = 0) (h10 : Z 1 0 % 2 = 0)
    (S : Finset Nat.Primes) (m : Nat.Primes → ℕ) {p : Nat.Primes}
    (hpS : p ∈ S) (hm : 0 < m p) :
    let Δ := primePowerProd S m
    let : Fact p.1.Prime := ⟨p.2⟩
    (colMatroid (hiddenDependenceMatrix (Δ : ℚ))).eRank = 2 ∧
    (colMatroid (hiddenDependenceMatrix (Δ : ZMod p.1))).eRank = 1 ∧
    (colMatroid (Z.map Int.cast : Matrix (Fin 2) (Fin 2) ℚ)).eRank = 2 ∧
    ((hiddenDependenceMatrix ((p.1 : ℤ) ^ 1)).map (Int.cast : ℤ → ℚ)).det = (p.1 : ℚ) ^ 1 ∧
    ((hiddenDependenceMatrix ((p.1 : ℤ) ^ 1)).map (Int.cast : ℤ → ZMod p.1)).det = 0 ∧
    InfoGeometry.Geometry.PlanarMeanWidth.meanWidth {triA, triB, triC}
        (Finset.insert_nonempty triA {triB, triC}) =
      (QuadraticSqrt2.fundamentalUnit.trace : ℝ) ∧
    sharedInfoCost {triA, triB, triC} (Finset.insert_nonempty triA {triB, triC}) 2 = 6 := by
  have h1 := primePowerProd_code_matroid_rank_and_cost_bridge S m hpS hm 0 1
  dsimp only at h1
  have h2 := adelic_two_error_tri345_transfer_bridge Z h00 h11 h01 h10 p.1 1 (by omega)
    QuadraticSqrt2.twoFaceMultiplierSplit QuadraticSqrt2.fundamentalUnit
    sampleBranchedSheetPoly 4
  dsimp only at h2
  exact ⟨h1.1, h1.2.1, h2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2⟩

theorem m3_shared_diagonal_and_vandermonde_acceptance
    {K ι α : Type*} [Field K] [NumberField K]
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty ι] [Nonempty α]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module K (M i)]
    (b : ∀ i, Module.Basis α K (M i)) {c : K} (hc : c ≠ 0)
    (lam T : QuadraticSqrt2) {q : ℚ} (hq : q ≠ 0) (S : Finset Nat.Primes)
    (hS : ∀ p : Nat.Primes, p ∉ S →
      padicValNat p.1 q.num.natAbs = 0 ∧ padicValNat p.1 q.den = 0)
    {n : ℕ} (W : Fin n → ℤ)
    (hdet : InfoGeometry.Canonical.VandermondeExclusionBridge.FiniteVandermondeExclusionWitness.determinant W ≠ 0) :
    projectiveLogHeight
        (c • fun p : ι → α => (_root_.Basis.piTensorProduct b).repr (sharedDiagonal (fun i => b i)) p) = 0 ∧
      ((lam * T).trace : ℝ) =
        QuadraticSqrt2.embFront lam * QuadraticSqrt2.embFront T +
          QuadraticSqrt2.embBack lam * QuadraticSqrt2.embBack T ∧
      |(q : ℝ)| * ∏ p ∈ S, (padicNorm p.1 q : ℝ) = 1 ∧
      ∑ p ∈ S, (primeFiberMultiplicity W p : ℝ) * Real.log (p.1 : ℝ) ≤
        Real.log ((InfoGeometry.Canonical.VandermondeExclusionBridge.FiniteVandermondeExclusionWitness.determinant W).natAbs : ℝ) := by
  have hsh := sharedDiagonal_projective_height_and_padic_bridge b hc lam T hq S hS
  have hvd := vandermonde_fiber_stepanov_log_bound W hdet S
  exact ⟨hsh.1, hsh.2.1, hsh.2.2, hvd⟩

end M3Acceptance

-- ============================================================================
-- Section 6: Explicit `#print axioms` on EVERY Public Declaration (M1–M3 + Tests)
-- ============================================================================

section AxiomPrints

-- M1: InfoGeometry.Spectral.TriangleAPBehrendBridge
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.behrendShell
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.IsThreeAPFree
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.behrendShell_parallelogram
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.behrendShell_isThreeAPFree
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.threeWire_apFree_collapse
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.behrendShell_threeWire_collapse
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.behrendShell_two_five_witness
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.diagonal_restricts_triangleAPTensor
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.diagonal_mem_triangleWireClosure
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.triangleDiagonal_value_le_wire
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.placementDiagonal
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.placementDiagonal_intersectingSubmodular
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.placementDiagonal_diminishingIncrements
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.oai_triangleAP_spectral_comparison
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.triangleDiagonal_placement_price_le_wire
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.triAE
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.triBE
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.triCE
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.dist_triAE_triBE
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.dist_triBE_triCE
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.dist_triCE_triAE
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.matrix2_noncomm_witness
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.gaussian_vs_planar_tri345_meanWidth
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.tri345_twoSitePrice_half_perimeter_eq_six
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.tri345_per_bit_cost_six_lt_seven
#print axioms InfoGeometry.Spectral.TriangleAPBehrendBridge.tri345_pow_two_cost_reduction

-- M2: InfoGeometry.Geometry.CrossingWireCAT0FlatBridge
#print axioms InfoGeometry.Geometry.CrossingWireCAT0FlatBridge.IsCAT0
#print axioms InfoGeometry.Geometry.CrossingWireCAT0FlatBridge.IsCAT0FourPoint
#print axioms InfoGeometry.Geometry.CrossingWireCAT0FlatBridge.isCAT0FourPoint_of_isCAT0
#print axioms InfoGeometry.Geometry.CrossingWireCAT0FlatBridge.euclidean_lineMap_dist_sq
#print axioms InfoGeometry.Geometry.CrossingWireCAT0FlatBridge.euclidean_isCAT0
#print axioms InfoGeometry.Geometry.CrossingWireCAT0FlatBridge.euclidean_isCAT0FourPoint
#print axioms InfoGeometry.Geometry.CrossingWireCAT0FlatBridge.euclideanSpace_isCAT0
#print axioms InfoGeometry.Geometry.CrossingWireCAT0FlatBridge.euclideanSpace_isCAT0FourPoint
#print axioms InfoGeometry.Geometry.CrossingWireCAT0FlatBridge.isCAT0_eq_fraction_point
#print axioms InfoGeometry.Geometry.CrossingWireCAT0FlatBridge.isCAT0_patch_strongConvexOn_dist_sq
#print axioms InfoGeometry.Geometry.CrossingWireCAT0FlatBridge.isCAT0_patch_convexOn_sq_distance_sub_norm_sq
#print axioms InfoGeometry.Geometry.CrossingWireCAT0FlatBridge.convex_coordinateCube
#print axioms InfoGeometry.Geometry.CrossingWireCAT0FlatBridge.isCAT0_coordinateCube_one_bridge
#print axioms InfoGeometry.Geometry.CrossingWireCAT0FlatBridge.crossing_circle_rate_tradeoff
#print axioms InfoGeometry.Geometry.CrossingWireCAT0FlatBridge.crossing_circle_rate_two_tradeoff
#print axioms InfoGeometry.Geometry.CrossingWireCAT0FlatBridge.crossing_circle_rate_five_tradeoff
#print axioms InfoGeometry.Geometry.CrossingWireCAT0FlatBridge.pointTensor_twoSitePrice_lineMap
#print axioms InfoGeometry.Geometry.CrossingWireCAT0FlatBridge.pointTensor_twoSitePrice_lineMap_sq
#print axioms InfoGeometry.Geometry.CrossingWireCAT0FlatBridge.crossing_pointTensor_network_cost_le
#print axioms InfoGeometry.Geometry.CrossingWireCAT0FlatBridge.crossing_pointTensor_segment_network_cost_le
#print axioms InfoGeometry.Geometry.CrossingWireCAT0FlatBridge.pointTensor_twoSitePrice_euclideanSpace_two_unitDir
#print axioms InfoGeometry.Geometry.CrossingWireCAT0FlatBridge.pointTensor_twoSitePrice_euclideanSpace_two_eq_meanWidth
#print axioms InfoGeometry.Geometry.CrossingWireCAT0FlatBridge.crossing_pointTensor_planarMeanWidth_network_cost_le

-- M3: InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.cutLeft
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.cutRight
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.movingCut_rank_sum_ge
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.code_matrixPrice_eq
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.cutLeft_matrixPrice_le
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.cutRight_matrixPrice_le
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.movingCut_matrixPrice_log_bound
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.movingCut_matrixPrice_add_le_of_two_le
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.basisMinorMatrix
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.hasBasisMinor
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.hasBasisMinor_rank_eq
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.basisMinor_matrixPrice_eq
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.colIndep
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.colMatroid
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.colMatroid_e_eq
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.colMatroid_indep_iff
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.colMatroid_isBase_ncard_eq_rank
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.colMatroid_eRank_eq_rank
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.hasBasisMinor_iff_isBase
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.exists_basisMinor_of_rank_eq
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.zero_re
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.zero_im
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.one_re
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.one_im
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.add_re
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.add_im
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.neg_re
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.neg_im
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.sub_re
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.sub_im
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.mul_re
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.mul_im
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.conj
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.trace
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.norm
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.embFront
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.embBack
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.embFront_add_embBack
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.embFront_mul_embBack
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.fundamentalUnit
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.fundamentalUnit_norm
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.fundamentalUnit_trace
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.adelic_trace_multiplier_transfer
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.twoFace_isolation_identity
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.twoFaceMultiplierSplit
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.QuadraticSqrt2.twoFace_multiplier_split_bounds
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.BranchedSheetPoly
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.sampleBranchedSheetPoly
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.evalBranchedSheet
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.branchedSheet_root_sq
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.branchedSheet_trace_recovery
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.branchedSheet_diff_recovery
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.branchedSheet_branch_collapse
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.sharedDiagonal_projective_height_and_padic_bridge
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.primePowerProd_code_matroid_rank_and_cost_bridge
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.primeFiberMultiplicity
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.vandermonde_fiber_stepanov_log_bound
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.adelic_two_error_tri345_transfer_bridge
#print axioms InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge.codeMatroid_matrix2_noncomm_witness

-- Acceptance test theorems in this suite
#print axioms t16_matrix2_real_noncomm
#print axioms t16_matrix2_rat_noncomm
#print axioms t16_matrix2_int_noncomm
#print axioms m1_behrend_ap_free_acceptance
#print axioms m1_oai_submodularity_and_cost_drop_acceptance
#print axioms m2_cat0_all_dimensions_and_cube_acceptance
#print axioms m2_crossing_tradeoffs_and_flat_prices_acceptance
#print axioms m3_linear_code_matroid_and_moving_cut_acceptance
#print axioms m3_adelic_sqrt2_and_branched_sheet_acceptance
#print axioms m3_joint_erh_arithmetic_tensor_acceptance
#print axioms m3_shared_diagonal_and_vandermonde_acceptance

end AxiomPrints

end EuclideanArithmeticTensorBridgesTests

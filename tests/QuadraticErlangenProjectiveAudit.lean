/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.CliffordQuadraticMomentumLeaves
import InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling
import InfoGeometry.Projective.OperatorProjectiveLineRiccati
import InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry
import InfoGeometry.Canonical.SouriauMassieuSiegelKMSLift
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
Audit all five modules (`CliffordQuadraticMomentumLeaves`, `OperatorErlangenFierzRecoupling`,
`OperatorProjectiveLineRiccati`, `OperatorHerglotzPetzPuncturedGeometry`,
`SouriauMassieuSiegelKMSLift`) to confirm every declaration uses only the permitted
foundational rules (`propext`, `Classical.choice`, `Quot.sound`) with no `isUnsafe` or
`isPartial` constants, and run cross-pillar black-box integration checks across M1–M5.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `InfoGeometry.Clifford.CliffordQuadraticMomentumLeaves,
    `InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling,
    `InfoGeometry.Projective.OperatorProjectiveLineRiccati,
    `InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry,
    `InfoGeometry.Canonical.SouriauMassieuSiegelKMSLift]
  let commandOnly : Array Name := #[]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Selected module not imported: {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut ownerCounts : NameMap Nat := {}
  let mut allAxioms : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !targets.contains owner then continue
    if info.isUnsafe || info.isPartial then
      throwError "Disallowed isUnsafe or isPartial declaration in reviewed module: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed foundational dependency {ax} in {name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    count := count + 1
    ownerCounts := ownerCounts.insert owner ((ownerCounts.find? owner).getD 0 + 1)
    logInfo m!"AUDIT_DECL: {owner}: {name}"
  for target in targets do
    let moduleCount := (ownerCounts.find? target).getD 0
    logInfo m!"AUDIT_MODULE_COUNT: {target}: {moduleCount}"
    if commandOnly.contains target then
      if moduleCount != 0 then
        throwError "Command-only module owns declarations: {target}"
      logInfo m!"AUDIT_COMMAND_MODULE: {target}"
    else
      if moduleCount == 0 then
        throwError "No declarations audited in reviewed module: {target}"
      logInfo m!"AUDIT_MODULE: {target}"
  if count == 0 then throwError "No declarations audited"
  logInfo m!"AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"
  logInfo m!"AUDIT_COUNT: {count}"

/-! ## Black-Box Cross-Pillar Integration Checks -/

section CrossPillarChecks

open Matrix
open scoped ComplexOrder

/-- M1 + M2: Spinor density projection cancels `±1` signs, agrees with `rankOneOp`, and
has zero Fierz defect when normalized. -/
example {n : ℕ} (ψ : Fin n → ℂ) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    InfoGeometry.Clifford.CliffordQuadraticMomentumLeaves.densityProj (-ψ) =
      InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling.rankOneOp ψ ∧
    InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling.fierzDefect
      (InfoGeometry.Clifford.CliffordQuadraticMomentumLeaves.densityProj ψ) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [InfoGeometry.Clifford.CliffordQuadraticMomentumLeaves.densityProj_neg]
    rfl
  · rw [InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling.fierzDefect_eq_zero_iff]
    exact InfoGeometry.Clifford.CliffordQuadraticMomentumLeaves.densityProj_isIdempotent_of_norm_one
      hnorm

/-- M1 + M2: Leaf-crossing symmetric boost purity coexists with outer factor-swap
automorphisms and non-2-positive matrix transposition. -/
example (t : ℝ) (ht : t ≠ 0) :
    1 / 2 < (InfoGeometry.Clifford.PhaseBoostPrimeParity.boostState t *
      InfoGeometry.Clifford.PhaseBoostPrimeParity.boostState t).trace ∧
    (¬ ∃ u : (InfoGeometry.Clifford.RealDiracMassExtensions.Mat2R ×
        InfoGeometry.Clifford.RealDiracMassExtensions.Mat2R)ˣ,
      InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling.swapFactorEquiv =
        InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling.innerAlgEquiv (R := ℝ) u) ∧
    (¬ InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling.IsMatrix2Positive
      (n := 2) Matrix.transpose) :=
  ⟨InfoGeometry.Clifford.CliffordQuadraticMomentumLeaves.boostState_purity_strict_leaf_crossing ht,
   InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling.outer_automorphism_exists,
   InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling.transpose_not_2_positive⟩

/-- M2 + M3: Projective graph projectors (`graphProj`, `hermGraphProj`, and globally smooth
`conjugatedGraphProj`) have vanishing Fierz idempotence defect. -/
example (H : Matrix (Fin 2) (Fin 2) ℂ) (Z Z₀ : ℂ) (t : ℝ) (hU : IsUnit (1 + star Z * Z)) :
    InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling.fierzDefect
        (InfoGeometry.Projective.OperatorProjectiveLineRiccati.graphProj Z) = 0 ∧
      InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling.fierzDefect
        (InfoGeometry.Projective.OperatorProjectiveLineRiccati.hermGraphProj Z) = 0 ∧
      InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling.fierzDefect
        (InfoGeometry.Projective.OperatorProjectiveLineRiccati.conjugatedGraphProj H Z₀ t) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling.fierzDefect_eq_zero_iff]
    exact InfoGeometry.Projective.OperatorProjectiveLineRiccati.graphProj_isIdempotent Z
  · rw [InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling.fierzDefect_eq_zero_iff]
    exact InfoGeometry.Projective.OperatorProjectiveLineRiccati.hermGraphProj_idem Z hU
  · rw [InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling.fierzDefect_eq_zero_iff]
    exact InfoGeometry.Projective.OperatorProjectiveLineRiccati.smooth_conjugated_graphProj_idem
      H Z₀ t

/-- M3 + M4: Hyperbolic `sigmaX` Riccati flow at modular parameter `K / 2` reproduces the
Petz SLD modular tangent `(1 - exp (-K)) / (1 + exp (-K))`. -/
example (K : ℝ) :
    ((InfoGeometry.Projective.OperatorProjectiveLineRiccati.lieFlow2
        InfoGeometry.Clifford.RealDiracMassExtensions.sigmaX (K / 2) *ᵥ ![0, 1]) 0 *
      Ring.inverse
        ((InfoGeometry.Projective.OperatorProjectiveLineRiccati.lieFlow2
          InfoGeometry.Clifford.RealDiracMassExtensions.sigmaX (K / 2) *ᵥ ![0, 1]) 1)) =
      (1 - Real.exp (-K)) / (1 + Real.exp (-K)) := by
  have h1 :=
    (InfoGeometry.Projective.OperatorProjectiveLineRiccati.riccati_hyperbolic_tanh_global (K / 2)).1
  have h2 :=
    (InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry.petzSLD_modular_tanh K).1
  exact h1.trans h2.symm

/-- M3 + M4 + M5: Siegel tube points embed via projective right rays into the Herglotz–Cayley
unit disk with positive-definite imaginary part and strict contraction defect. -/
example {n : ℕ} (Ω : InfoGeometry.Geometry.Cartan.RealSiegelSpace n) :
    InfoGeometry.Projective.OperatorProjectiveLineRiccati.rightRay
        (InfoGeometry.Canonical.SouriauMassieuSiegelKMSLift.siegelTubeProj1 Ω).1
        (InfoGeometry.Canonical.SouriauMassieuSiegelKMSLift.siegelTubeProj1 Ω).2 =
      InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry.cayleyUpperToDisk
        (InfoGeometry.Geometry.SiegelSplitCliffordBridge.siegelMat Ω) ∧
    (InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry.herglotzImagPart
      (InfoGeometry.Geometry.SiegelSplitCliffordBridge.siegelMat Ω)).PosDef := by
  refine ⟨?_, ?_⟩
  · exact InfoGeometry.Canonical.SouriauMassieuSiegelKMSLift.siegelTubeProj1_rightRay Ω
  · rw [InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry.herglotz_posDef_iff_contraction
      _ (InfoGeometry.Canonical.SouriauMassieuSiegelKMSLift.siegelMat_add_I_isUnit Ω)]
    exact InfoGeometry.Canonical.SouriauMassieuSiegelKMSLift.siegel_tube_cayley_strict_contraction Ω

/-- M4 + M5: Gibbs density states from `CartanSouriauMassieu.Family` satisfy the Petz KMB
weight relation and monotone ordering alongside exact KMB–Souriau covariance lifting. -/
example {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (F : InfoGeometry.Algebraic.CartanSouriauMassieu.Family ι) (β : Fin 2 → ℝ) (i j : ι) :
    let rho := InfoGeometry.Canonical.SouriauMassieuSiegelKMSLift.gibbsDensityState F β
    let r := rho.eigenvalues i / rho.eigenvalues j
    rho.bkmWeight i j = rho.eigenvalues j *
        InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry.petzKMB r ∧
      InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry.petzHarmonic r ≤
        InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry.petzKMB r ∧
      InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry.petzKMB r ≤
        InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry.petzSLD r := by
  intro rho r
  have hr : 0 < r := div_pos (rho.p_pos i) (rho.p_pos j)
  exact ⟨InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry.bkmWeight_eq_petzKMB rho i j,
    InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry.petz_monotone_ordering hr⟩

/-! ### Key Public Declaration Surface Checks (M1–M5) -/

#check InfoGeometry.Clifford.CliffordQuadraticMomentumLeaves.clifford_product_metric_bivector_split
#check InfoGeometry.Clifford.CliffordQuadraticMomentumLeaves.bivector_vector_lie_action
#check InfoGeometry.Clifford.CliffordQuadraticMomentumLeaves.bivector_commutator_orthogonal
#check InfoGeometry.Clifford.CliffordQuadraticMomentumLeaves.densityProj_unitary_equivariant
#check InfoGeometry.Clifford.CliffordQuadraticMomentumLeaves.unitary_diag_orbit_entropy_invariant
#check InfoGeometry.Clifford.CliffordQuadraticMomentumLeaves.liePoissonBracket_casimir_zero
#check InfoGeometry.Clifford.CliffordQuadraticMomentumLeaves.cliffordMetriplectic_nontrivial_split

#check InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling.mat2_transpose_not_inner
#check InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling.diagConditionalExpectation
#check InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling.complexConjCovariantRep
#check InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling.transpose_isMatrixPositive
#check InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling.fierzDefect_binary_mixture
#check InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling.swapMatrix4_eq_pauli_fierz_completeness
#check InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling.gellMann_fierz_swap_link
#check InfoGeometry.OperatorAlgebra.OperatorErlangenFierzRecoupling.isingRecouplingF_involution

#check InfoGeometry.Projective.OperatorProjectiveLineRiccati.handed_rays_distinct_mat2
#check InfoGeometry.Projective.OperatorProjectiveLineRiccati.opMobius_mul
#check InfoGeometry.Projective.OperatorProjectiveLineRiccati.cayley_invCayley
#check InfoGeometry.Projective.OperatorProjectiveLineRiccati.invCayley_cayley
#check InfoGeometry.Projective.OperatorProjectiveLineRiccati.exp_flow_projects_to_bimodal_riccati
#check InfoGeometry.Projective.OperatorProjectiveLineRiccati.riccati_logistic_global
#check InfoGeometry.Projective.OperatorProjectiveLineRiccati.graphProj_plucker_link
#check InfoGeometry.Projective.OperatorProjectiveLineRiccati.opCrossRatio_mobius_gauge_covariant
#check InfoGeometry.Projective.OperatorProjectiveLineRiccati.trace_opCrossRatio_mobius_invariant
#check InfoGeometry.Projective.OperatorProjectiveLineRiccati.backwardShift_mul_unilateralShift
#check InfoGeometry.Projective.OperatorProjectiveLineRiccati.unilateralShift_no_right_inverse

#check InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry.cayley_disk_defect_identity
#check InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry.cayleyShilovEquiv
#check InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry.discreteResolvent_kramers_kronig_split
#check InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry.pauliParityOnsagerSystem
#check InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry.kms_fdt_tanh_coth_reciprocity
#check InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry.rieszTwoState_idempotent_orthogonal
#check InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry.kato_two_pi_swap_four_pi_monodromy
#check InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry.desargues_collinear
#check InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry.pappus_mat2R_countermodel
#check InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry.leftProjectiveIncidence_iff_op
#check InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry.ternarySoftmax_mem_simplex_interior
#check InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry.gl3_exp_flow_riccati
#check InfoGeometry.Canonical.OperatorHerglotzPetzPuncturedGeometry.ternary_replicator_ode

#check InfoGeometry.Canonical.SouriauMassieuSiegelKMSLift.souriauTwoCocycle_jacobi
#check InfoGeometry.Canonical.SouriauMassieuSiegelKMSLift.abelianTwoCocycle_not_exact
#check InfoGeometry.Canonical.SouriauMassieuSiegelKMSLift.matrixTempCone_smul
#check InfoGeometry.Canonical.SouriauMassieuSiegelKMSLift.matrixTempCone_add
#check InfoGeometry.Canonical.SouriauMassieuSiegelKMSLift.neg_second_deriv_massieuNegLogZ_ray_eq_covariance
#check InfoGeometry.Canonical.SouriauMassieuSiegelKMSLift.fisherSouriauHessian_posDef_of_separatesDirections
#check InfoGeometry.Canonical.SouriauMassieuSiegelKMSLift.souriau_legendre_entropy_affine_invariant
#check InfoGeometry.Canonical.SouriauMassieuSiegelKMSLift.kmb_centeredCharge_real_lift
#check InfoGeometry.Canonical.SouriauMassieuSiegelKMSLift.kmb_lift_posDef_on_matrix
#check InfoGeometry.Canonical.SouriauMassieuSiegelKMSLift.finite_kms_2pi_beta_witness

end CrossPillarChecks

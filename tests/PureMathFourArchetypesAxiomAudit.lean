/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import «InfoGeometry».«PureMath».«IndexKHyperpowerFittingBridge»
import «InfoGeometry».«PureMath».«DikinBirkhoffSymmetricConeBridge»
import «InfoGeometry».«PureMath».«SONNKStepNilradicalKillingIsotropy»
import «InfoGeometry».«PureMath».«FiveGradedDoubleCopyBracketBridge»
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# PureMath Four Archetypes Families Axiom Audit

Fail-closed axiom, safety, and signature audit across the 4 pure-mathematics complement modules:
1. `InfoGeometry.PureMath.IndexKHyperpowerFittingBridge`
2. `InfoGeometry.PureMath.DikinBirkhoffSymmetricConeBridge`
3. `InfoGeometry.PureMath.SONNKStepNilradicalKillingIsotropy`
4. `InfoGeometry.PureMath.FiveGradedDoubleCopyBracketBridge`

Verifies:
- Every declaration across all 4 modules has zero `unsafe` / `partial` definitions,
  non-zero audited declaration counts, and depends solely on
  `[propext, Classical.choice, Quot.sound]`.
- Compile-time type-signature checks (`example`) and `#print axioms` checks on the
  key theorems and concrete non-commuting / non-normal witnesses from each module.
-/

set_option autoImplicit false

open Lean Elab Command

-- ============================================================================
-- Section 1: Module-Wide Axiom & Safety Audit
-- ============================================================================

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `«InfoGeometry».«PureMath».«IndexKHyperpowerFittingBridge»,
    `«InfoGeometry».«PureMath».«DikinBirkhoffSymmetricConeBridge»,
    `«InfoGeometry».«PureMath».«SONNKStepNilradicalKillingIsotropy»,
    `«InfoGeometry».«PureMath».«FiveGradedDoubleCopyBracketBridge»
  ]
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
    let isCompilerCtorIdxImpl := !info.isAxiom && match name with
      | .str (.str _ "ctorIdx") "_impl" => name.isInternalDetail
      | _ => false
    let isUnsafeRec := !info.isAxiom && name.isInternalDetail && name.toString.endsWith "_unsafe_rec"
    if isCompilerCtorIdxImpl || isUnsafeRec then continue
    if info.isUnsafe || info.isPartial then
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
    logInfo m!"AUDIT_MODULE_COUNT: {target}: {moduleCount}"
    if moduleCount == 0 then
      throwError "No declarations audited in reviewed module: {target}"
    logInfo m!"AUDIT_MODULE: {target}"
  if count == 0 then throwError "No declarations audited"
  logInfo m!"AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"
  logInfo m!"AUDIT_COUNT: {count}"

-- ============================================================================
-- Section 2: Compile-Time Signature Checks & `#print axioms`
-- ============================================================================

section AuditFamilyA

open InfoGeometry.PureMath.IndexKHyperpowerFittingBridge
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Canonical.Drazin.IsDrazinInverse
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.Singular.DrazinFittingLawvereSchulzBridge
open InfoGeometry.Synthesis.GoldstoneSchulzOzakiDikinBridge

example {𝕜 R : Type*} [CommRing 𝕜] [Ring R] [Algebra 𝕜 R] [StarRing R]
    {M D : R} {k : ℕ} (hD : IsDrazinInverse M D k) (α : 𝕜) :
    obliqueStarSeedMk M α k * complementaryProjection M D = 0 :=
  obliqueStarSeedMk_mul_Q_eq_zero hD α

example {𝕜 R : Type*} [CommRing 𝕜] [Ring R] [Algebra 𝕜 R] [StarRing R]
    (p : ℕ) {M D : R} {k : ℕ} (hD : IsDrazinInverse M D k) (α : 𝕜) (m : ℕ) :
    hyperpowerIter p M (obliqueStarSeedMk M α k) m * complementaryProjection M D = 0 :=
  hyperpowerIter_obliqueStarSeedMk_mul_Q_eq_zero p hD α m

example {𝕜 R : Type*} [CommRing 𝕜] [Ring R] [Algebra 𝕜 R]
    (p : ℕ) (hp : 1 ≤ p) {M D : R} {k : ℕ} (hD : IsDrazinInverse M D k) (α : 𝕜) (m : ℕ) :
    projection M D - M * hyperpowerIter p M (seedMk M α k) m =
      (projection M D - M * seedMk M α k) ^ (p ^ m) :=
  hyperpowerIter_seedMk_core_residual_pow p hp hD α m

example {R : Type*} [Ring R] {M D X : R} {k : ℕ}
    (hk : 1 ≤ k) (hD : IsDrazinInverse M D k)
    (hXQ : X * complementaryProjection M D = 0) :=
  direct_indexK_lift_theorem hk hD hXQ

example {R : Type*} [Ring R] (p : ℕ) {A D G : R} {k steps : ℕ}
    (hD : IsDrazinInverse A D k) :
    clineHyperpowerLift p A G k steps - D =
      D ^ (k + 1) *
        (-((1 - A ^ (2 * k + 1) * G) ^ (p ^ steps) * A ^ (2 * k + 1))) *
          D ^ (k + 1) :=
  clineHyperpowerLift_error_residual p hD

example {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {T : Module.End K V} (DF : DrazinFittingDecomposition T)
    (p : ℕ) (hp : 1 ≤ p) (α : K) (G : Module.End K V) (m : ℕ) :=
  indexK_fitting_colimit_hyperpower_cline_unification DF p hp α G m

example : IsDrazinInverse witnessM3 witnessD3 3 :=
  witnessM3_isDrazinInverse

example := witnessM3_radical_strict_index3

example (p : ℕ) (α : ℝ) (m : ℕ) :=
  witnessM3Oblique_hyperpower_annihilation p α m

#print axioms InfoGeometry.PureMath.IndexKHyperpowerFittingBridge.obliqueStarSeedMk_mul_Q_eq_zero
#print axioms InfoGeometry.PureMath.IndexKHyperpowerFittingBridge.hyperpowerIter_obliqueStarSeedMk_mul_Q_eq_zero
#print axioms InfoGeometry.PureMath.IndexKHyperpowerFittingBridge.hyperpowerIter_seedMk_core_residual_pow
#print axioms InfoGeometry.PureMath.IndexKHyperpowerFittingBridge.direct_indexK_lift_theorem
#print axioms InfoGeometry.PureMath.IndexKHyperpowerFittingBridge.clineHyperpowerLift_error_residual
#print axioms InfoGeometry.PureMath.IndexKHyperpowerFittingBridge.indexK_fitting_colimit_hyperpower_cline_unification
#print axioms InfoGeometry.PureMath.IndexKHyperpowerFittingBridge.witnessM3_isDrazinInverse
#print axioms InfoGeometry.PureMath.IndexKHyperpowerFittingBridge.witnessM3_radical_strict_index3
#print axioms InfoGeometry.PureMath.IndexKHyperpowerFittingBridge.witnessM3Oblique_hyperpower_annihilation

end AuditFamilyA

section AuditFamilyB

open scoped MatrixOrder Matrix.Norms.L2Operator
open InfoGeometry.PureMath.DikinBirkhoffSymmetricConeBridge
open InfoGeometry.Projective.GeneralHilbertConeMetric
open InfoGeometry.Erlangen.BirkhoffHilbertConeMetric
open InfoGeometry.Erlangen.ThompsonSymmetricConeMetric
open InfoGeometry.PureMath.SelfConcordantConeContraction
open InfoGeometry.Convex.NemirovskiConicDualityDikin

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : ProperCone ℝ E) (hC : C.toPointedCone.toConvexCone.Salient) [Nontrivial E]
    {P Q : E} (hP : P ∈ interior (C : Set E)) (hQ : Q ∈ interior (C : Set E))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hlo : coneLE C ((1 - r) • P) Q) (hhi : coneLE C Q ((1 + r) • P)) :=
  properCone_sandwich_metric_bounds C hC hP hQ hr0 hr1 hlo hhi

example {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    realInvSqrt B = invSqrtMat B :=
  realInvSqrt_eq_invSqrtMat B

example {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.PosDef) (hB_symm : B.IsSymm)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hdikin : ‖normalizedSymmMat B (A - B)‖ ≤ r) :=
  symm_psd_cone_dikin_thompson_and_hessian_bounds hA hB hB_symm hr0 hr1 hdikin

example {X : SymmMatrix 2} (hX : X ∈ symmPSDCone 2) :=
  krausMap2_loewner_trace_sandwich hX

example {X Y : SymmMatrix 2}
    (hX : X ∈ interior (symmPSDCone 2 : Set (SymmMatrix 2)))
    (hY : Y ∈ interior (symmPSDCone 2 : Set (SymmMatrix 2))) :
    birkhoffHilbertMetric (symmPSDCone 2) (krausMap2 X) (krausMap2 Y) ≤
      (7 / 9 : ℝ) * birkhoffHilbertMetric (symmPSDCone 2) X Y ∧
      krausA1 * krausA2 ≠ krausA2 * krausA1 :=
  krausMap2_birkhoff_contraction hX hY

#print axioms InfoGeometry.PureMath.DikinBirkhoffSymmetricConeBridge.properCone_sandwich_metric_bounds
#print axioms InfoGeometry.PureMath.DikinBirkhoffSymmetricConeBridge.realInvSqrt_eq_invSqrtMat
#print axioms InfoGeometry.PureMath.DikinBirkhoffSymmetricConeBridge.symm_psd_cone_dikin_thompson_and_hessian_bounds
#print axioms InfoGeometry.PureMath.DikinBirkhoffSymmetricConeBridge.krausMap2_loewner_trace_sandwich
#print axioms InfoGeometry.PureMath.DikinBirkhoffSymmetricConeBridge.krausMap2_birkhoff_contraction

end AuditFamilyB

section AuditFamilyC

open InfoGeometry.PureMath.SONNKStepNilradicalKillingIsotropy
open InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT

example (N : ℕ) := soNNLieAlg_distinct_from_clifford_soNN N

example (N : ℕ) (Z X Y : soNNLieAlg N) := soNNTraceForm_ad_invariant N Z X Y

example (N : ℕ) (g : SplitOrthogonalR N) (X Y : soNNLieAlg N) :=
  soNNTraceForm_group_invariant N g X Y

example {N : ℕ} (D : soNNLieAlg N) {X Y : soNNLieAlg N}
    (hX : X ∈ soNNPositiveNilradical N D) (hY : Y ∈ soNNPositiveNilradical N D) :
    soNNTraceForm N X Y = 0 :=
  soNNPositiveNilradical_isotropic D hX hY

example {N : ℕ} (D : soNNLieAlg N) (k : ℕ)
    (hcutoff : ∀ w : ℤ, (k : ℤ) < w → soNNGradeSpace N D w = ⊥)
    (xs : List (soNNLieAlg N)) (Y : soNNLieAlg N)
    (hlen : k ≤ xs.length)
    (hxs : ∀ X ∈ xs, X ∈ soNNPositiveNilradical N D)
    (hY : Y ∈ soNNPositiveNilradical N D) :
    nestedBracket xs Y = 0 :=
  soNNPositiveNilradical_kStep_nilpotent D k hcutoff xs Y hlen hxs hY

example := so33_bracket_X1_Y1_eq_Z2

example (U₁ U₂ U₃ : soNNLieAlg 3)
    (hU₁ : U₁ ∈ soNNPositiveNilradical 3 D33)
    (hU₂ : U₂ ∈ soNNPositiveNilradical 3 D33)
    (hU₃ : U₃ ∈ soNNPositiveNilradical 3 D33) :=
  so33_positive_nilradical_two_step_nilpotent U₁ U₂ U₃ hU₁ hU₂ hU₃

example := so33_nilradical_witness_isotropy_and_duality

#print axioms InfoGeometry.PureMath.SONNKStepNilradicalKillingIsotropy.soNNLieAlg_distinct_from_clifford_soNN
#print axioms InfoGeometry.PureMath.SONNKStepNilradicalKillingIsotropy.soNNTraceForm_ad_invariant
#print axioms InfoGeometry.PureMath.SONNKStepNilradicalKillingIsotropy.soNNTraceForm_group_invariant
#print axioms InfoGeometry.PureMath.SONNKStepNilradicalKillingIsotropy.soNNPositiveNilradical_isotropic
#print axioms InfoGeometry.PureMath.SONNKStepNilradicalKillingIsotropy.soNNPositiveNilradical_kStep_nilpotent
#print axioms InfoGeometry.PureMath.SONNKStepNilradicalKillingIsotropy.so33_bracket_X1_Y1_eq_Z2
#print axioms InfoGeometry.PureMath.SONNKStepNilradicalKillingIsotropy.so33_positive_nilradical_two_step_nilpotent
#print axioms InfoGeometry.PureMath.SONNKStepNilradicalKillingIsotropy.so33_nilradical_witness_isotropy_and_duality

end AuditFamilyC

section AuditFamilyD

open InfoGeometry.PureMath.FiveGradedDoubleCopyBracketBridge
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.SuperGrassmannian.TripotentFrameHomogeneousOrbit
open InfoGeometry.Quantum.DoubleCopyBridge
open InfoGeometry.Krein

example {A : Type*} [Ring A] (F : TripotentFrame A) (X Y : A) :
    gradeP1LieBracket F X Y = F.gradeP2 (X * F.P0 * Y - Y * F.P0 * X) :=
  gradeP1LieBracket_eq_gradeP2 F X Y

example {A : Type*} [Ring A] (F : TripotentFrame A) (X Y : A) :
    gradeP1DoubleCopy F X Y = F.gradeP2 (X * F.P0 * Y + Y * F.P0 * X) :=
  gradeP1DoubleCopy_eq_gradeP2 F X Y

example {A : Type*} [Ring A] (F : TripotentFrame A) (X Y : A) :
    2 * (F.gradeP1 X * F.gradeP1 Y) =
      gradeP1DoubleCopy F X Y + gradeP1LieBracket F X Y :=
  gradeP1_channel_identity F X Y

example {A : Type*} [Ring A] (F : TripotentFrame A) (X Y Z : A) :=
  gradeP1_brackets_closure_and_nilpotency F X Y Z

example {A : Type*} [Ring A] (g : Aˣ) (F : TripotentFrame A) (X Y : A) :=
  gradeP1LieBracket_conjugateFrame g F X Y

example {A : Type*} [Ring A] (g : Aˣ) (F : TripotentFrame A) (X Y : A) :=
  gradeP1DoubleCopy_conjugateFrame g F X Y

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] (e : E →L[ℝ] E) (he : e.comp e = e)
    (A1 A2 : GaugeField E)
    (hA1 : (doubledTripotentFrame e he).gradeP1 A1.field = A1.field)
    (hA2 : (doubledTripotentFrame e he).gradeP1 A2.field = A2.field) :
    doubleCopyGravityOp A1 A2 =
      gradeP1DoubleCopy (doubledTripotentFrame e he) A1.field A2.field ∧
    (doubledTripotentFrame e he).gradeP2 (doubleCopyGravityOp A1 A2) =
      doubleCopyGravityOp A1 A2 :=
  doubledTripotentFrame_doubleCopyGravityOp e he A1 A2 hA1 hA2

example := mat3_noncomm_and_nonzero_brackets

#print axioms InfoGeometry.PureMath.FiveGradedDoubleCopyBracketBridge.gradeP1LieBracket_eq_gradeP2
#print axioms InfoGeometry.PureMath.FiveGradedDoubleCopyBracketBridge.gradeP1DoubleCopy_eq_gradeP2
#print axioms InfoGeometry.PureMath.FiveGradedDoubleCopyBracketBridge.gradeP1_channel_identity
#print axioms InfoGeometry.PureMath.FiveGradedDoubleCopyBracketBridge.gradeP1_brackets_closure_and_nilpotency
#print axioms InfoGeometry.PureMath.FiveGradedDoubleCopyBracketBridge.gradeP1LieBracket_conjugateFrame
#print axioms InfoGeometry.PureMath.FiveGradedDoubleCopyBracketBridge.gradeP1DoubleCopy_conjugateFrame
#print axioms InfoGeometry.PureMath.FiveGradedDoubleCopyBracketBridge.doubleCopyGravityOp_eq_gradeP1DoubleCopy_of_aligned
#print axioms InfoGeometry.PureMath.FiveGradedDoubleCopyBracketBridge.doubledTripotentFrame_doubleCopyGravityOp
#print axioms InfoGeometry.PureMath.FiveGradedDoubleCopyBracketBridge.mat3_noncomm_and_nonzero_brackets

end AuditFamilyD

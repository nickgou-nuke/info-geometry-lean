/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.FreedProjectiveAnomalyBridge
import InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge
import InfoGeometry.Topology.TwistedKTheoryAndOrientifolds
import InfoGeometry.Canonical.DeterminantLineBundleBridge
import InfoGeometry.Canonical.ProjectiveFoundation
import InfoGeometry.Canonical.FiniteDetLineCocycleBridge
import InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge
import InfoGeometry.Twistor.ProjectiveNullConfigurationDeckMonodromy
import InfoGeometry.Volume.FunctorialCocycleCalculus
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Black-Box Acceptance Tests: Freed, Projective Counting, `G/H` Homogeneous Spaces & Determinant/Berezinian Cocycles

Independent black-box acceptance suite verifying:
1. Programmatic `Lean.collectAxioms` and safety audit across all 9 owner modules,
   confirming zero `unsafe`/`partial` declarations and all axioms strictly within
   `[propext, Classical.choice, Quot.sound]`.
2. Trap T16 non-commutativity witnesses across `ℝ` and `ℂ` matrix carriers.
3. Black-box behavioral checks across R2.1–R2.3 and native `CategoryTheory` bridges:
   - R2.1: `rayTransitionProb` scaling invariance for non-unit `c : ℂˣ`,
     `normTwoCocycleToH2_eq_zero_iff_splitting`, `centralExtensionEquivFreed`,
     `projectiveSpinorBloch`, `projectiveMajoranaZeroSet_vietaKet_iff`,
     `diabolicalDoubleCover`, `unorderedConfigurationExchangeSignHom`,
     `nullProjective_ray_invariant`.
   - R2.2: `AssociatedBundle` (`X_T = T ×_H X`), `FunctorialDescent` (`α ≅ π ⋙ β`),
     `isDoubleCoverTrivial_iff_natIso`, `upq_quotient_isHomogeneousSpace`,
     `upqFierzProjector_right_H_invariant`, `upq_quillenSection_H_multiplier`,
     `upqDetLineFunctor`, `osp_quotient_isHomogeneousSpace`,
     `ospBaseComplexStruct_right_H_invariant`,
     `ospComplexFierzProjector_right_H_invariant`, `ospBerezinianLineFunctor`.
   - R2.3: `tauSection_vs_quillen_horizon`, `kreinUnitaryNormTwoCocycle_eq_det_one_add`,
     `centralExtEquivFreed`, `chiral_det_stacking_ratio_invariant`,
     `berezinianDiagFiber_reflection_doubleCover_sign`,
     `osp_supertrace_eq_twisted_superTrace`,
     `berezinianRatio_body_eq_berezinianDiagFiber`, `collapsedTwoTerm_chiral_bridge`,
     `pfaffHolonomyFunctor_sq_eq_detHolonomyFunctor`, `pfaffHolonomyFunctor_witten_shift`,
     `unified_categorical_freed_grassmannian_det_bridge`.
4. Explicit `#print axioms` audit on key exported R2.1–R2.3 and `CategoryTheory` theorems.
-/

set_option autoImplicit false

noncomputable section

namespace FreedProjectiveGrassmannianDetBridgesTests

open CategoryTheory Matrix
open scoped BigOperators LinearAlgebra.Projectivization Matrix

open InfoGeometry.Canonical.FreedProjectiveAnomalyBridge
open InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge
open InfoGeometry.Topology.TwistedKTheoryAndOrientifolds
open InfoGeometry.Canonical.DeterminantLineBundleBridge
open InfoGeometry.Canonical.ProjectiveFoundation
open InfoGeometry.Canonical.FiniteDetLineCocycleBridge
open InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge
open InfoGeometry.Twistor
open InfoGeometry.Twistor.ProjectiveNullConfiguration
open InfoGeometry.Twistor.ProjectiveNullConfigurationTopology
open InfoGeometry.Twistor.ProjectiveNullUnorderedConfiguration
open InfoGeometry.Twistor.ProjectiveNullConfigurationDeckMonodromy
open InfoGeometry.Volume.FunctorialCocycleCalculus
open InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name :=
    #[ `InfoGeometry.Canonical.FreedProjectiveAnomalyBridge
     , `InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge
     , `InfoGeometry.Topology.TwistedKTheoryAndOrientifolds
     , `InfoGeometry.Canonical.DeterminantLineBundleBridge
     , `InfoGeometry.Canonical.ProjectiveFoundation
     , `InfoGeometry.Canonical.FiniteDetLineCocycleBridge
     , `InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge
     , `InfoGeometry.Twistor.ProjectiveNullConfigurationDeckMonodromy
     , `InfoGeometry.Volume.FunctorialCocycleCalculus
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
      throwError "Unsafe or partial declaration in audited module: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed ax {ax} in {name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    count := count + 1
  if count == 0 then
    throwError "Zero declarations audited in Freed/Projective/Grassmannian/Det target modules"
  logInfo m!"FREED_BRIDGES_AUDIT_COUNT: {count}"
  logInfo m!"FREED_BRIDGES_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: Trap T16 Non-Commutativity Witnesses
-- ============================================================================

section TrapT16Witnesses

theorem t16_mat2_real : ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  InfoGeometry.Canonical.FiniteDetLineCocycleBridge.mat2R_noncomm_witness

theorem t16_mat2_complex : ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  InfoGeometry.Canonical.FiniteDetLineCocycleBridge.mat2C_noncomm_witness

theorem t16_sum22_real :
    ∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ, A * B ≠ B * A :=
  InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.sum22_noncomm_witness

theorem t16_prod22_real :
    ∃ A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ, A * B ≠ B * A :=
  InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.prod22_noncomm_witness

theorem t16_idx16_real : ∃ A B : Matrix Idx16 Idx16 ℝ, A * B ≠ B * A :=
  InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.idx16_noncomm_witness

end TrapT16Witnesses

-- ============================================================================
-- Section 3: R2.1 Acceptance Tests (Freed ↔ Projective Geometry of Counting)
-- ============================================================================

section R2_1_Acceptance

/-- Helper: scaling a nonzero vector by `c : ℂˣ` preserves its projective ray in `ℙ ℂ H`. -/
private lemma mk_units_smul_eq {H : Type*} [AddCommGroup H] [Module ℂ H]
    (c : ℂˣ) {ψ : H} (hψ : ψ ≠ 0) (hcψ : c.1 • ψ ≠ 0) :
    Projectivization.mk ℂ (c.1 • ψ) hcψ = Projectivization.mk ℂ ψ hψ :=
  (Projectivization.mk_eq_mk_iff' ℂ _ _ hcψ hψ).mpr ⟨c, rfl⟩

/-- `rayTransitionProb` is genuinely invariant under arbitrary non-unit `c₀, c₁ : ℂˣ` scaling,
    stays in `[0, 1]`, and reduces to `projTransitionProb` on unit vectors. -/
theorem r2_1_rayTransitionProb_nonunit_scaling
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c₀ c₁ : ℂˣ) {ψ₀ ψ₁ : H} (h₀ : ψ₀ ≠ 0) (h₁ : ψ₁ ≠ 0)
    (hc₀ : c₀.1 • ψ₀ ≠ 0) (hc₁ : c₁.1 • ψ₁ ≠ 0) :
    rayTransitionProb (Projectivization.mk ℂ (c₀.1 • ψ₀) hc₀)
        (Projectivization.mk ℂ (c₁.1 • ψ₁) hc₁) =
      rayTransitionProb (Projectivization.mk ℂ ψ₀ h₀) (Projectivization.mk ℂ ψ₁ h₁) ∧
    0 ≤ rayTransitionProb (Projectivization.mk ℂ ψ₀ h₀) (Projectivization.mk ℂ ψ₁ h₁) ∧
    rayTransitionProb (Projectivization.mk ℂ ψ₀ h₀) (Projectivization.mk ℂ ψ₁ h₁) ≤ 1 := by
  rw [mk_units_smul_eq c₀ h₀ hc₀, mk_units_smul_eq c₁ h₁ hc₁]
  exact ⟨rfl, rayTransitionProb_nonneg _ _, rayTransitionProb_le_one _ _⟩

/-- Concrete non-unit `c = 3 + 4i : ℂˣ` witness on `EuclideanSpace ℂ (Fin 2)` comparing
    `rayTransitionProb` against `projTransitionProb`. -/
theorem r2_1_rayTransitionProb_concrete_nonunit :
    let ψ₀ : EuclideanSpace ℂ (Fin 2) := !₂[1, 0]
    let ψ₁ : EuclideanSpace ℂ (Fin 2) := !₂[1, 0]
    let c : ℂˣ := Units.mk0 (3 + 4 * Complex.I) (by
      intro h
      have hre := congrArg Complex.re h
      norm_num at hre)
    have h₀ : ψ₀ ≠ 0 := by
      intro h
      have := congrFun (congrArg (fun v : EuclideanSpace ℂ (Fin 2) => (v : Fin 2 → ℂ)) h) 0
      simp [ψ₀] at this
    have hc₀ : c.1 • ψ₀ ≠ 0 := smul_ne_zero c.ne_zero h₀
    rayTransitionProb (Projectivization.mk ℂ (c.1 • ψ₀) hc₀)
        (Projectivization.mk ℂ ψ₁ h₀) =
      projTransitionProb ψ₀ ψ₁ := by
  intro ψ₀ ψ₁ c h₀ hc₀
  rw [mk_units_smul_eq c h₀ hc₀]
  have hnorm : ‖ψ₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [ψ₀]
  exact rayTransitionProb_unit_eq hnorm hnorm h₀ h₀

/-- Freed `NormTwoCocycle` ↔ Mathlib `H²` splitting equivalence & `ProjectiveRepresentation`
    central extension isomorphism (`centralExtensionEquivFreed`). -/
theorem r2_1_freed_h2_and_central_extension_equiv
    {K G V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
    (P : ProjectiveRepresentation K G V)
    (α : NormTwoCocycle G K) (hmult : P.multiplier = α.c) :
    (normTwoCocycleToH2 α = 0 ↔
      ∃ s : G →* InfoGeometry.Canonical.FreedProjectiveAnomalyBridge.CentralExt G K α,
        ∀ g : G, InfoGeometry.Canonical.FreedProjectiveAnomalyBridge.CentralExt.proj (s g) = g) ∧
    (∀ x : P.centralExtension,
      InfoGeometry.Canonical.FreedProjectiveAnomalyBridge.CentralExt.proj
          (InfoGeometry.Canonical.ProjectiveFoundation.centralExtensionEquivFreed P α hmult x) =
        ProjectiveRepresentation.centralExtension.proj P x) :=
  ⟨normTwoCocycleToH2_eq_zero_iff_splitting α,
    fun x => centralExtensionEquivFreed_proj P α hmult x⟩

/-- `projectiveSpinorBloch` and `projectiveMajoranaZeroSet` are invariant under non-unit `ℂˣ`
    scaling, and `projectiveMajoranaZeroSet_vietaKet_iff` recovers the Vieta roots. -/
theorem r2_1_projective_counting_mod_cx
    (c : ℂˣ) (ψ : Fin 2 → ℂ) (hψ : ψ ≠ 0) (hcψ : c.1 • ψ ≠ 0) (h0 : ψ 0 ≠ 0)
    (n : ℕ) (r : Fin n → ℂ) (z : ℂ) :
    projectiveSpinorBloch (Projectivization.mk ℂ (c.1 • ψ) hcψ) =
      stereoS2 (ψ 1 / ψ 0) ∧
    (projectiveMajoranaZeroSet n z
        (Projectivization.mk ℂ (c.1 • vietaKet n r)
          (smul_ne_zero c.ne_zero (vietaKet_ne_zero n r))) ↔
      ∃ i : Fin n, z = r i) := by
  have hspin : Projectivization.mk ℂ (c.1 • ψ) hcψ = Projectivization.mk ℂ ψ hψ :=
    mk_units_smul_eq c hψ hcψ
  have hvk : Projectivization.mk ℂ (c.1 • vietaKet n r)
        (smul_ne_zero c.ne_zero (vietaKet_ne_zero n r)) =
      Projectivization.mk ℂ (vietaKet n r) (vietaKet_ne_zero n r) :=
    mk_units_smul_eq c (vietaKet_ne_zero n r) _
  rw [hspin, hvk]
  exact ⟨projectiveSpinorBloch_mk_eq_stereoS2 ψ hψ h0,
    projectiveMajoranaZeroSet_vietaKet_iff n r z⟩

/-- Diabolical `ZMod 2` double cover flips the spinor ket by `-1` under `θ ↦ θ + 2π`
    while leaving the projective projector `chiralYrastProj2` invariant. -/
theorem r2_1_diabolical_double_cover (θ : ℝ) :
    diabolicalDoubleCover.sign
        (⟨Multiplicative.ofAdd (1 : ℤ), rfl⟩ :
          (classifyingGroupoid (Multiplicative ℤ)).Hom () ()) = -1 ∧
    chiralYrastKet2 (θ + 2 * Real.pi) =
      ((diabolicalDoubleCover.sign
        (⟨Multiplicative.ofAdd (1 : ℤ), rfl⟩ :
          (classifyingGroupoid (Multiplicative ℤ)).Hom () ()) : ℂˣ) : ℂ).re •
        chiralYrastKet2 θ ∧
    chiralYrastProj2 (θ + 2 * Real.pi) = chiralYrastProj2 θ :=
  ⟨diabolicalDoubleCover_sign_one, (diabolicalDoubleCover_yrast_shift θ).1,
    (diabolicalDoubleCover_yrast_shift θ).2⟩

/-- Unordered projective-null configuration exchange sign lives in `{±1} ⊂ ℂˣ`, while
    scalar-conformal projective representations preserve `IsNull Q` on `ℙ K V`. -/
theorem r2_1_null_configuration_exchange_and_ray_invariance
    {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [TopologicalSpace V] [Group G]
    (Q : QuadraticForm K V) (n : ℕ)
    (hLC : @LocallyCompactSpace (Ordered Q n) (orderedConfigurationTopology Q n))
    (hT2 : @T2Space (Ordered Q n) (orderedConfigurationTopology Q n))
    (p : Ordered Q n)
    (gamma : @FundamentalGroup (Unordered Q n)
      (unorderedConfigurationTopology Q n) (Quotient.mk' p))
    (ρ : ProjectiveRepresentation K G V)
    (hQ : ∀ (g : G) (v : V), ∃ u : Kˣ, Q (ρ g v) = u.1 * Q v)
    (g : G) (ray : ℙ K V) (hray : IsNull Q ray) :
    (unorderedConfigurationExchangeSignHom Q n hLC hT2 p gamma = 1 ∨
      unorderedConfigurationExchangeSignHom Q n hLC hT2 p gamma = -1) ∧
    (unorderedConfigurationExchangeSignHom Q n hLC hT2 p gamma) ^ 2 = 1 ∧
    IsNull Q (ρ.projectivizationAction g ray) :=
  ⟨unorderedConfigurationExchangeSignHom_mem_pm_one Q n hLC hT2 p gamma,
    unorderedConfigurationExchangeSignHom_sq_eq_one Q n hLC hT2 p gamma,
    nullProjective_ray_invariant Q ρ hQ g ray hray⟩

end R2_1_Acceptance

-- ============================================================================
-- Section 4: R2.2 Acceptance Tests (Freed ↔ `G/H` & `CategoryTheory`)
-- ============================================================================

section R2_2_Acceptance

/-- Freed §1.4 Klein–Cartan associated bundle `X_T = T ×_H X` gauge equivariance and
    section/descent consistency. -/
theorem r2_2_associated_bundle_gauge_equivariance
    {T H X Y : Type*} [Group H] (R : RightAction T H) [MulAction H X]
    (t : T) (h : H) (x : X)
    (s : T → X) (hs : ∀ (t' : T) (h' : H), s (R.act t' h') = h'⁻¹ • s t')
    (f : T → Y) (hf : ∀ (t' : T) (h' : H), f (R.act t' h') = f t')
    (b : BaseQuotient R) :
    associatedBundleMk R (R.act t h) x = associatedBundleMk R t (h • x) ∧
    associatedBundleProj R (associatedBundleSection R s hs b) = b ∧
    descendRightInvariant R f hf (Quotient.mk (associatedBaseSetoid R) (R.act t h)) = f t :=
  ⟨associatedBundle_gauge_eq R t h x,
    associatedBundleProj_section R s hs b,
    hf t h⟩

/-- Categorical `FunctorialDescent` (`α ≅ π ⋙ β`) trivializes fibers and absorbs
    `FiberwiseDescent`, `ProjLinearHom` (`Proj → BLine`), and `DoubleCover` `NatIso`. -/
theorem r2_2_categorical_descent_and_double_cover_natIso
    {C D : Type*} [Category C] [Category D]
    {π : C ⥤ D} {R : Type*} [CommRing R]
    {α : FunctorialLineCocycle C R} {β : FunctorialLineCocycle D R}
    (η : FunctorialDescent π α β)
    {x y : C} (f : x ⟶ y) (hobj : π.obj x = π.obj y) (hf : π.map f = eqToHom hobj)
    {F G : Type*} {π₀ : F → G}
    {α₀ : LineTransitionCocycle F R} {β₀ : LineTransitionCocycle G R}
    (d₀ : FiberwiseDescent π₀ α₀ β₀) {f₁ f₂ : F} (hfib : π₀ f₁ = π₀ f₂)
    {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {T₀ T₁ : ProjLinearHom R V W} (m : T₀ ⟶ T₁)
    {X_dc : SmallGroupoid} (DC : DoubleCover X_dc) :
    singleObjUnit (α.map f) = singleObjUnit (η.hom.app x) * (singleObjUnit (η.hom.app y))⁻¹ ∧
    singleObjUnit (α₀.toFunctor.map (X := ⟨f₁⟩) (Y := ⟨f₂⟩) PUnit.unit) =
      singleObjUnit (d₀.toFunctorialDescent.hom.app ⟨f₁⟩) *
        (singleObjUnit (d₀.toFunctorialDescent.hom.app ⟨f₂⟩))⁻¹ ∧
    proj2GroupoidToBLine.map m = m.scale ∧
    (IsDoubleCoverTrivial DC ↔
      Nonempty (DC.toFunctor ≅ (Functor.const (CatObj X_dc)).obj
        (SingleObj.star (Multiplicative (ZMod 2))))) ∧
    functorToDoubleCover DC.toFunctor = DC := by
  have hfib' : (PairGroupoidObj.mapFunctor π₀).obj ⟨f₁⟩ =
      (PairGroupoidObj.mapFunctor π₀).obj ⟨f₂⟩ := by
    simp [PairGroupoidObj.mapFunctor, hfib]
  refine ⟨functorialDescent_trivializes_fibers η f hobj hf,
    functorialDescent_trivializes_fibers d₀.toFunctorialDescent (PUnit.unit : ⟨f₁⟩ ⟶ ⟨f₂⟩)
      hfib' rfl,
    rfl,
    isDoubleCoverTrivial_iff_natIso DC,
    functorToDoubleCover_toFunctor DC⟩

/-- Concrete nontriviality check: `diabolicalDoubleCover` is NOT trivial (so `IsEmpty` holds
    on natural isomorphisms between `diabolicalDoubleCover.toFunctor` and the constant functor). -/
theorem r2_2_diabolical_double_cover_nontrivial :
    ¬ IsDoubleCoverTrivial diabolicalDoubleCover ∧
    IsEmpty (diabolicalDoubleCover.toFunctor ≅
      (Functor.const (CatObj (classifyingGroupoid (Multiplicative ℤ)))).obj
        (SingleObj.star (Multiplicative (ZMod 2)))) := by
  have hnot : ¬ IsDoubleCoverTrivial diabolicalDoubleCover := by
    rintro ⟨χ, hχ⟩
    have h1 := hχ (⟨Multiplicative.ofAdd (1 : ℤ), rfl⟩ :
      (classifyingGroupoid (Multiplicative ℤ)).Hom () ())
    have h01 : (1 : ZMod 2) ≠ 0 := by decide
    simp [diabolicalDoubleCover] at h1
  refine ⟨hnot, ⟨fun η => ?_⟩⟩
  exact hnot ((isDoubleCoverTrivial_iff_natIso diabolicalDoubleCover).mpr ⟨η⟩)

/-- `U(p, q) / (U(p) × U(q))` homogeneous space, right `H`-invariant Fierz base projector,
    rectangular Quillen overlap `H`-multiplier, and `upqDetLineFunctor` recovery. -/
theorem r2_2_upq_homogeneous_fierz_quillen
    (p q : ℕ) (g : KreinUnitaryGroup p q) (h : blockUnitarySubgroup p q)
    (Ψ₀_bar : Matrix (Fin p) (Fin p ⊕ Fin q) ℂ) :
    InfoGeometry.Core.IsHomogeneousSpace (KreinUnitaryGroup p q)
      (KreinUnitaryGroup p q ⧸ blockUnitarySubgroup p q) ∧
    upqFierzProjector p q (g * h.1) = upqFierzProjector p q g ∧
    upqFierzProjector p q g * upqFierzProjector p q g = upqFierzProjector p q g ∧
    quillenSection Ψ₀_bar (upqFrame (g * h.1)) =
      quillenSection Ψ₀_bar (upqFrame g) * (topLeft h.1.1).det ∧
    ((upqDetLineFunctor p q).map (X := SingleObj.star _) (Y := SingleObj.star _) h : ℂˣ).val =
      (topLeft h.1.1).det ∧
    (associatedActionLineFunctor (InfoGeometry.Core.quotientBasepoint (blockUnitarySubgroup p q))
        (upqActionLineFunctor p q)).map
      (show (SingleObj.star
          (MulAction.stabilizer (KreinUnitaryGroup p q)
            (InfoGeometry.Core.quotientBasepoint (blockUnitarySubgroup p q)))) ⟶
          (SingleObj.star _) from ⟨h.1, by rw [upq_stabilizer_eq]; exact h.2⟩) =
      (upqDetLineFunctor p q).map (X := SingleObj.star _) (Y := SingleObj.star _) h :=
  ⟨upq_quotient_isHomogeneousSpace p q,
    upqFierzProjector_right_H_invariant p q g h,
    upqFierzProjector_idem p q g,
    upq_quillenSection_H_multiplier Ψ₀_bar g h,
    rfl,
    upqActionLineFunctor_stabilizer_eq p q h⟩

/-- `OSp_even(2N|2B) / (U(N) × U(B))` homogeneous space, real `J(g)` and complexified
    `R_ℂ(g)` right `H`-gauge invariance, and `ospBerezinianLineFunctor`. -/
theorem r2_2_osp_homogeneous_fierz_berezinian
    (N B : ℕ) (g : OSpEvenGroup N B) (h : ospUnitarySubgroup N B) :
    InfoGeometry.Core.IsHomogeneousSpace (OSpEvenGroup N B)
      (OSpEvenGroup N B ⧸ ospUnitarySubgroup N B) ∧
    ospBaseComplexStruct (g * h.1) = ospBaseComplexStruct g ∧
    ospComplexFierzProjector (g * h.1) = ospComplexFierzProjector g ∧
    ospComplexFierzProjector g * ospComplexFierzProjector g = ospComplexFierzProjector g ∧
    ((ospBerezinianLineFunctor N B).map
        (X := SingleObj.star _) (Y := SingleObj.star _) h : ℝˣ).val =
      h.1.1.toBlocks₁₁.det / h.1.1.toBlocks₂₂.det ∧
    ((singleObjUnit ((ospHolomorphicBerezinianLineFunctor N B).map
        (X := SingleObj.star _) (Y := SingleObj.star _) h) : ℂˣ) : ℂ) =
      (ospComplexifyBlock h.1.1.toBlocks₁₁).det /
        (ospComplexifyBlock h.1.1.toBlocks₂₂).det :=
  ⟨osp_quotient_isHomogeneousSpace N B,
    ospBaseComplexStruct_right_H_invariant g h,
    ospComplexFierzProjector_right_H_invariant g h,
    ospComplexFierzProjector_idem g,
    rfl,
    rfl⟩

/-- Concrete `N = 1, B = 1` nontriviality regression test for `ospHolomorphicBerezinianLineFunctor`
    and `ospHolomorphicBerezinianLineFunctor_nontrivial`: `(Ω₁, 1) ∈ U(1) × U(1)` evaluates to
    `Complex.I ≠ 1` in `ℂˣ`. -/
theorem r2_2_osp_holomorphic_berezinian_nontrivial :
    (∃ h : ospUnitarySubgroup 1 1,
      (ospHolomorphicBerezinianLineFunctor 1 1).map
        (X := SingleObj.star _) (Y := SingleObj.star _) h ≠ (1 : ℂˣ)) ∧
    (let A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := ospSympForm 1 ℝ
     have hA_orth : Aᵀ * A = 1 := by
       dsimp [A]
       rw [ospSympForm_transpose, Matrix.neg_mul, ospSympForm_sq, neg_neg]
     let g : OSpEvenGroup 1 1 := OSpEvenGroup.mkBlocks A 1 hA_orth (by simp)
     have hg_comm : g.1 * ospJComplex 1 1 = ospJComplex 1 1 * g.1 := by
       dsimp [g, OSpEvenGroup.mkBlocks, ospJComplex, A]
       rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
       simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one,
         add_zero, zero_add]
     let h : ospUnitarySubgroup 1 1 := ⟨g, hg_comm⟩
     ((singleObjUnit ((ospHolomorphicBerezinianLineFunctor 1 1).map
         (X := SingleObj.star _) (Y := SingleObj.star _) h) : ℂˣ) : ℂ) = Complex.I ∧
       (ospHolomorphicBerezinianLineFunctor 1 1).map
         (X := SingleObj.star _) (Y := SingleObj.star _) h ≠ (1 : ℂˣ)) := by
  refine ⟨ospHolomorphicBerezinianLineFunctor_nontrivial, ?_⟩
  intro A hA_orth g hg_comm h
  have h11 : h.1.1.toBlocks₁₁ = ospSympForm 1 ℝ := by
    dsimp [h, g, OSpEvenGroup.mkBlocks, A]
  have h22 : h.1.1.toBlocks₂₂ = 1 := by
    dsimp [h, g, OSpEvenGroup.mkBlocks]
  have hcA : ospComplexifyBlock (ospSympForm 1 ℝ) = Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    unfold ospComplexifyBlock ospSympForm
    rw [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂]
    ext i j
    simp [Matrix.one_apply]
  have hval : ((singleObjUnit ((ospHolomorphicBerezinianLineFunctor 1 1).map
        (X := SingleObj.star _) (Y := SingleObj.star _) h) : ℂˣ) : ℂ) = Complex.I := by
    change (ospComplexifyBlock h.1.1.toBlocks₁₁).det /
        (ospComplexifyBlock h.1.1.toBlocks₂₂).det = Complex.I
    rw [h11, h22, hcA, ospComplexifyBlock_one, Matrix.det_one, div_one, Matrix.det_smul,
      Matrix.det_one, mul_one, Fintype.card_fin, pow_one]
  refine ⟨hval, ?_⟩
  intro heq
  have h1 : ((singleObjUnit ((ospHolomorphicBerezinianLineFunctor 1 1).map
      (X := SingleObj.star _) (Y := SingleObj.star _) h) : ℂˣ) : ℂ) = 1 :=
    congrArg (fun u : ℂˣ => (u : ℂ)) heq
  rw [hval] at h1
  have him := congrArg Complex.im h1
  simp at him

end R2_2_Acceptance

-- ============================================================================
-- Section 5: R2.3 Acceptance Tests (Determinant & Berezinian Cocycles)
-- ============================================================================

section R2_3_Acceptance

/-- Kato–Bruhat horizon (`tauSection` vs `quillenSection`) together with concrete
    `θ = π / 2` horizon vanishing and `θ = 0` unit value. -/
theorem r2_3_tauSection_horizon_and_witness
    {n : ℕ} {K : Type*} [Field K]
    (P Q : Matrix (Fin n) (Fin n) K) (hP : P * P = P) (hQ : Q * Q = Q) :
    tauSection P Q =
      quillenSection (Q * P + (1 - Q) * (1 - P)) (P * Q + (1 - P) * (1 - Q)) ∧
    (tauSection P Q = 0 ↔ ¬ IsUnit (P + Q - 1)) ∧
    tauSection !![(1 : ℝ), 0; 0, 0] (rotProj (Real.pi / 2)) = 0 ∧
    tauSection !![(1 : ℝ), 0; 0, 0] (rotProj 0) = 1 := by
  refine ⟨(tauSection_vs_quillen_horizon P Q hP hQ).1,
    (tauSection_vs_quillen_horizon P Q hP hQ).2.1, ?_, ?_⟩
  · rw [tauSection_angle_witness, Real.cos_pi_div_two]
    norm_num
  · rw [tauSection_angle_witness, Real.cos_zero]
    norm_num

/-- `U(p, q)` Krein block-determinant 2-cocycle, `centralExtEquivFreed` group isomorphism,
    and `H²` splitting bridge (`kreinUnitaryH2Class_eq_zero_iff_splits`). -/
theorem r2_3_krein_det_cocycle_and_central_ext
    (p q : ℕ) (g₁ g₂ : KreinUnitaryGroup p q) :
    (topLeft g₁.1).det ≠ 0 ∧
    ((kreinUnitaryNormTwoCocycle p q).c g₁ g₂ : ℂ) =
      (1 + (topLeft g₁.1)⁻¹ * topRight g₁.1 * bottomLeft g₂.1 * (topLeft g₂.1)⁻¹).det ∧
    (∀ x : InfoGeometry.Canonical.FiniteDetLineCocycleBridge.CentralExt
        (kreinUnitaryGroupTwoCocycle p q),
      InfoGeometry.Canonical.FreedProjectiveAnomalyBridge.CentralExt.proj
        (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.centralExtEquivFreed x) = x.base) ∧
    (kreinUnitaryH2Class p q = 0 ↔
      ∃ s : KreinUnitaryGroup p q →*
          InfoGeometry.Canonical.FiniteDetLineCocycleBridge.CentralExt
            (kreinUnitaryGroupTwoCocycle p q),
        ∀ g, (s g).base = g) :=
  ⟨kreinUnitary_topLeft_det_ne_zero g₁,
    kreinUnitaryNormTwoCocycle_eq_det_one_add g₁ g₂,
    fun _ => rfl,
    kreinUnitaryH2Class_eq_zero_iff_splits p q⟩

/-- Concrete nontrivial `KreinUnitaryGroup 1 1` witness: for the rational hyperbolic boost
    `g = [[5/3, 4/3], [4/3, 5/3]] ∈ U(1, 1)`, `(kreinUnitaryNormTwoCocycle 1 1).c g g = 41/25 ≠ 1`. -/
theorem r2_3_krein_unitary_1_1_cocycle_nontrivial :
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
      Matrix.fromBlocks ((5 / 3 : ℂ) • 1) ((4 / 3 : ℂ) • 1)
        ((4 / 3 : ℂ) • 1) ((5 / 3 : ℂ) • 1)
    have hM : Mᴴ * kreinJ 1 1 * M = kreinJ 1 1 := by
      dsimp [M, kreinJ]
      rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        by_cases hij : i = j <;>
        simp [hij, Matrix.smul_apply] <;> norm_num
    let g : KreinUnitaryGroup 1 1 := ⟨M, hM⟩
    ((kreinUnitaryNormTwoCocycle 1 1).c g g : ℂ) = (41 / 25 : ℂ) ∧
      (kreinUnitaryNormTwoCocycle 1 1).c g g ≠ (1 : ℂˣ) := by
  intro M hM g
  have hval : ((kreinUnitaryNormTwoCocycle 1 1).c g g : ℂ) = (41 / 25 : ℂ) := by
    rw [kreinUnitaryNormTwoCocycle_eq_det_one_add]
    have hA : topLeft g.1 = (5 / 3 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      dsimp [g, M]; rw [topLeft_fromBlocks]
    have hB : topRight g.1 = (4 / 3 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      dsimp [g, M]; rw [topRight_fromBlocks]
    have hC : bottomLeft g.1 = (4 / 3 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      dsimp [g, M]; rw [bottomLeft_fromBlocks]
    have hAinv : (topLeft g.1)⁻¹ = (3 / 5 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [hA]
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      norm_num
    rw [hAinv, hB, hC]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num [Matrix.det_fin_one]
  refine ⟨hval, ?_⟩
  intro heq
  have h1 : ((kreinUnitaryNormTwoCocycle 1 1).c g g : ℂ) = 1 :=
    congrArg (fun u : ℂˣ => (u : ℂ)) heq
  rw [hval] at h1
  norm_num at h1

/-- Chiral determinant stacking ratio invariance vs. orthogonal nonnegative `det(Dᵀ D) ≥ 0`. -/
theorem r2_3_chiral_vs_even_det
    {n : ℕ} {V W' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W'] [Module ℂ W']
    {T₀ T₁ : V →ₗ[ℂ] W'} (α : Proj2Mor T₀ T₁)
    (W U D₁ D₂ : Matrix (Fin n) (Fin n) ℂ) (hW : W.det ≠ 0) (hU : U.det ≠ 0)
    (D_even U_even : Matrix (Fin n) (Fin n) ℝ) (hU_even : U_evenᵀ * U_even = 1) :
    (W * (α.scale.1 • D₁) * U⁻¹).det / (W * (α.scale.1 • D₂) * U⁻¹).det =
      D₁.det / D₂.det ∧
    (U_evenᵀ * (D_evenᵀ * D_even) * U_even).det = (D_evenᵀ * D_even).det ∧
    0 ≤ (D_evenᵀ * D_even).det :=
  ⟨chiral_det_stacking_ratio_invariant α W U D₁ D₂ hW hU,
    (even_det_invariant_nonneg D_even U_even hU_even).1,
    (even_det_invariant_nonneg D_even U_even hU_even).2⟩

/-- Berezinian reflection `DoubleCover` sign flip (`-1` across odd reflections),
    `OSp` supertrace alignment, and `berezinianRatio` body alignment. -/
theorem r2_3_berezinian_reflection_and_supertrace
    {p q N B : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (D : Matrix (Fin q) (Fin q) ℝ)
    (U_F : Matrix.GeneralLinearGroup (Fin p) ℝ)
    (U_B : Matrix.GeneralLinearGroup (Fin q) ℝ)
    (hF : (U_F : Matrix (Fin p) (Fin p) ℝ).det = -1)
    (hB : (U_B : Matrix (Fin q) (Fin q) ℝ).det = 1)
    (M : OSpMat N B ℝ) (hM : IsEvenSuperMat M)
    (Dinv : Matrix (Fin B ⊕ Fin B) (Fin B ⊕ Fin B) ℝ) :
    (let g : (classifyingGroupoid
        (Matrix.GeneralLinearGroup (Fin p) ℝ × Matrix.GeneralLinearGroup (Fin q) ℝ)).Hom () () :=
      ⟨(U_F, U_B), rfl⟩
    let φ := (frameReflectionDoubleCover p q).φ g
    φ = 1 ∧
      ((-1 : ℝ) ^ φ.val * berezinianDiagFiber A D = -berezinianDiagFiber A D) ∧
      (berezinianDiagFiber (A * U_F.1) (D * U_B.1) =
        (-1 : ℝ) ^ φ.val * berezinianDiagFiber A D) ∧
      (((frameReflectionDoubleCover p q).sign g : ℂ) = -1)) ∧
    _root_.InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian.supertrace M =
      _root_.InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.superTrace
        (Matrix.reindex (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)
          (Equiv.sumCongr finSumFinEquiv finSumFinEquiv) M) ∧
    berezinianRatio M Dinv =
      berezinianDiagFiber
        (Matrix.reindex finSumFinEquiv finSumFinEquiv M.toBlocks₁₁)
        (Matrix.reindex finSumFinEquiv finSumFinEquiv M.toBlocks₂₂) :=
  ⟨berezinianDiagFiber_reflection_doubleCover_sign A D U_F U_B hF hB,
    osp_supertrace_eq_twisted_superTrace M,
    berezinianRatio_body_eq_berezinianDiagFiber hM Dinv⟩

/-- Concrete 2×2 reflection witness instantiating `berezinianDiagFiber_reflection_doubleCover_sign`. -/
theorem r2_3_concrete_2x2_reflection_sign :
    let U_F : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
      Matrix.GeneralLinearGroup.mk'' !![(1 : ℝ), 0; 0, -1]
        (by rw [Matrix.det_fin_two]; norm_num)
    let U_B : Matrix.GeneralLinearGroup (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 0; 0, 3]
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; 0, 2]
    berezinianDiagFiber (A * U_F.1) (D * U_B.1) = -3 ∧
      berezinianDiagFiber A D = 3 := by
  intro U_F U_B A D
  have hF : (U_F : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
    simp [U_F, Matrix.det_fin_two]
  have hB : (U_B : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by simp [U_B]
  have hval : berezinianDiagFiber A D = 3 := by
    simp [berezinianDiagFiber, A, D, Matrix.det_fin_two]
  have hflip := berezinianDiagFiber_sign_flip_on_odd_reflection A U_F.1 D U_B.1 hF hB
  exact ⟨by rw [hflip, hval], hval⟩

/-- Collapsed two-term chiral torsion bridge, Pfaffian/determinant holonomy functors,
    Witten global anomaly sign flip, and unified categorical synthesis theorem. -/
theorem r2_3_holonomy_and_unified_categorical_bridge
    {m₁ m₂ : ℕ}
    (W₀ T₀ U₀ : Matrix (Fin m₁) (Fin m₁) ℂ)
    (W₁ T₁ U₁ : Matrix (Fin m₂) (Fin m₂) ℂ)
    {C D : Type*} [Category C] [Category D]
    {π : C ⥤ D} {R_line : Type*} [CommRing R_line]
    {α_line : FunctorialLineCocycle C R_line} {β_line : FunctorialLineCocycle D R_line}
    (η : FunctorialDescent π α_line β_line)
    {x y : C} (f : x ⟶ y) (hobj : π.obj x = π.obj y) (hf : π.map f = eqToHom hobj)
    {X_dc : SmallGroupoid} (DC : DoubleCover X_dc)
    (p q N B : ℕ) (h_upq : blockUnitarySubgroup p q) (h_osp : ospUnitarySubgroup N B)
    (ξ : ℝ) (s t p_hol q_hol : ℤ)
    {K_cfg V_cfg : Type*} [Field K_cfg] [AddCommGroup V_cfg] [Module K_cfg V_cfg]
    [TopologicalSpace V_cfg]
    (Q_cfg : QuadraticForm K_cfg V_cfg) (n_cfg : ℕ)
    (hLC : @LocallyCompactSpace (Ordered Q_cfg n_cfg) (orderedConfigurationTopology Q_cfg n_cfg))
    (hT2 : @T2Space (Ordered Q_cfg n_cfg) (orderedConfigurationTopology Q_cfg n_cfg))
    (p_cfg : Ordered Q_cfg n_cfg)
    (gamma_cfg : @FundamentalGroup (Unordered Q_cfg n_cfg)
      (unorderedConfigurationTopology Q_cfg n_cfg) (Quotient.mk' p_cfg))
    {G_coh K_coh : Type} [Group G_coh] [Field K_coh]
    (α_coh : NormTwoCocycle G_coh K_coh) :
    ((collapsedTwoTerm (W₀ * T₀ * U₀⁻¹) (W₁ * T₁ * U₁⁻¹)).det =
      (W₀.det * U₀.det⁻¹ * T₀.det) * star (W₁.det * U₁.det⁻¹ * T₁.det)) ∧
    (singleObjUnit (pfaffHolonomyFunctor.map
        (X := SingleObj.star _) (Y := SingleObj.star _) (Multiplicative.ofAdd ξ)) ^ 2 =
      singleObjUnit (detHolonomyFunctor.map
        (X := SingleObj.star _) (Y := SingleObj.star _) (Multiplicative.ofAdd ξ))) ∧
    (((singleObjUnit (pfaffHolonomyFunctor.map
        (X := SingleObj.star _) (Y := SingleObj.star _)
        (Multiplicative.ofAdd (ξ + 1))) : ℂˣ) : ℂ) =
      -((singleObjUnit (pfaffHolonomyFunctor.map
        (X := SingleObj.star _) (Y := SingleObj.star _)
        (Multiplicative.ofAdd ξ)) : ℂˣ) : ℂ)) ∧
    (singleObjUnit (pfaffHolonomyFunctor.map
        (X := SingleObj.star _) (Y := SingleObj.star _) (Multiplicative.ofAdd (1 : ℝ))) =
      singleObjUnit (diabolicalDoubleCover.toSignFunctor.map
        (X := ⟨()⟩) (Y := ⟨()⟩) ⟨Multiplicative.ofAdd (1 : ℤ), rfl⟩)) ∧
    (flatBundleHolonomyPhase s t ((p_hol : ℝ) / 2) ((q_hol : ℝ) / 2) ^ 4 = 1) ∧
    (∃ h₁ : ospUnitarySubgroup 1 1,
      (ospHolomorphicBerezinianLineFunctor 1 1).map
        (X := SingleObj.star _) (Y := SingleObj.star _) h₁ ≠ (1 : ℂˣ)) ∧
    (freedCocycleH2Class α_coh = 0 ↔
      ∃ sec : G_coh →* InfoGeometry.Canonical.FreedProjectiveAnomalyBridge.CentralExt G_coh K_coh α_coh,
        ∀ g : G_coh, InfoGeometry.Canonical.FreedProjectiveAnomalyBridge.CentralExt.proj (sec g) = g) := by
  have hunif := unified_categorical_freed_grassmannian_det_bridge η f hobj hf DC p q N B
    h_upq h_osp ξ s t p_hol q_hol Q_cfg n_cfg hLC hT2 p_cfg gamma_cfg α_coh
  refine ⟨(collapsedTwoTerm_chiral_bridge W₀ T₀ U₀ W₁ T₁ U₁).1,
    pfaffHolonomyFunctor_sq_eq_detHolonomyFunctor ξ,
    (pfaffHolonomyFunctor_witten_shift ξ).1,
    ?_,
    hunif.2.2.2.2.2.2.2.1,
    hunif.2.2.2.2.2.1,
    hunif.2.2.2.2.2.2.2.2.2.1⟩
  simpa using pfaffHolonomyFunctor_int_eq_diabolicalSign 1

end R2_3_Acceptance

-- ============================================================================
-- Section 6: Explicit `#print axioms` Audit Across Exported R2.1–R2.3 Theorems
-- ============================================================================

section AxiomPrints

#print axioms InfoGeometry.Canonical.FreedProjectiveAnomalyBridge.associatedBundle_gauge_eq
#print axioms InfoGeometry.Canonical.FreedProjectiveAnomalyBridge.functorialDescent_trivializes_fibers
#print axioms InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.blochVec_unit_scale_invariant
#print axioms InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.majoranaPoly_vietaKet_eq_zero_iff_root
#print axioms InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.isDoubleCoverTrivial_iff_natIso
#print axioms InfoGeometry.Canonical.DeterminantLineBundleBridge.doubleBundle_chern_from_spinLambda
#print axioms InfoGeometry.Canonical.ProjectiveFoundation.normTwoCocycleToH2_eq_zero_iff_splitting
#print axioms InfoGeometry.Canonical.ProjectiveFoundation.rayTransitionProb_unit_eq
#print axioms InfoGeometry.Canonical.ProjectiveFoundation.projectiveMajoranaZeroSet_vietaKet_iff
#print axioms InfoGeometry.Canonical.FiniteDetLineCocycleBridge.tauSection_vs_quillen_horizon
#print axioms InfoGeometry.Canonical.FiniteDetLineCocycleBridge.kreinUnitaryNormTwoCocycle_eq_det_one_add
#print axioms InfoGeometry.Canonical.FiniteDetLineCocycleBridge.chiral_det_stacking_ratio_invariant
#print axioms InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge.upq_quotient_isHomogeneousSpace
#print axioms InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge.upqFierzProjector_right_H_invariant
#print axioms InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge.upq_quillenSection_H_multiplier
#print axioms InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge.osp_quotient_isHomogeneousSpace
#print axioms InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge.ospBaseComplexStruct_right_H_invariant
#print axioms InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge.ospComplexFierzProjector_right_H_invariant
#print axioms InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge.ospHolomorphicBerezinianLineFunctor_nontrivial
#print axioms InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge.berezinianDiagFiber_reflection_doubleCover_sign
#print axioms InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge.osp_supertrace_eq_twisted_superTrace
#print axioms InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge.berezinianRatio_body_eq_berezinianDiagFiber
#print axioms InfoGeometry.Twistor.ProjectiveNullConfigurationDeckMonodromy.unorderedConfigurationExchangeSignHom_mem_pm_one
#print axioms InfoGeometry.Twistor.ProjectiveNullConfigurationDeckMonodromy.nullProjective_ray_invariant
#print axioms InfoGeometry.Volume.FunctorialCocycleCalculus.collapsedTwoTerm_chiral_bridge
#print axioms InfoGeometry.Volume.FunctorialCocycleCalculus.pfaffHolonomyFunctor_sq_eq_detHolonomyFunctor
#print axioms InfoGeometry.Volume.FunctorialCocycleCalculus.pfaffHolonomyFunctor_witten_shift
#print axioms InfoGeometry.Volume.FunctorialCocycleCalculus.unified_categorical_freed_grassmannian_det_bridge

#print axioms r2_1_rayTransitionProb_nonunit_scaling
#print axioms r2_1_rayTransitionProb_concrete_nonunit
#print axioms r2_2_categorical_descent_and_double_cover_natIso
#print axioms r2_2_diabolical_double_cover_nontrivial
#print axioms r2_2_upq_homogeneous_fierz_quillen
#print axioms r2_2_osp_homogeneous_fierz_berezinian
#print axioms r2_2_osp_holomorphic_berezinian_nontrivial
#print axioms r2_3_tauSection_horizon_and_witness
#print axioms r2_3_krein_det_cocycle_and_central_ext
#print axioms r2_3_krein_unitary_1_1_cocycle_nontrivial
#print axioms r2_3_berezinian_reflection_and_supertrace
#print axioms r2_3_concrete_2x2_reflection_sign
#print axioms r2_3_holonomy_and_unified_categorical_bridge

end AxiomPrints

end FreedProjectiveGrassmannianDetBridgesTests

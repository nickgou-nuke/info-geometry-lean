/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.NoncommutativeOperatorErlangenGrothendieckBridge
import InfoGeometry.Canonical.ArnoldSDiffFlowErlangenClosure
import InfoGeometry.OperatorAlgebra.ErlangenJaynesGromov
import InfoGeometry.Canonical.WeylGaugeOperatorLift
import InfoGeometry.Canonical.WeylGaugeGWProjectiveScaleCalibration
import InfoGeometry.Erlangen.SymmetryClosure
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Target 1 Wiring: `NoncommutativeOperatorBridge` to `ErlangenJaynesGromov`, `ArnoldSDiff`, and `WeylGaugeGW`

This standalone wiring module connects every layer of
`InfoGeometry.Canonical.NoncommutativeOperatorBridge` directly to the repository's concrete
geometric, measure-theoretic, and Weyl/Gromov-Witten owners without modifying or colliding with
the main closure owners:

1. **Observable Pullback (`OperatorErlangenSystem`) & Gromov Coarse-Graining**:
   - Packages `koopmanHom R` as an `ErlangenJaynesGromov.OperatorErlangenSystem` and
     `gromovCoarseGrainHom R π` as an `ErlangenJaynesGromov.EquivariantAlgHom`.
   - Identifies `koopmanPullback ℝ` on `smoothDiffeomorphismSubgroup Space` with
     `smoothDiffeomorphismObservableErlangenSystem`, `sdiffObservableErlangenSystem`,
     and lifts `SL(3, ℝ)` directly by matrix action (`g • x = Matrix.mulVec g.1 x`) into
     `OperatorErlangenSystem ℝ (Space → ℝ) (Matrix.SpecialLinearGroup (Fin 3) ℝ)`.
   - Identifies `sdiffSubgroup μ` with `fixingSubgroup {μ}` for the diffeomorphism measure action.
2. **Grothendieck Completion ↔ Klein Footnote 8**:
   - Composes `grothendieckCompletionNonnegEquiv ℝ` with any 1-parameter flow
     `Φ : Multiplicative ℝ →* G` admitting an explicit left inverse `ψ : G → ℝ` to give a
     constructive group isomorphism `Multiplicative (GrothendieckGroup (NonnegAddSubmonoid ℝ)) ≃* Φ.range`,
     specialized to `ArnoldInformationGeometry.smoothFlowHom s` and `beltramiForwardSubmonoid s`.
3. **Grothendieck Coset Fibration ↔ Dilaton Scale & Weyl/GW Calibration**:
   - Instantiates `kerFibrationFiberEquiv` on `chiDilVolume` (yielding `sdiffSubgroup volume ≃`
     each constant-volume-scale coset fiber in `diffScaleSubgroup volume`).
   - Instantiates `kerFibrationFiberEquiv` on `liftedSheetAutDetChar` (`LiftedSheetAut E →* ℝˣ`)
     and proves that `B.g ∈ liftedSheetAutDetChar.ker` forces `B.relativePartitionRatio = 1`
     and `logRelativeVolumePotential B.g = 0` on `WeylGWTwoSheetCalibration`.
4. **Constructive `ℤ/2`-Involution (Krein–Weyl Real Structure) & Anomaly Cancellation**:
   - Instantiates `evenSubalgebra` and `odd_functional_eq_zero_on_even` both on the Beltrami
     ray-reversal observable involution `koopmanPullback ℝ flipXYDiffeo` and on the Krein
     doubled-space conjugation `T ↦ ε ∘ T ∘ ε` (proving every `LiftedSheetAut.liftedOperator g`
     is Krein-even and hence annihilated by every Krein-odd supertrace functional).
-/

namespace InfoGeometry.Canonical.NoncommutativeOperatorErlangenWiring

open MeasureTheory
open InfoGeometry.Canonical
open InfoGeometry.Canonical.NoncommutativeOperatorBridge
open InfoGeometry.Canonical.NavierStokesShearReconstruction
open InfoGeometry.Canonical.ArnoldBeltramiFlow
open InfoGeometry.Canonical.ArnoldInformationGeometry
open InfoGeometry.Canonical.ArnoldSDiffFlowErlangenClosure
open InfoGeometry.OperatorAlgebra.ErlangenJaynesGromov
open InfoGeometry.Canonical.WeylGaugeOperatorLift
open InfoGeometry.Canonical.RestrictedVolumeCharacter
open InfoGeometry.Canonical.TomitaTakesaki
open InfoGeometry.Krein
open InfoGeometry.Krein.SplitQuadraticSheets

-- ============================================================================
-- 1. Observable Pullback (`OperatorErlangenSystem`) & Gromov Coarse-Graining
-- ============================================================================

section ErlangenKoopmanGromov

/-- Every constructive `koopmanHom R` action packages directly into `OperatorErlangenSystem`. -/
def koopmanOperatorErlangenSystem
    (R : Type*) {G X : Type*} [CommRing R] [Group G] [MulAction G X] :
    OperatorErlangenSystem R (X → R) G where
  act g := (koopmanHom R g).toAlgHom
  act_one a := by
    change koopmanHom R 1 a = a
    rw [MonoidHom.map_one]
    rfl
  act_mul g h a := by
    change koopmanHom R (g * h) a = koopmanHom R g (koopmanHom R h a)
    rw [MonoidHom.map_mul]
    rfl

/-- An equivariant coarse-graining projection `π : X → Y` yields an `EquivariantAlgHom`
    between the induced `OperatorErlangenSystem`s on observables. -/
def gromovCoarseGrainEquivariantAlgHom
    (R : Type*) {G X Y : Type*} [CommRing R] [Group G] [MulAction G X] [MulAction G Y]
    (π : X → Y) (hπ : ∀ (g : G) (x : X), π (g • x) = g • π x) :
    OperatorErlangenSystem.EquivariantAlgHom
      (koopmanOperatorErlangenSystem R (G := G) (X := Y))
      (koopmanOperatorErlangenSystem R (G := G) (X := X)) where
  toAlgHom := gromovCoarseGrainHom R π
  equivariant g f := (gromovCoarseGrain_intertwines_koopman R π hπ g f).symm

/-- Pointwise evaluation action of smooth diffeomorphisms `smoothDiffeomorphismSubgroup E` on `E`. -/
scoped instance smoothDiffeoPointAction (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    MulAction (smoothDiffeomorphismSubgroup E) E where
  smul φ x := φ.val x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Pointwise action of `sdiffSubgroup μ` on `E`. -/
scoped instance sdiffPointAction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) :
    MulAction (sdiffSubgroup μ) E where
  smul φ x := φ.1.val x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Pointwise linear action of `SL(3, ℝ)` on `Space = Fin 3 → ℝ`. -/
scoped instance sl3PointAction :
    MulAction (Matrix.SpecialLinearGroup (Fin 3) ℝ) Space where
  smul g x := Matrix.mulVec g.1 x
  one_smul x := by
    change Matrix.mulVec (1 : Matrix (Fin 3) (Fin 3) ℝ) x = x
    rw [Matrix.one_mulVec]
  mul_smul g h x := by
    change Matrix.mulVec (g.1 * h.1) x = Matrix.mulVec g.1 (Matrix.mulVec h.1 x)
    rw [Matrix.mulVec_mulVec]

theorem koopmanPullback_smoothDiffeo_eq_observablePullback
    (φ : smoothDiffeomorphismSubgroup Space) :
    (koopmanPullback ℝ φ : (Space → ℝ) ≃ₐ[ℝ] (Space → ℝ)) =
      observablePullbackAlgEquiv φ.val := by
  ext f x
  rfl

theorem koopmanOperatorErlangenSystem_smoothDiffeo_act_eq
    (φ : smoothDiffeomorphismSubgroup Space) (f : Space → ℝ) :
    (koopmanOperatorErlangenSystem ℝ (G := smoothDiffeomorphismSubgroup Space) (X := Space)).act φ f =
      smoothDiffeomorphismObservableErlangenSystem.act φ f := by
  funext x
  rfl

theorem koopmanOperatorErlangenSystem_sdiff_act_eq
    (φ : sdiffSubgroup (volume : Measure Space)) (f : Space → ℝ) :
    (koopmanOperatorErlangenSystem ℝ (G := sdiffSubgroup (volume : Measure Space)) (X := Space)).act φ f =
      sdiffObservableErlangenSystem.act φ f := by
  funext x
  rfl

/-- `SL(3, ℝ)` acts as an `OperatorErlangenSystem` on `Space → ℝ` via `koopmanHom ℝ`. -/
def sl3KoopmanErlangenSystem :
    OperatorErlangenSystem ℝ (Space → ℝ) (Matrix.SpecialLinearGroup (Fin 3) ℝ) :=
  koopmanOperatorErlangenSystem ℝ

theorem sl3KoopmanErlangenSystem_act_apply
    (g : Matrix.SpecialLinearGroup (Fin 3) ℝ) (f : Space → ℝ) (x : Space) :
    sl3KoopmanErlangenSystem.act g f x =
      f (Matrix.mulVec (g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℝ).1 x) := by
  change koopmanPullback ℝ g f x = _
  rfl

/-- `sdiffSubgroup μ` coincides with the Erlangen Galois stabilizer `fixingSubgroup {μ}`
    for the diffeomorphism measure action. -/
theorem sdiffSubgroup_eq_noncommFixingSubgroup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) :
    sdiffSubgroup μ =
      _root_.fixingSubgroup (smoothDiffeomorphismSubgroup E) ({μ} : Set (Measure E)) := by
  ext φ
  rw [sdiffSubgroup_eq_measure_stabilizer, MulAction.mem_stabilizer_iff,
    _root_.mem_fixingSubgroup_iff]
  constructor
  · intro h ν hν
    rcases Set.mem_singleton_iff.mp hν with rfl
    exact h
  · intro h
    exact h μ (Set.mem_singleton μ)

theorem erlangenClosure_sdiffSubgroup_via_bridge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) :
    InfoGeometry.Erlangen.SymmetryClosure.subgroupClosure
        (smoothDiffeomorphismSubgroup E) (Measure E)
        (sdiffSubgroup μ) =
      sdiffSubgroup μ := by
  rw [sdiffSubgroup_eq_noncommFixingSubgroup]
  exact InfoGeometry.Erlangen.SymmetryClosure.subgroupClosure_fixingSubgroup
    (G := smoothDiffeomorphismSubgroup E) (X := Measure E) {μ}

end ErlangenKoopmanGromov

-- ============================================================================
-- 2. Grothendieck Completion ↔ Klein Footnote 8 for Beltrami Flows
-- ============================================================================

section GrothendieckFlowCompletion

/-- Constructive group isomorphism between the `Multiplicative` Grothendieck completion of
    `NonnegAddSubmonoid ℝ` (`t ≥ 0`) and the full reversible 1-parameter subgroup `Φ.range`
    whenever `Φ : Multiplicative ℝ →* G` admits an explicit constructive left inverse `ψ : G → ℝ`
    (avoiding `Classical.choose` / `Equiv.ofInjective`). -/
noncomputable def grothendieckCompletion_nonnegReal_equiv_flowRange
    {G : Type*} [Group G] (Φ : Multiplicative ℝ →* G)
    (ψ : G → ℝ) (hψ : ∀ t : ℝ, ψ (Φ (Multiplicative.ofAdd t)) = t) :
    Multiplicative (GrothendieckGroup (NonnegAddSubmonoid ℝ)) ≃* Φ.range where
  toFun x :=
    Φ.rangeRestrict (Multiplicative.ofAdd (grothendieckCompletionNonnegEquiv ℝ x.toAdd))
  invFun y :=
    Multiplicative.ofAdd ((grothendieckCompletionNonnegEquiv ℝ).symm (ψ y.1))
  left_inv x := by
    change Multiplicative.ofAdd ((grothendieckCompletionNonnegEquiv ℝ).symm
      (ψ (Φ (Multiplicative.ofAdd (grothendieckCompletionNonnegEquiv ℝ x.toAdd))))) = x
    rw [hψ, AddEquiv.symm_apply_apply]
    rfl
  right_inv y := by
    apply Subtype.ext
    rcases y with ⟨g, hy⟩
    rcases hy with ⟨t, rfl⟩
    have hψt : ψ (Φ t) = t.toAdd := by
      calc ψ (Φ t) = ψ (Φ (Multiplicative.ofAdd t.toAdd)) := by rw [ofAdd_toAdd]
        _ = t.toAdd := hψ t.toAdd
    change Φ (Multiplicative.ofAdd
      ((grothendieckCompletionNonnegEquiv ℝ)
        ((grothendieckCompletionNonnegEquiv ℝ).symm (ψ (Φ t))))) = Φ t
    rw [AddEquiv.apply_symm_apply, hψt, ofAdd_toAdd]
  map_mul' x₁ x₂ := by
    have hadd :
        grothendieckCompletionNonnegEquiv ℝ (x₁ * x₂).toAdd =
          grothendieckCompletionNonnegEquiv ℝ x₁.toAdd +
            grothendieckCompletionNonnegEquiv ℝ x₂.toAdd :=
      (grothendieckCompletionNonnegEquiv ℝ).map_add x₁.toAdd x₂.toAdd
    change Φ.rangeRestrict (Multiplicative.ofAdd (grothendieckCompletionNonnegEquiv ℝ (x₁ * x₂).toAdd)) =
      Φ.rangeRestrict (Multiplicative.ofAdd (grothendieckCompletionNonnegEquiv ℝ x₁.toAdd)) *
        Φ.rangeRestrict (Multiplicative.ofAdd (grothendieckCompletionNonnegEquiv ℝ x₂.toAdd))
    rw [hadd, ofAdd_add, MonoidHom.map_mul]

theorem grothendieckCompletion_of_nonneg_mem_forwardFlowSubmonoid
    {G : Type*} [Group G] (Φ : Multiplicative ℝ →* G)
    (ψ : G → ℝ) (hψ : ∀ t : ℝ, ψ (Φ (Multiplicative.ofAdd t)) = t)
    {t : ℝ} (ht : 0 ≤ t) :
    (grothendieckCompletion_nonnegReal_equiv_flowRange Φ ψ hψ
      (Multiplicative.ofAdd (GrothendieckGroup.of ⟨t, ht⟩))).1 ∈ forwardFlowSubmonoid Φ := by
  refine ⟨t, ht, ?_⟩
  change Φ (Multiplicative.ofAdd t) =
    Φ (Multiplicative.ofAdd (grothendieckCompletionNonnegEquiv ℝ (GrothendieckGroup.of ⟨t, ht⟩)))
  have hl :
      grothendieckCompletionNonnegEquiv ℝ (GrothendieckGroup.of ⟨t, ht⟩) = t := by
    change GrothendieckGroup.lift (NonnegAddSubmonoid ℝ).subtype (GrothendieckGroup.of ⟨t, ht⟩) = t
    rw [GrothendieckGroup.lift_of]
    rfl
  rw [hl]

/-- Explicit evaluation functional `(φ : smoothDiffeomorphismSubgroup Space) ↦ φ.val 0 0` serving as a
    constructive left inverse to `smoothFlowHom s`. -/
def beltramiFlowTimeReadout (φ : smoothDiffeomorphismSubgroup Space) : ℝ :=
  φ.val 0 0

theorem beltramiFlowTimeReadout_smoothFlowHom (s t : ℝ) :
    beltramiFlowTimeReadout (smoothFlowHom s (Multiplicative.ofAdd t)) = t := by
  have hflow : (smoothFlowHom s (Multiplicative.ofAdd t)).val 0 0 = flow s t 0 0 := rfl
  rw [beltramiFlowTimeReadout, hflow, flow]
  change (0 : Space) 0 + t * Real.cos ((0 : Space) 2) = t
  rw [Pi.zero_apply, Pi.zero_apply, Real.cos_zero, mul_one, zero_add]

/-- **Klein Footnote 8 Grothendieck Completion for Beltrami Flows**: the Grothendieck completion
    of the forward-time submonoid `(NonnegAddSubmonoid ℝ)` is constructively isomorphic to the
    full reversible Beltrami 1-parameter subgroup `(smoothFlowHom s).range ≤ sdiffSubgroup volume`. -/
noncomputable def beltramiForward_grothendieckEquiv (s : ℝ) :
    Multiplicative (GrothendieckGroup (NonnegAddSubmonoid ℝ)) ≃* (smoothFlowHom s).range :=
  grothendieckCompletion_nonnegReal_equiv_flowRange
    (smoothFlowHom s) beltramiFlowTimeReadout (beltramiFlowTimeReadout_smoothFlowHom s)

theorem beltramiForward_grothendieck_of_mem_beltramiForwardSubmonoid
    (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (beltramiForward_grothendieckEquiv s
      (Multiplicative.ofAdd (GrothendieckGroup.of ⟨t, ht⟩))).1 ∈ beltramiForwardSubmonoid s := by
  unfold beltramiForwardSubmonoid
  refine Submonoid.subset_closure ⟨t, ht, ?_⟩
  change (smoothFlowHom s (Multiplicative.ofAdd
    (grothendieckCompletionNonnegEquiv ℝ (GrothendieckGroup.of ⟨t, ht⟩)))) =
    smoothFlowHom s (Multiplicative.ofAdd t)
  have hl :
      grothendieckCompletionNonnegEquiv ℝ (GrothendieckGroup.of ⟨t, ht⟩) = t := by
    change GrothendieckGroup.lift (NonnegAddSubmonoid ℝ).subtype (GrothendieckGroup.of ⟨t, ht⟩) = t
    rw [GrothendieckGroup.lift_of]
    rfl
  rw [hl]

end GrothendieckFlowCompletion

-- ============================================================================
-- 3. Grothendieck Coset Fibration ↔ Dilaton & Weyl/GW Scale Calibration
-- ============================================================================

section GrothendieckScaleFibration

/-- Explicit constructive equivalence between `sdiffSubgroup volume` and any fixed-scale fiber
    `{ x : diffScaleSubgroup volume // chiDilVolume x = chiDilVolume h }` via
    `kerFibrationFiberEquiv chiDilVolume`. -/
noncomputable def sdiff_equiv_chiDilVolume_fiber
    (h : diffScaleSubgroup (volume : Measure Space)) :
    sdiffSubgroup (volume : Measure Space) ≃
      { x : diffScaleSubgroup (volume : Measure Space) // chiDilVolume x = chiDilVolume h } :=
  let eKer : sdiffSubgroup (volume : Measure Space) ≃ chiDilVolume.ker :=
    { toFun := fun φ =>
        ⟨⟨φ.1, sdiffSubgroup_le_diffScaleSubgroup (volume : Measure Space) φ.2⟩, by
          unfold chiDilVolume
          rw [chiDil_ker_eq_sdiffSubgroup]
          exact φ.2⟩
      invFun := fun k =>
        let x : diffScaleSubgroup (volume : Measure Space) := k.1
        ⟨x.1, by
          have hk : x ∈ chiDilVolume.ker := k.2
          unfold chiDilVolume at hk
          rw [chiDil_ker_eq_sdiffSubgroup] at hk
          exact hk⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  eKer.trans (kerFibrationFiberEquiv chiDilVolume h)

private theorem liftedSheetAut_ext {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g h : LiftedSheetAut (E := E)}
    (hp : ∀ x : E, g.plus x = h.plus x) (hm : ∀ x : E, g.minus x = h.minus x) :
    g = h := by
  cases g with
  | mk gp gm =>
    cases h with
    | mk hp' hm' =>
      dsimp only at hp hm
      congr 1
      · exact ContinuousLinearEquiv.ext (funext hp)
      · exact ContinuousLinearEquiv.ext (funext hm)

/-- Scoped group structure on `LiftedSheetAut (E := E)` induced by `mulTransport`. -/
scoped instance liftedSheetAutGroup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Group (LiftedSheetAut (E := E)) where
  mul := LiftedSheetAut.mulTransport
  one := { plus := ContinuousLinearEquiv.refl ℝ E, minus := ContinuousLinearEquiv.refl ℝ E }
  inv g := { plus := g.plus.symm, minus := g.minus.symm }
  mul_assoc a b c := liftedSheetAut_ext (fun _ => rfl) (fun _ => rfl)
  one_mul a := liftedSheetAut_ext (fun _ => rfl) (fun _ => rfl)
  mul_one a := liftedSheetAut_ext (fun _ => rfl) (fun _ => rfl)
  inv_mul_cancel a := liftedSheetAut_ext
    (fun x => a.plus.symm_apply_apply x)
    (fun x => a.minus.symm_apply_apply x)

/-- Determinant-ratio character `LiftedSheetAut (E := E) →* ℝˣ` for two-sheet Weyl gauge lifts. -/
noncomputable def liftedSheetAutDetChar (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] :
    LiftedSheetAut (E := E) →* ℝˣ where
  toFun := LiftedSheetAut.determinantCharacter
  map_one' := by
    have hbal : LiftedSheetAut.IsGaugeBalanced (1 : LiftedSheetAut (E := E)) := rfl
    exact LiftedSheetAut.determinantCharacter_eq_one_of_isGaugeBalanced hbal
  map_mul' g h := LiftedSheetAut.determinantCharacter_mulTransport g h

/-- Every fiber of `liftedSheetAutDetChar` is constructively equivalent to its kernel via
    `kerFibrationFiberEquiv`. -/
noncomputable def liftedSheetAut_fiberEquiv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    (h : LiftedSheetAut (E := E)) :
    (liftedSheetAutDetChar E).ker ≃
      { x : LiftedSheetAut (E := E) // liftedSheetAutDetChar E x = liftedSheetAutDetChar E h } :=
  kerFibrationFiberEquiv (liftedSheetAutDetChar E) h

/-- Whenever a two-sheet Weyl/GW calibration `B` lies in the kernel of `liftedSheetAutDetChar`,
    both its relative GW partition ratio equals `1` and its logarithmic relative volume potential
    vanishes identically. -/
theorem weylGWTwoSheetCalibration_ker_eq_one
    {E G T Target Coeff : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    (B : WeylGWTwoSheetCalibration E G T Target Coeff)
    (hker : B.g ∈ (liftedSheetAutDetChar E).ker) :
    B.relativePartitionRatio = 1 ∧ LiftedSheetAut.logRelativeVolumePotential B.g = 0 := by
  have hdet : LiftedSheetAut.determinantCharacter B.g = 1 := hker
  have hscale : LiftedSheetAut.relativeVolumeScale B.g = 1 := by
    rw [LiftedSheetAut.relativeVolumeScale_eq_abs_character, hdet]
    simp
  refine ⟨?_, ?_⟩
  · rw [← B.relativeVolumeScale_eq_partition_ratio, hscale]
  · rw [LiftedSheetAut.logRelativeVolumePotential, hscale, Real.log_one]

end GrothendieckScaleFibration

-- ============================================================================
-- 4. Constructive ℤ/2-Involution & Krein–Weyl Anomaly Cancellation
-- ============================================================================

section KreinWeylAnomalyWiring

/-- Observable-algebra involution induced by the Beltrami ray-reversal reflection `flipXYDiffeo`. -/
noncomputable def flipXYObservableInvolution : (Space → ℝ) ≃ₐ[ℝ] (Space → ℝ) :=
  koopmanPullback ℝ flipXYDiffeo

theorem flipXYObservableInvolution_sq (f : Space → ℝ) :
    flipXYObservableInvolution (flipXYObservableInvolution f) = f := by
  funext x
  have hinv : flipXYDiffeo⁻¹ = flipXYDiffeo := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro y
    ext i
    fin_cases i <;> rfl
  change f (flipXYDiffeo⁻¹.val (flipXYDiffeo⁻¹.val x)) = f x
  rw [hinv]
  exact congrArg f (flipXYHomeomorph.left_inv x)

theorem odd_functional_eq_zero_on_flipXYEven
    (sTr : (Space → ℝ) →ₗ[ℝ] ℝ)
    (hsTr : ∀ f, sTr (flipXYObservableInvolution f) = -sTr f)
    {f : Space → ℝ} (hf : f ∈ evenSubalgebra flipXYObservableInvolution) :
    sTr f = 0 :=
  odd_functional_eq_zero_on_even flipXYObservableInvolution sTr hsTr hf

private theorem modularSignEpsilon_invol {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u : DoubledSpace E) :
    (modularSignEpsilon (E := E)) ((modularSignEpsilon (E := E)) u) = u :=
  congrArg (fun f : DoubledSpace E →L[ℝ] DoubledSpace E => f u) (modularSignEpsilon_sq (E := E))

/-- Real algebra involution on `DoubledSpace E →L[ℝ] DoubledSpace E` given by conjugation
    with the Krein sign operator `ε = modularSignEpsilon`. -/
noncomputable def kreinSheetInvolution (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    (DoubledSpace E →L[ℝ] DoubledSpace E) ≃ₐ[ℝ] (DoubledSpace E →L[ℝ] DoubledSpace E) where
  toFun T := (modularSignEpsilon (E := E)).comp (T.comp (modularSignEpsilon (E := E)))
  invFun T := (modularSignEpsilon (E := E)).comp (T.comp (modularSignEpsilon (E := E)))
  left_inv T := by
    apply ContinuousLinearMap.ext
    intro u
    change (modularSignEpsilon (E := E)) ((modularSignEpsilon (E := E))
      (T ((modularSignEpsilon (E := E)) ((modularSignEpsilon (E := E)) u)))) = T u
    rw [modularSignEpsilon_invol, modularSignEpsilon_invol]
  right_inv T := by
    apply ContinuousLinearMap.ext
    intro u
    change (modularSignEpsilon (E := E)) ((modularSignEpsilon (E := E))
      (T ((modularSignEpsilon (E := E)) ((modularSignEpsilon (E := E)) u)))) = T u
    rw [modularSignEpsilon_invol, modularSignEpsilon_invol]
  map_mul' S T := by
    apply ContinuousLinearMap.ext
    intro u
    change (modularSignEpsilon (E := E)) (S (T ((modularSignEpsilon (E := E)) u))) =
      (modularSignEpsilon (E := E)) (S ((modularSignEpsilon (E := E))
        ((modularSignEpsilon (E := E)) (T ((modularSignEpsilon (E := E)) u)))))
    rw [modularSignEpsilon_invol]
  map_add' S T := by
    apply ContinuousLinearMap.ext
    intro u
    simp
  commutes' r := by
    apply ContinuousLinearMap.ext
    intro u
    rw [Algebra.algebraMap_eq_smul_one]
    change (modularSignEpsilon (E := E)) (r • (modularSignEpsilon (E := E)) u) = r • u
    rw [map_smul, modularSignEpsilon_invol]

/-- Every lifted two-sheet operator `LiftedSheetAut.liftedOperator g` lies in the Krein-even
    subalgebra `evenSubalgebra (kreinSheetInvolution E)`. -/
theorem liftedOperator_mem_evenSubalgebra_krein {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    (g : LiftedSheetAut (E := E)) :
    LiftedSheetAut.liftedOperator g ∈ evenSubalgebra (kreinSheetInvolution E) := by
  change kreinSheetInvolution E (LiftedSheetAut.liftedOperator g) =
    LiftedSheetAut.liftedOperator g
  apply ContinuousLinearMap.ext
  intro u
  have hu : u = to_doubled (WithLp.fst u) (WithLp.snd u) := by
    apply DoubledSpace.ext <;> simp [to_doubled]
  have hL : ∀ x xi : E,
      (modularSignEpsilon (E := E)) (LiftedSheetAut.liftedOperator g
        ((modularSignEpsilon (E := E)) (to_doubled x xi))) =
        LiftedSheetAut.liftedOperator g (to_doubled x xi) := by
    intro x xi
    have heps1 : (modularSignEpsilon (E := E)) (to_doubled x xi) = to_doubled x (-xi) := by
      apply DoubledSpace.ext <;>
        simp [modularSignEpsilon, spectral_epsilon, to_doubled]
    have heps2 : ∀ a b : E,
        (modularSignEpsilon (E := E)) (to_doubled a (-b)) = to_doubled a b := by
      intro a b
      apply DoubledSpace.ext <;>
        simp [modularSignEpsilon, spectral_epsilon, to_doubled]
    rw [heps1, LiftedSheetAut.liftedOperator, dualSheetPairLift_apply_to_doubled, map_neg, heps2,
      dualSheetPairLift_apply_to_doubled]
  calc kreinSheetInvolution E (LiftedSheetAut.liftedOperator g) u
      = (modularSignEpsilon (E := E)) (LiftedSheetAut.liftedOperator g
          ((modularSignEpsilon (E := E)) u)) := rfl
    _ = (modularSignEpsilon (E := E)) (LiftedSheetAut.liftedOperator g
          ((modularSignEpsilon (E := E)) (to_doubled (WithLp.fst u) (WithLp.snd u)))) := by
        nth_rw 1 [hu]
    _ = LiftedSheetAut.liftedOperator g (to_doubled (WithLp.fst u) (WithLp.snd u)) :=
        hL (WithLp.fst u) (WithLp.snd u)
    _ = LiftedSheetAut.liftedOperator g u := by rw [← hu]

/-- Every Krein-odd supertrace functional vanishes identically on every sheetwise lifted
    operator `LiftedSheetAut.liftedOperator g`. -/
theorem krein_odd_functional_eq_zero_on_liftedOperator {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    (g : LiftedSheetAut (E := E))
    (sTr : (DoubledSpace E →L[ℝ] DoubledSpace E) →ₗ[ℝ] ℝ)
    (hsTr : ∀ T, sTr (kreinSheetInvolution E T) = -sTr T) :
    sTr (LiftedSheetAut.liftedOperator g) = 0 :=
  odd_functional_eq_zero_on_even
    (kreinSheetInvolution E) sTr hsTr (liftedOperator_mem_evenSubalgebra_krein g)

end KreinWeylAnomalyWiring

end InfoGeometry.Canonical.NoncommutativeOperatorErlangenWiring

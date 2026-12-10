/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import InfoGeometry.Algebra.Grothendieck
import InfoGeometry.Algebra.GrothendieckRing
import InfoGeometry.Categorical.GrothendieckCompletionFunctor
import InfoGeometry.Canonical.ArnoldBeltramiCotangentTransport
import InfoGeometry.Canonical.ArnoldInformationGeometry
import InfoGeometry.Canonical.BostConnesKTheory
import InfoGeometry.Canonical.ConstructiveGRRClosedImmersionBridge
import InfoGeometry.Canonical.GrassmannianGrothendieckRing
import InfoGeometry.Canonical.GrothendieckFrobeniusGromovWittenUnifiedBridge
import InfoGeometry.Canonical.LieFlowDilatonSymFactorization
import InfoGeometry.Canonical.LieFlowLogJacobianBridge
import InfoGeometry.Canonical.PeirceProjectorGrothendieckClass
import InfoGeometry.Canonical.ProjectiveSpaceGrothendieckRing
import InfoGeometry.Canonical.SmoothDiffeomorphismDensityOrbit
import InfoGeometry.Canonical.SouriauCoadjointOrbitBridge
import InfoGeometry.Canonical.WeylGaugeGWProjectiveScaleCalibration
import InfoGeometry.Erlangen.InvariantGeometry
import InfoGeometry.OperatorAlgebra.ErlangenJaynesGromov
import InfoGeometry.OperatorAlgebra.OperatorialKillingAutomorphism
import InfoGeometry.Projective.KleinErlangenProgramGroupsAndProjectiveTransfer
import InfoGeometry.QuantumGeometry.GromovWittenGrothendieck

/-!
# Constructive Erlangen–Gromov–Souriau–Grothendieck Operator Bridge

This standalone module unifies the five historical geometric lanes—Klein's Erlangen Program
(§4 `Abbildung`, Footnote 8, coset subordination), Grothendieck's algebraic/categorical
completions, fibrations, `K₀`/`GRR`, Gromov's equivariant coarse-graining and Gromov–Witten
quantum rings, Arnold's `SDiff(Space, volume)` and Beltrami shear flows, and Souriau's coadjoint
orbits—on top of noncommutative operator algebras (`OperatorialKillingAutomorphism`,
`ErlangenJaynesGromov`, `PeirceSpine`, `BostConnesKTheory`, `ConstructiveGRRClosedImmersionBridge`).

Every generic algebraic layer (`section ChoiceFree*`, Layer A in Sections 1–6) is strictly
constructive and `Classical.choice`-free (`[]` / `{propext}` / `{propext, Quot.sound}`), with
zero `noncomputable`. Concrete real-analytic, Lebesgue-measure, `SL(3, ℝ)`, `CategoryTheory`,
`BostConnesKMS`, and Mathlib `QuotientGroup` instantiations form
Layer B.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.ErlangenGromovSouriauGrothendieckBridge

universe uR uA uB uG uX uY uS uT

/-! ## Private Choice-Free Algebraic Map Helpers -/

private theorem addHom_map_zero {M N : Type*} [AddMonoid M] [AddMonoid N] (f : M →+ N) :
    f 0 = 0 :=
  map_zero f

private theorem addHom_map_neg {M N : Type*} [AddGroup M] [AddGroup N] (f : M →+ N) (x : M) :
    f (-x) = -f x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← map_add f (-x) x, neg_add_cancel, addHom_map_zero f]

private theorem addHom_map_sub {M N : Type*} [AddGroup M] [AddGroup N] (f : M →+ N) (x y : M) :
    f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, map_add f x (-y), addHom_map_neg f y, ← sub_eq_add_neg]

private theorem algEquiv_map_zero {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (α : A ≃ₐ[R] A) : α 0 = 0 := by
  have h : α 0 + α 0 = α 0 + 0 := by
    rw [← map_add α 0 0, add_zero, add_zero]
  exact add_left_cancel h

private theorem monoidHom_map_inv {G H : Type*} [Group G] [Group H] (f : G →* H) (g : G) :
    f g⁻¹ = (f g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul f g⁻¹ g, inv_mul_cancel, map_one f]

/-! ## Section 1: Explicit Finite-Word Invariance -/

section ErlangenGaloisSection

section ChoiceFreeGalois

variable {G : Type uG} {X : Type uX} [Group G] [MulAction G X]

/-- Choice-free evaluation of a finite signed word of 1-parameter flow generators. -/
def evalFlowWord {T : Type uT} [Monoid T] (w : List ((T →* G) × T × Bool)) : G :=
  w.foldr (fun p acc => cond p.2.2 (p.1 p.2.1) (p.1 p.2.1)⁻¹ * acc) 1

/-- Every signed finite word from flows fixing `ℐ` also fixes `ℐ`. -/
theorem evalFlowWord_mem_fixingSubgroup {T : Type uT} [Monoid T] (ℐ : Set X) (ℱ : Set (T →* G))
    (hℱ : ∀ Φ ∈ ℱ, ∀ t : T, Φ t ∈ _root_.fixingSubgroup G ℐ)
    (w : List ((T →* G) × T × Bool)) (hw : ∀ p ∈ w, p.1 ∈ ℱ) :
    evalFlowWord w ∈ _root_.fixingSubgroup G ℐ := by
  induction w with
  | nil =>
    exact (_root_.fixingSubgroup G ℐ).one_mem
  | cons p ws ih =>
    have hp : p.1 p.2.1 ∈ _root_.fixingSubgroup G ℐ :=
      hℱ p.1 (hw p List.mem_cons_self) p.2.1
    have hws : evalFlowWord ws ∈ _root_.fixingSubgroup G ℐ :=
      ih fun q hq => hw q (List.mem_cons_of_mem p hq)
    have hstep : cond p.2.2 (p.1 p.2.1) (p.1 p.2.1)⁻¹ ∈ _root_.fixingSubgroup G ℐ := by
      cases p.2.2
      · exact (_root_.fixingSubgroup G ℐ).inv_mem hp
      · exact hp
    exact (_root_.fixingSubgroup G ℐ).mul_mem hstep hws

end ChoiceFreeGalois

end ErlangenGaloisSection

/-! ## Section 2: Koopman Pullback, Gromov Coarse-Graining, `OperatorErlangenSystem`, Arnold `SDiff`, `SL(3, ℝ)` & Souriau -/

section KoopmanAndGromov

section ChoiceFreeKoopman

open InfoGeometry.OperatorAlgebra.ErlangenJaynesGromov

/-- Constructive Koopman observable pullback `(g • f)(x) = f (g⁻¹ • x)` as an `R`-algebra
automorphism `(X → R) ≃ₐ[R] (X → R)`. -/
def koopmanPullback (R : Type uR) {G : Type uG} {X : Type uX}
    [CommRing R] [Group G] [MulAction G X] (g : G) :
    (X → R) ≃ₐ[R] (X → R) where
  toFun f x := f (g⁻¹ • x)
  invFun f x := f (g • x)
  left_inv f := by
    funext x
    change f (g⁻¹ • (g • x)) = f x
    rw [← mul_smul, inv_mul_cancel, one_smul]
  right_inv f := by
    funext x
    change f (g • (g⁻¹ • x)) = f x
    rw [← mul_smul, mul_inv_cancel, one_smul]
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem koopmanPullback_apply (R : Type uR) {G : Type uG} {X : Type uX}
    [CommRing R] [Group G] [MulAction G X] (g : G) (f : X → R) (x : X) :
    koopmanPullback R g f x = f (g⁻¹ • x) := by
  dsimp [koopmanPullback]
  exact Eq.refl (f (g⁻¹ • x))

/-- Group homomorphism `G →* ((X → R) ≃ₐ[R] (X → R))` realizing the Koopman action. -/
def koopmanHom (R : Type uR) (G : Type uG) (X : Type uX)
    [CommRing R] [Group G] [MulAction G X] :
    G →* ((X → R) ≃ₐ[R] (X → R)) where
  toFun := koopmanPullback R
  map_one' := by
    apply AlgEquiv.ext
    intro f
    funext x
    change f ((1 : G)⁻¹ • x) = f x
    rw [inv_one, one_smul]
  map_mul' g h := by
    apply AlgEquiv.ext
    intro f
    funext x
    change f ((g * h)⁻¹ • x) = f (h⁻¹ • (g⁻¹ • x))
    rw [mul_inv_rev, mul_smul]

/-- Gromov coarse-graining observable pullback `(Y → R) →ₐ[R] (X → R)` along `π : X → Y`. -/
def gromovCoarseGrainHom (R : Type uR) {X : Type uX} {Y : Type uY}
    [CommRing R] (π : X → Y) : (Y → R) →ₐ[R] (X → R) where
  toFun f x := f (π x)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem gromovCoarseGrainHom_apply (R : Type uR) {X : Type uX} {Y : Type uY}
    [CommRing R] (π : X → Y) (f : Y → R) (x : X) :
    gromovCoarseGrainHom R π f x = f (π x) := by
  dsimp [gromovCoarseGrainHom]
  exact Eq.refl (f (π x))

/-- Gromov coarse-graining intertwines the Koopman pullback whenever `π` is `G`-equivariant. -/
theorem gromovCoarseGrain_intertwines_koopman (R : Type uR) {G : Type uG}
    {X : Type uX} {Y : Type uY} [CommRing R] [Group G] [MulAction G X] [MulAction G Y]
    (π : X → Y) (hπ : ∀ g : G, ∀ x : X, π (g • x) = g • π x)
    (g : G) (f : Y → R) :
    koopmanPullback R g (gromovCoarseGrainHom R π f) =
      gromovCoarseGrainHom R π (koopmanPullback R g f) := by
  funext x
  change f (π (g⁻¹ • x)) = f (g⁻¹ • π x)
  have hinv : π (g⁻¹ • x) = g⁻¹ • π x := hπ g⁻¹ x
  rw [hinv]

/-- `OperatorErlangenSystem` induced by the Koopman pullback of `MulAction G X`. -/
def koopmanOperatorErlangenSystem (R : Type uR) (X : Type uX) (G : Type uG)
    [CommRing R] [Group G] [MulAction G X] :
    OperatorErlangenSystem R (X → R) G where
  act g := (koopmanHom R G X g).toAlgHom
  act_one f := by
    change (koopmanHom R G X 1) f = f
    rw [map_one (koopmanHom R G X)]
    rfl
  act_mul g h f := by
    change (koopmanHom R G X (g * h)) f = (koopmanHom R G X g) ((koopmanHom R G X h) f)
    rw [map_mul (koopmanHom R G X) g h]
    rfl

/-- `OperatorErlangenSystem` pulled back along any monoid homomorphism `ρ : H →* G`. -/
def homKoopmanErlangenSystem (R : Type uR) (X : Type uX) {H : Type uS} {G : Type uG}
    [CommRing R] [Monoid H] [Group G] [MulAction G X] (ρ : H →* G) :
    OperatorErlangenSystem R (X → R) H where
  act h := (koopmanHom R G X (ρ h)).toAlgHom
  act_one f := by
    change (koopmanHom R G X (ρ 1)) f = f
    rw [map_one ρ, map_one (koopmanHom R G X)]
    rfl
  act_mul h₁ h₂ f := by
    change (koopmanHom R G X (ρ (h₁ * h₂))) f =
      (koopmanHom R G X (ρ h₁)) ((koopmanHom R G X (ρ h₂)) f)
    rw [map_mul ρ h₁ h₂, map_mul (koopmanHom R G X) (ρ h₁) (ρ h₂)]
    rfl

/-- Submonoid specialization of the Koopman `OperatorErlangenSystem`. -/
def submonoidKoopmanErlangenSystem (R : Type uR) (X : Type uX) {G : Type uG}
    [CommRing R] [Group G] [MulAction G X] (M : Submonoid G) :
    OperatorErlangenSystem R (X → R) M :=
  homKoopmanErlangenSystem R X M.subtype

/-- Equivariant algebra morphism between Koopman `OperatorErlangenSystem`s induced by `π : X → Y`. -/
def gromovCoarseGrainEquivariantAlgHom (R : Type uR) {G : Type uG}
    {X : Type uX} {Y : Type uY} [CommRing R] [Group G] [MulAction G X] [MulAction G Y]
    (π : X → Y) (hπ : ∀ g : G, ∀ x : X, π (g • x) = g • π x) :
    OperatorErlangenSystem.EquivariantAlgHom
      (koopmanOperatorErlangenSystem R Y G)
      (koopmanOperatorErlangenSystem R X G) where
  toAlgHom := gromovCoarseGrainHom R π
  equivariant g f := (gromovCoarseGrain_intertwines_koopman R π hπ g f).symm

/-- Idempotent equivariant coarse-graining `π : X → X` gives a `SemigroupProjection` on the
Koopman observable algebra `X → R`. -/
def koopmanSemigroupProjection (R : Type uR) {G : Type uG} {X : Type uX}
    [CommRing R] [Group G] [MulAction G X]
    (π : X → X) (hπ_idem : ∀ x : X, π (π x) = π x)
    (hπ_eq : ∀ g : G, ∀ x : X, π (g • x) = g • π x) :
    (koopmanOperatorErlangenSystem R X G).SemigroupProjection where
  project := gromovCoarseGrainHom R π
  idempotent f := by
    funext x
    change f (π (π x)) = f (π x)
    rw [hπ_idem x]
  equivariant g f := (gromovCoarseGrain_intertwines_koopman R π hπ_eq g f).symm

end ChoiceFreeKoopman

section ArnoldSL3SouriauAndM1

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal NNReal Matrix
open InfoGeometry.Canonical
open InfoGeometry.Canonical.NavierStokesShearReconstruction
open InfoGeometry.Canonical.ArnoldBeltramiFlow
open InfoGeometry.Canonical.ArnoldInformationGeometry
open InfoGeometry.Canonical.SouriauCoadjointOrbitBridge
open InfoGeometry.OperatorAlgebra
open InfoGeometry.OperatorAlgebra.ErlangenJaynesGromov

/-- Closed noncommutativity witness on `Matrix (Fin 3) (Fin 3) ℝ` (OpenGauss T16). -/
theorem mat3_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  InfoGeometry.OperatorAlgebra.mat3R_noncommutative

/-- Spatial point evaluation `MulAction` of `smoothDiffeomorphismSubgroup E` on `E`. -/
@[instance_reducible]
local instance smoothDiffeoPointAction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    MulAction (smoothDiffeomorphismSubgroup E) E where
  smul φ x := φ.val x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Matching `koopmanPullback` with Mathlib's `AlgEquiv.piCongrLeft'` for `smoothDiffeomorphismSubgroup`. -/
theorem koopmanPullback_eq_piCongrLeft {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : smoothDiffeomorphismSubgroup E) (f : E → ℝ) :
    koopmanPullback ℝ φ f =
      AlgEquiv.piCongrLeft' ℝ (fun _ : E => ℝ) φ.val.toEquiv f := by
  funext x
  rfl

/-- `SDiff(E, μ)` as a subgroup of `smoothDiffeomorphismSubgroup E`. -/
def sdiffSubgroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) :
    Subgroup (smoothDiffeomorphismSubgroup E) :=
  (smoothVolumePreservingSubgroup μ).comap (smoothDiffeomorphismSubgroup E).subtype

theorem sdiffSubgroup_eq_measure_stabilizer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) :
    sdiffSubgroup μ = MulAction.stabilizer (smoothDiffeomorphismSubgroup E) μ :=
  (measure_stabilizer_eq_comap μ).symm

theorem sdiff_fixingSubgroup_measure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) :
    sdiffSubgroup μ = _root_.fixingSubgroup (smoothDiffeomorphismSubgroup E)
      ({μ} : Set (Measure E)) := by
  rw [sdiffSubgroup_eq_measure_stabilizer]
  ext φ
  rw [MulAction.mem_stabilizer_iff, _root_.mem_fixingSubgroup_iff]
  simp

/-- Forward-time submonoid `{Φ (ofAdd t) | 0 ≤ t}` of a 1-parameter group `Φ`. -/
def forwardFlowSubmonoid {G : Type*} [Group G] (Φ : Multiplicative ℝ →* G) : Submonoid G where
  carrier := {g | ∃ t : ℝ, 0 ≤ t ∧ Φ (Multiplicative.ofAdd t) = g}
  one_mem' := ⟨0, le_rfl, Φ.map_one⟩
  mul_mem' := by
    rintro _ _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩
    refine ⟨t₁ + t₂, add_nonneg ht₁ ht₂, ?_⟩
    rw [ofAdd_add, Φ.map_mul]

/-- Forward-time Beltrami submonoid inside `smoothDiffeomorphismSubgroup Space`. -/
def beltramiForwardSubmonoid (s : ℝ) : Submonoid (smoothDiffeomorphismSubgroup Space) :=
  forwardFlowSubmonoid (smoothFlowHom s)

theorem beltramiForwardSubmonoid_le_sdiff (s : ℝ) :
    (beltramiForwardSubmonoid s : Set (smoothDiffeomorphismSubgroup Space)) ⊆
      (sdiffSubgroup (volume : Measure Space) : Set (smoothDiffeomorphismSubgroup Space)) := by
  rintro _ ⟨t, _, rfl⟩
  rw [SetLike.mem_coe, sdiffSubgroup_eq_measure_stabilizer]
  exact smoothFlowHom_mem_stabilizer s (Multiplicative.ofAdd t)

/-- Explicit constructive `0`-coordinate retract `(smoothFlowHom s (ofAdd t)).val 0 0 = t`. -/
theorem smoothFlowHom_retract (s t : ℝ) :
    (smoothFlowHom s (Multiplicative.ofAdd t)).val (0 : Space) 0 = t := by
  change flow s t (0 : Space) 0 = t
  simp only [flow, Matrix.cons_val_zero, Pi.zero_apply, Real.cos_zero, mul_one, zero_add]

/-- Klein Footnote 8 countermodel on `Space`: the forward Beltrami flow submonoid at `s = 1`
contains `smoothFlowHom 1 (ofAdd 1)` whose inverse is outside the submonoid. -/
theorem klein_fn8_beltrami_forward_submonoid_not_group :
    smoothFlowHom 1 (Multiplicative.ofAdd (1 : ℝ)) ∈ beltramiForwardSubmonoid 1 ∧
      (smoothFlowHom 1 (Multiplicative.ofAdd (1 : ℝ)))⁻¹ ∉ beltramiForwardSubmonoid 1 := by
  refine ⟨⟨1, zero_le_one, rfl⟩, ?_⟩
  rintro ⟨t, ht0, htEq⟩
  have hinv : (smoothFlowHom 1 (Multiplicative.ofAdd (1 : ℝ)))⁻¹ =
      smoothFlowHom 1 (Multiplicative.ofAdd (-1 : ℝ)) := by
    rw [← (smoothFlowHom 1).map_inv, ofAdd_neg]
  rw [hinv] at htEq
  have hx := congrArg (fun φ : smoothDiffeomorphismSubgroup Space => φ.val (0 : Space) 0) htEq
  rw [smoothFlowHom_retract 1 t, smoothFlowHom_retract 1 (-1)] at hx
  linarith

/-- Continuous linear map on `Space = Fin 3 → ℝ` represented by a `3 × 3` matrix. -/
def gl3MatrixCLM (A : Matrix (Fin 3) (Fin 3) ℝ) : Space →L[ℝ] Space where
  toLinearMap := Matrix.toLin' A
  cont := by
    apply continuous_pi
    intro i
    change Continuous (fun x : Space => ∑ j : Fin 3, A i j * x j)
    fun_prop

private theorem gl3_det_ne_zero (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    Matrix.det (g : Matrix (Fin 3) (Fin 3) ℝ) ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det (g : Matrix (Fin 3) (Fin 3) ℝ)).mp (Units.isUnit g)).ne_zero

/-- Homeomorphism of `Space` induced by `g : GL(3, ℝ)`. -/
def gl3Homeomorph (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Space ≃ₜ Space where
  toFun x := (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x
  invFun x := ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ x
  left_inv x := by
    change ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  right_inv x := by
    change (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (((↑g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  continuous_toFun := (gl3MatrixCLM (g : Matrix (Fin 3) (Fin 3) ℝ)).continuous
  continuous_invFun := (gl3MatrixCLM ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ))).continuous

/-- Faithful group homomorphism `GL(3, ℝ) →* smoothDiffeomorphismSubgroup Space`. -/
def gl3ToDiffeo : Matrix.GeneralLinearGroup (Fin 3) ℝ →* smoothDiffeomorphismSubgroup Space where
  toFun g := ⟨gl3Homeomorph g,
    (gl3MatrixCLM (g : Matrix (Fin 3) (Fin 3) ℝ)).contDiff,
    (gl3MatrixCLM ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ))).contDiff⟩
  map_one' := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    change (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = x
    simp only [Matrix.one_mulVec]
  map_mul' g h := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    change ((g : Matrix (Fin 3) (Fin 3) ℝ) * (h : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ x =
      (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ((h : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x)
    rw [Matrix.mulVec_mulVec]

@[simp]
theorem gl3ToDiffeo_apply (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) (x : Space) :
    (gl3ToDiffeo g).val x = (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x := by
  dsimp [gl3ToDiffeo, gl3Homeomorph]
  exact Eq.refl ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x)

theorem gl3ToDiffeo_smul_volume (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    gl3ToDiffeo g • (volume : Measure Space) =
      ENNReal.ofReal |(Matrix.det (g : Matrix (Fin 3) (Fin 3) ℝ))⁻¹| • volume := by
  have hdet0 : LinearMap.det (Matrix.toLin' (g : Matrix (Fin 3) (Fin 3) ℝ)) ≠ 0 := by
    rw [LinearMap.det_toLin']
    exact gl3_det_ne_zero g
  have hmap : gl3ToDiffeo g • (volume : Measure Space) =
      Measure.map (Matrix.toLin' (g : Matrix (Fin 3) (Fin 3) ℝ)) (volume : Measure Space) :=
    rfl
  rw [hmap, Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hdet0 (volume : Measure Space),
    LinearMap.det_toLin']

/-- Constructive inclusion `SL(3, ℝ) →* GL(3, ℝ)`. -/
def sl3ToGL3 : Matrix.SpecialLinearGroup (Fin 3) ℝ →* Matrix.GeneralLinearGroup (Fin 3) ℝ where
  toFun g := ⟨g.1, g⁻¹.1,
    by rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one],
    by rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]⟩
  map_one' := Units.ext Matrix.SpecialLinearGroup.coe_one
  map_mul' g h := Units.ext (Matrix.SpecialLinearGroup.coe_mul g h)

theorem sl3_mem_sdiffSubgroup (g : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
    gl3ToDiffeo (sl3ToGL3 g) ∈ sdiffSubgroup (volume : Measure Space) := by
  rw [sdiffSubgroup_eq_measure_stabilizer, MulAction.mem_stabilizer_iff, gl3ToDiffeo_smul_volume]
  have hdet : Matrix.det ((sl3ToGL3 g : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    g.2
  simp only [hdet, inv_one, abs_one, ENNReal.ofReal_one, one_smul]

/-- Faithful group homomorphism `SL(3, ℝ) →* sdiffSubgroup volume`. -/
def sl3ToSDiff :
    Matrix.SpecialLinearGroup (Fin 3) ℝ →* sdiffSubgroup (volume : Measure Space) where
  toFun g := ⟨gl3ToDiffeo (sl3ToGL3 g), sl3_mem_sdiffSubgroup g⟩
  map_one' := by
    apply Subtype.ext
    change gl3ToDiffeo (sl3ToGL3 1) = 1
    rw [sl3ToGL3.map_one, gl3ToDiffeo.map_one]
  map_mul' g h := by
    apply Subtype.ext
    change gl3ToDiffeo (sl3ToGL3 (g * h)) = gl3ToDiffeo (sl3ToGL3 g) * gl3ToDiffeo (sl3ToGL3 h)
    rw [sl3ToGL3.map_mul, gl3ToDiffeo.map_mul]

/-- Trace momentum functional on `sl(3, ℝ)` representing `M ∈ M₃(ℝ)`. -/
def sl3TraceMomentum (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Module.Dual ℝ (LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) where
  toFun A := Matrix.trace (M * A.1)
  map_add' A B := by
    change Matrix.trace (M * (A.1 + B.1)) = Matrix.trace (M * A.1) + Matrix.trace (M * B.1)
    rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' r A := by
    change Matrix.trace (M * (r • A.1)) = r * Matrix.trace (M * A.1)
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Frobenius inner product metric on `sl(3, ℝ)`. -/
def sl3FrobeniusMetric :
    LieAlgebra.SpecialLinear.sl (Fin 3) ℝ →ₗ[ℝ]
      LieAlgebra.SpecialLinear.sl (Fin 3) ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun A B => Matrix.trace (A.1ᵀ * B.1))
    (fun A₁ A₂ B => by
      change Matrix.trace ((A₁.1 + A₂.1)ᵀ * B.1) =
        Matrix.trace (A₁.1ᵀ * B.1) + Matrix.trace (A₂.1ᵀ * B.1)
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add])
    (fun r A B => by
      change Matrix.trace ((r • A.1)ᵀ * B.1) = r * Matrix.trace (A.1ᵀ * B.1)
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul])
    (fun A B₁ B₂ => by
      change Matrix.trace (A.1ᵀ * (B₁.1 + B₂.1)) =
        Matrix.trace (A.1ᵀ * B₁.1) + Matrix.trace (A.1ᵀ * B₂.1)
      rw [Matrix.mul_add, Matrix.trace_add])
    (fun r A B => by
      change Matrix.trace (A.1ᵀ * (r • B.1)) = r * Matrix.trace (A.1ᵀ * B.1)
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul])

theorem sl3FrobeniusMetric_symm (A B : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) :
    sl3FrobeniusMetric A B = sl3FrobeniusMetric B A := by
  change Matrix.trace (A.1ᵀ * B.1) = Matrix.trace (B.1ᵀ * A.1)
  rw [← Matrix.trace_transpose (B.1ᵀ * A.1), Matrix.transpose_mul, Matrix.transpose_transpose]

theorem sl3FrobeniusMetric_nonneg (A : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) :
    0 ≤ sl3FrobeniusMetric A A := by
  change 0 ≤ Matrix.trace (A.1ᵀ * A.1)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (A.1 j i)

/-- Souriau Quantum Geometric Tensor on `sl(3, ℝ)`. -/
def sl3SouriauQGT (M : Matrix (Fin 3) (Fin 3) ℝ)
    (A B : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) : ℂ :=
  souriauQGT sl3FrobeniusMetric (sl3TraceMomentum M) A B

/-- Combined Souriau Onsager–Casimir system on `sl(3, ℝ)`. -/
def sl3SouriauOnsagerSystem (M : Matrix (Fin 3) (Fin 3) ℝ) :
    InfoGeometry.Thermo.OnsagerClosure.OnsagerCasimirSystem
      (LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) :=
  souriauOnsagerSystem sl3FrobeniusMetric (sl3TraceMomentum M)
    sl3FrobeniusMetric_symm sl3FrobeniusMetric_nonneg

theorem sl3_coadjointAction_traceMomentum
    (M : Matrix (Fin 3) (Fin 3) ℝ) (A B : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) :
    coadjointAction A (sl3TraceMomentum M) B =
      Matrix.trace ((A.1 * M - M * A.1) * B.1) := by
  change -(Matrix.trace (M * ⁅A, B⁆.1)) = Matrix.trace ((A.1 * M - M * A.1) * B.1)
  rw [LieAlgebra.SpecialLinear.sl_bracket, Matrix.mul_sub, Matrix.trace_sub, neg_sub,
    Matrix.sub_mul, Matrix.trace_sub]
  have hcyc1 : Matrix.trace (M * (B.1 * A.1)) = Matrix.trace ((A.1 * M) * B.1) := by
    rw [Matrix.trace_mul_comm M (B.1 * A.1), Matrix.mul_assoc,
      Matrix.trace_mul_comm B.1 (A.1 * M)]
  have hcyc2 : Matrix.trace (M * (A.1 * B.1)) = Matrix.trace ((M * A.1) * B.1) := by
    rw [Matrix.mul_assoc]
  rw [hcyc1, hcyc2]

theorem sl3_kksForm_traceMomentum
    (M : Matrix (Fin 3) (Fin 3) ℝ) (A B : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) :
    SouriauKKS.kksForm (sl3TraceMomentum M) A B =
      Matrix.trace (M * (A.1 * B.1 - B.1 * A.1)) := by
  rw [kksForm_eq_neg_coadjointAction, sl3_coadjointAction_traceMomentum]
  rw [Matrix.sub_mul, Matrix.trace_sub, neg_sub, Matrix.mul_sub, Matrix.trace_sub]
  have h1 : Matrix.trace ((M * A.1) * B.1) = Matrix.trace (M * (A.1 * B.1)) := by
    rw [Matrix.mul_assoc]
  have h2 : Matrix.trace ((A.1 * M) * B.1) = Matrix.trace (M * (B.1 * A.1)) := by
    rw [Matrix.trace_mul_comm (A.1 * M) B.1, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (B.1 * A.1) M]
  rw [h1, h2]

theorem sl3_coadjoint_pairing_ad_invariant
    (g : Matrix.SpecialLinearGroup (Fin 3) ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (A : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) :
    Matrix.trace ((g.1 * M * g⁻¹.1) * (g.1 * A.1 * g⁻¹.1)) = Matrix.trace (M * A.1) := by
  have hmul_inv : g⁻¹.1 * g.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hcancel : (g.1 * M * g⁻¹.1) * (g.1 * A.1 * g⁻¹.1) = g.1 * (M * A.1) * g⁻¹.1 := by
    calc
      (g.1 * M * g⁻¹.1) * (g.1 * A.1 * g⁻¹.1) =
          g.1 * M * (g⁻¹.1 * g.1) * A.1 * g⁻¹.1 := by simp only [Matrix.mul_assoc]
      _ = g.1 * (M * A.1) * g⁻¹.1 := by rw [hmul_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hcancel, Matrix.trace_mul_cycle]
  rw [← Matrix.mul_assoc, hmul_inv, Matrix.one_mul]

/-- Concrete `OperatorErlangenSystem` (1): smooth diffeomorphisms acting by Koopman pullback on
`Space → ℝ`. -/
def smoothDiffeoObservableErlangenSystem :
    OperatorErlangenSystem ℝ (Space → ℝ) (smoothDiffeomorphismSubgroup Space) :=
  koopmanOperatorErlangenSystem ℝ Space (smoothDiffeomorphismSubgroup Space)

/-- Concrete `OperatorErlangenSystem` (2): `SDiff(Space, volume)` acting by Koopman pullback on
`Space → ℝ`. -/
def sdiffObservableErlangenSystem :
    OperatorErlangenSystem ℝ (Space → ℝ) (sdiffSubgroup (volume : Measure Space)) :=
  homKoopmanErlangenSystem ℝ Space (sdiffSubgroup (volume : Measure Space)).subtype

theorem sdiffObservable_integrable_iff
    (φ : sdiffSubgroup (volume : Measure Space)) (f : Space → ℝ) :
    Integrable (sdiffObservableErlangenSystem.act φ f) (volume : Measure Space) ↔
      Integrable f (volume : Measure Space) := by
  let e : Space ≃ᵐ Space := φ.1.val.toMeasurableEquiv
  have hmp : MeasurePreserving e (volume : Measure Space) volume := φ.2.2.2
  have hsymm : MeasurePreserving e.symm (volume : Measure Space) volume := hmp.symm
  change Integrable (fun x => f (e.symm x)) (volume : Measure Space) ↔
    Integrable f (volume : Measure Space)
  exact hsymm.integrable_comp_emb e.symm.measurableEmbedding

theorem sdiffObservable_integral_eq
    (φ : sdiffSubgroup (volume : Measure Space)) (f : Space → ℝ) :
    ∫ x, sdiffObservableErlangenSystem.act φ f x ∂(volume : Measure Space) =
      ∫ x, f x ∂(volume : Measure Space) := by
  let e : Space ≃ᵐ Space := φ.1.val.toMeasurableEquiv
  have hmp : MeasurePreserving e (volume : Measure Space) volume := φ.2.2.2
  have hsymm : MeasurePreserving e.symm (volume : Measure Space) volume := hmp.symm
  change ∫ x, f (e.symm x) ∂(volume : Measure Space) = ∫ x, f x ∂(volume : Measure Space)
  exact hsymm.integral_comp' f

/-- Concrete `OperatorErlangenSystem` (3): `SL(3, ℝ)` acting by Koopman pullback on `Space → ℝ`. -/
def sl3ObservableErlangenSystem :
    OperatorErlangenSystem ℝ (Space → ℝ) (Matrix.SpecialLinearGroup (Fin 3) ℝ) :=
  homKoopmanErlangenSystem ℝ Space (gl3ToDiffeo.comp sl3ToGL3)

/-- Concrete `OperatorErlangenSystem` (4a): general forward flow submonoid acting by Koopman pullback
on `Space → ℝ`. -/
def forwardFlowObservableErlangenSystem {G : Type*} [Group G]
    (ρ : G →* smoothDiffeomorphismSubgroup Space) (Φ : Multiplicative ℝ →* G) :
    OperatorErlangenSystem ℝ (Space → ℝ) (forwardFlowSubmonoid Φ) :=
  homKoopmanErlangenSystem ℝ Space (ρ.comp (forwardFlowSubmonoid Φ).subtype)

/-- Concrete `OperatorErlangenSystem` (4b): Beltrami forward flow submonoid acting by Koopman pullback
on `Space → ℝ`. -/
def beltramiForwardObservableErlangenSystem (s : ℝ) :
    OperatorErlangenSystem ℝ (Space → ℝ) (beltramiForwardSubmonoid s) :=
  submonoidKoopmanErlangenSystem ℝ Space (beltramiForwardSubmonoid s)

attribute [local instance] InfoGeometry.OperatorAlgebra.autStateAction
  InfoGeometry.OperatorAlgebra.autMetricAction

/-- Conjugation algebra automorphism `X ↦ g X g⁻¹` of the noncommutative matrix algebra `Mat3R`. -/
def sl3ConjAut (g : Matrix.SpecialLinearGroup (Fin 3) ℝ) : Mat3R ≃ₐ[ℝ] Mat3R where
  toFun X := g.1 * X * g⁻¹.1
  invFun X := g⁻¹.1 * X * g.1
  left_inv X := by
    have h1 : g⁻¹.1 * g.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    calc
      g⁻¹.1 * (g.1 * X * g⁻¹.1) * g.1 = (g⁻¹.1 * g.1) * X * (g⁻¹.1 * g.1) := by
        simp only [Matrix.mul_assoc]
      _ = X := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  right_inv X := by
    have h1 : g.1 * g⁻¹.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    calc
      g.1 * (g⁻¹.1 * X * g.1) * g⁻¹.1 = (g.1 * g⁻¹.1) * X * (g.1 * g⁻¹.1) := by
        simp only [Matrix.mul_assoc]
      _ = X := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  map_mul' X Y := by
    have h1 : g⁻¹.1 * g.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    calc
      g.1 * (X * Y) * g⁻¹.1 = g.1 * X * (g⁻¹.1 * g.1) * Y * g⁻¹.1 := by
        rw [h1, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = (g.1 * X * g⁻¹.1) * (g.1 * Y * g⁻¹.1) := by
        simp only [Matrix.mul_assoc]
  map_add' X Y := by
    rw [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    have h1 : g.1 * g⁻¹.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1]

@[simp]
theorem sl3ConjAut_apply (g : Matrix.SpecialLinearGroup (Fin 3) ℝ) (X : Mat3R) :
    sl3ConjAut g X = g.1 * X * g⁻¹.1 :=
  Eq.refl (g.1 * X * g⁻¹.1)

/-- Embedding of `SL(3, ℝ)` into M1's `(mat3TraceFunctional, mat3TraceMetric)` automorphism subgroup. -/
def sl3ToStateMetricAut :
    Matrix.SpecialLinearGroup (Fin 3) ℝ →*
      stateMetricAutomorphismSubgroup mat3TraceFunctional mat3TraceMetric where
  toFun g := ⟨sl3ConjAut g, by
    refine ⟨fun A => ?_, fun X Y => ?_⟩
    · change Matrix.trace (g.1 * A * g⁻¹.1) = Matrix.trace A
      have h1 : g⁻¹.1 * g.1 = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
      calc
        Matrix.trace (g.1 * A * g⁻¹.1) = Matrix.trace (g⁻¹.1 * g.1 * A) :=
          Matrix.trace_mul_cycle g.1 A g⁻¹.1
        _ = Matrix.trace (1 * A) := by rw [h1]
        _ = Matrix.trace A := by rw [Matrix.one_mul]
    · change Matrix.trace ((g.1 * X * g⁻¹.1) * (g.1 * Y * g⁻¹.1)) = Matrix.trace (X * Y)
      have h1 : g⁻¹.1 * g.1 = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
      have hcancel : (g.1 * X * g⁻¹.1) * (g.1 * Y * g⁻¹.1) = g.1 * (X * Y) * g⁻¹.1 := by
        calc
          (g.1 * X * g⁻¹.1) * (g.1 * Y * g⁻¹.1) =
              g.1 * X * (g⁻¹.1 * g.1) * Y * g⁻¹.1 := by simp only [Matrix.mul_assoc]
          _ = g.1 * (X * Y) * g⁻¹.1 := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hcancel]
      calc
        Matrix.trace (g.1 * (X * Y) * g⁻¹.1) = Matrix.trace (g⁻¹.1 * g.1 * (X * Y)) :=
          Matrix.trace_mul_cycle g.1 (X * Y) g⁻¹.1
        _ = Matrix.trace (1 * (X * Y)) := by rw [h1]
        _ = Matrix.trace (X * Y) := by rw [Matrix.one_mul]⟩
  map_one' := by
    apply Subtype.ext
    apply AlgEquiv.ext
    intro X
    change (1 : Matrix.SpecialLinearGroup (Fin 3) ℝ).1 * X *
      (1 : Matrix.SpecialLinearGroup (Fin 3) ℝ)⁻¹.1 = X
    simp only [inv_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_one]
  map_mul' g h := by
    apply Subtype.ext
    apply AlgEquiv.ext
    intro X
    change (g * h).1 * X * (g * h)⁻¹.1 = g.1 * (h.1 * X * h⁻¹.1) * g⁻¹.1
    simp only [mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

/-- Concrete `OperatorErlangenSystem` (5): noncommutative conjugation action of `SL(3, ℝ)` on
`Mat3R`, factoring through M1's `stateMetricErlangenSystem`. -/
def sl3Mat3ConjErlangenSystem :
    OperatorErlangenSystem ℝ Mat3R (Matrix.SpecialLinearGroup (Fin 3) ℝ) where
  act g := ((sl3ToStateMetricAut g : Mat3R ≃ₐ[ℝ] Mat3R)).toAlgHom
  act_one X := by
    change (sl3ToStateMetricAut 1).1 X = X
    rw [sl3ToStateMetricAut.map_one]
    rfl
  act_mul g h X := by
    change (sl3ToStateMetricAut (g * h)).1 X = (sl3ToStateMetricAut g).1 ((sl3ToStateMetricAut h).1 X)
    rw [sl3ToStateMetricAut.map_mul]
    rfl

/-- Consistency with M1's `stateMetricErlangenSystem` and `sl3ToKillingTrace`. -/
theorem sl3Mat3ConjErlangenSystem_factors_through_M1
    (g : Matrix.SpecialLinearGroup (Fin 3) ℝ) (X : Mat3R) (A : LieAlgebra.SpecialLinear.sl (Fin 3) ℝ) :
    sl3Mat3ConjErlangenSystem.act g X =
        (stateMetricErlangenSystem mat3TraceFunctional mat3TraceMetric).act
          (sl3ToStateMetricAut g) X ∧
      (conjByAut (sl3ToStateMetricAut g).1 (sl3ToKillingTrace A).1) ∈
        operatorialKillingLieSubalgebra mat3TraceFunctional mat3TraceMetric := by
  refine ⟨rfl, conjByAut_mem_operatorialKillingLieSubalgebra mat3TraceFunctional mat3TraceMetric
    (sl3ToStateMetricAut g).2 (sl3ToKillingTrace A).2⟩

end

end ArnoldSL3SouriauAndM1

end KoopmanAndGromov

/-! ## Section 3: Grothendieck Completion ↔ Klein Footnote 8 -/

section GrothendieckCompletionSection

section ChoiceFreeGrothendieck

/-- Cancellation equivalence relation on `M × M` for the constructive Grothendieck group. -/
def GrothendieckGroup.Rel {M : Type*} [AddCommMonoid M] (p q : M × M) : Prop :=
  ∃ k : M, p.1 + q.2 + k = q.1 + p.2 + k

theorem GrothendieckGroup.rel_refl {M : Type*} [AddCommMonoid M] (p : M × M) :
    GrothendieckGroup.Rel p p :=
  ⟨0, by rw [add_zero]⟩

theorem GrothendieckGroup.rel_symm {M : Type*} [AddCommMonoid M] {p q : M × M}
    (h : GrothendieckGroup.Rel p q) : GrothendieckGroup.Rel q p := by
  rcases h with ⟨k, hk⟩
  refine ⟨k, hk.symm⟩

theorem GrothendieckGroup.rel_trans {M : Type*} [AddCommMonoid M] {p q r : M × M}
    (h₁ : GrothendieckGroup.Rel p q) (h₂ : GrothendieckGroup.Rel q r) :
    GrothendieckGroup.Rel p r := by
  rcases h₁ with ⟨k₁, hk₁⟩
  rcases h₂ with ⟨k₂, hk₂⟩
  refine ⟨k₁ + k₂ + q.1 + q.2, ?_⟩
  calc
    p.1 + r.2 + (k₁ + k₂ + q.1 + q.2) =
        (p.1 + q.2 + k₁) + (q.1 + r.2 + k₂) := by ac_rfl
    _ = (q.1 + p.2 + k₁) + (r.1 + q.2 + k₂) := by rw [hk₁, hk₂]
    _ = r.1 + p.2 + (k₁ + k₂ + q.1 + q.2) := by ac_rfl

/-- Setoid defining the constructive Grothendieck group `GrothendieckGroup M`. -/
def GrothendieckGroup.setoid (M : Type*) [AddCommMonoid M] : Setoid (M × M) where
  r := GrothendieckGroup.Rel
  iseqv := ⟨GrothendieckGroup.rel_refl, GrothendieckGroup.rel_symm, GrothendieckGroup.rel_trans⟩

/-- Constructive Grothendieck group completion of an `AddCommMonoid`. -/
def GrothendieckGroup (M : Type*) [AddCommMonoid M] : Type _ :=
  Quotient (GrothendieckGroup.setoid M)

namespace GrothendieckGroup

variable {M : Type*} [AddCommMonoid M]

/-- Quotient constructor `[a, b]` representing `a - b`. -/
def mk (a b : M) : GrothendieckGroup M :=
  Quotient.mk (GrothendieckGroup.setoid M) (a, b)

private def zeroRaw : GrothendieckGroup M :=
  mk 0 0

private def addRaw : GrothendieckGroup M → GrothendieckGroup M → GrothendieckGroup M :=
  Quotient.map₂ (fun p q : M × M => (p.1 + q.1, p.2 + q.2))
    (fun {p₁ p₂} hp {q₁ q₂} hq => by
      rcases hp with ⟨k₁, hk₁⟩
      rcases hq with ⟨k₂, hk₂⟩
      refine ⟨k₁ + k₂, ?_⟩
      calc
        (p₁.1 + q₁.1) + (p₂.2 + q₂.2) + (k₁ + k₂) =
            (p₁.1 + p₂.2 + k₁) + (q₁.1 + q₂.2 + k₂) := by ac_rfl
        _ = (p₂.1 + p₁.2 + k₁) + (q₂.1 + q₁.2 + k₂) := by rw [hk₁, hk₂]
        _ = (p₂.1 + q₂.1) + (p₁.2 + q₁.2) + (k₁ + k₂) := by ac_rfl)

private def negRaw : GrothendieckGroup M → GrothendieckGroup M :=
  Quotient.map (fun p : M × M => (p.2, p.1))
    (fun {p₁ p₂} hp => by
      rcases hp with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      calc
        p₁.2 + p₂.1 + k = p₂.1 + p₁.2 + k := by rw [add_comm p₁.2 p₂.1]
        _ = p₁.1 + p₂.2 + k := hk.symm
        _ = p₂.2 + p₁.1 + k := by rw [add_comm p₁.1 p₂.2])

instance instAddCommGroup : AddCommGroup (GrothendieckGroup M) where
  add := addRaw
  zero := zeroRaw
  neg := negRaw
  nsmul n a := Nat.rec zeroRaw (fun _ ih => addRaw ih a) n
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul z a :=
    match z with
    | Int.ofNat n => Nat.rec zeroRaw (fun _ ih => addRaw ih a) n
    | Int.negSucc n => negRaw (Nat.rec zeroRaw (fun _ ih => addRaw ih a) (n + 1))
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc a b c := by
    refine Quotient.inductionOn₃ (s₁ := setoid M) (s₂ := setoid M) (s₃ := setoid M) a b c ?_
    intro p q r
    apply Quotient.sound
    refine ⟨0, ?_⟩
    change (p.1 + q.1 + r.1) + (p.2 + (q.2 + r.2)) + 0 =
      (p.1 + (q.1 + r.1)) + (p.2 + q.2 + r.2) + 0
    ac_rfl
  zero_add a := by
    refine Quotient.inductionOn (s := setoid M) a ?_
    intro p
    apply Quotient.sound
    refine ⟨0, ?_⟩
    change (0 + p.1) + p.2 + 0 = p.1 + (0 + p.2) + 0
    ac_rfl
  add_zero a := by
    refine Quotient.inductionOn (s := setoid M) a ?_
    intro p
    apply Quotient.sound
    refine ⟨0, ?_⟩
    change (p.1 + 0) + p.2 + 0 = p.1 + (p.2 + 0) + 0
    ac_rfl
  add_comm a b := by
    refine Quotient.inductionOn₂ (s₁ := setoid M) (s₂ := setoid M) a b ?_
    intro p q
    apply Quotient.sound
    refine ⟨0, ?_⟩
    change (p.1 + q.1) + (q.2 + p.2) + 0 = (q.1 + p.1) + (p.2 + q.2) + 0
    ac_rfl
  neg_add_cancel a := by
    refine Quotient.inductionOn (s := setoid M) a ?_
    intro p
    apply Quotient.sound
    refine ⟨0, ?_⟩
    change (p.2 + p.1) + 0 + 0 = 0 + (p.1 + p.2) + 0
    ac_rfl

theorem mk_eq_sub (a b : M) : mk a b = mk a 0 - mk b 0 := by
  apply Quotient.sound
  refine ⟨0, ?_⟩
  change a + (0 + b) + 0 = (a + 0) + b + 0
  ac_rfl

/-- Canonical monoid homomorphism `M →+ GrothendieckGroup M`. -/
def of : M →+ GrothendieckGroup M where
  toFun m := mk m 0
  map_zero' := rfl
  map_add' a b := by
    apply Quotient.sound
    refine ⟨0, ?_⟩
    change (a + b) + (0 + 0) + 0 = (a + b) + 0 + 0
    ac_rfl

/-- Universal property of `GrothendieckGroup M`: lift any `M →+ G` to `GrothendieckGroup M →+ G`. -/
def lift {G : Type*} [AddCommGroup G] (f : M →+ G) : GrothendieckGroup M →+ G where
  toFun := Quotient.lift (fun p : M × M => f p.1 - f p.2) (fun p q hp => by
    rcases hp with ⟨k, hk⟩
    have hmap : f (p.1 + q.2 + k) = f (q.1 + p.2 + k) := congrArg f hk
    rw [map_add f, map_add f, map_add f, map_add f] at hmap
    have hcancel : f p.1 + f q.2 = f q.1 + f p.2 := add_right_cancel hmap
    rw [sub_eq_iff_eq_add]
    calc
      f p.1 = (f p.1 + f q.2) - f q.2 := (add_sub_cancel_right (f p.1) (f q.2)).symm
      _ = (f q.1 + f p.2) - f q.2 := by rw [hcancel]
      _ = f q.1 - f q.2 + f p.2 := by rw [add_sub_right_comm, add_comm (f q.1 - f q.2) (f p.2)])
  map_zero' := by
    change f 0 - f 0 = 0
    exact sub_self (f 0)
  map_add' x y := by
    refine Quotient.inductionOn₂ (s₁ := setoid M) (s₂ := setoid M) x y ?_
    intro p q
    change f (p.1 + q.1) - f (p.2 + q.2) = (f p.1 - f p.2) + (f q.1 - f q.2)
    rw [map_add f p.1 q.1, map_add f p.2 q.2]
    abel

theorem lift_of {G : Type*} [AddCommGroup G] (f : M →+ G) (m : M) :
    lift f (of m) = f m := by
  change f m - f 0 = f m
  rw [addHom_map_zero f, sub_zero]

theorem lift_unique {G : Type*} [AddCommGroup G] (f : M →+ G)
    (g : GrothendieckGroup M →+ G) (hg : ∀ m : M, g (of m) = f m) :
    g = lift f := by
  ext x
  refine Quotient.inductionOn (s := setoid M) x ?_
  intro p
  change g (mk p.1 p.2) = f p.1 - f p.2
  rw [mk_eq_sub p.1 p.2]
  change g (of p.1 - of p.2) = f p.1 - f p.2
  rw [addHom_map_sub g (of p.1) (of p.2), hg p.1, hg p.2]

end GrothendieckGroup

/-- Choice-free equivalence between `GrothendieckGroup M` and `InfoGeometry.Algebra.Grothendieck M`. -/
def grothendieckGroupEquivGrothendieck (M : Type uA) [AddCommMonoid M] :
    GrothendieckGroup M ≃+ Grothendieck M where
  toFun := GrothendieckGroup.lift (grothendieckMap M)
  invFun := grothendieckLift (GrothendieckGroup.of (M := M))
  left_inv x := by
    refine Quotient.inductionOn (s := GrothendieckGroup.setoid M) x ?_
    intro p
    change grothendieckLift (GrothendieckGroup.of (M := M))
        (GrothendieckGroup.lift (grothendieckMap M) (GrothendieckGroup.mk p.1 p.2)) =
      GrothendieckGroup.mk p.1 p.2
    rw [GrothendieckGroup.mk_eq_sub]
    change grothendieckLift (GrothendieckGroup.of (M := M))
        (GrothendieckGroup.lift (grothendieckMap M)
          (GrothendieckGroup.of p.1 - GrothendieckGroup.of p.2)) =
      GrothendieckGroup.of p.1 - GrothendieckGroup.of p.2
    rw [addHom_map_sub (GrothendieckGroup.lift (grothendieckMap M)),
      GrothendieckGroup.lift_of, GrothendieckGroup.lift_of,
      addHom_map_sub (grothendieckLift (GrothendieckGroup.of (M := M))),
      grothendieckLift_comp, grothendieckLift_comp]
  right_inv x := by
    refine Quotient.inductionOn (s := grothendieckSetoid M) x ?_
    intro p
    rw [grothendieckLift_mk, addHom_map_sub (GrothendieckGroup.lift (grothendieckMap M)),
      GrothendieckGroup.lift_of, GrothendieckGroup.lift_of]
    exact grothendieck_sub_mk p.1 p.2
  map_add' x y := map_add (GrothendieckGroup.lift (grothendieckMap M)) x y

/-- The nonnegative submonoid `{t : T | 0 ≤ t}` of an ordered additive commutative group. -/
def NonnegAddSubmonoid (T : Type uT) [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] :
    AddSubmonoid T where
  carrier := {t : T | 0 ≤ t}
  zero_mem' := le_rfl
  add_mem' ha hb := add_nonneg ha hb

/-- Choice-free isomorphism `GrothendieckGroup (NonnegAddSubmonoid T) ≃+ T` (Klein Footnote 8). -/
def grothendieckCompletionNonnegEquiv (T : Type uT)
    [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] :
    GrothendieckGroup (NonnegAddSubmonoid T) ≃+ T where
  toFun := GrothendieckGroup.lift (NonnegAddSubmonoid T).subtype
  invFun t := GrothendieckGroup.mk ⟨max t 0, le_max_right t 0⟩ ⟨max (-t) 0, le_max_right (-t) 0⟩
  left_inv x := by
    refine Quotient.inductionOn (s := GrothendieckGroup.setoid (NonnegAddSubmonoid T)) x ?_
    intro p
    apply Quotient.sound
    refine ⟨0, ?_⟩
    apply Subtype.ext
    change max ((p.1 : T) - (p.2 : T)) 0 + (p.2 : T) + 0 =
      (p.1 : T) + max (-((p.1 : T) - (p.2 : T))) 0 + 0
    rw [add_zero, add_zero]
    rcases le_total (0 : T) ((p.1 : T) - (p.2 : T)) with hpos | hneg
    · have hle : -((p.1 : T) - (p.2 : T)) ≤ 0 := neg_nonpos.mpr hpos
      rw [max_eq_left hpos, max_eq_right hle, sub_add_cancel, add_zero]
    · have hge : 0 ≤ -((p.1 : T) - (p.2 : T)) := neg_nonneg.mpr hneg
      rw [max_eq_right hneg, max_eq_left hge, zero_add, neg_sub, add_sub_cancel]
  right_inv t := by
    change max t 0 - max (-t) 0 = t
    rcases le_total (0 : T) t with hpos | hneg
    · rw [max_eq_left hpos, max_eq_right (neg_nonpos.mpr hpos), sub_zero]
    · rw [max_eq_right hneg, max_eq_left (neg_nonneg.mpr hneg), zero_sub, neg_neg]
  map_add' x y := map_add (GrothendieckGroup.lift (NonnegAddSubmonoid T).subtype) x y

/-- Direct choice-free isomorphism on `HEAD`'s `Grothendieck (NonnegAddSubmonoid T) ≃+ T`. -/
def grothendieckHeadNonnegEquiv (T : Type uT)
    [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] :
    Grothendieck (NonnegAddSubmonoid T) ≃+ T :=
  (grothendieckGroupEquivGrothendieck (NonnegAddSubmonoid T)).symm.trans
    (grothendieckCompletionNonnegEquiv T)

/-- Choice-free image subgroup `{g : G | ∃ t : Multiplicative T, Φ t = g}` of a 1-parameter group
(avoiding `MonoidHom.range`'s `Classical.choice`). -/
def flowImageSubgroup {T : Type uT} {G : Type uG} [AddCommGroup T] [Group G]
    (Φ : Multiplicative T →* G) : Subgroup G where
  carrier := {g | ∃ t : Multiplicative T, Φ t = g}
  one_mem' := ⟨1, map_one Φ⟩
  mul_mem' := by
    rintro _ _ ⟨t₁, rfl⟩ ⟨t₂, rfl⟩
    exact ⟨t₁ * t₂, map_mul Φ t₁ t₂⟩
  inv_mem' := by
    rintro _ ⟨t, rfl⟩
    exact ⟨t⁻¹, monoidHom_map_inv Φ t⟩

/-- Choice-free canonical homomorphism from the Grothendieck completion of `NonnegAddSubmonoid T`
to `flowImageSubgroup Φ`. -/
def grothendieckCompletionToFlowImage {T : Type uT} {G : Type uG}
    [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] [Group G]
    (Φ : Multiplicative T →* G) :
    Multiplicative (GrothendieckGroup (NonnegAddSubmonoid T)) →* flowImageSubgroup Φ where
  toFun x := ⟨Φ (Multiplicative.ofAdd (grothendieckCompletionNonnegEquiv T x.toAdd)),
    ⟨Multiplicative.ofAdd (grothendieckCompletionNonnegEquiv T x.toAdd), rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    change Φ (Multiplicative.ofAdd (grothendieckCompletionNonnegEquiv T 0)) = 1
    rw [map_zero (grothendieckCompletionNonnegEquiv T), ofAdd_zero, map_one Φ]
  map_mul' x y := by
    apply Subtype.ext
    change Φ (Multiplicative.ofAdd (grothendieckCompletionNonnegEquiv T (x.toAdd + y.toAdd))) =
      Φ (Multiplicative.ofAdd (grothendieckCompletionNonnegEquiv T x.toAdd)) *
        Φ (Multiplicative.ofAdd (grothendieckCompletionNonnegEquiv T y.toAdd))
    rw [map_add (grothendieckCompletionNonnegEquiv T) x.toAdd y.toAdd, ofAdd_add, map_mul Φ]

/-- Constructive bijectivity (zero `Classical.choice`) of `grothendieckCompletionToFlowImage Φ`
whenever `Φ` is injective. -/
theorem grothendieckCompletionToFlowImage_bijective {T : Type uT} {G : Type uG}
    [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] [Group G]
    (Φ : Multiplicative T →* G) (hΦ : Function.Injective Φ) :
    Function.Bijective (grothendieckCompletionToFlowImage Φ) := by
  constructor
  · intro x y hxy
    have hΦeq : Φ (Multiplicative.ofAdd (grothendieckCompletionNonnegEquiv T x.toAdd)) =
        Φ (Multiplicative.ofAdd (grothendieckCompletionNonnegEquiv T y.toAdd)) :=
      congrArg Subtype.val hxy
    have hadd : grothendieckCompletionNonnegEquiv T x.toAdd =
        grothendieckCompletionNonnegEquiv T y.toAdd :=
      Multiplicative.ofAdd.injective (hΦ hΦeq)
    exact Multiplicative.toAdd.injective ((grothendieckCompletionNonnegEquiv T).injective hadd)
  · rintro ⟨g, t, rfl⟩
    refine ⟨Multiplicative.ofAdd ((grothendieckCompletionNonnegEquiv T).symm t.toAdd), ?_⟩
    apply Subtype.ext
    change Φ (Multiplicative.ofAdd
      (grothendieckCompletionNonnegEquiv T
        ((grothendieckCompletionNonnegEquiv T).symm t.toAdd))) = Φ t
    rw [(grothendieckCompletionNonnegEquiv T).apply_symm_apply t.toAdd, ofAdd_toAdd]

/-- Choice-free `MulEquiv` when `Φ` admits an explicit parameter retract `sec : G → T`. -/
def grothendieckCompletion_flowImage_equiv_of_retract {T : Type uT} {G : Type uG}
    [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] [Group G]
    (Φ : Multiplicative T →* G) (sec : G → T)
    (hsec : ∀ t : T, sec (Φ (Multiplicative.ofAdd t)) = t) :
    Multiplicative (GrothendieckGroup (NonnegAddSubmonoid T)) ≃* flowImageSubgroup Φ where
  toFun := grothendieckCompletionToFlowImage Φ
  invFun g := Multiplicative.ofAdd ((grothendieckCompletionNonnegEquiv T).symm (sec g.1))
  left_inv x := by
    change Multiplicative.ofAdd ((grothendieckCompletionNonnegEquiv T).symm
      (sec (Φ (Multiplicative.ofAdd (grothendieckCompletionNonnegEquiv T x.toAdd))))) = x
    rw [hsec, (grothendieckCompletionNonnegEquiv T).symm_apply_apply]
    exact ofAdd_toAdd x
  right_inv g := by
    rcases g with ⟨_, t, rfl⟩
    apply Subtype.ext
    change Φ (Multiplicative.ofAdd (grothendieckCompletionNonnegEquiv T
      ((grothendieckCompletionNonnegEquiv T).symm (sec (Φ t))))) = Φ t
    rw [(grothendieckCompletionNonnegEquiv T).apply_symm_apply,
      ← ofAdd_toAdd t, hsec (Multiplicative.toAdd t), ofAdd_toAdd]
  map_mul' x y := map_mul (grothendieckCompletionToFlowImage Φ) x y

end ChoiceFreeGrothendieck

section BeltramiAndCategoricalGrothendieck

noncomputable section

open CategoryTheory
open InfoGeometry.Categorical
open InfoGeometry.Canonical.ArnoldBeltramiFlow
open InfoGeometry.Canonical.ArnoldInformationGeometry
open InfoGeometry.Canonical.NavierStokesShearReconstruction

/-- `AddCommMonCat.{0} ⥤ AddCommGrpCat.{0}` object compatibility between `GrothendieckGroup` and
`grothendieckCompletionFunctor`. -/
def grothendieckCompletionFunctor_obj_equiv (M : AddCommMonCat.{0}) :
    GrothendieckGroup (M : Type) ≃+ (grothendieckCompletionFunctor.obj M : Type) :=
  grothendieckGroupEquivGrothendieck (M : Type)

/-- Naturality of `grothendieckCompletionFunctor_obj_equiv` along morphisms in `AddCommMonCat.{0}`. -/
theorem grothendieckCompletionFunctor_map_naturality {M N : AddCommMonCat.{0}} (f : M ⟶ N)
    (x : GrothendieckGroup (M : Type)) :
    (grothendieckCompletionFunctor.map f).hom (grothendieckCompletionFunctor_obj_equiv M x) =
      grothendieckCompletionFunctor_obj_equiv N
        (GrothendieckGroup.lift ((GrothendieckGroup.of (M := (N : Type))).comp f.hom) x) := by
  refine Quotient.inductionOn (s := GrothendieckGroup.setoid (M : Type)) x ?_
  intro p
  change grothendieckFunctor f.hom
      (GrothendieckGroup.lift (grothendieckMap (M : Type)) (GrothendieckGroup.mk p.1 p.2)) =
    GrothendieckGroup.lift (grothendieckMap (N : Type))
      (GrothendieckGroup.lift ((GrothendieckGroup.of (M := (N : Type))).comp f.hom)
        (GrothendieckGroup.mk p.1 p.2))
  rw [GrothendieckGroup.mk_eq_sub]
  change grothendieckFunctor f.hom
      (GrothendieckGroup.lift (grothendieckMap (M : Type))
        (GrothendieckGroup.of p.1 - GrothendieckGroup.of p.2)) =
    GrothendieckGroup.lift (grothendieckMap (N : Type))
      (GrothendieckGroup.lift ((GrothendieckGroup.of (M := (N : Type))).comp f.hom)
        (GrothendieckGroup.of p.1 - GrothendieckGroup.of p.2))
  rw [addHom_map_sub (GrothendieckGroup.lift (grothendieckMap (M : Type))),
    GrothendieckGroup.lift_of, GrothendieckGroup.lift_of,
    map_sub (grothendieckFunctor f.hom), grothendieckFunctor_map, grothendieckFunctor_map,
    addHom_map_sub (GrothendieckGroup.lift ((GrothendieckGroup.of (M := (N : Type))).comp f.hom)),
    GrothendieckGroup.lift_of, GrothendieckGroup.lift_of,
    addHom_map_sub (GrothendieckGroup.lift (grothendieckMap (N : Type))),
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    GrothendieckGroup.lift_of, GrothendieckGroup.lift_of]

/-- Non-constructive `MulEquiv` for an arbitrary injective 1-parameter flow `Φ` onto `Φ.range`. -/
def grothendieckCompletion_flowImage_equiv {T G : Type*}
    [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] [Group G]
    (Φ : Multiplicative T →* G) (hΦ : Function.Injective Φ) :
    Multiplicative (GrothendieckGroup (NonnegAddSubmonoid T)) ≃* Φ.range :=
  let e1 : Multiplicative (GrothendieckGroup (NonnegAddSubmonoid T)) ≃* flowImageSubgroup Φ :=
    MulEquiv.ofBijective (grothendieckCompletionToFlowImage Φ)
      (grothendieckCompletionToFlowImage_bijective Φ hΦ)
  let e2 : flowImageSubgroup Φ ≃* Φ.range :=
    MulEquiv.subgroupCongr (by
      ext g
      change (∃ t, Φ t = g) ↔ g ∈ Φ.range
      exact Iff.rfl)
  e1.trans e2

@[instance_reducible]
instance beltramiForwardCommMonoid (s : ℝ) : CommMonoid (beltramiForwardSubmonoid s) :=
  { (inferInstance : Monoid (beltramiForwardSubmonoid s)) with
    mul_comm := fun a b => by
      rcases a with ⟨a, ta, hta, rfl⟩
      rcases b with ⟨b, tb, htb, rfl⟩
      apply Subtype.ext
      change smoothFlowHom s (Multiplicative.ofAdd ta) * smoothFlowHom s (Multiplicative.ofAdd tb) =
        smoothFlowHom s (Multiplicative.ofAdd tb) * smoothFlowHom s (Multiplicative.ofAdd ta)
      rw [← (smoothFlowHom s).map_mul, ← (smoothFlowHom s).map_mul, ← ofAdd_add, ← ofAdd_add,
        add_comm] }

/-- Explicit additive isomorphism `Additive (beltramiForwardSubmonoid s) ≃+ NonnegAddSubmonoid ℝ`
via the constructive `0`-coordinate retract. -/
def beltramiForwardSubmonoidEquivNonneg (s : ℝ) :
    Additive (beltramiForwardSubmonoid s) ≃+ NonnegAddSubmonoid ℝ where
  toFun g := ⟨(g.toMul.1.val (0 : Space)) 0, by
    rcases g.toMul.2 with ⟨t, ht0, hteq⟩
    have hv : (g.toMul.1.val (0 : Space)) 0 = t := by
      rw [← hteq]
      exact smoothFlowHom_retract s t
    rw [hv]
    exact ht0⟩
  invFun t := Additive.ofMul ⟨smoothFlowHom s (Multiplicative.ofAdd t.1), ⟨t.1, t.2, rfl⟩⟩
  left_inv g := by
    rcases g with ⟨g, t, ht0, rfl⟩
    apply Additive.toMul.injective
    apply Subtype.ext
    change smoothFlowHom s (Multiplicative.ofAdd ((smoothFlowHom s (Multiplicative.ofAdd t)).val 0 0)) =
      smoothFlowHom s (Multiplicative.ofAdd t)
    rw [smoothFlowHom_retract s t]
  right_inv t := by
    apply Subtype.ext
    exact smoothFlowHom_retract s t.1
  map_add' x y := by
    apply Subtype.ext
    rcases x with ⟨x, tx, htx0, rfl⟩
    rcases y with ⟨y, ty, hty0, rfl⟩
    change ((smoothFlowHom s (Multiplicative.ofAdd tx) *
      smoothFlowHom s (Multiplicative.ofAdd ty)).val (0 : Space)) 0 =
      (smoothFlowHom s (Multiplicative.ofAdd tx)).val (0 : Space) 0 +
      (smoothFlowHom s (Multiplicative.ofAdd ty)).val (0 : Space) 0
    rw [← (smoothFlowHom s).map_mul, ← ofAdd_add,
      smoothFlowHom_retract s (tx + ty), smoothFlowHom_retract s tx, smoothFlowHom_retract s ty]

/-- Constructive isomorphism from the Grothendieck completion of `NonnegAddSubmonoid ℝ` to
`(smoothFlowHom s).range` inside `SDiff(Space, volume)`. -/
def beltramiForward_grothendieck_equiv_range (s : ℝ) :
    Multiplicative (GrothendieckGroup (NonnegAddSubmonoid ℝ)) ≃* (smoothFlowHom s).range :=
  (grothendieckCompletion_flowImage_equiv_of_retract (smoothFlowHom s)
    (fun φ => (φ.val (0 : Space)) 0) (smoothFlowHom_retract s)).trans
    (MulEquiv.subgroupCongr (by ext g; exact Iff.rfl))

/-- Constructive isomorphism from the Grothendieck completion of `beltramiForwardSubmonoid s` to
`(smoothFlowHom s).range` inside `SDiff(Space, volume)`. -/
def beltramiForwardSubmonoid_grothendieck_equiv (s : ℝ) :
    Multiplicative (GrothendieckGroup (Additive (beltramiForwardSubmonoid s))) ≃*
      (smoothFlowHom s).range :=
  let liftEq : GrothendieckGroup (Additive (beltramiForwardSubmonoid s)) ≃+
      GrothendieckGroup (NonnegAddSubmonoid ℝ) :=
    { toFun := GrothendieckGroup.lift
        ((GrothendieckGroup.of (M := NonnegAddSubmonoid ℝ)).comp
          (beltramiForwardSubmonoidEquivNonneg s).toAddMonoidHom)
      invFun := GrothendieckGroup.lift
        ((GrothendieckGroup.of (M := Additive (beltramiForwardSubmonoid s))).comp
          (beltramiForwardSubmonoidEquivNonneg s).symm.toAddMonoidHom)
      left_inv := fun x => by
        refine Quotient.inductionOn (s := GrothendieckGroup.setoid _) x ?_
        intro p
        change GrothendieckGroup.lift
            ((GrothendieckGroup.of (M := Additive (beltramiForwardSubmonoid s))).comp
              (beltramiForwardSubmonoidEquivNonneg s).symm.toAddMonoidHom)
            (GrothendieckGroup.lift
              ((GrothendieckGroup.of (M := NonnegAddSubmonoid ℝ)).comp
                (beltramiForwardSubmonoidEquivNonneg s).toAddMonoidHom)
              (GrothendieckGroup.mk p.1 p.2)) =
          GrothendieckGroup.mk p.1 p.2
        rw [GrothendieckGroup.mk_eq_sub]
        change GrothendieckGroup.lift
            ((GrothendieckGroup.of (M := Additive (beltramiForwardSubmonoid s))).comp
              (beltramiForwardSubmonoidEquivNonneg s).symm.toAddMonoidHom)
            (GrothendieckGroup.lift
              ((GrothendieckGroup.of (M := NonnegAddSubmonoid ℝ)).comp
                (beltramiForwardSubmonoidEquivNonneg s).toAddMonoidHom)
              (GrothendieckGroup.of p.1 - GrothendieckGroup.of p.2)) =
          GrothendieckGroup.of p.1 - GrothendieckGroup.of p.2
        rw [addHom_map_sub, GrothendieckGroup.lift_of, GrothendieckGroup.lift_of,
          addHom_map_sub, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
          GrothendieckGroup.lift_of, GrothendieckGroup.lift_of,
          AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
        simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
          AddEquiv.symm_apply_apply]
      right_inv := fun x => by
        refine Quotient.inductionOn (s := GrothendieckGroup.setoid _) x ?_
        intro p
        change GrothendieckGroup.lift
            ((GrothendieckGroup.of (M := NonnegAddSubmonoid ℝ)).comp
              (beltramiForwardSubmonoidEquivNonneg s).toAddMonoidHom)
            (GrothendieckGroup.lift
              ((GrothendieckGroup.of (M := Additive (beltramiForwardSubmonoid s))).comp
                (beltramiForwardSubmonoidEquivNonneg s).symm.toAddMonoidHom)
              (GrothendieckGroup.mk p.1 p.2)) =
          GrothendieckGroup.mk p.1 p.2
        rw [GrothendieckGroup.mk_eq_sub]
        change GrothendieckGroup.lift
            ((GrothendieckGroup.of (M := NonnegAddSubmonoid ℝ)).comp
              (beltramiForwardSubmonoidEquivNonneg s).toAddMonoidHom)
            (GrothendieckGroup.lift
              ((GrothendieckGroup.of (M := Additive (beltramiForwardSubmonoid s))).comp
                (beltramiForwardSubmonoidEquivNonneg s).symm.toAddMonoidHom)
              (GrothendieckGroup.of p.1 - GrothendieckGroup.of p.2)) =
          GrothendieckGroup.of p.1 - GrothendieckGroup.of p.2
        rw [addHom_map_sub, GrothendieckGroup.lift_of, GrothendieckGroup.lift_of,
          addHom_map_sub, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
          GrothendieckGroup.lift_of, GrothendieckGroup.lift_of,
          AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
        simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
          AddEquiv.apply_symm_apply]
      map_add' := fun x y =>
        map_add (GrothendieckGroup.lift _) x y }
  (AddEquiv.toMultiplicative liftEq).trans (beltramiForward_grothendieck_equiv_range s)

/-- Constructive `MulEquiv` identifying `(smoothFlowHom s).range ≃* Multiplicative ℝ`. -/
def beltramiFlowRangeEquivMult (s : ℝ) :
    (smoothFlowHom s).range ≃* Multiplicative ℝ :=
  (beltramiForward_grothendieck_equiv_range s).symm.trans
    (AddEquiv.toMultiplicative (grothendieckCompletionNonnegEquiv ℝ))

/-- Constructive Klein Footnote 8 identification of the Grothendieck completion of
`Additive (beltramiForwardSubmonoid s)` (in `InfoGeometry.Algebra.Grothendieck`) with
`Multiplicative ℝ`. -/
def beltramiForwardSubmonoid_grothendieck_equiv_mult (s : ℝ) :
    Multiplicative (_root_.Grothendieck (Additive (beltramiForwardSubmonoid s))) ≃* Multiplicative ℝ :=
  (AddEquiv.toMultiplicative
    (grothendieckGroupEquivGrothendieck (Additive (beltramiForwardSubmonoid s))).symm).trans
    ((beltramiForwardSubmonoid_grothendieck_equiv s).trans (beltramiFlowRangeEquivMult s))

end

end BeltramiAndCategoricalGrothendieck

end GrothendieckCompletionSection

/-! ## Section 4: Grothendieck Fibrations / Subordination Cosets & Scaled-State Character -/

section FibrationsAndSubordination

section ChoiceFreeFibrations

/-- Choice-free fiber bijection `χ.ker ≃ { x : H // χ x = χ h }` of a group homomorphism. -/
def kerFibrationFiberEquiv {H S : Type*} [Group H] [Group S] (χ : H →* S) (h : H) :
    χ.ker ≃ { x : H // χ x = χ h } where
  toFun k := ⟨k.1 * h, by
    rw [map_mul χ k.1 h, k.2, one_mul]⟩
  invFun x := ⟨x.1 * h⁻¹, by
    change χ (x.1 * h⁻¹) = 1
    rw [map_mul χ x.1 h⁻¹, monoidHom_map_inv χ h, x.2, mul_inv_cancel]⟩
  left_inv k := by
    apply Subtype.ext
    change k.1 * h * h⁻¹ = k.1
    rw [mul_assoc, mul_inv_cancel, mul_one]
  right_inv x := by
    apply Subtype.ext
    change x.1 * h⁻¹ * h = x.1
    rw [mul_assoc, inv_mul_cancel, mul_one]

/-- Choice-free equivariant fiber transport along left multiplication by `g : H`. -/
def kerFibrationTransport {H S : Type*} [Group H] [Group S] (χ : H →* S) (g h : H) :
    { x : H // χ x = χ h } ≃ { y : H // χ y = χ (g * h) } where
  toFun x := ⟨g * x.1, by rw [map_mul χ g x.1, map_mul χ g h, x.2]⟩
  invFun y := ⟨g⁻¹ * y.1, by
    rw [map_mul χ g⁻¹ y.1, monoidHom_map_inv χ g, y.2, map_mul χ g h,
      ← mul_assoc, inv_mul_cancel, one_mul]⟩
  left_inv x := by
    apply Subtype.ext
    change g⁻¹ * (g * x.1) = x.1
    rw [← mul_assoc, inv_mul_cancel, one_mul]
  right_inv y := by
    apply Subtype.ext
    change g * (g⁻¹ * y.1) = y.1
    rw [← mul_assoc, mul_inv_cancel, one_mul]

theorem kerFibrationTransport_equivariant {H S : Type*} [Group H] [Group S]
    (χ : H →* S) (g h : H) (k : χ.ker) :
    (kerFibrationTransport χ g h (kerFibrationFiberEquiv χ h k)).1 =
      g * (kerFibrationFiberEquiv χ h k).1 :=
  Eq.refl (g * (k.1 * h))

/-- Automorphisms of `A` paired with a unit scale factor `c : Rˣ` satisfying `ω (α a) = c • ω a`. -/
def scaledStateAutomorphismSubgroup {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (ω : A →ₗ[R] R) : Subgroup ((A ≃ₐ[R] A) × Rˣ) where
  carrier := {p | ∀ a : A, ω (p.1 a) = (p.2 : R) * ω a}
  one_mem' a := by
    change ω a = ((1 : Rˣ) : R) * ω a
    rw [Units.val_one, one_mul]
  mul_mem' {p q} hp hq a := by
    change ω (p.1 (q.1 a)) = ((p.2 * q.2 : Rˣ) : R) * ω a
    rw [hp (q.1 a), hq a, Units.val_mul, mul_assoc]
  inv_mem' {p} hp a := by
    change ω (p.1.symm a) = ((p.2⁻¹ : Rˣ) : R) * ω a
    have h := hp (p.1.symm a)
    rw [p.1.apply_symm_apply] at h
    calc
      ω (p.1.symm a) = 1 * ω (p.1.symm a) := (one_mul _).symm
      _ = (((p.2⁻¹ : Rˣ) : R) * (p.2 : R)) * ω (p.1.symm a) := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = ((p.2⁻¹ : Rˣ) : R) * ((p.2 : R) * ω (p.1.symm a)) := mul_assoc _ _ _
      _ = ((p.2⁻¹ : Rˣ) : R) * ω a := by rw [← h]

/-- Choice-free scale character `scaledStateAutomorphismSubgroup ω →* Rˣ` (projection to the
explicit scale factor `p.2`). -/
def scaledStateChar {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (ω : A →ₗ[R] R) : scaledStateAutomorphismSubgroup ω →* Rˣ where
  toFun p := p.1.2
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Exact state-stabilizer subgroup `{α : A ≃ₐ[R] A | ∀ a, ω (α a) = ω a}`. -/
def stateAutomorphismSubgroup {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (ω : A →ₗ[R] R) : Subgroup (A ≃ₐ[R] A) where
  carrier := {α | ∀ a : A, ω (α a) = ω a}
  one_mem' _ := rfl
  mul_mem' {α β} hα hβ a := by
    change ω (α (β a)) = ω a
    rw [hα (β a), hβ a]
  inv_mem' {α} hα a := by
    change ω (α.symm a) = ω a
    rw [← hα (α.symm a), α.apply_symm_apply]

/-- Choice-free equivalence identifying `(scaledStateChar ω).ker` with `stateAutomorphismSubgroup ω`. -/
def scaledStateChar_ker_equiv {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (ω : A →ₗ[R] R) :
    (scaledStateChar ω).ker ≃* stateAutomorphismSubgroup ω where
  toFun p := ⟨p.1.1.1, fun a => by
    have h1 := p.1.2 a
    have hc : p.1.1.2 = 1 := p.2
    rw [hc, Units.val_one, one_mul] at h1
    exact h1⟩
  invFun α := ⟨⟨(α.1, 1), fun a => by
    change ω (α.1 a) = ((1 : Rˣ) : R) * ω a
    rw [Units.val_one, one_mul, α.2 a]⟩, rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact p.2.symm
  right_inv α := by
    apply Subtype.ext
    rfl
  map_mul' _ _ := rfl

end ChoiceFreeFibrations

section MathlibQuotientGroupWrappers

/-- First Isomorphism `H ⧸ χ.ker ≃* S` given an explicit right-inverse section `sec`
(Mathlib `QuotientGroup` wrapper; inherits `Classical.choice` from `MulAction.orbitRel`). -/
def quotientKerEquivOfSection {H S : Type*} [Group H] [Group S]
    (χ : H →* S) (sec : S → H) (hsec : ∀ s : S, χ (sec s) = s) :
    H ⧸ χ.ker ≃* S where
  toFun := QuotientGroup.lift χ.ker χ (fun _ hx => hx)
  invFun s := QuotientGroup.mk (sec s)
  left_inv q := by
    refine Quotient.inductionOn (s := QuotientGroup.leftRel χ.ker) q ?_
    intro h
    change QuotientGroup.mk (sec (χ h)) = QuotientGroup.mk h
    apply QuotientGroup.eq.mpr
    rw [MonoidHom.mem_ker, map_mul χ (sec (χ h))⁻¹ h, monoidHom_map_inv χ (sec (χ h)),
      hsec (χ h), inv_mul_cancel]
  right_inv s := by
    change χ (sec s) = s
    exact hsec s
  map_mul' q₁ q₂ := map_mul (QuotientGroup.lift χ.ker χ (fun _ hx => hx)) q₁ q₂

/-- Coset subordination projection `G ⧸ H → G ⧸ K` when `H ≤ K`
(Mathlib `QuotientGroup` wrapper; inherits `Classical.choice` from `MulAction.orbitRel`). -/
def quotientProjectionOfLE {G : Type*} [Group G] {H K : Subgroup G} (hHK : H ≤ K) :
    G ⧸ H → G ⧸ K :=
  Quotient.lift (fun g : G => (QuotientGroup.mk g : G ⧸ K)) (fun a b hab => by
    change (QuotientGroup.leftRel H) a b at hab
    rw [QuotientGroup.leftRel_apply] at hab
    apply QuotientGroup.eq.mpr
    exact hHK hab)

theorem quotientProjectionOfLE_surjective {G : Type*} [Group G] {H K : Subgroup G}
    (hHK : H ≤ K) : Function.Surjective (quotientProjectionOfLE hHK) := by
  intro q
  refine Quotient.inductionOn (s := QuotientGroup.leftRel K) q ?_
  intro g
  exact ⟨QuotientGroup.mk g, rfl⟩

theorem quotientProjectionOfLE_equivariant {G : Type*} [Group G] {H K : Subgroup G}
    (hHK : H ≤ K) (g : G) (q : G ⧸ H) :
    quotientProjectionOfLE hHK (g • q) = g • quotientProjectionOfLE hHK q := by
  refine Quotient.inductionOn (s := QuotientGroup.leftRel H) q ?_
  intro x
  rfl

private def quotientProjectionInvAux {G : Type*} [Group G] {H K : Subgroup G}
    (hHK : H ≤ K) (g₀ : G) (q : G ⧸ H) :
    quotientProjectionOfLE hHK q = QuotientGroup.mk g₀ → K ⧸ H.subgroupOf K :=
  Quotient.hrecOn
    (motive := fun q' : G ⧸ H =>
      quotientProjectionOfLE hHK q' = QuotientGroup.mk g₀ → K ⧸ H.subgroupOf K)
    q
    (fun g hq =>
      (QuotientGroup.mk ⟨g₀⁻¹ * g, by
        have hq' : (QuotientGroup.mk g : G ⧸ K) = QuotientGroup.mk g₀ := hq
        exact QuotientGroup.eq.mp hq'.symm⟩ : K ⧸ H.subgroupOf K))
    (fun a b hab => by
      have heq_q : (QuotientGroup.mk a : G ⧸ H) = QuotientGroup.mk b := Quotient.sound hab
      refine Function.hfunext
        (congrArg (fun q' : G ⧸ H => quotientProjectionOfLE hHK q' = QuotientGroup.mk g₀) heq_q)
        fun ha hb _ => ?_
      apply heq_of_eq
      change (QuotientGroup.leftRel H) a b at hab
      rw [QuotientGroup.leftRel_apply] at hab
      apply QuotientGroup.eq.mpr
      rw [Subgroup.mem_subgroupOf]
      change (g₀⁻¹ * a)⁻¹ * (g₀⁻¹ * b) ∈ H
      have hrel : (g₀⁻¹ * a)⁻¹ * (g₀⁻¹ * b) = a⁻¹ * b := by
        rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc g₀ g₀⁻¹ b, mul_inv_cancel, one_mul]
      rw [hrel]
      exact hab)

/-- Explicit fiber bijection `(K ⧸ H.subgroupOf K) ≃ { q : G ⧸ H // proj q = mk g₀ }`
(Mathlib `QuotientGroup` wrapper; inherits `Classical.choice` from `MulAction.orbitRel`). -/
def quotientProjectionOfLEFiberEquiv {G : Type*} [Group G] {H K : Subgroup G}
    (hHK : H ≤ K) (g₀ : G) :
    (K ⧸ H.subgroupOf K) ≃
      { q : G ⧸ H // quotientProjectionOfLE hHK q = QuotientGroup.mk g₀ } where
  toFun := Quotient.lift
    (fun k : K => ⟨QuotientGroup.mk (g₀ * k.1), by
      change (QuotientGroup.mk (g₀ * k.1) : G ⧸ K) = QuotientGroup.mk g₀
      apply QuotientGroup.eq.mpr
      have hinv : (g₀ * k.1)⁻¹ * g₀ = k.1⁻¹ := by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      rw [hinv]
      exact K.inv_mem k.2⟩)
    (fun a b hab => by
      change (QuotientGroup.leftRel (H.subgroupOf K)) a b at hab
      rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hab
      apply Subtype.ext
      apply QuotientGroup.eq.mpr
      have hrel : (g₀ * a.1)⁻¹ * (g₀ * b.1) = a.1⁻¹ * b.1 := by
        rw [mul_inv_rev, mul_assoc, ← mul_assoc g₀⁻¹ g₀ b.1, inv_mul_cancel, one_mul]
      rw [hrel]
      exact hab)
  invFun q := quotientProjectionInvAux hHK g₀ q.1 q.2
  left_inv k := by
    refine Quotient.inductionOn (s := QuotientGroup.leftRel (H.subgroupOf K)) k ?_
    intro a
    apply QuotientGroup.eq.mpr
    rw [Subgroup.mem_subgroupOf]
    change (g₀⁻¹ * (g₀ * a.1))⁻¹ * a.1 ∈ H
    rw [← mul_assoc g₀⁻¹ g₀ a.1, inv_mul_cancel, one_mul, inv_mul_cancel]
    exact H.one_mem
  right_inv q := by
    rcases q with ⟨q, hq⟩
    revert hq
    refine Quotient.inductionOn (s := QuotientGroup.leftRel H) q ?_
    intro g hq
    apply Subtype.ext
    apply QuotientGroup.eq.mpr
    change (g₀ * (g₀⁻¹ * g))⁻¹ * g ∈ H
    rw [← mul_assoc g₀ g₀⁻¹ g, mul_inv_cancel, one_mul, inv_mul_cancel]
    exact H.one_mem

end MathlibQuotientGroupWrappers

section ArnoldSubordinationAndDilatonFibration

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal Matrix
open InfoGeometry.Canonical.NavierStokesShearReconstruction
open InfoGeometry.Canonical.ArnoldBeltramiFlow
open InfoGeometry.Canonical.ArnoldInformationGeometry

/-- Conjugation action of `G` on 1-parameter flows `Multiplicative ℝ →* G`. -/
@[instance_reducible]
instance flowConjugationAction {G : Type*} [Group G] :
    MulAction G (Multiplicative ℝ →* G) where
  smul g Φ := (MulAut.conj g).toMonoidHom.comp Φ
  one_smul Φ := by
    apply DFunLike.ext
    intro t
    change (1 : G) * Φ t * (1 : G)⁻¹ = Φ t
    rw [inv_one, one_mul, mul_one]
  mul_smul g h Φ := by
    apply DFunLike.ext
    intro t
    change (g * h) * Φ t * (g * h)⁻¹ = g * (h * Φ t * h⁻¹) * g⁻¹
    rw [mul_inv_rev]
    simp only [mul_assoc]

/-- Symmetry subgroup (centralizer) of a 1-parameter flow `Φ : Multiplicative ℝ →* G`. -/
def flowSymmetrySubgroup {G : Type*} [Group G] (Φ : Multiplicative ℝ →* G) : Subgroup G :=
  MulAction.stabilizer G Φ

/-- `Sym_{SDiff}(Φₛ) := Sym_{Diff}(Φₛ) ∩ SDiff(Space, volume)`. -/
def sdiffFlowSymmetrySubgroup (s : ℝ) : Subgroup (smoothDiffeomorphismSubgroup Space) :=
  flowSymmetrySubgroup (smoothFlowHom s) ⊓ sdiffSubgroup (volume : Measure Space)

theorem sdiffFlowSymmetry_le_sdiff (s : ℝ) :
    sdiffFlowSymmetrySubgroup s ≤ sdiffSubgroup (volume : Measure Space) :=
  inf_le_right

/-- Equivariant Arnold subordination projection
`Diff(Space) ⧸ Sym_{SDiff}(Φₛ) → Diff(Space) ⧸ SDiff(Space, volume)`. -/
def arnoldSubordinationQuotientMap (s : ℝ) :
    smoothDiffeomorphismSubgroup Space ⧸ sdiffFlowSymmetrySubgroup s →
      smoothDiffeomorphismSubgroup Space ⧸ sdiffSubgroup (volume : Measure Space) :=
  quotientProjectionOfLE (sdiffFlowSymmetry_le_sdiff s)

theorem arnoldSubordinationQuotientMap_surjective (s : ℝ) :
    Function.Surjective (arnoldSubordinationQuotientMap s) :=
  quotientProjectionOfLE_surjective (sdiffFlowSymmetry_le_sdiff s)

theorem arnoldSubordinationQuotientMap_equivariant (s : ℝ)
    (g : smoothDiffeomorphismSubgroup Space)
    (q : smoothDiffeomorphismSubgroup Space ⧸ sdiffFlowSymmetrySubgroup s) :
    arnoldSubordinationQuotientMap s (g • q) = g • arnoldSubordinationQuotientMap s q :=
  quotientProjectionOfLE_equivariant (sdiffFlowSymmetry_le_sdiff s) g q

/-- Explicit fiber bijection of `arnoldSubordinationQuotientMap s` identifying every fiber with
`SDiff(Space, volume) ⧸ Sym_{SDiff}(Φₛ)`. -/
def arnoldSubordinationFiberEquiv (s : ℝ) (g₀ : smoothDiffeomorphismSubgroup Space) :
    (sdiffSubgroup (volume : Measure Space) ⧸
        (sdiffFlowSymmetrySubgroup s).subgroupOf (sdiffSubgroup (volume : Measure Space))) ≃
      { q : smoothDiffeomorphismSubgroup Space ⧸ sdiffFlowSymmetrySubgroup s //
        arnoldSubordinationQuotientMap s q = QuotientGroup.mk g₀ } :=
  quotientProjectionOfLEFiberEquiv (sdiffFlowSymmetry_le_sdiff s) g₀

/-- Constant-scale diffeomorphism subgroup `Diff_{scale}(E, μ) := {φ | ∃ c : ℝ≥0ˣ, φ • μ = c • μ}`. -/
def diffScaleSubgroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) :
    Subgroup (smoothDiffeomorphismSubgroup E) where
  carrier := {φ | ∃ c : ℝ≥0ˣ, φ • μ = (c.val : ℝ≥0∞) • μ}
  one_mem' := ⟨1, by simp only [one_smul, Units.val_one, ENNReal.coe_one]⟩
  mul_mem' := by
    rintro φ ψ ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [mul_smul, hd, smoothDiffeomorphism_smul_measure_scale, hc, smul_smul,
      Units.val_mul, ENNReal.coe_mul, mul_comm]
  inv_mem' := by
    rintro φ ⟨c, hc⟩
    refine ⟨c⁻¹, ?_⟩
    have hact := congrArg (fun ν : Measure E => φ⁻¹ • ν) hc
    rw [inv_smul_smul, smoothDiffeomorphism_smul_measure_scale] at hact
    have hsmul := congrArg (fun ν : Measure E => ((c⁻¹).val : ℝ≥0∞) • ν) hact.symm
    rw [smul_smul] at hsmul
    have hunit : (((c⁻¹).val : ℝ≥0∞) * (c.val : ℝ≥0∞)) = 1 := by
      exact_mod_cast (inv_mul_cancel₀ c.ne_zero : (c⁻¹ : ℝ≥0) * (c : ℝ≥0) = 1)
    rw [hunit, one_smul] at hsmul
    exact hsmul

theorem sdiff_le_diffScale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) :
    sdiffSubgroup μ ≤ diffScaleSubgroup μ := by
  intro φ hφ
  refine ⟨1, ?_⟩
  rw [sdiffSubgroup_eq_measure_stabilizer] at hφ
  have hfix : φ • μ = μ := hφ
  rw [hfix, Units.val_one, ENNReal.coe_one, one_smul]

/-- Constructive dilaton character `χ_dil : Diff_{scale}(E, μ) →* ℝ≥0ˣ` evaluated on a
positive finite-measure witness set `A`. -/
def chiDil {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (A : Set E) (hA0 : μ A ≠ 0) (hAtop : μ A ≠ ⊤) :
    diffScaleSubgroup μ →* ℝ≥0ˣ where
  toFun φ := Units.mk0 (((φ.1 • μ) A / μ A).toNNReal) (by
    obtain ⟨c, hc⟩ := φ.property
    have hval : ((φ.1 • μ) A / μ A) = (c.val : ℝ≥0∞) := by
      rw [hc, Measure.smul_apply, smul_eq_mul, ENNReal.mul_div_cancel_right hA0 hAtop]
    rw [hval, ENNReal.toNNReal_coe]
    exact c.ne_zero)
  map_one' := by
    apply Units.ext
    change (((1 : smoothDiffeomorphismSubgroup E) • μ) A / μ A).toNNReal = 1
    rw [one_smul, ENNReal.div_self hA0 hAtop, ENNReal.toNNReal_one]
  map_mul' φ ψ := by
    obtain ⟨c, hc⟩ := φ.property
    obtain ⟨d, hd⟩ := ψ.property
    have hmul : ((φ * ψ).1 • μ) = ((c * d).val : ℝ≥0∞) • μ := by
      change (φ.1 * ψ.1) • μ = _
      rw [mul_smul, hd, smoothDiffeomorphism_smul_measure_scale, hc, smul_smul,
        Units.val_mul, ENNReal.coe_mul, mul_comm]
    apply Units.ext
    change (((φ * ψ).1 • μ) A / μ A).toNNReal =
      (((φ.1 • μ) A / μ A).toNNReal) * (((ψ.1 • μ) A / μ A).toNNReal)
    have h1 : ((φ * ψ).1 • μ) A / μ A = ((c * d).val : ℝ≥0∞) := by
      rw [hmul, Measure.smul_apply, smul_eq_mul, ENNReal.mul_div_cancel_right hA0 hAtop]
    have h2 : (φ.1 • μ) A / μ A = (c.val : ℝ≥0∞) := by
      rw [hc, Measure.smul_apply, smul_eq_mul, ENNReal.mul_div_cancel_right hA0 hAtop]
    have h3 : (ψ.1 • μ) A / μ A = (d.val : ℝ≥0∞) := by
      rw [hd, Measure.smul_apply, smul_eq_mul, ENNReal.mul_div_cancel_right hA0 hAtop]
    rw [h1, h2, h3, ENNReal.toNNReal_coe, ENNReal.toNNReal_coe, ENNReal.toNNReal_coe,
      Units.val_mul]

theorem chiDil_apply_eq_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (A : Set E) (hA0 : μ A ≠ 0) (hAtop : μ A ≠ ⊤)
    {φ : diffScaleSubgroup μ} {c : ℝ≥0ˣ} (hc : φ.1 • μ = (c.val : ℝ≥0∞) • μ) :
    chiDil μ A hA0 hAtop φ = c := by
  apply Units.ext
  change ((φ.1 • μ) A / μ A).toNNReal = c.val
  rw [hc, Measure.smul_apply, smul_eq_mul, ENNReal.mul_div_cancel_right hA0 hAtop,
    ENNReal.toNNReal_coe]

theorem chiDil_spec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (A : Set E) (hA0 : μ A ≠ 0) (hAtop : μ A ≠ ⊤)
    (φ : diffScaleSubgroup μ) :
    φ.1 • μ = ((chiDil μ A hA0 hAtop φ).val : ℝ≥0∞) • μ := by
  obtain ⟨c, hc⟩ := φ.property
  rw [chiDil_apply_eq_scale μ A hA0 hAtop hc]
  exact hc

theorem chiDil_ker_eq_sdiffSubgroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (A : Set E) (hA0 : μ A ≠ 0) (hAtop : μ A ≠ ⊤) :
    (chiDil μ A hA0 hAtop).ker = (sdiffSubgroup μ).subgroupOf (diffScaleSubgroup μ) := by
  ext φ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, sdiffSubgroup_eq_measure_stabilizer,
    MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    have hsp := chiDil_spec μ A hA0 hAtop φ
    rw [h, Units.val_one, ENNReal.coe_one, one_smul] at hsp
    exact hsp
  · intro h
    exact chiDil_apply_eq_scale μ A hA0 hAtop (by simpa only [Units.val_one, ENNReal.coe_one, one_smul] using h)

instance sdiff_normal_in_diffScaleSubgroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) :
    ((sdiffSubgroup μ).subgroupOf (diffScaleSubgroup μ)).Normal where
  conj_mem n hn g := by
    rw [Subgroup.mem_subgroupOf, sdiffSubgroup_eq_measure_stabilizer,
      MulAction.mem_stabilizer_iff] at hn ⊢
    obtain ⟨c, hc⟩ := g.property
    have hginv : g.1⁻¹ • μ = ((c⁻¹).val : ℝ≥0∞) • μ := by
      have hact := congrArg (fun ν : Measure E => g.1⁻¹ • ν) hc
      rw [inv_smul_smul, smoothDiffeomorphism_smul_measure_scale] at hact
      have hsmul := congrArg (fun ν : Measure E => ((c⁻¹).val : ℝ≥0∞) • ν) hact.symm
      rw [smul_smul] at hsmul
      have hunit : (((c⁻¹).val : ℝ≥0∞) * (c.val : ℝ≥0∞)) = 1 := by
        exact_mod_cast (inv_mul_cancel₀ c.ne_zero : (c⁻¹ : ℝ≥0) * (c : ℝ≥0) = 1)
      rw [hunit, one_smul] at hsmul
      exact hsmul
    change (g.1 * n.1 * g.1⁻¹) • μ = μ
    rw [mul_assoc, mul_smul, mul_smul, hginv, smoothDiffeomorphism_smul_measure_scale, hn,
      smoothDiffeomorphism_smul_measure_scale, hc, smul_smul]
    have hunit : (((c⁻¹).val : ℝ≥0∞) * (c.val : ℝ≥0∞)) = 1 := by
      exact_mod_cast (inv_mul_cancel₀ c.ne_zero : (c⁻¹ : ℝ≥0) * (c : ℝ≥0) = 1)
    rw [hunit, one_smul]

/-- Unit cube `[0, 1]^3` in `Space = Fin 3 → ℝ`. -/
def unitCube : Set Space := Set.Icc (0 : Space) (fun _ => 1)

theorem volume_unitCube_eq_one : (volume : Measure Space) unitCube = 1 := by
  have hpi : unitCube = Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext x
    simp [unitCube, Set.mem_Icc, Pi.le_def]
  rw [hpi, MeasureTheory.volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc]

theorem volume_unitCube_ne_zero : (volume : Measure Space) unitCube ≠ 0 := by
  rw [volume_unitCube_eq_one]
  exact one_ne_zero

theorem volume_unitCube_ne_top : (volume : Measure Space) unitCube ≠ ⊤ := by
  rw [volume_unitCube_eq_one]
  exact ENNReal.one_ne_top

/-- Dilaton character `chiDilVolume : Diff_{scale}(Space, volume) →* ℝ≥0ˣ`. -/
def chiDilVolume : diffScaleSubgroup (volume : Measure Space) →* ℝ≥0ˣ :=
  chiDil (volume : Measure Space) unitCube volume_unitCube_ne_zero volume_unitCube_ne_top

private def scaleHomeomorph (a : ℝ) (ha : a ≠ 0) : Space ≃ₜ Space where
  toFun x := a • x
  invFun x := a⁻¹ • x
  left_inv x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ ha]
  right_inv x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ ha]
  continuous_toFun := continuous_id.const_smul a
  continuous_invFun := continuous_id.const_smul a⁻¹

private def scaleDiffeo (a : ℝ) (ha : a ≠ 0) : smoothDiffeomorphismSubgroup Space :=
  ⟨scaleHomeomorph a ha,
    contDiff_id.const_smul a,
    contDiff_id.const_smul a⁻¹⟩

private def scaleSection (r : ℝ≥0ˣ) : diffScaleSubgroup (volume : Measure Space) :=
  let a : ℝ := (r.val : ℝ) ^ (-(1 / 3 : ℝ))
  have hrpos : 0 < (r.val : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr r.ne_zero)
  have hapos : 0 < a := Real.rpow_pos_of_pos hrpos _
  ⟨scaleDiffeo a hapos.ne', by
    refine ⟨r, ?_⟩
    have hmap : scaleDiffeo a hapos.ne' • (volume : Measure Space) =
        Measure.map (fun x : Space => a • x) (volume : Measure Space) := rfl
    rw [hmap, Measure.map_addHaar_smul (volume : Measure Space) hapos.ne',
      Module.finrank_fin_fun]
    have ha3 : a ^ 3 = (r.val : ℝ)⁻¹ := by
      dsimp [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]
      norm_num
      exact Real.rpow_neg_one (r.val : ℝ)
    rw [ha3, inv_inv, abs_of_pos hrpos, ENNReal.ofReal_coe_nnreal]⟩

/-- Constructive exact-sequence isomorphism `Diff_{scale}(Space, volume) ⧸ SDiff(Space, volume) ≃* ℝ≥0ˣ`. -/
def measureScale_quotient_sdiff_equiv :
    diffScaleSubgroup (volume : Measure Space) ⧸
        (sdiffSubgroup (volume : Measure Space)).subgroupOf
          (diffScaleSubgroup (volume : Measure Space)) ≃*
      ℝ≥0ˣ :=
  let hker := chiDil_ker_eq_sdiffSubgroup (volume : Measure Space) unitCube
    volume_unitCube_ne_zero volume_unitCube_ne_top
  let e1 := QuotientGroup.quotientMulEquivOfEq hker.symm
  let e2 := quotientKerEquivOfSection chiDilVolume scaleSection (fun r => by
    have hrpos : 0 < (r.val : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr r.ne_zero)
    let a : ℝ := (r.val : ℝ) ^ (-(1 / 3 : ℝ))
    have hapos : 0 < a := Real.rpow_pos_of_pos hrpos _
    have hsmul : (scaleSection r).1 • (volume : Measure Space) = (r.val : ℝ≥0∞) • volume := by
      have hmap : scaleDiffeo a hapos.ne' • (volume : Measure Space) =
          Measure.map (fun x : Space => a • x) (volume : Measure Space) := rfl
      change scaleDiffeo a hapos.ne' • (volume : Measure Space) = _
      rw [hmap, Measure.map_addHaar_smul (volume : Measure Space) hapos.ne',
        Module.finrank_fin_fun]
      have ha3 : a ^ 3 = (r.val : ℝ)⁻¹ := by
        dsimp [a]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]
        norm_num
        exact Real.rpow_neg_one (r.val : ℝ)
      rw [ha3, inv_inv, abs_of_pos hrpos, ENNReal.ofReal_coe_nnreal]
    exact chiDil_apply_eq_scale (volume : Measure Space) unitCube
      volume_unitCube_ne_zero volume_unitCube_ne_top hsmul)
  e1.trans e2

theorem gl3ToDiffeo_mem_diffScaleSubgroup (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    gl3ToDiffeo g ∈ diffScaleSubgroup (volume : Measure Space) := by
  have hpos : 0 < |(Matrix.det (g : Matrix (Fin 3) (Fin 3) ℝ))⁻¹| :=
    abs_pos.mpr (inv_ne_zero (gl3_det_ne_zero g))
  let r0 : ℝ≥0 := ⟨|(Matrix.det (g : Matrix (Fin 3) (Fin 3) ℝ))⁻¹|, hpos.le⟩
  let c : ℝ≥0ˣ := Units.mk0 r0 (NNReal.coe_ne_zero.mp hpos.ne')
  refine ⟨c, ?_⟩
  rw [gl3ToDiffeo_smul_volume g]
  congr 1
  exact ENNReal.ofReal_eq_coe_nnreal hpos.le

/-- Embedded group homomorphism `GL(3, ℝ) →* diffScaleSubgroup volume`. -/
def gl3ToDiffScale :
    Matrix.GeneralLinearGroup (Fin 3) ℝ →* diffScaleSubgroup (volume : Measure Space) where
  toFun g := ⟨gl3ToDiffeo g, gl3ToDiffeo_mem_diffScaleSubgroup g⟩
  map_one' := by
    apply Subtype.ext
    exact gl3ToDiffeo.map_one
  map_mul' g h := by
    apply Subtype.ext
    exact gl3ToDiffeo.map_mul g h

theorem chiDilVolume_gl3ToDiffScale (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    (chiDilVolume (gl3ToDiffScale g)).val =
      Real.toNNReal |(Matrix.det (g : Matrix (Fin 3) (Fin 3) ℝ))⁻¹| := by
  have hpos : 0 < |(Matrix.det (g : Matrix (Fin 3) (Fin 3) ℝ))⁻¹| :=
    abs_pos.mpr (inv_ne_zero (gl3_det_ne_zero g))
  let c : ℝ≥0ˣ := Units.mk0
    (Real.toNNReal |(Matrix.det (g : Matrix (Fin 3) (Fin 3) ℝ))⁻¹|)
    (ne_of_gt (Real.toNNReal_pos.mpr hpos))
  have hc : (gl3ToDiffScale g).1 • (volume : Measure Space) = (c.val : ℝ≥0∞) • volume := by
    change gl3ToDiffeo g • (volume : Measure Space) = _
    rw [gl3ToDiffeo_smul_volume g]
    rfl
  have heq := chiDil_apply_eq_scale (volume : Measure Space) unitCube
    volume_unitCube_ne_zero volume_unitCube_ne_top hc
  exact congrArg Units.val heq

theorem sl3_mem_chiDilVolume_ker (g : Matrix.SpecialLinearGroup (Fin 3) ℝ) :
    gl3ToDiffScale (sl3ToGL3 g) ∈ chiDilVolume.ker := by
  rw [MonoidHom.mem_ker]
  apply Units.ext
  rw [chiDilVolume_gl3ToDiffScale]
  have hdet : Matrix.det ((sl3ToGL3 g : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    g.2
  simp only [hdet, inv_one, abs_one, Real.toNNReal_one, Units.val_one]

end

end ArnoldSubordinationAndDilatonFibration

end FibrationsAndSubordination

/-! ## Section 5: Constructive `ℤ/2`-Involution, Real GW & Two-Sheet Volume-Scale Calibration -/

section RealGWAndTwoSheetCalibration

section ChoiceFreeZ2Grading

open InfoGeometry.OperatorAlgebra.PeirceSpine
open InfoGeometry.QuantumGeometry.GromovWittenGrothendieck

/-- Even `ℤ/2`-eigensubalgebra `{a : A | σ a = a}` of an algebra automorphism `σ`. -/
def evenSubalgebra {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
    (σ : A ≃ₐ[R] A) : Subalgebra R A where
  carrier := {a | σ a = a}
  mul_mem' {a b} ha hb := by
    change σ (a * b) = a * b
    rw [map_mul σ a b, ha, hb]
  one_mem' := map_one σ
  add_mem' {a b} ha hb := by
    change σ (a + b) = a + b
    rw [map_add σ a b, ha, hb]
  zero_mem' := algEquiv_map_zero σ
  algebraMap_mem' r := σ.commutes r

/-- Odd `ℤ/2`-eigensubmodule `{a : A | σ a = -a}` of an algebra automorphism `σ`. -/
def oddSubmodule {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
    (σ : A ≃ₐ[R] A) : Submodule R A where
  carrier := {a | σ a = -a}
  add_mem' {a b} ha hb := by
    change σ (a + b) = -(a + b)
    rw [map_add σ a b, ha, hb, neg_add]
  zero_mem' := by
    change σ 0 = -0
    rw [algEquiv_map_zero σ, neg_zero]
  smul_mem' r {a} ha := by
    change σ (r • a) = -(r • a)
    rw [Algebra.smul_def, map_mul σ, σ.commutes r, ha, mul_neg, ← Algebra.smul_def]

theorem odd_mul_odd_mem_even {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
    (σ : A ≃ₐ[R] A) {a b : A} (ha : a ∈ oddSubmodule σ) (hb : b ∈ oddSubmodule σ) :
    a * b ∈ evenSubalgebra σ := by
  change σ (a * b) = a * b
  rw [map_mul σ a b, ha, hb, neg_mul_neg]

theorem even_mul_odd_mem_odd {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
    (σ : A ≃ₐ[R] A) {a b : A} (ha : a ∈ evenSubalgebra σ) (hb : b ∈ oddSubmodule σ) :
    a * b ∈ oddSubmodule σ := by
  change σ (a * b) = -(a * b)
  rw [map_mul σ a b, ha, hb, mul_neg]

theorem odd_mul_even_mem_odd {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
    (σ : A ≃ₐ[R] A) {a b : A} (ha : a ∈ oddSubmodule σ) (hb : b ∈ evenSubalgebra σ) :
    a * b ∈ oddSubmodule σ := by
  change σ (a * b) = -(a * b)
  rw [map_mul σ a b, ha, hb, neg_mul]

/-- Odd functional `sTr` (`sTr (σ a) = -sTr a`) satisfies `2 * sTr a = 0` on `evenSubalgebra σ`
(characteristic-free Krein anomaly cancellation). -/
theorem odd_functional_two_mul_eq_zero_on_even {R : Type uR} {A : Type uA}
    [CommRing R] [Ring A] [Algebra R A]
    (σ : A ≃ₐ[R] A) (sTr : A →ₗ[R] R)
    (hsTr : ∀ a : A, sTr (σ a) = -sTr a)
    {a : A} (ha : a ∈ evenSubalgebra σ) :
    (2 : R) * sTr a = 0 := by
  have h1 : sTr a = -sTr a := by
    calc
      sTr a = sTr (σ a) := congrArg sTr ha.symm
      _ = -sTr a := hsTr a
  have h2 : sTr a + sTr a = 0 := by
    calc
      sTr a + sTr a = -sTr a + sTr a := by rw [← h1]
      _ = 0 := neg_add_cancel (sTr a)
  rw [two_mul]
  exact h2

/-- Under `[Invertible (2 : R)]`, every `σ`-odd functional vanishes identically on `evenSubalgebra σ`. -/
theorem odd_functional_eq_zero_on_even {R : Type uR} {A : Type uA}
    [CommRing R] [Ring A] [Algebra R A] [Invertible (2 : R)]
    (σ : A ≃ₐ[R] A) (sTr : A →ₗ[R] R)
    (hsTr : ∀ a : A, sTr (σ a) = -sTr a)
    {a : A} (ha : a ∈ evenSubalgebra σ) :
    sTr a = 0 := by
  have h := odd_functional_two_mul_eq_zero_on_even σ sTr hsTr ha
  calc
    sTr a = ⅟(2 : R) * ((2 : R) * sTr a) := by
      rw [← mul_assoc, invOf_mul_self, one_mul]
    _ = ⅟(2 : R) * 0 := by rw [h]
    _ = 0 := mul_zero _

/-- Constructive `ℤ/2`-involution `a ↦ invS P * a * invS P` associated with an arbitrary
Peirce idempotent `P * P = P` in any noncommutative `[Ring B] [Algebra R B]`. -/
def peirceInvolution {R : Type uR} {B : Type uB} [CommRing R] [Ring B] [Algebra R B]
    {P : B} (hP : P * P = P) : B ≃ₐ[R] B where
  toFun a := invS P * a * invS P
  invFun a := invS P * a * invS P
  left_inv a := by
    have hS : invS P * invS P = 1 :=
      (archetype_A2_peirce_cartan_grading_and_tangent_closure (P := P) hP (0 : B) (0 : B)).1
    calc
      invS P * (invS P * a * invS P) * invS P =
          (invS P * invS P) * a * (invS P * invS P) := by simp only [mul_assoc]
      _ = a := by rw [hS, one_mul, mul_one]
  right_inv a := by
    have hS : invS P * invS P = 1 :=
      (archetype_A2_peirce_cartan_grading_and_tangent_closure (P := P) hP (0 : B) (0 : B)).1
    calc
      invS P * (invS P * a * invS P) * invS P =
          (invS P * invS P) * a * (invS P * invS P) := by simp only [mul_assoc]
      _ = a := by rw [hS, one_mul, mul_one]
  map_mul' a b := by
    have hS : invS P * invS P = 1 :=
      (archetype_A2_peirce_cartan_grading_and_tangent_closure (P := P) hP (0 : B) (0 : B)).1
    calc
      invS P * (a * b) * invS P = invS P * a * (invS P * invS P) * b * invS P := by
        rw [hS, mul_one]
        simp only [mul_assoc]
      _ = (invS P * a * invS P) * (invS P * b * invS P) := by simp only [mul_assoc]
  map_add' a b := by
    rw [mul_add, add_mul]
  commutes' r := by
    have hS : invS P * invS P = 1 :=
      (archetype_A2_peirce_cartan_grading_and_tangent_closure (P := P) hP (0 : B) (0 : B)).1
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, hS]

theorem peirceInvolution_involutive {R : Type uR} {B : Type uB}
    [CommRing R] [Ring B] [Algebra R B] {P : B} (hP : P * P = P) (a : B) :
    peirceInvolution (R := R) hP (peirceInvolution (R := R) hP a) = a :=
  (peirceInvolution (R := R) hP).left_inv a

/-- Noncommutative Peirce `ℤ/2`-grading of `gwGrothendieckArchetypeOperator`:
`quantumCohomology` (`Φ`) lies in `oddSubmodule (peirceInvolution hP)` and
`wdvv` (`V = Φ²`) lies in `evenSubalgebra (peirceInvolution hP)`. -/
theorem peirce_quantum_odd_and_wdvv_even {R : Type uR} {B : Type uB}
    [CommRing R] [Ring B] [Algebra R B] {P : B} (hP : P * P = P) (A C : B) :
    gwGrothendieckArchetypeOperator P A C .quantumCohomology ∈
        oddSubmodule (peirceInvolution (R := R) hP) ∧
      gwGrothendieckArchetypeOperator P A C .wdvv ∈
        evenSubalgebra (peirceInvolution (R := R) hP) := by
  have hGW := gwGrothendieckArchetype_operator_identities (P := P) hP A C
  have hOdd : gwGrothendieckArchetypeOperator P A C .quantumCohomology ∈
      oddSubmodule (peirceInvolution (R := R) hP) := hGW.2.2.2.2.1
  have hEven : gwGrothendieckArchetypeOperator P A C .wdvv ∈
      evenSubalgebra (peirceInvolution (R := R) hP) := by
    rw [← hGW.2.2.2.1]
    exact odd_mul_odd_mem_even (peirceInvolution (R := R) hP) hOdd hOdd
  exact ⟨hOdd, hEven⟩

end ChoiceFreeZ2Grading

section ConcreteRealGWAndCalibration

noncomputable section

open MeasureTheory
open InfoGeometry.Canonical
open InfoGeometry.Canonical.NavierStokesShearReconstruction
open InfoGeometry.Canonical.ArnoldBeltramiFlow
open InfoGeometry.Canonical.ArnoldInformationGeometry
open InfoGeometry.Canonical.ArnoldBeltramiCotangentTransport
open InfoGeometry.Canonical.WeylGaugeOperatorLift
open InfoGeometry.Quantum.DualFlatKreinGraph
open InfoGeometry.QuantumGeometry.GromovWittenGrothendieck
open InfoGeometry.Volume.DeterminantBundle
open InfoGeometry.Volume.Base
open scoped Matrix

/-- Conformal time-reparametrization `t ↦ Φ(c * t)` of a 1-parameter group `Φ`. -/
def rescaleFlow {G : Type*} [Group G] (c : ℝ) (Φ : Multiplicative ℝ →* G) :
    Multiplicative ℝ →* G where
  toFun t := Φ (Multiplicative.ofAdd (c * t.toAdd))
  map_one' := by
    change Φ (Multiplicative.ofAdd (c * (0 : ℝ))) = 1
    rw [mul_zero]
    exact Φ.map_one
  map_mul' t r := by
    change Φ (Multiplicative.ofAdd (c * (t.toAdd + r.toAdd))) =
      Φ (Multiplicative.ofAdd (c * t.toAdd)) * Φ (Multiplicative.ofAdd (c * r.toAdd))
    rw [mul_add, ofAdd_add, Φ.map_mul]

/-- Flow ray normalizer `{g ∈ G | ∃ c : ℝˣ, g • Φ = rescaleFlow c Φ}`. -/
def flowRayNormalizer {G : Type*} [Group G] (Φ : Multiplicative ℝ →* G) : Subgroup G where
  carrier := {g | ∃ c : ℝˣ, g • Φ = rescaleFlow (c : ℝ) Φ}
  one_mem' := ⟨1, by
    apply DFunLike.ext
    intro t
    change (1 : G) * Φ t * (1 : G)⁻¹ = Φ (Multiplicative.ofAdd ((1 : ℝ) * t.toAdd))
    rw [inv_one, one_mul, mul_one, one_mul, ofAdd_toAdd]⟩
  mul_mem' := by
    rintro g h ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    apply DFunLike.ext
    intro t
    calc
      ((g * h) • Φ) t = (g • (h • Φ)) t := by rw [mul_smul]
      _ = g * (h • Φ) t * g⁻¹ := rfl
      _ = g * rescaleFlow (d : ℝ) Φ t * g⁻¹ := by rw [hd]
      _ = (g • Φ) (Multiplicative.ofAdd ((d : ℝ) * t.toAdd)) := rfl
      _ = rescaleFlow (c : ℝ) Φ (Multiplicative.ofAdd ((d : ℝ) * t.toAdd)) := by rw [hc]
      _ = Φ (Multiplicative.ofAdd (((c * d : ℝˣ) : ℝ) * t.toAdd)) := by
        change Φ (Multiplicative.ofAdd ((c : ℝ) * ((d : ℝ) * t.toAdd))) = _
        rw [Units.val_mul, mul_assoc]
  inv_mem' := by
    rintro g ⟨c, hc⟩
    refine ⟨c⁻¹, ?_⟩
    apply DFunLike.ext
    intro t
    have h1 : (g • Φ) (Multiplicative.ofAdd (((c⁻¹ : ℝˣ) : ℝ) * t.toAdd)) =
        Φ t := by
      rw [hc]
      change Φ (Multiplicative.ofAdd ((c : ℝ) * (((c⁻¹ : ℝˣ) : ℝ) * t.toAdd))) = Φ t
      rw [← mul_assoc, Units.val_inv_eq_inv_val, mul_inv_cancel₀ c.ne_zero, one_mul, ofAdd_toAdd]
    calc
      (g⁻¹ • Φ) t = g⁻¹ * Φ t * g := by
        change g⁻¹ * Φ t * (g⁻¹)⁻¹ = _
        rw [inv_inv]
      _ = g⁻¹ * (g * Φ (Multiplicative.ofAdd (((c⁻¹ : ℝˣ) : ℝ) * t.toAdd)) * g⁻¹) * g := by
        rw [← h1]
        rfl
      _ = Φ (Multiplicative.ofAdd (((c⁻¹ : ℝˣ) : ℝ) * t.toAdd)) := by
        simp only [mul_assoc, inv_mul_cancel, mul_one]
        rw [← mul_assoc, inv_mul_cancel, one_mul]

/-- Involutive reflection `(x₀, x₁, x₂) ↦ (-x₀, -x₁, x₂)` on `Space = Fin 3 → ℝ`. -/
def flipXYHomeomorph : Space ≃ₜ Space where
  toFun x := ![-x 0, -x 1, x 2]
  invFun x := ![-x 0, -x 1, x 2]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop

/-- Smooth reflection `flipXYDiffeo ∈ smoothDiffeomorphismSubgroup Space`. -/
def flipXYDiffeo : smoothDiffeomorphismSubgroup Space :=
  ⟨flipXYHomeomorph,
    by
      apply contDiff_pi.2
      intro i
      fin_cases i <;> dsimp [flipXYHomeomorph] <;> fun_prop,
    by
      apply contDiff_pi.2
      intro i
      fin_cases i <;> dsimp [flipXYHomeomorph] <;> fun_prop⟩

theorem flipXYDiffeo_sq_eq_one : flipXYDiffeo * flipXYDiffeo = 1 := by
  apply Subtype.ext
  apply Homeomorph.ext
  intro x
  change flipXYHomeomorph (flipXYHomeomorph x) = x
  exact flipXYHomeomorph.left_inv x

theorem flipXYDiffeo_mem_sdiff : flipXYDiffeo ∈ sdiffSubgroup (volume : Measure Space) := by
  let flipGL : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
    ⟨!![-1, 0, 0; 0, -1, 0; 0, 0, 1], !![-1, 0, 0; 0, -1, 0; 0, 0, 1],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩
  have heq : flipXYDiffeo = gl3ToDiffeo flipGL := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    ext i
    fin_cases i <;>
      simp [flipXYDiffeo, flipXYHomeomorph, gl3ToDiffeo_apply, flipGL, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
  rw [heq, sdiffSubgroup_eq_measure_stabilizer, MulAction.mem_stabilizer_iff,
    gl3ToDiffeo_smul_volume]
  have hdet : Matrix.det (flipGL : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    simp [flipGL, Matrix.det_fin_three]
  simp only [hdet, inv_one, abs_one, ENNReal.ofReal_one, one_smul]

theorem flipXYDiffeo_conj_smoothFlowHom (s : ℝ) :
    flipXYDiffeo • smoothFlowHom s = rescaleFlow ((-1 : ℝˣ) : ℝ) (smoothFlowHom s) := by
  apply DFunLike.ext
  intro t
  apply Subtype.ext
  apply Homeomorph.ext
  intro y
  have hinv_eq : flipXYDiffeo⁻¹ = flipXYDiffeo := by
    apply inv_eq_of_mul_eq_one_left
    exact flipXYDiffeo_sq_eq_one
  have hneg : ((-1 : ℝˣ) : ℝ) * t.toAdd = -t.toAdd := by
    simp only [Units.val_neg, Units.val_one, neg_mul, one_mul]
  change flipXYDiffeo.val ((smoothFlowHom s t).val ((flipXYDiffeo⁻¹).val y)) =
    (smoothFlowHom s (Multiplicative.ofAdd (((-1 : ℝˣ) : ℝ) * t.toAdd))).val y
  rw [hinv_eq, hneg]
  change flipXYHomeomorph (flow s t.toAdd (flipXYHomeomorph y)) = flow s (-t.toAdd) y
  ext i
  fin_cases i <;> simp [flipXYHomeomorph, flow] <;> ring

theorem flipXYDiffeo_mem_flowRayNormalizer (s : ℝ) :
    flipXYDiffeo ∈ flowRayNormalizer (smoothFlowHom s) :=
  ⟨-1, flipXYDiffeo_conj_smoothFlowHom s⟩

/-- Koopman pullback along `flipXYDiffeo` gives an order-2 `ℤ/2` algebra automorphism of
`Space → ℝ`. -/
theorem koopman_flipXYDiffeo_sq_eq_one (f : Space → ℝ) :
    koopmanPullback ℝ flipXYDiffeo (koopmanPullback ℝ flipXYDiffeo f) = f := by
  have h := congrArg (fun α : (Space → ℝ) ≃ₐ[ℝ] (Space → ℝ) => α f)
    (by
      calc
        koopmanHom ℝ (smoothDiffeomorphismSubgroup Space) Space flipXYDiffeo *
            koopmanHom ℝ (smoothDiffeomorphismSubgroup Space) Space flipXYDiffeo =
          koopmanHom ℝ (smoothDiffeomorphismSubgroup Space) Space (flipXYDiffeo * flipXYDiffeo) :=
          (koopmanHom ℝ (smoothDiffeomorphismSubgroup Space) Space).map_mul _ _ |>.symm
        _ = 1 := by
          rw [flipXYDiffeo_sq_eq_one]
          exact (koopmanHom ℝ (smoothDiffeomorphismSubgroup Space) Space).map_one)
  exact h

section QH2Involution

@[instance_reducible]
instance qh2CommRing (q : ℝ) : CommRing (QH2 q) where
  add := QH2.add
  zero := QH2.zero
  neg := QH2.neg
  mul := QH2.mul
  one := QH2.one
  nsmul n a := Nat.rec QH2.zero (fun _ ih => QH2.add ih a) n
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul z a :=
    match z with
    | Int.ofNat n => Nat.rec QH2.zero (fun _ ih => QH2.add ih a) n
    | Int.negSucc n => QH2.neg (Nat.rec QH2.zero (fun _ ih => QH2.add ih a) (n + 1))
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc a b c := by
    change QH2.add (QH2.add a b) c = QH2.add a (QH2.add b c)
    ext <;> dsimp [QH2.add] <;> ring
  zero_add a := by
    change QH2.add QH2.zero a = a
    ext <;> dsimp [QH2.add, QH2.zero] <;> ring
  add_zero a := by
    change QH2.add a QH2.zero = a
    ext <;> dsimp [QH2.add, QH2.zero] <;> ring
  add_comm a b := by
    change QH2.add a b = QH2.add b a
    ext <;> dsimp [QH2.add] <;> ring
  neg_add_cancel a := by
    change QH2.add (QH2.neg a) a = QH2.zero
    ext <;> dsimp [QH2.add, QH2.neg, QH2.zero] <;> ring
  mul_assoc := QH2.wdvv_associativity
  mul_comm := QH2.quantum_commutativity
  one_mul := QH2.one_mul_eq
  mul_one := QH2.mul_one_eq
  zero_mul a := by
    change QH2.mul QH2.zero a = QH2.zero
    ext <;> dsimp [QH2.mul, QH2.zero] <;> ring
  mul_zero a := by
    change QH2.mul a QH2.zero = QH2.zero
    ext <;> dsimp [QH2.mul, QH2.zero] <;> ring
  left_distrib a b c := by
    change QH2.mul a (QH2.add b c) = QH2.add (QH2.mul a b) (QH2.mul a c)
    ext <;> dsimp [QH2.mul, QH2.add] <;> ring
  right_distrib a b c := by
    change QH2.mul (QH2.add a b) c = QH2.add (QH2.mul a c) (QH2.mul b c)
    ext <;> dsimp [QH2.mul, QH2.add] <;> ring

@[instance_reducible]
instance qh2Algebra (q : ℝ) : Algebra ℝ (QH2 q) where
  smul r u := ⟨r * u.c0, r * u.c1⟩
  algebraMap :=
    { toFun := fun r => ⟨r, 0⟩
      map_one' := rfl
      map_mul' := fun r s => by
        change (⟨r * s, 0⟩ : QH2 q) = QH2.mul ⟨r, 0⟩ ⟨s, 0⟩
        ext <;> dsimp [QH2.mul] <;> ring
      map_zero' := rfl
      map_add' := fun r s => by
        change (⟨r + s, 0⟩ : QH2 q) = QH2.add ⟨r, 0⟩ ⟨s, 0⟩
        ext
        · dsimp [QH2.add]
        · dsimp [QH2.add]; ring }
  commutes' r u := by
    change QH2.mul ⟨r, 0⟩ u = QH2.mul u ⟨r, 0⟩
    ext <;> dsimp [QH2.mul] <;> ring
  smul_def' r u := by
    change (⟨r * u.c0, r * u.c1⟩ : QH2 q) = QH2.mul ⟨r, 0⟩ u
    ext <;> dsimp [QH2.mul] <;> ring

/-- `GromovWittenGrothendieck.weyl_involution` packaged as an `ℝ`-algebra automorphism of `QH2 q`. -/
def weylInvolutionAlgEquiv (q : ℝ) : QH2 q ≃ₐ[ℝ] QH2 q where
  toFun := weyl_involution
  invFun := weyl_involution
  left_inv u := by
    ext <;> simp only [weyl_involution, neg_neg]
  right_inv u := by
    ext <;> simp only [weyl_involution, neg_neg]
  map_mul' := weyl_involution_mul
  map_add' u v := by
    change weyl_involution (QH2.add u v) = QH2.add (weyl_involution u) (weyl_involution v)
    ext
    · dsimp [weyl_involution, QH2.add]
    · dsimp [weyl_involution, QH2.add]; ring
  commutes' r := by
    change weyl_involution ⟨r, 0⟩ = ⟨r, 0⟩
    ext
    · dsimp [weyl_involution]
    · dsimp [weyl_involution]; ring

theorem qh2_weyl_grading (q : ℝ) :
    (QH2.one (q := q)) ∈ evenSubalgebra (weylInvolutionAlgEquiv q) ∧
      (QH2.x_class (q := q)) ∈ oddSubmodule (weylInvolutionAlgEquiv q) ∧
      (QH2.x_class (q := q)) * (QH2.x_class (q := q)) ∈
        evenSubalgebra (weylInvolutionAlgEquiv q) := by
  have hone : (QH2.one (q := q)) ∈ evenSubalgebra (weylInvolutionAlgEquiv q) :=
    (evenSubalgebra (weylInvolutionAlgEquiv q)).one_mem
  have hx : (QH2.x_class (q := q)) ∈ oddSubmodule (weylInvolutionAlgEquiv q) := by
    change weyl_involution (QH2.x_class (q := q)) = QH2.neg (QH2.x_class (q := q))
    ext
    · dsimp [weyl_involution, QH2.x_class, QH2.neg]; ring
    · dsimp [weyl_involution, QH2.x_class, QH2.neg]
  exact ⟨hone, hx, odd_mul_odd_mem_even (weylInvolutionAlgEquiv q) hx hx⟩

end QH2Involution

/-- `GL(3, ℝ)` linear automorphism on `Space = Fin 3 → ℝ`. -/
def gl3SpaceLinearEquiv (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Space ≃ₗ[ℝ] Space where
  toLinearMap := Matrix.toLin' (g : Matrix (Fin 3) (Fin 3) ℝ)
  invFun := Matrix.toLin' ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ))
  left_inv x := by
    change ((↑g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  right_inv x := by
    change (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (((↑g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

/-- Continuous linear equivalence on `Vector 3 = EuclideanSpace ℝ (Fin 3)` conjugated from
`Space` via `coordinateEuclidean`. -/
def gl3EuclideanCLE (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    InfoGeometry.Quantum.DualFlatKreinGraph.Vector 3 ≃L[ℝ]
      InfoGeometry.Quantum.DualFlatKreinGraph.Vector 3 :=
  ((coordinateEuclidean.symm.trans (gl3SpaceLinearEquiv g)).trans
    coordinateEuclidean).toContinuousLinearEquiv

/-- Sheetwise two-sheet `LiftedSheetAut` on `Vector 3` induced by `(gPlus, gMinus) : GL(3, ℝ)`. -/
def gl3ToLiftedSheetAut (gPlus gMinus : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    LiftedSheetAut (E := InfoGeometry.Quantum.DualFlatKreinGraph.Vector 3) where
  plus := gl3EuclideanCLE gPlus
  minus := gl3EuclideanCLE gMinus

theorem volumeScale_gl3EuclideanCLE (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    volumeScale (gl3EuclideanCLE g).toLinearEquiv =
      |Matrix.det (g : Matrix (Fin 3) (Fin 3) ℝ)| := by
  have hle : (gl3EuclideanCLE g).toLinearEquiv =
      (coordinateEuclidean.symm.trans (gl3SpaceLinearEquiv g)).trans coordinateEuclidean := by
    ext x i
    rfl
  rw [volumeScale, hle]
  change |((LinearEquiv.det ((coordinateEuclidean.symm.trans
      (gl3SpaceLinearEquiv g)).trans coordinateEuclidean) : ℝˣ) : ℝ)| = _
  have hdet_eq : LinearEquiv.det ((coordinateEuclidean.symm.trans
      (gl3SpaceLinearEquiv g)).trans coordinateEuclidean) =
      LinearEquiv.det (gl3SpaceLinearEquiv g) :=
    LinearEquiv.det_conj (gl3SpaceLinearEquiv g) coordinateEuclidean
  have hdet : ((LinearEquiv.det ((coordinateEuclidean.symm.trans
      (gl3SpaceLinearEquiv g)).trans coordinateEuclidean) : ℝˣ) : ℝ) =
      Matrix.det (g : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [hdet_eq, LinearEquiv.coe_det]
    exact LinearMap.det_toLin' (g : Matrix (Fin 3) (Fin 3) ℝ)
  rw [hdet]

theorem volumeScale_gl3EuclideanCLE_eq_inv_chiDilVolume
    (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    volumeScale (gl3EuclideanCLE g).toLinearEquiv =
      ((chiDilVolume (gl3ToDiffScale g)).val : ℝ)⁻¹ := by
  rw [volumeScale_gl3EuclideanCLE, chiDilVolume_gl3ToDiffScale]
  have hpos : 0 < |(Matrix.det (g : Matrix (Fin 3) (Fin 3) ℝ))⁻¹| :=
    abs_pos.mpr (inv_ne_zero (gl3_det_ne_zero g))
  rw [Real.coe_toNNReal _ hpos.le, abs_inv, inv_inv]

/-- Exact two-sheet calibration theorem bridging `WeylGWTwoSheetCalibration`, `gl3ToLiftedSheetAut`,
`chiDilVolume`, and `gl3ToDiffScale`. -/
theorem gl3_twoSheet_calibration_bridge
    {G T Target Coeff : Type*}
    (gPlus gMinus : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (B : WeylGWTwoSheetCalibration (InfoGeometry.Quantum.DualFlatKreinGraph.Vector 3)
      G T Target Coeff)
    (hBg : B.g = gl3ToLiftedSheetAut gPlus gMinus) :
    commonVolumeScale B.g =
        Real.sqrt (((chiDilVolume (gl3ToDiffScale gPlus)).val : ℝ)⁻¹ *
          ((chiDilVolume (gl3ToDiffScale gMinus)).val : ℝ)⁻¹) ∧
      B.relativePartitionRatio =
        (chiDilVolume (gl3ToDiffScale gMinus)).val /
          (chiDilVolume (gl3ToDiffScale gPlus)).val ∧
      LiftedSheetAut.commonLogCoordinate B.g =
        (Real.log |Matrix.det (gPlus : Matrix (Fin 3) (Fin 3) ℝ)| +
          Real.log |Matrix.det (gMinus : Matrix (Fin 3) (Fin 3) ℝ)|) / 2 ∧
      LiftedSheetAut.relativeLogCoordinate B.g =
        (Real.log |Matrix.det (gPlus : Matrix (Fin 3) (Fin 3) ℝ)| -
          Real.log |Matrix.det (gMinus : Matrix (Fin 3) (Fin 3) ℝ)|) / 2 := by
  have hp : volumeScale B.g.plus.toLinearEquiv =
      ((chiDilVolume (gl3ToDiffScale gPlus)).val : ℝ)⁻¹ := by
    rw [hBg]
    exact volumeScale_gl3EuclideanCLE_eq_inv_chiDilVolume gPlus
  have hm : volumeScale B.g.minus.toLinearEquiv =
      ((chiDilVolume (gl3ToDiffScale gMinus)).val : ℝ)⁻¹ := by
    rw [hBg]
    exact volumeScale_gl3EuclideanCLE_eq_inv_chiDilVolume gMinus
  have hp_det : volumeScale B.g.plus.toLinearEquiv =
      |Matrix.det (gPlus : Matrix (Fin 3) (Fin 3) ℝ)| := by
    rw [hBg]
    exact volumeScale_gl3EuclideanCLE gPlus
  have hm_det : volumeScale B.g.minus.toLinearEquiv =
      |Matrix.det (gMinus : Matrix (Fin 3) (Fin 3) ℝ)| := by
    rw [hBg]
    exact volumeScale_gl3EuclideanCLE gMinus
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold commonVolumeScale
    rw [hp, hm]
  · unfold WeylGWTwoSheetCalibration.relativePartitionRatio
    rw [← B.plusVolume_eq, ← B.minusVolume_eq, hp, hm, inv_div_inv]
  · unfold LiftedSheetAut.commonLogCoordinate LiftedSheetAut.logPlusVolume
      LiftedSheetAut.logMinusVolume
    rw [hp_det, hm_det]
  · unfold LiftedSheetAut.relativeLogCoordinate LiftedSheetAut.logPlusVolume
      LiftedSheetAut.logMinusVolume
    rw [hp_det, hm_det]

theorem gl3ToLiftedSheetAut_balanced_character (g : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    LiftedSheetAut.IsGaugeBalanced (gl3ToLiftedSheetAut g g) ∧
      LiftedSheetAut.determinantCharacter (gl3ToLiftedSheetAut g g) = 1 := by
  have hbal : LiftedSheetAut.IsGaugeBalanced (gl3ToLiftedSheetAut g g) := rfl
  exact ⟨hbal, LiftedSheetAut.determinantCharacter_eq_one_of_isGaugeBalanced hbal⟩

end

end ConcreteRealGWAndCalibration

end RealGWAndTwoSheetCalibration

/-! ## Section 6: Grothendieck Rings of Algebraic Varieties, K-Theory & M3 GRR Cross-Link -/

section GrothendieckRingsAndKTheory

section ChoiceFreeNoncommKTheory

open InfoGeometry.OperatorAlgebra.ErlangenJaynesGromov
open InfoGeometry.OperatorAlgebra.PeirceSpine
open InfoGeometry.Canonical.ProjectiveSpaceGrothendieckRing

/-- Noncommutative `ℙ¹` nilpotent-parabolic bridge: `(1 - T) ^ 2 = 0` in `[Ring R] [Algebra K R]`
yields both `IsUnit T` (choice-free via `invT = 1 + (1 - T)`) and the continuum-looking power law
`(1 + t • (1 - T)) ^ m = 1 + ((m : K) * t) • (1 - T)` (`ErlangenJaynesGromov`). -/
theorem projectiveSpace_one_nilpotent_power_law
    {K : Type uR} {R : Type uA} [CommRing K] [Ring R] [Algebra K R]
    (T : R) (hT : (1 - T) ^ 2 = 0) (t : K) (m : ℕ) :
    IsUnit T ∧
      IsNilpotent (1 - T) ∧
      (1 + t • (1 - T)) ^ m = 1 + ((m : K) * t) • (1 - T) := by
  have hsq : (1 - T) * (1 - T) = 0 := by
    rw [← pow_two]
    exact hT
  have hunit : IsUnit T := by
    let invT : R := 1 + (1 - T)
    have hT_eq : 1 - (1 - T) = T := sub_sub_cancel (1 : R) T
    have h_mul : T * invT = 1 := by
      calc
        T * invT = (1 - (1 - T)) * (1 + (1 - T)) := by
          dsimp [invT]
          rw [hT_eq]
        _ = (1 - (1 - T)) * 1 + (1 - (1 - T)) * (1 - T) := mul_add _ _ _
        _ = (1 - (1 - T)) + (1 * (1 - T) - (1 - T) * (1 - T)) := by
          rw [mul_one, sub_mul]
        _ = 1 - (1 - T) + ((1 - T) - 0) := by rw [one_mul, hsq]
        _ = 1 - (1 - T) + (1 - T) := by rw [sub_zero]
        _ = 1 := sub_add_cancel 1 (1 - T)
    have h_mul_right : invT * T = 1 := by
      calc
        invT * T = (1 + (1 - T)) * (1 - (1 - T)) := by
          dsimp [invT]
          rw [hT_eq]
        _ = 1 * (1 - (1 - T)) + (1 - T) * (1 - (1 - T)) := add_mul _ _ _
        _ = (1 - (1 - T)) + ((1 - T) * 1 - (1 - T) * (1 - T)) := by
          rw [one_mul, mul_sub]
        _ = 1 - (1 - T) + ((1 - T) - 0) := by rw [mul_one, hsq]
        _ = 1 - (1 - T) + (1 - T) := by rw [sub_zero]
        _ = 1 := sub_add_cancel 1 (1 - T)
    exact ⟨⟨T, invT, h_mul, h_mul_right⟩, rfl⟩
  exact ⟨hunit,
    projective_space_nilpotent T 1 hT,
    OperatorErlangenSystem.nilpotent_power_law (1 - T) hsq t m⟩

/-- Peirce `conePlus P A` (`(conePlus P A)^2 = 0`) realizes the `ℙ¹` Grothendieck-ring
invertibility and parabolic power law in any noncommutative `[Ring B] [Algebra K B]`. -/
theorem peirce_conePlus_projective_power_law
    {K : Type uR} {B : Type uB} [CommRing K] [Ring B] [Algebra K B]
    {P : B} (hP : P * P = P) (A : B) (t : K) (m : ℕ) :
    IsUnit (1 - conePlus P A) ∧
      IsNilpotent (conePlus P A) ∧
      (1 + t • conePlus P A) ^ m = 1 + ((m : K) * t) • conePlus P A := by
  have hsq : conePlus P A * conePlus P A = 0 :=
    (archetype_A3_nilpotent_cones_and_tetraktys_table (P := P) hP A (0 : B)).1
  have hpow : (1 - (1 - conePlus P A)) ^ 2 = 0 := by
    rw [sub_sub_cancel, pow_two]
    exact hsq
  have hlaw := projectiveSpace_one_nilpotent_power_law (1 - conePlus P A) hpow t m
  rw [sub_sub_cancel] at hlaw
  exact hlaw

/-- Noncommutative `Gr(2,4)` Schubert elimination preserved along any `RingHom φ : R →+* S`
over arbitrary noncommutative `[Ring R] [Ring S]`. -/
theorem gr24_noncomm_elimination_pair {R : Type uR} {S : Type uS} [Ring R] [Ring S]
    (φ : R →+* S) (e₁ e₂ f₁ f₂ : R)
    (h1 : e₁ + f₁ = 4)
    (h2 : e₂ + e₁ * f₁ + f₂ = 6)
    (h3 : e₂ * f₁ + e₁ * f₂ = 4)
    (h4 : e₂ * f₂ = 1) :
    (e₂ * (4 - e₁) + e₁ * (6 - e₂ - 4 * e₁ + e₁ ^ 2) = 4) ∧
      (e₂ * (6 - e₂ - 4 * e₁ + e₁ ^ 2) = 1) ∧
      (φ e₂ * (4 - φ e₁) + φ e₁ * (6 - φ e₂ - 4 * φ e₁ + (φ e₁) ^ 2) = 4) :=
  ConstructiveGRRClosedImmersionBridge.noncomm_gr24_elimination φ e₁ e₂ f₁ f₂ h1 h2 h3 h4

end ChoiceFreeNoncommKTheory

section BostConnesKTheoryLayerB

open InfoGeometry.Canonical.BostConnesKMS
open InfoGeometry.Canonical.BostConnesKTheory
open InfoGeometry.Canonical.PeirceProjectorGrothendieckClass

/-- Constructive lift of a Bost–Connes KMS range projector `S_n S_n^*` into
`PeirceProjectorGrothendieckClass.Idempotent Op` via `S_isometry`
(Layer B: inherits `Classical.choice` from `BostConnesKMS`). -/
def kmsIdempotent {Op : Type*} [Ring Op] [StarRing Op]
    (C : BostConnesCuntzSystem Op) (n : ℕ+) : Idempotent Op where
  val := kmsProjector C n
  is_idem := by
    change (S C n * star (S C n)) * (S C n * star (S C n)) = S C n * star (S C n)
    calc
      (S C n * star (S C n)) * (S C n * star (S C n)) =
          S C n * (star (S C n) * S C n) * star (S C n) := by simp only [mul_assoc]
      _ = S C n * 1 * star (S C n) := by rw [S_isometry C n]
      _ = S C n * star (S C n) := by rw [mul_one]

theorem kmsIdempotent_k0Class_eq {Op : Type*} [Ring Op] [StarRing Op]
    (C : BostConnesCuntzSystem Op) (n : ℕ+) :
    k0Class (kmsIdempotent C n) = projectorGrothendieckClass C n :=
  Eq.refl (grothendieckMap Op (kmsProjector C n))

/-- Unification of Bost–Connes projector inclusion–exclusion with Peirce `k0Class_addOrtho`
when two KMS range projectors are orthogonal (`eₙ eₘ = 0`, `eₘ eₙ = 0`). -/
theorem kmsIdempotent_orthogonal_inclusion_exclusion {Op : Type*} [Ring Op] [StarRing Op]
    (C : BostConnesCuntzSystem Op) (n m : ℕ+)
    (hOrtho : Orthogonal (kmsIdempotent C n) (kmsIdempotent C m)) :
    projectorGrothendieckClass C n + projectorGrothendieckClass C m =
        k0Class (addOrtho (kmsIdempotent C n) (kmsIdempotent C m) hOrtho) ∧
      grothendieckMap Op
          (kmsProjector C n + kmsProjector C m - kmsProjector C n * kmsProjector C m) +
        grothendieckMap Op (kmsProjector C n * kmsProjector C m) =
        k0Class (addOrtho (kmsIdempotent C n) (kmsIdempotent C m) hOrtho) := by
  have hsum : projectorGrothendieckClass C n + projectorGrothendieckClass C m =
      k0Class (addOrtho (kmsIdempotent C n) (kmsIdempotent C m) hOrtho) := by
    rw [← kmsIdempotent_k0Class_eq C n, ← kmsIdempotent_k0Class_eq C m,
      k0Class_addOrtho (kmsIdempotent C n) (kmsIdempotent C m) hOrtho]
  refine ⟨hsum, ?_⟩
  rw [← projectorGrothendieckClass_inclusion_exclusion C n m]
  exact hsum

end BostConnesKTheoryLayerB

section ConcreteVarietiesFibonacciAndGRR

noncomputable section

open InfoGeometry.OperatorAlgebra.ErlangenJaynesGromov
open InfoGeometry.Canonical.ProjectiveSpaceGrothendieckRing
open InfoGeometry.Canonical.GrothendieckFrobeniusGromovWittenUnifiedBridge
open InfoGeometry.Canonical.ConstructiveGRRClosedImmersionBridge
open InfoGeometry.QuantumGeometry.GromovWittenGrothendieck

/-- Closed noncommutativity witness on `Matrix (Fin 2) (Fin 2) ℝ` (OpenGauss T16). -/
theorem mat2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply] at h00

/-- Concrete `Matrix (Fin 2) (Fin 2) ℝ` unification of `ConstructiveGRRClosedImmersionBridge`
(`noncomm_rankOne_koszul_of_nilpotent`) and `ErlangenJaynesGromov.nilpotent_power_law` at
`nilpotentShift2`. -/
theorem nilpotentShift2_projective_power_law (t : ℝ) (m : ℕ) :
    IsUnit (noncommExpEval nilpotentShift2 nilpotentShift2_sq GRR.expNeg) ∧
      noncommExpEval nilpotentShift2 nilpotentShift2_sq GRR.toddSeries *
          (1 - noncommExpEval nilpotentShift2 nilpotentShift2_sq GRR.expNeg) =
        nilpotentShift2 ∧
      (1 + t • nilpotentShift2) ^ m = 1 + ((m : ℝ) * t) • nilpotentShift2 := by
  have hkos := noncomm_rankOne_koszul_of_nilpotent nilpotentShift2 nilpotentShift2_sq
  have hsq : nilpotentShift2 * nilpotentShift2 = 0 := by
    rw [← pow_two]
    exact nilpotentShift2_sq
  exact ⟨hkos.2.1, hkos.2.2.2, OperatorErlangenSystem.nilpotent_power_law nilpotentShift2 hsq t m⟩

/-- Unified comparison of the three Grothendieck/GW fusion laws:
1. Fibonacci fusion ring (`τ * τ = 1 + τ`, WDVV associativity),
2. Classical/GW `QH2` (`x * x = q • 1`, Weyl involution),
3. Noncommutative Peirce operator GW (`Φ * Φ = V`, `S * Φ * S = -Φ`). -/
theorem fibonacci_quantum_ring_vs_qh2_and_peirce (q : ℝ)
    {B : Type*} [Ring B] {P : B} (hP : P * P = P) (A C : B) :
    quantumMultiply quantumUnit quantumTau = quantumTau ∧
      quantumMultiply quantumTau quantumTau = (fun l => quantumUnit l + quantumTau l) ∧
      (∀ i j k l : Fin 2,
        (∑ a : Fin 2, fibonacciStructureConstants i j a * fibonacciStructureConstants a k l) =
          ∑ a : Fin 2, fibonacciStructureConstants j k a * fibonacciStructureConstants i a l) ∧
      QH2.mul (QH2.x_class (q := q)) (QH2.x_class (q := q)) = ⟨q, 0⟩ ∧
      gwGrothendieckArchetypeOperator P A C .quantumCohomology *
          gwGrothendieckArchetypeOperator P A C .quantumCohomology =
        gwGrothendieckArchetypeOperator P A C .wdvv := by
  have hGW := gwGrothendieckArchetype_operator_identities (P := P) hP A C
  exact ⟨quantum_unit_mul_tau, quantum_tau_mul_tau, fibonacci_wdvv_associativity,
    QH2.quantum_hyperplane_square, hGW.2.2.2.1⟩

/-- Cross-link to M3's constructive `ClosedImmersion` / `ℙⁿ` GRR / HRR bridge:
linear embeddings `ℙ^m ↪ ℙⁿ`, unconditional `ℙⁿ` `GrothendieckRiemannRoch` + HRR twist counts,
and `td(ℙ³) = m2_positroid_todd_class`. -/
theorem grr_p3_m2_positroid_and_hrr_link (n d : ℕ) :
    (∀ x : (pnK0 n).G,
        (pnCohomologyPushforward n).f_star ((pnChernCharacter n).ch x * (pnToddClass n).td) =
          ptChernCharacter.ch ((pnK0Pushforward n).f_shriek x) * ptToddClass.td) ∧
      (pnCohomologyPushforward n).f_star
          ((pnChernCharacter n).ch ((projTInv n) ^ d) * (pnToddClass n).td) =
        (Nat.choose (n + d) n : ℝ) ∧
      (pnToddClass 3).td = InfoGeometry.Topology.m2_positroid_todd_class (pnCohomology 3) (chowH 3 ℝ) :=
  ⟨fun x => ((pnGrothendieckRiemannRoch n).grr_identity x).symm,
    (pn_twist_hrr n d).1,
    p3_todd_matches_m2_positroid_todd_class⟩

end

end ConcreteVarietiesFibonacciAndGRR

end GrothendieckRingsAndKTheory

end InfoGeometry.Canonical.ErlangenGromovSouriauGrothendieckBridge

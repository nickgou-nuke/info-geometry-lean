/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Mathlib.Algebra.Lie.Basic
import InfoGeometry.Core.SymmetricSpaces
import InfoGeometry.Core.HomogeneousSpaces
import InfoGeometry.Geometry.MetriplecticKahlerInterfaces
import InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
import InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling
import InfoGeometry.SuperGrassmannian.TripotentFrameHomogeneousOrbit
import InfoGeometry.SuperGrassmannian.TripotentFrameOrbitTransport
import InfoGeometry.SuperGrassmannian.QuantizedSuperGrassmannianSeamBridge
import InfoGeometry.Synthesis.DrazinCoreCartanNoetherBridge
import InfoGeometry.Synthesis.FiveGradedPart2Invariants
import InfoGeometry.Synthesis.SouriauPotentialMetricKKSFlowCompatibility
import InfoGeometry.Synthesis.ErlangenModularGeometryCompatibility
import InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies

/-!
# Erlangen 2.0 Categorical Functor Spine and Typed Edges

This module defines categories and functors for the displayed structures while
reusing the existing repository owners. Geometric compatibility data are explicit
hypotheses carried by objects and morphisms; the category constructors do not
construct a homogeneous-space KKS form from a para-Kähler datum.

1. **Ontology Layer Separation**:
   - **Structure Graph** (`SymPairObj`, `Graded5Cat`, `HomSpaceObj`, `ParaKahlerLieKKSObj`,
     `CompatibleKKSObj`, `LieModuleObj`): genuine Mathlib categories for symmetric pairs,
     5-graded superalgebras, homogeneous spaces, compatible Para-Kähler/KKS/metriplectic
     systems, and Lie modules.
   - **Typed five-graded morphism edges** (`MorphismEdge`): edges carry actual
     morphisms in the existing `FiveGradedObj ℂ` category. The current graph records
     the two inclusions into `sl41Obj`; it does not assert an inverse real-form map.
2. **Checked Functors & Non-Unital Boundary**:
   - `erlangenFunctor : SymPairObj ⥤ HomSpaceObj` (`(G, θ, K) ↦ (G, G ⧸ K, eK)`);
   - `kksFunctor : ParaKahlerLieKKSObj ⥤ CompatibleKKSObj` (model-scoped with explicit
     `h_compat : kksForm μ = paraBerryTwoForm ∘ solderMap`, instantiated concretely by
     `gibbsFlowParaKahler`);
   - `noetherFunctor : CompatibleKKSObj ⥤ LieModuleObj ℝ` with KKS/Noether naturality
     and coadjoint stabilizer conservation;
   - `unitalFiveGraded_vs_nonUnital_caveat`: explicit witness showing unital `AlgEquiv`
     induces `Aˣ ≃* Bˣ`, whereas non-unital `FiveGradedHom` preserves Peirce grades
     without preserving `1`.

3. **Frame-Orbit Transport (`algEquiv_frame_orbit_transport`)**:
   Directly reuses `TripotentFrameOrbitTransport` (`MapsFrame`, `unitEquivOfRingEquiv`,
   `stabilizer_iff_map_stabilizer`, `orbitQuotientEquiv`, `orbitQuotientEquiv_smul`,
   `map_gradeP2/P1/0/M1/M2`).

4. **Drazin Closure & Inönü–Wigner Contractions**:
   Builds on `DrazinCoreCartanNoetherBridge` (`coreD`, `coreUnifiedCartan`):
   - `coreD_unit_conj_invariant`: inner-conjugation invariance of `coreD` (using explicit
     unit conjugation `(u : A) * X * (↑(u⁻¹) : A)`);
   - `drazin_radical_nilpotent_zero_core`: radical nilpotency `(Q_rad * M * Q_rad)^k = 0`
     (`1 ≤ k`) and zero core projection for all positive powers;
   - `gradedScale_comm_coreD`, `iwBracketContraction_weightDependent_zero_limit`
     (retaining `{g_{+1}, g_{+1}} ⊆ g_{+2}` 2-step nilpotent ideal at `δ = 0`), and
     `iwBracketContraction_uniform_abelian_limit` (collapsing to an abelian ideal at `δ = 0`).
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.Erlangen2FunctorOntology

noncomputable section

open CategoryTheory
open InfoGeometry.Core
open InfoGeometry.Geometry
open InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
open InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.SuperGrassmannian.TripotentFrameHomogeneousOrbit
open InfoGeometry.SuperGrassmannian.TripotentFrameOrbitTransport
open InfoGeometry.SuperGrassmannian.QuantizedSuperGrassmannianSeamBridge
open InfoGeometry.Synthesis.DrazinCoreCartanNoetherBridge
open InfoGeometry.Synthesis.FiveGradedPart2Invariants
open InfoGeometry.Synthesis.SouriauPotentialMetricKKSFlowCompatibility
open InfoGeometry.Synthesis.ErlangenModularGeometryCompatibility
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT
open InfoGeometry.OperatorAlgebra.RealPhaseObservableBracket
open InfoGeometry.Thermo.RealMatrixGibbs
open InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies

universe uR u uA v

-- ============================================================================
-- Section 1: Structure Graph Categories & Re-Exports
-- ============================================================================

section StructureGraph

/-- Re-export of the existing 5-graded superalgebra category (`FiveGradedObj R`). -/
abbrev Graded5Cat (R : Type uR) [CommRing R] := FiveGradedObj.{uR, uA} R

/-- Object of the category of symmetric pairs `(G, θ, K)` over `InfoGeometry.Core`. -/
structure SymPairObj where
  G : Type u
  [groupInst : Group G]
  pair : InfoGeometry.Core.SymmetricPair G

attribute [instance] SymPairObj.groupInst

/-- Morphism of symmetric pairs: a group homomorphism intertwining `θ` and hence preserving `K`. -/
structure SymPairHom (S₁ S₂ : SymPairObj.{u}) where
  toMonoidHom : S₁.G →* S₂.G
  equivariant_θ : ∀ g : S₁.G,
    toMonoidHom (S₁.pair.θ.toMulAut g) = S₂.pair.θ.toMulAut (toMonoidHom g)

instance {S : SymPairObj.{u}} : Inhabited (SymPairHom S S) where
  default :=
    { toMonoidHom := MonoidHom.id S.G
      equivariant_θ := fun _ => rfl }

namespace SymPairHom

@[ext]
theorem ext {S₁ S₂ : SymPairObj.{u}} {f g : SymPairHom S₁ S₂}
    (h : f.toMonoidHom = g.toMonoidHom) : f = g := by
  cases f
  cases g
  simp only at h
  subst h
  rfl

/-- Every `SymPairHom` maps `S₁.pair.K` into `S₂.pair.K`. -/
theorem map_K {S₁ S₂ : SymPairObj.{u}} (f : SymPairHom S₁ S₂)
    {g : S₁.G} (hg : g ∈ S₁.pair.K) : f.toMonoidHom g ∈ S₂.pair.K := by
  rw [S₂.pair.fix_eq, ← f.equivariant_θ, (S₁.pair.fix_eq g).mp hg]

theorem map_K_le_comap {S₁ S₂ : SymPairObj.{u}} (f : SymPairHom S₁ S₂) :
    S₁.pair.K ≤ S₂.pair.K.comap f.toMonoidHom :=
  fun _ hg => f.map_K hg

/-- Identity morphism of symmetric pairs. -/
def id (S : SymPairObj.{u}) : SymPairHom S S where
  toMonoidHom := MonoidHom.id S.G
  equivariant_θ _ := rfl

/-- Composition of symmetric-pair morphisms. -/
def comp {S₁ S₂ S₃ : SymPairObj.{u}} (f : SymPairHom S₁ S₂) (g : SymPairHom S₂ S₃) :
    SymPairHom S₁ S₃ where
  toMonoidHom := g.toMonoidHom.comp f.toMonoidHom
  equivariant_θ x := by
    simp only [MonoidHom.comp_apply, f.equivariant_θ, g.equivariant_θ]

end SymPairHom

instance instCategorySymPairObj : CategoryTheory.Category.{u, u + 1} SymPairObj.{u} where
  Hom S₁ S₂ := SymPairHom S₁ S₂
  id S := SymPairHom.id S
  comp f g := SymPairHom.comp f g
  id_comp _ := by apply SymPairHom.ext; ext x; rfl
  comp_id _ := by apply SymPairHom.ext; ext x; rfl
  assoc _ _ _ := by apply SymPairHom.ext; ext x; rfl

/-- Object of pointed homogeneous `G`-spaces `(G, X, x₀)` with `IsHomogeneousSpace G X`. -/
structure HomSpaceObj where
  G : Type u
  X : Type v
  [groupInst : Group G]
  [actionInst : MulAction G X]
  isHomogeneous : InfoGeometry.Core.IsHomogeneousSpace G X
  basepoint : X

attribute [instance] HomSpaceObj.groupInst HomSpaceObj.actionInst

/-- Equivariant pointed morphism between homogeneous spaces. -/
structure HomSpaceHom (H₁ H₂ : HomSpaceObj.{u, v}) where
  groupHom : H₁.G →* H₂.G
  spaceMap : H₁.X → H₂.X
  equivariant : ∀ (g : H₁.G) (x : H₁.X), spaceMap (g • x) = groupHom g • spaceMap x
  map_basepoint : spaceMap H₁.basepoint = H₂.basepoint

instance {H : HomSpaceObj.{u, v}} : Inhabited (HomSpaceHom H H) where
  default :=
    { groupHom := MonoidHom.id H.G
      spaceMap := _root_.id
      equivariant := fun _ _ => rfl
      map_basepoint := rfl }

namespace HomSpaceHom

@[ext]
theorem ext {H₁ H₂ : HomSpaceObj.{u, v}} {f g : HomSpaceHom H₁ H₂}
    (hg : f.groupHom = g.groupHom) (hs : f.spaceMap = g.spaceMap) : f = g := by
  cases f
  cases g
  simp only at hg hs
  subst hg hs
  rfl

def id (H : HomSpaceObj.{u, v}) : HomSpaceHom H H where
  groupHom := MonoidHom.id H.G
  spaceMap := _root_.id
  equivariant _ _ := rfl
  map_basepoint := rfl

def comp {H₁ H₂ H₃ : HomSpaceObj.{u, v}}
    (f : HomSpaceHom H₁ H₂) (g : HomSpaceHom H₂ H₃) : HomSpaceHom H₁ H₃ where
  groupHom := g.groupHom.comp f.groupHom
  spaceMap := g.spaceMap ∘ f.spaceMap
  equivariant x y := by
    simp only [Function.comp_apply, MonoidHom.comp_apply, f.equivariant, g.equivariant]
  map_basepoint := by
    simp only [Function.comp_apply, f.map_basepoint, g.map_basepoint]

end HomSpaceHom

instance instCategoryHomSpaceObj :
    CategoryTheory.Category.{max u v, max (u + 1) (v + 1)} HomSpaceObj.{u, v} where
  Hom H₁ H₂ := HomSpaceHom H₁ H₂
  id H := HomSpaceHom.id H
  comp f g := HomSpaceHom.comp f g
  id_comp _ := by apply HomSpaceHom.ext <;> rfl
  comp_id _ := by apply HomSpaceHom.ext <;> rfl
  assoc _ _ _ := by apply HomSpaceHom.ext <;> rfl

/-- Model-scoped Para-Kähler + Lie–KKS + dissipative metric input object.
Carries an explicit linear embedding `solderMap : Obs →ₗ[ℝ] paraCarrier` (defaulting to
`LinearMap.id` when `paraCarrier = Obs`, and `solder` for `gibbsFlowParaKahler`) together
with an explicit compatibility witness `h_compat : kksForm μ = paraBerryTwoForm ∘ solderMap`. -/
structure ParaKahlerLieKKSObj where
  Obs : Type u
  [lieRingObs : LieRing Obs]
  [lieAlgObs : LieAlgebra ℝ Obs]
  paraCarrier : Type u
  [addCommGroupPara : AddCommGroup paraCarrier]
  [modulePara : Module ℝ paraCarrier]
  solderMap : Obs →ₗ[ℝ] paraCarrier
  μ : Module.Dual ℝ Obs
  paraDatum : ParaKahlerDatum ℝ paraCarrier
  H : Obs
  S : Obs
  dissMetric : Obs → Obs → ℝ
  metric_symm : ∀ f g, dissMetric f g = dissMetric g f
  metric_H_casimir : ∀ f, dissMetric H f = 0
  poisson_S_casimir : ∀ f, SouriauKKS.kksForm μ S f = 0
  metric_nonneg : ∀ f, 0 ≤ dissMetric f f
  h_compat : ∀ X Y : Obs,
    SouriauKKS.kksForm μ X Y = paraDatum.paraBerryTwoForm (solderMap X) (solderMap Y)

attribute [instance] ParaKahlerLieKKSObj.lieRingObs ParaKahlerLieKKSObj.lieAlgObs
  ParaKahlerLieKKSObj.addCommGroupPara ParaKahlerLieKKSObj.modulePara

/-- Morphism of `ParaKahlerLieKKSObj` intertwining Lie bracket, dual `μ`, Para-Kähler
data along `solderMap`, Hamiltonian/entropy Casimirs, and dissipative metric. -/
structure ParaKahlerLieKKSHom (P₁ P₂ : ParaKahlerLieKKSObj.{u}) where
  toLieHom : P₁.Obs →ₗ⁅ℝ⁆ P₂.Obs
  paraMap : P₁.paraCarrier →ₗ[ℝ] P₂.paraCarrier
  solder_comm : ∀ X : P₁.Obs, paraMap (P₁.solderMap X) = P₂.solderMap (toLieHom X)
  map_K : ∀ u : P₁.paraCarrier,
    paraMap (P₁.paraDatum.para.K u) = P₂.paraDatum.para.K (paraMap u)
  map_paraMetric : ∀ u v : P₁.paraCarrier,
    P₂.paraDatum.metric (paraMap u) (paraMap v) = P₁.paraDatum.metric u v
  map_μ : ∀ X : P₁.Obs, P₂.μ (toLieHom X) = P₁.μ X
  map_H : toLieHom P₁.H = P₂.H
  map_S : toLieHom P₁.S = P₂.S
  map_dissMetric : ∀ X Y : P₁.Obs,
    P₂.dissMetric (toLieHom X) (toLieHom Y) = P₁.dissMetric X Y

instance {P : ParaKahlerLieKKSObj.{u}} : Inhabited (ParaKahlerLieKKSHom P P) where
  default :=
    { toLieHom := LieHom.id
      paraMap := LinearMap.id
      solder_comm := fun _ => rfl
      map_K := fun _ => rfl
      map_paraMetric := fun _ _ => rfl
      map_μ := fun _ => rfl
      map_H := rfl
      map_S := rfl
      map_dissMetric := fun _ _ => rfl }

namespace ParaKahlerLieKKSHom

@[ext]
theorem ext {P₁ P₂ : ParaKahlerLieKKSObj.{u}} {f g : ParaKahlerLieKKSHom P₁ P₂}
    (hl : f.toLieHom = g.toLieHom) (hp : f.paraMap = g.paraMap) : f = g := by
  cases f
  cases g
  simp only at hl hp
  subst hl hp
  rfl

/-- A morphism preserving the para-complex operator and metric transports the
para-Berry two-form on the carrier. This is the concrete form-preservation
condition used by the Souriau/KKS compatibility square below. -/
theorem map_paraBerryTwoForm {P₁ P₂ : ParaKahlerLieKKSObj.{u}}
    (f : ParaKahlerLieKKSHom P₁ P₂) (u v : P₁.paraCarrier) :
    P₂.paraDatum.paraBerryTwoForm (f.paraMap u) (f.paraMap v) =
      P₁.paraDatum.paraBerryTwoForm u v := by
  unfold ParaKahlerDatum.paraBerryTwoForm
  rw [← f.map_K u, f.map_paraMetric]

def id (P : ParaKahlerLieKKSObj.{u}) : ParaKahlerLieKKSHom P P where
  toLieHom := LieHom.id
  paraMap := LinearMap.id
  solder_comm _ := rfl
  map_K _ := rfl
  map_paraMetric _ _ := rfl
  map_μ _ := rfl
  map_H := rfl
  map_S := rfl
  map_dissMetric _ _ := rfl

def comp {P₁ P₂ P₃ : ParaKahlerLieKKSObj.{u}}
    (f : ParaKahlerLieKKSHom P₁ P₂) (g : ParaKahlerLieKKSHom P₂ P₃) :
    ParaKahlerLieKKSHom P₁ P₃ where
  toLieHom := g.toLieHom.comp f.toLieHom
  paraMap := g.paraMap.comp f.paraMap
  solder_comm X := by
    simp only [LinearMap.comp_apply, LieHom.comp_apply, f.solder_comm, g.solder_comm]
  map_K u := by
    simp only [LinearMap.comp_apply, f.map_K, g.map_K]
  map_paraMetric u v := by
    simp only [LinearMap.comp_apply, g.map_paraMetric, f.map_paraMetric]
  map_μ X := by
    simp only [LieHom.comp_apply, g.map_μ, f.map_μ]
  map_H := by
    simp only [LieHom.comp_apply, f.map_H, g.map_H]
  map_S := by
    simp only [LieHom.comp_apply, f.map_S, g.map_S]
  map_dissMetric X Y := by
    simp only [LieHom.comp_apply, g.map_dissMetric, f.map_dissMetric]

end ParaKahlerLieKKSHom

instance instCategoryParaKahlerLieKKSObj :
    CategoryTheory.Category.{u, u + 1} ParaKahlerLieKKSObj.{u} where
  Hom P₁ P₂ := ParaKahlerLieKKSHom P₁ P₂
  id P := ParaKahlerLieKKSHom.id P
  comp f g := ParaKahlerLieKKSHom.comp f g
  id_comp _ := by apply ParaKahlerLieKKSHom.ext <;> ext <;> rfl
  comp_id _ := by apply ParaKahlerLieKKSHom.ext <;> ext <;> rfl
  assoc _ _ _ := by apply ParaKahlerLieKKSHom.ext <;> ext <;> rfl

/-- Model-scoped compatible KKS + Metriplectic + Para-Kähler object (`MetriplecticObj`).
Unlike bare `MetriplecticStructure`, this explicitly carries `[LieRing Obs]` and
`[LieAlgebra ℝ Obs]`, `poisson_eq_kks`, and `h_compat`. -/
structure CompatibleKKSObj where
  Obs : Type u
  [lieRingObs : LieRing Obs]
  [lieAlgObs : LieAlgebra ℝ Obs]
  paraCarrier : Type u
  [addCommGroupPara : AddCommGroup paraCarrier]
  [modulePara : Module ℝ paraCarrier]
  solderMap : Obs →ₗ[ℝ] paraCarrier
  μ : Module.Dual ℝ Obs
  paraDatum : ParaKahlerDatum ℝ paraCarrier
  metriplectic : InfoGeometry.Geometry.MetriplecticStructure Obs ℝ
  poisson_eq_kks : metriplectic.poisson = SouriauKKS.kksForm μ
  h_compat : ∀ X Y : Obs,
    SouriauKKS.kksForm μ X Y = paraDatum.paraBerryTwoForm (solderMap X) (solderMap Y)

attribute [instance] CompatibleKKSObj.lieRingObs CompatibleKKSObj.lieAlgObs
  CompatibleKKSObj.addCommGroupPara CompatibleKKSObj.modulePara

/-- Direct unsoldered constructor for `CompatibleKKSObj` when `paraDatum` lives directly on `Obs`. -/
def CompatibleKKSObj.ofDirect
    (Obs : Type u) [LieRing Obs] [LieAlgebra ℝ Obs]
    (μ : Module.Dual ℝ Obs) (paraDatum : ParaKahlerDatum ℝ Obs)
    (metriplectic : InfoGeometry.Geometry.MetriplecticStructure Obs ℝ)
    (poisson_eq_kks : metriplectic.poisson = SouriauKKS.kksForm μ)
    (h_compat : ∀ X Y : Obs, SouriauKKS.kksForm μ X Y = paraDatum.paraBerryTwoForm X Y) :
    CompatibleKKSObj.{u} where
  Obs := Obs
  paraCarrier := Obs
  solderMap := LinearMap.id
  μ := μ
  paraDatum := paraDatum
  metriplectic := metriplectic
  poisson_eq_kks := poisson_eq_kks
  h_compat := h_compat

/-- Morphism of `CompatibleKKSObj`: Lie algebra homomorphism intertwining `μ`, `paraDatum`,
Hamiltonian `H`, entropy `S`, and dissipative metric. -/
structure CompatibleKKSHom (C₁ C₂ : CompatibleKKSObj.{u}) where
  toLieHom : C₁.Obs →ₗ⁅ℝ⁆ C₂.Obs
  paraMap : C₁.paraCarrier →ₗ[ℝ] C₂.paraCarrier
  solder_comm : ∀ X : C₁.Obs, paraMap (C₁.solderMap X) = C₂.solderMap (toLieHom X)
  map_K : ∀ u : C₁.paraCarrier,
    paraMap (C₁.paraDatum.para.K u) = C₂.paraDatum.para.K (paraMap u)
  map_paraMetric : ∀ u v : C₁.paraCarrier,
    C₂.paraDatum.metric (paraMap u) (paraMap v) = C₁.paraDatum.metric u v
  map_μ : ∀ X : C₁.Obs, C₂.μ (toLieHom X) = C₁.μ X
  map_H : toLieHom C₁.metriplectic.H = C₂.metriplectic.H
  map_S : toLieHom C₁.metriplectic.S = C₂.metriplectic.S
  map_metric : ∀ X Y : C₁.Obs,
    C₂.metriplectic.metric (toLieHom X) (toLieHom Y) = C₁.metriplectic.metric X Y

instance {C : CompatibleKKSObj.{u}} : Inhabited (CompatibleKKSHom C C) where
  default :=
    { toLieHom := LieHom.id
      paraMap := LinearMap.id
      solder_comm := fun _ => rfl
      map_K := fun _ => rfl
      map_paraMetric := fun _ _ => rfl
      map_μ := fun _ => rfl
      map_H := rfl
      map_S := rfl
      map_metric := fun _ _ => rfl }

namespace CompatibleKKSHom

@[ext]
theorem ext {C₁ C₂ : CompatibleKKSObj.{u}} {f g : CompatibleKKSHom C₁ C₂}
    (hl : f.toLieHom = g.toLieHom) (hp : f.paraMap = g.paraMap) : f = g := by
  cases f
  cases g
  simp only at hl hp
  subst hl hp
  rfl

theorem map_poisson {C₁ C₂ : CompatibleKKSObj.{u}} (f : CompatibleKKSHom C₁ C₂)
    (X Y : C₁.Obs) :
    C₂.metriplectic.poisson (f.toLieHom X) (f.toLieHom Y) = C₁.metriplectic.poisson X Y := by
  rw [C₁.poisson_eq_kks, C₂.poisson_eq_kks]
  change C₂.μ ⁅f.toLieHom X, f.toLieHom Y⁆ = C₁.μ ⁅X, Y⁆
  rw [← f.toLieHom.map_lie, f.map_μ]

def id (C : CompatibleKKSObj.{u}) : CompatibleKKSHom C C where
  toLieHom := LieHom.id
  paraMap := LinearMap.id
  solder_comm _ := rfl
  map_K _ := rfl
  map_paraMetric _ _ := rfl
  map_μ _ := rfl
  map_H := rfl
  map_S := rfl
  map_metric _ _ := rfl

def comp {C₁ C₂ C₃ : CompatibleKKSObj.{u}}
    (f : CompatibleKKSHom C₁ C₂) (g : CompatibleKKSHom C₂ C₃) :
    CompatibleKKSHom C₁ C₃ where
  toLieHom := g.toLieHom.comp f.toLieHom
  paraMap := g.paraMap.comp f.paraMap
  solder_comm X := by
    simp only [LinearMap.comp_apply, LieHom.comp_apply, f.solder_comm, g.solder_comm]
  map_K u := by
    simp only [LinearMap.comp_apply, f.map_K, g.map_K]
  map_paraMetric u v := by
    simp only [LinearMap.comp_apply, g.map_paraMetric, f.map_paraMetric]
  map_μ X := by
    simp only [LieHom.comp_apply, g.map_μ, f.map_μ]
  map_H := by
    simp only [LieHom.comp_apply, f.map_H, g.map_H]
  map_S := by
    simp only [LieHom.comp_apply, f.map_S, g.map_S]
  map_metric X Y := by
    simp only [LieHom.comp_apply, g.map_metric, f.map_metric]

end CompatibleKKSHom

instance instCategoryCompatibleKKSObj :
    CategoryTheory.Category.{u, u + 1} CompatibleKKSObj.{u} where
  Hom C₁ C₂ := CompatibleKKSHom C₁ C₂
  id C := CompatibleKKSHom.id C
  comp f g := CompatibleKKSHom.comp f g
  id_comp _ := by apply CompatibleKKSHom.ext <;> ext <;> rfl
  comp_id _ := by apply CompatibleKKSHom.ext <;> ext <;> rfl
  assoc _ _ _ := by apply CompatibleKKSHom.ext <;> ext <;> rfl

/-- Object of the category of `R`-Lie modules equipped with an invariant bilinear pairing. -/
structure LieModuleObj (R : Type uR) [CommRing R] where
  g : Type u
  [lieRingG : LieRing g]
  [lieAlgG : LieAlgebra R g]
  M : Type u
  [addCommGroupM : AddCommGroup M]
  [moduleM : Module R M]
  [lieRingMod : LieRingModule g M]
  [lieMod : LieModule R g M]
  pairing : g →ₗ[R] M →ₗ[R] R

attribute [instance] LieModuleObj.lieRingG LieModuleObj.lieAlgG
  LieModuleObj.addCommGroupM LieModuleObj.moduleM
  LieModuleObj.lieRingMod LieModuleObj.lieMod

/-- Morphism of Lie modules with pairing compatibility. -/
structure LieModuleHom {R : Type uR} [CommRing R] (L₁ L₂ : LieModuleObj.{uR, u} R) where
  lieHom : L₁.g →ₗ⁅R⁆ L₂.g
  modMap : L₁.M →ₗ[R] L₂.M
  equivariant : ∀ (x : L₁.g) (m : L₁.M), modMap ⁅x, m⁆ = ⁅lieHom x, modMap m⁆
  map_pairing : ∀ (x : L₁.g) (m : L₁.M), L₂.pairing (lieHom x) (modMap m) = L₁.pairing x m

instance {R : Type uR} [CommRing R] {L : LieModuleObj.{uR, u} R} :
    Inhabited (LieModuleHom L L) where
  default :=
    { lieHom := LieHom.id
      modMap := LinearMap.id
      equivariant := fun _ _ => rfl
      map_pairing := fun _ _ => rfl }

namespace LieModuleHom

variable {R : Type uR} [CommRing R]

@[ext]
theorem ext {L₁ L₂ : LieModuleObj.{uR, u} R} {f g : LieModuleHom L₁ L₂}
    (hl : f.lieHom = g.lieHom) (hm : f.modMap = g.modMap) : f = g := by
  cases f
  cases g
  simp only at hl hm
  subst hl hm
  rfl

def id (L : LieModuleObj.{uR, u} R) : LieModuleHom L L where
  lieHom := LieHom.id
  modMap := LinearMap.id
  equivariant _ _ := rfl
  map_pairing _ _ := rfl

def comp {L₁ L₂ L₃ : LieModuleObj.{uR, u} R}
    (f : LieModuleHom L₁ L₂) (g : LieModuleHom L₂ L₃) : LieModuleHom L₁ L₃ where
  lieHom := g.lieHom.comp f.lieHom
  modMap := g.modMap.comp f.modMap
  equivariant x m := by
    simp only [LinearMap.comp_apply, LieHom.comp_apply, f.equivariant, g.equivariant]
  map_pairing x m := by
    simp only [LinearMap.comp_apply, LieHom.comp_apply, g.map_pairing, f.map_pairing]

end LieModuleHom

instance instCategoryLieModuleObj (R : Type uR) [CommRing R] :
    CategoryTheory.Category.{u, max uR (u + 1)} (LieModuleObj.{uR, u} R) where
  Hom L₁ L₂ := LieModuleHom L₁ L₂
  id L := LieModuleHom.id L
  comp f g := LieModuleHom.comp f g
  id_comp _ := by apply LieModuleHom.ext <;> ext <;> rfl
  comp_id _ := by apply LieModuleHom.ext <;> ext <;> rfl
  assoc _ _ _ := by apply LieModuleHom.ext <;> ext <;> rfl

end StructureGraph

-- ============================================================================
-- Section 2: Typed Five-Graded Morphism Edges
-- ============================================================================

section RelationGraph

/-- An edge in a category's graph is an actual categorical morphism. -/
structure MorphismEdge (C : Type u) [Category C] where
  source : C
  target : C
  map : source ⟶ target

abbrev FiveGradedMorphismEdge := MorphismEdge (Graded5Cat ℂ)

/-- The inclusion of the Weyl super-Poincaré subalgebra into `sl41Obj`, using
the owner morphism that preserves all Peirce grades and the graded bracket. -/
def superPoincareSl41Edge : FiveGradedMorphismEdge where
  source := InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.superPoincareObj
  target := InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.sl41Obj
  map := InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.superPoincareToSl41

/-- The `osp(1|4)` inclusion into the same `sl41Obj` carrier. -/
def osp14Sl41Edge : FiveGradedMorphismEdge where
  source := InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.osp14Obj
  target := InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.sl41Obj
  map := InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.osp14ToSl41

/-- These are the currently registered, witnessed inclusion edges in this
five-graded slice. Other transformations (real-form changes, contractions,
Clifford doubling, limits, and core projections) require their own typed maps
and are deliberately absent from this list. -/
def canonicalFiveGradedEdges : List FiveGradedMorphismEdge :=
  [superPoincareSl41Edge, osp14Sl41Edge]

theorem superPoincareSl41Edge_injective :
    Function.Injective superPoincareSl41Edge.map.toNonUnitalAlgHom := by
  exact InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.superPoincareToSl41_injective

theorem osp14Sl41Edge_injective :
    Function.Injective osp14Sl41Edge.map.toNonUnitalAlgHom := by
  exact InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.osp14ToSl41_injective

end RelationGraph

-- ============================================================================
-- Section 3: Checked Functors & Non-Unital Boundary
-- ============================================================================

section CheckedFunctors

/-- **Erlangen Functor**: maps every symmetric pair `(G, θ, K)` to the pointed homogeneous
quotient space `(G, G ⧸ K, eK)` and equivariant maps to `QuotientGroup.map`. -/
def erlangenFunctor : SymPairObj.{u} ⥤ HomSpaceObj.{u, u} where
  obj S :=
    { G := S.G
      X := S.G ⧸ S.pair.K
      isHomogeneous := InfoGeometry.Core.quotient_isHomogeneousSpace S.pair.K
      basepoint := InfoGeometry.Core.quotientBasepoint S.pair.K }
  map {S₁ S₂} f :=
    { groupHom := f.toMonoidHom
      spaceMap := fun x => Quotient.liftOn' x
        (fun a : S₁.G => (QuotientGroup.mk (f.toMonoidHom a) : S₂.G ⧸ S₂.pair.K))
        (fun a b hab => by
          have hab' : a⁻¹ * b ∈ S₁.pair.K := (QuotientGroup.leftRel_apply).mp hab
          exact QuotientGroup.eq.mpr (by simpa [map_mul, map_inv] using f.map_K hab'))
      equivariant := fun g x => by
        refine Quotient.inductionOn' x ?_
        intro a
        change (QuotientGroup.mk (f.toMonoidHom (g * a)) : S₂.G ⧸ S₂.pair.K) =
          f.toMonoidHom g • (QuotientGroup.mk (f.toMonoidHom a) : S₂.G ⧸ S₂.pair.K)
        rw [map_mul, InfoGeometry.Core.smul_mk]
      map_basepoint := by
        change (QuotientGroup.mk (f.toMonoidHom 1) : S₂.G ⧸ S₂.pair.K) = QuotientGroup.mk 1
        rw [map_one] }
  map_id S := by
    apply HomSpaceHom.ext
    · rfl
    · funext x
      refine Quotient.inductionOn' x ?_
      intro a
      rfl
  map_comp {S₁ S₂ S₃} f g := by
    apply HomSpaceHom.ext
    · rfl
    · funext x
      refine Quotient.inductionOn' x ?_
      intro a
      rfl

/-- **Model-Scoped KKS Functor**: maps `ParaKahlerLieKKSObj` (with explicit
`h_compat : kksForm μ = paraBerryTwoForm ∘ solderMap`) to `CompatibleKKSObj` (`MetriplecticObj`). -/
def kksFunctor : ParaKahlerLieKKSObj.{u} ⥤ CompatibleKKSObj.{u} where
  obj P :=
    { Obs := P.Obs
      paraCarrier := P.paraCarrier
      solderMap := P.solderMap
      μ := P.μ
      paraDatum := P.paraDatum
      metriplectic :=
        { H := P.H
          S := P.S
          poisson := SouriauKKS.kksForm P.μ
          metric := P.dissMetric
          poisson_skew := SouriauKKS.kksForm_skew P.μ
          poisson_self := fun f => by
            unfold SouriauKKS.kksForm
            rw [lie_self, P.μ.map_zero]
          metric_symm := P.metric_symm
          metric_H_casimir := P.metric_H_casimir
          poisson_S_casimir := P.poisson_S_casimir
          metric_nonneg := P.metric_nonneg }
      poisson_eq_kks := rfl
      h_compat := P.h_compat }
  map {P₁ P₂} f :=
    { toLieHom := f.toLieHom
      paraMap := f.paraMap
      solder_comm := f.solder_comm
      map_K := f.map_K
      map_paraMetric := f.map_paraMetric
      map_μ := f.map_μ
      map_H := f.map_H
      map_S := f.map_S
      map_metric := f.map_dissMetric }
  map_id _ := by apply CompatibleKKSHom.ext <;> ext <;> rfl
  map_comp _ _ := by apply CompatibleKKSHom.ext <;> ext <;> rfl

/-- Concrete `ParaKahlerLieKKSObj` instantiation on `gibbsFlowParaKahler` from
`SouriauPotentialMetricKKSFlowCompatibility`, satisfying `h_compat` via `gibbsFlow_kks_pullback`. -/
def gibbsParaKahlerLieKKS {n α : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype α]
    (K J : Matrix n n ℝ) (hJ : star J = -J) (L : α → Matrix n n ℝ)
    (H : observables J) (hK : IsSelfAdjoint K) (hJK : Commute J K)
    (hLH : ∀ i, Commute (L i) (H : Matrix n n ℝ)) : ParaKahlerLieKKSObj.{0} :=
  letI : LieRing (observables J) := observableLieRing J hJ
  letI : LieAlgebra ℝ (observables J) := observableLieAlgebra J hJ
  { Obs := observables J
    paraCarrier := observables J × observables J
    solderMap := solder
    μ := gibbsObservableState K J
    paraDatum := gibbsFlowParaKahler K J hJ L
    H := H
    S := surprisalObservable K J hK hJK
    dissMetric := gibbsOnsagerForm K J L
    metric_symm := gibbsOnsagerForm_symm K J L hK
    metric_H_casimir := fun A =>
      (gibbsSouriauMetriplectic K J hJ L H hK hJK hLH).metric_H_casimir A
    poisson_S_casimir := fun A =>
      (gibbsSouriauMetriplectic K J hJ L H hK hJK hLH).poisson_S_casimir A
    metric_nonneg := gibbsOnsagerForm_nonneg K J L hK
    h_compat := fun X Y => (gibbsFlow_kks_pullback K J hJ L hK X Y).symm }

/-- `kksFunctor.obj (gibbsParaKahlerLieKKS ...)` recovers the exact `gibbsSouriauMetriplectic`
structure and Para-QGT compatibility. -/
theorem gibbsFlowParaKahler_compatibleKKS_spec
    {n α : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype α]
    (K J : Matrix n n ℝ) (hJ : star J = -J) (L : α → Matrix n n ℝ)
    (H : observables J) (hK : IsSelfAdjoint K) (hJK : Commute J K)
    (hLH : ∀ i, Commute (L i) (H : Matrix n n ℝ)) (A B : observables J) :
    let C := kksFunctor.obj (gibbsParaKahlerLieKKS K J hJ L H hK hJK hLH)
    C.metriplectic.poisson A B = gibbsSouriauForm K J hJ A B ∧
    C.metriplectic.metric A B = gibbsOnsagerForm K J L A B ∧
    SouriauKKS.kksForm C.μ A B = C.paraDatum.paraBerryTwoForm (C.solderMap A) (C.solderMap B) :=
  ⟨rfl, rfl, (gibbsFlow_kks_pullback K J hJ L hK A B).symm⟩

/-- Bilinear KKS pairing `X ↦ Y ↦ SouriauKKS.kksForm μ X Y` for any Lie algebra. -/
def kksBilinForm {g : Type u} [LieRing g] [LieAlgebra ℝ g]
    (μ : Module.Dual ℝ g) : g →ₗ[ℝ] g →ₗ[ℝ] ℝ where
  toFun X :=
    { toFun := fun Y => SouriauKKS.kksForm μ X Y
      map_add' := SouriauKKS.kksForm_add_right μ X
      map_smul' := fun r Y => by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact SouriauKKS.kksForm_smul_right μ r X Y }
  map_add' X₁ X₂ := by ext Y; exact SouriauKKS.kksForm_add_left μ X₁ X₂ Y
  map_smul' r X := by ext Y; simp [SouriauKKS.kksForm_smul_left]

/-- **Noether Functor**: extracts the Lie algebra `𝔤 = Obs`, its adjoint Lie module, and
the KKS/Noether pairing `SouriauKKS.kksForm μ` from any `CompatibleKKSObj`. -/
def noetherFunctor : CompatibleKKSObj.{u} ⥤ LieModuleObj.{0, u} ℝ where
  obj C :=
    { g := C.Obs
      M := C.Obs
      pairing := kksBilinForm C.μ }
  map {C₁ C₂} f :=
    { lieHom := f.toLieHom
      modMap := f.toLieHom.toLinearMap
      equivariant := fun x m => by
        change f.toLieHom ⁅x, m⁆ = ⁅f.toLieHom x, f.toLieHom m⁆
        exact f.toLieHom.map_lie x m
      map_pairing := fun x m => by
        change C₂.μ ⁅f.toLieHom x, f.toLieHom m⁆ = C₁.μ ⁅x, m⁆
        rw [← f.toLieHom.map_lie, f.map_μ] }
  map_id _ := by apply LieModuleHom.ext <;> ext <;> rfl
  map_comp _ _ := by apply LieModuleHom.ext <;> ext <;> rfl

/-- Coadjoint action `(ad* X μ)(Y) := - μ ⁅X, Y⁆` on `Module.Dual R g`. -/
def coadjointAction {R : Type uR} {g : Type u} [CommRing R] [LieRing g] [LieAlgebra R g]
    (X : g) (μ : Module.Dual R g) : Module.Dual R g where
  toFun Y := -μ ⁅X, Y⁆
  map_add' Y₁ Y₂ := by rw [lie_add, μ.map_add, neg_add]
  map_smul' r Y := by
    rw [lie_smul, μ.map_smul, smul_eq_mul, smul_eq_mul, mul_neg]
    simp only [RingHom.id_apply]

theorem coadjoint_stabilizer_iff_kks_zero
    {R : Type uR} {g : Type u} [CommRing R] [LieRing g] [LieAlgebra R g]
    (X : g) (μ : Module.Dual R g) :
    coadjointAction X μ = 0 ↔ ∀ Y : g, SouriauKKS.kksForm μ X Y = 0 := by
  constructor
  · intro h Y
    have hY := congrArg (fun φ : Module.Dual R g => φ Y) h
    change -μ ⁅X, Y⁆ = 0 at hY
    exact neg_eq_zero.mp hY
  · intro h
    ext Y
    change -μ ⁅X, Y⁆ = 0
    rw [show μ ⁅X, Y⁆ = SouriauKKS.kksForm μ X Y from rfl, h Y, neg_zero]

/-- Naturality of stabilizer conservation along `noetherFunctor` and `kksFunctor`. -/
theorem noetherFunctor_stabilizer_conservation {C₁ C₂ : CompatibleKKSObj.{u}}
    (f : C₁ ⟶ C₂) {X : C₁.Obs} (hX : ∀ Y : C₁.Obs, SouriauKKS.kksForm C₁.μ X Y = 0)
    (Y : C₁.Obs) :
    (noetherFunctor.obj C₂).pairing ((noetherFunctor.map f).lieHom X)
      ((noetherFunctor.map f).modMap Y) = 0 := by
  change SouriauKKS.kksForm C₂.μ (f.toLieHom X) (f.toLieHom Y) = 0
  unfold SouriauKKS.kksForm
  rw [← f.toLieHom.map_lie, f.map_μ]
  exact hX Y

/-- Exact transport of the Souriau–Noether pairing through the KKS functor and
the para-Berry form. The four equalities expose the inputs separately: moment-map
preservation, source compatibility, form preservation by the morphism, and target
compatibility. In particular, `h_compat` is data on each object; this theorem does
not construct KKS geometry from a bare homogeneous space. -/
theorem noetherPairing_paraBerry_transport
    {P₁ P₂ : ParaKahlerLieKKSObj.{u}}
    (f : P₁ ⟶ P₂) (X Y : P₁.Obs) :
    ( (noetherFunctor.obj (kksFunctor.obj P₁)).pairing X Y =
        (noetherFunctor.obj (kksFunctor.obj P₂)).pairing (f.toLieHom X) (f.toLieHom Y)) ∧
    ( (noetherFunctor.obj (kksFunctor.obj P₁)).pairing X Y =
        P₁.paraDatum.paraBerryTwoForm (P₁.solderMap X) (P₁.solderMap Y)) ∧
    ( P₁.paraDatum.paraBerryTwoForm (P₁.solderMap X) (P₁.solderMap Y) =
        P₂.paraDatum.paraBerryTwoForm
          (P₂.solderMap (f.toLieHom X)) (P₂.solderMap (f.toLieHom Y))) ∧
    ( (noetherFunctor.obj (kksFunctor.obj P₂)).pairing (f.toLieHom X) (f.toLieHom Y) =
        P₂.paraDatum.paraBerryTwoForm
          (P₂.solderMap (f.toLieHom X)) (P₂.solderMap (f.toLieHom Y))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change P₁.μ ⁅X, Y⁆ = P₂.μ ⁅f.toLieHom X, f.toLieHom Y⁆
    rw [← f.toLieHom.map_lie, f.map_μ]
  · change SouriauKKS.kksForm P₁.μ X Y = _
    exact P₁.h_compat X Y
  · calc
      P₁.paraDatum.paraBerryTwoForm (P₁.solderMap X) (P₁.solderMap Y) =
          P₂.paraDatum.paraBerryTwoForm
            (f.paraMap (P₁.solderMap X)) (f.paraMap (P₁.solderMap Y)) :=
        (ParaKahlerLieKKSHom.map_paraBerryTwoForm f _ _).symm
      _ = P₂.paraDatum.paraBerryTwoForm
          (P₂.solderMap (f.toLieHom X)) (P₂.solderMap (f.toLieHom Y)) := by
        rw [f.solder_comm X, f.solder_comm Y]
  · change SouriauKKS.kksForm P₂.μ (f.toLieHom X) (f.toLieHom Y) = _
    exact P₂.h_compat (f.toLieHom X) (f.toLieHom Y)

/-- **Unital `AlgEquiv` vs. Non-Unital `FiveGradedHom` Boundary Theorem**:
1. Any unital algebra equivalence `e : A ≃ₐ[R] B` induces a unit-group isomorphism
   `Aˣ ≃* Bˣ` mapping `1 ↦ 1`;
2. By contrast, a non-unital `FiveGradedHom` preserves all 5 Peirce grades while
   failing in general to map `1 ↦ 1` (witnessed explicitly by `CoreSplitHom ⟨1⟩ ⟨2⟩`
   lifted to `glThreeSectorObj 1 1 1 ℝ ⟶ glThreeSectorObj 1 2 1 ℝ`). -/
theorem unitalFiveGraded_vs_nonUnital_caveat :
    (∀ {R A B : Type u} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
      (e : A ≃ₐ[R] B), ∃ φ : Aˣ ≃* Bˣ, ∀ g : Aˣ, ((φ g : Bˣ) : B) = e (g : A)) ∧
    (∃ f : glThreeSectorObj 1 1 1 ℝ true ⟶ glThreeSectorObj 1 2 1 ℝ true,
      f.toNonUnitalAlgHom (1 : GLThreeSector 1 1 1 ℝ) ≠ (1 : GLThreeSector 1 2 1 ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro R A B _ _ _ _ _ e
    exact ⟨unitEquivOfRingEquiv e.toRingEquiv, fun g => rfl⟩
  · let uMat : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let vMat : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    have hsplit : vMat * uMat = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [uMat, vMat, Matrix.mul_apply, Fin.sum_univ_two]
    let coreHom : CoreSplitHom (⟨1⟩ : CoreSplitCat ℝ) (⟨2⟩ : CoreSplitCat ℝ) :=
      { u := uMat, v := vMat, split := hsplit }
    let f := complementLiftHom 1 1 true coreHom
    refine ⟨f, ?_⟩
    intro heq
    have hEntry := congrFun (congrFun heq (Sum.inr (Sum.inl 1))) (Sum.inr (Sum.inl 1))
    simp [f, complementLiftHom, complementLiftAlgHom, liftU, liftV, coreHom, uMat, vMat,
      Matrix.mul_apply, Fintype.sum_sum_type] at hEntry

end CheckedFunctors

-- ============================================================================
-- Section 4: Frame-Orbit Transport Theorem (Reusing `TripotentFrameOrbitTransport`)
-- ============================================================================

section FrameOrbitTransport

attribute [local instance] InfoGeometry.SuperGrassmannian.TripotentFrameHomogeneousOrbit.conjugationAction

/-- **Bundled Unital `AlgEquiv` Frame-Orbit Transport Theorem**:
Given a unital `R`-algebra equivalence `e : A ≃ₐ[R] B` transporting `F₁ : TripotentFrame A`
to `F₂ : TripotentFrame B` (`MapsFrame e.toRingEquiv F₁ F₂`), directly lifts via
`TripotentFrameOrbitTransport` to:
1. a unit-group isomorphism `φ : Aˣ ≃* Bˣ`,
2. exact stabilizer correspondence `g ∈ Stab(F₁) ↔ φ g ∈ Stab(F₂)`,
3. equivariant homogeneous-quotient equivalence `(Aˣ ⧸ Stab(F₁)) ≃ (Bˣ ⧸ Stab(F₂))`, and
4. exact preservation of `P0` and all five Peirce grade projections `gradeP2/P1/0/M1/M2`. -/
theorem algEquiv_frame_orbit_transport
    {R : Type uR} [CommRing R] {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    (e : A ≃ₐ[R] B) (F₁ : TripotentFrame A) (F₂ : TripotentFrame B)
    (he : MapsFrame e.toRingEquiv F₁ F₂) :
    ∃ (φ : Aˣ ≃* Bˣ)
      (q : (Aˣ ⧸ MulAction.stabilizer Aˣ F₁) ≃ (Bˣ ⧸ MulAction.stabilizer Bˣ F₂)),
      (∀ g : Aˣ, g ∈ MulAction.stabilizer Aˣ F₁ ↔ φ g ∈ MulAction.stabilizer Bˣ F₂) ∧
      (∀ g : Aˣ, ∀ x : Aˣ ⧸ MulAction.stabilizer Aˣ F₁, q (g • x) = (φ g) • q x) ∧
      (e F₁.P0 = F₂.P0) ∧
      (∀ X : A,
        e (F₁.gradeP2 X) = F₂.gradeP2 (e X) ∧
        e (F₁.gradeP1 X) = F₂.gradeP1 (e X) ∧
        e (F₁.grade0 X) = F₂.grade0 (e X) ∧
        e (F₁.gradeM1 X) = F₂.gradeM1 (e X) ∧
        e (F₁.gradeM2 X) = F₂.gradeM2 (e X)) := by
  refine ⟨unitEquivOfRingEquiv e.toRingEquiv,
    orbitQuotientEquiv e.toRingEquiv F₁ F₂ he, ?_, ?_, ?_, ?_⟩
  · exact stabilizer_iff_map_stabilizer e.toRingEquiv F₁ F₂ he
  · exact orbitQuotientEquiv_smul e.toRingEquiv F₁ F₂ he
  · exact map_P0 e.toRingEquiv F₁ F₂ he
  · intro X
    exact ⟨map_gradeP2 e.toRingEquiv F₁ F₂ he X,
      map_gradeP1 e.toRingEquiv F₁ F₂ he X,
      map_grade0 e.toRingEquiv F₁ F₂ he X,
      map_gradeM1 e.toRingEquiv F₁ F₂ he X,
      map_gradeM2 e.toRingEquiv F₁ F₂ he X⟩

end FrameOrbitTransport

-- ============================================================================
-- Section 5: Drazin Closure & Inönü–Wigner Contraction Invariance
-- ============================================================================

section DrazinAndContractionClosure

section UnitConjAndRadical

variable {A : Type*} [Ring A]

local instance unitConjAction : MulAction Aˣ A :=
  InfoGeometry.Canonical.IdempotentOrbitContracts.unitConjugation

private lemma unit_comm_inv_of_comm {P : A} (u : Aˣ)
    (hu : (u : A) * P = P * (u : A)) :
    P * (↑(u⁻¹) : A) = (↑(u⁻¹) : A) * P := by
  calc
    P * (↑(u⁻¹) : A) = ((↑(u⁻¹) : A) * (u : A)) * P * (↑(u⁻¹) : A) := by
          simp
    _ = (↑(u⁻¹) : A) * ((u : A) * P) * (↑(u⁻¹) : A) := by noncomm_ring
    _ = (↑(u⁻¹) : A) * (P * (u : A)) * (↑(u⁻¹) : A) := by rw [hu]
    _ = (↑(u⁻¹) : A) * P * ((u : A) * (↑(u⁻¹) : A)) := by noncomm_ring
    _ = (↑(u⁻¹) : A) * P := by simp

/-- **Unit-Conjugation Invariance of Drazin Core Projection**:
For any unit `u : Aˣ` commuting with `P_core = IsDrazinInverse.projection M MD`,
inner conjugation commutes with `coreD M MD`. -/
theorem coreD_unit_conj_invariant {M MD : A}
    (u : Aˣ)
    (hu : (u : A) * IsDrazinInverse.projection M MD =
      IsDrazinInverse.projection M MD * (u : A))
    (X : A) :
    (u : A) * coreD M MD X * (↑(u⁻¹) : A) =
      coreD M MD ((u : A) * X * (↑(u⁻¹) : A)) := by
  have huinv := unit_comm_inv_of_comm u hu
  unfold coreD
  calc
    (u : A) * (IsDrazinInverse.projection M MD * X * IsDrazinInverse.projection M MD) *
        (↑(u⁻¹) : A)
      = ((u : A) * IsDrazinInverse.projection M MD) * X *
          (IsDrazinInverse.projection M MD * (↑(u⁻¹) : A)) := by noncomm_ring
    _ = (IsDrazinInverse.projection M MD * (u : A)) * X *
          ((↑(u⁻¹) : A) * IsDrazinInverse.projection M MD) := by rw [hu, huinv]
    _ = IsDrazinInverse.projection M MD * ((u : A) * X * (↑(u⁻¹) : A)) *
          IsDrazinInverse.projection M MD := by noncomm_ring

/-- Inner unit conjugation preserves `CoreAlgebra` membership when `u` commutes with `P_core`. -/
def conjCoreElem [Algebra ℝ A] {M MD : A} {k : ℕ} (hD : IsDrazinInverse M MD k) (u : Aˣ)
    (huP : (u : A) * IsDrazinInverse.projection M MD =
      IsDrazinInverse.projection M MD * (u : A))
    (x : CoreAlgebra (IsDrazinInverse.projection M MD)
      (IsDrazinInverse.projection_is_idempotent hD)) :
    CoreAlgebra (IsDrazinInverse.projection M MD)
      (IsDrazinInverse.projection_is_idempotent hD) where
  val := (u : A) * x.val * (↑(u⁻¹) : A)
  mem := by
    change coreD M MD ((u : A) * x.val * (↑(u⁻¹) : A)) = (u : A) * x.val * (↑(u⁻¹) : A)
    rw [← coreD_unit_conj_invariant u huP x.val]
    have hx : coreD M MD x.val = x.val := x.mem
    rw [hx]

/-- Unit conjugation commutes with the core-lifted Cartan involution `coreUnifiedCartan.theta`
whenever `u` commutes with both `P_core` and `U.I₀`. -/
theorem coreD_unit_conj_cartan_invariant [Algebra ℝ A] {M MD : A} {k : ℕ}
    (hD : IsDrazinInverse M MD k) (U : UnifiedCartanStructure A)
    (hPI : IsDrazinInverse.projection M MD * U.I₀ = U.I₀ * IsDrazinInverse.projection M MD)
    (u : Aˣ)
    (huP : (u : A) * IsDrazinInverse.projection M MD =
      IsDrazinInverse.projection M MD * (u : A))
    (huI : (u : A) * U.I₀ = U.I₀ * (u : A))
    (x : CoreAlgebra (IsDrazinInverse.projection M MD)
      (IsDrazinInverse.projection_is_idempotent hD)) :
    ((coreUnifiedCartan hD U hPI).theta (conjCoreElem hD u huP x)).val =
      (u : A) * ((coreUnifiedCartan hD U hPI).theta x).val * (↑(u⁻¹) : A) := by
  rw [coreUnifiedCartan_theta_eq hD U hPI (conjCoreElem hD u huP x),
    coreUnifiedCartan_theta_eq hD U hPI x]
  have huIinv := unit_comm_inv_of_comm u huI
  unfold conjCoreElem UnifiedCartanStructure.theta
  dsimp only
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  congr 1
  calc
    U.I₀ * ((u : A) * x.val * (↑(u⁻¹) : A)) * U.I₀
      = (U.I₀ * (u : A)) * x.val * ((↑(u⁻¹) : A) * U.I₀) := by noncomm_ring
    _ = ((u : A) * U.I₀) * x.val * (U.I₀ * (↑(u⁻¹) : A)) := by rw [← huI, ← huIinv]
    _ = (u : A) * (U.I₀ * x.val * U.I₀) * (↑(u⁻¹) : A) := by noncomm_ring

lemma drazin_radical_pow_eq {M MD : A} {k : ℕ} (hD : IsDrazinInverse M MD k) :
    ∀ j : ℕ, 1 ≤ j →
      (IsDrazinInverse.complementaryProjection M MD * M *
        IsDrazinInverse.complementaryProjection M MD) ^ j =
      M ^ j * IsDrazinInverse.complementaryProjection M MD := by
  have hQidem := complementaryProjection_is_idempotent hD
  have hQcomm := IsDrazinInverse.complementaryProjection_comm_self hD
  have hrad : IsDrazinInverse.complementaryProjection M MD * M *
      IsDrazinInverse.complementaryProjection M MD =
      M * IsDrazinInverse.complementaryProjection M MD := by
    calc
      IsDrazinInverse.complementaryProjection M MD * M *
          IsDrazinInverse.complementaryProjection M MD
        = (M * IsDrazinInverse.complementaryProjection M MD) *
            IsDrazinInverse.complementaryProjection M MD := by rw [hQcomm]
      _ = M * (IsDrazinInverse.complementaryProjection M MD *
            IsDrazinInverse.complementaryProjection M MD) := by rw [mul_assoc]
      _ = M * IsDrazinInverse.complementaryProjection M MD := by rw [hQidem]
  intro j hj
  rw [hrad]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm]
  have hc : Commute M (IsDrazinInverse.complementaryProjection M MD) := hQcomm.symm
  rw [hc.mul_pow (m + 1)]
  have hQpow : IsDrazinInverse.complementaryProjection M MD ^ (m + 1) =
      IsDrazinInverse.complementaryProjection M MD :=
    InfoGeometry.Singular.Drazin.pow_succ_eq_of_idempotent hQidem m
  rw [hQpow]

/-- **Drazin Radical Nilpotency & Zero Core Projection**:
For `hD : IsDrazinInverse M MD k` and `M_rad := Q_rad * M * Q_rad`:
1. If `1 ≤ k`, `M_rad ^ k = 0` (and unconditionally `M_rad ^ (k + 1) = 0`);
2. For every `j ≥ 1`, `coreD M MD (M_rad ^ j) = 0`. -/
theorem drazin_radical_nilpotent_zero_core {M MD : A} {k : ℕ}
    (hD : IsDrazinInverse M MD k) :
    let Q_rad := IsDrazinInverse.complementaryProjection M MD
    let M_rad := Q_rad * M * Q_rad
    (1 ≤ k → M_rad ^ k = 0) ∧
    M_rad ^ (k + 1) = 0 ∧
    (∀ j : ℕ, 1 ≤ j → coreD M MD (M_rad ^ j) = 0) := by
  intro Q_rad M_rad
  refine ⟨?_, ?_, ?_⟩
  · intro hk
    rw [drazin_radical_pow_eq hD k hk]
    exact IsDrazinInverse.power_mul_complementaryProjection_eq_zero hD
  · rw [drazin_radical_pow_eq hD (k + 1) (Nat.le_add_left 1 k)]
    have h0 : M ^ k * Q_rad = 0 := IsDrazinInverse.power_mul_complementaryProjection_eq_zero hD
    calc
      M ^ (k + 1) * Q_rad = (M * M ^ k) * Q_rad := by rw [pow_succ']
      _ = M * (M ^ k * Q_rad) := by rw [mul_assoc]
      _ = 0 := by rw [h0, mul_zero]
  · intro j hj
    rw [drazin_radical_pow_eq hD j hj]
    unfold coreD
    calc
      IsDrazinInverse.projection M MD * (M ^ j * Q_rad) * IsDrazinInverse.projection M MD
        = IsDrazinInverse.projection M MD * M ^ j *
            (Q_rad * IsDrazinInverse.projection M MD) := by noncomm_ring
      _ = 0 := by
          rw [IsDrazinInverse.complementaryProjection_mul_projection hD, mul_zero]

end UnitConjAndRadical

section GradedScalingAndIWContraction

variable {R : Type uR} [CommRing R] {A : Type u} [Ring A] [Algebra R A]

/-- Element-level weight-dependent scaling map `Φ_δ`: scales `grade_{±1}` by `δ`,
`grade_{±2}` by `δ^2`, and keeps `grade0` unscaled. At `δ = 0`, `Φ_0` projects onto `grade0`. -/
def gradedScale (F : SplitPeirceFrame A) (δ : R) : A →ₗ[R] A where
  toFun X := (δ ^ 2) • F.gradeP2 X + δ • F.gradeP1 X + F.grade0 X +
    δ • F.gradeM1 X + (δ ^ 2) • F.gradeM2 X
  map_add' X Y := by
    simp only [F.gradeP2_add, F.gradeP1_add, F.grade0_add, F.gradeM1_add, F.gradeM2_add, smul_add]
    abel
  map_smul' r X := by
    simp only [RingHom.id_apply, F.gradeP2_smul, F.gradeP1_smul, F.grade0_smul,
      F.gradeM1_smul, F.gradeM2_smul, smul_add, smul_comm r]

@[simp]
theorem gradedScale_zero (F : SplitPeirceFrame A) (X : A) :
    gradedScale F (0 : R) X = F.grade0 X := by
  simp [gradedScale]

@[simp]
theorem gradedScale_one (F : SplitPeirceFrame A) (X : A) :
    gradedScale F (1 : R) X = X := by
  simp only [gradedScale, one_pow, one_smul]
  exact (F.grade_decomposition X).symm

/-- Uniform nonzero-grade scaling map `Ψ_δ`: scales all `k ≠ 0` grades by `δ` and keeps `grade0`
unscaled. -/
def gradedScaleUniform (F : SplitPeirceFrame A) (δ : R) : A →ₗ[R] A where
  toFun X := δ • F.gradeP2 X + δ • F.gradeP1 X + F.grade0 X +
    δ • F.gradeM1 X + δ • F.gradeM2 X
  map_add' X Y := by
    simp only [F.gradeP2_add, F.gradeP1_add, F.grade0_add, F.gradeM1_add, F.gradeM2_add, smul_add]
    abel
  map_smul' r X := by
    simp only [RingHom.id_apply, F.gradeP2_smul, F.gradeP1_smul, F.grade0_smul,
      F.gradeM1_smul, F.gradeM2_smul, smul_add, smul_comm r]

@[simp]
theorem gradedScaleUniform_zero (F : SplitPeirceFrame A) (X : A) :
    gradedScaleUniform F (0 : R) X = F.grade0 X := by
  simp [gradedScaleUniform]

@[simp]
theorem gradedScaleUniform_one (F : SplitPeirceFrame A) (X : A) :
    gradedScaleUniform F (1 : R) X = X := by
  simp only [gradedScaleUniform, one_smul]
  exact (F.grade_decomposition X).symm

private lemma comm_P0_of_comm_Pp_Pm {P : A} (F : SplitPeirceFrame A)
    (hp : P * F.Pp = F.Pp * P) (hm : P * F.Pm = F.Pm * P) :
    P * F.P0 = F.P0 * P := by
  unfold SplitPeirceFrame.P0
  calc
    P * (1 - F.Pp - F.Pm) = P - P * F.Pp - P * F.Pm := by noncomm_ring
    _ = P - F.Pp * P - F.Pm * P := by rw [hp, hm]
    _ = (1 - F.Pp - F.Pm) * P := by noncomm_ring

private lemma coreD_comm_gradeP2 {M MD : A} (F : SplitPeirceFrame A)
    (hp : IsDrazinInverse.projection M MD * F.Pp = F.Pp * IsDrazinInverse.projection M MD)
    (hm : IsDrazinInverse.projection M MD * F.Pm = F.Pm * IsDrazinInverse.projection M MD)
    (X : A) : coreD M MD (F.gradeP2 X) = F.gradeP2 (coreD M MD X) := by
  unfold coreD SplitPeirceFrame.gradeP2
  calc
    IsDrazinInverse.projection M MD * (F.Pp * X * F.Pm) * IsDrazinInverse.projection M MD
      = (IsDrazinInverse.projection M MD * F.Pp) * X *
          (F.Pm * IsDrazinInverse.projection M MD) := by noncomm_ring
    _ = (F.Pp * IsDrazinInverse.projection M MD) * X *
          (IsDrazinInverse.projection M MD * F.Pm) := by rw [hp, ← hm]
    _ = F.Pp * (IsDrazinInverse.projection M MD * X * IsDrazinInverse.projection M MD) *
          F.Pm := by noncomm_ring

private lemma coreD_comm_gradeP1 {M MD : A} (F : SplitPeirceFrame A)
    (hp : IsDrazinInverse.projection M MD * F.Pp = F.Pp * IsDrazinInverse.projection M MD)
    (hm : IsDrazinInverse.projection M MD * F.Pm = F.Pm * IsDrazinInverse.projection M MD)
    (X : A) : coreD M MD (F.gradeP1 X) = F.gradeP1 (coreD M MD X) := by
  have h0 := comm_P0_of_comm_Pp_Pm F hp hm
  unfold coreD SplitPeirceFrame.gradeP1
  calc
    IsDrazinInverse.projection M MD * (F.Pp * X * F.P0 + F.P0 * X * F.Pm) *
        IsDrazinInverse.projection M MD
      = (IsDrazinInverse.projection M MD * F.Pp) * X *
          (F.P0 * IsDrazinInverse.projection M MD) +
        (IsDrazinInverse.projection M MD * F.P0) * X *
          (F.Pm * IsDrazinInverse.projection M MD) := by noncomm_ring
    _ = (F.Pp * IsDrazinInverse.projection M MD) * X *
          (IsDrazinInverse.projection M MD * F.P0) +
        (F.P0 * IsDrazinInverse.projection M MD) * X *
          (IsDrazinInverse.projection M MD * F.Pm) := by rw [hp, h0, hm]
    _ = F.Pp * (IsDrazinInverse.projection M MD * X * IsDrazinInverse.projection M MD) * F.P0 +
        F.P0 * (IsDrazinInverse.projection M MD * X * IsDrazinInverse.projection M MD) *
          F.Pm := by noncomm_ring

private lemma coreD_comm_grade0 {M MD : A} (F : SplitPeirceFrame A)
    (hp : IsDrazinInverse.projection M MD * F.Pp = F.Pp * IsDrazinInverse.projection M MD)
    (hm : IsDrazinInverse.projection M MD * F.Pm = F.Pm * IsDrazinInverse.projection M MD)
    (X : A) : coreD M MD (F.grade0 X) = F.grade0 (coreD M MD X) := by
  have h0 := comm_P0_of_comm_Pp_Pm F hp hm
  unfold coreD SplitPeirceFrame.grade0
  calc
    IsDrazinInverse.projection M MD *
        (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) *
        IsDrazinInverse.projection M MD
      = (IsDrazinInverse.projection M MD * F.Pp) * X *
          (F.Pp * IsDrazinInverse.projection M MD) +
        (IsDrazinInverse.projection M MD * F.P0) * X *
          (F.P0 * IsDrazinInverse.projection M MD) +
        (IsDrazinInverse.projection M MD * F.Pm) * X *
          (F.Pm * IsDrazinInverse.projection M MD) := by noncomm_ring
    _ = (F.Pp * IsDrazinInverse.projection M MD) * X *
          (IsDrazinInverse.projection M MD * F.Pp) +
        (F.P0 * IsDrazinInverse.projection M MD) * X *
          (IsDrazinInverse.projection M MD * F.P0) +
        (F.Pm * IsDrazinInverse.projection M MD) * X *
          (IsDrazinInverse.projection M MD * F.Pm) := by rw [hp, h0, hm]
    _ = F.Pp * (IsDrazinInverse.projection M MD * X * IsDrazinInverse.projection M MD) * F.Pp +
        F.P0 * (IsDrazinInverse.projection M MD * X * IsDrazinInverse.projection M MD) * F.P0 +
        F.Pm * (IsDrazinInverse.projection M MD * X * IsDrazinInverse.projection M MD) *
          F.Pm := by noncomm_ring

private lemma coreD_comm_gradeM1 {M MD : A} (F : SplitPeirceFrame A)
    (hp : IsDrazinInverse.projection M MD * F.Pp = F.Pp * IsDrazinInverse.projection M MD)
    (hm : IsDrazinInverse.projection M MD * F.Pm = F.Pm * IsDrazinInverse.projection M MD)
    (X : A) : coreD M MD (F.gradeM1 X) = F.gradeM1 (coreD M MD X) := by
  have h0 := comm_P0_of_comm_Pp_Pm F hp hm
  unfold coreD SplitPeirceFrame.gradeM1
  calc
    IsDrazinInverse.projection M MD * (F.P0 * X * F.Pp + F.Pm * X * F.P0) *
        IsDrazinInverse.projection M MD
      = (IsDrazinInverse.projection M MD * F.P0) * X *
          (F.Pp * IsDrazinInverse.projection M MD) +
        (IsDrazinInverse.projection M MD * F.Pm) * X *
          (F.P0 * IsDrazinInverse.projection M MD) := by noncomm_ring
    _ = (F.P0 * IsDrazinInverse.projection M MD) * X *
          (IsDrazinInverse.projection M MD * F.Pp) +
        (F.Pm * IsDrazinInverse.projection M MD) * X *
          (IsDrazinInverse.projection M MD * F.P0) := by rw [hp, h0, hm]
    _ = F.P0 * (IsDrazinInverse.projection M MD * X * IsDrazinInverse.projection M MD) * F.Pp +
        F.Pm * (IsDrazinInverse.projection M MD * X * IsDrazinInverse.projection M MD) *
          F.P0 := by noncomm_ring

private lemma coreD_comm_gradeM2 {M MD : A} (F : SplitPeirceFrame A)
    (hp : IsDrazinInverse.projection M MD * F.Pp = F.Pp * IsDrazinInverse.projection M MD)
    (hm : IsDrazinInverse.projection M MD * F.Pm = F.Pm * IsDrazinInverse.projection M MD)
    (X : A) : coreD M MD (F.gradeM2 X) = F.gradeM2 (coreD M MD X) := by
  unfold coreD SplitPeirceFrame.gradeM2
  calc
    IsDrazinInverse.projection M MD * (F.Pm * X * F.Pp) * IsDrazinInverse.projection M MD
      = (IsDrazinInverse.projection M MD * F.Pm) * X *
          (F.Pp * IsDrazinInverse.projection M MD) := by noncomm_ring
    _ = (F.Pm * IsDrazinInverse.projection M MD) * X *
          (IsDrazinInverse.projection M MD * F.Pp) := by rw [hp, ← hm]
    _ = F.Pm * (IsDrazinInverse.projection M MD * X * IsDrazinInverse.projection M MD) *
          F.Pp := by noncomm_ring

/-- **Exact Commutation of `coreD` with Graded Scaling**:
Whenever `P_core` commutes with `F.Pp` and `F.Pm`, `coreD M MD` commutes with
`gradedScale F δ` for every scaling parameter `δ : R`. -/
theorem gradedScale_comm_coreD (M MD : A) (F : SplitPeirceFrame A)
    (hp : IsDrazinInverse.projection M MD * F.Pp = F.Pp * IsDrazinInverse.projection M MD)
    (hm : IsDrazinInverse.projection M MD * F.Pm = F.Pm * IsDrazinInverse.projection M MD)
    (δ : R) (X : A) :
    coreD M MD (gradedScale F δ X) = gradedScale F δ (coreD M MD X) := by
  have hlin : ∀ u v : A, coreD M MD (u + v) = coreD M MD u + coreD M MD v := by
    intro u v; unfold coreD; noncomm_ring
  have hsmul : ∀ (c : R) (u : A), coreD M MD (c • u) = c • coreD M MD u := by
    intro c u; unfold coreD
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  unfold gradedScale
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [hlin, hlin, hlin, hlin, hsmul, hsmul, hsmul, hsmul,
    coreD_comm_gradeP2 F hp hm, coreD_comm_gradeP1 F hp hm, coreD_comm_grade0 F hp hm,
    coreD_comm_gradeM1 F hp hm, coreD_comm_gradeM2 F hp hm]

/-! ### Inönü–Wigner Bracket Contraction (Weight-Dependent vs. Uniform) -/

/-- Five Peirce grade indices `{-2, -1, 0, +1, +2}`. -/
inductive FiveGradeIdx
  | p2 | p1 | z0 | m1 | m2
  deriving DecidableEq, Repr, Inhabited

/-- Peirce projection onto grade `i`. -/
def gradeProj (F : SplitPeirceFrame A) : FiveGradeIdx → A → A
  | .p2 => F.gradeP2
  | .p1 => F.gradeP1
  | .z0 => F.grade0
  | .m1 => F.gradeM1
  | .m2 => F.gradeM2

/-- Integer grade weight `∈ {2, 1, 0, -1, -2}`. -/
def gradeInt : FiveGradeIdx → ℤ
  | .p2 => 2
  | .p1 => 1
  | .z0 => 0
  | .m1 => -1
  | .m2 => -2

/-- Parity (`true` for odd `±1`, `false` for even `±2, 0`). -/
def gradeParity : FiveGradeIdx → Bool
  | .p1 => true
  | .m1 => true
  | _ => false

/-- Weight-dependent Inönü–Wigner contraction exponent `|i| + |j| - |i + j|`
(note `|i + j| ≤ |i| + |j|`, so this is always `≥ 0`). -/
def weightDepExp (i j : FiveGradeIdx) : ℕ :=
  (gradeInt i).natAbs + (gradeInt j).natAbs - (gradeInt i + gradeInt j).natAbs

/-- Uniform nonzero-grade Inönü–Wigner contraction exponent `u(i) + u(j) - u(i + j)`
where `u(0) = 0` and `u(k) = 1` for `k ≠ 0`. -/
def uniformExp (i j : FiveGradeIdx) : ℕ :=
  (if gradeInt i = 0 then 0 else 1) +
    (if gradeInt j = 0 then 0 else 1) -
    (if gradeInt i + gradeInt j = 0 then 0 else 1)

private def allFiveGrades : List FiveGradeIdx := [.p2, .p1, .z0, .m1, .m2]

/-- Weight-dependent Inönü–Wigner contracted bracket `[X, Y]_δ^{wt}` defined across all
`δ : R` (polynomial in `δ`, agreeing with `Φ_δ⁻¹([Φ_δ X, Φ_δ Y])` for every unit `δ`). -/
def iwBracketWeightDep (F : SplitPeirceFrame A) (isSuper : Bool) (δ : R) (X Y : A) : A :=
  (allFiveGrades.map fun i =>
    (allFiveGrades.map fun j =>
      (δ ^ weightDepExp i j) •
        gradedBracket isSuper (gradeParity i) (gradeParity j)
          (gradeProj F i X) (gradeProj F j Y)).sum).sum

/-- Uniform nonzero-grade Inönü–Wigner contracted bracket `[X, Y]_δ^{unif}` defined across all
`δ : R` (polynomial in `δ`, agreeing with `Ψ_δ⁻¹([Ψ_δ X, Ψ_δ Y])` for every unit `δ`). -/
def iwBracketUniform (F : SplitPeirceFrame A) (isSuper : Bool) (δ : R) (X Y : A) : A :=
  (allFiveGrades.map fun i =>
    (allFiveGrades.map fun j =>
      (δ ^ uniformExp i j) •
        gradedBracket isSuper (gradeParity i) (gradeParity j)
          (gradeProj F i X) (gradeProj F j Y)).sum).sum

private lemma gradeMul_in_target (F : SplitPeirceFrame A) (X Y : A) :
    (F.gradeP2 X * F.gradeP2 Y = 0) ∧
    (F.gradeP2 X * F.gradeP1 Y = 0) ∧
    (F.gradeP1 X * F.gradeP2 Y = 0) ∧
    (F.gradeM2 X * F.gradeM2 Y = 0) ∧
    (F.gradeM2 X * F.gradeM1 Y = 0) ∧
    (F.gradeM1 X * F.gradeM2 Y = 0) ∧
    (F.gradeP2 (F.gradeP1 X * F.gradeP1 Y) = F.gradeP1 X * F.gradeP1 Y) ∧
    (F.gradeM2 (F.gradeM1 X * F.gradeM1 Y) = F.gradeM1 X * F.gradeM1 Y) := by
  unfold SplitPeirceFrame.gradeP2 SplitPeirceFrame.gradeP1 SplitPeirceFrame.gradeM1
    SplitPeirceFrame.gradeM2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [add_mul, mul_add, mul_assoc, F.hpp, F.hmm, F.P0_Pp, F.P0_Pm,
      mul_zero, add_zero, zero_add] <;>
    simp only [← mul_assoc, F.hpp, F.hmm, F.hpm, F.hmp, F.Pp_P0, F.P0_Pp,
      F.Pm_P0, F.P0_Pm, F.P0_idem, mul_zero, zero_mul, add_zero, zero_add]

private lemma gradedScale_of_gradeP2 (F : SplitPeirceFrame A) (δ : R) {Z : A}
    (hZ : F.gradeP2 Z = Z) :
    gradedScale F δ Z = (δ ^ 2) • Z := by
  have h1 : F.gradeP1 Z = 0 := by rw [← hZ, F.gradeP1_gradeP2]
  have h0 : F.grade0 Z = 0 := by rw [← hZ, F.grade0_gradeP2]
  have hm1 : F.gradeM1 Z = 0 := by rw [← hZ, F.gradeM1_gradeP2]
  have hm2 : F.gradeM2 Z = 0 := by rw [← hZ, F.gradeM2_gradeP2]
  simp [gradedScale, hZ, h1, h0, hm1, hm2]

/-- **Weight-Dependent Inönü–Wigner Contraction (`δ = 0` Limit)**:
Under weight-dependent scaling `Φ_δ` (`δ` on `g_{±1}`, `δ^2` on `g_{±2}`):
1. `gradedScale F δ` intertwines `gradedBracket` on `g_{+1} × g_{+1} → g_{+2}` for all `δ : R`;
2. At `δ = 0`, `{g_{+1}, g_{+1}} ⊆ g_{+2}` retains scaling factor `δ^0 = 1` and survives
   as a 2-step nilpotent ideal (`gradeP2_mul_eq_zero`), whereas the Cartan/cross brackets
   `[g_{+1}, g_{-1}] ⊆ g₀` and `[g_{+2}, g_{-2}] ⊆ g₀` vanish at `δ = 0` (`δ^2 = 0`, `δ^4 = 0`). -/
theorem iwBracketContraction_weightDependent_zero_limit
    (F : SplitPeirceFrame A) (isSuper : Bool) (δ : R) (X Y : A) :
    (gradedScale F δ (gradedBracket isSuper true true (F.gradeP1 X) (F.gradeP1 Y)) =
      gradedBracket isSuper true true (gradedScale F δ (F.gradeP1 X))
        (gradedScale F δ (F.gradeP1 Y))) ∧
    (weightDepExp .p1 .p1 = 0 ∧ weightDepExp .p1 .m1 = 2 ∧ weightDepExp .p2 .m2 = 4) ∧
    (iwBracketWeightDep F isSuper (0 : R) (F.gradeP1 X) (F.gradeP1 Y) =
      gradedBracket isSuper true true (F.gradeP1 X) (F.gradeP1 Y)) ∧
    (iwBracketWeightDep F isSuper (0 : R) (F.gradeP1 X) (F.gradeM1 Y) = 0) ∧
    (iwBracketWeightDep F isSuper (0 : R) (F.gradeP2 X) (F.gradeM2 Y) = 0) ∧
    (F.gradeP2 X * F.gradeP2 Y = 0) := by
  have hm := gradeMul_in_target F X Y
  have hP1P1_in_P2 : F.gradeP2 (gradedBracket isSuper true true (F.gradeP1 X) (F.gradeP1 Y)) =
      gradedBracket isSuper true true (F.gradeP1 X) (F.gradeP1 Y) := by
    have hmul_xy : F.gradeP2 (F.gradeP1 X * F.gradeP1 Y) = F.gradeP1 X * F.gradeP1 Y :=
      hm.2.2.2.2.2.2.1
    have hm_yx := (gradeMul_in_target F Y X).2.2.2.2.2.2.1
    unfold gradedBracket InfoGeometry.Algebra.SupergradedBracket.superBracket
      InfoGeometry.Algebra.SupergradedBracket.anticommutator
      InfoGeometry.Algebra.SupergradedBracket.commutator
    cases isSuper <;> simp only [Bool.and_self, ↓reduceIte, Bool.false_eq_true]
    · have hneg : F.gradeP2 (-(F.gradeP1 Y * F.gradeP1 X)) = -(F.gradeP1 Y * F.gradeP1 X) := by
        unfold SplitPeirceFrame.gradeP2
        rw [mul_neg, neg_mul]
        exact congrArg Neg.neg hm_yx
      calc
        F.gradeP2 (F.gradeP1 X * F.gradeP1 Y - F.gradeP1 Y * F.gradeP1 X)
          = F.gradeP2 (F.gradeP1 X * F.gradeP1 Y + -(F.gradeP1 Y * F.gradeP1 X)) := by
            rw [sub_eq_add_neg]
        _ = F.gradeP2 (F.gradeP1 X * F.gradeP1 Y) + F.gradeP2 (-(F.gradeP1 Y * F.gradeP1 X)) :=
            F.gradeP2_add _ _
        _ = F.gradeP1 X * F.gradeP1 Y - F.gradeP1 Y * F.gradeP1 X := by
            rw [hmul_xy, hneg, ← sub_eq_add_neg]
    · rw [F.gradeP2_add, hmul_xy, hm_yx]
  have hscale_lhs :
      gradedScale F δ (gradedBracket isSuper true true (F.gradeP1 X) (F.gradeP1 Y)) =
        (δ ^ 2) • gradedBracket isSuper true true (F.gradeP1 X) (F.gradeP1 Y) :=
    gradedScale_of_gradeP2 F δ hP1P1_in_P2
  have hscale_P1 : ∀ Z : A, gradedScale F δ (F.gradeP1 Z) = δ • F.gradeP1 Z := by
    intro Z
    simp [gradedScale, F.gradeP2_gradeP1, F.gradeP1_idem, F.grade0_gradeP1,
      F.gradeM1_gradeP1, F.gradeM2_gradeP1]
  have hscale_rhs :
      gradedBracket isSuper true true (gradedScale F δ (F.gradeP1 X))
          (gradedScale F δ (F.gradeP1 Y)) =
        (δ ^ 2) • gradedBracket isSuper true true (F.gradeP1 X) (F.gradeP1 Y) := by
    rw [hscale_P1 X, hscale_P1 Y]
    unfold gradedBracket InfoGeometry.Algebra.SupergradedBracket.superBracket
      InfoGeometry.Algebra.SupergradedBracket.anticommutator
      InfoGeometry.Algebra.SupergradedBracket.commutator
    cases isSuper <;>
      simp only [Bool.and_self, ↓reduceIte, Bool.false_eq_true,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub, smul_add, smul_smul, sq]
  refine ⟨hscale_lhs.trans hscale_rhs.symm, ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, F.gradeP2_mul_eq_zero X Y⟩
  · unfold iwBracketWeightDep allFiveGrades
    cases isSuper <;>
      simp [gradeProj, F.gradeP2_gradeP1, F.gradeP1_idem, F.grade0_gradeP1,
        F.gradeM1_gradeP1, F.gradeM2_gradeP1, gradedBracket,
        InfoGeometry.Algebra.SupergradedBracket.superBracket,
        InfoGeometry.Algebra.SupergradedBracket.anticommutator,
        InfoGeometry.Algebra.SupergradedBracket.commutator, weightDepExp, gradeInt, gradeParity]
  · unfold iwBracketWeightDep allFiveGrades
    cases isSuper <;>
      simp [gradeProj, F.gradeP2_gradeP1, F.gradeP1_idem, F.grade0_gradeP1,
        F.gradeM1_gradeP1, F.gradeM2_gradeP1, F.gradeP2_gradeM1, F.gradeP1_gradeM1,
        F.grade0_gradeM1, F.gradeM1_idem, F.gradeM2_gradeM1,
        gradedBracket, InfoGeometry.Algebra.SupergradedBracket.superBracket,
        InfoGeometry.Algebra.SupergradedBracket.anticommutator,
        InfoGeometry.Algebra.SupergradedBracket.commutator, weightDepExp, gradeInt, gradeParity]
  · unfold iwBracketWeightDep allFiveGrades
    cases isSuper <;>
      simp [gradeProj, F.gradeP2_idem, F.gradeP1_gradeP2, F.grade0_gradeP2,
        F.gradeM1_gradeP2, F.gradeM2_gradeP2, F.gradeP2_gradeM2, F.gradeP1_gradeM2,
        F.grade0_gradeM2, F.gradeM1_gradeM2, F.gradeM2_idem,
        gradedBracket, InfoGeometry.Algebra.SupergradedBracket.superBracket,
        InfoGeometry.Algebra.SupergradedBracket.anticommutator,
        InfoGeometry.Algebra.SupergradedBracket.commutator, weightDepExp, gradeInt, gradeParity]

/-- Non-vanishing super-translation ideal witness at `δ = 0` on `GLThreeSector 2 1 2 ℂ`:
`(sl41Q 0, sl41Qb 0)` lie in `gradeP1`, and their `δ = 0` contracted superbracket equals
`{sl41Q 0, sl41Qb 0} = E_{0,0} ∈ gradeP2 ≠ 0`. -/
theorem iwBracketContraction_weightDependent_nonzero_witness :
    iwBracketWeightDep (threeSectorFrame 2 1 2 ℂ) true (0 : ℂ)
      ((threeSectorFrame 2 1 2 ℂ).gradeP1 (sl41Q 0))
      ((threeSectorFrame 2 1 2 ℂ).gradeP1 (sl41Qb 0)) ≠ 0 := by
  have hQ0 : (threeSectorFrame 2 1 2 ℂ).gradeP1 (sl41Q 0) = sl41Q 0 := sl41Q_mem_gradeP1 0
  have hQb0 : (threeSectorFrame 2 1 2 ℂ).gradeP1 (sl41Qb 0) = sl41Qb 0 := sl41Qb_mem_gradeP1 0
  have hlim := (iwBracketContraction_weightDependent_zero_limit
    (threeSectorFrame 2 1 2 ℂ) true (0 : ℂ) (sl41Q 0) (sl41Qb 0)).2.2.1
  rw [hlim, hQ0, hQb0]
  change InfoGeometry.Algebra.SupergradedBracket.anticommutator (sl41Q 0) (sl41Qb 0) ≠ 0
  intro hzero
  have h00 := congrFun (congrFun hzero (Sum.inl 0)) (Sum.inr (Sum.inr 0))
  simp [InfoGeometry.Algebra.SupergradedBracket.anticommutator, sl41Q, sl41Qb, block3,
    Matrix.mul_apply, Fintype.sum_sum_type] at h00

/-- **Uniform Nonzero-Grade Inönü–Wigner Contraction (`δ = 0` Abelian Limit)**:
Under uniform `δ^1` scaling on all nonzero grades `g_k` (`k ≠ 0`), EVERY pair of nonzero-grade
indices `(i, j)` with `i ≠ z0` and `j ≠ z0` has strictly positive contraction exponent
`uniformExp i j ≥ 1`, so `iwBracketUniform F isSuper 0` vanishes identically on all nonzero grades,
collapsing `g_{≠ 0}` to an **abelian** ideal at `δ = 0`. -/
theorem iwBracketContraction_uniform_abelian_limit
    (F : SplitPeirceFrame A) (isSuper : Bool) (i j : FiveGradeIdx)
    (hi : i ≠ .z0) (hj : j ≠ .z0) (X Y : A) :
    1 ≤ uniformExp i j ∧
    iwBracketUniform F isSuper (0 : R) (gradeProj F i X) (gradeProj F j Y) = 0 := by
  have hexp : 1 ≤ uniformExp i j := by
    cases i <;> cases j <;> simp at hi hj <;> decide
  refine ⟨hexp, ?_⟩
  have hpair_zero : ∀ a b : FiveGradeIdx,
      (0 : R) ^ uniformExp a b •
        gradedBracket isSuper (gradeParity a) (gradeParity b)
          (gradeProj F a (gradeProj F i X)) (gradeProj F b (gradeProj F j Y)) = 0 := by
    intro a b
    by_cases ha : a = i
    · subst ha
      by_cases hb : b = j
      · subst hb
        have hpos : uniformExp a b ≠ 0 := by omega
        simp [zero_pow hpos]
      · have hb0 : gradeProj F b (gradeProj F j Y) = 0 := by
          cases b <;> cases j <;> simp at hb <;>
            simp [gradeProj, F.gradeP2_gradeP1, F.gradeP2_grade0, F.gradeP2_gradeM1,
              F.gradeP2_gradeM2, F.gradeP1_gradeP2, F.gradeP1_grade0, F.gradeP1_gradeM1,
              F.gradeP1_gradeM2, F.grade0_gradeP2, F.grade0_gradeP1, F.grade0_gradeM1,
              F.grade0_gradeM2, F.gradeM1_gradeP2, F.gradeM1_gradeP1, F.gradeM1_grade0,
              F.gradeM1_gradeM2, F.gradeM2_gradeP2, F.gradeM2_gradeP1, F.gradeM2_grade0,
              F.gradeM2_gradeM1]
        rw [hb0]
        unfold gradedBracket InfoGeometry.Algebra.SupergradedBracket.superBracket
          InfoGeometry.Algebra.SupergradedBracket.anticommutator
          InfoGeometry.Algebra.SupergradedBracket.commutator
        cases isSuper <;> cases gradeParity a <;> cases gradeParity b <;> simp
    · have ha0 : gradeProj F a (gradeProj F i X) = 0 := by
        cases a <;> cases i <;> simp at ha <;>
          simp [gradeProj, F.gradeP2_gradeP1, F.gradeP2_grade0, F.gradeP2_gradeM1,
            F.gradeP2_gradeM2, F.gradeP1_gradeP2, F.gradeP1_grade0, F.gradeP1_gradeM1,
            F.gradeP1_gradeM2, F.grade0_gradeP2, F.grade0_gradeP1, F.grade0_gradeM1,
            F.grade0_gradeM2, F.gradeM1_gradeP2, F.gradeM1_gradeP1, F.gradeM1_grade0,
            F.gradeM1_gradeM2, F.gradeM2_gradeP2, F.gradeM2_gradeP1, F.gradeM2_grade0,
            F.gradeM2_gradeM1]
      rw [ha0]
      unfold gradedBracket InfoGeometry.Algebra.SupergradedBracket.superBracket
        InfoGeometry.Algebra.SupergradedBracket.anticommutator
        InfoGeometry.Algebra.SupergradedBracket.commutator
      cases isSuper <;> cases gradeParity a <;> cases gradeParity b <;> simp
  unfold iwBracketUniform allFiveGrades
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [hpair_zero, add_zero]

end GradedScalingAndIWContraction

end DrazinAndContractionClosure

-- ============================================================================
-- Section 6: Non-Commutativity Witness & Axiom Audit
-- ============================================================================

section NonCommutativityAndAxioms

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem matrix2_real_noncommutative :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem matrix2_complex_noncommutative :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

#print axioms erlangenFunctor
#print axioms kksFunctor
#print axioms noetherFunctor
#print axioms noetherPairing_paraBerry_transport
#print axioms gibbsFlowParaKahler_compatibleKKS_spec
#print axioms unitalFiveGraded_vs_nonUnital_caveat
#print axioms algEquiv_frame_orbit_transport
#print axioms coreD_unit_conj_invariant
#print axioms coreD_unit_conj_cartan_invariant
#print axioms drazin_radical_nilpotent_zero_core
#print axioms gradedScale_comm_coreD
#print axioms iwBracketContraction_weightDependent_zero_limit
#print axioms iwBracketContraction_weightDependent_nonzero_witness
#print axioms iwBracketContraction_uniform_abelian_limit
#print axioms matrix2_real_noncommutative
#print axioms matrix2_complex_noncommutative

end NonCommutativityAndAxioms

end

end InfoGeometry.Synthesis.Erlangen2FunctorOntology

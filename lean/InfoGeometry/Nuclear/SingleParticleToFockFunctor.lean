/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import InfoGeometry.Clifford.CliffordExteriorLift
import InfoGeometry.Nuclear.ManyNucleonFockAlgebra
import InfoGeometry.Nuclear.NeutronStabilizationPauliCartanBridge
import InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge

/-!
# Functorial Second Quantization: Single-Particle Space to Exterior & Clifford Fock Algebras

Milestone M5 constructs the native Mathlib category-theoretic functors lifting single-particle
nucleon spaces and quadratic modules to their second-quantized exterior and Clifford algebras,
alongside the endomorphism Lie homomorphism `dΓ` and second-quantized symmetry lifts:

1. **Categories (`SingleParticleObj`, `QuadraticSpaceObj`, `FockExteriorObj`, `CliffordObj`)**:
   - `SingleParticleObj K`: `K`-modules `V` (including `singleParticleNucleon K n_orb` over
     `Nucleon1Space K n_orb`) with `K`-linear maps.
   - `QuadraticSpaceObj K`: quadratic `K`-modules `(V, Q)` with `QuadraticMap.Isometry` morphisms.
   - `FockExteriorObj K` and `CliffordObj K`: associative unital `K`-algebras with `AlgHom`
     morphisms.
2. **Functors & Endomorphism Lie Lift**:
   - `singleParticleToExteriorFunctor`: `SingleParticleObj K ⥤ FockExteriorObj K` via
     `ExteriorAlgebra.map` (`fockGroupLift` on endomorphisms).
   - `singleParticleToCliffordFunctor`: `QuadraticSpaceObj K ⥤ CliffordObj K` via
     `CliffordAlgebra.map`, specializing at `Q = 0` to `ExteriorAlgebra.map`.
   - `singleParticleEndToFockDeriv`: Lie algebra homomorphism
     `Module.End K (Nucleon1Space K n_orb) →ₗ⁅K⁆ Module.End K (FockAlgebra K n_orb)`,
     with conjugation naturality under linear equivalences `U : V₁ ≃ₗ[K] V₂` and
     `fockGroupLift_conj_fockDerivLift`.
3. **Second-Quantized Symmetry Lifts (Reusing Existing Owners)**:
   - Spin & isospin commutativity `fock_lift_spin_comm_isospin` and Casimir transport under
     `fockGroupLift` (`fockCasimir_conj_transport`, `fockOrbitalEquiv_comm_fockCasimirs`).
   - Particle–hole conjugation `𝒞_{ph}` lift `fock_phRefInvolution_lift` proving
     `(Γ(𝒞_{ph}))² = id` and `fockDerivLift` conjugation invariance.
   - Second-quantized tensor and isovector selection laws `fock_s_wave_and_isovector_selection`
     connecting `s_wave_antisym_dichotomy`, `isovector_e1_forbidden_between_t0_states`,
     `pauli_blocking_annihilates`, and `pairCreation_channels_orbital_symmetric`.
-/

set_option autoImplicit false

namespace InfoGeometry.Nuclear.SingleParticleToFockFunctor

noncomputable section

open scoped BigOperators
open CategoryTheory ExteriorAlgebra Matrix
open InfoGeometry.Nuclear.ManyNucleonFockAlgebra
open InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge
open InfoGeometry.Nuclear.NeutronStabilizationPauliCartanBridge

attribute [local instance] LieRing.ofAssociativeRing

universe uK uV uA

-- ============================================================================
-- Section 1: Categories (`SingleParticleObj`, `QuadraticSpaceObj`,
--            `FockExteriorObj`, `CliffordObj`)
-- ============================================================================

section Categories

/-- Object of the single-particle `K`-module category (general `K`-module `V`, including
`Nucleon1Space K n_orb`). -/
structure SingleParticleObj (K : Type uK) [CommRing K] where
  V : Type uV
  [addCommGroup : AddCommGroup V]
  [module : Module K V]

attribute [instance] SingleParticleObj.addCommGroup SingleParticleObj.module

/-- Alias for `SingleParticleObj`. -/
abbrev SingleParticleCat (K : Type uK) [CommRing K] := SingleParticleObj.{uK, uV} K

/-- Canonical single-nucleon object `Nucleon1Space K n_orb` in `SingleParticleObj K`. -/
def singleParticleNucleon (K : Type uK) [CommRing K] (n_orb : ℕ) :
    SingleParticleObj K where
  V := Nucleon1Space K n_orb

/-- Morphism in `SingleParticleObj K`: a `K`-linear map `U.V →ₗ[K] W.V`. -/
structure SingleParticleHom {K : Type uK} [CommRing K]
    (U W : SingleParticleObj.{uK, uV} K) where
  toLinearMap : U.V →ₗ[K] W.V

namespace SingleParticleHom

@[ext]
theorem ext {K : Type uK} [CommRing K]
    {U W : SingleParticleObj.{uK, uV} K} {f g : SingleParticleHom U W}
    (h : f.toLinearMap = g.toLinearMap) : f = g := by
  cases f
  cases g
  simp only at h
  subst h
  rfl

def id {K : Type uK} [CommRing K] (U : SingleParticleObj.{uK, uV} K) :
    SingleParticleHom U U :=
  ⟨LinearMap.id⟩

def comp {K : Type uK} [CommRing K]
    {U W Z : SingleParticleObj.{uK, uV} K}
    (f : SingleParticleHom U W) (g : SingleParticleHom W Z) :
    SingleParticleHom U Z :=
  ⟨g.toLinearMap.comp f.toLinearMap⟩

end SingleParticleHom

/-- Constructive identity inhabitant of `SingleParticleHom`. -/
def singleParticleHomId (K : Type uK) [CommRing K] (n_orb : ℕ) :
    SingleParticleHom (singleParticleNucleon K n_orb) (singleParticleNucleon K n_orb) :=
  SingleParticleHom.id _

instance instCategorySingleParticleObj (K : Type uK) [CommRing K] :
    CategoryTheory.Category.{uV, max uK (uV + 1)} (SingleParticleObj.{uK, uV} K) where
  Hom U W := SingleParticleHom U W
  id U := SingleParticleHom.id U
  comp f g := SingleParticleHom.comp f g
  id_comp f := by
    apply SingleParticleHom.ext
    ext x
    rfl
  comp_id f := by
    apply SingleParticleHom.ext
    ext x
    rfl
  assoc f g h := by
    apply SingleParticleHom.ext
    ext x
    rfl

@[simp]
theorem SingleParticleHom.id_toLinearMap {K : Type uK} [CommRing K]
    (U : SingleParticleObj.{uK, uV} K) :
    (𝟙 U : U ⟶ U).toLinearMap = LinearMap.id := rfl

@[simp]
theorem SingleParticleHom.comp_toLinearMap {K : Type uK} [CommRing K]
    {U W Z : SingleParticleObj.{uK, uV} K}
    (f : U ⟶ W) (g : W ⟶ Z) :
    (f ≫ g).toLinearMap = g.toLinearMap.comp f.toLinearMap := rfl

/-- Object of the quadratic space category over `K`: a `K`-module `V` equipped with
a quadratic form `Q : QuadraticForm K V`. -/
structure QuadraticSpaceObj (K : Type uK) [CommRing K] where
  V : Type uV
  [addCommGroup : AddCommGroup V]
  [module : Module K V]
  Q : QuadraticForm K V

attribute [instance] QuadraticSpaceObj.addCommGroup QuadraticSpaceObj.module

/-- Alias for `QuadraticSpaceObj`. -/
abbrev QuadraticSpaceCat (K : Type uK) [CommRing K] := QuadraticSpaceObj.{uK, uV} K

/-- Morphism in `QuadraticSpaceObj K`: a quadratic-form-preserving linear map `Q₁ →qᵢ Q₂`. -/
structure QuadraticSpaceHom {K : Type uK} [CommRing K]
    (U W : QuadraticSpaceObj.{uK, uV} K) where
  toIsometry : U.Q →qᵢ W.Q

namespace QuadraticSpaceHom

@[ext]
theorem ext {K : Type uK} [CommRing K]
    {U W : QuadraticSpaceObj.{uK, uV} K} {f g : QuadraticSpaceHom U W}
    (h : f.toIsometry = g.toIsometry) : f = g := by
  cases f
  cases g
  simp only at h
  subst h
  rfl

def id {K : Type uK} [CommRing K] (U : QuadraticSpaceObj.{uK, uV} K) :
    QuadraticSpaceHom U U :=
  ⟨QuadraticMap.Isometry.id U.Q⟩

def comp {K : Type uK} [CommRing K]
    {U W Z : QuadraticSpaceObj.{uK, uV} K}
    (f : QuadraticSpaceHom U W) (g : QuadraticSpaceHom W Z) :
    QuadraticSpaceHom U Z :=
  ⟨g.toIsometry.comp f.toIsometry⟩

end QuadraticSpaceHom

/-- Embed a single-particle space `U` as a quadratic space with `Q = 0`. -/
def SingleParticleObj.toZeroQuadratic {K : Type uK} [CommRing K]
    (U : SingleParticleObj.{uK, uV} K) : QuadraticSpaceObj.{uK, uV} K where
  V := U.V
  Q := (0 : QuadraticForm K U.V)

/-- Canonical zero-quadratic single-nucleon inhabitant of `QuadraticSpaceObj`. -/
def quadraticSpaceNucleonZero (K : Type uK) [CommRing K] (n_orb : ℕ) :
    QuadraticSpaceObj K :=
  (singleParticleNucleon K n_orb).toZeroQuadratic

/-- Constructive identity inhabitant of `QuadraticSpaceHom`. -/
def quadraticSpaceHomId (K : Type uK) [CommRing K] (n_orb : ℕ) :
    QuadraticSpaceHom
      (quadraticSpaceNucleonZero K n_orb)
      (quadraticSpaceNucleonZero K n_orb) :=
  QuadraticSpaceHom.id _

instance instCategoryQuadraticSpaceObj (K : Type uK) [CommRing K] :
    CategoryTheory.Category.{uV, max uK (uV + 1)} (QuadraticSpaceObj.{uK, uV} K) where
  Hom U W := QuadraticSpaceHom U W
  id U := QuadraticSpaceHom.id U
  comp f g := QuadraticSpaceHom.comp f g
  id_comp f := by
    apply QuadraticSpaceHom.ext
    ext x
    rfl
  comp_id f := by
    apply QuadraticSpaceHom.ext
    ext x
    rfl
  assoc f g h := by
    apply QuadraticSpaceHom.ext
    ext x
    rfl

@[simp]
theorem QuadraticSpaceHom.id_toIsometry {K : Type uK} [CommRing K]
    (U : QuadraticSpaceObj.{uK, uV} K) :
    (𝟙 U : U ⟶ U).toIsometry = QuadraticMap.Isometry.id U.Q := rfl

@[simp]
theorem QuadraticSpaceHom.comp_toIsometry {K : Type uK} [CommRing K]
    {U W Z : QuadraticSpaceObj.{uK, uV} K}
    (f : U ⟶ W) (g : W ⟶ Z) :
    (f ≫ g).toIsometry = g.toIsometry.comp f.toIsometry := rfl

/-- Functor embedding `SingleParticleObj K` into `QuadraticSpaceObj K` via `Q = 0`. -/
def singleParticleToZeroQuadraticFunctor (K : Type uK) [CommRing K] :
    SingleParticleObj.{uK, uV} K ⥤ QuadraticSpaceObj.{uK, uV} K where
  obj U := U.toZeroQuadratic
  map f := (⟨{ f.toLinearMap with map_app' := fun _ => rfl }⟩ : QuadraticSpaceHom _ _)
  map_id _ := by
    apply QuadraticSpaceHom.ext
    ext x
    rfl
  map_comp _ _ := by
    apply QuadraticSpaceHom.ext
    ext x
    rfl

/-- Object of the exterior Fock algebra category over `K`: a unital associative `K`-algebra `A`. -/
structure FockExteriorObj (K : Type uK) [CommRing K] where
  A : Type uA
  [ringInst : Ring A]
  [algInst : Algebra K A]

attribute [instance] FockExteriorObj.ringInst FockExteriorObj.algInst

/-- Alias for `FockExteriorObj`. -/
abbrev FockExteriorCat (K : Type uK) [CommRing K] := FockExteriorObj.{uK, uA} K

/-- Canonical `FockExteriorObj` built from `ExteriorAlgebra K V`. -/
def FockExteriorObj.ofExterior {K : Type uK} [CommRing K]
    (V : Type uV) [AddCommGroup V] [Module K V] :
    FockExteriorObj.{uK, max uK uV} K where
  A := ExteriorAlgebra K V

/-- Constructive inhabitant of `FockExteriorObj` for `FockAlgebra K n_orb`. -/
def fockExteriorNucleon (K : Type uK) [CommRing K] (n_orb : ℕ) :
    FockExteriorObj K :=
  FockExteriorObj.ofExterior (Nucleon1Space K n_orb)

/-- Morphism in `FockExteriorObj K`: a unital `K`-algebra homomorphism `X.A →ₐ[K] Y.A`. -/
structure FockExteriorHom {K : Type uK} [CommRing K]
    (X Y : FockExteriorObj.{uK, uA} K) where
  toAlgHom : X.A →ₐ[K] Y.A

namespace FockExteriorHom

@[ext]
theorem ext {K : Type uK} [CommRing K]
    {X Y : FockExteriorObj.{uK, uA} K} {f g : FockExteriorHom X Y}
    (h : f.toAlgHom = g.toAlgHom) : f = g := by
  cases f
  cases g
  simp only at h
  subst h
  rfl

def id {K : Type uK} [CommRing K] (X : FockExteriorObj.{uK, uA} K) :
    FockExteriorHom X X :=
  ⟨AlgHom.id K X.A⟩

def comp {K : Type uK} [CommRing K]
    {X Y Z : FockExteriorObj.{uK, uA} K}
    (f : FockExteriorHom X Y) (g : FockExteriorHom Y Z) :
    FockExteriorHom X Z :=
  ⟨g.toAlgHom.comp f.toAlgHom⟩

end FockExteriorHom

/-- Constructive identity inhabitant of `FockExteriorHom`. -/
def fockExteriorHomId (K : Type uK) [CommRing K] (n_orb : ℕ) :
    FockExteriorHom (fockExteriorNucleon K n_orb) (fockExteriorNucleon K n_orb) :=
  FockExteriorHom.id _

instance instCategoryFockExteriorObj (K : Type uK) [CommRing K] :
    CategoryTheory.Category.{uA, max uK (uA + 1)} (FockExteriorObj.{uK, uA} K) where
  Hom X Y := FockExteriorHom X Y
  id X := FockExteriorHom.id X
  comp f g := FockExteriorHom.comp f g
  id_comp f := by
    apply FockExteriorHom.ext
    ext x
    rfl
  comp_id f := by
    apply FockExteriorHom.ext
    ext x
    rfl
  assoc f g h := by
    apply FockExteriorHom.ext
    ext x
    rfl

@[simp]
theorem FockExteriorHom.id_toAlgHom {K : Type uK} [CommRing K]
    (X : FockExteriorObj.{uK, uA} K) :
    (𝟙 X : X ⟶ X).toAlgHom = AlgHom.id K X.A := rfl

@[simp]
theorem FockExteriorHom.comp_toAlgHom {K : Type uK} [CommRing K]
    {X Y Z : FockExteriorObj.{uK, uA} K}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toAlgHom = g.toAlgHom.comp f.toAlgHom := rfl

/-- Object of the Clifford algebra category over `K`: a unital associative `K`-algebra `A`. -/
structure CliffordObj (K : Type uK) [CommRing K] where
  A : Type uA
  [ringInst : Ring A]
  [algInst : Algebra K A]

attribute [instance] CliffordObj.ringInst CliffordObj.algInst

/-- Canonical `CliffordObj` built from `CliffordAlgebra Q`. -/
def CliffordObj.ofClifford {K : Type uK} [CommRing K]
    {V : Type uV} [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) :
    CliffordObj.{uK, max uK uV} K where
  A := CliffordAlgebra Q

/-- Constructive inhabitant of `CliffordObj` over `Nucleon1Space K n_orb`. -/
def cliffordNucleonZero (K : Type uK) [CommRing K] (n_orb : ℕ) :
    CliffordObj K :=
  CliffordObj.ofClifford (0 : QuadraticForm K (Nucleon1Space K n_orb))

/-- Morphism in `CliffordObj K`: a unital `K`-algebra homomorphism `X.A →ₐ[K] Y.A`. -/
structure CliffordHom {K : Type uK} [CommRing K]
    (X Y : CliffordObj.{uK, uA} K) where
  toAlgHom : X.A →ₐ[K] Y.A

namespace CliffordHom

@[ext]
theorem ext {K : Type uK} [CommRing K]
    {X Y : CliffordObj.{uK, uA} K} {f g : CliffordHom X Y}
    (h : f.toAlgHom = g.toAlgHom) : f = g := by
  cases f
  cases g
  simp only at h
  subst h
  rfl

def id {K : Type uK} [CommRing K] (X : CliffordObj.{uK, uA} K) :
    CliffordHom X X :=
  ⟨AlgHom.id K X.A⟩

def comp {K : Type uK} [CommRing K]
    {X Y Z : CliffordObj.{uK, uA} K}
    (f : CliffordHom X Y) (g : CliffordHom Y Z) :
    CliffordHom X Z :=
  ⟨g.toAlgHom.comp f.toAlgHom⟩

end CliffordHom

/-- Constructive identity inhabitant of `CliffordHom`. -/
def cliffordHomId (K : Type uK) [CommRing K] (n_orb : ℕ) :
    CliffordHom (cliffordNucleonZero K n_orb) (cliffordNucleonZero K n_orb) :=
  CliffordHom.id _

instance instCategoryCliffordObj (K : Type uK) [CommRing K] :
    CategoryTheory.Category.{uA, max uK (uA + 1)} (CliffordObj.{uK, uA} K) where
  Hom X Y := CliffordHom X Y
  id X := CliffordHom.id X
  comp f g := CliffordHom.comp f g
  id_comp f := by
    apply CliffordHom.ext
    ext x
    rfl
  comp_id f := by
    apply CliffordHom.ext
    ext x
    rfl
  assoc f g h := by
    apply CliffordHom.ext
    ext x
    rfl

@[simp]
theorem CliffordHom.id_toAlgHom {K : Type uK} [CommRing K]
    (X : CliffordObj.{uK, uA} K) :
    (𝟙 X : X ⟶ X).toAlgHom = AlgHom.id K X.A := rfl

@[simp]
theorem CliffordHom.comp_toAlgHom {K : Type uK} [CommRing K]
    {X Y Z : CliffordObj.{uK, uA} K}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toAlgHom = g.toAlgHom.comp f.toAlgHom := rfl

end Categories

-- ============================================================================
-- Section 2: Functors & Endomorphism Lie Lift (`Γ` and `dΓ`)
-- ============================================================================

section FunctorsAndLieLift

/-- Second-quantized exterior Fock functor `SingleParticleObj K ⥤ FockExteriorObj K`
sending `V` to `ExteriorAlgebra K V` and `T : U.V →ₗ[K] W.V` to `ExteriorAlgebra.map T`
(which equals `fockGroupLift T` on endomorphisms). -/
def singleParticleToExteriorFunctor (K : Type uK) [CommRing K] :
    SingleParticleObj.{uK, uV} K ⥤ FockExteriorObj.{uK, max uK uV} K where
  obj U := FockExteriorObj.ofExterior U.V
  map f := (⟨ExteriorAlgebra.map f.toLinearMap⟩ : FockExteriorHom _ _)
  map_id U := by
    apply FockExteriorHom.ext
    change ExteriorAlgebra.map (LinearMap.id : U.V →ₗ[K] U.V) =
      AlgHom.id K (ExteriorAlgebra K U.V)
    exact ExteriorAlgebra.map_id
  map_comp f g := by
    apply FockExteriorHom.ext
    change ExteriorAlgebra.map (g.toLinearMap.comp f.toLinearMap) =
      (ExteriorAlgebra.map g.toLinearMap).comp (ExteriorAlgebra.map f.toLinearMap)
    exact (ExteriorAlgebra.map_comp_map f.toLinearMap g.toLinearMap).symm

/-- On endomorphisms of `Nucleon1Space K n_orb`, `singleParticleToExteriorFunctor`
recovers `ManyNucleonFockAlgebra.fockGroupLift`, with `map_id = fockGroupLift_one` and
`map_comp = fockGroupLift_comp`. -/
theorem singleParticleToExteriorFunctor_nucleon_eq_fockGroupLift
    (K : Type uK) [CommRing K] (n_orb : ℕ)
    (T S : Module.End K (Nucleon1Space K n_orb)) :
    let U := singleParticleNucleon K n_orb
    let fT : U ⟶ U := (⟨T⟩ : SingleParticleHom U U)
    let fS : U ⟶ U := (⟨S⟩ : SingleParticleHom U U)
    ((singleParticleToExteriorFunctor K).map fT).toAlgHom = fockGroupLift T ∧
    ((singleParticleToExteriorFunctor K).map (𝟙 U)).toAlgHom =
      fockGroupLift (1 : Module.End K (Nucleon1Space K n_orb)) ∧
    ((singleParticleToExteriorFunctor K).map (fS ≫ fT)).toAlgHom =
      (fockGroupLift T).comp (fockGroupLift S) := by
  intro U fT fS
  refine ⟨rfl, ?_, ?_⟩
  · rw [(singleParticleToExteriorFunctor K).map_id]
    exact fockGroupLift_one.symm
  · exact fockGroupLift_comp T S

/-- Clifford functor `QuadraticSpaceObj K ⥤ CliffordObj K` sending `(V, Q)` to
`CliffordAlgebra Q` and `f : Q₁ →qᵢ Q₂` to `CliffordAlgebra.map f`. -/
def singleParticleToCliffordFunctor (K : Type uK) [CommRing K] :
    QuadraticSpaceObj.{uK, uV} K ⥤ CliffordObj.{uK, max uK uV} K where
  obj U := CliffordObj.ofClifford U.Q
  map f := (⟨CliffordAlgebra.map f.toIsometry⟩ : CliffordHom _ _)
  map_id U := by
    apply CliffordHom.ext
    exact CliffordAlgebra.map_id U.Q
  map_comp f g := by
    apply CliffordHom.ext
    exact (CliffordAlgebra.map_comp_map g.toIsometry f.toIsometry).symm

/-- Specialization at `Q = 0`: `singleParticleToCliffordFunctor` on `Q = 0` matches
`ExteriorAlgebra.map` (`singleParticleToExteriorFunctor`) identically on objects and morphisms. -/
theorem singleParticleToCliffordFunctor_zero_eq_exterior (K : Type uK) [CommRing K]
    {U W : SingleParticleObj.{uK, uV} K} (f : U ⟶ W) :
    ((singleParticleToCliffordFunctor K).obj
        ((singleParticleToZeroQuadraticFunctor K).obj U)).A =
      ((singleParticleToExteriorFunctor K).obj U).A ∧
    ((singleParticleToCliffordFunctor K).map
        ((singleParticleToZeroQuadraticFunctor K).map f)).toAlgHom =
      ((singleParticleToExteriorFunctor K).map f).toAlgHom :=
  ⟨rfl, rfl⟩

/-- General Lie algebra homomorphism `dΓ : Module.End K V →ₗ⁅K⁆ Module.End K (ExteriorAlgebra K V)`
from single-particle endomorphisms to Fock-space derivations. -/
def endToFockDeriv (K : Type uK) (V : Type uV) [CommRing K] [AddCommGroup V] [Module K V] :
    Module.End K V →ₗ⁅K⁆ Module.End K (ExteriorAlgebra K V) where
  toFun := fockDerivLift
  map_add' := fockDerivLift_add
  map_smul' := fockDerivLift_smul
  map_lie' {T S} := fockDerivLift_comm T S

/-- Single-nucleon Fock derivation Lie homomorphism
`Module.End K (Nucleon1Space K n_orb) →ₗ⁅K⁆ Module.End K (FockAlgebra K n_orb)`. -/
def singleParticleEndToFockDeriv (K : Type uK) [CommRing K] (n_orb : ℕ) :
    Module.End K (Nucleon1Space K n_orb) →ₗ⁅K⁆ Module.End K (FockAlgebra K n_orb) :=
  endToFockDeriv K (Nucleon1Space K n_orb)

@[simp]
theorem singleParticleEndToFockDeriv_apply (K : Type uK) [CommRing K] (n_orb : ℕ)
    (T : Module.End K (Nucleon1Space K n_orb)) :
    singleParticleEndToFockDeriv K n_orb T = fockDerivLift T := rfl

/-- General conjugation naturality of `dΓ` under any `K`-linear equivalence
`U : V₁ ≃ₗ[K] V₂` between possibly distinct single-particle modules:
`Γ(U) ∘ dΓ(T) = dΓ(U ∘ T ∘ U⁻¹) ∘ Γ(U)`. -/
theorem exteriorMap_conj_fockDerivLift {K : Type uK} {V₁ V₂ : Type uV}
    [CommRing K] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (U : V₁ ≃ₗ[K] V₂) (T : Module.End K V₁) :
    (ExteriorAlgebra.map U.toLinearMap).toLinearMap.comp (endToFockDeriv K V₁ T) =
      (endToFockDeriv K V₂ (U.toLinearMap ∘ₗ T ∘ₗ U.symm.toLinearMap)).comp
        (ExteriorAlgebra.map U.toLinearMap).toLinearMap := by
  have hUU : ∀ w : ExteriorAlgebra K V₂,
      ExteriorAlgebra.map U.toLinearMap (ExteriorAlgebra.map U.symm.toLinearMap w) = w := by
    intro w
    have hcomp : (ExteriorAlgebra.map U.toLinearMap).comp
        (ExteriorAlgebra.map U.symm.toLinearMap) = AlgHom.id K (ExteriorAlgebra K V₂) := by
      rw [ExteriorAlgebra.map_comp_map]
      have hlin : U.toLinearMap.comp U.symm.toLinearMap = LinearMap.id := by
        apply LinearMap.ext
        intro z
        simp
      rw [hlin, ExteriorAlgebra.map_id]
    exact DFunLike.congr_fun hcomp w
  have hconj :
      ((ExteriorAlgebra.map U.toLinearMap).toLinearMap.comp (fockDerivLift T)).comp
          (ExteriorAlgebra.map U.symm.toLinearMap).toLinearMap =
        fockDerivLift (U.toLinearMap ∘ₗ T ∘ₗ U.symm.toLinearMap) := by
    apply InfoGeometry.CliffordExteriorLift.exteriorLift_eq_of_generator_recursion
    · intro r
      simp [fockDerivLift]
    · intro v x
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, fockDerivLift,
        map_mul, ExteriorAlgebra.map_apply_ι,
        InfoGeometry.CliffordExteriorLift.exteriorLift_even_derivation,
        InfoGeometry.CliffordExteriorLift.exteriorLift_ι, map_add]
      rw [hUU x]
      have huv : U.toLinearMap (U.symm.toLinearMap v) = v := U.apply_symm_apply v
      rw [huv]
  apply LinearMap.ext
  intro x
  have hsymm : ExteriorAlgebra.map U.symm.toLinearMap (ExteriorAlgebra.map U.toLinearMap x) = x := by
    have hcomp : (ExteriorAlgebra.map U.symm.toLinearMap).comp
        (ExteriorAlgebra.map U.toLinearMap) = AlgHom.id K (ExteriorAlgebra K V₁) := by
      rw [ExteriorAlgebra.map_comp_map]
      have hlin : U.symm.toLinearMap.comp U.toLinearMap = LinearMap.id := by
        apply LinearMap.ext
        intro z
        simp
      rw [hlin, ExteriorAlgebra.map_id]
    exact DFunLike.congr_fun hcomp x
  have hx := LinearMap.congr_fun hconj (ExteriorAlgebra.map U.toLinearMap x)
  simpa only [endToFockDeriv, LieHom.coe_mk, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    hsymm] using hx

/-- Specialization of conjugation naturality on `Nucleon1Space K n_orb` directly using
`ManyNucleonFockAlgebra.fockGroupLift_conj_fockDerivLift`. -/
theorem singleParticle_conj_fockDerivLift {K : Type uK} [CommRing K] {n_orb : ℕ}
    (U : Nucleon1Space K n_orb ≃ₗ[K] Nucleon1Space K n_orb)
    (T : Module.End K (Nucleon1Space K n_orb)) :
    (fockGroupLift U.toLinearMap).toLinearMap.comp (singleParticleEndToFockDeriv K n_orb T) =
      (singleParticleEndToFockDeriv K n_orb (U.toLinearMap ∘ₗ T ∘ₗ U.symm.toLinearMap)).comp
        (fockGroupLift U.toLinearMap).toLinearMap :=
  fockGroupLift_conj_fockDerivLift U T

end FunctorsAndLieLift

-- ============================================================================
-- Section 3: Second-Quantized Functorial Lifts (Reusing Existing Owners)
-- ============================================================================

section SecondQuantizedLifts

-- 3.1 Spin & Isospin Commutativity + Casimir Transport

/-- **Second-Quantized Spin–Isospin Commutativity:**
The `singleParticleEndToFockDeriv` lifts of pure spin (`liftSpinAlg S`) and pure isospin
(`liftIsospinAlg T`) commute as Fock operators and have zero Lie bracket in
`Module.End K (FockAlgebra K n_orb)`. -/
theorem fock_lift_spin_comm_isospin {K : Type uK} [CommRing K] {n_orb : ℕ}
    (S T : Matrix (Fin 2) (Fin 2) K) :
    singleParticleEndToFockDeriv K n_orb (toEnd1 (liftSpinAlg S)) *
        singleParticleEndToFockDeriv K n_orb (toEnd1 (liftIsospinAlg T)) =
      singleParticleEndToFockDeriv K n_orb (toEnd1 (liftIsospinAlg T)) *
        singleParticleEndToFockDeriv K n_orb (toEnd1 (liftSpinAlg S)) ∧
    ⁅singleParticleEndToFockDeriv K n_orb (toEnd1 (liftSpinAlg S)),
      singleParticleEndToFockDeriv K n_orb (toEnd1 (liftIsospinAlg T))⁆ = 0 := by
  have hcomm : singleParticleEndToFockDeriv K n_orb (toEnd1 (liftSpinAlg S)) *
      singleParticleEndToFockDeriv K n_orb (toEnd1 (liftIsospinAlg T)) =
    singleParticleEndToFockDeriv K n_orb (toEnd1 (liftIsospinAlg T)) *
      singleParticleEndToFockDeriv K n_orb (toEnd1 (liftSpinAlg S)) := by
    simpa [singleParticleEndToFockDeriv_apply] using fockSpin_comm_fockIsospin (n_orb := n_orb) S T
  refine ⟨hcomm, ?_⟩
  rw [Ring.lie_def, hcomm, sub_self]

/-- Helper: inverting conjugation by `U : V ≃ₗ[K] V` inside `Module.End K (ExteriorAlgebra K V)`. -/
private theorem fockGroupLift_conj_eq {K : Type uK} {V : Type uV}
    [CommRing K] [AddCommGroup V] [Module K V]
    (U : V ≃ₗ[K] V) (T : Module.End K V) :
    (fockGroupLift U.toLinearMap).toLinearMap * fockDerivLift T *
        (fockGroupLift U.symm.toLinearMap).toLinearMap =
      fockDerivLift (U.toLinearMap * T * U.symm.toLinearMap) := by
  have h := fockGroupLift_conj_fockDerivLift U T
  have hUU : (fockGroupLift U.toLinearMap).toLinearMap *
      (fockGroupLift U.symm.toLinearMap).toLinearMap = 1 := by
    apply LinearMap.ext
    intro x
    have hcomp : (fockGroupLift U.toLinearMap).comp (fockGroupLift U.symm.toLinearMap) =
        AlgHom.id K (ExteriorAlgebra K V) := by
      rw [(fockGroupLift_comp U.toLinearMap U.symm.toLinearMap).symm]
      have hid : U.toLinearMap.comp U.symm.toLinearMap = LinearMap.id := by
        apply LinearMap.ext
        intro z; simp
      rw [hid, fockGroupLift_one]
    exact AlgHom.congr_fun hcomp x
  have h' : (fockGroupLift U.toLinearMap).toLinearMap * fockDerivLift T =
      fockDerivLift (U.toLinearMap * T * U.symm.toLinearMap) *
        (fockGroupLift U.toLinearMap).toLinearMap := h
  calc (fockGroupLift U.toLinearMap).toLinearMap * fockDerivLift T *
        (fockGroupLift U.symm.toLinearMap).toLinearMap
      = fockDerivLift (U.toLinearMap * T * U.symm.toLinearMap) *
          ((fockGroupLift U.toLinearMap).toLinearMap *
            (fockGroupLift U.symm.toLinearMap).toLinearMap) := by
          rw [h', mul_assoc]
    _ = fockDerivLift (U.toLinearMap * T * U.symm.toLinearMap) := by
          rw [hUU, mul_one]

/-- Conjugation by `fockGroupLift U` transports both `fockSpinCasimir` and `fockIsospinCasimir`
to the Casimir of the conjugated generators and preserves the Casimir–generator commutation
laws from `fockSpinCasimir_comm_gens` and `fockIsospinCasimir_comm_gens`. -/
theorem fockCasimir_conj_transport {n_orb : ℕ}
    (U : Nucleon1Space ℂ n_orb ≃ₗ[ℂ] Nucleon1Space ℂ n_orb) :
    let ΓU := (fockGroupLift U.toLinearMap).toLinearMap
    let ΓU_inv := (fockGroupLift U.symm.toLinearMap).toLinearMap
    (ΓU * fockSpinCasimir n_orb * ΓU_inv =
      ∑ a : Fin 3,
        fockDerivLift (U.toLinearMap * toEnd1 (wignerSU4Spin (n_orb := n_orb) a) *
            U.symm.toLinearMap) *
          fockDerivLift (U.toLinearMap * toEnd1 (wignerSU4Spin (n_orb := n_orb) a) *
            U.symm.toLinearMap)) ∧
    (ΓU * fockIsospinCasimir n_orb * ΓU_inv =
      ∑ b : Fin 3,
        fockDerivLift (U.toLinearMap * toEnd1 (wignerSU4Isospin (n_orb := n_orb) b) *
            U.symm.toLinearMap) *
          fockDerivLift (U.toLinearMap * toEnd1 (wignerSU4Isospin (n_orb := n_orb) b) *
            U.symm.toLinearMap)) ∧
    (∀ a : Fin 3,
      (ΓU * fockSpinCasimir n_orb * ΓU_inv) *
          fockDerivLift (U.toLinearMap * toEnd1 (wignerSU4Spin (n_orb := n_orb) a) *
            U.symm.toLinearMap) -
        fockDerivLift (U.toLinearMap * toEnd1 (wignerSU4Spin (n_orb := n_orb) a) *
            U.symm.toLinearMap) *
          (ΓU * fockSpinCasimir n_orb * ΓU_inv) = 0) ∧
    (∀ b : Fin 3,
      (ΓU * fockIsospinCasimir n_orb * ΓU_inv) *
          fockDerivLift (U.toLinearMap * toEnd1 (wignerSU4Isospin (n_orb := n_orb) b) *
            U.symm.toLinearMap) -
        fockDerivLift (U.toLinearMap * toEnd1 (wignerSU4Isospin (n_orb := n_orb) b) *
            U.symm.toLinearMap) *
          (ΓU * fockIsospinCasimir n_orb * ΓU_inv) = 0) := by
  intro ΓU ΓU_inv
  have hinv : ΓU_inv * ΓU = 1 := by
    apply LinearMap.ext
    intro x
    have hcomp : (fockGroupLift U.symm.toLinearMap).comp (fockGroupLift U.toLinearMap) =
        AlgHom.id ℂ (FockAlgebra ℂ n_orb) := by
      rw [(fockGroupLift_comp U.symm.toLinearMap U.toLinearMap).symm]
      have hid : U.symm.toLinearMap.comp U.toLinearMap = LinearMap.id := by
        apply LinearMap.ext
        intro z; simp
      rw [hid, fockGroupLift_one]
    exact AlgHom.congr_fun hcomp x
  have hsq_conj : ∀ T : Module.End ℂ (Nucleon1Space ℂ n_orb),
      ΓU * (fockDerivLift T * fockDerivLift T) * ΓU_inv =
        fockDerivLift (U.toLinearMap * T * U.symm.toLinearMap) *
          fockDerivLift (U.toLinearMap * T * U.symm.toLinearMap) := by
    intro T
    calc ΓU * (fockDerivLift T * fockDerivLift T) * ΓU_inv
        = (ΓU * fockDerivLift T) * (1 * fockDerivLift T * ΓU_inv) := by
          rw [one_mul]; noncomm_ring
      _ = (ΓU * fockDerivLift T) * ((ΓU_inv * ΓU) * fockDerivLift T * ΓU_inv) := by
          rw [hinv]
      _ = (ΓU * fockDerivLift T * ΓU_inv) * (ΓU * fockDerivLift T * ΓU_inv) := by
          noncomm_ring
      _ = fockDerivLift (U.toLinearMap * T * U.symm.toLinearMap) *
            fockDerivLift (U.toLinearMap * T * U.symm.toLinearMap) := by
          rw [fockGroupLift_conj_eq]
  have hspin : ΓU * fockSpinCasimir n_orb * ΓU_inv =
      ∑ a : Fin 3,
        fockDerivLift (U.toLinearMap * toEnd1 (wignerSU4Spin (n_orb := n_orb) a) *
            U.symm.toLinearMap) *
          fockDerivLift (U.toLinearMap * toEnd1 (wignerSU4Spin (n_orb := n_orb) a) *
            U.symm.toLinearMap) := by
    unfold fockSpinCasimir
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => hsq_conj _
  have hiso : ΓU * fockIsospinCasimir n_orb * ΓU_inv =
      ∑ b : Fin 3,
        fockDerivLift (U.toLinearMap * toEnd1 (wignerSU4Isospin (n_orb := n_orb) b) *
            U.symm.toLinearMap) *
          fockDerivLift (U.toLinearMap * toEnd1 (wignerSU4Isospin (n_orb := n_orb) b) *
            U.symm.toLinearMap) := by
    unfold fockIsospinCasimir
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => hsq_conj _
  have hsc := fockSpinCasimir_comm_gens n_orb
  have hic := fockIsospinCasimir_comm_gens n_orb
  refine ⟨hspin, hiso, ?_, ?_⟩
  · intro a
    have hcomm0 : fockSpinCasimir n_orb * fockDerivLift (toEnd1 (wignerSU4Spin (n_orb := n_orb) a)) =
        fockDerivLift (toEnd1 (wignerSU4Spin (n_orb := n_orb) a)) * fockSpinCasimir n_orb := by
      apply sub_eq_zero.mp
      fin_cases a
      · exact hsc.2.2.2.1
      · exact hsc.2.2.2.2.1
      · exact hsc.2.2.2.2.2
    rw [← fockGroupLift_conj_eq]
    have hmul : (ΓU * fockSpinCasimir n_orb * ΓU_inv) *
          (ΓU * fockDerivLift (toEnd1 (wignerSU4Spin a)) * ΓU_inv) =
        (ΓU * fockDerivLift (toEnd1 (wignerSU4Spin a)) * ΓU_inv) *
          (ΓU * fockSpinCasimir n_orb * ΓU_inv) := by
      calc (ΓU * fockSpinCasimir n_orb * ΓU_inv) *
            (ΓU * fockDerivLift (toEnd1 (wignerSU4Spin a)) * ΓU_inv)
          = ΓU * (fockSpinCasimir n_orb * (ΓU_inv * ΓU) *
              fockDerivLift (toEnd1 (wignerSU4Spin a))) * ΓU_inv := by noncomm_ring
        _ = ΓU * (fockSpinCasimir n_orb * fockDerivLift (toEnd1 (wignerSU4Spin a))) * ΓU_inv := by
            rw [hinv, mul_one]
        _ = ΓU * (fockDerivLift (toEnd1 (wignerSU4Spin a)) * fockSpinCasimir n_orb) * ΓU_inv := by
            rw [hcomm0]
        _ = ΓU * (fockDerivLift (toEnd1 (wignerSU4Spin a)) * (ΓU_inv * ΓU) *
              fockSpinCasimir n_orb) * ΓU_inv := by rw [hinv, mul_one]
        _ = (ΓU * fockDerivLift (toEnd1 (wignerSU4Spin a)) * ΓU_inv) *
              (ΓU * fockSpinCasimir n_orb * ΓU_inv) := by noncomm_ring
    exact sub_eq_zero.mpr hmul
  · intro b
    have hcomm0 : fockIsospinCasimir n_orb *
          fockDerivLift (toEnd1 (wignerSU4Isospin (n_orb := n_orb) b)) =
        fockDerivLift (toEnd1 (wignerSU4Isospin (n_orb := n_orb) b)) *
          fockIsospinCasimir n_orb := by
      apply sub_eq_zero.mp
      fin_cases b
      · exact hic.2.2.2.1
      · exact hic.2.2.2.2.1
      · exact hic.2.2.2.2.2
    rw [← fockGroupLift_conj_eq]
    have hmul : (ΓU * fockIsospinCasimir n_orb * ΓU_inv) *
          (ΓU * fockDerivLift (toEnd1 (wignerSU4Isospin b)) * ΓU_inv) =
        (ΓU * fockDerivLift (toEnd1 (wignerSU4Isospin b)) * ΓU_inv) *
          (ΓU * fockIsospinCasimir n_orb * ΓU_inv) := by
      calc (ΓU * fockIsospinCasimir n_orb * ΓU_inv) *
            (ΓU * fockDerivLift (toEnd1 (wignerSU4Isospin b)) * ΓU_inv)
          = ΓU * (fockIsospinCasimir n_orb * (ΓU_inv * ΓU) *
              fockDerivLift (toEnd1 (wignerSU4Isospin b))) * ΓU_inv := by noncomm_ring
        _ = ΓU * (fockIsospinCasimir n_orb * fockDerivLift (toEnd1 (wignerSU4Isospin b))) *
              ΓU_inv := by rw [hinv, mul_one]
        _ = ΓU * (fockDerivLift (toEnd1 (wignerSU4Isospin b)) * fockIsospinCasimir n_orb) *
              ΓU_inv := by rw [hcomm0]
        _ = ΓU * (fockDerivLift (toEnd1 (wignerSU4Isospin b)) * (ΓU_inv * ΓU) *
              fockIsospinCasimir n_orb) * ΓU_inv := by rw [hinv, mul_one]
        _ = (ΓU * fockDerivLift (toEnd1 (wignerSU4Isospin b)) * ΓU_inv) *
              (ΓU * fockIsospinCasimir n_orb * ΓU_inv) := by noncomm_ring
    exact sub_eq_zero.mpr hmul

/-- Any invertible orbital matrix `O` (`O * O_inv = 1 ∧ O_inv * O = 1`) induces a
Fock unitary/group lift `fockGroupLift` commuting strictly with both `fockSpinCasimir` and
`fockIsospinCasimir`. -/
theorem fockOrbitalEquiv_comm_fockCasimirs {n_orb : ℕ}
    (O O_inv : Matrix (Fin n_orb) (Fin n_orb) ℂ)
    (hL : O_inv * O = 1) (hR : O * O_inv = 1) :
    let U : Nucleon1Space ℂ n_orb ≃ₗ[ℂ] Nucleon1Space ℂ n_orb :=
      { toEnd1 (liftOrbitalAlg O) with
        invFun := toEnd1 (liftOrbitalAlg O_inv)
        left_inv := fun v => by
          change (toEnd1 (liftOrbitalAlg O_inv) * toEnd1 (liftOrbitalAlg O)) v = v
          rw [← map_mul, ← map_mul, hL, map_one, map_one]
          rfl
        right_inv := fun v => by
          change (toEnd1 (liftOrbitalAlg O) * toEnd1 (liftOrbitalAlg O_inv)) v = v
          rw [← map_mul, ← map_mul, hR, map_one, map_one]
          rfl }
    (fockGroupLift U.toLinearMap).toLinearMap * fockSpinCasimir n_orb =
      fockSpinCasimir n_orb * (fockGroupLift U.toLinearMap).toLinearMap ∧
    (fockGroupLift U.toLinearMap).toLinearMap * fockIsospinCasimir n_orb =
      fockIsospinCasimir n_orb * (fockGroupLift U.toLinearMap).toLinearMap := by
  intro U
  have htr := fockCasimir_conj_transport U
  have hinv_l : (fockGroupLift U.symm.toLinearMap).toLinearMap *
      (fockGroupLift U.toLinearMap).toLinearMap = 1 := by
    apply LinearMap.ext
    intro x
    have hcomp : (fockGroupLift U.symm.toLinearMap).comp (fockGroupLift U.toLinearMap) =
        AlgHom.id ℂ (FockAlgebra ℂ n_orb) := by
      rw [(fockGroupLift_comp U.symm.toLinearMap U.toLinearMap).symm]
      have hid : U.symm.toLinearMap.comp U.toLinearMap = LinearMap.id := by
        apply LinearMap.ext
        intro z; simp
      rw [hid, fockGroupLift_one]
    exact AlgHom.congr_fun hcomp x
  have hU_spin : ∀ a : Fin 3,
      U.toLinearMap * toEnd1 (wignerSU4Spin (n_orb := n_orb) a) * U.symm.toLinearMap =
        toEnd1 (wignerSU4Spin (n_orb := n_orb) a) := by
    intro a
    change toEnd1 (liftOrbitalAlg O) * toEnd1 (wignerSU4Spin a) * toEnd1 (liftOrbitalAlg O_inv) = _
    unfold wignerSU4Spin
    rw [map_smul, mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul,
      liftOrbitalAlg_comm_liftSpinAlg, mul_assoc, ← map_mul (liftOrbitalAlg (K := ℂ) (n_orb := n_orb)),
      hR, map_one, mul_one]
  have hU_iso : ∀ b : Fin 3,
      U.toLinearMap * toEnd1 (wignerSU4Isospin (n_orb := n_orb) b) * U.symm.toLinearMap =
        toEnd1 (wignerSU4Isospin (n_orb := n_orb) b) := by
    intro b
    change toEnd1 (liftOrbitalAlg O) * toEnd1 (wignerSU4Isospin b) *
      toEnd1 (liftOrbitalAlg O_inv) = _
    unfold wignerSU4Isospin
    rw [map_smul, mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul,
      liftOrbitalAlg_comm_liftIsospinAlg, mul_assoc,
      ← map_mul (liftOrbitalAlg (K := ℂ) (n_orb := n_orb)), hR, map_one, mul_one]
  have hconj_spin : (fockGroupLift U.toLinearMap).toLinearMap * fockSpinCasimir n_orb *
      (fockGroupLift U.symm.toLinearMap).toLinearMap = fockSpinCasimir n_orb := by
    rw [htr.1]
    unfold fockSpinCasimir
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hU_spin a]
  have hconj_iso : (fockGroupLift U.toLinearMap).toLinearMap * fockIsospinCasimir n_orb *
      (fockGroupLift U.symm.toLinearMap).toLinearMap = fockIsospinCasimir n_orb := by
    rw [htr.2.1]
    unfold fockIsospinCasimir
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hU_iso b]
  refine ⟨?_, ?_⟩
  · calc (fockGroupLift U.toLinearMap).toLinearMap * fockSpinCasimir n_orb
        = ((fockGroupLift U.toLinearMap).toLinearMap * fockSpinCasimir n_orb *
            (fockGroupLift U.symm.toLinearMap).toLinearMap) *
            (fockGroupLift U.toLinearMap).toLinearMap := by
          rw [mul_assoc _ _ (fockGroupLift U.toLinearMap).toLinearMap, hinv_l, mul_one]
      _ = fockSpinCasimir n_orb * (fockGroupLift U.toLinearMap).toLinearMap := by
          rw [hconj_spin]
  · calc (fockGroupLift U.toLinearMap).toLinearMap * fockIsospinCasimir n_orb
        = ((fockGroupLift U.toLinearMap).toLinearMap * fockIsospinCasimir n_orb *
            (fockGroupLift U.symm.toLinearMap).toLinearMap) *
            (fockGroupLift U.toLinearMap).toLinearMap := by
          rw [mul_assoc _ _ (fockGroupLift U.toLinearMap).toLinearMap, hinv_l, mul_one]
      _ = fockIsospinCasimir n_orb * (fockGroupLift U.toLinearMap).toLinearMap := by
          rw [hconj_iso]

-- 3.2 Particle–Hole Conjugation `𝒞_{ph}` Lift

/-- Linear equivalence induced by the shell-model particle–hole involution
`𝒞_{ph} = phRefInvolution P_ref = 2 * P_ref - 1` whenever `P_ref² = P_ref`. -/
def phRefEquiv {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (P_ref : Module.End K V) (hP : P_ref * P_ref = P_ref) :
    V ≃ₗ[K] V :=
  LinearEquiv.ofLinearMap (phRefInvolution P_ref) (phRefInvolution P_ref)
    (phRefInvolution_sq hP) (phRefInvolution_sq hP)

/-- **Second-Quantized Particle–Hole Involution Lift `Γ(𝒞_{ph})`:**
For any filled-shell projector `P_ref : Module.End K (Nucleon1Space K n_orb)` (`P_ref² = P_ref`),
lifting `𝒞_{ph} := phRefInvolution P_ref` via `fockGroupLift` satisfies:
1. `(Γ(𝒞_{ph}))² = id` on `FockAlgebra K n_orb` and on every `FiniteParticleSector K n_orb A`;
2. `dΓ` conjugation naturality `Γ(𝒞_{ph}) ∘ dΓ(T) = dΓ(𝒞_{ph} ∘ T ∘ 𝒞_{ph}) ∘ Γ(𝒞_{ph})`;
3. Exact commutation `Γ(𝒞_{ph}) ∘ dΓ(T) = dΓ(T) ∘ Γ(𝒞_{ph})` whenever `[P_ref, T] = 0`. -/
theorem fock_phRefInvolution_lift {K : Type uK} [CommRing K] {n_orb : ℕ}
    (P_ref : Module.End K (Nucleon1Space K n_orb))
    (hP : P_ref * P_ref = P_ref)
    (T : Module.End K (Nucleon1Space K n_orb)) (A : ℕ) :
    let C_ph := phRefInvolution P_ref
    let Γ_ph := fockGroupLift C_ph
    (Γ_ph.comp Γ_ph = AlgHom.id K (FockAlgebra K n_orb)) ∧
    (finiteParticleLift A C_ph * finiteParticleLift A C_ph = 1) ∧
    (Γ_ph.toLinearMap.comp (fockDerivLift T) =
      (fockDerivLift (C_ph ∘ₗ T ∘ₗ C_ph)).comp Γ_ph.toLinearMap) ∧
    (P_ref * T = T * P_ref →
      Γ_ph.toLinearMap.comp (fockDerivLift T) = (fockDerivLift T).comp Γ_ph.toLinearMap) := by
  intro C_ph Γ_ph
  have hsq : C_ph * C_ph = 1 := phRefInvolution_sq hP
  have hcomp_id : C_ph.comp C_ph = LinearMap.id := hsq
  have hΓ_sq : Γ_ph.comp Γ_ph = AlgHom.id K (FockAlgebra K n_orb) := by
    dsimp [Γ_ph]
    rw [(fockGroupLift_comp C_ph C_ph).symm, hcomp_id, fockGroupLift_one]
  have hfin_sq : finiteParticleLift A C_ph * finiteParticleLift A C_ph = 1 := by
    change (finiteParticleLift A C_ph).comp (finiteParticleLift A C_ph) = 1
    rw [← finiteParticleLift_comp, hcomp_id, ← Module.End.one_eq_id, finiteParticleLift_one]
  have hconj : Γ_ph.toLinearMap.comp (fockDerivLift T) =
      (fockDerivLift (C_ph ∘ₗ T ∘ₗ C_ph)).comp Γ_ph.toLinearMap := by
    simpa [Γ_ph, C_ph, phRefEquiv] using fockGroupLift_conj_fockDerivLift (phRefEquiv P_ref hP) T
  refine ⟨hΓ_sq, hfin_sq, hconj, ?_⟩
  intro hcomm
  have hC_comm : C_ph * T = T * C_ph := by
    simp only [C_ph, phRefInvolution, two_mul, sub_mul, mul_sub, add_mul, mul_add,
      one_mul, mul_one, hcomm]
  have hconj_id : C_ph ∘ₗ T ∘ₗ C_ph = T := by
    change C_ph * T * C_ph = T
    calc C_ph * T * C_ph = T * (C_ph * C_ph) := by rw [hC_comm, mul_assoc]
      _ = T := by rw [hsq, mul_one]
  rw [hconj, hconj_id]

/-- Connecting `phRefInvolution1` (single-nucleon matrix form from `ManyNucleonFockAlgebra`)
with `phRefInvolution` under `toEnd1`: `toEnd1 (phRefInvolution1 S_ref) = phRefInvolution (toEnd1 (refProjector S_ref))`. -/
theorem toEnd1_phRefInvolution1_eq {K : Type uK} [CommRing K] {n_orb : ℕ}
    (S_ref : Finset (Nucleon1Idx n_orb)) :
    toEnd1 (phRefInvolution1 (K := K) S_ref) =
      phRefInvolution (toEnd1 (refProjector (K := K) S_ref)) ∧
    toEnd1 (refProjector (K := K) S_ref) * toEnd1 (refProjector (K := K) S_ref) =
      toEnd1 (refProjector (K := K) S_ref) := by
  refine ⟨?_, ?_⟩
  · unfold phRefInvolution1 phRefInvolution
    rw [two_mul, two_mul, map_sub, map_add, map_one]
  · rw [← map_mul, refProjector_sq]

-- 3.3 Tensor & Isovector Selection Rules

/-- **Second-Quantized Isovector (`ΔT = 1`) Selection Rule on `FockAlgebra` / `FiniteParticleSector`:**
For any bilinear pairing `B` on `ExteriorAlgebra K V` with respect to which the isospin
generator `dΓ(T₁)` is symmetric (`∀ x y, B (dΓ(T₁) x) y = B x (dΓ(T₁) y)`), any
isovector commutator operator `dΓ([T₁, A]) = [dΓ(T₁), dΓ(A)]` has identically
vanishing matrix elements between `T = 0` states (`dΓ(T₁) ψ_i = 0`, `dΓ(T₁) ψ_f = 0`). -/
theorem fockDerivLift_isovector_selection {K : Type uK} {V : Type uV}
    [CommRing K] [AddCommGroup V] [Module K V]
    (B : ExteriorAlgebra K V →ₗ[K] ExteriorAlgebra K V →ₗ[K] K)
    (T₁ A : Module.End K V)
    (hT₁_symm : ∀ x y : ExteriorAlgebra K V, B (fockDerivLift T₁ x) y = B x (fockDerivLift T₁ y))
    (ψ_i ψ_f : ExteriorAlgebra K V)
    (hi : fockDerivLift T₁ ψ_i = 0)
    (hf : fockDerivLift T₁ ψ_f = 0) :
    B ψ_f (fockDerivLift (T₁.comp A - A.comp T₁) ψ_i) = 0 := by
  rw [fockDerivLift_comm, LinearMap.sub_apply]
  change B ψ_f (fockDerivLift T₁ (fockDerivLift A ψ_i) - fockDerivLift A (fockDerivLift T₁ ψ_i)) = 0
  rw [map_sub, ← hT₁_symm ψ_f (fockDerivLift A ψ_i), hf, map_zero, LinearMap.zero_apply,
    hi, map_zero, map_zero, sub_self]

/-- **Unified `s`-Wave Antisymmetry, Pair-Channel Symmetry, Isovector `E1` Selection, and
Second-Quantized Pauli Blocking Theorem:**
Synthesizes across `ManyNucleonFockSymmetryBridge` and `NeutronStabilizationPauliCartanBridge`:
1. `(L=0)` `s`-wave spin–isospin dichotomy (`(S=1, T=0)` deuteron vs. `(S=0, T=1)` diproton/dineutron)
   and orbital-exchange symmetry of `pairCreationS0T1_pp` and `pairCreationS1T0_deut` in `fockRealCAR`;
2. Matrix-level `isovector_e1_forbidden_between_t0_states` and Fock-level
   `fockDerivLift_isovector_selection`;
3. `pauli_blocking_annihilates` lifted to both `FiniteParticleSector K n_orb A` (via
   `finiteParticleLift`) and the full `FockAlgebra K n_orb` (via `fockGroupLift`). -/
theorem fock_s_wave_and_isovector_selection {K : Type uK} [CommRing K] {n_orb : ℕ}
    (A_part : ℕ)
    {ε_S ε_T : Int} (hS : ε_S = 1 ∨ ε_S = -1) (hT : ε_T = 1 ∨ ε_T = -1)
    (h_anti : (1 : Int) * ε_S * ε_T = -1)
    (o₁ o₂ : Fin n_orb)
    {m : ℕ} (T₁_mat E₁_mat : Matrix (Fin m) (Fin m) ℝ)
    (hT_symm : T₁_mat.transpose = T₁_mat)
    (ψ_i ψ_f : Fin m → ℝ) (hi : T₁_mat *ᵥ ψ_i = 0) (hf : T₁_mat *ᵥ ψ_f = 0)
    (R_p R_n : Module.End K (Nucleon1Space K n_orb))
    (hRp : R_p * R_p = R_p)
    (O_sec : Module.End K (FiniteParticleSector K n_orb A_part))
    (hocc_sec : finiteParticleLift A_part R_p * O_sec = O_sec)
    (O_fock : Module.End K (FockAlgebra K n_orb))
    (hocc_fock : (fockGroupLift R_p).toLinearMap * O_fock = O_fock) :
    ((ε_S = 1 ∧ ε_T = -1) ∨ (ε_S = -1 ∧ ε_T = 1)) ∧
    (pairCreationS0T1_pp (fockRealCAR n_orb) o₂ o₁ =
        pairCreationS0T1_pp (fockRealCAR n_orb) o₁ o₂ ∧
      pairCreationS1T0_deut (fockRealCAR n_orb) o₂ o₁ =
        pairCreationS1T0_deut (fockRealCAR n_orb) o₁ o₂) ∧
    (dotProduct ψ_f ((T₁_mat * E₁_mat - E₁_mat * T₁_mat) *ᵥ ψ_i) = 0) ∧
    ((1 - finiteParticleLift A_part R_p) * O_sec * finiteParticleLift A_part R_n = 0) ∧
    ((1 - (fockGroupLift R_p).toLinearMap) * O_fock * (fockGroupLift R_n).toLinearMap = 0) := by
  have hRp_sec : finiteParticleLift A_part R_p * finiteParticleLift A_part R_p =
      finiteParticleLift A_part R_p := by
    change (finiteParticleLift A_part R_p).comp (finiteParticleLift A_part R_p) = _
    rw [← finiteParticleLift_comp]
    exact congrArg (finiteParticleLift A_part) hRp
  have hRp_fock : (fockGroupLift R_p).toLinearMap * (fockGroupLift R_p).toLinearMap =
      (fockGroupLift R_p).toLinearMap := by
    apply LinearMap.ext
    intro x
    have hcomp : (fockGroupLift R_p).comp (fockGroupLift R_p) = fockGroupLift R_p := by
      rw [(fockGroupLift_comp R_p R_p).symm]
      exact congrArg fockGroupLift hRp
    exact AlgHom.congr_fun hcomp x
  exact ⟨s_wave_antisym_dichotomy hS hT h_anti,
    pairCreation_channels_orbital_symmetric (fockRealCAR n_orb) o₁ o₂,
    isovector_e1_forbidden_between_t0_states T₁_mat E₁_mat hT_symm ψ_i ψ_f hi hf,
    pauli_blocking_annihilates (R_n := finiteParticleLift A_part R_n) hRp_sec hocc_sec,
    pauli_blocking_annihilates (R_n := (fockGroupLift R_n).toLinearMap) hRp_fock hocc_fock⟩

end SecondQuantizedLifts

-- ============================================================================
-- Section 4: Non-Commutativity Witnesses & Axiom Audits
-- ============================================================================

section NonCommutativityAndAxioms

/-- Explicit non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem fin2_real_matrix_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  matrix_fin2_real_noncomm

/-- Explicit non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem fin2_complex_matrix_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  matrix_fin2_complex_noncomm

/-- Explicit non-commutativity witness in `Module.End ℂ (FockAlgebra ℂ n_orb)`
for `n_orb > 0`: the lifted spin operators `dΓ(S_x)` and `dΓ(S_z)` do not commute. -/
theorem fockDerivLift_spin_noncomm {n_orb : ℕ} (hn : 0 < n_orb) :
    let S_x := toEnd1 (liftSpinAlg (n_orb := n_orb) !![(0 : ℂ), 1; 1, 0])
    let S_z := toEnd1 (liftSpinAlg (n_orb := n_orb) !![(1 : ℂ), 0; 0, -1])
    singleParticleEndToFockDeriv ℂ n_orb S_x * singleParticleEndToFockDeriv ℂ n_orb S_z ≠
      singleParticleEndToFockDeriv ℂ n_orb S_z * singleParticleEndToFockDeriv ℂ n_orb S_x := by
  intro S_x S_z h
  have hcomm := fockDerivLift_comm S_x S_z
  change fockDerivLift (S_x.comp S_z - S_z.comp S_x) =
      singleParticleEndToFockDeriv ℂ n_orb S_x * singleParticleEndToFockDeriv ℂ n_orb S_z -
      singleParticleEndToFockDeriv ℂ n_orb S_z * singleParticleEndToFockDeriv ℂ n_orb S_x at hcomm
  rw [h, sub_self] at hcomm
  let idx0 : Nucleon1Idx n_orb := (⟨0, hn⟩, 0, 0)
  let idx1 : Nucleon1Idx n_orb := (⟨0, hn⟩, 1, 0)
  let e0 : Nucleon1Space ℂ n_orb := Pi.single idx0 1
  have hv := LinearMap.congr_fun hcomm (ι ℂ e0)
  rw [fockDerivLift, InfoGeometry.CliffordExteriorLift.exteriorLift_ι, LinearMap.zero_apply] at hv
  have hmat : S_x.comp S_z - S_z.comp S_x =
      toEnd1 (liftSpinAlg (n_orb := n_orb) !![(0 : ℂ), -2; 2, 0]) := by
    change S_x * S_z - S_z * S_x = _
    dsimp [S_x, S_z]
    rw [← map_mul (toEnd1 (K := ℂ) (n_orb := n_orb)),
      ← map_mul (toEnd1 (K := ℂ) (n_orb := n_orb)),
      ← map_sub (toEnd1 (K := ℂ) (n_orb := n_orb)),
      ← map_mul (liftSpinAlg (K := ℂ) (n_orb := n_orb)),
      ← map_mul (liftSpinAlg (K := ℂ) (n_orb := n_orb)),
      ← map_sub (liftSpinAlg (K := ℂ) (n_orb := n_orb))]
    congr 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [hmat] at hv
  let f : Nucleon1Space ℂ n_orb →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun v => v idx1 • !![(0 : ℂ), 1; 0, 0]
      map_add' := fun u v => by simp [Pi.add_apply, add_smul]
      map_smul' := fun k v => by simp [Pi.smul_apply, smul_eq_mul] }
  have hf_sq : ∀ v : Nucleon1Space ℂ n_orb, f v * f v = 0 := by
    intro v
    change (v idx1 • !![(0 : ℂ), 1; 0, 0]) * (v idx1 • !![(0 : ℂ), 1; 0, 0]) = 0
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hnil : (!![(0 : ℂ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 0, 0] = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hnil, smul_zero]
  let probe : FockAlgebra ℂ n_orb →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    ExteriorAlgebra.lift ℂ ⟨f, hf_sq⟩
  have hp := congrArg (fun x => (probe x) 0 1) hv
  rw [map_zero, Matrix.zero_apply] at hp
  change (probe (ι ℂ (toEnd1 (liftSpinAlg (n_orb := n_orb) !![(0 : ℂ), -2; 2, 0]) e0))) 0 1 = 0 at hp
  rw [ExteriorAlgebra.lift_ι_apply] at hp
  change (f (toEnd1 (liftSpinAlg (n_orb := n_orb) !![(0 : ℂ), -2; 2, 0]) e0)) 0 1 = 0 at hp
  have heval : toEnd1 (liftSpinAlg (n_orb := n_orb) !![(0 : ℂ), -2; 2, 0]) e0 idx1 = 2 := by
    change (Matrix.toLin' (liftSpinAlg (n_orb := n_orb) !![(0 : ℂ), -2; 2, 0]) e0) idx1 = 2
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single idx0]
    · simp [idx0, idx1, e0]
    · intro x _ hx
      simp [e0, hx]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  simp [f, heval] at hp

/-- Explicit Clifford algebra anticommutation witness (`ι m * ι m = algebraMap Q m`) grounding
non-trivial quadratic multiplication on `CliffordAlgebra Q`. -/
theorem clifford_iota_sq_scalar {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (v : V) :
    CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q v = algebraMap K (CliffordAlgebra Q) (Q v) :=
  CliffordAlgebra.ι_sq_scalar Q v

#print axioms singleParticleToExteriorFunctor_nucleon_eq_fockGroupLift
#print axioms singleParticleToCliffordFunctor_zero_eq_exterior
#print axioms exteriorMap_conj_fockDerivLift
#print axioms singleParticle_conj_fockDerivLift
#print axioms fock_lift_spin_comm_isospin
#print axioms fockCasimir_conj_transport
#print axioms fockOrbitalEquiv_comm_fockCasimirs
#print axioms fock_phRefInvolution_lift
#print axioms toEnd1_phRefInvolution1_eq
#print axioms fockDerivLift_isovector_selection
#print axioms fock_s_wave_and_isovector_selection
#print axioms fin2_real_matrix_noncomm
#print axioms fin2_complex_matrix_noncomm
#print axioms fockDerivLift_spin_noncomm
#print axioms clifford_iota_sq_scalar

end NonCommutativityAndAxioms

end

end InfoGeometry.Nuclear.SingleParticleToFockFunctor

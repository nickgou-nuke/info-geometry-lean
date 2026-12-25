/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.Nuclear.ManyNucleonFockAlgebra
import InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge
import InfoGeometry.Physics.NuclearAngularMomentum
import InfoGeometry.Clifford.FockSpaceCAR

/-!
# Functorial Single-Particle → Exterior/Clifford Fock Space & Selection Rules (M4)

Implements Milestone M4 (Requirement R4) unifying `ManyNucleonFockAlgebra`,
`ManyNucleonFockSymmetryBridge`, `NuclearAngularMomentum`, and `FockSpaceCAR`:

1. **Single-Particle → Exterior / Clifford Functors (`FockFunctoriality`)**:
   - `nucleon1ModuleObj`, `FockExteriorFunctor`, `FiniteParticleSectorFunctor`,
   - `QuadParticleObj`, `FockCliffordFunctor`, `zeroQuadFunctor`, and the
     `AlgCat` natural isomorphism `FockCliffordZeroNatIso` over arbitrary `[CommRing K]`
     constructed directly via `CliffordAlgebra.lift` and `ExteriorAlgebra.lift`.
2. **Second-Quantized Lie Lift `dΓ` & Spin/Isospin Naturality (`FockLieLifts`)**:
   - `fockDerivLieHom` (`dΓ`), naturality `fockDerivLift_natural` under any linear
     equivalence `U : V₁ ≃ₗ[K] V₂`, `spinFockLieHom`, `isospinFockLieHom`,
     `[spinFockLieHom, isospinFockLieHom] = 0`, and orbital-equivalence naturality.
3. **True Particle–Hole Conjugation `C_{ph}` via `FockCliffordFunctor` (`ParticleHoleClifford`)**:
   - Doubled particle ⊕ hole space with hyperbolic split quadratic form
     `Q_ph (u, v) = ∑ i, u i * v i`, Bogoliubov swap isometry `phSwapIsom`,
     automorphism `fockCphAut S_ref : CliffordAlgebra Q_ph ≃ₐ[K] CliffordAlgebra Q_ph`
     swapping `a†_i ↔ a_i` for `i ∈ S_ref` with `fockCphAut² = id`, and
     compatibility homomorphism `fockCliffordToRealCAR` intertwining `fockCphAut S_ref`
     with `phRefTransform S_ref (fockRealCAR n_orb)`.
4. **Spherical Tensors, Non-Vacuous E3 Witness, & Functorial E1/E3 Selection Rules (`FockSelectionRules`)**:
   - `fockSU2Rep` and `fockSphericalTensorLift`,
   - Concrete non-zero `lam = 3` (`E3`) octupole tensor `octupoleTensor3Half` on
     `spinThreeHalfSU2Rep` (`j = 3/2`, `Fin 4 → ℂ`), embedded into `Nucleon1Space ℂ n_orb`
     (`4 ≤ n_orb`) and lifted to `FockAlgebra ℂ n_orb`,
   - Functorial E1 (`lam = 1`) and E3 (`lam = 3`) `ΔK` selection rules, isovector
     (`ΔT = 1`) E1 selection rule on `FockAlgebra ℂ n_orb` across all `A`-particle sectors,
     and E1/E3 spatial-parity selection rules via `fockGroupLift`.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.NucleonFockExteriorFunctor

noncomputable section

open scoped BigOperators
open CategoryTheory Matrix ExteriorAlgebra
open InfoGeometry.Nuclear.ManyNucleonFockAlgebra
open InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge
open InfoGeometry.Physics.NuclearAngularMomentum

universe u uK

-- ============================================================================
-- Section 1: Single-Particle → Exterior / Clifford Functors
-- ============================================================================

section FockFunctoriality

/-- Single-nucleon state space `Nucleon1Space K n_orb` as an object of `ModuleCat K`. -/
def nucleon1ModuleObj (K : Type uK) [CommRing K] (n_orb : ℕ) : ModuleCat.{uK, uK} K :=
  ModuleCat.of K (Nucleon1Space K n_orb)

/-- Functor lifting `K`-modules to their exterior Fock `K`-algebras. -/
def FockExteriorFunctor (K : Type uK) [CommRing K] :
    ModuleCat.{u, uK} K ⥤ AlgCat.{max u uK, uK} K where
  obj V := AlgCat.of K (ExteriorAlgebra K V)
  map f := AlgCat.ofHom (ExteriorAlgebra.map f.hom)
  map_id _ := by apply AlgCat.hom_ext; simp
  map_comp f g := by apply AlgCat.hom_ext; simp [AlgCat.hom_comp]

/-- Functor lifting `K`-modules to the fixed-`A` antisymmetric finite-particle sector `⋀[K]^A V`. -/
def FiniteParticleSectorFunctor (K : Type uK) [CommRing K] (A : ℕ) :
    ModuleCat.{u, uK} K ⥤ ModuleCat.{max u uK, uK} K where
  obj V := ModuleCat.of K (⋀[K]^A V)
  map f := ModuleCat.ofHom (exteriorPower.map A f.hom)
  map_id _ := by apply ModuleCat.hom_ext; simp
  map_comp f g := by
    apply ModuleCat.hom_ext
    simp [ModuleCat.hom_comp, exteriorPower.map_comp]

theorem FockExteriorFunctor_obj_nucleon1 (K : Type uK) [CommRing K] (n_orb : ℕ) :
    ((FockExteriorFunctor.{uK, uK} K).obj (nucleon1ModuleObj K n_orb) : Type uK) =
      FockAlgebra K n_orb := rfl

/-- Canonical isomorphism identifying `(FiniteParticleSectorFunctor K A).obj (nucleon1ModuleObj K n_orb)`
with `ModuleCat.of K (FiniteParticleSector K n_orb A)`. -/
def finiteParticleSectorIsoNucleon1 (K : Type uK) [CommRing K] (n_orb A : ℕ) :
    (FiniteParticleSectorFunctor.{uK, uK} K A).obj (nucleon1ModuleObj K n_orb) ≅
      ModuleCat.of K (FiniteParticleSector K n_orb A) :=
  (LinearEquiv.refl K (FiniteParticleSector K n_orb A)).toModuleIso

theorem FiniteParticleSectorFunctor_map_nucleon1 (K : Type uK) [CommRing K] {n_orb : ℕ} (A : ℕ)
    (T : Module.End K (Nucleon1Space K n_orb)) :
    (FiniteParticleSectorFunctor.{uK, uK} K A).map
        (ModuleCat.ofHom (X := nucleon1ModuleObj K n_orb) (Y := nucleon1ModuleObj K n_orb) T) ≫
      (finiteParticleSectorIsoNucleon1 K n_orb A).hom =
      (finiteParticleSectorIsoNucleon1 K n_orb A).hom ≫ ModuleCat.ofHom (finiteParticleLift A T) := by
  apply ModuleCat.hom_ext
  ext x
  rfl

/-- Object in the category of quadratic `K`-modules `(V, Q)`. -/
structure QuadParticleObj (K : Type uK) [CommRing K] where
  V : Type u
  [addCommGroup : AddCommGroup V]
  [module : Module K V]
  Q : QuadraticForm K V

attribute [instance] QuadParticleObj.addCommGroup QuadParticleObj.module

instance instInhabitedQuadParticleObj (K : Type uK) [CommRing K] :
    Inhabited (QuadParticleObj.{uK, uK} K) :=
  ⟨⟨Nucleon1Space K 1, 0⟩⟩

/-- Concrete real inhabitant of `QuadParticleObj`. -/
def realQuadParticleWitness : QuadParticleObj ℝ :=
  ⟨Nucleon1Space ℝ 1, 0⟩

/-- Isometric morphism between quadratic `K`-modules. -/
@[ext]
structure QuadParticleHom {K : Type uK} [CommRing K]
    (X Y : QuadParticleObj.{u, uK} K) where
  toIsometry : X.Q →qᵢ Y.Q

instance instInhabitedQuadParticleHom {K : Type uK} [CommRing K]
    (X : QuadParticleObj.{u, uK} K) : Inhabited (QuadParticleHom X X) :=
  ⟨⟨QuadraticMap.Isometry.id X.Q⟩⟩

/-- Concrete real inhabitant of `QuadParticleHom`. -/
def realQuadParticleHomWitness :
    QuadParticleHom realQuadParticleWitness realQuadParticleWitness :=
  ⟨QuadraticMap.Isometry.id realQuadParticleWitness.Q⟩

instance instCategoryQuadParticleObj (K : Type uK) [CommRing K] :
    Category.{u, max uK (u + 1)} (QuadParticleObj.{u, uK} K) where
  Hom X Y := QuadParticleHom X Y
  id X := ⟨QuadraticMap.Isometry.id X.Q⟩
  comp f g := ⟨g.toIsometry.comp f.toIsometry⟩
  id_comp _ := QuadParticleHom.ext (DFunLike.ext _ _ fun _ => rfl)
  comp_id _ := QuadParticleHom.ext (DFunLike.ext _ _ fun _ => rfl)
  assoc _ _ _ := QuadParticleHom.ext (DFunLike.ext _ _ fun _ => rfl)

/-- Functor lifting quadratic single-particle spaces `(V, Q)` to `CliffordAlgebra Q`. -/
def FockCliffordFunctor (K : Type uK) [CommRing K] :
    QuadParticleObj.{u, uK} K ⥤ AlgCat.{max u uK, uK} K where
  obj X := AlgCat.of K (CliffordAlgebra X.Q)
  map f := AlgCat.ofHom (CliffordAlgebra.map f.toIsometry)
  map_id X := by apply AlgCat.hom_ext; exact CliffordAlgebra.map_id X.Q
  map_comp f g := by
    apply AlgCat.hom_ext
    exact (CliffordAlgebra.map_comp_map g.toIsometry f.toIsometry).symm

/-- Canonical embedding of `ModuleCat K` into `QuadParticleObj K` with `Q = 0`. -/
def zeroQuadFunctor (K : Type uK) [CommRing K] :
    ModuleCat.{u, uK} K ⥤ QuadParticleObj.{u, uK} K where
  obj V := ⟨V, (0 : QuadraticForm K V)⟩
  map f := ⟨{ f.hom with map_app' := fun _ => rfl }⟩
  map_id _ := QuadParticleHom.ext (DFunLike.ext _ _ fun _ => rfl)
  map_comp _ _ := QuadParticleHom.ext (DFunLike.ext _ _ fun _ => rfl)

/-- Explicit `K`-algebra isomorphism `CliffordAlgebra (0 : QuadraticForm K V) ≃ₐ[K] ExteriorAlgebra K V`
over an arbitrary `[CommRing K]`, built directly from `CliffordAlgebra.lift` and
`ExteriorAlgebra.lift` without requiring `Invertible (2 : K)`. -/
def cliffordZeroEquivExterior (K : Type uK) {V : Type u} [CommRing K]
    [AddCommGroup V] [Module K V] :
    CliffordAlgebra (0 : QuadraticForm K V) ≃ₐ[K] ExteriorAlgebra K V :=
  AlgEquiv.ofAlgHom
    (CliffordAlgebra.lift (0 : QuadraticForm K V)
      ⟨ExteriorAlgebra.ι K, fun m => by simp⟩)
    (ExteriorAlgebra.lift K
      ⟨CliffordAlgebra.ι (0 : QuadraticForm K V), fun m => by
        simp [CliffordAlgebra.ι_sq_scalar]⟩)
    (ExteriorAlgebra.hom_ext (LinearMap.ext fun m => by simp))
    (CliffordAlgebra.hom_ext (LinearMap.ext fun m => by simp))

@[simp] theorem cliffordZeroEquivExterior_ι (K : Type uK) {V : Type u} [CommRing K]
    [AddCommGroup V] [Module K V] (v : V) :
    cliffordZeroEquivExterior K (CliffordAlgebra.ι (0 : QuadraticForm K V) v) =
      ExteriorAlgebra.ι K v := by
  simp [cliffordZeroEquivExterior]

@[simp] theorem cliffordZeroEquivExterior_symm_ι (K : Type uK) {V : Type u} [CommRing K]
    [AddCommGroup V] [Module K V] (v : V) :
    (cliffordZeroEquivExterior K).symm (ExteriorAlgebra.ι K v) =
      CliffordAlgebra.ι (0 : QuadraticForm K V) v := by
  simp [cliffordZeroEquivExterior]

/-- Natural isomorphism `(zeroQuadFunctor K ⋙ FockCliffordFunctor K) ≅ FockExteriorFunctor K`
in `AlgCat K` over an arbitrary `[CommRing K]`. -/
def FockCliffordZeroNatIso (K : Type uK) [CommRing K] :
    zeroQuadFunctor.{u, uK} K ⋙ FockCliffordFunctor.{u, uK} K ≅
      FockExteriorFunctor.{u, uK} K :=
  NatIso.ofComponents
    (fun V =>
      { hom := AlgCat.ofHom (cliffordZeroEquivExterior K (V := V)).toAlgHom
        inv := AlgCat.ofHom (cliffordZeroEquivExterior K (V := V)).symm.toAlgHom
        hom_inv_id := by
          apply AlgCat.hom_ext
          apply CliffordAlgebra.hom_ext
          apply LinearMap.ext
          intro (v : V)
          change (cliffordZeroEquivExterior K (V := V)).symm
              (cliffordZeroEquivExterior K (V := V) (CliffordAlgebra.ι (0 : QuadraticForm K V) v)) =
            CliffordAlgebra.ι (0 : QuadraticForm K V) v
          rw [cliffordZeroEquivExterior_ι, cliffordZeroEquivExterior_symm_ι]
        inv_hom_id := by
          apply AlgCat.hom_ext
          apply ExteriorAlgebra.hom_ext
          apply LinearMap.ext
          intro (v : V)
          change cliffordZeroEquivExterior K (V := V)
              ((cliffordZeroEquivExterior K (V := V)).symm (ExteriorAlgebra.ι K v)) =
            ExteriorAlgebra.ι K v
          rw [cliffordZeroEquivExterior_symm_ι, cliffordZeroEquivExterior_ι] })
    (fun {V W} f => by
      apply AlgCat.hom_ext
      apply CliffordAlgebra.hom_ext
      apply LinearMap.ext
      intro (v : V)
      change cliffordZeroEquivExterior K (V := W)
          (CliffordAlgebra.map { toLinearMap := f.hom, map_app' := fun _ => rfl }
            (CliffordAlgebra.ι (0 : QuadraticForm K V) v)) =
        ExteriorAlgebra.map f.hom
          (cliffordZeroEquivExterior K (V := V) (CliffordAlgebra.ι (0 : QuadraticForm K V) v))
      rw [CliffordAlgebra.map_apply_ι, cliffordZeroEquivExterior_ι,
        cliffordZeroEquivExterior_ι, ExteriorAlgebra.map_apply_ι]
      rfl)

end FockFunctoriality

-- ============================================================================
-- Section 2: Functorial Second-Quantized Lie Lift `dΓ` & Spin/Isospin Lifts
-- ============================================================================

section FockLieLifts

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Differential Fock lift `dΓ` as a `K`-Lie algebra homomorphism
`Module.End K V →ₗ⁅K⁆ Module.End K (ExteriorAlgebra K V)`. -/
def fockDerivLieHom (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] :
    Module.End K V →ₗ⁅K⁆ Module.End K (ExteriorAlgebra K V) where
  toFun := fockDerivLift
  map_add' := fockDerivLift_add
  map_smul' := fockDerivLift_smul
  map_lie' {T S} := by
    change fockDerivLift (T * S - S * T) = fockDerivLift T * fockDerivLift S -
      fockDerivLift S * fockDerivLift T
    exact fockDerivLift_comm T S

@[simp] theorem fockDerivLieHom_apply {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (T : Module.End K V) :
    fockDerivLieHom K V T = fockDerivLift T := rfl

/-- Naturality of `dΓ` under any linear equivalence `U : V₁ ≃ₗ[K] V₂`:
`Γ(U) ∘ dΓ(T) = dΓ(U ∘ T ∘ U⁻¹) ∘ Γ(U)`. -/
theorem fockDerivLift_natural {K V₁ V₂ : Type*} [CommRing K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (U : V₁ ≃ₗ[K] V₂) (T : Module.End K V₁) :
    (ExteriorAlgebra.map U.toLinearMap).toLinearMap.comp (fockDerivLift T) =
      (fockDerivLift (U.toLinearMap ∘ₗ T ∘ₗ U.symm.toLinearMap)).comp
        (ExteriorAlgebra.map U.toLinearMap).toLinearMap := by
  have hUU : ∀ w : ExteriorAlgebra K V₂,
      ExteriorAlgebra.map U.toLinearMap (ExteriorAlgebra.map U.symm.toLinearMap w) = w := by
    intro w
    have hcomp : (ExteriorAlgebra.map U.toLinearMap).comp
        (ExteriorAlgebra.map U.symm.toLinearMap) = AlgHom.id K (ExteriorAlgebra K V₂) := by
      rw [ExteriorAlgebra.map_comp_map]
      have hlin : U.toLinearMap.comp U.symm.toLinearMap = LinearMap.id := by
        ext z; simp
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
      change ι K (U.toLinearMap (T (U.symm.toLinearMap v))) * x +
          ι K (U (U.symm v)) * _ = _
      rw [U.apply_symm_apply v]
  apply LinearMap.ext
  intro x
  have hsymm : ExteriorAlgebra.map U.symm.toLinearMap (ExteriorAlgebra.map U.toLinearMap x) = x := by
    have hcomp : (ExteriorAlgebra.map U.symm.toLinearMap).comp
        (ExteriorAlgebra.map U.toLinearMap) = AlgHom.id K (ExteriorAlgebra K V₁) := by
      rw [ExteriorAlgebra.map_comp_map]
      have hlin : U.symm.toLinearMap.comp U.toLinearMap = LinearMap.id := by
        ext z; simp
      rw [hlin, ExteriorAlgebra.map_id]
    exact DFunLike.congr_fun hcomp x
  have hx := LinearMap.congr_fun hconj (ExteriorAlgebra.map U.toLinearMap x)
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hsymm] using hx

/-- Functorial second-quantized spin Lie homomorphism
`M₂(ℂ) →ₗ⁅ℂ⁆ End_ℂ(FockAlgebra ℂ n_orb)` for arbitrary `n_orb : ℕ`. -/
def spinFockLieHom (n_orb : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (FockAlgebra ℂ n_orb) :=
  (fockDerivLieHom ℂ (Nucleon1Space ℂ n_orb)).comp
    ((toEnd1 (K := ℂ) (n_orb := n_orb)).toLieHom.comp
      (liftSpinAlg (K := ℂ) (n_orb := n_orb)).toLieHom)

/-- Functorial second-quantized isospin Lie homomorphism
`M₂(ℂ) →ₗ⁅ℂ⁆ End_ℂ(FockAlgebra ℂ n_orb)` for arbitrary `n_orb : ℕ`. -/
def isospinFockLieHom (n_orb : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (FockAlgebra ℂ n_orb) :=
  (fockDerivLieHom ℂ (Nucleon1Space ℂ n_orb)).comp
    ((toEnd1 (K := ℂ) (n_orb := n_orb)).toLieHom.comp
      (liftIsospinAlg (K := ℂ) (n_orb := n_orb)).toLieHom)

/-- Spin and isospin Fock Lie homomorphisms commute on `FockAlgebra ℂ n_orb` for every `n_orb`. -/
theorem spinFockLieHom_comm_isospinFockLieHom (n_orb : ℕ)
    (S T : Matrix (Fin 2) (Fin 2) ℂ) :
    ⁅spinFockLieHom n_orb S, isospinFockLieHom n_orb T⁆ = 0 := by
  change spinFockLieHom n_orb S * isospinFockLieHom n_orb T -
      isospinFockLieHom n_orb T * spinFockLieHom n_orb S = 0
  have hcomm := fockSpin_comm_fockIsospin (K := ℂ) (n_orb := n_orb) S T
  exact sub_eq_zero.mpr hcomm

/-- Induced single-nucleon equivalence on `Nucleon1Space ℂ` from any orbital equivalence
`U_orb : (Fin n₁ → ℂ) ≃ₗ[ℂ] (Fin n₂ → ℂ)`. -/
def orbitalLiftEquiv {n₁ n₂ : ℕ}
    (U_orb : (Fin n₁ → ℂ) ≃ₗ[ℂ] (Fin n₂ → ℂ)) :
    Nucleon1Space ℂ n₁ ≃ₗ[ℂ] Nucleon1Space ℂ n₂ where
  toFun v idx := U_orb (fun o => v (o, idx.2)) idx.1
  map_add' u v := by
    ext idx
    change U_orb (fun o => u (o, idx.2) + v (o, idx.2)) idx.1 =
      U_orb (fun o => u (o, idx.2)) idx.1 + U_orb (fun o => v (o, idx.2)) idx.1
    rw [show (fun o => u (o, idx.2) + v (o, idx.2)) =
        (fun o => u (o, idx.2)) + (fun o => v (o, idx.2)) from rfl, map_add, Pi.add_apply]
  map_smul' c v := by
    ext idx
    change U_orb (fun o => c • v (o, idx.2)) idx.1 =
      c • U_orb (fun o => v (o, idx.2)) idx.1
    rw [show (fun o => c • v (o, idx.2)) = c • (fun o => v (o, idx.2)) from rfl,
      map_smul, Pi.smul_apply]
  invFun w idx := U_orb.symm (fun o => w (o, idx.2)) idx.1
  left_inv v := by
    ext idx
    change U_orb.symm (U_orb (fun o₁ => v (o₁, idx.2))) idx.1 = v idx
    rw [U_orb.symm_apply_apply]
  right_inv w := by
    ext idx
    change U_orb (U_orb.symm (fun o₁ => w (o₁, idx.2))) idx.1 = w idx
    rw [U_orb.apply_symm_apply]

private theorem orbitalLiftEquiv_comm_spin {n₁ n₂ : ℕ}
    (U_orb : (Fin n₁ → ℂ) ≃ₗ[ℂ] (Fin n₂ → ℂ))
    (S : Matrix (Fin 2) (Fin 2) ℂ) :
    (orbitalLiftEquiv U_orb).toLinearMap ∘ₗ
        toEnd1 (liftSpinAlg (n_orb := n₁) S) ∘ₗ
        (orbitalLiftEquiv U_orb).symm.toLinearMap =
      toEnd1 (liftSpinAlg (n_orb := n₂) S) := by
  refine LinearMap.ext fun w => funext fun idx => ?_
  rcases idx with ⟨o₂, s, t⟩
  change U_orb (fun o₁ => toEnd1 (liftSpinAlg S)
      ((orbitalLiftEquiv U_orb).symm w) (o₁, s, t)) o₂ =
    toEnd1 (liftSpinAlg S) w (o₂, s, t)
  have hL : (fun o₁ => toEnd1 (liftSpinAlg (n_orb := n₁) S)
      ((orbitalLiftEquiv U_orb).symm w) (o₁, s, t)) =
      S s 0 • (fun o₁ => (orbitalLiftEquiv U_orb).symm w (o₁, 0, t)) +
      S s 1 • (fun o₁ => (orbitalLiftEquiv U_orb).symm w (o₁, 1, t)) := by
    funext o₁
    change (Matrix.toLin' (liftSpinAlg S) ((orbitalLiftEquiv U_orb).symm w)) (o₁, s, t) = _
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single o₁]
    · rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have ht0 : ∑ x : Fin 2, liftSpinAlg (n_orb := n₁) S (o₁, s, t) (o₁, 0, x) *
          (orbitalLiftEquiv U_orb).symm w (o₁, 0, x) =
          S s 0 * (orbitalLiftEquiv U_orb).symm w (o₁, 0, t) := by
        rw [Finset.sum_eq_single t]
        · simp [liftSpinAlg_apply]
        · intro x _ hx; simp [liftSpinAlg_apply, hx.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have ht1 : ∑ x : Fin 2, liftSpinAlg (n_orb := n₁) S (o₁, s, t) (o₁, 1, x) *
          (orbitalLiftEquiv U_orb).symm w (o₁, 1, x) =
          S s 1 * (orbitalLiftEquiv U_orb).symm w (o₁, 1, t) := by
        rw [Finset.sum_eq_single t]
        · simp [liftSpinAlg_apply]
        · intro x _ hx; simp [liftSpinAlg_apply, hx.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [ht0, ht1]
    · intro x _ hx
      apply Finset.sum_eq_zero
      intro p _
      simp [liftSpinAlg_apply, hx.symm]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hR : toEnd1 (liftSpinAlg (n_orb := n₂) S) w (o₂, s, t) =
      S s 0 * w (o₂, 0, t) + S s 1 * w (o₂, 1, t) := by
    change (Matrix.toLin' (liftSpinAlg S) w) (o₂, s, t) = _
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single o₂]
    · rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      have ht0 : ∑ x : Fin 2, liftSpinAlg (n_orb := n₂) S (o₂, s, t) (o₂, 0, x) * w (o₂, 0, x) =
          S s 0 * w (o₂, 0, t) := by
        rw [Finset.sum_eq_single t]
        · simp [liftSpinAlg_apply]
        · intro x _ hx; simp [liftSpinAlg_apply, hx.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have ht1 : ∑ x : Fin 2, liftSpinAlg (n_orb := n₂) S (o₂, s, t) (o₂, 1, x) * w (o₂, 1, x) =
          S s 1 * w (o₂, 1, t) := by
        rw [Finset.sum_eq_single t]
        · simp [liftSpinAlg_apply]
        · intro x _ hx; simp [liftSpinAlg_apply, hx.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [ht0, ht1]
    · intro x _ hx
      apply Finset.sum_eq_zero
      intro p _
      simp [liftSpinAlg_apply, hx.symm]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hL, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  have hw0 : U_orb (fun o₁ => (orbitalLiftEquiv U_orb).symm w (o₁, 0, t)) o₂ = w (o₂, 0, t) := by
    change U_orb (U_orb.symm (fun o => w (o, 0, t))) o₂ = w (o₂, 0, t)
    rw [U_orb.apply_symm_apply]
  have hw1 : U_orb (fun o₁ => (orbitalLiftEquiv U_orb).symm w (o₁, 1, t)) o₂ = w (o₂, 1, t) := by
    change U_orb (U_orb.symm (fun o => w (o, 1, t))) o₂ = w (o₂, 1, t)
    rw [U_orb.apply_symm_apply]
  rw [hw0, hw1, hR]

private theorem orbitalLiftEquiv_comm_isospin {n₁ n₂ : ℕ}
    (U_orb : (Fin n₁ → ℂ) ≃ₗ[ℂ] (Fin n₂ → ℂ))
    (T : Matrix (Fin 2) (Fin 2) ℂ) :
    (orbitalLiftEquiv U_orb).toLinearMap ∘ₗ
        toEnd1 (liftIsospinAlg (n_orb := n₁) T) ∘ₗ
        (orbitalLiftEquiv U_orb).symm.toLinearMap =
      toEnd1 (liftIsospinAlg (n_orb := n₂) T) := by
  refine LinearMap.ext fun w => funext fun idx => ?_
  rcases idx with ⟨o₂, s, t⟩
  change U_orb (fun o₁ => toEnd1 (liftIsospinAlg T)
      ((orbitalLiftEquiv U_orb).symm w) (o₁, s, t)) o₂ =
    toEnd1 (liftIsospinAlg T) w (o₂, s, t)
  have hL : (fun o₁ => toEnd1 (liftIsospinAlg (n_orb := n₁) T)
      ((orbitalLiftEquiv U_orb).symm w) (o₁, s, t)) =
      T t 0 • (fun o₁ => (orbitalLiftEquiv U_orb).symm w (o₁, s, 0)) +
      T t 1 • (fun o₁ => (orbitalLiftEquiv U_orb).symm w (o₁, s, 1)) := by
    funext o₁
    change (Matrix.toLin' (liftIsospinAlg T) ((orbitalLiftEquiv U_orb).symm w)) (o₁, s, t) = _
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single o₁]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
      · rw [Fin.sum_univ_two]
        simp [liftIsospinAlg_apply]
      · intro x _ hx
        apply Finset.sum_eq_zero
        intro y _
        simp [liftIsospinAlg_apply, hx.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro x _ hx
      apply Finset.sum_eq_zero
      intro p _
      simp [liftIsospinAlg_apply, hx.symm]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hR : toEnd1 (liftIsospinAlg (n_orb := n₂) T) w (o₂, s, t) =
      T t 0 * w (o₂, s, 0) + T t 1 * w (o₂, s, 1) := by
    change (Matrix.toLin' (liftIsospinAlg T) w) (o₂, s, t) = _
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single o₂]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
      · rw [Fin.sum_univ_two]
        simp [liftIsospinAlg_apply]
      · intro x _ hx
        apply Finset.sum_eq_zero
        intro y _
        simp [liftIsospinAlg_apply, hx.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro x _ hx
      apply Finset.sum_eq_zero
      intro p _
      simp [liftIsospinAlg_apply, hx.symm]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hL, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  have hw0 : U_orb (fun o₁ => (orbitalLiftEquiv U_orb).symm w (o₁, s, 0)) o₂ = w (o₂, s, 0) := by
    change U_orb (U_orb.symm (fun o => w (o, s, 0))) o₂ = w (o₂, s, 0)
    rw [U_orb.apply_symm_apply]
  have hw1 : U_orb (fun o₁ => (orbitalLiftEquiv U_orb).symm w (o₁, s, 1)) o₂ = w (o₂, s, 1) := by
    change U_orb (U_orb.symm (fun o => w (o, s, 1))) o₂ = w (o₂, s, 1)
    rw [U_orb.apply_symm_apply]
  rw [hw0, hw1, hR]

/-- Orbital-equivalence naturality of `spinFockLieHom` and `isospinFockLieHom` across any
orbital equivalence `U_orb : (Fin n₁ → ℂ) ≃ₗ[ℂ] (Fin n₂ → ℂ)`. -/
theorem spin_isospinFockLieHom_orbital_natural {n₁ n₂ : ℕ}
    (U_orb : (Fin n₁ → ℂ) ≃ₗ[ℂ] (Fin n₂ → ℂ))
    (S T : Matrix (Fin 2) (Fin 2) ℂ) :
    (ExteriorAlgebra.map (orbitalLiftEquiv U_orb).toLinearMap).toLinearMap.comp
        (spinFockLieHom n₁ S) =
      (spinFockLieHom n₂ S).comp
        (ExteriorAlgebra.map (orbitalLiftEquiv U_orb).toLinearMap).toLinearMap ∧
    (ExteriorAlgebra.map (orbitalLiftEquiv U_orb).toLinearMap).toLinearMap.comp
        (isospinFockLieHom n₁ T) =
      (isospinFockLieHom n₂ T).comp
        (ExteriorAlgebra.map (orbitalLiftEquiv U_orb).toLinearMap).toLinearMap := by
  refine ⟨?_, ?_⟩
  · change (ExteriorAlgebra.map (orbitalLiftEquiv U_orb).toLinearMap).toLinearMap.comp
        (fockDerivLift (toEnd1 (liftSpinAlg (n_orb := n₁) S))) = _
    rw [fockDerivLift_natural (orbitalLiftEquiv U_orb), orbitalLiftEquiv_comm_spin U_orb S]
    rfl
  · change (ExteriorAlgebra.map (orbitalLiftEquiv U_orb).toLinearMap).toLinearMap.comp
        (fockDerivLift (toEnd1 (liftIsospinAlg (n_orb := n₁) T))) = _
    rw [fockDerivLift_natural (orbitalLiftEquiv U_orb), orbitalLiftEquiv_comm_isospin U_orb T]
    rfl

end FockLieLifts

-- ============================================================================
-- Section 3: True Particle–Hole Conjugation `C_{ph}` via `FockCliffordFunctor`
-- ============================================================================

section ParticleHoleClifford

/-- Doubled particle ⊕ hole single-nucleon space `Nucleon1Space K n_orb × Nucleon1Space K n_orb`. -/
abbrev DoubledNucleon1Space (K : Type*) (n_orb : ℕ) :=
  Nucleon1Space K n_orb × Nucleon1Space K n_orb

/-- Hyperbolic split bilinear form `(u₁, v₁), (u₂, v₂) ↦ ∑ i, u₁ i * v₂ i` on
`DoubledNucleon1Space K n_orb`. -/
def phSplitBilin (K : Type*) [CommRing K] (n_orb : ℕ) :
    LinearMap.BilinForm K (DoubledNucleon1Space K n_orb) :=
  LinearMap.mk₂ K
    (fun x y => ∑ i : Nucleon1Idx n_orb, x.1 i * y.2 i)
    (fun x₁ x₂ y => by simp [add_mul, Finset.sum_add_distrib])
    (fun c x y => by simp [mul_assoc, Finset.mul_sum])
    (fun x y₁ y₂ => by simp [mul_add, Finset.sum_add_distrib])
    (fun c x y => by simp [mul_left_comm, Finset.mul_sum])

/-- Hyperbolic split quadratic form `Q_ph (u, v) = ∑ i, u i * v i` generating the full
fermionic CAR algebra in `CliffordAlgebra (Q_ph K n_orb)`. -/
def Q_ph (K : Type*) [CommRing K] (n_orb : ℕ) :
    QuadraticForm K (DoubledNucleon1Space K n_orb) :=
  (phSplitBilin K n_orb).toQuadraticMap

@[simp] theorem Q_ph_apply {K : Type*} [CommRing K] {n_orb : ℕ}
    (u v : Nucleon1Space K n_orb) :
    Q_ph K n_orb (u, v) = ∑ i : Nucleon1Idx n_orb, u i * v i := rfl

/-- Object in `QuadParticleObj K` carrying `(DoubledNucleon1Space K n_orb, Q_ph K n_orb)`. -/
def phQuadObj (K : Type uK) [CommRing K] (n_orb : ℕ) : QuadParticleObj.{uK, uK} K :=
  ⟨DoubledNucleon1Space K n_orb, Q_ph K n_orb⟩

/-- Creation generator `a†_i = ι (e_i, 0)` in `CliffordAlgebra (Q_ph K n_orb)`. -/
def cphAdag {K : Type*} [CommRing K] {n_orb : ℕ} (i : Nucleon1Idx n_orb) :
    CliffordAlgebra (Q_ph K n_orb) :=
  CliffordAlgebra.ι (Q_ph K n_orb) (Pi.single i 1, 0)

/-- Annihilation generator `a_i = ι (0, e_i)` in `CliffordAlgebra (Q_ph K n_orb)`. -/
def cphA {K : Type*} [CommRing K] {n_orb : ℕ} (i : Nucleon1Idx n_orb) :
    CliffordAlgebra (Q_ph K n_orb) :=
  CliffordAlgebra.ι (Q_ph K n_orb) (0, Pi.single i 1)

theorem cph_CAR_relations {K : Type*} [CommRing K] {n_orb : ℕ} (i j : Nucleon1Idx n_orb) :
    cphA (K := K) i * cphA j + cphA j * cphA i = 0 ∧
    cphAdag (K := K) i * cphAdag j + cphAdag j * cphAdag i = 0 ∧
    cphA (K := K) i * cphAdag j + cphAdag j * cphA i = if i = j then 1 else 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold cphA
    rw [CliffordAlgebra.ι_mul_ι_add_swap]
    have hp : QuadraticMap.polar (Q_ph K n_orb) (0, Pi.single i (1 : K)) (0, Pi.single j 1) = 0 := by
      simp [QuadraticMap.polar]
    rw [hp, map_zero]
  · unfold cphAdag
    rw [CliffordAlgebra.ι_mul_ι_add_swap]
    have hp : QuadraticMap.polar (Q_ph K n_orb) (Pi.single i (1 : K), 0) (Pi.single j 1, 0) = 0 := by
      simp [QuadraticMap.polar]
    rw [hp, map_zero]
  · unfold cphA cphAdag
    rw [CliffordAlgebra.ι_mul_ι_add_swap]
    have hp : QuadraticMap.polar (Q_ph K n_orb)
        (0, Pi.single i (1 : K)) (Pi.single j (1 : K), 0) = if i = j then 1 else 0 := by
      simp only [QuadraticMap.polar, Prod.mk_add_mk, zero_add, add_zero, Q_ph_apply,
        Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, sub_zero]
      rw [Finset.sum_eq_single j]
      · by_cases h : i = j <;> simp [h, eq_comm]
      · intro k _ hk
        simp [Pi.single_apply, hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hp]
    by_cases h : i = j <;> simp [h]

/-- Linear Bogoliubov particle–hole swap on `DoubledNucleon1Space K n_orb`, exchanging
`u i ↔ v i` for occupied reference modes `i ∈ S_ref` and fixing `i ∉ S_ref`. -/
def phSwapLinear {K : Type*} [CommRing K] {n_orb : ℕ}
    (S_ref : Finset (Nucleon1Idx n_orb)) :
    DoubledNucleon1Space K n_orb →ₗ[K] DoubledNucleon1Space K n_orb where
  toFun x :=
    (fun i => if i ∈ S_ref then x.2 i else x.1 i,
     fun i => if i ∈ S_ref then x.1 i else x.2 i)
  map_add' x y := by
    ext i <;> by_cases h : i ∈ S_ref <;> simp [h]
  map_smul' c x := by
    ext i <;> by_cases h : i ∈ S_ref <;> simp [h]

/-- `phSwapLinear S_ref` is an exact `Q_ph`-isometry (`phSwapIsom S_ref : Q_ph →qᵢ Q_ph`). -/
def phSwapIsom {K : Type*} [CommRing K] {n_orb : ℕ}
    (S_ref : Finset (Nucleon1Idx n_orb)) :
    Q_ph K n_orb →qᵢ Q_ph K n_orb where
  toLinearMap := phSwapLinear S_ref
  map_app' x := by
    rcases x with ⟨u, v⟩
    change ∑ i : Nucleon1Idx n_orb,
        (if i ∈ S_ref then v i else u i) * (if i ∈ S_ref then u i else v i) =
      ∑ i : Nucleon1Idx n_orb, u i * v i
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ S_ref
    · simp [h, mul_comm]
    · simp [h]

@[simp] private lemma phSwapIsom_apply {K : Type*} [CommRing K] {n_orb : ℕ}
    (S_ref : Finset (Nucleon1Idx n_orb)) (x : DoubledNucleon1Space K n_orb) :
    phSwapIsom S_ref x = phSwapLinear S_ref x := rfl

@[simp] private lemma phSwapLinear_fst {K : Type*} [CommRing K] {n_orb : ℕ}
    (S_ref : Finset (Nucleon1Idx n_orb)) (x : DoubledNucleon1Space K n_orb) (i : Nucleon1Idx n_orb) :
    (phSwapLinear S_ref x).1 i = if i ∈ S_ref then x.2 i else x.1 i := rfl

@[simp] private lemma phSwapLinear_snd {K : Type*} [CommRing K] {n_orb : ℕ}
    (S_ref : Finset (Nucleon1Idx n_orb)) (x : DoubledNucleon1Space K n_orb) (i : Nucleon1Idx n_orb) :
    (phSwapLinear S_ref x).2 i = if i ∈ S_ref then x.1 i else x.2 i := rfl

theorem phSwapIsom_comp_self {K : Type*} [CommRing K] {n_orb : ℕ}
    (S_ref : Finset (Nucleon1Idx n_orb)) :
    (phSwapIsom (K := K) S_ref).comp (phSwapIsom S_ref) =
      QuadraticMap.Isometry.id (Q_ph K n_orb) := by
  ext x
  · simp only [QuadraticMap.Isometry.comp_apply, QuadraticMap.Isometry.id_apply,
      phSwapIsom_apply, phSwapLinear_fst, phSwapLinear_snd]
    split_ifs <;> rfl
  · simp only [QuadraticMap.Isometry.comp_apply, QuadraticMap.Isometry.id_apply,
      phSwapIsom_apply, phSwapLinear_fst, phSwapLinear_snd]
    split_ifs <;> rfl

/-- Functorial particle–hole conjugation `C_{ph}` obtained by applying `FockCliffordFunctor`
(`CliffordAlgebra.map`) to `phSwapIsom S_ref`. -/
def fockCphHom (K : Type uK) [CommRing K] {n_orb : ℕ}
    (S_ref : Finset (Nucleon1Idx n_orb)) :
    (FockCliffordFunctor.{uK, uK} K).obj (phQuadObj K n_orb) ⟶
      (FockCliffordFunctor.{uK, uK} K).obj (phQuadObj K n_orb) :=
  (FockCliffordFunctor.{uK, uK} K).map ⟨phSwapIsom S_ref⟩

/-- True algebraic particle–hole conjugation automorphism `C_{ph}` on `CliffordAlgebra (Q_ph K n_orb)`. -/
def fockCphAut {K : Type*} [CommRing K] {n_orb : ℕ}
    (S_ref : Finset (Nucleon1Idx n_orb)) :
    CliffordAlgebra (Q_ph K n_orb) ≃ₐ[K] CliffordAlgebra (Q_ph K n_orb) :=
  AlgEquiv.ofAlgHom
    (CliffordAlgebra.map (phSwapIsom S_ref))
    (CliffordAlgebra.map (phSwapIsom S_ref))
    (by rw [CliffordAlgebra.map_comp_map, phSwapIsom_comp_self, CliffordAlgebra.map_id])
    (by rw [CliffordAlgebra.map_comp_map, phSwapIsom_comp_self, CliffordAlgebra.map_id])

theorem fockCphAut_eq_fockCphHom (K : Type uK) [CommRing K] {n_orb : ℕ}
    (S_ref : Finset (Nucleon1Idx n_orb)) :
    (fockCphAut (K := K) S_ref).toAlgHom = (fockCphHom K S_ref).hom := rfl

@[simp] theorem fockCphAut_involutive {K : Type*} [CommRing K] {n_orb : ℕ}
    (S_ref : Finset (Nucleon1Idx n_orb)) (x : CliffordAlgebra (Q_ph K n_orb)) :
    fockCphAut S_ref (fockCphAut S_ref x) = x :=
  (fockCphAut S_ref).left_inv x

theorem fockCphAut_adag_mem {K : Type*} [CommRing K] {n_orb : ℕ}
    (S_ref : Finset (Nucleon1Idx n_orb)) {i : Nucleon1Idx n_orb} (hi : i ∈ S_ref) :
    fockCphAut (K := K) S_ref (cphAdag i) = cphA i := by
  change CliffordAlgebra.map (phSwapIsom S_ref) (cphAdag i) = cphA i
  unfold cphAdag cphA
  rw [CliffordAlgebra.map_apply_ι]
  congr 1
  ext j
  · simp only [phSwapIsom_apply, phSwapLinear_fst]
    split_ifs with h
    · rfl
    · have hij : j ≠ i := fun he => h (he ▸ hi)
      simp [hij]
  · simp only [phSwapIsom_apply, phSwapLinear_snd]
    split_ifs with h
    · rfl
    · have hij : j ≠ i := fun he => h (he ▸ hi)
      simp [hij]

theorem fockCphAut_a_mem {K : Type*} [CommRing K] {n_orb : ℕ}
    (S_ref : Finset (Nucleon1Idx n_orb)) {i : Nucleon1Idx n_orb} (hi : i ∈ S_ref) :
    fockCphAut (K := K) S_ref (cphA i) = cphAdag i := by
  change CliffordAlgebra.map (phSwapIsom S_ref) (cphA i) = cphAdag i
  unfold cphAdag cphA
  rw [CliffordAlgebra.map_apply_ι]
  congr 1
  ext j
  · simp only [phSwapIsom_apply, phSwapLinear_fst]
    split_ifs with h
    · rfl
    · have hij : j ≠ i := fun he => h (he ▸ hi)
      simp [hij]
  · simp only [phSwapIsom_apply, phSwapLinear_snd]
    split_ifs with h
    · rfl
    · have hij : j ≠ i := fun he => h (he ▸ hi)
      simp [hij]

theorem fockCphAut_adag_notMem {K : Type*} [CommRing K] {n_orb : ℕ}
    (S_ref : Finset (Nucleon1Idx n_orb)) {i : Nucleon1Idx n_orb} (hi : i ∉ S_ref) :
    fockCphAut (K := K) S_ref (cphAdag i) = cphAdag i := by
  change CliffordAlgebra.map (phSwapIsom S_ref) (cphAdag i) = cphAdag i
  unfold cphAdag
  rw [CliffordAlgebra.map_apply_ι]
  congr 1
  ext j
  · simp only [phSwapIsom_apply, phSwapLinear_fst]
    split_ifs with h
    · have hij : j ≠ i := fun he => hi (he ▸ h)
      simp [hij]
    · rfl
  · simp only [phSwapIsom_apply, phSwapLinear_snd]
    split_ifs with h
    · have hij : j ≠ i := fun he => hi (he ▸ h)
      simp [hij]
    · rfl

theorem fockCphAut_a_notMem {K : Type*} [CommRing K] {n_orb : ℕ}
    (S_ref : Finset (Nucleon1Idx n_orb)) {i : Nucleon1Idx n_orb} (hi : i ∉ S_ref) :
    fockCphAut (K := K) S_ref (cphA i) = cphA i := by
  change CliffordAlgebra.map (phSwapIsom S_ref) (cphA i) = cphA i
  unfold cphA
  rw [CliffordAlgebra.map_apply_ι]
  congr 1
  ext j
  · simp only [phSwapIsom_apply, phSwapLinear_fst]
    split_ifs with h
    · have hij : j ≠ i := fun he => hi (he ▸ h)
      simp [hij]
    · rfl
  · simp only [phSwapIsom_apply, phSwapLinear_snd]
    split_ifs with h
    · have hij : j ≠ i := fun he => hi (he ▸ h)
      simp [hij]
    · rfl

private def realDualProj (n_orb : ℕ) (v : Nucleon1Space ℝ n_orb) :
    InfoGeometry.Clifford.Dual (Nucleon1Space ℝ n_orb) :=
  ∑ i : Nucleon1Idx n_orb, v i • fockProj n_orb i

private theorem realDualProj_apply (n_orb : ℕ) (v u : Nucleon1Space ℝ n_orb) :
    realDualProj n_orb v u = ∑ i : Nucleon1Idx n_orb, v i * u i := by
  unfold realDualProj fockProj
  simp [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

private def phToRealFockLinear (n_orb : ℕ) :
    DoubledNucleon1Space ℝ n_orb →ₗ[ℝ]
      Module.End ℝ (InfoGeometry.Clifford.FockSpaceCAR.FockSpace (Nucleon1Space ℝ n_orb)) where
  toFun x :=
    InfoGeometry.Clifford.FockSpaceCAR.creation x.1 +
      InfoGeometry.Clifford.FockSpaceCAR.annihilation (realDualProj n_orb x.2)
  map_add' x y := by
    refine LinearMap.ext fun ψ => ?_
    change InfoGeometry.Clifford.FockSpaceCAR.creation (x.1 + y.1) ψ +
        InfoGeometry.Clifford.FockSpaceCAR.annihilation (realDualProj n_orb (x.2 + y.2)) ψ =
      (InfoGeometry.Clifford.FockSpaceCAR.creation x.1 ψ +
          InfoGeometry.Clifford.FockSpaceCAR.annihilation (realDualProj n_orb x.2) ψ) +
        (InfoGeometry.Clifford.FockSpaceCAR.creation y.1 ψ +
          InfoGeometry.Clifford.FockSpaceCAR.annihilation (realDualProj n_orb y.2) ψ)
    have hc : InfoGeometry.Clifford.FockSpaceCAR.creation (x.1 + y.1) ψ =
        InfoGeometry.Clifford.FockSpaceCAR.creation x.1 ψ +
          InfoGeometry.Clifford.FockSpaceCAR.creation y.1 ψ :=
      LinearMap.congr_fun
        (InfoGeometry.Clifford.FockSpaceCAR.creationOperator.map_add x.1 y.1) ψ
    have hsum : realDualProj n_orb (x.2 + y.2) =
        realDualProj n_orb x.2 + realDualProj n_orb y.2 := by
      unfold realDualProj
      simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    have ha : InfoGeometry.Clifford.FockSpaceCAR.annihilation (realDualProj n_orb (x.2 + y.2)) ψ =
        InfoGeometry.Clifford.FockSpaceCAR.annihilation (realDualProj n_orb x.2) ψ +
        InfoGeometry.Clifford.FockSpaceCAR.annihilation (realDualProj n_orb y.2) ψ := by
      rw [hsum]
      exact LinearMap.congr_fun
        (InfoGeometry.Clifford.FockSpaceCAR.annihilationOperator.map_add
          (realDualProj n_orb x.2) (realDualProj n_orb y.2)) ψ
    rw [hc, ha]
    abel
  map_smul' c x := by
    refine LinearMap.ext fun ψ => ?_
    change InfoGeometry.Clifford.FockSpaceCAR.creation (c • x.1) ψ +
        InfoGeometry.Clifford.FockSpaceCAR.annihilation (realDualProj n_orb (c • x.2)) ψ =
      c • (InfoGeometry.Clifford.FockSpaceCAR.creation x.1 ψ +
        InfoGeometry.Clifford.FockSpaceCAR.annihilation (realDualProj n_orb x.2) ψ)
    have hc : InfoGeometry.Clifford.FockSpaceCAR.creation (c • x.1) ψ =
        c • InfoGeometry.Clifford.FockSpaceCAR.creation x.1 ψ :=
      LinearMap.congr_fun
        (InfoGeometry.Clifford.FockSpaceCAR.creationOperator.map_smul c x.1) ψ
    have hsm : realDualProj n_orb (c • x.2) = c • realDualProj n_orb x.2 := by
      unfold realDualProj
      simp [Pi.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum]
    have ha : InfoGeometry.Clifford.FockSpaceCAR.annihilation (realDualProj n_orb (c • x.2)) ψ =
        c • InfoGeometry.Clifford.FockSpaceCAR.annihilation (realDualProj n_orb x.2) ψ := by
      rw [hsm]
      exact LinearMap.congr_fun
        (InfoGeometry.Clifford.FockSpaceCAR.annihilationOperator.map_smul c
          (realDualProj n_orb x.2)) ψ
    rw [hc, ha, smul_add]

/-- Compatibility algebra homomorphism mapping `CliffordAlgebra (Q_ph ℝ n_orb)` into
`End_ℝ(FockSpace (Nucleon1Space ℝ n_orb))` via `fockRealCAR`. -/
def fockCliffordToRealCAR (n_orb : ℕ) :
    CliffordAlgebra (Q_ph ℝ n_orb) →ₐ[ℝ]
      Module.End ℝ (InfoGeometry.Clifford.FockSpaceCAR.FockSpace (Nucleon1Space ℝ n_orb)) :=
  CliffordAlgebra.lift (Q_ph ℝ n_orb)
    ⟨phToRealFockLinear n_orb, fun x => by
      refine LinearMap.ext fun ψ => ?_
      change (InfoGeometry.Clifford.FockSpaceCAR.creation x.1 +
          InfoGeometry.Clifford.FockSpaceCAR.annihilation (realDualProj n_orb x.2))
          (InfoGeometry.Clifford.FockSpaceCAR.creation x.1 ψ +
            InfoGeometry.Clifford.FockSpaceCAR.annihilation (realDualProj n_orb x.2) ψ) =
        (algebraMap ℝ (Module.End ℝ _) (Q_ph ℝ n_orb x)) ψ
      simp only [LinearMap.add_apply]
      have hsq := InfoGeometry.Clifford.FockSpaceCAR.creation_annihilation_sum_sq
        x.1 (realDualProj n_orb x.2) ψ
      rw [hsq, realDualProj_apply, Algebra.algebraMap_eq_smul_one]
      simp only [LinearMap.smul_apply, one_apply_eq_self]
      congr 1
      rw [Q_ph_apply]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _⟩

@[simp] theorem fockCliffordToRealCAR_adag (n_orb : ℕ) (i : Nucleon1Idx n_orb) :
    fockCliffordToRealCAR n_orb (cphAdag i) = (fockRealCAR n_orb).adag i := by
  unfold fockCliffordToRealCAR cphAdag
  rw [CliffordAlgebra.lift_ι_apply]
  refine LinearMap.ext fun ψ => ?_
  have hzero : realDualProj n_orb (0 : Nucleon1Space ℝ n_orb) = 0 := by
    unfold realDualProj; simp
  have ha0 : InfoGeometry.Clifford.FockSpaceCAR.annihilation
      (0 : InfoGeometry.Clifford.Dual (Nucleon1Space ℝ n_orb)) = 0 := by
    refine LinearMap.ext fun φ => ?_
    simp [InfoGeometry.Clifford.FockSpaceCAR.annihilation, InfoGeometry.Clifford.intAction]
  change InfoGeometry.Clifford.FockSpaceCAR.creation (Pi.single i 1) ψ +
      InfoGeometry.Clifford.FockSpaceCAR.annihilation (realDualProj n_orb 0) ψ =
    InfoGeometry.Clifford.FockSpaceCAR.creation (fockBasisVec n_orb i) ψ
  rw [hzero, ha0, LinearMap.zero_apply, add_zero]
  rfl

@[simp] theorem fockCliffordToRealCAR_a (n_orb : ℕ) (i : Nucleon1Idx n_orb) :
    fockCliffordToRealCAR n_orb (cphA i) = (fockRealCAR n_orb).a i := by
  unfold fockCliffordToRealCAR cphA
  rw [CliffordAlgebra.lift_ι_apply]
  refine LinearMap.ext fun ψ => ?_
  have hc0 : InfoGeometry.Clifford.FockSpaceCAR.creation (0 : Nucleon1Space ℝ n_orb) = 0 := by
    refine LinearMap.ext fun φ => ?_
    simp [InfoGeometry.Clifford.FockSpaceCAR.creation, InfoGeometry.Clifford.extAction]
  have hproj : realDualProj n_orb (Pi.single i (1 : ℝ)) = fockProj n_orb i := by
    unfold realDualProj
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  change InfoGeometry.Clifford.FockSpaceCAR.creation (0 : Nucleon1Space ℝ n_orb) ψ +
      InfoGeometry.Clifford.FockSpaceCAR.annihilation (realDualProj n_orb (Pi.single i 1)) ψ =
    InfoGeometry.Clifford.FockSpaceCAR.annihilation (fockProj n_orb i) ψ
  rw [hc0, LinearMap.zero_apply, zero_add, hproj]

/-- `fockCliffordToRealCAR` intertwines the functorial Clifford automorphism `fockCphAut S_ref`
with `phRefTransform S_ref (fockRealCAR n_orb)` on all creation and annihilation generators. -/
theorem fockCliffordToRealCAR_intertwines_phRefTransform (n_orb : ℕ)
    (S_ref : Finset (Nucleon1Idx n_orb)) (i : Nucleon1Idx n_orb) :
    fockCliffordToRealCAR n_orb (fockCphAut S_ref (cphAdag i)) =
        (phRefTransform S_ref (fockRealCAR n_orb)).adag i ∧
    fockCliffordToRealCAR n_orb (fockCphAut S_ref (cphA i)) =
        (phRefTransform S_ref (fockRealCAR n_orb)).a i := by
  by_cases hi : i ∈ S_ref
  · simp only [phRefTransform, hi, ↓reduceIte]
    rw [fockCphAut_adag_mem S_ref hi, fockCphAut_a_mem S_ref hi,
      fockCliffordToRealCAR_a, fockCliffordToRealCAR_adag]
    exact ⟨rfl, rfl⟩
  · simp only [phRefTransform, hi, ↓reduceIte]
    rw [fockCphAut_adag_notMem S_ref hi, fockCphAut_a_notMem S_ref hi,
      fockCliffordToRealCAR_adag, fockCliffordToRealCAR_a]
    exact ⟨rfl, rfl⟩

/-- Non-commutativity witness on `CliffordAlgebra (Q_ph ℝ n_orb)` (`0 < n_orb`):
`a_i * a†_i ≠ a†_i * a_i` (via `fockCliffordToRealCAR` evaluated on the Fock vacuum `1`). -/
theorem cph_noncomm {n_orb : ℕ} (hn : 0 < n_orb) :
    let i0 : Nucleon1Idx n_orb := (⟨0, hn⟩, 0, 0)
    cphA (K := ℝ) i0 * cphAdag (K := ℝ) i0 ≠ cphAdag (K := ℝ) i0 * cphA (K := ℝ) i0 := by
  intro i0 h
  have h1 := congrArg (fun x => (fockCliffordToRealCAR n_orb x)
    (1 : InfoGeometry.Clifford.FockSpaceCAR.FockSpace (Nucleon1Space ℝ n_orb))) h
  simp only [map_mul, fockCliffordToRealCAR_a, fockCliffordToRealCAR_adag,
    mul_apply_eq_comp] at h1
  have ha1 : (fockRealCAR n_orb).a i0
      (1 : InfoGeometry.Clifford.FockSpaceCAR.FockSpace (Nucleon1Space ℝ n_orb)) = 0 :=
    InfoGeometry.Clifford.FockSpaceCAR.annihilation_vacuum (fockProj n_orb i0)
  have hcar := InfoGeometry.Clifford.FockSpaceCAR.annihilation_creation_vacuum
    (fockProj n_orb i0) (fockBasisVec n_orb i0)
  have hev : fockProj n_orb i0 (fockBasisVec n_orb i0) = 1 := by
    simp [fockProj, fockBasisVec]
  rw [hev, one_smul] at hcar
  change (fockRealCAR n_orb).a i0 ((fockRealCAR n_orb).adag i0 1) =
    (fockRealCAR n_orb).adag i0 ((fockRealCAR n_orb).a i0 1) at h1
  rw [ha1, map_zero] at h1
  have hlhs : (fockRealCAR n_orb).a i0 ((fockRealCAR n_orb).adag i0 1) = 1 := hcar
  rw [hlhs] at h1
  exact one_ne_zero h1

/-- Non-commutativity witness for `spinFockLieHom` on `FockAlgebra ℂ n_orb` (`0 < n_orb`). -/
theorem spinFockLieHom_noncomm {n_orb : ℕ} (hn : 0 < n_orb) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; 1, 0]
    spinFockLieHom n_orb A * spinFockLieHom n_orb B ≠
      spinFockLieHom n_orb B * spinFockLieHom n_orb A := by
  intro A B h
  let idx0 : Nucleon1Idx n_orb := (⟨0, hn⟩, 0, 0)
  let idx1 : Nucleon1Idx n_orb := (⟨0, hn⟩, 1, 0)
  have h1 := LinearMap.congr_fun h (ι ℂ (Pi.single idx1 (1 : ℂ)))
  simp only [mul_apply_eq_comp, spinFockLieHom, LieHom.comp_apply,
    AlgHom.toLieHom_apply, fockDerivLieHom_apply, fockDerivLift,
    InfoGeometry.CliffordExteriorLift.exteriorLift_ι] at h1
  have hAB : toEnd1 (K := ℂ) (liftSpinAlg (n_orb := n_orb) A)
      (toEnd1 (K := ℂ) (liftSpinAlg (n_orb := n_orb) B) (Pi.single idx1 (1 : ℂ))) =
      Pi.single idx0 (1 : ℂ) := by
    have hmul : toEnd1 (K := ℂ) (liftSpinAlg (n_orb := n_orb) A)
        (toEnd1 (K := ℂ) (liftSpinAlg (n_orb := n_orb) B) (Pi.single idx1 (1 : ℂ))) =
        toEnd1 (K := ℂ) (liftSpinAlg (n_orb := n_orb) (A * B)) (Pi.single idx1 (1 : ℂ)) := by
      rw [map_mul, map_mul]
      rfl
    have hABm : A * B = !![(0 : ℂ), 1; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmul, hABm]
    ext idx
    change (Matrix.toLin' (liftSpinAlg !![(0 : ℂ), 1; 0, 0]) (Pi.single idx1 1)) idx = _
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single idx1]
    · rcases idx with ⟨o, s, t⟩
      fin_cases s <;> by_cases ho : o = ⟨0, hn⟩ <;> by_cases ht : t = 0 <;>
        simp [idx0, idx1, ho, ht, Prod.ext_iff]
    · intro x _ hx; simp [hx]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hBA : toEnd1 (K := ℂ) (liftSpinAlg (n_orb := n_orb) B)
      (toEnd1 (K := ℂ) (liftSpinAlg (n_orb := n_orb) A) (Pi.single idx1 (1 : ℂ))) = 0 := by
    have hmul : toEnd1 (K := ℂ) (liftSpinAlg (n_orb := n_orb) B)
        (toEnd1 (K := ℂ) (liftSpinAlg (n_orb := n_orb) A) (Pi.single idx1 (1 : ℂ))) =
        toEnd1 (K := ℂ) (liftSpinAlg (n_orb := n_orb) (B * A)) (Pi.single idx1 (1 : ℂ)) := by
      rw [map_mul, map_mul]
      rfl
    have hBAm : B * A = !![(0 : ℂ), 0; 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmul, hBAm]
    ext idx
    change (Matrix.toLin' (liftSpinAlg !![(0 : ℂ), 0; 1, 0]) (Pi.single idx1 1)) idx = 0
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single idx1]
    · rcases idx with ⟨o, s, t⟩
      by_cases ho : o = ⟨0, hn⟩ <;> by_cases ht : t = 0 <;> fin_cases s <;>
        simp [idx1, ho, ht]
    · intro x _ hx; simp [hx]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hAB, hBA, map_zero] at h1
  have h0 := (ExteriorAlgebra.ι_eq_zero_iff (R := ℂ) (M := Nucleon1Space ℂ n_orb)
    (Pi.single idx0 (1 : ℂ))).mp h1
  have h00 := congrFun h0 idx0
  simp [idx0] at h00

end ParticleHoleClifford

-- ============================================================================
-- Section 4: `fockSU2Rep`, `fockSphericalTensorLift`, E3 Witness, & Selection Rules
-- ============================================================================

section FockSelectionRules

/-- Functorial lift of any single-particle `SU2Rep K V` to `ExteriorAlgebra K V` via `dΓ`. -/
def fockSU2Rep {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (rep : SU2Rep K V) : SU2Rep K (ExteriorAlgebra K V) where
  J_zero := fockDerivLift rep.J_zero
  J_plus := fockDerivLift rep.J_plus
  J_minus := fockDerivLift rep.J_minus
  comm_zero_plus := by
    rw [← fockDerivLift_comm]
    change fockDerivLift (rep.J_zero * rep.J_plus - rep.J_plus * rep.J_zero) =
      fockDerivLift rep.J_plus
    rw [rep.comm_zero_plus]
  comm_zero_minus := by
    rw [← fockDerivLift_comm]
    change fockDerivLift (rep.J_zero * rep.J_minus - rep.J_minus * rep.J_zero) =
      -fockDerivLift rep.J_minus
    rw [rep.comm_zero_minus,
      show (-rep.J_minus) = (-1 : K) • rep.J_minus from (neg_one_smul K _).symm,
      fockDerivLift_smul]
    exact neg_one_smul K (fockDerivLift rep.J_minus)
  comm_plus_minus := by
    rw [← fockDerivLift_comm]
    change fockDerivLift (rep.J_plus * rep.J_minus - rep.J_minus * rep.J_plus) =
      (2 : K) • fockDerivLift rep.J_zero
    rw [rep.comm_plus_minus, fockDerivLift_smul]

/-- Functorial lift of any single-particle `SphericalTensorOperator rep lam cPlus cMinus`
to `fockSU2Rep rep` on `ExteriorAlgebra K V` via `dΓ`. -/
def fockSphericalTensorLift {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {rep : SU2Rep K V} {lam : ℕ} {cPlus cMinus : ℤ → K}
    (T : SphericalTensorOperator rep lam cPlus cMinus) :
    SphericalTensorOperator (fockSU2Rep rep) lam cPlus cMinus where
  comp q := fockDerivLift (T.comp q)
  support_zero q hq := by rw [T.support_zero q hq, fockDerivLift_zero]
  comm_J_zero q := by
    change fockDerivLift rep.J_zero * fockDerivLift (T.comp q) -
        fockDerivLift (T.comp q) * fockDerivLift rep.J_zero =
      (q : K) • fockDerivLift (T.comp q)
    rw [← fockDerivLift_comm]
    change fockDerivLift (rep.J_zero * T.comp q - T.comp q * rep.J_zero) =
      (q : K) • fockDerivLift (T.comp q)
    rw [T.comm_J_zero q, fockDerivLift_smul]
  comm_J_plus q := by
    change fockDerivLift rep.J_plus * fockDerivLift (T.comp q) -
        fockDerivLift (T.comp q) * fockDerivLift rep.J_plus =
      cPlus q • fockDerivLift (T.comp (q + 1))
    rw [← fockDerivLift_comm]
    change fockDerivLift (rep.J_plus * T.comp q - T.comp q * rep.J_plus) =
      cPlus q • fockDerivLift (T.comp (q + 1))
    rw [T.comm_J_plus q, fockDerivLift_smul]
  comm_J_minus q := by
    change fockDerivLift rep.J_minus * fockDerivLift (T.comp q) -
        fockDerivLift (T.comp q) * fockDerivLift rep.J_minus =
      cMinus q • fockDerivLift (T.comp (q - 1))
    rw [← fockDerivLift_comm]
    change fockDerivLift (rep.J_minus * T.comp q - T.comp q * rep.J_minus) =
      cMinus q • fockDerivLift (T.comp (q - 1))
    rw [T.comm_J_minus q, fockDerivLift_smul]

/-- On `ι K v`, `fockSphericalTensorLift T` reduces to `T` on the single-particle space. -/
@[simp] theorem fockSphericalTensorLift_ι {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {rep : SU2Rep K V} {lam : ℕ} {cPlus cMinus : ℤ → K}
    (T : SphericalTensorOperator rep lam cPlus cMinus) (q : ℤ) (v : V) :
    (fockSphericalTensorLift T).comp q (ι K v) = ι K (T.comp q v) := by
  simp [fockSphericalTensorLift, fockDerivLift]

/-! ### Concrete Non-Vacuous `lam = 3` (`E3`) Octupole Tensor Witness on `j = 3/2` -/

private noncomputable def s2 : ℂ := (Real.sqrt 2 : ℂ)
private noncomputable def s3 : ℂ := (Real.sqrt 3 : ℂ)
private noncomputable def s5 : ℂ := (Real.sqrt 5 : ℂ)

private lemma s2_sq : s2 * s2 = 2 := by
  unfold s2
  exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma s3_sq : s3 * s3 = 3 := by
  unfold s3
  exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)

private lemma s5_sq : s5 * s5 = 5 := by
  unfold s5
  exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)

private lemma s2_pow : s2 ^ 2 = 2 := by rw [sq, s2_sq]
private lemma s3_pow : s3 ^ 2 = 3 := by rw [sq, s3_sq]
private lemma s5_pow : s5 ^ 2 = 5 := by rw [sq, s5_sq]

private lemma s2_ne : s2 ≠ 0 := by
  unfold s2
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'

private lemma s3_ne : s3 ≠ 0 := by
  unfold s3
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'

private lemma s5_ne : s5 ≠ 0 := by
  unfold s5
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'

/-- Explicit `j = 3/2` `su(2)` generator matrices on `Fin 4 → ℂ`
(basis ordering `m = +3/2, +1/2, -1/2, -3/2`). -/
def spinThreeHalfJ0Mat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(3 / 2 : ℂ), 0, 0, 0;
     0, 1 / 2, 0, 0;
     0, 0, -1 / 2, 0;
     0, 0, 0, -3 / 2]

def spinThreeHalfJPlusMat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, s3, 0, 0;
     0, 0, 2, 0;
     0, 0, 0, s3;
     0, 0, 0, 0]

def spinThreeHalfJMinusMat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0;
     s3, 0, 0, 0;
     0, 2, 0, 0;
     0, 0, s3, 0]

private theorem spinThreeHalf_comm_0p :
    spinThreeHalfJ0Mat * spinThreeHalfJPlusMat - spinThreeHalfJPlusMat * spinThreeHalfJ0Mat =
      spinThreeHalfJPlusMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinThreeHalfJ0Mat, spinThreeHalfJPlusMat] <;>
    ring

private theorem spinThreeHalf_comm_0m :
    spinThreeHalfJ0Mat * spinThreeHalfJMinusMat - spinThreeHalfJMinusMat * spinThreeHalfJ0Mat =
      -spinThreeHalfJMinusMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinThreeHalfJ0Mat, spinThreeHalfJMinusMat] <;>
    ring

private theorem spinThreeHalf_comm_pm :
    spinThreeHalfJPlusMat * spinThreeHalfJMinusMat -
        spinThreeHalfJMinusMat * spinThreeHalfJPlusMat =
      (2 : ℂ) • spinThreeHalfJ0Mat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinThreeHalfJ0Mat, spinThreeHalfJPlusMat, spinThreeHalfJMinusMat, s3_sq] <;>
    norm_num

/-- Concrete non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem matrix_fin2_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  matrix_fin2_complex_noncomm

/-- Concrete non-commutativity witness for `Matrix (Fin 4) (Fin 4) ℂ`
(realized by `spinThreeHalfJPlusMat` and `spinThreeHalfJMinusMat`). -/
theorem matrix_fin4_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A * B ≠ B * A := by
  refine ⟨spinThreeHalfJPlusMat, spinThreeHalfJMinusMat, ?_⟩
  intro h
  have hsub : spinThreeHalfJPlusMat * spinThreeHalfJMinusMat -
      spinThreeHalfJMinusMat * spinThreeHalfJPlusMat = 0 := sub_eq_zero.mpr h
  rw [spinThreeHalf_comm_pm] at hsub
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 0) hsub
  simp [spinThreeHalfJ0Mat] at h00

/-- Concrete spin-`3/2` representation `SU2Rep ℂ (Fin 4 → ℂ)`. -/
def spinThreeHalfSU2Rep : SU2Rep ℂ (Fin 4 → ℂ) where
  J_zero := Matrix.toLin' spinThreeHalfJ0Mat
  J_plus := Matrix.toLin' spinThreeHalfJPlusMat
  J_minus := Matrix.toLin' spinThreeHalfJMinusMat
  comm_zero_plus := by
    change (Matrix.toLin' spinThreeHalfJ0Mat).comp (Matrix.toLin' spinThreeHalfJPlusMat) -
        (Matrix.toLin' spinThreeHalfJPlusMat).comp (Matrix.toLin' spinThreeHalfJ0Mat) =
      Matrix.toLin' spinThreeHalfJPlusMat
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_sub, spinThreeHalf_comm_0p]
  comm_zero_minus := by
    change (Matrix.toLin' spinThreeHalfJ0Mat).comp (Matrix.toLin' spinThreeHalfJMinusMat) -
        (Matrix.toLin' spinThreeHalfJMinusMat).comp (Matrix.toLin' spinThreeHalfJ0Mat) =
      -Matrix.toLin' spinThreeHalfJMinusMat
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_sub, ← map_neg, spinThreeHalf_comm_0m]
  comm_plus_minus := by
    change (Matrix.toLin' spinThreeHalfJPlusMat).comp (Matrix.toLin' spinThreeHalfJMinusMat) -
        (Matrix.toLin' spinThreeHalfJMinusMat).comp (Matrix.toLin' spinThreeHalfJPlusMat) =
      (2 : ℂ) • Matrix.toLin' spinThreeHalfJ0Mat
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_sub, ← map_smul, spinThreeHalf_comm_pm]

/-- Explicit matrix components `T_q^(3)` of the non-zero rank-3 (`E3`) octupole tensor
on `Fin 4 → ℂ`, normalized so `octupoleMat 3 = E_{0,3}`. -/
def octupoleMat (q : ℤ) : Matrix (Fin 4) (Fin 4) ℂ :=
  if q = 3 then
    !![0, 0, 0, 1;
       0, 0, 0, 0;
       0, 0, 0, 0;
       0, 0, 0, 0]
  else if q = 2 then
    !![0, 0, -(1 / s2), 0;
       0, 0, 0, 1 / s2;
       0, 0, 0, 0;
       0, 0, 0, 0]
  else if q = 1 then
    !![0, 1 / s5, 0, 0;
       0, 0, -(s3 / s5), 0;
       0, 0, 0, 1 / s5;
       0, 0, 0, 0]
  else if q = 0 then
    !![-(1 / (2 * s5)), 0, 0, 0;
       0, 3 / (2 * s5), 0, 0;
       0, 0, -(3 / (2 * s5)), 0;
       0, 0, 0, 1 / (2 * s5)]
  else if q = -1 then
    !![0, 0, 0, 0;
       -(1 / s5), 0, 0, 0;
       0, s3 / s5, 0, 0;
       0, 0, -(1 / s5), 0]
  else if q = -2 then
    !![0, 0, 0, 0;
       0, 0, 0, 0;
       -(1 / s2), 0, 0, 0;
       0, 1 / s2, 0, 0]
  else if q = -3 then
    !![0, 0, 0, 0;
       0, 0, 0, 0;
       0, 0, 0, 0;
       -1, 0, 0, 0]
  else 0

private lemma sqrt_prod_coe (a b : ℝ) (ha : 0 ≤ a) :
    ((Real.sqrt (a * b) : ℝ) : ℂ) = ((Real.sqrt a : ℝ) : ℂ) * ((Real.sqrt b : ℝ) : ℂ) := by
  exact_mod_cast Real.sqrt_mul ha b

private lemma racahPlus3_vals :
    racahPlus 3 3 = 0 ∧
    racahPlus 3 2 = s2 * s3 ∧
    racahPlus 3 1 = s2 * s5 ∧
    racahPlus 3 0 = 2 * s3 ∧
    racahPlus 3 (-1) = 2 * s3 ∧
    racahPlus 3 (-2) = s2 * s5 ∧
    racahPlus 3 (-3) = s2 * s3 ∧
    racahPlus 3 (-4) = 0 := by
  unfold racahPlus s2 s3 s5
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · have h : (((3 : ℕ) : ℝ) - (2 : ℤ)) * (((3 : ℕ) : ℝ) + (2 : ℤ) + 1) = 2 * 3 := by norm_num
    rw [h]; exact sqrt_prod_coe 2 3 (by norm_num)
  · have h : (((3 : ℕ) : ℝ) - (1 : ℤ)) * (((3 : ℕ) : ℝ) + (1 : ℤ) + 1) = 2 * 5 := by norm_num
    rw [h]; exact sqrt_prod_coe 2 5 (by norm_num)
  · have h : (((3 : ℕ) : ℝ) - (0 : ℤ)) * (((3 : ℕ) : ℝ) + (0 : ℤ) + 1) = 4 * 3 := by norm_num
    rw [h, sqrt_prod_coe 4 3 (by norm_num)]
    have h4 : ((Real.sqrt 4 : ℝ) : ℂ) = 2 := by
      exact_mod_cast (show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    rw [h4]
  · have h : (((3 : ℕ) : ℝ) - ((-1 : ℤ) : ℝ)) * (((3 : ℕ) : ℝ) + ((-1 : ℤ) : ℝ) + 1) = 4 * 3 := by
      norm_num
    push_cast at h ⊢
    rw [h, sqrt_prod_coe 4 3 (by norm_num)]
    have h4 : ((Real.sqrt 4 : ℝ) : ℂ) = 2 := by
      exact_mod_cast (show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    rw [h4]
  · have h : (((3 : ℕ) : ℝ) - ((-2 : ℤ) : ℝ)) * (((3 : ℕ) : ℝ) + ((-2 : ℤ) : ℝ) + 1) = 2 * 5 := by
      norm_num
    push_cast at h ⊢
    rw [h]; exact sqrt_prod_coe 2 5 (by norm_num)
  · have h : (((3 : ℕ) : ℝ) - ((-3 : ℤ) : ℝ)) * (((3 : ℕ) : ℝ) + ((-3 : ℤ) : ℝ) + 1) = 2 * 3 := by
      norm_num
    push_cast at h ⊢
    rw [h]; exact sqrt_prod_coe 2 3 (by norm_num)

private lemma racahMinus3_vals :
    racahMinus 3 4 = 0 ∧
    racahMinus 3 3 = s2 * s3 ∧
    racahMinus 3 2 = s2 * s5 ∧
    racahMinus 3 1 = 2 * s3 ∧
    racahMinus 3 0 = 2 * s3 ∧
    racahMinus 3 (-1) = s2 * s5 ∧
    racahMinus 3 (-2) = s2 * s3 ∧
    racahMinus 3 (-3) = 0 := by
  unfold racahMinus s2 s3 s5
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · have h : (((3 : ℕ) : ℝ) + (3 : ℤ)) * (((3 : ℕ) : ℝ) - (3 : ℤ) + 1) = 2 * 3 := by norm_num
    rw [h]; exact sqrt_prod_coe 2 3 (by norm_num)
  · have h : (((3 : ℕ) : ℝ) + (2 : ℤ)) * (((3 : ℕ) : ℝ) - (2 : ℤ) + 1) = 2 * 5 := by norm_num
    rw [h]; exact sqrt_prod_coe 2 5 (by norm_num)
  · have h : (((3 : ℕ) : ℝ) + (1 : ℤ)) * (((3 : ℕ) : ℝ) - (1 : ℤ) + 1) = 4 * 3 := by norm_num
    rw [h, sqrt_prod_coe 4 3 (by norm_num)]
    have h4 : ((Real.sqrt 4 : ℝ) : ℂ) = 2 := by
      exact_mod_cast (show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    rw [h4]
  · have h : (((3 : ℕ) : ℝ) + (0 : ℤ)) * (((3 : ℕ) : ℝ) - (0 : ℤ) + 1) = 4 * 3 := by norm_num
    rw [h, sqrt_prod_coe 4 3 (by norm_num)]
    have h4 : ((Real.sqrt 4 : ℝ) : ℂ) = 2 := by
      exact_mod_cast (show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    rw [h4]
  · have h : (((3 : ℕ) : ℝ) + ((-1 : ℤ) : ℝ)) * (((3 : ℕ) : ℝ) - ((-1 : ℤ) : ℝ) + 1) = 2 * 5 := by
      norm_num
    push_cast at h ⊢
    rw [h]; exact sqrt_prod_coe 2 5 (by norm_num)
  · have h : (((3 : ℕ) : ℝ) + ((-2 : ℤ) : ℝ)) * (((3 : ℕ) : ℝ) - ((-2 : ℤ) : ℝ) + 1) = 2 * 3 := by
      norm_num
    push_cast at h ⊢
    rw [h]; exact sqrt_prod_coe 2 3 (by norm_num)

private lemma octupoleMat_comm_J0_3 :
    spinThreeHalfJ0Mat * octupoleMat 3 - octupoleMat 3 * spinThreeHalfJ0Mat =
      (3 : ℂ) • octupoleMat 3 := by
  unfold octupoleMat; simp only [↓reduceIte]
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinThreeHalfJ0Mat]; ring

private lemma octupoleMat_comm_J0_2 :
    spinThreeHalfJ0Mat * octupoleMat 2 - octupoleMat 2 * spinThreeHalfJ0Mat =
      (2 : ℂ) • octupoleMat 2 := by
  unfold octupoleMat; simp only [show (2 : ℤ) ≠ 3 by decide, ↓reduceIte]
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinThreeHalfJ0Mat] <;> ring

private lemma octupoleMat_comm_J0_1 :
    spinThreeHalfJ0Mat * octupoleMat 1 - octupoleMat 1 * spinThreeHalfJ0Mat =
      (1 : ℂ) • octupoleMat 1 := by
  unfold octupoleMat
  simp only [show (1 : ℤ) ≠ 3 by decide, show (1 : ℤ) ≠ 2 by decide, ↓reduceIte]
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinThreeHalfJ0Mat] <;> ring

private lemma octupoleMat_comm_J0_0 :
    spinThreeHalfJ0Mat * octupoleMat 0 - octupoleMat 0 * spinThreeHalfJ0Mat =
      (0 : ℂ) • octupoleMat 0 := by
  unfold octupoleMat
  simp only [show (0 : ℤ) ≠ 3 by decide, show (0 : ℤ) ≠ 2 by decide,
    show (0 : ℤ) ≠ 1 by decide, ↓reduceIte]
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinThreeHalfJ0Mat] <;> ring

private lemma octupoleMat_comm_J0_m1 :
    spinThreeHalfJ0Mat * octupoleMat (-1) - octupoleMat (-1) * spinThreeHalfJ0Mat =
      (-1 : ℂ) • octupoleMat (-1) := by
  unfold octupoleMat
  simp only [show (-1 : ℤ) ≠ 3 by decide, show (-1 : ℤ) ≠ 2 by decide,
    show (-1 : ℤ) ≠ 1 by decide, show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte]
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinThreeHalfJ0Mat] <;> ring

private lemma octupoleMat_comm_J0_m2 :
    spinThreeHalfJ0Mat * octupoleMat (-2) - octupoleMat (-2) * spinThreeHalfJ0Mat =
      (-2 : ℂ) • octupoleMat (-2) := by
  unfold octupoleMat
  simp only [show (-2 : ℤ) ≠ 3 by decide, show (-2 : ℤ) ≠ 2 by decide,
    show (-2 : ℤ) ≠ 1 by decide, show (-2 : ℤ) ≠ 0 by decide,
    show (-2 : ℤ) ≠ -1 by decide, ↓reduceIte]
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinThreeHalfJ0Mat] <;> ring

private lemma octupoleMat_comm_J0_m3 :
    spinThreeHalfJ0Mat * octupoleMat (-3) - octupoleMat (-3) * spinThreeHalfJ0Mat =
      (-3 : ℂ) • octupoleMat (-3) := by
  unfold octupoleMat
  simp only [show (-3 : ℤ) ≠ 3 by decide, show (-3 : ℤ) ≠ 2 by decide,
    show (-3 : ℤ) ≠ 1 by decide, show (-3 : ℤ) ≠ 0 by decide,
    show (-3 : ℤ) ≠ -1 by decide, show (-3 : ℤ) ≠ -2 by decide, ↓reduceIte]
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinThreeHalfJ0Mat]; ring

private lemma octupoleMat_comm_J0 (q : ℤ) :
    spinThreeHalfJ0Mat * octupoleMat q - octupoleMat q * spinThreeHalfJ0Mat =
      (q : ℂ) • octupoleMat q := by
  by_cases h3 : q = 3
  · subst h3; simpa using octupoleMat_comm_J0_3
  · by_cases h2 : q = 2
    · subst h2; simpa using octupoleMat_comm_J0_2
    · by_cases h1 : q = 1
      · subst h1; simpa using octupoleMat_comm_J0_1
      · by_cases h0 : q = 0
        · subst h0; simpa using octupoleMat_comm_J0_0
        · by_cases hm1 : q = -1
          · subst hm1; simpa using octupoleMat_comm_J0_m1
          · by_cases hm2 : q = -2
            · subst hm2; simpa using octupoleMat_comm_J0_m2
            · by_cases hm3 : q = -3
              · subst hm3; simpa using octupoleMat_comm_J0_m3
              · simp [octupoleMat, h3, h2, h1, h0, hm1, hm2, hm3]

private lemma octupoleMat_comm_Jp_2 :
    spinThreeHalfJPlusMat * octupoleMat 2 - octupoleMat 2 * spinThreeHalfJPlusMat =
      racahPlus 3 2 • octupoleMat 3 := by
  rw [racahPlus3_vals.2.1]
  unfold octupoleMat
  simp only [show (2 : ℤ) ≠ 3 by decide, ↓reduceIte]
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinThreeHalfJPlusMat]
  field_simp [s2_ne]
  ring_nf; simp [s2_pow]

private lemma octupoleMat_comm_Jp_1 :
    spinThreeHalfJPlusMat * octupoleMat 1 - octupoleMat 1 * spinThreeHalfJPlusMat =
      racahPlus 3 1 • octupoleMat 2 := by
  rw [racahPlus3_vals.2.2.1]
  unfold octupoleMat
  simp only [show (1 : ℤ) ≠ 3 by decide, show (1 : ℤ) ≠ 2 by decide,
    show (2 : ℤ) ≠ 3 by decide, ↓reduceIte]
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinThreeHalfJPlusMat]
  all_goals field_simp [s2_ne, s5_ne]
  all_goals ring_nf
  all_goals (simp [s3_pow, s5_pow]; norm_num)

private lemma octupoleMat_comm_Jp_0 :
    spinThreeHalfJPlusMat * octupoleMat 0 - octupoleMat 0 * spinThreeHalfJPlusMat =
      racahPlus 3 0 • octupoleMat 1 := by
  rw [racahPlus3_vals.2.2.2.1]
  unfold octupoleMat
  simp only [show (0 : ℤ) ≠ 3 by decide, show (0 : ℤ) ≠ 2 by decide,
    show (0 : ℤ) ≠ 1 by decide, show (1 : ℤ) ≠ 3 by decide,
    show (1 : ℤ) ≠ 2 by decide, ↓reduceIte]
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinThreeHalfJPlusMat]
  all_goals field_simp [s5_ne]
  all_goals ring_nf
  simp [s3_pow]; norm_num

private lemma octupoleMat_comm_Jp_m1 :
    spinThreeHalfJPlusMat * octupoleMat (-1) - octupoleMat (-1) * spinThreeHalfJPlusMat =
      racahPlus 3 (-1) • octupoleMat 0 := by
  rw [racahPlus3_vals.2.2.2.2.1]
  unfold octupoleMat
  simp only [show (-1 : ℤ) ≠ 3 by decide, show (-1 : ℤ) ≠ 2 by decide,
    show (-1 : ℤ) ≠ 1 by decide, show (-1 : ℤ) ≠ 0 by decide,
    show (0 : ℤ) ≠ 3 by decide, show (0 : ℤ) ≠ 2 by decide,
    show (0 : ℤ) ≠ 1 by decide, ↓reduceIte]
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinThreeHalfJPlusMat]
  all_goals field_simp [s5_ne]
  all_goals ring_nf

private lemma octupoleMat_comm_Jp_m2 :
    spinThreeHalfJPlusMat * octupoleMat (-2) - octupoleMat (-2) * spinThreeHalfJPlusMat =
      racahPlus 3 (-2) • octupoleMat (-1) := by
  rw [racahPlus3_vals.2.2.2.2.2.1]
  unfold octupoleMat
  simp only [show (-2 : ℤ) ≠ 3 by decide, show (-2 : ℤ) ≠ 2 by decide,
    show (-2 : ℤ) ≠ 1 by decide, show (-2 : ℤ) ≠ 0 by decide, show (-2 : ℤ) ≠ -1 by decide,
    show (-1 : ℤ) ≠ 3 by decide, show (-1 : ℤ) ≠ 2 by decide,
    show (-1 : ℤ) ≠ 1 by decide, show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte]
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinThreeHalfJPlusMat]
  all_goals field_simp [s2_ne, s5_ne]
  all_goals (ring_nf; simp [s2_pow])

private lemma octupoleMat_comm_Jp_m3 :
    spinThreeHalfJPlusMat * octupoleMat (-3) - octupoleMat (-3) * spinThreeHalfJPlusMat =
      racahPlus 3 (-3) • octupoleMat (-2) := by
  rw [racahPlus3_vals.2.2.2.2.2.2.1]
  unfold octupoleMat
  simp only [show (-3 : ℤ) ≠ 3 by decide, show (-3 : ℤ) ≠ 2 by decide,
    show (-3 : ℤ) ≠ 1 by decide, show (-3 : ℤ) ≠ 0 by decide,
    show (-3 : ℤ) ≠ -1 by decide, show (-3 : ℤ) ≠ -2 by decide,
    show (-2 : ℤ) ≠ 3 by decide, show (-2 : ℤ) ≠ 2 by decide,
    show (-2 : ℤ) ≠ 1 by decide, show (-2 : ℤ) ≠ 0 by decide, show (-2 : ℤ) ≠ -1 by decide,
    ↓reduceIte]
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinThreeHalfJPlusMat]
  all_goals field_simp [s2_ne]

private lemma octupoleMat_comm_Jm_3 :
    spinThreeHalfJMinusMat * octupoleMat 3 - octupoleMat 3 * spinThreeHalfJMinusMat =
      racahMinus 3 3 • octupoleMat 2 := by
  rw [racahMinus3_vals.2.1]
  unfold octupoleMat
  simp only [show (2 : ℤ) ≠ 3 by decide, ↓reduceIte]
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinThreeHalfJMinusMat]
  all_goals field_simp [s2_ne]

private lemma octupoleMat_comm_Jm_2 :
    spinThreeHalfJMinusMat * octupoleMat 2 - octupoleMat 2 * spinThreeHalfJMinusMat =
      racahMinus 3 2 • octupoleMat 1 := by
  rw [racahMinus3_vals.2.2.1]
  unfold octupoleMat
  simp only [show (2 : ℤ) ≠ 3 by decide, show (1 : ℤ) ≠ 3 by decide,
    show (1 : ℤ) ≠ 2 by decide, ↓reduceIte]
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinThreeHalfJMinusMat]
  all_goals field_simp [s2_ne, s5_ne]
  all_goals (ring_nf; simp [s2_pow])

private lemma octupoleMat_comm_Jm_1 :
    spinThreeHalfJMinusMat * octupoleMat 1 - octupoleMat 1 * spinThreeHalfJMinusMat =
      racahMinus 3 1 • octupoleMat 0 := by
  rw [racahMinus3_vals.2.2.2.1]
  unfold octupoleMat
  simp only [show (1 : ℤ) ≠ 3 by decide, show (1 : ℤ) ≠ 2 by decide,
    show (0 : ℤ) ≠ 3 by decide, show (0 : ℤ) ≠ 2 by decide,
    show (0 : ℤ) ≠ 1 by decide, ↓reduceIte]
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinThreeHalfJMinusMat]
  all_goals field_simp [s5_ne]
  all_goals ring_nf

private lemma octupoleMat_comm_Jm_0 :
    spinThreeHalfJMinusMat * octupoleMat 0 - octupoleMat 0 * spinThreeHalfJMinusMat =
      racahMinus 3 0 • octupoleMat (-1) := by
  rw [racahMinus3_vals.2.2.2.2.1]
  unfold octupoleMat
  simp only [show (0 : ℤ) ≠ 3 by decide, show (0 : ℤ) ≠ 2 by decide,
    show (0 : ℤ) ≠ 1 by decide, show (-1 : ℤ) ≠ 3 by decide,
    show (-1 : ℤ) ≠ 2 by decide, show (-1 : ℤ) ≠ 1 by decide,
    show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte]
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinThreeHalfJMinusMat]
  all_goals field_simp [s5_ne]
  all_goals ring_nf
  simp [s3_pow]; norm_num

private lemma octupoleMat_comm_Jm_m1 :
    spinThreeHalfJMinusMat * octupoleMat (-1) - octupoleMat (-1) * spinThreeHalfJMinusMat =
      racahMinus 3 (-1) • octupoleMat (-2) := by
  rw [racahMinus3_vals.2.2.2.2.2.1]
  unfold octupoleMat
  simp only [show (-1 : ℤ) ≠ 3 by decide, show (-1 : ℤ) ≠ 2 by decide,
    show (-1 : ℤ) ≠ 1 by decide, show (-1 : ℤ) ≠ 0 by decide,
    show (-2 : ℤ) ≠ 3 by decide, show (-2 : ℤ) ≠ 2 by decide,
    show (-2 : ℤ) ≠ 1 by decide, show (-2 : ℤ) ≠ 0 by decide,
    show (-2 : ℤ) ≠ -1 by decide, ↓reduceIte]
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinThreeHalfJMinusMat]
  all_goals field_simp [s2_ne, s5_ne]
  all_goals ring_nf
  all_goals (simp [s3_pow, s5_pow]; norm_num)

private lemma octupoleMat_comm_Jm_m2 :
    spinThreeHalfJMinusMat * octupoleMat (-2) - octupoleMat (-2) * spinThreeHalfJMinusMat =
      racahMinus 3 (-2) • octupoleMat (-3) := by
  rw [racahMinus3_vals.2.2.2.2.2.2.1]
  unfold octupoleMat
  simp only [show (-2 : ℤ) ≠ 3 by decide, show (-2 : ℤ) ≠ 2 by decide,
    show (-2 : ℤ) ≠ 1 by decide, show (-2 : ℤ) ≠ 0 by decide,
    show (-2 : ℤ) ≠ -1 by decide, show (-3 : ℤ) ≠ 3 by decide,
    show (-3 : ℤ) ≠ 2 by decide, show (-3 : ℤ) ≠ 1 by decide,
    show (-3 : ℤ) ≠ 0 by decide, show (-3 : ℤ) ≠ -1 by decide,
    show (-3 : ℤ) ≠ -2 by decide, ↓reduceIte]
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinThreeHalfJMinusMat]
  field_simp [s2_ne]
  ring_nf; simp [s2_pow]

private lemma octupoleMat_comm_Jp (q : ℤ) :
    spinThreeHalfJPlusMat * octupoleMat q - octupoleMat q * spinThreeHalfJPlusMat =
      racahPlus 3 q • octupoleMat (q + 1) := by
  by_cases h3 : q = 3
  · subst h3; rw [racahPlus3_vals.1, zero_smul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [spinThreeHalfJPlusMat, octupoleMat]
  · by_cases h2 : q = 2
    · subst h2; exact octupoleMat_comm_Jp_2
    · by_cases h1 : q = 1
      · subst h1; exact octupoleMat_comm_Jp_1
      · by_cases h0 : q = 0
        · subst h0; exact octupoleMat_comm_Jp_0
        · by_cases hm1 : q = -1
          · subst hm1; exact octupoleMat_comm_Jp_m1
          · by_cases hm2 : q = -2
            · subst hm2; exact octupoleMat_comm_Jp_m2
            · by_cases hm3 : q = -3
              · subst hm3; exact octupoleMat_comm_Jp_m3
              · by_cases hm4 : q = -4
                · subst hm4; rw [racahPlus3_vals.2.2.2.2.2.2.2, zero_smul]
                  simp [octupoleMat]
                · have hq1_3 : q + 1 ≠ 3 := fun h => h2 (by omega)
                  have hq1_2 : q + 1 ≠ 2 := fun h => h1 (by omega)
                  have hq1_1 : q + 1 ≠ 1 := fun h => h0 (by omega)
                  have hq1_0 : q + 1 ≠ 0 := fun h => hm1 (by omega)
                  have hq1_m1 : q + 1 ≠ -1 := fun h => hm2 (by omega)
                  have hq1_m2 : q + 1 ≠ -2 := fun h => hm3 (by omega)
                  have hq1_m3 : q + 1 ≠ -3 := fun h => hm4 (by omega)
                  simp [octupoleMat, h3, h2, h1, h0, hm1, hm2, hm3,
                    hq1_3, hq1_2, hq1_1, hq1_0, hq1_m1, hq1_m2, hq1_m3]

private lemma octupoleMat_comm_Jm (q : ℤ) :
    spinThreeHalfJMinusMat * octupoleMat q - octupoleMat q * spinThreeHalfJMinusMat =
      racahMinus 3 q • octupoleMat (q - 1) := by
  by_cases h4 : q = 4
  · subst h4; rw [racahMinus3_vals.1, zero_smul]
    simp [octupoleMat]
  · by_cases h3 : q = 3
    · subst h3; exact octupoleMat_comm_Jm_3
    · by_cases h2 : q = 2
      · subst h2; exact octupoleMat_comm_Jm_2
      · by_cases h1 : q = 1
        · subst h1; exact octupoleMat_comm_Jm_1
        · by_cases h0 : q = 0
          · subst h0; exact octupoleMat_comm_Jm_0
          · by_cases hm1 : q = -1
            · subst hm1; exact octupoleMat_comm_Jm_m1
            · by_cases hm2 : q = -2
              · subst hm2; exact octupoleMat_comm_Jm_m2
              · by_cases hm3 : q = -3
                · subst hm3; rw [racahMinus3_vals.2.2.2.2.2.2.2, zero_smul]
                  ext i j; fin_cases i <;> fin_cases j <;>
                    simp [spinThreeHalfJMinusMat, octupoleMat]
                · have hq1_3 : q - 1 ≠ 3 := fun h => h4 (by omega)
                  have hq1_2 : q - 1 ≠ 2 := fun h => h3 (by omega)
                  have hq1_1 : q - 1 ≠ 1 := fun h => h2 (by omega)
                  have hq1_0 : q - 1 ≠ 0 := fun h => h1 (by omega)
                  have hq1_m1 : q - 1 ≠ -1 := fun h => h0 (by omega)
                  have hq1_m2 : q - 1 ≠ -2 := fun h => hm1 (by omega)
                  have hq1_m3 : q - 1 ≠ -3 := fun h => hm2 (by omega)
                  simp [octupoleMat, h3, h2, h1, h0, hm1, hm2, hm3,
                    hq1_3, hq1_2, hq1_1, hq1_0, hq1_m1, hq1_m2, hq1_m3]

/-- Concrete non-zero rank-3 (`E3`) octupole `SphericalTensorOperator` witness on
`spinThreeHalfSU2Rep` (`j = 3/2`, `Fin 4 → ℂ`), with `comp 3 = E_{0, 3} ≠ 0`. -/
def octupoleTensor3Half :
    SphericalTensorOperator spinThreeHalfSU2Rep 3 (racahPlus 3) (racahMinus 3) where
  comp q := Matrix.toLin' (octupoleMat q)
  support_zero q hq := by
    have h3 : q ≠ 3 := by rcases abs_cases q with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have h2 : q ≠ 2 := by rcases abs_cases q with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have h1 : q ≠ 1 := by rcases abs_cases q with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have h0 : q ≠ 0 := by rcases abs_cases q with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hm1 : q ≠ -1 := by rcases abs_cases q with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hm2 : q ≠ -2 := by rcases abs_cases q with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hm3 : q ≠ -3 := by rcases abs_cases q with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    simp [octupoleMat, h3, h2, h1, h0, hm1, hm2, hm3]
  comm_J_zero q := by
    change (Matrix.toLin' spinThreeHalfJ0Mat).comp (Matrix.toLin' (octupoleMat q)) -
        (Matrix.toLin' (octupoleMat q)).comp (Matrix.toLin' spinThreeHalfJ0Mat) =
      (q : ℂ) • Matrix.toLin' (octupoleMat q)
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_sub, ← map_smul, octupoleMat_comm_J0]
  comm_J_plus q := by
    change (Matrix.toLin' spinThreeHalfJPlusMat).comp (Matrix.toLin' (octupoleMat q)) -
        (Matrix.toLin' (octupoleMat q)).comp (Matrix.toLin' spinThreeHalfJPlusMat) =
      racahPlus 3 q • Matrix.toLin' (octupoleMat (q + 1))
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_sub, ← map_smul, octupoleMat_comm_Jp]
  comm_J_minus q := by
    change (Matrix.toLin' spinThreeHalfJMinusMat).comp (Matrix.toLin' (octupoleMat q)) -
        (Matrix.toLin' (octupoleMat q)).comp (Matrix.toLin' spinThreeHalfJMinusMat) =
      racahMinus 3 q • Matrix.toLin' (octupoleMat (q - 1))
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_sub, ← map_smul, octupoleMat_comm_Jm]

theorem octupoleTensor3Half_comp_three_ne_zero :
    octupoleTensor3Half.comp 3 ≠ 0 := by
  intro h
  have hv := LinearMap.congr_fun h (Pi.single 3 (1 : ℂ))
  have hval := congrFun hv 0
  simp [octupoleTensor3Half, octupoleMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hval

/-- Linear embedding of `Fin 4 → ℂ` (`j = 3/2`) into `Nucleon1Space ℂ n_orb` (`4 ≤ n_orb`)
at orbitals `0, 1, 2, 3`, spin `0`, isospin `0`. -/
def embed3Half {n_orb : ℕ} (hn : 4 ≤ n_orb) :
    (Fin 4 → ℂ) →ₗ[ℂ] Nucleon1Space ℂ n_orb where
  toFun v := ∑ k : Fin 4, v k • nucleonBasis1 n_orb ⟨k.val, by omega⟩ 0 0
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul, Finset.smul_sum]

/-- Linear retraction `Nucleon1Space ℂ n_orb →ₗ[ℂ] (Fin 4 → ℂ)` left-inverse to `embed3Half`. -/
def proj3Half {n_orb : ℕ} (hn : 4 ≤ n_orb) :
    Nucleon1Space ℂ n_orb →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun w k := w (⟨k.val, by omega⟩, 0, 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem proj3Half_comp_embed3Half {n_orb : ℕ} (hn : 4 ≤ n_orb) :
    (proj3Half hn).comp (embed3Half hn) = LinearMap.id := by
  refine LinearMap.ext fun v => funext fun k => ?_
  dsimp [proj3Half, embed3Half]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp [nucleonBasis1]
  · intro j _ hj
    have hne : (⟨j.val, by omega⟩ : Fin n_orb) ≠ ⟨k.val, by omega⟩ := by
      intro h
      exact hj (Fin.ext (congrArg (Fin.val (n := n_orb)) h))
    simp [nucleonBasis1, hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Non-unital algebra embedding `End_ℂ(Fin 4 → ℂ) → End_ℂ(Nucleon1Space ℂ n_orb)` via
`M ↦ embed3Half ∘ₗ M ∘ₗ proj3Half`. -/
def liftEnd3Half {n_orb : ℕ} (hn : 4 ≤ n_orb) :
    Module.End ℂ (Fin 4 → ℂ) →ₙₐ[ℂ] Module.End ℂ (Nucleon1Space ℂ n_orb) where
  toFun M := (embed3Half hn).comp (M.comp (proj3Half hn))
  map_mul' M N := by
    refine LinearMap.ext fun w => funext fun idx => ?_
    change embed3Half hn (M (N (proj3Half hn w))) idx =
      embed3Half hn (M ((proj3Half hn).comp (embed3Half hn) (N (proj3Half hn w)))) idx
    rw [proj3Half_comp_embed3Half hn, LinearMap.id_apply]
  map_zero' := by ext; simp
  map_add' M N := by refine LinearMap.ext fun w => funext fun idx => ?_; simp
  map_smul' c M := by refine LinearMap.ext fun w => funext fun idx => ?_; simp

/-- Embedded `j = 3/2` `SU2Rep` on `Nucleon1Space ℂ n_orb` (`4 ≤ n_orb`). -/
def embed3HalfSU2Rep {n_orb : ℕ} (hn : 4 ≤ n_orb) : SU2Rep ℂ (Nucleon1Space ℂ n_orb) where
  J_zero := liftEnd3Half hn spinThreeHalfSU2Rep.J_zero
  J_plus := liftEnd3Half hn spinThreeHalfSU2Rep.J_plus
  J_minus := liftEnd3Half hn spinThreeHalfSU2Rep.J_minus
  comm_zero_plus := by
    rw [← map_mul (liftEnd3Half hn), ← map_mul (liftEnd3Half hn), ← map_sub (liftEnd3Half hn),
      spinThreeHalfSU2Rep.comm_zero_plus]
  comm_zero_minus := by
    rw [← map_mul (liftEnd3Half hn), ← map_mul (liftEnd3Half hn), ← map_sub (liftEnd3Half hn),
      spinThreeHalfSU2Rep.comm_zero_minus, map_neg]
  comm_plus_minus := by
    rw [← map_mul (liftEnd3Half hn), ← map_mul (liftEnd3Half hn), ← map_sub (liftEnd3Half hn),
      spinThreeHalfSU2Rep.comm_plus_minus, map_smul]

/-- Embedded rank-3 (`E3`) octupole tensor on `Nucleon1Space ℂ n_orb` (`4 ≤ n_orb`). -/
def embed3HalfOctupole {n_orb : ℕ} (hn : 4 ≤ n_orb) :
    SphericalTensorOperator (embed3HalfSU2Rep hn) 3 (racahPlus 3) (racahMinus 3) where
  comp q := liftEnd3Half hn (octupoleTensor3Half.comp q)
  support_zero q hq := by rw [octupoleTensor3Half.support_zero q hq, map_zero]
  comm_J_zero q := by
    dsimp [embed3HalfSU2Rep]
    rw [← map_mul (liftEnd3Half hn), ← map_mul (liftEnd3Half hn), ← map_sub (liftEnd3Half hn),
      octupoleTensor3Half.comm_J_zero q, map_smul]
  comm_J_plus q := by
    dsimp [embed3HalfSU2Rep]
    rw [← map_mul (liftEnd3Half hn), ← map_mul (liftEnd3Half hn), ← map_sub (liftEnd3Half hn),
      octupoleTensor3Half.comm_J_plus q, map_smul]
  comm_J_minus q := by
    dsimp [embed3HalfSU2Rep]
    rw [← map_mul (liftEnd3Half hn), ← map_mul (liftEnd3Half hn), ← map_sub (liftEnd3Half hn),
      octupoleTensor3Half.comm_J_minus q, map_smul]

/-- Fock-lifted concrete `E3` (`lam = 3`) octupole tensor on `FockAlgebra ℂ n_orb` (`4 ≤ n_orb`). -/
def fockOctupole3Half {n_orb : ℕ} (hn : 4 ≤ n_orb) :
    SphericalTensorOperator (fockSU2Rep (embed3HalfSU2Rep hn)) 3 (racahPlus 3) (racahMinus 3) :=
  fockSphericalTensorLift (embed3HalfOctupole hn)

/-- Non-vacuity witness: `(fockOctupole3Half hn).comp 3` is strictly non-zero on
`FockAlgebra ℂ n_orb` (maps the 1-nucleon state `ι ℂ (embed3Half hn (Pi.single 3 1))`
to `ι ℂ (embed3Half hn (Pi.single 0 1)) ≠ 0`). -/
theorem fockOctupole3Half_comp_three_ne_zero {n_orb : ℕ} (hn : 4 ≤ n_orb) :
    (fockOctupole3Half hn).comp 3 ≠ 0 := by
  intro hzero
  let v3 : Nucleon1Space ℂ n_orb := embed3Half hn (Pi.single 3 1)
  let v0 : Nucleon1Space ℂ n_orb := embed3Half hn (Pi.single 0 1)
  have heval := LinearMap.congr_fun hzero (ι ℂ v3)
  rw [LinearMap.zero_apply] at heval
  change (fockSphericalTensorLift (embed3HalfOctupole hn)).comp 3 (ι ℂ v3) = 0 at heval
  rw [fockSphericalTensorLift_ι] at heval
  have hact : (embed3HalfOctupole hn).comp 3 v3 = v0 := by
    change embed3Half hn (octupoleTensor3Half.comp 3
      ((proj3Half hn).comp (embed3Half hn) (Pi.single 3 1))) = v0
    rw [proj3Half_comp_embed3Half hn, LinearMap.id_apply]
    congr 1
    ext i
    fin_cases i <;>
      simp [octupoleTensor3Half, octupoleMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [hact] at heval
  have hv0 : v0 = 0 := (ExteriorAlgebra.ι_eq_zero_iff v0).mp heval
  have hp := congrArg (proj3Half hn) hv0
  rw [map_zero] at hp
  have hp0 : (proj3Half hn (embed3Half hn (Pi.single (0 : Fin 4) (1 : ℂ)))) 0 = 0 := by
    simpa [v0] using congrFun hp 0
  rw [← LinearMap.comp_apply, proj3Half_comp_embed3Half hn, LinearMap.id_apply] at hp0
  simp at hp0

/-! ### Functorial E1 (`lam = 1`) & E3 (`lam = 3`) Selection Rules -/

/-- Functorial `ΔK` selection rule for any E1 (`lam = 1`) spherical tensor lifted via
`fockSphericalTensorLift` onto `ExteriorAlgebra K V`. -/
theorem fock_e1_k_selection {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    {rep : SU2Rep K V} {cPlus cMinus : ℤ → K}
    (T : SphericalTensorOperator rep 1 cPlus cMinus)
    (q : ℤ) (bra : ExteriorAlgebra K V →ₗ[K] K) (ket : ExteriorAlgebra K V)
    (twoKi twoKf : ℤ)
    (hket : (fockSU2Rep rep).J_zero ket = ((twoKi : K) / 2) • ket)
    (hbra : ∀ v, bra ((fockSU2Rep rep).J_zero v) = ((twoKf : K) / 2) * bra v)
    (hnonzero : bra ((fockSphericalTensorLift T).comp q ket) ≠ 0) :
    twoKf = twoKi + 2 * q ∧ |q| ≤ (1 : ℤ) ∧ |twoKf - twoKi| ≤ 2 :=
  k_projection_selection_rule (fockSphericalTensorLift T) q bra ket twoKi twoKf hket hbra hnonzero

/-- Functorial `K`-forbidden E1 vanishing (`|2Kf - 2Ki| > 2`). -/
theorem fock_e1_k_forbidden_vanishes {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    {rep : SU2Rep K V} {cPlus cMinus : ℤ → K}
    (T : SphericalTensorOperator rep 1 cPlus cMinus)
    (bra : ExteriorAlgebra K V →ₗ[K] K) (ket : ExteriorAlgebra K V)
    (twoKi twoKf : ℤ)
    (hket : (fockSU2Rep rep).J_zero ket = ((twoKi : K) / 2) • ket)
    (hbra : ∀ v, bra ((fockSU2Rep rep).J_zero v) = ((twoKf : K) / 2) * bra v)
    (hforbid : (2 : ℤ) < |twoKf - twoKi|) :
    ∀ q : ℤ, bra ((fockSphericalTensorLift T).comp q ket) = 0 :=
  k_forbidden_transition_vanishes (fockSphericalTensorLift T) bra ket twoKi twoKf hket hbra hforbid

/-- Functorial `ΔK` selection rule for any E3 (`lam = 3`) spherical tensor lifted via
`fockSphericalTensorLift` onto `ExteriorAlgebra K V`. -/
theorem fock_e3_k_selection {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    {rep : SU2Rep K V} {cPlus cMinus : ℤ → K}
    (T : SphericalTensorOperator rep 3 cPlus cMinus)
    (q : ℤ) (bra : ExteriorAlgebra K V →ₗ[K] K) (ket : ExteriorAlgebra K V)
    (twoKi twoKf : ℤ)
    (hket : (fockSU2Rep rep).J_zero ket = ((twoKi : K) / 2) • ket)
    (hbra : ∀ v, bra ((fockSU2Rep rep).J_zero v) = ((twoKf : K) / 2) * bra v)
    (hnonzero : bra ((fockSphericalTensorLift T).comp q ket) ≠ 0) :
    twoKf = twoKi + 2 * q ∧ |q| ≤ (3 : ℤ) ∧ |twoKf - twoKi| ≤ 6 :=
  k_projection_selection_rule (fockSphericalTensorLift T) q bra ket twoKi twoKf hket hbra hnonzero

/-- Functorial `K`-forbidden E3 vanishing (`|2Kf - 2Ki| > 6`), instantiated on `fockOctupole3Half`. -/
theorem fock_e3_k_forbidden_vanishes {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    {rep : SU2Rep K V} {cPlus cMinus : ℤ → K}
    (T : SphericalTensorOperator rep 3 cPlus cMinus)
    (bra : ExteriorAlgebra K V →ₗ[K] K) (ket : ExteriorAlgebra K V)
    (twoKi twoKf : ℤ)
    (hket : (fockSU2Rep rep).J_zero ket = ((twoKi : K) / 2) • ket)
    (hbra : ∀ v, bra ((fockSU2Rep rep).J_zero v) = ((twoKf : K) / 2) * bra v)
    (hforbid : (6 : ℤ) < |twoKf - twoKi|) :
    ∀ q : ℤ, bra ((fockSphericalTensorLift T).comp q ket) = 0 :=
  k_forbidden_transition_vanishes (fockSphericalTensorLift T) bra ket twoKi twoKf hket hbra hforbid

theorem fockOctupole3Half_k_selection {n_orb : ℕ} (hn : 4 ≤ n_orb)
    (q : ℤ) (bra : FockAlgebra ℂ n_orb →ₗ[ℂ] ℂ) (ket : FockAlgebra ℂ n_orb)
    (twoKi twoKf : ℤ)
    (hket : (fockSU2Rep (embed3HalfSU2Rep hn)).J_zero ket = ((twoKi : ℂ) / 2) • ket)
    (hbra : ∀ v, bra ((fockSU2Rep (embed3HalfSU2Rep hn)).J_zero v) = ((twoKf : ℂ) / 2) * bra v)
    (hnonzero : bra ((fockOctupole3Half hn).comp q ket) ≠ 0) :
    twoKf = twoKi + 2 * q ∧ |q| ≤ (3 : ℤ) ∧ |twoKf - twoKi| ≤ 6 :=
  fock_e3_k_selection (embed3HalfOctupole hn) q bra ket twoKi twoKf hket hbra hnonzero

/-- **Functorial Isovector (`ΔT = 1`) E1 Selection Rule on `FockAlgebra ℂ n_orb`**:
for arbitrary `n_orb : ℕ`, any isospin generator `T₁` (e.g. `toEnd1 (wignerSU4Isospin 0)`),
any single-particle operator `A_op`, and any two Fock `T = 0` states (`dΓ(T₁) ket = 0` and
`∀ x, bra (dΓ(T₁) x) = 0`), the lifted isovector operator `dΓ(T₁ * A_op - A_op * T₁)`
vanishes identically between `bra` and `ket`, and preserves every `A`-particle sector `⋀[ℂ]^A`. -/
theorem fock_isovector_e1_forbidden_between_t0_states (n_orb A : ℕ)
    (T₁ A_op : Module.End ℂ (Nucleon1Space ℂ n_orb))
    (bra : FockAlgebra ℂ n_orb →ₗ[ℂ] ℂ) (ket : FockAlgebra ℂ n_orb)
    (hket_sector : ket ∈ ⋀[ℂ]^A (Nucleon1Space ℂ n_orb))
    (hket_t0 : fockDerivLift T₁ ket = 0)
    (hbra_t0 : ∀ x : FockAlgebra ℂ n_orb, bra (fockDerivLift T₁ x) = 0) :
    fockDerivLift (T₁ * A_op - A_op * T₁) ket ∈ ⋀[ℂ]^A (Nucleon1Space ℂ n_orb) ∧
    bra (fockDerivLift (T₁ * A_op - A_op * T₁) ket) = 0 := by
  refine ⟨fockDerivLift_mem_exteriorPower (T₁ * A_op - A_op * T₁) A hket_sector, ?_⟩
  change bra (fockDerivLift (T₁.comp A_op - A_op.comp T₁) ket) = 0
  rw [fockDerivLift_comm T₁ A_op]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub, hket_t0, map_zero,
    hbra_t0, sub_self]

/-- Specialization of the functorial isovector `ΔT = 1` E1 selection rule to the physical
`SU(2)_T` generator `wignerSU4Isospin 0` on `FockAlgebra ℂ n_orb`. -/
theorem fock_wigner_isovector_e1_forbidden (n_orb A : ℕ)
    (A_op : Module.End ℂ (Nucleon1Space ℂ n_orb))
    (bra : FockAlgebra ℂ n_orb →ₗ[ℂ] ℂ) (ket : FockAlgebra ℂ n_orb)
    (hket_sector : ket ∈ ⋀[ℂ]^A (Nucleon1Space ℂ n_orb))
    (hket_t0 : fockDerivLift (toEnd1 (wignerSU4Isospin (n_orb := n_orb) 0)) ket = 0)
    (hbra_t0 : ∀ x : FockAlgebra ℂ n_orb,
      bra (fockDerivLift (toEnd1 (wignerSU4Isospin (n_orb := n_orb) 0)) x) = 0) :
    bra (fockDerivLift (toEnd1 (wignerSU4Isospin (n_orb := n_orb) 0) * A_op -
      A_op * toEnd1 (wignerSU4Isospin (n_orb := n_orb) 0)) ket) = 0 :=
  (fock_isovector_e1_forbidden_between_t0_states n_orb A
    (toEnd1 (wignerSU4Isospin (n_orb := n_orb) 0)) A_op bra ket
    hket_sector hket_t0 hbra_t0).2

/-- Involutive single-nucleon spatial parity `P_spatial` (`P_spatial * P_spatial = 1`) induces a
linear equivalence `Nucleon1Space ℂ n_orb ≃ₗ[ℂ] Nucleon1Space ℂ n_orb` whose group Fock lift
`fockGroupLift P_spatial` anticommutes with `dΓ(T)` for every odd-parity operator `T`
(`P_spatial ∘ₗ T ∘ₗ P_spatial = -T`). -/
theorem fockGroupLift_anticomm_odd_parity {n_orb : ℕ}
    (P_spatial : Module.End ℂ (Nucleon1Space ℂ n_orb))
    (hP_sq : P_spatial * P_spatial = 1)
    (T : Module.End ℂ (Nucleon1Space ℂ n_orb))
    (hT_odd : P_spatial ∘ₗ T ∘ₗ P_spatial = -T) :
    (fockGroupLift P_spatial).toLinearMap.comp (fockDerivLift T) =
      -((fockDerivLift T).comp (fockGroupLift P_spatial).toLinearMap) := by
  let P_equiv : Nucleon1Space ℂ n_orb ≃ₗ[ℂ] Nucleon1Space ℂ n_orb :=
    { toLinearMap := P_spatial
      invFun := P_spatial
      left_inv := fun v => by
        change (P_spatial * P_spatial) v = v
        rw [hP_sq]; rfl
      right_inv := fun v => by
        change (P_spatial * P_spatial) v = v
        rw [hP_sq]; rfl }
  have hconj := fockGroupLift_conj_fockDerivLift P_equiv T
  have hT' : P_equiv.toLinearMap ∘ₗ T ∘ₗ P_equiv.symm.toLinearMap = -T := hT_odd
  rw [hT'] at hconj
  have hneg : fockDerivLift (-T) = -fockDerivLift T := by
    rw [← neg_one_smul ℂ T, fockDerivLift_smul]
    exact neg_one_smul ℂ (fockDerivLift T)
  rw [hneg, LinearMap.neg_comp] at hconj
  exact hconj

/-- **Functorial E1 & E3 Spatial-Parity Selection Rule on `FockAlgebra ℂ n_orb`**:
for any spatial parity involution `P_spatial` (`P_spatial * P_spatial = 1`), any odd-parity
E1 (`lam = 1`) or E3 (`lam = 3`) spherical tensor `T` (`∀ q, P_spatial ∘ₗ T.comp q ∘ₗ P_spatial = -T.comp q`),
and any two Fock states of equal spatial parity `π ∈ {1, -1}` (`Γ(P_spatial) ket = π • ket`,
`∀ x, bra (Γ(P_spatial) x) = π * bra x`), every tensor component `(fockSphericalTensorLift T).comp q`
has vanishing transition amplitude `bra ((fockSphericalTensorLift T).comp q ket) = 0`. -/
theorem fock_parity_selection_rule {n_orb lam : ℕ}
    {rep : SU2Rep ℂ (Nucleon1Space ℂ n_orb)} {cPlus cMinus : ℤ → ℂ}
    (P_spatial : Module.End ℂ (Nucleon1Space ℂ n_orb))
    (hP_sq : P_spatial * P_spatial = 1)
    (T : SphericalTensorOperator rep lam cPlus cMinus)
    (hT_odd : ∀ q : ℤ, P_spatial ∘ₗ T.comp q ∘ₗ P_spatial = -T.comp q)
    (bra : FockAlgebra ℂ n_orb →ₗ[ℂ] ℂ) (ket : FockAlgebra ℂ n_orb)
    (π : ℂ) (hπ : π * π = 1)
    (hket : fockGroupLift P_spatial ket = π • ket)
    (hbra : ∀ x : FockAlgebra ℂ n_orb, bra (fockGroupLift P_spatial x) = π * bra x) :
    ∀ q : ℤ, bra ((fockSphericalTensorLift T).comp q ket) = 0 := by
  intro q
  have hanti := fockGroupLift_anticomm_odd_parity P_spatial hP_sq (T.comp q) (hT_odd q)
  have heval := LinearMap.congr_fun hanti ket
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.neg_apply] at heval
  have h1 : π * bra ((fockSphericalTensorLift T).comp q ket) =
      bra (fockGroupLift P_spatial ((fockSphericalTensorLift T).comp q ket)) :=
    (hbra _).symm
  have h2 : bra (fockGroupLift P_spatial ((fockSphericalTensorLift T).comp q ket)) =
      -(π * bra ((fockSphericalTensorLift T).comp q ket)) := by
    change bra (fockGroupLift P_spatial (fockDerivLift (T.comp q) ket)) = _
    rw [heval]
    change bra (-(fockDerivLift (T.comp q) (fockGroupLift P_spatial ket))) = _
    rw [map_neg, hket, map_smul, map_smul, smul_eq_mul]
    rfl
  have hsum : (2 : ℂ) * π * bra ((fockSphericalTensorLift T).comp q ket) = 0 := by
    linear_combination h1.trans h2
  have hπ_ne : π ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hπ
    norm_num at hπ
  have h2π_ne : (2 : ℂ) * π ≠ 0 := mul_ne_zero (by norm_num) hπ_ne
  exact (mul_eq_zero.mp hsum).resolve_left h2π_ne

/-- Concrete E1 (`lam = 1`) and E3 (`lam = 3`) specializations of `fock_parity_selection_rule`. -/
theorem fock_e1_e3_spatial_parity_selection_rules {n_orb : ℕ}
    {rep : SU2Rep ℂ (Nucleon1Space ℂ n_orb)} {c1Plus c1Minus c3Plus c3Minus : ℤ → ℂ}
    (P_spatial : Module.End ℂ (Nucleon1Space ℂ n_orb))
    (hP_sq : P_spatial * P_spatial = 1)
    (E1 : SphericalTensorOperator rep 1 c1Plus c1Minus)
    (hE1_odd : ∀ q : ℤ, P_spatial ∘ₗ E1.comp q ∘ₗ P_spatial = -E1.comp q)
    (E3 : SphericalTensorOperator rep 3 c3Plus c3Minus)
    (hE3_odd : ∀ q : ℤ, P_spatial ∘ₗ E3.comp q ∘ₗ P_spatial = -E3.comp q)
    (bra : FockAlgebra ℂ n_orb →ₗ[ℂ] ℂ) (ket : FockAlgebra ℂ n_orb)
    (π : ℂ) (hπ : π * π = 1)
    (hket : fockGroupLift P_spatial ket = π • ket)
    (hbra : ∀ x : FockAlgebra ℂ n_orb, bra (fockGroupLift P_spatial x) = π * bra x) :
    (∀ q : ℤ, bra ((fockSphericalTensorLift E1).comp q ket) = 0) ∧
    (∀ q : ℤ, bra ((fockSphericalTensorLift E3).comp q ket) = 0) :=
  ⟨fock_parity_selection_rule P_spatial hP_sq E1 hE1_odd bra ket π hπ hket hbra,
   fock_parity_selection_rule P_spatial hP_sq E3 hE3_odd bra ket π hπ hket hbra⟩

end FockSelectionRules

#print axioms nucleon1ModuleObj
#print axioms FockExteriorFunctor
#print axioms FiniteParticleSectorFunctor
#print axioms FockCliffordFunctor
#print axioms FockCliffordZeroNatIso
#print axioms fockDerivLieHom
#print axioms fockDerivLift_natural
#print axioms spinFockLieHom
#print axioms isospinFockLieHom
#print axioms spinFockLieHom_comm_isospinFockLieHom
#print axioms spin_isospinFockLieHom_orbital_natural
#print axioms fockCphAut
#print axioms fockCphAut_involutive
#print axioms fockCphAut_adag_mem
#print axioms fockCphAut_a_mem
#print axioms fockCliffordToRealCAR_intertwines_phRefTransform
#print axioms fockSU2Rep
#print axioms fockSphericalTensorLift
#print axioms octupoleTensor3Half
#print axioms fockOctupole3Half_comp_three_ne_zero
#print axioms fock_e1_k_selection
#print axioms fock_e3_k_selection
#print axioms fock_isovector_e1_forbidden_between_t0_states
#print axioms fock_e1_e3_spatial_parity_selection_rules

end

end InfoGeometry.Synthesis.NucleonFockExteriorFunctor

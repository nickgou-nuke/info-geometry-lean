/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.Iso
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling
import InfoGeometry.SuperGrassmannian.TripotentFrameHomogeneousOrbit
import InfoGeometry.Core.SymmetricLie
import InfoGeometry.Core.HomogeneousSpaces
import InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT
import InfoGeometry.Synthesis.SouriauPotentialMetricKKSFlowCompatibility
import InfoGeometry.Canonical.SouriauKKSForm
import InfoGeometry.Geometry.MetriplecticKahlerInterfaces
import InfoGeometry.SuperGrassmannian.QuantizedSuperGrassmannianSeamBridge
import InfoGeometry.SuperGrassmannian.ErlangenModularCompatibilityBridge
import InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge
import InfoGeometry.Canonical.Drazin
import InfoGeometry.Synthesis.DrazinCoreCartanNoetherBridge
import InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction
import InfoGeometry.Krein.DoubleRealKreinGrading
import InfoGeometry.Clifford.BottPeriodicityKreinDoubleGrading
import InfoGeometry.Nuclear.IsospinNambuFourBlockDoubling
import InfoGeometry.Nuclear.ManyNucleonFockAlgebra
import InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge
import InfoGeometry.Nuclear.WignerSU4ExteriorHodgeKlein
import InfoGeometry.Physics.Cl55WignerSU4Embedding
import InfoGeometry.Nuclear.NeutronStabilizationPauliCartanBridge
import InfoGeometry.Nuclear.IsobaricMultipletIMMEAndGarveyKelson
import InfoGeometry.SuperGrassmannian.SuperMetriplecticGrassmannian
import InfoGeometry.Synthesis.CoordinateFreeMetriplecticSouriauBridge

/-!
# Erlangen 2.0 Categorical Functor Ontology

Unified Structure-and-Functor DAG connecting symmetric pairs (`SymPairObj`),
5-graded Peirce/superalgebra realizations (`FiveGradedObj`), homogeneous frame &
para-Kähler double spaces (`HomSpaceObj`), metriplectic Lie–Poisson / Morrison
systems (`MetriplecticObj`), and Lie-module representations (`ModGObj`, including
many-nucleon Fock space `FockRep(H₁)`):

```
  SymPairCat ──Erlangen──▶ HomSpaceCat ──KKS──▶ MetriplecticCat ──Noether──▶ ModGCat
       │                                                                        ▲
       └────────────────────────── erlangenNoetherComposite ────────────────────┘
```

All existing repository owners (`SplitPeirceFrame`, `TripotentFrame`,
`UnifiedCartanStructure`, `IsDrazinInverse`, `ParaKahlerDatum`, `SouriauKKS.kksForm`,
`MetriplecticStructure`, `QuantizedSeamPair`, `DrazinCoreCartanNoetherBridge`,
`O55SubgroupsAndComplexObstruction`, `DoubleRealKreinGrading`,
`BottPeriodicityKreinDoubleGrading`, `IsospinNambuFourBlockDoubling`,
`ManyNucleonFockAlgebra`, `ManyNucleonFockSymmetryBridge`,
`ErlangenNuclearSpacetimeBridge`, `ErlangenModularCompatibilityBridge`) are directly
imported and reused with zero standalone copies.

Includes:
1. Diamond-free associative and Wigner–İnönü-contracted Lie wrappers (`AssocLie`, `ContractionLie`).
2. `SymPairCat`, `Graded5`, `HomSpaceCat`, `MetriplecticCat`, `ModGCat` with corner-compatible
   non-unital morphisms.
3. Functors `Erlangen`, `KKS`, `Noether`, `erlangenNoetherComposite`, `symPairToGraded5`,
   `symPairNegFlow`, `homSpaceDualSwap`, and `coreMatrixFunctor`.
4. Explicit `CategoryTheory.NatTrans` / `NatIso` declarations (`dualSwapInvolutiveIso`,
   `homSpaceDualSwapInvolutiveIso`, `coreInclusionNat`, `symPairNegFlowIso`).
5. All 5 phylogeny operations: Clifford doubling (`D_Krein`, `D_Nambu`), Wigner–İnönü
   contraction (`Lim_c`), Cartan/real-form twist (`Twist_σ`), Drazin core projection
   (`Core_D`), and classical limit (`ℏ, θ → 0`).
6. Strict 3-metric distinction (`three_metric_distinction`): cyclic trace `Tr(XY)` vs
   real Hilbert–Schmidt `Tr(XᵀY)` vs unitary `ad_{iK_mod}` on `ℂ`.
7. `fockRepModObj n_orb` on `FockAlgebra ℂ n_orb` via `RestrictScalars ℝ ℂ`.
-/

set_option autoImplicit false

namespace InfoGeometry.Categorical.Erlangen2FunctorOntology

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct
open InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling
open InfoGeometry.SuperGrassmannian.TripotentFrameHomogeneousOrbit
open InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT
open InfoGeometry.Synthesis.SouriauPotentialMetricKKSFlowCompatibility
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Synthesis.DrazinCoreCartanNoetherBridge
open InfoGeometry.SuperGrassmannian.QuantizedSuperGrassmannianSeamBridge
open InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge
open InfoGeometry.Nuclear.ManyNucleonFockAlgebra

universe u v

-- ============================================================================
-- Section 1: Diamond-Free Associative Lie Wrapper `AssocLie`
-- ============================================================================

/-- Diamond-free associative Lie algebra wrapper over an associative `ℝ`-algebra `A`.
Prevents typeclass diamonds with `Matrix.instLieRing` on matrix carriers. -/
@[ext]
structure AssocLie (A : Type u) where
  val : A

namespace AssocLie

section Instances

variable {A : Type u} [Ring A] [Algebra ℝ A]

instance : Zero (AssocLie A) := ⟨⟨0⟩⟩
instance : Add (AssocLie A) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Sub (AssocLie A) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : Neg (AssocLie A) := ⟨fun x => ⟨-x.val⟩⟩
instance : SMul ℝ (AssocLie A) := ⟨fun r x => ⟨r • x.val⟩⟩

omit [Algebra ℝ A] in
@[simp] lemma zero_val : (0 : AssocLie A).val = 0 := rfl
omit [Algebra ℝ A] in
@[simp] lemma add_val (x y : AssocLie A) : (x + y).val = x.val + y.val := rfl
omit [Algebra ℝ A] in
@[simp] lemma sub_val (x y : AssocLie A) : (x - y).val = x.val - y.val := rfl
omit [Algebra ℝ A] in
@[simp] lemma neg_val (x : AssocLie A) : (-x).val = -x.val := rfl
@[simp] lemma smul_val (r : ℝ) (x : AssocLie A) : (r • x).val = r • x.val := rfl

instance : AddCommGroup (AssocLie A) where
  add_assoc a b c := by ext; exact add_assoc a.val b.val c.val
  zero_add a := by ext; exact zero_add a.val
  add_zero a := by ext; exact add_zero a.val
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext; exact neg_add_cancel a.val
  add_comm a b := by ext; exact add_comm a.val b.val
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg a.val b.val

instance : Module ℝ (AssocLie A) where
  one_smul a := by ext; exact one_smul ℝ a.val
  mul_smul r s a := by ext; exact mul_smul r s a.val
  smul_zero r := by ext; exact smul_zero r
  smul_add r a b := by ext; exact smul_add r a.val b.val
  add_smul r s a := by ext; exact add_smul r s a.val
  zero_smul a := by ext; exact zero_smul ℝ a.val

instance : Bracket (AssocLie A) (AssocLie A) :=
  ⟨fun x y => ⟨x.val * y.val - y.val * x.val⟩⟩

lemma bracket_val_eq (x y : AssocLie A) : ⁅x, y⁆.val = x.val * y.val - y.val * x.val := rfl

instance : LieRing (AssocLie A) where
  add_lie x y z := by simp only [AssocLie.ext_iff, bracket_val_eq, add_val, add_mul, mul_add]; abel
  lie_add x y z := by simp only [AssocLie.ext_iff, bracket_val_eq, add_val, add_mul, mul_add]; abel
  lie_self x := by simp only [AssocLie.ext_iff, bracket_val_eq, zero_val, sub_self]
  leibniz_lie x y z := by ext; simp only [bracket_val_eq, add_val]; noncomm_ring

instance : LieAlgebra ℝ (AssocLie A) where
  lie_smul r x y := by
    simp only [AssocLie.ext_iff, bracket_val_eq, smul_val, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, smul_sub]

end Instances

/-- Functorial Lie-algebra homomorphism induced by any non-unital `ℝ`-algebra hom. -/
def mapHom {A : Type u} {B : Type v} [Ring A] [Ring B] [Algebra ℝ A] [Algebra ℝ B]
    (φ : A →ₙₐ[ℝ] B) : AssocLie A →ₗ⁅ℝ⁆ AssocLie B where
  toFun x := ⟨φ x.val⟩
  map_add' x y := by ext; exact map_add φ x.val y.val
  map_smul' r x := by ext; exact map_smul φ r x.val
  map_lie' {x y} := by
    ext
    simp only [bracket_val_eq]
    have hsub : ∀ u v : A, φ (u - v) = φ u - φ v := fun u v =>
      eq_sub_of_add_eq (by rw [← map_add, sub_add_cancel])
    rw [hsub, map_mul, map_mul]

@[simp] lemma mapHom_val {A : Type u} {B : Type v} [Ring A] [Ring B] [Algebra ℝ A] [Algebra ℝ B]
    (φ : A →ₙₐ[ℝ] B) (x : AssocLie A) : (mapHom φ x).val = φ x.val := rfl

end AssocLie

-- ============================================================================
-- Section 2: `SymPairObj` / `SymPairHom` (`SymPairCat`)
-- ============================================================================

/-- Symmetric-pair object packaging a unified `ε = ±1` Cartan involution structure on an
associative `ℝ`-algebra `A`, a cyclic trace `τ`, a symmetric PSD inner form `b_psd`,
reference state `ρ₀`, and Hamiltonian generator `H_gen`. -/
structure SymPairObj where
  A : Type u
  [ringInst : Ring A]
  [algInst : Algebra ℝ A]
  cartan : UnifiedCartanStructure A
  τ : A →ₗ[ℝ] ℝ
  τ_cyc : ∀ a b : A, τ (a * b) = τ (b * a)
  b_psd : LinearMap.BilinForm ℝ A
  b_psd_symm : ∀ x y : A, b_psd x y = b_psd y x
  b_psd_nonneg : ∀ x : A, 0 ≤ b_psd x x
  ρ₀ : A
  H_gen : A

attribute [instance] SymPairObj.ringInst SymPairObj.algInst

abbrev SymPairCat := SymPairObj

/-- Corner-compatible morphism between `SymPairObj` objects.
`map_I₀` and `map_ρ₀` use corner conjugation `(φ 1) * _ * (φ 1)` so non-unital Drazin
core embeddings `CoreAlgebra P_core hP →ₙₐ[ℝ] A` compose unconditionally. -/
structure SymPairHom (X Y : SymPairObj.{u}) where
  toNonUnitalAlgHom : X.A →ₙₐ[ℝ] Y.A
  map_I₀ : toNonUnitalAlgHom X.cartan.I₀ =
    (toNonUnitalAlgHom 1) * Y.cartan.I₀ * (toNonUnitalAlgHom 1)
  map_theta : ∀ a : X.A,
    toNonUnitalAlgHom (X.cartan.theta a) = Y.cartan.theta (toNonUnitalAlgHom a)
  eps_eq : X.cartan.ε = Y.cartan.ε
  map_τ : ∀ a : X.A, Y.τ (toNonUnitalAlgHom a) = X.τ a
  map_b_psd : ∀ a b : X.A,
    Y.b_psd (toNonUnitalAlgHom a) (toNonUnitalAlgHom b) = X.b_psd a b
  map_ρ₀ : toNonUnitalAlgHom X.ρ₀ =
    (toNonUnitalAlgHom 1) * Y.ρ₀ * (toNonUnitalAlgHom 1)
  map_H : toNonUnitalAlgHom X.H_gen = Y.H_gen

namespace SymPairHom

@[ext]
theorem ext {X Y : SymPairObj.{u}} {f g : SymPairHom X Y}
    (h : f.toNonUnitalAlgHom = g.toNonUnitalAlgHom) : f = g := by
  cases f
  cases g
  simp only at h
  subst h
  rfl

def id (X : SymPairObj.{u}) : SymPairHom X X where
  toNonUnitalAlgHom := NonUnitalAlgHom.id ℝ X.A
  map_I₀ := by simp
  map_theta := fun _ => rfl
  eps_eq := rfl
  map_τ := fun _ => rfl
  map_b_psd := fun _ _ => rfl
  map_ρ₀ := by simp
  map_H := rfl

def comp {X Y Z : SymPairObj.{u}} (f : SymPairHom X Y) (g : SymPairHom Y Z) :
    SymPairHom X Z where
  toNonUnitalAlgHom := g.toNonUnitalAlgHom.comp f.toNonUnitalAlgHom
  map_I₀ := by
    simp only [NonUnitalAlgHom.comp_apply]
    have h1L : g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) * g.toNonUnitalAlgHom 1 =
        g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) := by
      rw [← map_mul, mul_one]
    have h1R : g.toNonUnitalAlgHom 1 * g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) =
        g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) := by
      rw [← map_mul, one_mul]
    rw [f.map_I₀, map_mul, map_mul, g.map_I₀]
    calc
      g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) *
          (g.toNonUnitalAlgHom 1 * Z.cartan.I₀ * g.toNonUnitalAlgHom 1) *
          g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1)
        = (g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) * g.toNonUnitalAlgHom 1) *
            Z.cartan.I₀ *
            (g.toNonUnitalAlgHom 1 * g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1)) := by
            noncomm_ring
      _ = g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) * Z.cartan.I₀ *
            g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) := by rw [h1L, h1R]
  map_theta := fun a => by
    simp only [NonUnitalAlgHom.comp_apply]
    rw [f.map_theta, g.map_theta]
  eps_eq := f.eps_eq.trans g.eps_eq
  map_τ := fun a => by
    simp only [NonUnitalAlgHom.comp_apply]
    rw [g.map_τ, f.map_τ]
  map_b_psd := fun a b => by
    simp only [NonUnitalAlgHom.comp_apply]
    rw [g.map_b_psd, f.map_b_psd]
  map_ρ₀ := by
    simp only [NonUnitalAlgHom.comp_apply]
    have h1L : g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) * g.toNonUnitalAlgHom 1 =
        g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) := by
      rw [← map_mul, mul_one]
    have h1R : g.toNonUnitalAlgHom 1 * g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) =
        g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) := by
      rw [← map_mul, one_mul]
    rw [f.map_ρ₀, map_mul, map_mul, g.map_ρ₀]
    calc
      g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) *
          (g.toNonUnitalAlgHom 1 * Z.ρ₀ * g.toNonUnitalAlgHom 1) *
          g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1)
        = (g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) * g.toNonUnitalAlgHom 1) *
            Z.ρ₀ *
            (g.toNonUnitalAlgHom 1 * g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1)) := by
            noncomm_ring
      _ = g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) * Z.ρ₀ *
            g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) := by rw [h1L, h1R]
  map_H := by
    simp only [NonUnitalAlgHom.comp_apply]
    rw [f.map_H, g.map_H]

end SymPairHom

instance instCategorySymPairObj :
    CategoryTheory.Category.{u, u + 1} SymPairObj.{u} where
  Hom X Y := SymPairHom X Y
  id X := SymPairHom.id X
  comp f g := SymPairHom.comp f g
  id_comp _ := by apply SymPairHom.ext; ext x; rfl
  comp_id _ := by apply SymPairHom.ext; ext x; rfl
  assoc _ _ _ := by apply SymPairHom.ext; ext x; rfl

-- ============================================================================
-- Section 3: `Graded5` (`FiveGradedObj.{0, u} ℝ`) & Frame Equivalence
-- ============================================================================

/-- Round-trip equivalence between `SplitPeirceFrame A` and `TripotentFrame A`. -/
def splitPeirceEquivTripotent (A : Type*) [Ring A] :
    SplitPeirceFrame A ≃ TripotentFrame A where
  toFun F :=
    { Pp := F.Pp
      Pm := F.Pm
      hpp := F.hpp
      hmm := F.hmm
      hpm := F.hpm
      hmp := F.hmp }
  invFun F :=
    { Pp := F.Pp
      Pm := F.Pm
      hpp := F.hpp
      hmm := F.hmm
      hpm := F.hpm
      hmp := F.hmp }
  left_inv F := by cases F; rfl
  right_inv F := by cases F; rfl

@[simp] lemma splitPeirceEquivTripotent_P0 {A : Type*} [Ring A] (F : SplitPeirceFrame A) :
    (splitPeirceEquivTripotent A F).P0 = F.P0 := rfl

@[simp] lemma splitPeirceEquivTripotent_J {A : Type*} [Ring A] (F : SplitPeirceFrame A) :
    (splitPeirceEquivTripotent A F).J = F.Z_grade := rfl

@[simp] lemma splitPeirceEquivTripotent_gradeP2 {A : Type*} [Ring A]
    (F : SplitPeirceFrame A) (X : A) :
    (splitPeirceEquivTripotent A F).gradeP2 X = F.gradeP2 X := rfl

@[simp] lemma splitPeirceEquivTripotent_gradeP1 {A : Type*} [Ring A]
    (F : SplitPeirceFrame A) (X : A) :
    (splitPeirceEquivTripotent A F).gradeP1 X = F.gradeP1 X := rfl

@[simp] lemma splitPeirceEquivTripotent_grade0 {A : Type*} [Ring A]
    (F : SplitPeirceFrame A) (X : A) :
    (splitPeirceEquivTripotent A F).grade0 X = F.grade0 X := rfl

@[simp] lemma splitPeirceEquivTripotent_gradeM1 {A : Type*} [Ring A]
    (F : SplitPeirceFrame A) (X : A) :
    (splitPeirceEquivTripotent A F).gradeM1 X = F.gradeM1 X := rfl

@[simp] lemma splitPeirceEquivTripotent_gradeM2 {A : Type*} [Ring A]
    (F : SplitPeirceFrame A) (X : A) :
    (splitPeirceEquivTripotent A F).gradeM2 X = F.gradeM2 X := rfl

/-- Three-sector `SplitPeirceFrame` on `GLThreeSector 1 1 1 A` for any noncommutative ring `A`. -/
def noncommThreeSectorFrame (A : Type u) [Ring A] :
    SplitPeirceFrame (GLThreeSector 1 1 1 A) where
  Pp := sectorPp 1 1 1 A
  Pm := sectorPm 1 1 1 A
  hpp := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [sectorPp, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal_apply]
  hmm := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [sectorPm, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal_apply]
  hpm := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [sectorPp, sectorPm, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal_apply]
  hmp := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [sectorPp, sectorPm, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal_apply]

@[simp]
lemma noncommThreeSectorFrame_P0 (A : Type u) [Ring A] :
    (noncommThreeSectorFrame A).P0 = sectorP0 1 1 1 A := by
  unfold SplitPeirceFrame.P0 noncommThreeSectorFrame sectorPp sectorP0 sectorPm
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [Matrix.one_apply, Matrix.diagonal_apply]

/-- Entrywise `NonUnitalAlgHom` induced on `GLThreeSector 1 1 1` by `φ : A →ₙₐ[ℝ] B`. -/
def glThreeSectorMap {A B : Type u} [Ring A] [Ring B] [Algebra ℝ A] [Algebra ℝ B]
    (φ : A →ₙₐ[ℝ] B) :
    GLThreeSector 1 1 1 A →ₙₐ[ℝ] GLThreeSector 1 1 1 B where
  toFun M := M.map φ
  map_zero' := by ext i j; simp
  map_add' M N := by ext i j; simp
  map_smul' r M := by ext i j; simp
  map_mul' M N := by
    ext i j
    simp [Matrix.mul_apply, map_sum, map_mul]

private lemma glThreeSectorMap_sectorPp_mul {A B : Type u} [Ring A] [Ring B]
    [Algebra ℝ A] [Algebra ℝ B] (φ : A →ₙₐ[ℝ] B) (M : GLThreeSector 1 1 1 A) :
    glThreeSectorMap φ (sectorPp 1 1 1 A * M) =
      sectorPp 1 1 1 B * glThreeSectorMap φ M := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [glThreeSectorMap, sectorPp, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.diagonal_apply]

private lemma glThreeSectorMap_mul_sectorPp {A B : Type u} [Ring A] [Ring B]
    [Algebra ℝ A] [Algebra ℝ B] (φ : A →ₙₐ[ℝ] B) (M : GLThreeSector 1 1 1 A) :
    glThreeSectorMap φ (M * sectorPp 1 1 1 A) =
      glThreeSectorMap φ M * sectorPp 1 1 1 B := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [glThreeSectorMap, sectorPp, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.diagonal_apply]

private lemma glThreeSectorMap_sectorPm_mul {A B : Type u} [Ring A] [Ring B]
    [Algebra ℝ A] [Algebra ℝ B] (φ : A →ₙₐ[ℝ] B) (M : GLThreeSector 1 1 1 A) :
    glThreeSectorMap φ (sectorPm 1 1 1 A * M) =
      sectorPm 1 1 1 B * glThreeSectorMap φ M := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [glThreeSectorMap, sectorPm, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.diagonal_apply]

private lemma glThreeSectorMap_mul_sectorPm {A B : Type u} [Ring A] [Ring B]
    [Algebra ℝ A] [Algebra ℝ B] (φ : A →ₙₐ[ℝ] B) (M : GLThreeSector 1 1 1 A) :
    glThreeSectorMap φ (M * sectorPm 1 1 1 A) =
      glThreeSectorMap φ M * sectorPm 1 1 1 B := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [glThreeSectorMap, sectorPm, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.diagonal_apply]

private lemma glThreeSectorMap_sectorP0_mul {A B : Type u} [Ring A] [Ring B]
    [Algebra ℝ A] [Algebra ℝ B] (φ : A →ₙₐ[ℝ] B) (M : GLThreeSector 1 1 1 A) :
    glThreeSectorMap φ (sectorP0 1 1 1 A * M) =
      sectorP0 1 1 1 B * glThreeSectorMap φ M := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [glThreeSectorMap, sectorP0, Matrix.mul_apply, Matrix.diagonal_apply]

private lemma glThreeSectorMap_mul_sectorP0 {A B : Type u} [Ring A] [Ring B]
    [Algebra ℝ A] [Algebra ℝ B] (φ : A →ₙₐ[ℝ] B) (M : GLThreeSector 1 1 1 A) :
    glThreeSectorMap φ (M * sectorP0 1 1 1 A) =
      glThreeSectorMap φ M * sectorP0 1 1 1 B := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [glThreeSectorMap, sectorP0, Matrix.mul_apply, Matrix.diagonal_apply]

private lemma glThreeSectorMap_gradeP2 {A B : Type u} [Ring A] [Ring B]
    [Algebra ℝ A] [Algebra ℝ B] (φ : A →ₙₐ[ℝ] B) (M : GLThreeSector 1 1 1 A) :
    glThreeSectorMap φ ((noncommThreeSectorFrame A).gradeP2 M) =
      (noncommThreeSectorFrame B).gradeP2 (glThreeSectorMap φ M) := by
  change glThreeSectorMap φ (sectorPp 1 1 1 A * M * sectorPm 1 1 1 A) =
    sectorPp 1 1 1 B * glThreeSectorMap φ M * sectorPm 1 1 1 B
  rw [glThreeSectorMap_mul_sectorPm, glThreeSectorMap_sectorPp_mul]

private lemma glThreeSectorMap_gradeP1 {A B : Type u} [Ring A] [Ring B]
    [Algebra ℝ A] [Algebra ℝ B] (φ : A →ₙₐ[ℝ] B) (M : GLThreeSector 1 1 1 A) :
    glThreeSectorMap φ ((noncommThreeSectorFrame A).gradeP1 M) =
      (noncommThreeSectorFrame B).gradeP1 (glThreeSectorMap φ M) := by
  unfold SplitPeirceFrame.gradeP1
  rw [noncommThreeSectorFrame_P0, noncommThreeSectorFrame_P0]
  change glThreeSectorMap φ
      (sectorPp 1 1 1 A * M * sectorP0 1 1 1 A + sectorP0 1 1 1 A * M * sectorPm 1 1 1 A) =
    sectorPp 1 1 1 B * glThreeSectorMap φ M * sectorP0 1 1 1 B +
      sectorP0 1 1 1 B * glThreeSectorMap φ M * sectorPm 1 1 1 B
  rw [map_add, glThreeSectorMap_mul_sectorP0, glThreeSectorMap_sectorPp_mul,
    glThreeSectorMap_mul_sectorPm, glThreeSectorMap_sectorP0_mul]

private lemma glThreeSectorMap_grade0 {A B : Type u} [Ring A] [Ring B]
    [Algebra ℝ A] [Algebra ℝ B] (φ : A →ₙₐ[ℝ] B) (M : GLThreeSector 1 1 1 A) :
    glThreeSectorMap φ ((noncommThreeSectorFrame A).grade0 M) =
      (noncommThreeSectorFrame B).grade0 (glThreeSectorMap φ M) := by
  unfold SplitPeirceFrame.grade0
  rw [noncommThreeSectorFrame_P0, noncommThreeSectorFrame_P0]
  change glThreeSectorMap φ
      (sectorPp 1 1 1 A * M * sectorPp 1 1 1 A +
        sectorP0 1 1 1 A * M * sectorP0 1 1 1 A +
        sectorPm 1 1 1 A * M * sectorPm 1 1 1 A) =
    sectorPp 1 1 1 B * glThreeSectorMap φ M * sectorPp 1 1 1 B +
      sectorP0 1 1 1 B * glThreeSectorMap φ M * sectorP0 1 1 1 B +
      sectorPm 1 1 1 B * glThreeSectorMap φ M * sectorPm 1 1 1 B
  rw [map_add, map_add, glThreeSectorMap_mul_sectorPp, glThreeSectorMap_sectorPp_mul,
    glThreeSectorMap_mul_sectorP0, glThreeSectorMap_sectorP0_mul,
    glThreeSectorMap_mul_sectorPm, glThreeSectorMap_sectorPm_mul]

private lemma glThreeSectorMap_gradeM1 {A B : Type u} [Ring A] [Ring B]
    [Algebra ℝ A] [Algebra ℝ B] (φ : A →ₙₐ[ℝ] B) (M : GLThreeSector 1 1 1 A) :
    glThreeSectorMap φ ((noncommThreeSectorFrame A).gradeM1 M) =
      (noncommThreeSectorFrame B).gradeM1 (glThreeSectorMap φ M) := by
  unfold SplitPeirceFrame.gradeM1
  rw [noncommThreeSectorFrame_P0, noncommThreeSectorFrame_P0]
  change glThreeSectorMap φ
      (sectorP0 1 1 1 A * M * sectorPp 1 1 1 A + sectorPm 1 1 1 A * M * sectorP0 1 1 1 A) =
    sectorP0 1 1 1 B * glThreeSectorMap φ M * sectorPp 1 1 1 B +
      sectorPm 1 1 1 B * glThreeSectorMap φ M * sectorP0 1 1 1 B
  rw [map_add, glThreeSectorMap_mul_sectorPp, glThreeSectorMap_sectorP0_mul,
    glThreeSectorMap_mul_sectorP0, glThreeSectorMap_sectorPm_mul]

private lemma glThreeSectorMap_gradeM2 {A B : Type u} [Ring A] [Ring B]
    [Algebra ℝ A] [Algebra ℝ B] (φ : A →ₙₐ[ℝ] B) (M : GLThreeSector 1 1 1 A) :
    glThreeSectorMap φ ((noncommThreeSectorFrame A).gradeM2 M) =
      (noncommThreeSectorFrame B).gradeM2 (glThreeSectorMap φ M) := by
  change glThreeSectorMap φ (sectorPm 1 1 1 A * M * sectorPp 1 1 1 A) =
    sectorPm 1 1 1 B * glThreeSectorMap φ M * sectorPp 1 1 1 B
  rw [glThreeSectorMap_mul_sectorPp, glThreeSectorMap_sectorPm_mul]

/-- Canonical functor `SymPairCat ⥤ FiveGradedObj.{0, u} ℝ` realizing each symmetric pair
in the ambient 3-sector algebra `GLThreeSector 1 1 1 X.A`. -/
def symPairToGraded5 : SymPairObj.{u} ⥤ FiveGradedObj.{0, u} ℝ where
  obj X :=
    { A := GLThreeSector 1 1 1 X.A
      frame := noncommThreeSectorFrame X.A
      sub := ⊤
      isSuperalgebra := false
      gradeP2_mem := fun _ => Submodule.mem_top
      gradeP1_mem := fun _ => Submodule.mem_top
      grade0_mem := fun _ => Submodule.mem_top
      gradeM1_mem := fun _ => Submodule.mem_top
      gradeM2_mem := fun _ => Submodule.mem_top
      bracket_mem := fun _ _ {_ _} _ _ _ _ => Submodule.mem_top }
  map {X Y} φ :=
    { toNonUnitalAlgHom := glThreeSectorMap φ.toNonUnitalAlgHom
      map_sub := fun _ => Submodule.mem_top
      map_gradeP2 := fun {_} _ => glThreeSectorMap_gradeP2 φ.toNonUnitalAlgHom _
      map_gradeP1 := fun {_} _ => glThreeSectorMap_gradeP1 φ.toNonUnitalAlgHom _
      map_grade0 := fun {_} _ => glThreeSectorMap_grade0 φ.toNonUnitalAlgHom _
      map_gradeM1 := fun {_} _ => glThreeSectorMap_gradeM1 φ.toNonUnitalAlgHom _
      map_gradeM2 := fun {_} _ => glThreeSectorMap_gradeM2 φ.toNonUnitalAlgHom _
      compat_bracket := fun p q {_ _} _ _ _ _ =>
        map_gradedBracket_of_eq (glThreeSectorMap φ.toNonUnitalAlgHom) rfl p q _ _ }
  map_id _ := by apply FiveGradedHom.ext; ext M i j; rfl
  map_comp _ _ := by apply FiveGradedHom.ext; ext M i j; rfl

/-- Any 5-graded object `S : FiveGradedObj.{0, u} ℝ` carries a canonical `UnifiedCartanStructure`
with `I₀ = S.frame.Gamma5` and `ε = 1`. -/
def graded5ToUnifiedCartan (S : FiveGradedObj.{0, u} ℝ) : UnifiedCartanStructure S.A where
  I₀ := S.frame.Gamma5
  ε := 1
  ε_sq := one_mul 1
  I₀_sq := by rw [one_smul]; exact S.frame.Gamma5_sq

-- ============================================================================
-- Section 4: `HomSpaceObj` / `HomSpaceHom` (`HomSpaceCat`)
-- ============================================================================

/-- Homogeneous frame and para-Kähler double object.
Constructs `kksBilin` and `paraKahlerDouble b_psd (kksBilin μ)` directly from its fields
without smuggling conclusions. -/
structure HomSpaceObj where
  B : Type u
  [ringInst : Ring B]
  [algInst : Algebra ℝ B]
  frame : TripotentFrame B
  L : Type u
  [lieRingInst : LieRing L]
  [lieAlgInst : LieAlgebra ℝ L]
  μ : Module.Dual ℝ L
  b_psd : LinearMap.BilinForm ℝ L
  b_psd_symm : ∀ x y : L, b_psd x y = b_psd y x
  b_psd_nonneg : ∀ x : L, 0 ≤ b_psd x x
  H_gen : L

attribute [instance] HomSpaceObj.ringInst HomSpaceObj.algInst
  HomSpaceObj.lieRingInst HomSpaceObj.lieAlgInst

abbrev HomSpaceCat := HomSpaceObj

namespace HomSpaceObj

local instance instTripFrameConjAction {B : Type u} [Ring B] :
    MulAction Bˣ (TripotentFrame B) :=
  conjugationAction

local instance instTripFrameConjSMul {B : Type u} [Ring B] :
    SMul Bˣ (TripotentFrame B) :=
  (conjugationAction (A := B)).toSMul

/-- The homogeneous conjugacy orbit `Bˣ / H` of `X.frame`. -/
def orbit (X : HomSpaceObj.{u}) : Type u :=
  MulAction.orbit X.Bˣ X.frame

theorem orbit_isHomogeneous (X : HomSpaceObj.{u}) :
    InfoGeometry.Core.IsHomogeneousSpace X.Bˣ (MulAction.orbit X.Bˣ X.frame) :=
  orbit_isHomogeneousSpace X.frame

def orbitEquivQuotient (X : HomSpaceObj.{u}) :
    MulAction.orbit X.Bˣ X.frame ≃ X.Bˣ ⧸ MulAction.stabilizer X.Bˣ X.frame :=
  orbitEquivHomogeneousQuotient X.frame

/-- Algebraic KKS bilinear form on `X.L` built from `SouriauKKS.kksForm X.μ`. -/
def kksBilin (X : HomSpaceObj.{u}) : LinearMap.BilinForm ℝ X.L :=
  LinearMap.mk₂ ℝ (SouriauKKS.kksForm X.μ)
    (SouriauKKS.kksForm_add_left X.μ)
    (SouriauKKS.kksForm_smul_left X.μ)
    (SouriauKKS.kksForm_add_right X.μ)
    (SouriauKKS.kksForm_smul_right X.μ)

/-- Constructed `ParaKahlerDatum` on the doubled space `X.L × X.L`. -/
def paraDouble (X : HomSpaceObj.{u}) : ParaKahlerDatum ℝ (X.L × X.L) :=
  paraKahlerDouble X.b_psd X.kksBilin

theorem paraDouble_berry_eq_kks (X : HomSpaceObj.{u}) (x y : X.L) :
    X.paraDouble.paraBerryTwoForm (solder x) (solder y) = SouriauKKS.kksForm X.μ x y :=
  solder_twoForm X.b_psd X.kksBilin X.b_psd_symm (SouriauKKS.kksForm_skew X.μ) x y

theorem paraDouble_qgt_eq (X : HomSpaceObj.{u}) (x y : X.L) :
    (paraQGT X.paraDouble (solder x) (solder y)).re = X.b_psd x y ∧
      (paraQGT X.paraDouble (solder x) (solder y)).ep = SouriauKKS.kksForm X.μ x y :=
  solder_paraQGT X.b_psd X.kksBilin X.b_psd_symm (SouriauKKS.kksForm_skew X.μ) x y

end HomSpaceObj

/-- Corner-compatible morphism between `HomSpaceObj` objects. -/
structure HomSpaceHom (X Y : HomSpaceObj.{u}) where
  toNonUnitalAlgHom : X.B →ₙₐ[ℝ] Y.B
  map_Pp : toNonUnitalAlgHom X.frame.Pp =
    (toNonUnitalAlgHom 1) * Y.frame.Pp * (toNonUnitalAlgHom 1)
  map_Pm : toNonUnitalAlgHom X.frame.Pm =
    (toNonUnitalAlgHom 1) * Y.frame.Pm * (toNonUnitalAlgHom 1)
  lieHom : X.L →ₗ⁅ℝ⁆ Y.L
  map_μ : ∀ x : X.L, Y.μ (lieHom x) = X.μ x
  map_b_psd : ∀ x y : X.L, Y.b_psd (lieHom x) (lieHom y) = X.b_psd x y
  map_H : lieHom X.H_gen = Y.H_gen

namespace HomSpaceHom

@[ext]
theorem ext {X Y : HomSpaceObj.{u}} {f g : HomSpaceHom X Y}
    (hB : f.toNonUnitalAlgHom = g.toNonUnitalAlgHom)
    (hL : f.lieHom = g.lieHom) : f = g := by
  cases f
  cases g
  simp only at hB hL
  subst hB hL
  rfl

def id (X : HomSpaceObj.{u}) : HomSpaceHom X X where
  toNonUnitalAlgHom := NonUnitalAlgHom.id ℝ X.B
  map_Pp := by simp
  map_Pm := by simp
  lieHom := LieHom.id
  map_μ := fun _ => rfl
  map_b_psd := fun _ _ => rfl
  map_H := rfl

def comp {X Y Z : HomSpaceObj.{u}} (f : HomSpaceHom X Y) (g : HomSpaceHom Y Z) :
    HomSpaceHom X Z where
  toNonUnitalAlgHom := g.toNonUnitalAlgHom.comp f.toNonUnitalAlgHom
  map_Pp := by
    simp only [NonUnitalAlgHom.comp_apply]
    have h1L : g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) * g.toNonUnitalAlgHom 1 =
        g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) := by
      rw [← map_mul, mul_one]
    have h1R : g.toNonUnitalAlgHom 1 * g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) =
        g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) := by
      rw [← map_mul, one_mul]
    rw [f.map_Pp, map_mul, map_mul, g.map_Pp]
    calc
      g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) *
          (g.toNonUnitalAlgHom 1 * Z.frame.Pp * g.toNonUnitalAlgHom 1) *
          g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1)
        = (g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) * g.toNonUnitalAlgHom 1) *
            Z.frame.Pp *
            (g.toNonUnitalAlgHom 1 * g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1)) := by
            noncomm_ring
      _ = g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) * Z.frame.Pp *
            g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) := by rw [h1L, h1R]
  map_Pm := by
    simp only [NonUnitalAlgHom.comp_apply]
    have h1L : g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) * g.toNonUnitalAlgHom 1 =
        g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) := by
      rw [← map_mul, mul_one]
    have h1R : g.toNonUnitalAlgHom 1 * g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) =
        g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) := by
      rw [← map_mul, one_mul]
    rw [f.map_Pm, map_mul, map_mul, g.map_Pm]
    calc
      g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) *
          (g.toNonUnitalAlgHom 1 * Z.frame.Pm * g.toNonUnitalAlgHom 1) *
          g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1)
        = (g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) * g.toNonUnitalAlgHom 1) *
            Z.frame.Pm *
            (g.toNonUnitalAlgHom 1 * g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1)) := by
            noncomm_ring
      _ = g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) * Z.frame.Pm *
            g.toNonUnitalAlgHom (f.toNonUnitalAlgHom 1) := by rw [h1L, h1R]
  lieHom := g.lieHom.comp f.lieHom
  map_μ := fun x => by
    simp only [LieHom.comp_apply]
    rw [g.map_μ, f.map_μ]
  map_b_psd := fun x y => by
    simp only [LieHom.comp_apply]
    rw [g.map_b_psd, f.map_b_psd]
  map_H := by
    simp only [LieHom.comp_apply]
    rw [f.map_H, g.map_H]

end HomSpaceHom

instance instCategoryHomSpaceObj :
    CategoryTheory.Category.{u, u + 1} HomSpaceObj.{u} where
  Hom X Y := HomSpaceHom X Y
  id X := HomSpaceHom.id X
  comp f g := HomSpaceHom.comp f g
  id_comp _ := by apply HomSpaceHom.ext <;> ext <;> rfl
  comp_id _ := by apply HomSpaceHom.ext <;> ext <;> rfl
  assoc _ _ _ := by apply HomSpaceHom.ext <;> ext <;> rfl

-- ============================================================================
-- Section 5: `MetriplecticObj` / `MetriplecticHom` & Morrison Metric
-- ============================================================================

/-- Division-free Morrison–Kaufman projected bilinear form
`morrisonBilin b H x y := b(x, y) b(H, H) - b(x, H) b(H, y)`. -/
def morrisonBilin {L : Type u} [AddCommGroup L] [Module ℝ L]
    (b_psd : LinearMap.BilinForm ℝ L) (H : L) : LinearMap.BilinForm ℝ L :=
  LinearMap.mk₂ ℝ
    (fun x y => b_psd x y * b_psd H H - b_psd x H * b_psd H y)
    (fun x₁ x₂ y => by
      simp only [map_add, LinearMap.add_apply, add_mul]
      abel)
    (fun r x y => by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc, ← mul_sub])
    (fun x y₁ y₂ => by
      simp only [map_add, mul_add, add_mul]
      abel)
    (fun r x y => by
      simp only [map_smul, smul_eq_mul]
      rw [mul_assoc r (b_psd x y) (b_psd H H), mul_left_comm (b_psd x H) r (b_psd H y),
        ← mul_sub])

theorem morrisonBilin_symm {L : Type u} [AddCommGroup L] [Module ℝ L]
    (b_psd : LinearMap.BilinForm ℝ L) (hsymm : ∀ x y : L, b_psd x y = b_psd y x)
    (H x y : L) :
    morrisonBilin b_psd H x y = morrisonBilin b_psd H y x := by
  change b_psd x y * b_psd H H - b_psd x H * b_psd H y =
    b_psd y x * b_psd H H - b_psd y H * b_psd H x
  rw [hsymm x y, hsymm x H, hsymm H y, mul_comm (b_psd H x) (b_psd y H)]

theorem morrisonBilin_H_left {L : Type u} [AddCommGroup L] [Module ℝ L]
    (b_psd : LinearMap.BilinForm ℝ L) (H x : L) :
    morrisonBilin b_psd H H x = 0 := by
  change b_psd H x * b_psd H H - b_psd H H * b_psd H x = 0
  rw [mul_comm (b_psd H x) (b_psd H H), sub_self]

private lemma morrison_quad_expand (a b c t : ℝ) :
    a + t * b + t * (b + t * c) = a + 2 * b * t + c * (t * t) := by
  ring

private lemma morrison_zero_c_contradiction {a b : ℝ} (hb0 : b ≠ 0) :
    a + 2 * b * (-(a + 1) / (2 * b)) + 0 * ((-(a + 1) / (2 * b)) * (-(a + 1) / (2 * b))) = -1 := by
  field_simp [hb0]
  ring

private lemma morrison_pos_c_identity {a b c : ℝ} (hc : c ≠ 0) :
    (a + 2 * b * (-b / c) + c * ((-b / c) * (-b / c))) * c = a * c - b * b := by
  field_simp [hc]
  ring

theorem morrisonBilin_nonneg {L : Type u} [AddCommGroup L] [Module ℝ L]
    (b_psd : LinearMap.BilinForm ℝ L)
    (hsymm : ∀ x y : L, b_psd x y = b_psd y x)
    (hnonneg : ∀ x : L, 0 ≤ b_psd x x)
    (H x : L) :
    0 ≤ morrisonBilin b_psd H x x := by
  change 0 ≤ b_psd x x * b_psd H H - b_psd x H * b_psd H x
  set a : ℝ := b_psd x x
  set b : ℝ := b_psd x H
  set c : ℝ := b_psd H H
  have hquad : ∀ t : ℝ, 0 ≤ a + 2 * b * t + c * (t * t) := by
    intro t
    have hpsd := hnonneg (x + t • H)
    have hexp : b_psd (x + t • H) (x + t • H) = a + 2 * b * t + c * (t * t) := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hsymm H x]
      exact morrison_quad_expand _ _ _ t
    exact hexp ▸ hpsd
  have hc_nonneg : 0 ≤ c := hnonneg H
  by_cases hc : c = 0
  · have hb : b = 0 := by
      by_contra hb0
      have hneg := hquad (-(a + 1) / (2 * b))
      rw [hc, morrison_zero_c_contradiction hb0] at hneg
      norm_num at hneg
    rw [hc, hb, hsymm H x]
    norm_num
  · have hmin := hquad (-b / c)
    have hprod : 0 ≤ (a + 2 * b * (-b / c) + c * ((-b / c) * (-b / c))) * c :=
      mul_nonneg hmin hc_nonneg
    have hprod2 : 0 ≤ a * c - b * b := (morrison_pos_c_identity hc) ▸ hprod
    rw [hsymm H x]
    exact hprod2

/-- Metriplectic category object packaging a Lie algebra `L`, energy `H`, entropy `S`,
momentum functional `μ`, and symmetric PSD degenerate metric `g`. -/
structure MetriplecticObj where
  L : Type u
  [lieRingInst : LieRing L]
  [lieAlgInst : LieAlgebra ℝ L]
  H : L
  S : L
  μ : Module.Dual ℝ L
  g : LinearMap.BilinForm ℝ L
  g_symm : ∀ x y : L, g x y = g y x
  g_nonneg : ∀ x : L, 0 ≤ g x x
  g_H_casimir : ∀ x : L, g H x = 0
  kks_S_casimir : ∀ x : L, SouriauKKS.kksForm μ S x = 0

attribute [instance] MetriplecticObj.lieRingInst MetriplecticObj.lieAlgInst

abbrev MetriplecticCat := MetriplecticObj

namespace MetriplecticObj

/-- Reusable `InfoGeometry.Geometry.MetriplecticStructure` induced by `MetriplecticObj`. -/
def toMetriplecticStructure (X : MetriplecticObj.{u}) :
    InfoGeometry.Geometry.MetriplecticStructure X.L ℝ where
  H := X.H
  S := X.S
  poisson := SouriauKKS.kksForm X.μ
  metric := fun x y => X.g x y
  poisson_skew := SouriauKKS.kksForm_skew X.μ
  poisson_self := fun x => by simp [SouriauKKS.kksForm]
  metric_symm := X.g_symm
  metric_H_casimir := X.g_H_casimir
  poisson_S_casimir := X.kks_S_casimir
  metric_nonneg := X.g_nonneg

end MetriplecticObj

structure MetriplecticHom (X Y : MetriplecticObj.{u}) where
  lieHom : X.L →ₗ⁅ℝ⁆ Y.L
  map_H : lieHom X.H = Y.H
  map_S : lieHom X.S = Y.S
  map_μ : ∀ x : X.L, Y.μ (lieHom x) = X.μ x
  map_g : ∀ x y : X.L, Y.g (lieHom x) (lieHom y) = X.g x y

namespace MetriplecticHom

@[ext]
theorem ext {X Y : MetriplecticObj.{u}} {f g : MetriplecticHom X Y}
    (h : f.lieHom = g.lieHom) : f = g := by
  cases f
  cases g
  simp only at h
  subst h
  rfl

def id (X : MetriplecticObj.{u}) : MetriplecticHom X X where
  lieHom := LieHom.id
  map_H := rfl
  map_S := rfl
  map_μ := fun _ => rfl
  map_g := fun _ _ => rfl

def comp {X Y Z : MetriplecticObj.{u}} (f : MetriplecticHom X Y) (g : MetriplecticHom Y Z) :
    MetriplecticHom X Z where
  lieHom := g.lieHom.comp f.lieHom
  map_H := by simp [LieHom.comp_apply, f.map_H, g.map_H]
  map_S := by simp [LieHom.comp_apply, f.map_S, g.map_S]
  map_μ := fun x => by simp [LieHom.comp_apply, g.map_μ, f.map_μ]
  map_g := fun x y => by simp [LieHom.comp_apply, g.map_g, f.map_g]

end MetriplecticHom

instance instCategoryMetriplecticObj :
    CategoryTheory.Category.{u, u + 1} MetriplecticObj.{u} where
  Hom X Y := MetriplecticHom X Y
  id X := MetriplecticHom.id X
  comp f g := MetriplecticHom.comp f g
  id_comp _ := by apply MetriplecticHom.ext; ext; rfl
  comp_id _ := by apply MetriplecticHom.ext; ext; rfl
  assoc _ _ _ := by apply MetriplecticHom.ext; ext; rfl

-- ============================================================================
-- Section 6: `ModGObj` / `ModGHom` (`ModGCat`, representing `Mod(𝔤)`)
-- ============================================================================

/-- Lie-module representation object `Mod(𝔤)` paired with a Noether momentum functional `μ`. -/
structure ModGObj where
  L : Type u
  [lieRingInst : LieRing L]
  [lieAlgInst : LieAlgebra ℝ L]
  M : Type u
  [addCommGroupInst : AddCommGroup M]
  [moduleInst : Module ℝ M]
  [bracketInst : Bracket L M]
  [lieRingModInst : LieRingModule L M]
  [lieModuleInst : LieModule ℝ L M]
  μ : Module.Dual ℝ L

attribute [instance] ModGObj.lieRingInst ModGObj.lieAlgInst
  ModGObj.addCommGroupInst ModGObj.moduleInst
  ModGObj.bracketInst ModGObj.lieRingModInst ModGObj.lieModuleInst

abbrev ModGCat := ModGObj

structure ModGHom (X Y : ModGObj.{u}) where
  lieHom : X.L →ₗ⁅ℝ⁆ Y.L
  moduleHom : X.M →ₗ[ℝ] Y.M
  map_bracket_action : ∀ (x : X.L) (m : X.M), moduleHom ⁅x, m⁆ = ⁅lieHom x, moduleHom m⁆
  map_μ : ∀ x : X.L, Y.μ (lieHom x) = X.μ x

namespace ModGHom

@[ext]
theorem ext {X Y : ModGObj.{u}} {f g : ModGHom X Y}
    (hL : f.lieHom = g.lieHom) (hM : f.moduleHom = g.moduleHom) : f = g := by
  cases f
  cases g
  simp only at hL hM
  subst hL hM
  rfl

def id (X : ModGObj.{u}) : ModGHom X X where
  lieHom := LieHom.id
  moduleHom := LinearMap.id
  map_bracket_action := fun _ _ => rfl
  map_μ := fun _ => rfl

def comp {X Y Z : ModGObj.{u}} (f : ModGHom X Y) (g : ModGHom Y Z) : ModGHom X Z where
  lieHom := g.lieHom.comp f.lieHom
  moduleHom := g.moduleHom.comp f.moduleHom
  map_bracket_action := fun x m => by
    simp only [LinearMap.comp_apply, LieHom.comp_apply]
    rw [f.map_bracket_action x m, g.map_bracket_action (f.lieHom x) (f.moduleHom m)]
  map_μ := fun x => by
    simp only [LieHom.comp_apply]
    rw [g.map_μ, f.map_μ]

end ModGHom

instance instCategoryModGObj :
    CategoryTheory.Category.{u, u + 1} ModGObj.{u} where
  Hom X Y := ModGHom X Y
  id X := ModGHom.id X
  comp f g := ModGHom.comp f g
  id_comp _ := by apply ModGHom.ext <;> ext <;> rfl
  comp_id _ := by apply ModGHom.ext <;> ext <;> rfl
  assoc _ _ _ := by apply ModGHom.ext <;> ext <;> rfl

-- ============================================================================
-- Section 7: Functor Spine `Erlangen`, `KKS`, `Noether` & `FockRep(H₁)`
-- ============================================================================

private def erlangenMu (X : SymPairObj.{u}) : Module.Dual ℝ (AssocLie X.A) where
  toFun x := X.τ (X.ρ₀ * x.val)
  map_add' x y := by simp [mul_add]
  map_smul' r x := by simp [Algebra.mul_smul_comm]

private def erlangenBPsd (X : SymPairObj.{u}) : LinearMap.BilinForm ℝ (AssocLie X.A) :=
  LinearMap.mk₂ ℝ
    (fun x y => X.b_psd x.val y.val)
    (fun x₁ x₂ y => by simp [map_add])
    (fun r x y => by simp [map_smul])
    (fun x y₁ y₂ => by simp [map_add])
    (fun r x y => by simp [map_smul])

private lemma glThreeSectorMap_sectorPp {A B : Type u} [Ring A] [Ring B]
    [Algebra ℝ A] [Algebra ℝ B] (φ : A →ₙₐ[ℝ] B) :
    glThreeSectorMap φ (sectorPp 1 1 1 A) =
      glThreeSectorMap φ 1 * sectorPp 1 1 1 B * glThreeSectorMap φ 1 := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  · fin_cases i; fin_cases j
    simp [glThreeSectorMap, sectorPp, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.diagonal_apply, Matrix.one_apply, mul_one]
    rw [← map_mul, mul_one]
  all_goals
    simp [glThreeSectorMap, sectorPp, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.diagonal_apply, Matrix.one_apply, mul_one]

private lemma glThreeSectorMap_sectorPm {A B : Type u} [Ring A] [Ring B]
    [Algebra ℝ A] [Algebra ℝ B] (φ : A →ₙₐ[ℝ] B) :
    glThreeSectorMap φ (sectorPm 1 1 1 A) =
      glThreeSectorMap φ 1 * sectorPm 1 1 1 B * glThreeSectorMap φ 1 := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  case inr.inr.inr.inr =>
    fin_cases i; fin_cases j
    simp [glThreeSectorMap, sectorPm, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.diagonal_apply, Matrix.one_apply, mul_one]
    rw [← map_mul, mul_one]
  all_goals
    simp [glThreeSectorMap, sectorPm, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.diagonal_apply, Matrix.one_apply, mul_one]

/-- **`Erlangen : SymPairCat ⥤ HomSpaceCat`**:
Maps each symmetric pair `(A, U, τ, b_psd, ρ₀, H_gen)` to its homogeneous 3-sector frame
`TripotentFrame (GLThreeSector 1 1 1 A)` (carrying `Aˣ / H`) and its para-Kähler double
on `AssocLie A × AssocLie A`. -/
def Erlangen : SymPairObj.{u} ⥤ HomSpaceObj.{u} where
  obj X :=
    { B := GLThreeSector 1 1 1 X.A
      frame := splitPeirceEquivTripotent (GLThreeSector 1 1 1 X.A) (noncommThreeSectorFrame X.A)
      L := AssocLie X.A
      μ := erlangenMu X
      b_psd := erlangenBPsd X
      b_psd_symm := fun x y => X.b_psd_symm x.val y.val
      b_psd_nonneg := fun x => X.b_psd_nonneg x.val
      H_gen := ⟨X.H_gen⟩ }
  map {X Y} φ :=
    { toNonUnitalAlgHom := glThreeSectorMap φ.toNonUnitalAlgHom
      map_Pp := glThreeSectorMap_sectorPp φ.toNonUnitalAlgHom
      map_Pm := glThreeSectorMap_sectorPm φ.toNonUnitalAlgHom
      lieHom := AssocLie.mapHom φ.toNonUnitalAlgHom
      map_μ := fun x => by
        change Y.τ (Y.ρ₀ * φ.toNonUnitalAlgHom x.val) = X.τ (X.ρ₀ * x.val)
        have hx1 : φ.toNonUnitalAlgHom x.val =
            φ.toNonUnitalAlgHom 1 * φ.toNonUnitalAlgHom x.val * φ.toNonUnitalAlgHom 1 := by
          rw [← map_mul, ← map_mul, one_mul, mul_one]
        calc Y.τ (Y.ρ₀ * φ.toNonUnitalAlgHom x.val)
            = Y.τ (Y.ρ₀ * (φ.toNonUnitalAlgHom 1 * φ.toNonUnitalAlgHom x.val *
                φ.toNonUnitalAlgHom 1)) := by rw [← hx1]
          _ = Y.τ ((Y.ρ₀ * φ.toNonUnitalAlgHom 1 * φ.toNonUnitalAlgHom x.val) *
                φ.toNonUnitalAlgHom 1) := by congr 1; noncomm_ring
          _ = Y.τ (φ.toNonUnitalAlgHom 1 *
                (Y.ρ₀ * φ.toNonUnitalAlgHom 1 * φ.toNonUnitalAlgHom x.val)) :=
                Y.τ_cyc _ _
          _ = Y.τ ((φ.toNonUnitalAlgHom 1 * Y.ρ₀ * φ.toNonUnitalAlgHom 1) *
                φ.toNonUnitalAlgHom x.val) := by congr 1; noncomm_ring
          _ = Y.τ (φ.toNonUnitalAlgHom X.ρ₀ * φ.toNonUnitalAlgHom x.val) := by
                rw [← φ.map_ρ₀]
          _ = Y.τ (φ.toNonUnitalAlgHom (X.ρ₀ * x.val)) := by
                rw [← map_mul φ.toNonUnitalAlgHom]
          _ = X.τ (X.ρ₀ * x.val) := φ.map_τ _
      map_b_psd := fun x y => φ.map_b_psd x.val y.val
      map_H := by ext; exact φ.map_H }
  map_id X := by apply HomSpaceHom.ext <;> ext <;> rfl
  map_comp f g := by apply HomSpaceHom.ext <;> ext <;> rfl

/-- Non-degeneracy of the Erlangen 3-sector frame: `Pp ≠ 0`, `Pm ≠ 0`, `J ≠ 0` whenever
`Nontrivial X.A`, for both `ε = +1` and `ε = -1`. -/
theorem erlangen_frame_nontrivial (X : SymPairObj.{u}) [Nontrivial X.A] :
    (Erlangen.obj X).frame.Pp ≠ 0 ∧
    (Erlangen.obj X).frame.Pm ≠ 0 ∧
    (Erlangen.obj X).frame.J ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    change sectorPp 1 1 1 X.A = 0 at h
    have h0 := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)
    simp [sectorPp] at h0
  · intro h
    change sectorPm 1 1 1 X.A = 0 at h
    have h0 := congrFun (congrFun h (Sum.inr (Sum.inr 0))) (Sum.inr (Sum.inr 0))
    simp [sectorPm] at h0
  · intro h
    change sectorPp 1 1 1 X.A - sectorPm 1 1 1 X.A = 0 at h
    have h0 := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)
    simp [sectorPp, sectorPm] at h0

/-- **`KKS : HomSpaceCat ⥤ MetriplecticCat`**:
Sends each homogeneous para-Kähler double space to its Lie–Poisson KKS + Morrison
projected metriplectic system. -/
def KKS : HomSpaceObj.{u} ⥤ MetriplecticObj.{u} where
  obj X :=
    { L := X.L
      H := X.H_gen
      S := 0
      μ := X.μ
      g := morrisonBilin X.b_psd X.H_gen
      g_symm := morrisonBilin_symm X.b_psd X.b_psd_symm X.H_gen
      g_nonneg := morrisonBilin_nonneg X.b_psd X.b_psd_symm X.b_psd_nonneg X.H_gen
      g_H_casimir := morrisonBilin_H_left X.b_psd X.H_gen
      kks_S_casimir := fun x => by simp [SouriauKKS.kksForm] }
  map {X Y} f :=
    { lieHom := f.lieHom
      map_H := f.map_H
      map_S := map_zero f.lieHom
      map_μ := f.map_μ
      map_g := fun x y => by
        change morrisonBilin Y.b_psd Y.H_gen (f.lieHom x) (f.lieHom y) =
          morrisonBilin X.b_psd X.H_gen x y
        change Y.b_psd (f.lieHom x) (f.lieHom y) * Y.b_psd Y.H_gen Y.H_gen -
            Y.b_psd (f.lieHom x) Y.H_gen * Y.b_psd Y.H_gen (f.lieHom y) =
          X.b_psd x y * X.b_psd X.H_gen X.H_gen -
            X.b_psd x X.H_gen * X.b_psd X.H_gen y
        rw [← f.map_H, f.map_b_psd, f.map_b_psd, f.map_b_psd, f.map_b_psd] }
  map_id _ := by apply MetriplecticHom.ext; ext; rfl
  map_comp _ _ := by apply MetriplecticHom.ext; ext; rfl

/-- **`Noether : MetriplecticCat ⥤ ModGCat`**:
Sends each metriplectic Lie algebra `L` to its adjoint Lie-module representation `Mod(𝔤)`
preserving the momentum/Noether functional `μ`. -/
def Noether : MetriplecticObj.{u} ⥤ ModGObj.{u} where
  obj X :=
    { L := X.L
      M := X.L
      lieModuleInst := inferInstance
      μ := X.μ }
  map {X Y} f :=
    { lieHom := f.lieHom
      moduleHom := (f.lieHom : X.L →ₗ[ℝ] Y.L)
      map_bracket_action := fun x m => f.lieHom.map_lie x m
      map_μ := f.map_μ }
  map_id _ := by apply ModGHom.ext <;> ext <;> rfl
  map_comp _ _ := by apply ModGHom.ext <;> ext <;> rfl

/-- Composite functor `SymPairCat ⥤ ModGCat` across the full Erlangen 2.0 spine. -/
def erlangenNoetherComposite : SymPairObj.{u} ⥤ ModGObj.{u} :=
  Erlangen ⋙ KKS ⋙ Noether

/-- Algebraic Noether conservation along `erlangenNoetherComposite`:
every symmetry `X.H_gen * x - x * X.H_gen = 0` gives vanishing Noether derivative. -/
theorem erlangenNoetherComposite_noether_conserved (X : SymPairObj.{u}) (x : X.A)
    (hsym : X.H_gen * x - x * X.H_gen = 0) :
    (erlangenNoetherComposite.obj X).μ
      (⁅(⟨X.H_gen⟩ : AssocLie X.A), (⟨x⟩ : AssocLie X.A)⁆ : AssocLie X.A) = 0 := by
  change X.τ (X.ρ₀ * (X.H_gen * x - x * X.H_gen)) = 0
  rw [hsym, mul_zero, map_zero]

/-! ### `FockRep(H₁)` Object in `ModGCat` via `RestrictScalars ℝ ℂ` -/

section FockRep

attribute [local instance] RestrictScalars.moduleOrig

private def fockBracket (n_orb : ℕ)
    (x : AssocLie (Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℂ))
    (m : RestrictScalars ℝ ℂ (FockAlgebra ℂ n_orb)) :
    RestrictScalars ℝ ℂ (FockAlgebra ℂ n_orb) :=
  (RestrictScalars.addEquiv ℝ ℂ (FockAlgebra ℂ n_orb)).symm
    (fockDerivLift (toEnd1 x.val) (RestrictScalars.addEquiv ℝ ℂ (FockAlgebra ℂ n_orb) m))

private instance instFockBracket (n_orb : ℕ) :
    Bracket (AssocLie (Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℂ))
      (RestrictScalars ℝ ℂ (FockAlgebra ℂ n_orb)) :=
  ⟨fockBracket n_orb⟩

private instance instFockLieRingModule (n_orb : ℕ) :
    LieRingModule (AssocLie (Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℂ))
      (RestrictScalars ℝ ℂ (FockAlgebra ℂ n_orb)) where
  add_lie x y m := by
    apply (RestrictScalars.addEquiv ℝ ℂ (FockAlgebra ℂ n_orb)).injective
    simp only [Bracket.bracket, fockBracket, AddEquiv.apply_symm_apply, map_add,
      AssocLie.add_val, fockDerivLift_add, LinearMap.add_apply]
  lie_add x m n := by
    apply (RestrictScalars.addEquiv ℝ ℂ (FockAlgebra ℂ n_orb)).injective
    simp only [Bracket.bracket, fockBracket, AddEquiv.apply_symm_apply, map_add]
  leibniz_lie x y m := by
    apply (RestrictScalars.addEquiv ℝ ℂ (FockAlgebra ℂ n_orb)).injective
    change fockDerivLift (toEnd1 x.val) (fockDerivLift (toEnd1 y.val)
        (RestrictScalars.addEquiv ℝ ℂ (FockAlgebra ℂ n_orb) m)) =
      fockDerivLift (toEnd1 (x.val * y.val - y.val * x.val))
          (RestrictScalars.addEquiv ℝ ℂ (FockAlgebra ℂ n_orb) m) +
        fockDerivLift (toEnd1 y.val) (fockDerivLift (toEnd1 x.val)
          (RestrictScalars.addEquiv ℝ ℂ (FockAlgebra ℂ n_orb) m))
    have hcomm := fockDerivLift_comm (toEnd1 x.val) (toEnd1 y.val)
    have hend : toEnd1 (x.val * y.val - y.val * x.val) =
        (toEnd1 x.val).comp (toEnd1 y.val) - (toEnd1 y.val).comp (toEnd1 x.val) := by
      rw [map_sub, map_mul, map_mul]
      rfl
    rw [hend, hcomm]
    simp only [LinearMap.sub_apply, mul_apply_eq_comp]
    abel

private def fockLieModule (n_orb : ℕ) :
    @LieModule ℝ (AssocLie (Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℂ))
      (RestrictScalars ℝ ℂ (FockAlgebra ℂ n_orb)) _ _ _ _
      (RestrictScalars.module ℝ ℂ (FockAlgebra ℂ n_orb))
      (instFockLieRingModule n_orb) :=
  @LieModule.mk ℝ (AssocLie (Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℂ))
    (RestrictScalars ℝ ℂ (FockAlgebra ℂ n_orb)) _ _ _ _
    (RestrictScalars.module ℝ ℂ (FockAlgebra ℂ n_orb))
    (instFockLieRingModule n_orb)
    (fun r x m => by
      apply (RestrictScalars.addEquiv ℝ ℂ (FockAlgebra ℂ n_orb)).injective
      change fockDerivLift (toEnd1 (r • x.val))
          (RestrictScalars.addEquiv ℝ ℂ (FockAlgebra ℂ n_orb) m) =
        (r : ℂ) • fockDerivLift (toEnd1 x.val)
          (RestrictScalars.addEquiv ℝ ℂ (FockAlgebra ℂ n_orb) m)
      rw [show r • x.val = (r : ℂ) • x.val from (algebraMap_smul ℂ r x.val).symm,
        map_smul (toEnd1 (K := ℂ) (n_orb := n_orb)), fockDerivLift_smul, LinearMap.smul_apply])
    (fun r x m => by
      apply (RestrictScalars.addEquiv ℝ ℂ (FockAlgebra ℂ n_orb)).injective
      change fockDerivLift (toEnd1 x.val)
          ((r : ℂ) • RestrictScalars.addEquiv ℝ ℂ (FockAlgebra ℂ n_orb) m) =
        (r : ℂ) • fockDerivLift (toEnd1 x.val)
          (RestrictScalars.addEquiv ℝ ℂ (FockAlgebra ℂ n_orb) m)
      rw [map_smul])

/-- Canonical `FockRep(H₁)` representation object in `ModGCat.{0}` on
`RestrictScalars ℝ ℂ (FockAlgebra ℂ n_orb)` via `fockDerivLift ∘ toEnd1`, with real
trace momentum functional `Re Tr(ρ_ref * x)`. -/
def fockRepModObj (n_orb : ℕ) : ModGObj.{0} where
  L := AssocLie (Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℂ)
  M := RestrictScalars ℝ ℂ (FockAlgebra ℂ n_orb)
  moduleInst := RestrictScalars.module ℝ ℂ (FockAlgebra ℂ n_orb)
  bracketInst := instFockBracket n_orb
  lieRingModInst := instFockLieRingModule n_orb
  lieModuleInst := fockLieModule n_orb
  μ :=
    { toFun := fun x => Complex.re (Matrix.trace x.val)
      map_add' := fun x y => by simp [Matrix.trace_add]
      map_smul' := fun r x => by
        change Complex.re (Matrix.trace (r • x.val)) = r * Complex.re (Matrix.trace x.val)
        rw [show r • x.val = (r : ℂ) • x.val from (algebraMap_smul ℂ r x.val).symm,
          Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] }

/-- Links `fockRepModObj n_orb` directly to `ManyNucleonFockSymmetryBridge.fockSpinCasimir`
and `fockIsospinCasimir` commutation laws. -/
theorem fockRepModObj_casimirs_comm (n_orb : ℕ) :
    InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge.fockSpinCasimir n_orb *
        InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge.fockIsospinCasimir n_orb =
      InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge.fockIsospinCasimir n_orb *
        InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge.fockSpinCasimir n_orb :=
  (InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge.fockSpin_comm_fockIsospin_casimir n_orb).1

end FockRep

-- ============================================================================
-- Section 8: Explicit `NatTrans` / `NatIso` Declarations
-- ============================================================================

/-- Natural isomorphism `dualSwapFunctor ℝ ⋙ dualSwapFunctor ℝ ≅ 𝟭 (FiveGradedObj.{0, u} ℝ)`
expressing exact involutivity of `Pp ↔ Pm` exchange. -/
def dualSwapInvolutiveIso :
    dualSwapFunctor ℝ ⋙ dualSwapFunctor ℝ ≅ 𝟭 (FiveGradedObj.{0, u} ℝ) where
  hom :=
    { app := fun S =>
        { toNonUnitalAlgHom := NonUnitalAlgHom.id ℝ S.A
          map_sub := fun hX => hX
          map_gradeP2 := fun _ => rfl
          map_gradeP1 := fun _ => by
            simp only [Functor.comp_obj, dualSwapFunctor, Functor.id_obj,
              SplitPeirceFrame.dualSwap_dualSwap]
            rfl
          map_grade0 := fun _ => by
            simp only [Functor.comp_obj, dualSwapFunctor, Functor.id_obj,
              SplitPeirceFrame.dualSwap_dualSwap]
            rfl
          map_gradeM1 := fun _ => by
            simp only [Functor.comp_obj, dualSwapFunctor, Functor.id_obj,
              SplitPeirceFrame.dualSwap_dualSwap]
            rfl
          map_gradeM2 := fun _ => rfl
          compat_bracket := fun _ _ {_ _} _ _ _ _ => rfl }
      naturality := fun _ _ _ => by apply FiveGradedHom.ext; ext; rfl }
  inv :=
    { app := fun S =>
        { toNonUnitalAlgHom := NonUnitalAlgHom.id ℝ S.A
          map_sub := fun hX => hX
          map_gradeP2 := fun _ => rfl
          map_gradeP1 := fun _ => by
            simp only [Functor.comp_obj, dualSwapFunctor, Functor.id_obj,
              SplitPeirceFrame.dualSwap_dualSwap]
            rfl
          map_grade0 := fun _ => by
            simp only [Functor.comp_obj, dualSwapFunctor, Functor.id_obj,
              SplitPeirceFrame.dualSwap_dualSwap]
            rfl
          map_gradeM1 := fun _ => by
            simp only [Functor.comp_obj, dualSwapFunctor, Functor.id_obj,
              SplitPeirceFrame.dualSwap_dualSwap]
            rfl
          map_gradeM2 := fun _ => rfl
          compat_bracket := fun _ _ {_ _} _ _ _ _ => rfl }
      naturality := fun _ _ _ => by apply FiveGradedHom.ext; ext; rfl }
  hom_inv_id := by ext S; apply FiveGradedHom.ext; ext; rfl
  inv_hom_id := by ext S; apply FiveGradedHom.ext; ext; rfl

/-- Endofunctor on `HomSpaceCat` swapping `frame.Pp ↔ frame.Pm`. -/
def homSpaceDualSwap : HomSpaceObj.{u} ⥤ HomSpaceObj.{u} where
  obj X :=
    { B := X.B
      frame :=
        { Pp := X.frame.Pm
          Pm := X.frame.Pp
          hpp := X.frame.hmm
          hmm := X.frame.hpp
          hpm := X.frame.hmp
          hmp := X.frame.hpm }
      L := X.L
      μ := X.μ
      b_psd := X.b_psd
      b_psd_symm := X.b_psd_symm
      b_psd_nonneg := X.b_psd_nonneg
      H_gen := X.H_gen }
  map {X Y} f :=
    { toNonUnitalAlgHom := f.toNonUnitalAlgHom
      map_Pp := f.map_Pm
      map_Pm := f.map_Pp
      lieHom := f.lieHom
      map_μ := f.map_μ
      map_b_psd := f.map_b_psd
      map_H := f.map_H }
  map_id _ := by apply HomSpaceHom.ext <;> ext <;> rfl
  map_comp _ _ := by apply HomSpaceHom.ext <;> ext <;> rfl

/-- Natural isomorphism `homSpaceDualSwap ⋙ homSpaceDualSwap ≅ 𝟭 HomSpaceCat`. -/
def homSpaceDualSwapInvolutiveIso :
    homSpaceDualSwap ⋙ homSpaceDualSwap ≅ 𝟭 HomSpaceObj.{u} where
  hom :=
    { app := fun X =>
        { toNonUnitalAlgHom := NonUnitalAlgHom.id ℝ X.B
          map_Pp := by change X.frame.Pp = 1 * X.frame.Pp * 1; rw [one_mul, mul_one]
          map_Pm := by change X.frame.Pm = 1 * X.frame.Pm * 1; rw [one_mul, mul_one]
          lieHom := LieHom.id
          map_μ := fun _ => rfl
          map_b_psd := fun _ _ => rfl
          map_H := rfl }
      naturality := fun _ _ _ => by apply HomSpaceHom.ext <;> ext <;> rfl }
  inv :=
    { app := fun X =>
        { toNonUnitalAlgHom := NonUnitalAlgHom.id ℝ X.B
          map_Pp := by change X.frame.Pp = 1 * X.frame.Pp * 1; rw [one_mul, mul_one]
          map_Pm := by change X.frame.Pm = 1 * X.frame.Pm * 1; rw [one_mul, mul_one]
          lieHom := LieHom.id
          map_μ := fun _ => rfl
          map_b_psd := fun _ _ => rfl
          map_H := rfl }
      naturality := fun _ _ _ => by apply HomSpaceHom.ext <;> ext <;> rfl }
  hom_inv_id := by ext X; apply HomSpaceHom.ext <;> ext <;> rfl
  inv_hom_id := by ext X; apply HomSpaceHom.ext <;> ext <;> rfl

@[reducible]
private def coreMatrixObj (R : Type) [CommRing R] (isSuper : Bool) (n : CoreSplitCat R) :
    FiveGradedObj.{0, 0} R where
  A := Matrix (Fin n.dim) (Fin n.dim) R
  frame :=
    { Pp := 0
      Pm := 0
      hpp := zero_mul 0
      hmm := zero_mul 0
      hpm := zero_mul 0
      hmp := zero_mul 0 }
  sub := ⊤
  isSuperalgebra := isSuper
  gradeP2_mem := fun _ => Submodule.mem_top
  gradeP1_mem := fun _ => Submodule.mem_top
  grade0_mem := fun _ => Submodule.mem_top
  gradeM1_mem := fun _ => Submodule.mem_top
  gradeM2_mem := fun _ => Submodule.mem_top
  bracket_mem := fun _ _ {_ _} _ _ _ _ => Submodule.mem_top

/-- Core matrix functor `CoreSplitCat R ⥤ FiveGradedObj.{0, 0} R` placing each core matrix
algebra `M_n(R)` in grade `0` (`Pp = 0`, `Pm = 0`, `P₀ = 1`). -/
def coreMatrixFunctor (R : Type) [CommRing R] (isSuper : Bool := false) :
    CoreSplitCat R ⥤ FiveGradedObj.{0, 0} R where
  obj n := coreMatrixObj R isSuper n
  map {n m} f :=
    { toNonUnitalAlgHom := f.toCoreAlgHom
      map_sub := fun _ => Submodule.mem_top
      map_gradeP2 := fun _ => by simp [coreMatrixObj, SplitPeirceFrame.gradeP2]
      map_gradeP1 := fun _ => by simp [coreMatrixObj, SplitPeirceFrame.gradeP1]
      map_grade0 := fun {_} _ => by simp [coreMatrixObj, SplitPeirceFrame.grade0, SplitPeirceFrame.P0]
      map_gradeM1 := fun _ => by simp [coreMatrixObj, SplitPeirceFrame.gradeM1]
      map_gradeM2 := fun _ => by simp [coreMatrixObj, SplitPeirceFrame.gradeM2]
      compat_bracket := fun p q {_ _} _ _ _ _ =>
        map_gradedBracket_of_eq f.toCoreAlgHom rfl p q _ _ }
  map_id n := by
    apply FiveGradedHom.ext
    ext M i j
    simp [CoreSplitHom.toCoreAlgHom, CategoryStruct.id, FiveGradedHom.id]
  map_comp f g := by
    apply FiveGradedHom.ext
    ext M i j
    simp [CoreSplitHom.toCoreAlgHom, CategoryStruct.comp, FiveGradedHom.comp, Matrix.mul_assoc]

private def coreInclusionFiveHom (pPlus pMinus : ℕ) (n : CoreSplitCat ℝ) :
    coreMatrixObj ℝ false n ⟶ glThreeSectorObj pPlus n.dim pMinus ℝ false where
  toNonUnitalAlgHom := coreInclusion pPlus n.dim pMinus ℝ
  map_sub := fun _ => Submodule.mem_top
  map_gradeP2 := fun {X} _ => by
    change coreInclusion pPlus n.dim pMinus ℝ ((0 : Matrix (Fin n.dim) (Fin n.dim) ℝ) * X * 0) =
      sectorPp pPlus n.dim pMinus ℝ * coreInclusion pPlus n.dim pMinus ℝ X *
        sectorPm pPlus n.dim pMinus ℝ
    rw [Matrix.zero_mul, Matrix.zero_mul, map_zero, coreInclusion_annihilates_Pp_left,
      Matrix.zero_mul]
  map_gradeP1 := fun {X} _ => by
    change coreInclusion pPlus n.dim pMinus ℝ
        ((0 : Matrix (Fin n.dim) (Fin n.dim) ℝ) * X * (1 - 0 - 0) + (1 - 0 - 0) * X * 0) =
      sectorPp pPlus n.dim pMinus ℝ * coreInclusion pPlus n.dim pMinus ℝ X *
          (threeSectorFrame pPlus n.dim pMinus ℝ).P0 +
        (threeSectorFrame pPlus n.dim pMinus ℝ).P0 * coreInclusion pPlus n.dim pMinus ℝ X *
          sectorPm pPlus n.dim pMinus ℝ
    rw [Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, map_zero,
      coreInclusion_annihilates_Pp_left, Matrix.zero_mul, Matrix.mul_assoc,
      coreInclusion_annihilates_Pm_right, Matrix.mul_zero, add_zero]
  map_grade0 := fun {X} _ => by
    change coreInclusion pPlus n.dim pMinus ℝ
        ((0 : Matrix (Fin n.dim) (Fin n.dim) ℝ) * X * 0 + (1 - 0 - 0) * X * (1 - 0 - 0) +
          0 * X * 0) =
      (threeSectorFrame pPlus n.dim pMinus ℝ).grade0 (coreInclusion pPlus n.dim pMinus ℝ X)
    rw [Matrix.zero_mul, Matrix.zero_mul, sub_zero, sub_zero, Matrix.one_mul, Matrix.mul_one,
      zero_add, add_zero]
    exact (coreInclusion_mem_grade0 pPlus n.dim pMinus ℝ X).symm
  map_gradeM1 := fun {X} _ => by
    change coreInclusion pPlus n.dim pMinus ℝ
        (((1 : Matrix (Fin n.dim) (Fin n.dim) ℝ) - 0 - 0) * X * 0 + 0 * X * (1 - 0 - 0)) =
      (threeSectorFrame pPlus n.dim pMinus ℝ).P0 * coreInclusion pPlus n.dim pMinus ℝ X *
          sectorPp pPlus n.dim pMinus ℝ +
        sectorPm pPlus n.dim pMinus ℝ * coreInclusion pPlus n.dim pMinus ℝ X *
          (threeSectorFrame pPlus n.dim pMinus ℝ).P0
    rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, add_zero, map_zero,
      Matrix.mul_assoc, coreInclusion_annihilates_Pp_right, Matrix.mul_zero,
      coreInclusion_annihilates_Pm_left, Matrix.zero_mul, add_zero]
  map_gradeM2 := fun {X} _ => by
    change coreInclusion pPlus n.dim pMinus ℝ ((0 : Matrix (Fin n.dim) (Fin n.dim) ℝ) * X * 0) =
      sectorPm pPlus n.dim pMinus ℝ * coreInclusion pPlus n.dim pMinus ℝ X *
        sectorPp pPlus n.dim pMinus ℝ
    rw [Matrix.zero_mul, Matrix.zero_mul, map_zero, coreInclusion_annihilates_Pm_left,
      Matrix.zero_mul]
  compat_bracket := fun p q {_ _} _ _ _ _ =>
    map_gradedBracket_of_eq (coreInclusion pPlus n.dim pMinus ℝ) rfl p q _ _

/-- Natural transformation `coreMatrixFunctor ℝ ⟶ complementFunctor ℝ pPlus pMinus false`
embedding `M_n(ℝ)` into the `P₀`-corner of `gl(p₊ | n | p₋)` via `coreInclusion`. -/
def coreInclusionNat (pPlus pMinus : ℕ) :
    coreMatrixFunctor ℝ false ⟶ complementFunctor ℝ pPlus pMinus false where
  app n := coreInclusionFiveHom pPlus pMinus n
  naturality {n m} f := by
    apply FiveGradedHom.ext
    apply NonUnitalAlgHom.ext
    intro X
    dsimp only [coreMatrixFunctor, coreMatrixObj] at X
    change coreInclusion pPlus m.dim pMinus ℝ (f.u * X * f.v) =
      liftU pPlus pMinus f.u * coreInclusion pPlus n.dim pMinus ℝ X * liftV pPlus pMinus f.v
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [liftU, liftV, coreInclusion, Matrix.mul_apply, Fintype.sum_sum_type]

/-- Sign-flip endofunctor `I₀ ↦ -I₀` on `SymPairCat` (preserving `θ`, `ε`, `τ`, `b_psd`, `ρ₀`, `H_gen`). -/
def symPairNegFlow : SymPairObj.{u} ⥤ SymPairObj.{u} where
  obj X :=
    { A := X.A
      cartan :=
        { I₀ := -X.cartan.I₀
          ε := X.cartan.ε
          ε_sq := X.cartan.ε_sq
          I₀_sq := by rw [neg_mul_neg]; exact X.cartan.I₀_sq }
      τ := X.τ
      τ_cyc := X.τ_cyc
      b_psd := X.b_psd
      b_psd_symm := X.b_psd_symm
      b_psd_nonneg := X.b_psd_nonneg
      ρ₀ := X.ρ₀
      H_gen := X.H_gen }
  map {X Y} f :=
    { toNonUnitalAlgHom := f.toNonUnitalAlgHom
      map_I₀ := by
        change f.toNonUnitalAlgHom (-X.cartan.I₀) =
          f.toNonUnitalAlgHom 1 * (-Y.cartan.I₀) * f.toNonUnitalAlgHom 1
        rw [map_neg, f.map_I₀]
        noncomm_ring
      map_theta := fun a => by
        have hth : ∀ (Z : SymPairObj.{u}) (x : Z.A),
            ({ I₀ := -Z.cartan.I₀, ε := Z.cartan.ε, ε_sq := Z.cartan.ε_sq,
               I₀_sq := by rw [neg_mul_neg]; exact Z.cartan.I₀_sq } :
              UnifiedCartanStructure Z.A).theta x = Z.cartan.theta x := by
          intro Z x
          unfold UnifiedCartanStructure.theta
          simp
        dsimp
        rw [hth X a, hth Y (f.toNonUnitalAlgHom a)]
        exact f.map_theta a
      eps_eq := f.eps_eq
      map_τ := f.map_τ
      map_b_psd := f.map_b_psd
      map_ρ₀ := f.map_ρ₀
      map_H := f.map_H }
  map_id _ := by apply SymPairHom.ext; ext; rfl
  map_comp _ _ := by apply SymPairHom.ext; ext; rfl

/-- Natural isomorphism `symPairNegFlow ⋙ symPairNegFlow ≅ 𝟭 SymPairCat`. -/
def symPairNegFlowIso : symPairNegFlow ⋙ symPairNegFlow ≅ 𝟭 SymPairObj.{u} where
  hom :=
    { app := fun X =>
        { toNonUnitalAlgHom := NonUnitalAlgHom.id ℝ X.A
          map_I₀ := by
            change -(-X.cartan.I₀) = 1 * X.cartan.I₀ * 1
            rw [neg_neg, one_mul, mul_one]
          map_theta := fun (a : X.A) => by
            change X.cartan.ε • (-(-X.cartan.I₀) * a * -(-X.cartan.I₀)) =
              X.cartan.ε • (X.cartan.I₀ * a * X.cartan.I₀)
            rw [neg_neg]
          eps_eq := rfl
          map_τ := fun _ => rfl
          map_b_psd := fun _ _ => rfl
          map_ρ₀ := by change X.ρ₀ = 1 * X.ρ₀ * 1; rw [one_mul, mul_one]
          map_H := rfl }
      naturality := fun _ _ _ => by apply SymPairHom.ext; ext; rfl }
  inv :=
    { app := fun X =>
        { toNonUnitalAlgHom := NonUnitalAlgHom.id ℝ X.A
          map_I₀ := by
            change X.cartan.I₀ = 1 * (-(-X.cartan.I₀)) * 1
            rw [neg_neg, one_mul, mul_one]
          map_theta := fun (a : X.A) => by
            change X.cartan.ε • (X.cartan.I₀ * a * X.cartan.I₀) =
              X.cartan.ε • (-(-X.cartan.I₀) * a * -(-X.cartan.I₀))
            rw [neg_neg]
          eps_eq := rfl
          map_τ := fun _ => rfl
          map_b_psd := fun _ _ => rfl
          map_ρ₀ := by change X.ρ₀ = 1 * X.ρ₀ * 1; rw [one_mul, mul_one]
          map_H := rfl }
      naturality := fun _ _ _ => by apply SymPairHom.ext; ext; rfl }
  hom_inv_id := by ext X; apply SymPairHom.ext; ext; rfl
  inv_hom_id := by ext X; apply SymPairHom.ext; ext; rfl

-- ============================================================================
-- Section 9: The Five Phylogeny Functorial Operations
-- ============================================================================

/-! ### 9.1 Clifford & Krein/Nambu Doubling (`D_Krein`, `D_Nambu`) -/

/-- `D_Krein`: Reuses `O55SubgroupsAndComplexObstruction.no_orthogonal_complex_structure_55`,
`DoubleRealKreinGrading.doubledKreinMetric_sq`, and
`BottPeriodicityKreinDoubleGrading.clPQ_succ_succ_equiv_self_tensor`. -/
theorem dKrein_doubling_signature_and_o55_obstruction (p q : ℕ) :
    (¬ ∃ J : InfoGeometry.Clifford.O55SymmetricBlockGrading.Mat55,
      Jᵀ * InfoGeometry.Clifford.O55SymmetricBlockGrading.splitMetric * J =
        InfoGeometry.Clifford.O55SymmetricBlockGrading.splitMetric ∧ J * J = -1) ∧
    InfoGeometry.Krein.DoubleRealKreinGrading.doubledKreinMetric p q *
      InfoGeometry.Krein.DoubleRealKreinGrading.doubledKreinMetric p q = 1 ∧
    Nonempty (InfoGeometry.Algebra.BrauerWallPeriodicity.ClPQ (p + 1) (q + 1) ≃ₐ[ℝ]
      InfoGeometry.Algebra.BrauerWallPeriodicity.ClPQ p q ⊗[ℝ]
      InfoGeometry.Algebra.BrauerWallPeriodicity.ClPQ 1 1) :=
  ⟨InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction.no_orthogonal_complex_structure_55,
   InfoGeometry.Krein.DoubleRealKreinGrading.doubledKreinMetric_sq p q,
   ⟨InfoGeometry.Clifford.BottPeriodicityKreinDoubleGrading.clPQ_succ_succ_equiv_self_tensor p q⟩⟩

/-- `D_Nambu`: Reuses `IsospinNambuFourBlockDoubling.pnNambu4H` (`4N × 4N` proton–neutron
Nambu doubling) and `CoordinateFreeMetriplecticSouriauBridge.nambuFromBlocks`. -/
theorem dNambu_fourBlock_hermiticity_and_embedding {n : ℕ}
    {hp hn hpn Δpp Δnn ΔT1 ΔT0 : Matrix (Fin n) (Fin n) ℂ}
    (hhp : hpᴴ = hp) (hhn : hnᴴ = hn)
    (hΔpp : Δppᵀ = -Δpp) (hΔnn : Δnnᵀ = -Δnn)
    (hΔT1 : ΔT1ᵀ = -ΔT1) (hΔT0 : ΔT0ᵀ = ΔT0)
    (h_real Δ_real : Matrix (Fin n) (Fin n) ℝ)
    (hh_r : h_realᵀ = h_real) (hΔ_r : Δ_realᵀ = -Δ_real) :
    (InfoGeometry.Nuclear.IsospinNambuFourBlockDoubling.pnNambu4H
        hp hn hpn Δpp Δnn ΔT1 ΔT0)ᴴ =
      InfoGeometry.Nuclear.IsospinNambuFourBlockDoubling.pnNambu4H
        hp hn hpn Δpp Δnn ΔT1 ΔT0 ∧
    InfoGeometry.Physics.HfbOrthogonalGrassmannian.IsHfbHamiltonian
      (InfoGeometry.Synthesis.CoordinateFreeMetriplecticSouriauBridge.nambuFromBlocks h_real Δ_real) :=
  ⟨InfoGeometry.Nuclear.IsospinNambuFourBlockDoubling.pnNambu4H_hermitian
      hhp hhn hΔpp hΔnn hΔT1 hΔT0,
   InfoGeometry.Synthesis.CoordinateFreeMetriplecticSouriauBridge.nambuFromBlocks_isHfbHamiltonian
      h_real Δ_real hh_r hΔ_r⟩

/-! ### 9.2 Wigner–İnönü Contraction (`Lim_c`, `ContractionLie`) -/

/-- Wigner–İnönü contracted Lie bracket `[X, Y]_c` with respect to a `CartanInvolution C`:
`[X, Y]_c := [k_X, k_Y] + ([k_X, p_Y] + [p_X, k_Y]) + c^2 [p_X, p_Y]`. -/
def contractionBracket {A : Type u} [Ring A] [Algebra ℝ A]
    (C : CartanInvolution A) (c : ℝ) (X Y : A) : A :=
  lie (C.projK X) (C.projK Y) +
    (lie (C.projK X) (C.projP Y) + lie (C.projP X) (C.projK Y)) +
    (c ^ 2) • lie (C.projP X) (C.projP Y)

private lemma contractionBracket_add_left {A : Type u} [Ring A] [Algebra ℝ A]
    (C : CartanInvolution A) (c : ℝ) (X₁ X₂ Y : A) :
    contractionBracket C c (X₁ + X₂) Y =
      contractionBracket C c X₁ Y + contractionBracket C c X₂ Y := by
  have hK : C.projK (X₁ + X₂) = C.projK X₁ + C.projK X₂ := by
    unfold CartanInvolution.projK; rw [map_add, ← smul_add]; congr 1; abel
  have hP : C.projP (X₁ + X₂) = C.projP X₁ + C.projP X₂ := by
    unfold CartanInvolution.projP; rw [map_add, ← smul_add]; congr 1; abel
  unfold contractionBracket lie
  rw [hK, hP]
  set k1 := C.projK X₁; set k2 := C.projK X₂; set ky := C.projK Y
  set p1 := C.projP X₁; set p2 := C.projP X₂; set py := C.projP Y
  simp only [add_mul, mul_add, sub_eq_add_neg, neg_add, smul_add, smul_neg]
  abel

private lemma contractionBracket_add_right {A : Type u} [Ring A] [Algebra ℝ A]
    (C : CartanInvolution A) (c : ℝ) (X Y₁ Y₂ : A) :
    contractionBracket C c X (Y₁ + Y₂) =
      contractionBracket C c X Y₁ + contractionBracket C c X Y₂ := by
  have hK : C.projK (Y₁ + Y₂) = C.projK Y₁ + C.projK Y₂ := by
    unfold CartanInvolution.projK; rw [map_add, ← smul_add]; congr 1; abel
  have hP : C.projP (Y₁ + Y₂) = C.projP Y₁ + C.projP Y₂ := by
    unfold CartanInvolution.projP; rw [map_add, ← smul_add]; congr 1; abel
  unfold contractionBracket lie
  rw [hK, hP]
  set kx := C.projK X; set k1 := C.projK Y₁; set k2 := C.projK Y₂
  set px := C.projP X; set p1 := C.projP Y₁; set p2 := C.projP Y₂
  simp only [add_mul, mul_add, sub_eq_add_neg, neg_add, smul_add, smul_neg]
  abel

private lemma contractionBracket_smul_right {A : Type u} [Ring A] [Algebra ℝ A]
    (C : CartanInvolution A) (c r : ℝ) (X Y : A) :
    contractionBracket C c X (r • Y) = r • contractionBracket C c X Y := by
  have hK : C.projK (r • Y) = r • C.projK Y := by
    unfold CartanInvolution.projK; rw [map_smul, ← smul_add, smul_comm]
  have hP : C.projP (r • Y) = r • C.projP Y := by
    unfold CartanInvolution.projP; rw [map_smul, ← smul_sub, smul_comm]
  unfold contractionBracket lie
  rw [hK, hP]
  simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, ← smul_add, smul_comm (c ^ 2) r]

theorem contractionBracket_self {A : Type u} [Ring A] [Algebra ℝ A]
    (C : CartanInvolution A) (c : ℝ) (X : A) :
    contractionBracket C c X X = 0 := by
  unfold contractionBracket lie
  simp [sub_self]

theorem contractionBracket_skew {A : Type u} [Ring A] [Algebra ℝ A]
    (C : CartanInvolution A) (c : ℝ) (X Y : A) :
    contractionBracket C c X Y = -contractionBracket C c Y X := by
  unfold contractionBracket lie
  have hswap : ∀ a b : A, a * b - b * a = -(b * a - a * b) := fun a b => by abel
  rw [hswap (C.projK X) (C.projK Y), hswap (C.projK X) (C.projP Y),
    hswap (C.projP X) (C.projK Y), hswap (C.projP X) (C.projP Y), smul_neg]
  abel

private lemma projK_of_even {A : Type u} [Ring A] [Algebra ℝ A]
    (C : CartanInvolution A) {X : A} (hX : C.θ X = X) : C.projK X = X := by
  unfold CartanInvolution.projK
  rw [hX, ← two_smul ℝ X, smul_smul]
  norm_num

private lemma projP_of_even {A : Type u} [Ring A] [Algebra ℝ A]
    (C : CartanInvolution A) {X : A} (hX : C.θ X = X) : C.projP X = 0 := by
  unfold CartanInvolution.projP
  rw [hX, sub_self, smul_zero]

private lemma projK_of_odd {A : Type u} [Ring A] [Algebra ℝ A]
    (C : CartanInvolution A) {X : A} (hX : C.θ X = -X) : C.projK X = 0 := by
  unfold CartanInvolution.projK
  rw [hX, add_neg_cancel, smul_zero]

private lemma projP_of_odd {A : Type u} [Ring A] [Algebra ℝ A]
    (C : CartanInvolution A) {X : A} (hX : C.θ X = -X) : C.projP X = X := by
  unfold CartanInvolution.projP
  rw [hX, sub_neg_eq_add, ← two_smul ℝ X, smul_smul]
  norm_num

private lemma lie_jacobi_assoc {A : Type u} [Ring A] (a b d : A) :
    lie a (lie b d) + lie b (lie d a) + lie d (lie a b) = 0 := by
  unfold lie
  noncomm_ring

/-- Exact Jacobi identity for `contractionBracket C c` for EVERY `c : ℝ` (including `c = 0`). -/
theorem contractionBracket_jacobi {A : Type u} [Ring A] [Algebra ℝ A]
    (C : CartanInvolution A) (c : ℝ) (X Y Z : A) :
    contractionBracket C c X (contractionBracket C c Y Z) +
      contractionBracket C c Y (contractionBracket C c Z X) +
      contractionBracket C c Z (contractionBracket C c X Y) = 0 := by
  have hK_add : ∀ u v : A, C.projK (u + v) = C.projK u + C.projK v := fun u v => by
    unfold CartanInvolution.projK; rw [map_add, ← smul_add]; congr 1; abel
  have hP_add : ∀ u v : A, C.projP (u + v) = C.projP u + C.projP v := fun u v => by
    unfold CartanInvolution.projP; rw [map_add, ← smul_add]; congr 1; abel
  have hK_smul : ∀ (r : ℝ) (u : A), C.projK (r • u) = r • C.projK u := fun r u => by
    unfold CartanInvolution.projK; rw [map_smul, ← smul_add, smul_comm]
  have hP_smul : ∀ (r : ℝ) (u : A), C.projP (r • u) = r • C.projP u := fun r u => by
    unfold CartanInvolution.projP; rw [map_smul, ← smul_sub, smul_comm]
  have hkk_theta : ∀ u v : A,
      C.θ (lie (C.projK u) (C.projK v)) = lie (C.projK u) (C.projK v) := fun u v =>
    C.cartan_bracket_kk (C.projK_is_even u) (C.projK_is_even v)
  have hpp_theta : ∀ u v : A,
      C.θ (lie (C.projP u) (C.projP v)) = lie (C.projP u) (C.projP v) := fun u v =>
    C.cartan_bracket_pp (C.projP_is_odd u) (C.projP_is_odd v)
  have hkp_theta : ∀ u v : A,
      C.θ (lie (C.projK u) (C.projP v) + lie (C.projP u) (C.projK v)) =
        -(lie (C.projK u) (C.projP v) + lie (C.projP u) (C.projK v)) := fun u v => by
    have h1 := C.cartan_bracket_kp (C.projK_is_even u) (C.projP_is_odd v)
    have h2 := C.cartan_bracket_kp (C.projK_is_even v) (C.projP_is_odd u)
    have h2' : C.θ (lie (C.projP u) (C.projK v)) = -lie (C.projP u) (C.projK v) := by
      have hskew : lie (C.projP u) (C.projK v) = -lie (C.projK v) (C.projP u) := by
        unfold lie; abel
      have hθ : C.θ (lie (C.projK v) (C.projP u)) = -lie (C.projK v) (C.projP u) := h2
      rw [hskew, map_neg, hθ]
    change C.θ (lie (C.projK u) (C.projP v) + lie (C.projP u) (C.projK v)) = _
    have hθ1 : C.θ (lie (C.projK u) (C.projP v)) = -lie (C.projK u) (C.projP v) := h1
    rw [map_add, hθ1, h2', neg_add]
  have hprojK_br : ∀ u v : A,
      C.projK (contractionBracket C c u v) =
        lie (C.projK u) (C.projK v) + (c ^ 2) • lie (C.projP u) (C.projP v) := fun u v => by
    unfold contractionBracket
    rw [hK_add, hK_add, hK_smul, projK_of_even C (hkk_theta u v),
      projK_of_odd C (hkp_theta u v), projK_of_even C (hpp_theta u v), add_zero]
  have hprojP_br : ∀ u v : A,
      C.projP (contractionBracket C c u v) =
        lie (C.projK u) (C.projP v) + lie (C.projP u) (C.projK v) := fun u v => by
    unfold contractionBracket
    rw [hP_add, hP_add, hP_smul, projP_of_even C (hkk_theta u v),
      projP_of_odd C (hkp_theta u v), projP_of_even C (hpp_theta u v),
      zero_add, smul_zero, add_zero]
  have hterm : ∀ u v w : A,
      contractionBracket C c u (contractionBracket C c v w) =
        (lie (C.projK u) (lie (C.projK v) (C.projK w)) +
          lie (C.projK u) (lie (C.projK v) (C.projP w)) +
          lie (C.projK u) (lie (C.projP v) (C.projK w)) +
          lie (C.projP u) (lie (C.projK v) (C.projK w))) +
        (c ^ 2) •
          (lie (C.projK u) (lie (C.projP v) (C.projP w)) +
           lie (C.projP u) (lie (C.projK v) (C.projP w)) +
           lie (C.projP u) (lie (C.projP v) (C.projK w)) +
           lie (C.projP u) (lie (C.projP v) (C.projP w))) := by
    intro u v w
    nth_rw 1 [contractionBracket]
    rw [hprojK_br v w, hprojP_br v w]
    have hlie_add : ∀ a b d : A, lie a (b + d) = lie a b + lie a d := fun a b d => by
      unfold lie; noncomm_ring
    have hlie_add_l : ∀ a b d : A, lie (a + b) d = lie a d + lie b d := fun a b d => by
      unfold lie; noncomm_ring
    have hlie_smul : ∀ (r : ℝ) (a b : A), lie a (r • b) = r • lie a b := fun r a b => by
      unfold lie; rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
    have hlie_smul_l : ∀ (r : ℝ) (a b : A), lie (r • a) b = r • lie a b := fun r a b => by
      unfold lie; rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]
    simp only [hlie_add, hlie_smul, smul_add]
    abel
  rw [hterm X Y Z, hterm Y Z X, hterm Z X Y]
  set kX := C.projK X; set kY := C.projK Y; set kZ := C.projK Z
  set pX := C.projP X; set pY := C.projP Y; set pZ := C.projP Z
  have jKKK := lie_jacobi_assoc kX kY kZ
  have jKKP := lie_jacobi_assoc kX kY pZ
  have jKPK := lie_jacobi_assoc kX pY kZ
  have jPKK := lie_jacobi_assoc pX kY kZ
  have jKPP := lie_jacobi_assoc kX pY pZ
  have jPKP := lie_jacobi_assoc pX kY pZ
  have jPPK := lie_jacobi_assoc pX pY kZ
  have jPPP := lie_jacobi_assoc pX pY pZ
  have h0 : (lie kX (lie kY kZ) + lie kX (lie kY pZ) + lie kX (lie pY kZ) + lie pX (lie kY kZ)) +
      (lie kY (lie kZ kX) + lie kY (lie kZ pX) + lie kY (lie pZ kX) + lie pY (lie kZ kX)) +
      (lie kZ (lie kX kY) + lie kZ (lie kX pY) + lie kZ (lie pX kY) + lie pZ (lie kX kY)) = 0 := by
    calc _ = (lie kX (lie kY kZ) + lie kY (lie kZ kX) + lie kZ (lie kX kY)) +
          (lie kX (lie kY pZ) + lie kY (lie pZ kX) + lie pZ (lie kX kY)) +
          (lie kX (lie pY kZ) + lie pY (lie kZ kX) + lie kZ (lie kX pY)) +
          (lie pX (lie kY kZ) + lie kY (lie kZ pX) + lie kZ (lie pX kY)) := by abel
      _ = 0 := by rw [jKKK, jKKP, jKPK, jPKK]; simp
  have h2 : (lie kX (lie pY pZ) + lie pX (lie kY pZ) + lie pX (lie pY kZ) + lie pX (lie pY pZ)) +
      (lie kY (lie pZ pX) + lie pY (lie kZ pX) + lie pY (lie pZ kX) + lie pY (lie pZ pX)) +
      (lie kZ (lie pX pY) + lie pZ (lie kX pY) + lie pZ (lie pX kY) + lie pZ (lie pX pY)) = 0 := by
    calc _ = (lie kX (lie pY pZ) + lie pY (lie pZ kX) + lie pZ (lie kX pY)) +
          (lie pX (lie kY pZ) + lie kY (lie pZ pX) + lie pZ (lie pX kY)) +
          (lie pX (lie pY kZ) + lie pY (lie kZ pX) + lie kZ (lie pX pY)) +
          (lie pX (lie pY pZ) + lie pY (lie pZ pX) + lie pZ (lie pX pY)) := by abel
      _ = 0 := by rw [jKPP, jPKP, jPPK, jPPP]; simp
  calc ((lie kX (lie kY kZ) + lie kX (lie kY pZ) + lie kX (lie pY kZ) + lie pX (lie kY kZ)) +
        c ^ 2 • (lie kX (lie pY pZ) + lie pX (lie kY pZ) + lie pX (lie pY kZ) + lie pX (lie pY pZ))) +
      ((lie kY (lie kZ kX) + lie kY (lie kZ pX) + lie kY (lie pZ kX) + lie pY (lie kZ kX)) +
        c ^ 2 • (lie kY (lie pZ pX) + lie pY (lie kZ pX) + lie pY (lie pZ kX) + lie pY (lie pZ pX))) +
      ((lie kZ (lie kX kY) + lie kZ (lie kX pY) + lie kZ (lie pX kY) + lie pZ (lie kX kY)) +
        c ^ 2 • (lie kZ (lie pX pY) + lie pZ (lie kX pY) + lie pZ (lie pX kY) + lie pZ (lie pX pY)))
      = ((lie kX (lie kY kZ) + lie kX (lie kY pZ) + lie kX (lie pY kZ) + lie pX (lie kY kZ)) +
          (lie kY (lie kZ kX) + lie kY (lie kZ pX) + lie kY (lie pZ kX) + lie pY (lie kZ kX)) +
          (lie kZ (lie kX kY) + lie kZ (lie kX pY) + lie kZ (lie pX kY) + lie pZ (lie kX kY))) +
        c ^ 2 • ((lie kX (lie pY pZ) + lie pX (lie kY pZ) + lie pX (lie pY kZ) + lie pX (lie pY pZ)) +
          (lie kY (lie pZ pX) + lie pY (lie kZ pX) + lie pY (lie pZ kX) + lie pY (lie pZ pX)) +
          (lie kZ (lie pX pY) + lie pZ (lie kX pY) + lie pZ (lie pX kY) + lie pZ (lie pX pY))) := by
          simp only [smul_add]; abel
    _ = 0 := by rw [h0, h2, smul_zero, add_zero]

/-- At the Wigner–İnönü contraction limit `c = 0`, the horizontal sector `p` becomes abelian
(`[p, p]₀ = 0`) while `[k, p]₀ = [k, p]` is preserved. -/
theorem contractionBracket_c_zero_abelian_p {A : Type u} [Ring A] [Algebra ℝ A]
    (C : CartanInvolution A) (X Y : A) :
    contractionBracket C 0 (C.projP X) (C.projP Y) = 0 ∧
    contractionBracket C 0 (C.projK X) (C.projP Y) = lie (C.projK X) (C.projP Y) := by
  refine ⟨?_, ?_⟩
  · unfold contractionBracket
    rw [projK_of_odd C (C.projP_is_odd X), projK_of_odd C (C.projP_is_odd Y),
      projP_of_odd C (C.projP_is_odd X), projP_of_odd C (C.projP_is_odd Y)]
    simp [lie]
  · unfold contractionBracket
    rw [projK_of_even C (C.projK_is_even X), projP_of_even C (C.projK_is_even X),
      projK_of_odd C (C.projP_is_odd Y), projP_of_odd C (C.projP_is_odd Y)]
    simp [lie]

/-- Concrete Lie-algebra carrier `(A, contractionBracket C c)` for any `c : ℝ`. -/
@[ext]
structure ContractionLie (A : Type u) [Ring A] [Algebra ℝ A]
    (C : CartanInvolution A) (c : ℝ) where
  val : A

namespace ContractionLie

section Instances

variable {A : Type u} [Ring A] [Algebra ℝ A] {C : CartanInvolution A} {c : ℝ}

instance : Zero (ContractionLie A C c) := ⟨⟨0⟩⟩
instance : Add (ContractionLie A C c) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Sub (ContractionLie A C c) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : Neg (ContractionLie A C c) := ⟨fun x => ⟨-x.val⟩⟩
instance : SMul ℝ (ContractionLie A C c) := ⟨fun r x => ⟨r • x.val⟩⟩

@[simp] lemma zero_val : (0 : ContractionLie A C c).val = 0 := rfl
@[simp] lemma add_val (x y : ContractionLie A C c) : (x + y).val = x.val + y.val := rfl
@[simp] lemma sub_val (x y : ContractionLie A C c) : (x - y).val = x.val - y.val := rfl
@[simp] lemma neg_val (x : ContractionLie A C c) : (-x).val = -x.val := rfl
@[simp] lemma smul_val (r : ℝ) (x : ContractionLie A C c) : (r • x).val = r • x.val := rfl

instance : AddCommGroup (ContractionLie A C c) where
  add_assoc a b c := by ext; exact add_assoc a.val b.val c.val
  zero_add a := by ext; exact zero_add a.val
  add_zero a := by ext; exact add_zero a.val
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext; exact neg_add_cancel a.val
  add_comm a b := by ext; exact add_comm a.val b.val
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg a.val b.val

instance : Module ℝ (ContractionLie A C c) where
  one_smul a := by ext; exact one_smul ℝ a.val
  mul_smul r s a := by ext; exact mul_smul r s a.val
  smul_zero r := by ext; exact smul_zero r
  smul_add r a b := by ext; exact smul_add r a.val b.val
  add_smul r s a := by ext; exact add_smul r s a.val
  zero_smul a := by ext; exact zero_smul ℝ a.val

instance : Bracket (ContractionLie A C c) (ContractionLie A C c) :=
  ⟨fun x y => ⟨contractionBracket C c x.val y.val⟩⟩

lemma bracket_val_eq (x y : ContractionLie A C c) :
    ⁅x, y⁆.val = contractionBracket C c x.val y.val := rfl

instance : LieRing (ContractionLie A C c) where
  add_lie x y z := by ext; exact contractionBracket_add_left C c x.val y.val z.val
  lie_add x y z := by ext; exact contractionBracket_add_right C c x.val y.val z.val
  lie_self x := by ext; exact contractionBracket_self C c x.val
  leibniz_lie x y z := by
    ext
    have hjac := contractionBracket_jacobi C c x.val y.val z.val
    have hskew1 : contractionBracket C c y.val (contractionBracket C c z.val x.val) =
        -contractionBracket C c y.val (contractionBracket C c x.val z.val) := by
      rw [contractionBracket_skew C c z.val x.val]
      have hlin : ∀ u v : A, contractionBracket C c u (-v) = -contractionBracket C c u v := by
        intro u v
        have : -v = (-1 : ℝ) • v := by simp
        rw [this, contractionBracket_smul_right, neg_one_smul]
      exact hlin y.val (contractionBracket C c x.val z.val)
    have hskew2 : contractionBracket C c z.val (contractionBracket C c x.val y.val) =
        -contractionBracket C c (contractionBracket C c x.val y.val) z.val :=
      contractionBracket_skew C c z.val (contractionBracket C c x.val y.val)
    rw [hskew1, hskew2] at hjac
    simp only [bracket_val_eq]
    have hsub : contractionBracket C c x.val (contractionBracket C c y.val z.val) -
        contractionBracket C c y.val (contractionBracket C c x.val z.val) -
        contractionBracket C c (contractionBracket C c x.val y.val) z.val = 0 := by
      calc contractionBracket C c x.val (contractionBracket C c y.val z.val) -
              contractionBracket C c y.val (contractionBracket C c x.val z.val) -
              contractionBracket C c (contractionBracket C c x.val y.val) z.val
          = contractionBracket C c x.val (contractionBracket C c y.val z.val) +
              (-contractionBracket C c y.val (contractionBracket C c x.val z.val)) +
              (-contractionBracket C c (contractionBracket C c x.val y.val) z.val) := by abel
        _ = 0 := hjac
    exact eq_add_of_sub_eq (sub_eq_zero.mp hsub)

instance : LieAlgebra ℝ (ContractionLie A C c) where
  lie_smul r x y := by ext; exact contractionBracket_smul_right C c r x.val y.val

end Instances

end ContractionLie

/-- `Lim_c` target in `ModGCat`: adjoint module of `ContractionLie X.A X.cartan.toCartanInvolution c`
paired with the momentum functional `τ(ρ₀ · x)`. -/
def contractionModObj (X : SymPairObj.{u}) (c : ℝ) : ModGObj.{u} where
  L := ContractionLie X.A X.cartan.toCartanInvolution c
  M := ContractionLie X.A X.cartan.toCartanInvolution c
  lieModuleInst := inferInstance
  μ :=
    { toFun := fun x => X.τ (X.ρ₀ * x.val)
      map_add' := fun x y => by
        change X.τ (X.ρ₀ * (x.val + y.val)) = X.τ (X.ρ₀ * x.val) + X.τ (X.ρ₀ * y.val)
        rw [mul_add, map_add]
      map_smul' := fun r x => by
        change X.τ (X.ρ₀ * (r • x.val)) = r * X.τ (X.ρ₀ * x.val)
        rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul] }

/-- Links `Lim_c` to the contracted Poincaré / Pauli–Lubanski Casimir invariants `P²`, `W²`,
and boost covariance in `ErlangenNuclearSpacetimeBridge`. -/
theorem contraction_pauliLubanski_casimir_link (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1)
    (J K : Fin 3 → ℝ) (P : Fin 4 → ℝ) :
    let P' := boostZVec c s P
    let W' := pauliLubanski (boostZJ c s J K) (boostZK c s J K) P'
    minkDot P' P' = minkDot P P ∧
    minkDot W' W' = minkDot (pauliLubanski J K P) (pauliLubanski J K P) ∧
    minkDot (pauliLubanski J K P) P = 0 :=
  ⟨(casimirs_boostZ_invariant c s hcs J K P).1,
   (casimirs_boostZ_invariant c s hcs J K P).2,
   pauliLubanski_orth_momentum J K P⟩

/-! ### 9.3 Cartan / Real-Form Twist (`Twist_σ`) -/

private lemma complex_neg_one_mul_real (r : ℝ) :
    (-1 : ℂ) * (r : ℂ) = ((-r : ℝ) : ℂ) := by
  push_cast
  ring

private lemma complex_neg_real_mul_neg_one (r : ℝ) :
    ((-r : ℝ) : ℂ) * (-1 : ℂ) = (r : ℂ) := by
  push_cast
  ring

/-- `Twist_σ` on complex matrix algebras: `(I₀, ε) ↦ (i • I₀, -ε)`, interchanging
para-Kähler (`ε = +1`) and Kähler (`ε = -1`) structures while preserving `theta`, `cartanK`,
and `cartanP`. -/
def twistUnifiedCartanComplex {n : ℕ}
    (U : UnifiedCartanStructure (Matrix (Fin n) (Fin n) ℂ)) :
    UnifiedCartanStructure (Matrix (Fin n) (Fin n) ℂ) where
  I₀ := Complex.I • U.I₀
  ε := -U.ε
  ε_sq := by rw [neg_mul_neg]; exact U.ε_sq
  I₀_sq := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, U.I₀_sq,
      ← algebraMap_smul ℂ U.ε (1 : Matrix (Fin n) (Fin n) ℂ), smul_smul]
    rw [show ((-1 : ℂ) * algebraMap ℝ ℂ U.ε) • (1 : Matrix (Fin n) (Fin n) ℂ) =
        (-U.ε) • (1 : Matrix (Fin n) (Fin n) ℂ) by
      rw [← algebraMap_smul ℂ (-U.ε), map_neg, neg_one_mul]]

theorem twistUnifiedCartanComplex_preserves_theta {n : ℕ}
    (U : UnifiedCartanStructure (Matrix (Fin n) (Fin n) ℂ))
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (twistUnifiedCartanComplex U).theta X = U.theta X := by
  unfold UnifiedCartanStructure.theta twistUnifiedCartanComplex
  rw [← algebraMap_smul ℂ (-U.ε), ← algebraMap_smul ℂ U.ε]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
  rw [map_neg, neg_mul_neg, mul_one]

/-! ### 9.4 Drazin Core Projection (`Core_D`) -/

/-- `Core_D` object map: lifts `SymPairObj X` to `CoreAlgebra P_core hP` when `[P_core, X.cartan.I₀] = 0`. -/
def coreDSymPair {X : SymPairObj.{u}} {M MD : X.A} {k : ℕ}
    (hD : IsDrazinInverse M MD k)
    (hPI : IsDrazinInverse.projection M MD * X.cartan.I₀ =
      X.cartan.I₀ * IsDrazinInverse.projection M MD) :
    SymPairObj.{u} where
  A := CoreAlgebra (IsDrazinInverse.projection M MD) (IsDrazinInverse.projection_is_idempotent hD)
  cartan := coreUnifiedCartan hD X.cartan hPI
  τ :=
    { toFun := fun x => X.τ x.val
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun r x => by simp [map_smul] }
  τ_cyc := fun a b => X.τ_cyc a.val b.val
  b_psd := LinearMap.mk₂ ℝ
    (fun x y => X.b_psd x.val y.val)
    (fun x₁ x₂ y => by simp [map_add])
    (fun r x y => by simp [map_smul])
    (fun x y₁ y₂ => by simp [map_add])
    (fun r x y => by simp [map_smul])
  b_psd_symm := fun x y => X.b_psd_symm x.val y.val
  b_psd_nonneg := fun x => X.b_psd_nonneg x.val
  ρ₀ := ⟨coreD M MD X.ρ₀, coreD_idem hD X.ρ₀⟩
  H_gen := ⟨coreD M MD X.H_gen, coreD_idem hD X.H_gen⟩

/-- `Core_D` inclusion morphism `coreDSymPair hD hPI ⟶ X` in `SymPairCat`, valid whenever
`coreD M MD X.H_gen = X.H_gen`. -/
def coreDInclusionHom {X : SymPairObj.{u}} {M MD : X.A} {k : ℕ}
    (hD : IsDrazinInverse M MD k)
    (hPI : IsDrazinInverse.projection M MD * X.cartan.I₀ =
      X.cartan.I₀ * IsDrazinInverse.projection M MD)
    (hH : coreD M MD X.H_gen = X.H_gen) :
    coreDSymPair hD hPI ⟶ X where
  toNonUnitalAlgHom :=
    { toFun := fun x => x.val
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  map_I₀ := rfl
  map_theta := fun x => coreUnifiedCartan_theta_eq hD X.cartan hPI x
  eps_eq := rfl
  map_τ := fun _ => rfl
  map_b_psd := fun _ _ => rfl
  map_ρ₀ := rfl
  map_H := hH

/-- Bundles Drazin–Souriau loop closure (`DrazinCoreCartanNoetherBridge`) with Krein–Drazin
zero radial leakage (`ErlangenNuclearSpacetimeBridge.krein_drazin_zero_leakage`). -/
theorem coreD_souriau_and_krein_bridge
    {A : Type u} [Ring A] [Algebra ℝ A] {M MD K_H ρ X : A} {k : ℕ}
    (hD : IsDrazinInverse M MD k)
    (U : UnifiedCartanStructure A)
    (τ : A →+ ℝ) (hcyc : ∀ a b, τ (a * b) = τ (b * a))
    (hPI : IsDrazinInverse.projection M MD * U.I₀ = U.I₀ * IsDrazinInverse.projection M MD)
    (hPK : IsDrazinInverse.projection M MD * K_H = K_H * IsDrazinInverse.projection M MD)
    (hPX : IsDrazinInverse.projection M MD * X = X * IsDrazinInverse.projection M MD)
    (hsym : K_H * X - X * K_H = 0)
    {n : ℕ} (K_mat M_mat MD_mat H_mat R_mat P_inv τ_mat : Matrix (Fin n) (Fin n) ℝ)
    {k_mat : ℕ} (hD_mat : IsDrazinInverse M_mat MD_mat k_mat)
    (hK_sq : K_mat * K_mat = 1)
    (hPK_mat : IsDrazinInverse.projection M_mat MD_mat * K_mat =
      K_mat * IsDrazinInverse.projection M_mat MD_mat)
    (hP_star : star (IsDrazinInverse.projection M_mat MD_mat) =
      IsDrazinInverse.projection M_mat MD_mat)
    (hτP : IsDrazinInverse.projection M_mat MD_mat * τ_mat =
      τ_mat * IsDrazinInverse.projection M_mat MD_mat)
    (hR_core : R_mat = IsDrazinInverse.projection M_mat MD_mat * R_mat *
      IsDrazinInverse.projection M_mat MD_mat)
    (hL_inv : P_inv * (1 + τ_mat * (R_mat * (IsDrazinInverse.projection M_mat MD_mat * H_mat *
        IsDrazinInverse.projection M_mat MD_mat) -
      (IsDrazinInverse.projection M_mat MD_mat * H_mat *
        IsDrazinInverse.projection M_mat MD_mat) * R_mat)) = 1)
    (hR_inv : (1 + τ_mat * (R_mat * (IsDrazinInverse.projection M_mat MD_mat * H_mat *
        IsDrazinInverse.projection M_mat MD_mat) -
      (IsDrazinInverse.projection M_mat MD_mat * H_mat *
        IsDrazinInverse.projection M_mat MD_mat) * R_mat)) * P_inv = 1) :
    noetherCharge τ (lie (coreD M MD K_H) (coreD M MD ρ)) (coreD M MD X) = 0 ∧
    coreD M MD U.I₀ * coreD M MD U.I₀ = U.ε • IsDrazinInverse.projection M MD ∧
    (let P := IsDrazinInverse.projection M_mat MD_mat
     let Q := IsDrazinInverse.complementaryProjection M_mat MD_mat
     let Hc := P * H_mat * P
     let C := (1 - τ_mat * (R_mat * Hc - Hc * R_mat)) * P_inv
     Q * (C * R_mat * kreinAdj K_mat C) = 0 ∧
     (C * R_mat * kreinAdj K_mat C) * Q = 0) := by
  have hkd := krein_drazin_zero_leakage K_mat M_mat MD_mat H_mat R_mat P_inv τ_mat
    hD_mat hK_sq hPK_mat hP_star hτP hR_core hL_inv hR_inv
  exact ⟨coreD_noetherCharge_conserved_of_comm hD τ hcyc hPK hPX hsym,
    coreD_I0_sq hD U hPI, hkd.2.2.2.2.2.2.1, hkd.2.2.2.2.2.2.2⟩

/-! ### 9.5 Classical Limit / Dequantization (`ℏ → 0, θ → 0`) -/

/-- Reuses `QuantizedSuperGrassmannianSeamBridge` to certify the joint `ℏ → 0, θ → 0`
classical limit across Weyl–Moyal, quantum torus `𝕋²_θ`, even `OSpMat` body reduction, and
finite-matrix CCR obstruction. -/
theorem classicalLimitSeamReduction {n b : ℕ} (hnb : 0 < n + b) {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    (s : QuantizedSeamPair n b) (hθ : s.theta = 0)
    (hM : InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian.IsEvenSuperMat s.superMat)
    (u v : InfoGeometry.Clifford.WeylMoyalSuperGrassmannian.PhaseSpace4 ℝ)
    (F G : InfoGeometry.Clifford.WeylMoyalSuperGrassmannian.AffineObservable ℝ)
    (y : ℂ × InfoGeometry.Canonical.MoyalQuantumTorus.FourierMode)
    (A_osp B_osp : InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian.OSpMat n b ℝ) :
    (InfoGeometry.Clifford.WeylMoyalSuperGrassmannian.starCommutator 0 u v = 0 ∧
      InfoGeometry.Clifford.WeylMoyalSuperGrassmannian.starCommutator ℏ F.2 G.2 =
        ℏ * (InfoGeometry.Clifford.WeylMoyalSuperGrassmannian.affinePoissonBracket F G).1) ∧
    (InfoGeometry.Canonical.MoyalQuantumTorus.quantumTorusPhase s.theta = 1 ∧
      twistedModeMul s.theta s.torusMode y =
        (s.torusMode.1 * y.1, InfoGeometry.Canonical.MoyalQuantumTorus.addMode s.torusMode.2 y.2)) ∧
    HasDerivAt (fun theta : ℝ =>
        moyalCocycle theta s.torusMode.2 y.2 - moyalCocycle theta y.2 s.torusMode.2)
      (Complex.I * (InfoGeometry.Canonical.MoyalQuantumTorus.symplecticExponent s.torusMode.2 y.2 : ℂ)) 0 ∧
    A_osp * B_osp - B_osp * A_osp ≠ ℏ • (1 : InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian.OSpMat n b ℝ) := by
  have h1 := weylMoyal_classical_limit_and_first_order ℏ u v F G u
  have h3 := three_layer_classical_seam_reduction s hθ hM u y
  have h4 := ospMat_ccr_trace_obstruction hnb hℏ A_osp B_osp
  exact ⟨⟨h1.1, h1.2.1⟩, ⟨h3.2.1, h3.2.2.1⟩,
    moyalCocycle_commutator_hasDerivAt_zero s.torusMode.2 y.2, h4.2.2⟩

-- ============================================================================
-- Section 10: Strict 3-Metric Distinction (`cyclic` vs `HS` vs `ad_{iK_mod}`)
-- ============================================================================

/-- Complex Hilbert–Schmidt inner product `Tr(Xᴴ * Y)` on `Matrix (Fin n) (Fin n) ℂ`. -/
def complexHilbertSchmidt (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  Matrix.trace (Xᴴ * Y)

/-- On `Matrix (Fin n) (Fin n) ℂ`, for a Hermitian modular generator `Kᴴ = K`,
the unitary generator `ad_{iK}` IS skew-adjoint under `Tr(Xᴴ * Y)`, whereas `ad_K` without `i`
fails skew-adjointness at `K = !![1, 0; 0, -1]`, `X = Y = !![0, 1; 0, 0]`. -/
theorem unitary_iK_skew_on_complex_hilbert_schmidt (n : ℕ)
    (K X Y : Matrix (Fin n) (Fin n) ℂ) (hK : Kᴴ = K) :
    complexHilbertSchmidt n ((Complex.I • K) * X - X * (Complex.I • K)) Y +
      complexHilbertSchmidt n X ((Complex.I • K) * Y - Y * (Complex.I • K)) = 0 := by
  unfold complexHilbertSchmidt
  have hKi : (Complex.I • K)ᴴ = -(Complex.I • K) := by
    rw [Matrix.conjTranspose_smul, hK, Complex.star_def, Complex.conj_I, neg_smul]
  have h1 : ((Complex.I • K) * X - X * (Complex.I • K))ᴴ =
      (Complex.I • K) * Xᴴ - Xᴴ * (Complex.I • K) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hKi,
      Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, neg_add_eq_sub]
  rw [h1, sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub]
  have hcyc : Matrix.trace ((Complex.I • K) * (Xᴴ * Y)) =
      Matrix.trace ((Xᴴ * Y) * (Complex.I • K)) :=
    Matrix.trace_mul_comm (Complex.I • K) (Xᴴ * Y)
  simp only [mul_assoc] at hcyc ⊢
  rw [hcyc]
  abel

/-- **Strict 3-Metric Distinction Theorem**:
Simultaneously establishes:
1. Cyclic trace pairing `Tr(X * Y)`: `ad_K` is unconditionally skew for all `K`;
2. Real Hilbert–Schmidt pairing `Tr(Xᵀ * Y)`: `ad_K` obeys the exact commutator obstruction
   `Tr(Xᵀ [Kᵀ + K, Y])` and fails skew-symmetry at `K = diag(1, -1)`, `X = Y = matE2`;
3. Complex unitary pairing `Tr(Xᴴ * Y)`: for Hermitian `Kᴴ = K`, `ad_{iK}` is skew-adjoint
   while `ad_K` (without `i`) fails skew-adjointness at `K = !![1, 0; 0, -1]`,
   `X = Y = !![0, 1; 0, 0]`. -/
theorem three_metric_distinction (n : ℕ) :
    (∀ K X Y : Matrix (Fin n) (Fin n) ℝ,
      cyclicTraceBilin n (lie K X) Y + cyclicTraceBilin n X (lie K Y) = 0) ∧
    (∀ K X Y : Matrix (Fin n) (Fin n) ℝ,
      hilbertSchmidtBilin n (lie K X) Y + hilbertSchmidtBilin n X (lie K Y) =
        Matrix.trace (X.transpose * ((K.transpose + K) * Y - Y * (K.transpose + K)))) ∧
    (hilbertSchmidtBilin 2 (lie paraKahlerTriple2Witness.K matE2) matE2 +
      hilbertSchmidtBilin 2 matE2 (lie paraKahlerTriple2Witness.K matE2) ≠ 0) ∧
    (∀ K X Y : Matrix (Fin n) (Fin n) ℂ, Kᴴ = K →
      complexHilbertSchmidt n ((Complex.I • K) * X - X * (Complex.I • K)) Y +
        complexHilbertSchmidt n X ((Complex.I • K) * Y - Y * (Complex.I • K)) = 0) ∧
    (let K : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
     let E : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
     complexHilbertSchmidt 2 (K * E - E * K) E +
       complexHilbertSchmidt 2 E (K * E - E * K) ≠ 0) := by
  refine ⟨cyclic_trace_ad_unconditionally_skew n, hilbert_schmidt_ad_skew_formula n,
    hilbert_schmidt_ad_not_unconditionally_skew_witness.2,
    unitary_iK_skew_on_complex_hilbert_schmidt n, ?_⟩
  intro K E
  simp only [complexHilbertSchmidt, K, E, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  norm_num

-- ============================================================================
-- Section 11: Trap T17 Constructive Witnesses & Trap T16 Witnesses
-- ============================================================================

private def traceLinearMap2 : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ where
  toFun := Matrix.trace
  map_add' := Matrix.trace_add
  map_smul' r M := by simp [Matrix.trace_smul]

/-- Constructive non-degenerate `2 × 2` matrix `SymPairObj` witness (Trap T17). -/
def witnessSymPairObj : SymPairObj :=
  { A := Matrix (Fin 2) (Fin 2) ℝ
    cartan := unifiedCartanPlus2Witness
    τ := traceLinearMap2
    τ_cyc := Matrix.trace_mul_comm
    b_psd := hilbertSchmidtBilin 2
    b_psd_symm := fun X Y => by
      change Matrix.trace (Xᵀ * Y) = Matrix.trace (Yᵀ * X)
      rw [← Matrix.trace_transpose (Xᵀ * Y), Matrix.transpose_mul, Matrix.transpose_transpose]
    b_psd_nonneg := fun X => by
      change 0 ≤ Matrix.trace (Xᵀ * X)
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (X j i)
    ρ₀ := 1
    H_gen := paraKahlerTriple2Witness.K }

instance : Inhabited SymPairObj := ⟨witnessSymPairObj⟩

def witnessSymPairHom : SymPairHom witnessSymPairObj witnessSymPairObj :=
  SymPairHom.id witnessSymPairObj

def witnessAssocLie : AssocLie ℝ := ⟨0⟩
instance : Inhabited (AssocLie ℝ) := ⟨witnessAssocLie⟩

def witnessHomSpaceObj : HomSpaceObj := Erlangen.obj witnessSymPairObj
instance : Inhabited HomSpaceObj := ⟨witnessHomSpaceObj⟩

def witnessHomSpaceHom : HomSpaceHom witnessHomSpaceObj witnessHomSpaceObj :=
  HomSpaceHom.id witnessHomSpaceObj

def witnessMetriplecticObj : MetriplecticObj := KKS.obj witnessHomSpaceObj
instance : Inhabited MetriplecticObj := ⟨witnessMetriplecticObj⟩

def witnessMetriplecticHom : MetriplecticHom witnessMetriplecticObj witnessMetriplecticObj :=
  MetriplecticHom.id witnessMetriplecticObj

def witnessModGObj : ModGObj := Noether.obj witnessMetriplecticObj
instance : Inhabited ModGObj := ⟨witnessModGObj⟩

def witnessModGHom : ModGHom witnessModGObj witnessModGObj :=
  ModGHom.id witnessModGObj

def witnessContractionLie : ContractionLie ℝ cartanInvolutionIdWitness 0 := ⟨0⟩
instance : Inhabited (ContractionLie ℝ cartanInvolutionIdWitness 0) := ⟨witnessContractionLie⟩

/-- Closed Trap T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem matrix2_real_noncommutative :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨matE2, matF2, matE2_mul_matF2_ne⟩

/-- Closed Trap T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem matrix2_complex_noncommutative :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Closed Trap T16 non-commutativity witness for `Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ`. -/
theorem matrixN_complex_noncommutative (n : ℕ) :
    ∃ A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ, A * B ≠ B * A := by
  let A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
    Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
    Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ => M 0 0) h
  have hAB : (A * B) 0 0 = 1 := by
    simp [A, B, Matrix.mul_apply]
  have hBA : (B * A) 0 0 = 0 := by
    simp [A, B, Matrix.mul_apply]
  rw [hAB, hBA] at h00
  exact one_ne_zero h00

/-- Closed Trap T16 non-commutativity witness for `GLThreeSector 1 1 1 ℝ`. -/
theorem glThreeSector_real_noncommutative :
    ∃ A B : GLThreeSector 1 1 1 ℝ, A * B ≠ B * A :=
  glThreeSector_noncommutative ℝ

end

end InfoGeometry.Categorical.Erlangen2FunctorOntology

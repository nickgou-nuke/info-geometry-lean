/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.CharacteristicSpectralCover
import InfoGeometry.Canonical.EquivariantWeilTransport
import InfoGeometry.Physics.DeterminantKleinPinDescent

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.SpectralCoverWeilCorrespondence
open InfoGeometry.Canonical
open EquivariantSpectralCover EquivariantWeilTransport
open ArtinSpectralMonodromy BerezinianHolonomyTransport
open BerezinianBraidCharacter SynthesisFaithfulnessCriterion
open ArithmeticExplicitFormulaNormalization
open KuboMoriBogoliubov
open KleinPresentedGroup KleinGlobalBerezinianDescent
open KleinBerezinianVectorBundleCore

/-- Doubled real critical-line reflection. No antiunitary operator is
identified with a linear map on the original test-function space. -/
def mirror (z : ℝ × ℝ) : ℝ × ℝ := (1-z.1,z.2)

theorem mirror_involutive : Function.Involutive mirror := by
  intro z
  apply Prod.ext
  · simp [mirror]
  · rfl

theorem mirror_fixed_iff (z : ℝ × ℝ) : mirror z=z ↔ z.1=1/2 := by
  constructor
  · intro h
    have hh := congrArg Prod.fst h
    change 1-z.1=z.1 at hh
    linarith
  · intro h
    apply Prod.ext
    · change 1-z.1=z.1
      linarith
    · rfl

variable {I : Type*}

def reflection (sigma : I → I) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun v i := v (sigma i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reflection_involutive (sigma : I → I) (hs : Function.Involutive sigma)
    (v : I → ℝ) : reflection sigma (reflection sigma v)=v := by
  funext i
  exact congrArg v (hs i)

theorem reflection_id_iff (sigma : I → I) :
    reflection sigma=LinearMap.id ↔ ∀ i,sigma i=i := by
  classical
  constructor
  · intro h i
    by_contra hn
    let v : I → ℝ := fun j => if j=i then 1 else 0
    have hh := congrArg (fun T : (I → ℝ) →ₗ[ℝ] (I → ℝ) => T v i) h
    change v (sigma i)=v i at hh
    simp [v,hn] at hh
  · intro h
    ext v i
    change v (sigma i)=v i
    rw [h]

theorem reflection_critical_iff (sigma : I → I) (z : Ordered I (ℝ × ℝ))
    (h : ∀ i,z.val (sigma i)=mirror (z.val i)) :
    reflection sigma=LinearMap.id ↔ ∀ i,(z.val i).1=1/2 := by
  rw [reflection_id_iff]
  constructor
  · intro hh i
    apply (mirror_fixed_iff _).mp
    rw [← h i,hh i]
  · intro hh i
    apply z.property
    rw [h,(mirror_fixed_iff _).mpr (hh i)]

section Arithmetic
variable {J Test : Type*} {n : J → Type*}
    [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]

/-- Exactly the analytic obligations from the previous explicit-formula
normalization, now evaluated on real BKM curvature observations. -/
abbrev BKMRealization (sigma : I → I) (rho : ∀ j, FaithfulDensityState (n j))
    (S : ∀ j, (I → ℝ) →ₗ[ℝ] Matrix (n j) (n j) ℝ) (Weil : Test → ℝ) :=
  OddTestRealization (reflection sigma) S
    (fun j X Y => (rho j).bkmBilinForm X Y) Weil

/-- Conditional finite or stagewise critical-line consequence. The set
of sheets must be distinct; arithmetic multiplicities belong to the
features and explicit-formula weights, not duplicated sheet labels. -/
theorem weil_positivity_critical_sheets (sigma : I → I)
    (hs : Function.Involutive sigma) (z : Ordered I (ℝ × ℝ))
    (hz : ∀ i,z.val (sigma i)=mirror (z.val i))
    (rho : ∀ j, FaithfulDensityState (n j))
    (S : ∀ j, (I → ℝ) →ₗ[ℝ] Matrix (n j) (n j) ℝ)
    (Weil : Test → ℝ) (E : BKMRealization sigma rho S Weil)
    (ht : FamilyTransverse S (reflection sigma)) (hpos : ∀ g, 0≤Weil g) :
    ∀ i,(z.val i).1=1/2 := by
  apply (reflection_critical_iff sigma z hz).mp
  exact weil_positivity_implies_reflection_id (reflection sigma)
    (reflection_involutive sigma hs) S (fun j X Y => (rho j).bkmBilinForm X Y)
    Weil E (fun j X Y => map_neg ((rho j).bkmBilinForm X) Y)
    (fun j X hX => (rho j).bkmBilinForm_pos X hX) ht hpos

/-- Concrete coefficient synthesis into the real Drazin-Peirce jet
features; no abstract positive weights substitute for BKM. -/
theorem curvature_jet_weil_critical [Fintype I] (sigma : I → I)
    (hs : Function.Involutive sigma) (z : Ordered I (ℝ × ℝ))
    (hz : ∀ i,z.val (sigma i)=mirror (z.val i))
    (rho : ∀ j, FaithfulDensityState (n j))
    (Gamma Q A B N : ∀ j, I → Matrix (n j) (n j) ℝ) (ord : J → I → ℕ)
    (Weil : Test → ℝ)
    (E : BKMRealization sigma rho
      (fun j => DrazinMonodromyCurvature.synthesis
        (fun i => DrazinMonodromyCurvature.jet
          (Gamma j i) (Q j i) (A j i) (B j i) (N j i) (ord j i))) Weil)
    (ht : FamilyTransverse
      (fun j => DrazinMonodromyCurvature.synthesis
        (fun i => DrazinMonodromyCurvature.jet
          (Gamma j i) (Q j i) (A j i) (B j i) (N j i) (ord j i))) (reflection sigma))
    (hpos : ∀ g, 0≤Weil g) : ∀ i,(z.val i).1=1/2 :=
  weil_positivity_critical_sheets sigma hs z hz rho _ Weil E ht hpos

end Arithmetic

section Combined
variable {L a b : Type*} [Group L] [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Finite I]
variable {J Test : Type*} {n : J → Type*}
    [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]

/-- The common loop group and supplied Artin lift couple sheet monodromy
to the graded flat frame representation. The actual analytic realization
of a zeta packet is still a separate input. -/
theorem equivariant_spectral_cover_artin_berezinian_weil
    {m : ℕ} (H : FlatRealization L a b (m+1))
    (P : Fin (m+1) → Equiv.Perm I) (hP : ArtinRelations P)
    (sigma : Equiv.Perm I) (hs : Function.Involutive sigma)
    (z : Ordered I (ℝ × ℝ)) (hz : ∀ i,z.val (sigma i)=mirror (z.val i))
    (hcomm : ∀ l i, sigma (sheetMonodromy H.braid P hP l i)=
      sheetMonodromy H.braid P hP l (sigma i))
    (rho : ∀ j, FaithfulDensityState (n j))
    (S : ∀ j, (I → ℝ) →ₗ[ℝ] Matrix (n j) (n j) ℝ)
    (Weil : Test → ℝ) (E : BKMRealization sigma rho S Weil)
    (ht : FamilyTransverse S (reflection sigma)) :
    IsCoveringMap (forget : Ordered I (ℝ × ℝ) → Unordered I (ℝ × ℝ)) ∧
    (∀ l w, H.braid l=braidWord w →
      lineHolonomy H l=(berezinianUnits (H.generatorLift 0))^writhe w) ∧
    (∀ l v i, reflection sigma (reflection (sheetMonodromy H.braid P hP l) v) i =
      reflection (sheetMonodromy H.braid P hP l) (reflection sigma v) i) ∧
    ((∀ g,0≤Weil g) → ∀ i,(z.val i).1=1/2) := by
  refine ⟨native_covering_map,fun l w hw => flat_holonomy_writhe H l w hw,?_,?_⟩
  · intro l v i
    change v (sheetMonodromy H.braid P hP l (sigma i)) =
      v (sigma (sheetMonodromy H.braid P hP l i))
    rw [hcomm]
  · exact weil_positivity_critical_sheets sigma hs z hz rho S Weil E ht

end Combined

section Klein
variable {X J L a b : Type*} [TopologicalSpace X] [MulAction KleinGroup X]
    [Group L] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Pull back only the honest line character along an actual map
from the Klein deck group to the compatible loop group. -/
def holonomyFactor {m : ℕ} (H : FlatRealization L a b m)
    (deck : KleinGroup →* L) : StrictFactor X :=
  InfoGeometry.Physics.DeterminantKleinPinDescent.characterFactor
    ((lineHolonomy H).comp deck)

/-- Native real rank-one core after Pin rephasing has produced T.
No free action or continuous chart transition is silently assumed. -/
def holonomyTwistedBundle {m : ℕ} (H : FlatRealization L a b m)
    (deck : KleinGroup →* L) (A : Atlas X J) (T : StrictFactor X)
    (hT : ∀ i j, ContinuousOn (A.transition T i j) (A.baseSet i ∩ A.baseSet j))
    (hH : ∀ i j, ContinuousOn (A.transition (holonomyFactor H deck) i j)
      (A.baseSet i ∩ A.baseSet j)) :
    VectorBundleCore ℝ (StrictFactor.BaseQuot (X := X)) ℝ J :=
  InfoGeometry.Physics.DeterminantKleinPinDescent.tensorBundleCore
    A T (holonomyFactor H deck) hT hH

end Klein
end InfoGeometry.Physics.SpectralCoverWeilCorrespondence
